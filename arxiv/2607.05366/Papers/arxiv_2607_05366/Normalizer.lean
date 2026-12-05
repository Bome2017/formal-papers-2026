module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Kammerer, "Depth profile of
   depth-weighted trees with bounded weights", arXiv:2607.05366,
   https://arxiv.org/abs/2607.05366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05366.Martingale

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Random Analytic Normalizer Constant and Uniform Asymptotics

This module formalizes the random analytic limiting series $c(z)$ on $\mathcal{E}'$ and the
uniform exponential asymptotics of the normalizing product $C_n(z)$ on compact subsets of
$\mathcal{E}'$ and $\mathcal{E}$, as well as the real-axis bound on $(-\infty, M]$, following
Emmanuel Kammerer (`arXiv:2607.05366v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.05366».limitLogConst`: random analytic function
  $c(z) = \sum_{k=n_0}^\infty (\log(1 + e^z / Z_k) - e^z / Z_k)$ on $\mathcal{E}'$.
* `Papers.«arxiv-2607.05366».differentiableOn_limitLogConst`,
  `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.measurable_limitLogConst`,
  `Papers.«arxiv-2607.05366».norm_limitLogConst_le`: holomorphicity, measurability, real-axis
  reality, and uniform deterministic bound on $\|c(z)\|$ over $\mathcal{E}'$.
* `Papers.«arxiv-2607.05366».normProd_asymptotic_O1`,
  `Papers.«arxiv-2607.05366».normProd_norm_asymptotic_O1`,
  `Papers.«arxiv-2607.05366».normProd_asymptotic_limitLogConst`,
  `Papers.«arxiv-2607.05366».normProd_ratio_asymptotic`,
  `Papers.«arxiv-2607.05366».normProd_ofReal_asymptotic_O1`: uniform $O(1)$, $c(z) + o(1)$,
  $L^p$-ratio, and real-axis asymptotics for the normalizer $C_n(z)$.

## Source correspondence

* Section 2, Lemma 2.2 (`depth_weighted_trees.tex`, `\label{lemme equivalent C n}`,
  lines 304–349): `limitLogConst`, `differentiableOn_limitLogConst`,
  `normProd_asymptotic_O1`, `normProd_asymptotic_limitLogConst`, and
  `normProd_ratio_asymptotic`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_05366

open MeasureTheory ProbabilityTheory

/-! ### Random analytic constant $c(z)$ and uniform asymptotics of $C_n(z)$ -/

/-- Random analytic function
$c(z) = \sum_{k=n_0}^\infty (\log(1 + e^z / Z_k) - e^z / Z_k)$ on $\mathcal{E}'$. -/
noncomputable def limitLogConst (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) (z : ℂ) : ℂ :=
  ∑' k : ℕ, if baseStep c ≤ k then
    Complex.log (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ)) -
      Complex.exp z / ((T k ω).totalWeight f : ℂ)
  else 0

theorem limitLogConst_def (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) (z : ℂ) :
    limitLogConst f c T ω z =
      ∑' k : ℕ, if baseStep c ≤ k then
        Complex.log (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ)) -
          Complex.exp z / ((T k ω).totalWeight f : ℂ)
      else 0 := by
  rfl

section LimitLogConstEstimates

private lemma c_pos_of_isBoundedWeight {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c) :
    0 < c :=
  (isBoundedWeight_iff.mp hf).1

private lemma exp_two_add_lt_totalWeight {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {k : ℕ} (hk : baseStep c ≤ k) (T : RecursiveTree k) :
    Real.exp 2 + c < T.totalWeight f := by
  have hc : 0 < c := c_pos_of_isBoundedWeight hf
  have hfloor : Real.exp 2 / c < (baseStep c : ℝ) := by
    rw [baseStep_def, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hmul : Real.exp 2 < c * (baseStep c : ℝ) := by
    have := mul_lt_mul_of_pos_left hfloor hc
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hle : (baseStep c : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hstep : Real.exp 2 + c < c * ((k : ℝ) + 1) := by nlinarith
  exact hstep.trans_le (hf.totalWeight_bounds T).1

private lemma norm_log_one_add_sub_term_le {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {k : ℕ} (hk : baseStep c ≤ k) (T : RecursiveTree k) {z : ℂ} (hz : z ∈ halfPlaneEPrime) :
    ‖Complex.log (1 + Complex.exp z / (T.totalWeight f : ℂ)) -
        Complex.exp z / (T.totalWeight f : ℂ)‖ ≤
      ((Real.exp 2 + c) / (2 * c ^ 3)) * (Real.exp z.re) ^ 2 *
        (1 / ((k : ℝ) + 1) ^ 2) := by
  set w : ℂ := Complex.exp z / (T.totalWeight f : ℂ)
  have hc : 0 < c := c_pos_of_isBoundedWeight hf
  have hZ_strong : Real.exp 2 + c < T.totalWeight f := exp_two_add_lt_totalWeight hf hk T
  have hZ_pos : 0 < T.totalWeight f := by linarith [Real.exp_pos 2]
  have hw_norm_eq : ‖w‖ = Real.exp z.re / T.totalWeight f := by
    rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hZ_pos.le]
  have hw_lt_rho : ‖w‖ < Real.exp 2 / (Real.exp 2 + c) := by
    rw [hw_norm_eq]
    have h1 : Real.exp z.re < Real.exp 2 := Real.exp_lt_exp.mpr (mem_halfPlaneEPrime.mp hz)
    exact (div_lt_div_of_pos_right h1 hZ_pos).trans
      (div_lt_div_of_pos_left (Real.exp_pos 2) (by positivity) hZ_strong)
  have hrho_lt_one : Real.exp 2 / (Real.exp 2 + c) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  have hw_lt_one : ‖w‖ < 1 := hw_lt_rho.trans hrho_lt_one
  have hinv_le : (1 - ‖w‖)⁻¹ ≤ (Real.exp 2 + c) / c := by
    have hsub : c / (Real.exp 2 + c) ≤ 1 - ‖w‖ := by
      have : 1 - Real.exp 2 / (Real.exp 2 + c) = c / (Real.exp 2 + c) := by
        field_simp [(show (0 : ℝ) < Real.exp 2 + c by positivity).ne']; ring
      linarith
    have hpos : 0 < c / (Real.exp 2 + c) := by positivity
    exact (inv_anti₀ hpos hsub).trans_eq (inv_div c (Real.exp 2 + c))
  have hw_upper : ‖w‖ ≤ Real.exp z.re / (c * ((k : ℝ) + 1)) := by
    rw [hw_norm_eq]
    exact div_le_div_of_nonneg_left (Real.exp_pos z.re).le
      (by positivity) (hf.totalWeight_bounds T).1
  have hmain := Complex.norm_log_one_add_sub_self_le hw_lt_one
  have hsq : ‖w‖ ^ 2 ≤ (Real.exp z.re) ^ 2 / (c ^ 2 * ((k : ℝ) + 1) ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg w) hw_upper 2
    simpa [div_pow, mul_pow] using this
  have hprod : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 ≤
      ((Real.exp z.re) ^ 2 / (c ^ 2 * ((k : ℝ) + 1) ^ 2)) * ((Real.exp 2 + c) / c) / 2 := by
    gcongr
  refine hmain.trans (hprod.trans_eq ?_)
  field_simp [hc.ne']

private lemma summable_inv_add_one_sq :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  exact h.congr fun k ↦ by push_cast; rfl

/-- Uniform summability of the series defining `limitLogConst` on `halfPlaneEPrime` under
`IsBoundedWeight f c`. -/
theorem summable_limitLogConst_term {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) {z : ℂ}
    (hz : z ∈ halfPlaneEPrime) :
    Summable (fun k : ℕ ↦ if baseStep c ≤ k then
      Complex.log (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ)) -
        Complex.exp z / ((T k ω).totalWeight f : ℂ)
      else 0) := by
  have hc_pos : 0 < c := c_pos_of_isBoundedWeight hf
  let M : ℝ := ((Real.exp 2 + c) / (2 * c ^ 3)) * (Real.exp 2) ^ 2
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ M * (1 / ((k : ℝ) + 1) ^ 2))
    (summable_inv_add_one_sq.mul_left M) fun k ↦ ?_
  split_ifs with hk
  · refine (norm_log_one_add_sub_term_le hf hk (T k ω) hz).trans ?_
    have hexp : (Real.exp z.re) ^ 2 ≤ (Real.exp 2) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (mem_halfPlaneEPrime.mp hz).le) 2
    have hc0 : 0 ≤ (Real.exp 2 + c) / (2 * c ^ 3) := by positivity
    dsimp only [M]
    gcongr
  · rw [norm_zero]; positivity

/-- For every sample point `ω`, `z ↦ limitLogConst f c T ω z` is holomorphic on
`halfPlaneEPrime`. -/
theorem differentiableOn_limitLogConst {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) :
    DifferentiableOn ℂ (limitLogConst f c T ω) halfPlaneEPrime := by
  have heq : limitLogConst f c T ω = fun z : ℂ ↦
      ∑' k : ℕ, if baseStep c ≤ k then
        Complex.log (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ)) -
          Complex.exp z / ((T k ω).totalWeight f : ℂ)
      else 0 :=
    funext (limitLogConst_def f c T ω)
  rw [heq]
  have hc_pos : 0 < c := c_pos_of_isBoundedWeight hf
  let M : ℝ := ((Real.exp 2 + c) / (2 * c ^ 3)) * (Real.exp 2) ^ 2
  refine Complex.differentiableOn_tsum_of_summable_norm
    (hu := summable_inv_add_one_sq.mul_left M) (hf := fun k ↦ ?_)
    isOpen_halfPlaneEPrime fun k z hz ↦ ?_
  · split_ifs with hk
    · intro z hz
      have hquot : DifferentiableAt ℂ
          (fun w : ℂ ↦ Complex.exp w / ((T k ω).totalWeight f : ℂ)) z := by fun_prop
      have h1 : DifferentiableAt ℂ
          (fun w : ℂ ↦ 1 + Complex.exp w / ((T k ω).totalWeight f : ℂ)) z :=
        (differentiableAt_const 1).add hquot
      have hlog : DifferentiableAt ℂ
          (fun w : ℂ ↦ Complex.log (1 + Complex.exp w / ((T k ω).totalWeight f : ℂ))) z :=
        DifferentiableAt.comp z (Complex.differentiableAt_log
          (one_add_cexp_div_totalWeight_mem_slitPlane hf hz hk (T k ω))) h1
      exact (hlog.sub hquot).differentiableWithinAt
    · exact differentiableOn_const 0
  · split_ifs with hk
    · refine (norm_log_one_add_sub_term_le hf hk (T k ω) hz).trans ?_
      have hexp : (Real.exp z.re) ^ 2 ≤ (Real.exp 2) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le
          (Real.exp_le_exp.mpr (mem_halfPlaneEPrime.mp hz).le) 2
      have hc0 : 0 ≤ (Real.exp 2 + c) / (2 * c ^ 3) := by positivity
      dsimp only [M]
      gcongr
    · rw [norm_zero]; positivity

/-- Continuity of `z ↦ limitLogConst f c T ω z` on `halfPlaneEPrime`. -/
theorem continuousOn_limitLogConst {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) :
    ContinuousOn (limitLogConst f c T ω) halfPlaneEPrime :=
  (differentiableOn_limitLogConst hf T ω).continuousOn

/-- Real-valuedness of $c(x)$ on $(-\infty, 2)$: $\mathrm{Im}(c(x)) = 0$ for all $x < 2$. -/
theorem limitLogConst_ofReal_im {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) {x : ℝ} (hx : x < 2) :
    (limitLogConst f c T ω (x : ℂ)).im = 0 := by
  have hz : (x : ℂ) ∈ halfPlaneEPrime := by simpa using hx
  have hsum := summable_limitLogConst_term hf T ω hz
  rw [limitLogConst_def, ← Complex.imCLM_apply, Complex.imCLM.map_tsum hsum]
  have hterm : (fun k : ℕ ↦ Complex.imCLM (if baseStep c ≤ k then
      Complex.log (1 + Complex.exp (x : ℂ) / ((T k ω).totalWeight f : ℂ)) -
        Complex.exp (x : ℂ) / ((T k ω).totalWeight f : ℂ)
      else 0)) = fun _ ↦ 0 := by
    ext k
    simp only [Complex.imCLM_apply]
    split_ifs with hk
    · have hZpos : 0 < (T k ω).totalWeight f := (T k ω).totalWeight_pos hf.pos
      have harg_nonneg : 0 ≤ 1 + Real.exp x / (T k ω).totalWeight f :=
        add_nonneg zero_le_one (div_nonneg (Real.exp_pos x).le hZpos.le)
      have hcast : 1 + Complex.exp (x : ℂ) / ((T k ω).totalWeight f : ℂ) =
          ((1 + Real.exp x / (T k ω).totalWeight f : ℝ) : ℂ) := by
        rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_exp]
      rw [hcast, ← Complex.ofReal_log harg_nonneg, ← Complex.ofReal_exp, ← Complex.ofReal_div,
        ← Complex.ofReal_sub, Complex.ofReal_im]
    · exact Complex.zero_im
  rw [hterm, tsum_zero]

/-- Measurability of `ω ↦ limitLogConst f c T ω z` for `z ∈ halfPlaneEPrime`. -/
theorem IsDepthWeightedTreeProcess.measurable_limitLogConst {f : ℕ → ℝ} {c : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : (k : ℕ) → Ω → RecursiveTree k}
    (hT : IsDepthWeightedTreeProcess f P T) (hf : IsBoundedWeight f c)
    {z : ℂ} (hz : z ∈ halfPlaneEPrime) :
    Measurable (fun ω ↦ limitLogConst f c T ω z) := by
  have heq : (fun ω ↦ limitLogConst f c T ω z) = fun ω ↦
      ∑' k : ℕ, if baseStep c ≤ k then
        Complex.log (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ)) -
          Complex.exp z / ((T k ω).totalWeight f : ℂ)
      else 0 :=
    funext fun ω ↦ limitLogConst_def f c T ω z
  rw [heq]
  let term : (k : ℕ) → Ω → ℂ := fun k ω ↦
    if baseStep c ≤ k then
      Complex.log (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ)) -
        Complex.exp z / ((T k ω).totalWeight f : ℂ)
    else 0
  have hterm_meas : ∀ k : ℕ, Measurable (term k) := fun k ↦
    (measurable_of_countable fun t : RecursiveTree k ↦
      if baseStep c ≤ k then
        Complex.log (1 + Complex.exp z / (t.totalWeight f : ℂ)) -
          Complex.exp z / (t.totalWeight f : ℂ)
      else 0).comp (hT.measurable_tree k)
  exact measurable_of_tendsto_metrizable
    (fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦ hterm_meas k)
    (tendsto_pi_nhds.mpr fun ω ↦ (summable_limitLogConst_term hf T ω hz).hasSum.tendsto_sum_nat)

/-- Uniform deterministic bound on $\|c(z)\|$ across the entire half-plane `halfPlaneEPrime`. -/
theorem norm_limitLogConst_le {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c) :
    ∃ B ≥ (0 : ℝ), ∀ {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) {z : ℂ},
      z ∈ halfPlaneEPrime → ‖limitLogConst f c T ω z‖ ≤ B := by
  have hc_pos : 0 < c := c_pos_of_isBoundedWeight hf
  let M : ℝ := ((Real.exp 2 + c) / (2 * c ^ 3)) * (Real.exp 2) ^ 2
  have hM0 : 0 ≤ M := by positivity
  have hu : Summable (fun k : ℕ ↦ M * (1 / ((k : ℝ) + 1) ^ 2)) :=
    summable_inv_add_one_sq.mul_left M
  refine ⟨∑' k : ℕ, M * (1 / ((k : ℝ) + 1) ^ 2),
    tsum_nonneg (fun k ↦ by positivity), fun {Ω} T ω {z} hz ↦ ?_⟩
  rw [limitLogConst_def]
  refine (norm_tsum_le_tsum_norm (summable_limitLogConst_term hf T ω hz).norm).trans
    (Summable.tsum_le_tsum (fun k ↦ ?_) (summable_limitLogConst_term hf T ω hz).norm hu)
  split_ifs with hk
  · refine (norm_log_one_add_sub_term_le hf hk (T k ω) hz).trans ?_
    have hexp : (Real.exp z.re) ^ 2 ≤ (Real.exp 2) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (mem_halfPlaneEPrime.mp hz).le) 2
    have hc0 : 0 ≤ (Real.exp 2 + c) / (2 * c ^ 3) := by positivity
    dsimp only [M]
    gcongr
  · rw [norm_zero]; positivity

private lemma normProd_eq_cexp_limitLogConst_of_le {f : ℕ → ℝ} {c : ℝ}
    (hf : IsBoundedWeight f c) (S : ℝ) :
    ∃ u : ℕ → ℝ, Filter.Tendsto u Filter.atTop (nhds 0) ∧ (∀ n, 0 ≤ u n) ∧
      ∀ {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) {n : ℕ},
        baseStep c ≤ n → ∀ {z : ℂ}, z ∈ halfPlaneEPrime → Real.exp z.re ≤ S →
          ∃ r : ℂ, ‖r‖ ≤ u n ∧
            normProd f c T n ω z =
              Complex.exp (Complex.exp z * (invWeightSum f c T n ω : ℂ) +
                limitLogConst f c T ω z + r) := by
  have hc_pos : 0 < c := c_pos_of_isBoundedWeight hf
  let M : ℝ := ((Real.exp 2 + c) / (2 * c ^ 3)) * S ^ 2
  let maj : ℕ → ℝ := fun k ↦ M * (1 / ((k : ℝ) + 1) ^ 2)
  have hmaj : Summable maj := summable_inv_add_one_sq.mul_left M
  have hmaj_nonneg : ∀ k, 0 ≤ maj k := fun k ↦ by dsimp only [maj, M]; positivity
  let u : ℕ → ℝ := fun n ↦ ∑' m : ℕ, maj (m + n)
  have hu_eq : u = fun n ↦ (∑' k : ℕ, maj k) - ∑ k ∈ Finset.range n, maj k := by
    ext n
    have := hmaj.sum_add_tsum_nat_add n
    dsimp only [u]
    linarith
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds 0) := by
    rw [hu_eq, ← sub_self (∑' k : ℕ, maj k)]
    exact tendsto_const_nhds.sub hmaj.hasSum.tendsto_sum_nat
  refine ⟨u, hu_tendsto, fun n ↦ tsum_nonneg (fun m ↦ hmaj_nonneg (m + n)),
    fun {Ω} T ω {n} hn {z} hz hS_le ↦ ?_⟩
  let g : ℕ → ℂ := fun k ↦
    if baseStep c ≤ k then
      Complex.log (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ)) -
        Complex.exp z / ((T k ω).totalWeight f : ℂ)
    else 0
  have hg_sum : Summable g := summable_limitLogConst_term hf T ω hz
  have hg_bound : ∀ k : ℕ, ‖g k‖ ≤ maj k := fun k ↦ by
    dsimp only [g, maj, M]
    split_ifs with hk
    · refine (norm_log_one_add_sub_term_le hf hk (T k ω) hz).trans ?_
      have hexp : (Real.exp z.re) ^ 2 ≤ S ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hS_le 2
      have hc0 : 0 ≤ (Real.exp 2 + c) / (2 * c ^ 3) := by positivity
      gcongr
    · rw [norm_zero]; exact hmaj_nonneg k
  let r : ℂ := -∑' m : ℕ, g (m + n)
  have hr_norm : ‖r‖ ≤ u n := by
    rw [norm_neg]
    exact (norm_tsum_le_tsum_norm (hg_sum.comp_injective (add_left_injective n)).norm).trans
      (Summable.tsum_le_tsum (fun m ↦ hg_bound (m + n))
        (hg_sum.comp_injective (add_left_injective n)).norm
        (hmaj.comp_injective (add_left_injective n)))
  refine ⟨r, hr_norm, ?_⟩
  have hprod_exp : normProd f c T n ω z =
      Complex.exp (∑ k ∈ Finset.Ico (baseStep c) n,
        Complex.log (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ))) := by
    rw [normProd_def, Complex.exp_sum]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    exact (Complex.exp_log
      (one_add_cexp_div_totalWeight_ne_zero hf hz (Finset.mem_Ico.mp hk).1 (T k ω))).symm
  have hrange_eq_Ico : ∑ k ∈ Finset.range n, g k =
      ∑ k ∈ Finset.Ico (baseStep c) n,
        (Complex.log (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ)) -
          Complex.exp z / ((T k ω).totalWeight f : ℂ)) := by
    rw [← Finset.sum_range_add_sum_Ico g hn]
    have hzero : ∑ k ∈ Finset.range (baseStep c), g k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ ite_eq_right (not_le.mpr (Finset.mem_range.mp hk))
    have htail : ∑ k ∈ Finset.Ico (baseStep c) n, g k =
        ∑ k ∈ Finset.Ico (baseStep c) n,
          (Complex.log (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ)) -
            Complex.exp z / ((T k ω).totalWeight f : ℂ)) :=
      Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_Ico.mp hk).1
    rw [hzero, zero_add, htail]
  have hsplit : limitLogConst f c T ω z + r = ∑ k ∈ Finset.range n, g k := by
    rw [limitLogConst_def]
    change (∑' k : ℕ, g k) + -(∑' m : ℕ, g (m + n)) = ∑ k ∈ Finset.range n, g k
    rw [← hg_sum.sum_add_tsum_nat_add n]
    ring
  have hinv_eq : Complex.exp z * (invWeightSum f c T n ω : ℂ) =
      ∑ k ∈ Finset.Ico (baseStep c) n,
        Complex.exp z / ((T k ω).totalWeight f : ℂ) := by
    rw [invWeightSum_def, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.ofReal_div, Complex.ofReal_one, mul_one_div]
  rw [hprod_exp]
  congr 1
  rw [add_assoc, hsplit, hrange_eq_Ico, hinv_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (add_sub_cancel _ _).symm

/-- Exact representation $C_n(z) = \exp(e^z \mathrm{h}_n + c(z) + r_n(z))$ for all $n \ge n_0$
and $z \in \mathcal{E}'$, with explicit tail remainder bounded by a deterministic sequence
converging to `0`. -/
theorem normProd_eq_cexp_limitLogConst_add_rem {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c) :
    ∃ u : ℕ → ℝ, Filter.Tendsto u Filter.atTop (nhds 0) ∧ (∀ n, 0 ≤ u n) ∧
      ∀ {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) {n : ℕ},
        baseStep c ≤ n → ∀ {z : ℂ}, z ∈ halfPlaneEPrime →
          ∃ r : ℂ, ‖r‖ ≤ u n ∧
            normProd f c T n ω z =
              Complex.exp (Complex.exp z * (invWeightSum f c T n ω : ℂ) +
                limitLogConst f c T ω z + r) := by
  obtain ⟨u, hu, hu0, hrep⟩ := normProd_eq_cexp_limitLogConst_of_le hf (Real.exp 2)
  exact ⟨u, hu, hu0, fun {Ω} T ω {n} hn {z} hz ↦
    hrep T ω hn hz (Real.exp_le_exp.mpr (mem_halfPlaneEPrime.mp hz).le)⟩

/-- First part of the normalizer asymptotic on compact subsets $K \subseteq \mathcal{E}'$:
$C_n(z) = \exp(e^z \mathrm{h}_n + O(1))$ with a deterministic bound depending only on $K$ and
the weight parameters. -/
theorem normProd_asymptotic_O1 {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {K : Set ℂ} (hK : IsCompact K) (hK' : K ⊆ halfPlaneEPrime) :
    ∃ B ≥ (0 : ℝ), ∀ {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) {n : ℕ},
      baseStep c ≤ n → ∀ z ∈ K, ∃ r : ℂ, ‖r‖ ≤ B ∧
        normProd f c T n ω z =
          Complex.exp (Complex.exp z * (invWeightSum f c T n ω : ℂ) + r) := by
  have hc_pos : 0 < c := c_pos_of_isBoundedWeight hf
  by_cases hKne : K.Nonempty
  · have hbdd : BddAbove ((fun z : ℂ ↦ Real.exp z.re) '' K) :=
      (hK.image (Real.continuous_exp.comp Complex.continuous_re)).bddAbove
    let S : ℝ := sSup ((fun z : ℂ ↦ Real.exp z.re) '' K)
    let B : ℝ := ((Real.exp 2 + c) / (2 * c ^ 3)) * S ^ 2 *
      ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2
    have hB0 : 0 ≤ B :=
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg S))
        (tsum_nonneg fun k ↦ by positivity)
    refine ⟨B, hB0, fun {Ω} T ω {n} _ z hzK ↦ ?_⟩
    have hz : z ∈ halfPlaneEPrime := hK' hzK
    let r : ℂ := ∑ k ∈ Finset.Ico (baseStep c) n,
      (Complex.log (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ)) -
        Complex.exp z / ((T k ω).totalWeight f : ℂ))
    have hS_le : Real.exp z.re ≤ S := le_csSup hbdd ⟨z, hzK, rfl⟩
    have hr_norm : ‖r‖ ≤ B := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun k : ℕ ↦
        ((Real.exp 2 + c) / (2 * c ^ 3)) * S ^ 2 * (1 / ((k : ℝ) + 1) ^ 2))
        fun k hk ↦ ?_).trans ?_
      · refine (norm_log_one_add_sub_term_le hf (Finset.mem_Ico.mp hk).1 (T k ω) hz).trans ?_
        have hsq : (Real.exp z.re) ^ 2 ≤ S ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le hS_le 2
        have hc0 : 0 ≤ (Real.exp 2 + c) / (2 * c ^ 3) := by positivity
        gcongr
      · rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Summable.sum_le_tsum (Finset.Ico (baseStep c) n)
          (fun k _ ↦ by positivity) summable_inv_add_one_sq
    refine ⟨r, hr_norm, ?_⟩
    have hprod : ∏ k ∈ Finset.Ico (baseStep c) n,
        (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ)) =
        ∏ k ∈ Finset.Ico (baseStep c) n,
          Complex.exp (Complex.log (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ))) :=
      Finset.prod_congr rfl fun k hk ↦
        (Complex.exp_log
          (one_add_cexp_div_totalWeight_ne_zero hf hz (Finset.mem_Ico.mp hk).1 (T k ω))).symm
    rw [normProd_def, hprod, ← Complex.exp_sum]
    congr 1
    rw [invWeightSum_def, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.ofReal_div, Complex.ofReal_one, mul_one_div, add_sub_cancel]
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨0, le_rfl, fun _ _ _ _ z hz ↦ False.elim (Set.notMem_empty z hz)⟩

/-- Uniform deterministic modulus sandwich
$e^{-B} e^{\mathrm{Re}(e^z) \mathrm{h}_n} \le \|C_n(z)\| \le e^B e^{\mathrm{Re}(e^z) \mathrm{h}_n}$
for $z$ in a compact subset $K \subseteq \mathcal{E}'$ and $n \ge n_0$. -/
theorem normProd_norm_asymptotic_O1 {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {K : Set ℂ} (hK : IsCompact K) (hK' : K ⊆ halfPlaneEPrime) :
    ∃ B ≥ (0 : ℝ), ∀ {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) {n : ℕ},
      baseStep c ≤ n → ∀ z ∈ K,
        Real.exp (-B) * Real.exp ((Complex.exp z).re * invWeightSum f c T n ω) ≤
          ‖normProd f c T n ω z‖ ∧
        ‖normProd f c T n ω z‖ ≤
          Real.exp B * Real.exp ((Complex.exp z).re * invWeightSum f c T n ω) := by
  obtain ⟨B, hB0, hB⟩ := normProd_asymptotic_O1 hf hK hK'
  refine ⟨B, hB0, fun {Ω} T ω {n} hn z hz ↦ ?_⟩
  obtain ⟨r, hr, heq⟩ := hB T ω hn z hz
  have hre_abs : |r.re| ≤ B := (Complex.abs_re_le_norm r).trans hr
  obtain ⟨hr_low, hr_high⟩ := abs_le.mp hre_abs
  rw [heq, Complex.norm_exp, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, ← Real.exp_add, ← Real.exp_add]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

/-- Refined normalizer asymptotic $C_n(z) = \exp(e^z \mathrm{h}_n + c(z) + o(1))$ uniformly on
compact subsets $K \subseteq \mathcal{E}'$, with a deterministic decay sequence `u : ℕ → ℝ`. -/
theorem normProd_asymptotic_limitLogConst {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {K : Set ℂ} (hK : IsCompact K) (hK' : K ⊆ halfPlaneEPrime) :
    ∃ u : ℕ → ℝ, Filter.Tendsto u Filter.atTop (nhds 0) ∧
      ∀ {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) {n : ℕ},
        baseStep c ≤ n → ∀ z ∈ K, ∃ r : ℂ, ‖r‖ ≤ u n ∧
          normProd f c T n ω z =
            Complex.exp (Complex.exp z * (invWeightSum f c T n ω : ℂ) +
              limitLogConst f c T ω z + r) := by
  by_cases hKne : K.Nonempty
  · have hbdd : BddAbove ((fun z : ℂ ↦ Real.exp z.re) '' K) :=
      (hK.image (Real.continuous_exp.comp Complex.continuous_re)).bddAbove
    obtain ⟨u, hu, _, hrep⟩ :=
      normProd_eq_cexp_limitLogConst_of_le hf (sSup ((fun z : ℂ ↦ Real.exp z.re) '' K))
    exact ⟨u, hu, fun {Ω} T ω {n} hn z hzK ↦
      hrep T ω hn (hK' hzK) (le_csSup hbdd ⟨z, hzK, rfl⟩)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨fun _ ↦ 0, tendsto_const_nhds, fun _ _ _ _ z hz ↦ False.elim (Set.notMem_empty z hz)⟩

/-- Uniform ratio asymptotic
$C_n(p \mathrm{Re}(z) + \varepsilon) / |C_n(z)|^p =
\exp((e^{p \mathrm{Re}(z) + \varepsilon} - p \mathrm{Re}(e^z)) \mathrm{h}_n + O(1))$
for compact $K \subseteq \mathcal{E}$, $p \in (1, 2)$, and $\varepsilon \in [0, 2 - p)$. -/
theorem normProd_ratio_asymptotic {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {K : Set ℂ} (hK : IsCompact K) (hK' : K ⊆ halfPlaneE)
    {p : ℝ} (hp : p ∈ Set.Ioo (1 : ℝ) 2) {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) (2 - p)) :
    ∃ B ≥ (0 : ℝ), ∀ {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) {n : ℕ},
      baseStep c ≤ n → ∀ z ∈ K, ∃ r : ℝ, |r| ≤ B ∧
        (normProd f c T n ω ((p * z.re + ε : ℝ) : ℂ)).re / ‖normProd f c T n ω z‖ ^ p =
          Real.exp ((Real.exp (p * z.re + ε) - p * (Complex.exp z).re) *
            invWeightSum f c T n ω + r) := by
  let shiftMap : ℂ → ℂ := fun z ↦ ((p * z.re + ε : ℝ) : ℂ)
  have hshift_cont : Continuous shiftMap := by dsimp [shiftMap]; fun_prop
  have hshift_sub : shiftMap '' K ⊆ halfPlaneEPrime := by
    rintro _ ⟨z, hzK, rfl⟩
    have hz1 : z.re < 1 := mem_halfPlaneE.mp (hK' hzK)
    have hp_pos : 0 < p := zero_lt_one.trans hp.1
    rw [mem_halfPlaneEPrime]
    dsimp only [shiftMap]
    rw [Complex.ofReal_re]
    linarith [mul_lt_mul_of_pos_left hz1 hp_pos, hε.2]
  obtain ⟨B₁, hB₁0, hB₁⟩ :=
    normProd_asymptotic_O1 hf hK (hK'.trans halfPlaneE_subset_halfPlaneEPrime)
  obtain ⟨B₂, hB₂0, hB₂⟩ := normProd_asymptotic_O1 hf (hK.image hshift_cont) hshift_sub
  have hp_pos : 0 < p := zero_lt_one.trans hp.1
  refine ⟨B₂ + p * B₁, add_nonneg hB₂0 (mul_nonneg hp_pos.le hB₁0),
    fun {Ω} T ω {n} hn z hzK ↦ ?_⟩
  obtain ⟨r₁, hr₁, heq₁⟩ := hB₁ T ω hn z hzK
  obtain ⟨r₂, hr₂, heq₂⟩ := hB₂ T ω hn (shiftMap z) ⟨z, hzK, rfl⟩
  have hnum_norm : (normProd f c T n ω ((p * z.re + ε : ℝ) : ℂ)).re =
      Real.exp (Real.exp (p * z.re + ε) * invWeightSum f c T n ω + r₂.re) := by
    rw [← norm_normProd_ofReal hf.pos c T n ω (p * z.re + ε)]
    change ‖normProd f c T n ω (shiftMap z)‖ = _
    rw [heq₂, Complex.norm_exp]
    congr 1
    dsimp only [shiftMap]
    rw [← Complex.ofReal_exp, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hden_pow : ‖normProd f c T n ω z‖ ^ p =
      Real.exp (p * (Complex.exp z).re * invWeightSum f c T n ω + p * r₁.re) := by
    rw [heq₁, Complex.norm_exp, ← Real.exp_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    congr 1
    ring
  refine ⟨r₂.re - p * r₁.re, ?_, ?_⟩
  · have h1 : |r₁.re| ≤ B₁ := (Complex.abs_re_le_norm r₁).trans hr₁
    have h2 : |r₂.re| ≤ B₂ := (Complex.abs_re_le_norm r₂).trans hr₂
    calc |r₂.re - p * r₁.re|
        ≤ |r₂.re| + |p * r₁.re| := abs_sub _ _
      _ = |r₂.re| + p * |r₁.re| := by rw [abs_mul, abs_of_pos hp_pos]
      _ ≤ B₂ + p * B₁ := add_le_add h2 (mul_le_mul_of_nonneg_left h1 hp_pos.le)
  · rw [hnum_norm, hden_pow, ← Real.exp_sub]
    congr 1
    ring

/-- Real-line normalizer asymptotic valid on $(-\infty, M]$ for arbitrary $M \in \mathbb{R}$
(including $M \ge 2$): $\mathrm{Re}(C_n(x)) = \exp(e^x \mathrm{h}_n + r)$ with $-B \le r \le 0$. -/
theorem normProd_ofReal_asymptotic_O1 {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    (M : ℝ) :
    ∃ B ≥ (0 : ℝ), ∀ {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) {n : ℕ},
      baseStep c ≤ n → ∀ x ≤ M, ∃ r : ℝ, -B ≤ r ∧ r ≤ 0 ∧
        (normProd f c T n ω (x : ℂ)).re =
          Real.exp (Real.exp x * invWeightSum f c T n ω + r) := by
  have hc : 0 < c := c_pos_of_isBoundedWeight hf
  let B : ℝ := ((Real.exp M / c) ^ 2 / 2) * ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2
  have hB0 : 0 ≤ B := mul_nonneg (by positivity) (tsum_nonneg fun k ↦ by positivity)
  refine ⟨B, hB0, fun {Ω} T ω {n} _ x hxM ↦ ?_⟩
  let r : ℝ := ∑ k ∈ Finset.Ico (baseStep c) n,
    (Real.log (1 + Real.exp x / (T k ω).totalWeight f) -
      Real.exp x / (T k ω).totalWeight f)
  have hr_nonpos : r ≤ 0 := Finset.sum_nonpos fun k _ ↦ by
    have hu : 0 ≤ Real.exp x / (T k ω).totalWeight f :=
      div_nonneg (Real.exp_pos x).le ((T k ω).totalWeight_pos hf.pos).le
    have hlog := Real.log_le_sub_one_of_pos
      (by linarith : 0 < 1 + Real.exp x / (T k ω).totalWeight f)
    linarith
  have hr_lower : -B ≤ r := by
    have hsum_le : ∑ k ∈ Finset.Ico (baseStep c) n,
        (-(Real.log (1 + Real.exp x / (T k ω).totalWeight f) -
          Real.exp x / (T k ω).totalWeight f)) ≤ B := by
      refine (Finset.sum_le_sum
        (g := fun k : ℕ ↦ ((Real.exp M / c) ^ 2 / 2) * (1 / ((k : ℝ) + 1) ^ 2))
        fun k _ ↦ ?_).trans ?_
      · set u := Real.exp x / (T k ω).totalWeight f
        have hu0 : 0 ≤ u := div_nonneg (Real.exp_pos x).le ((T k ω).totalWeight_pos hf.pos).le
        have hlog_lb : u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
          have hrat : u - u ^ 2 / 2 ≤ 2 * u / (u + 2) := by
            rw [le_div_iff₀ (by linarith)]
            nlinarith [pow_nonneg hu0 3]
          exact hrat.trans (Real.le_log_one_add_of_nonneg hu0)
        have hu_le : u ≤ (Real.exp M / c) * (1 / ((k : ℝ) + 1)) := by
          have hexp : Real.exp x ≤ Real.exp M := Real.exp_le_exp.mpr hxM
          have hZ : c * ((k : ℝ) + 1) ≤ (T k ω).totalWeight f := (hf.totalWeight_bounds (T k ω)).1
          calc Real.exp x / (T k ω).totalWeight f
              ≤ Real.exp M / (T k ω).totalWeight f :=
                div_le_div_of_nonneg_right hexp ((T k ω).totalWeight_pos hf.pos).le
            _ ≤ Real.exp M / (c * ((k : ℝ) + 1)) :=
                div_le_div_of_nonneg_left (Real.exp_pos M).le (by positivity) hZ
            _ = (Real.exp M / c) * (1 / ((k : ℝ) + 1)) := by field_simp [hc.ne']
        have hsq : u ^ 2 / 2 ≤ ((Real.exp M / c) ^ 2 / 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
          have hp2 := pow_le_pow_left₀ hu0 hu_le 2
          rw [mul_pow, one_div_pow] at hp2
          linarith
        linarith
      · rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Summable.sum_le_tsum (Finset.Ico (baseStep c) n)
            (fun k _ ↦ by positivity) summable_inv_add_one_sq)
          (by positivity)
    rw [Finset.sum_neg_distrib] at hsum_le
    linarith
  refine ⟨r, hr_lower, hr_nonpos, ?_⟩
  rw [normProd_ofReal_re, Real.exp_add, invWeightSum_def, Finset.mul_sum,
    Real.exp_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hpos : 0 < 1 + Real.exp x / (T k ω).totalWeight f :=
    add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (Real.exp_pos x).le ((T k ω).totalWeight_pos hf.pos).le)
  rw [← Real.exp_add, mul_one_div, add_sub_cancel, Real.exp_log hpos]

end LimitLogConstEstimates

end Papers.arxiv_2607_05366
