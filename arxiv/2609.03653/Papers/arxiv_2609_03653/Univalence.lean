module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "The derived set of multiple
   star polylogarithms", arXiv:2609.03653, https://arxiv.org/abs/2609.03653. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03653.Limits
public import Papers.arxiv_2609_03653.MomentDensities
public import PaperLib.Analysis.UnivalentFunctions.WirthsUnivalence

/-!
# Section 3: Completely Monotone Sequences, Hausdorff–Stieltjes Measures, and Univalence

Formalizes the remainder of Section 3 and Theorem `\ref{cm}` of Jiangtao Li's
paper *The derived set of multiple star polylogarithms* (`arXiv:2609.03653`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Cited Section 3 theorems in paper notation (`hausdorff_theorem`, `hausdorff_theorem_prob`,
  `wirths_theorem`, `closeToConvex_injOn`, `shiftedUnivalent`).
* Infinite-index complete monotonicity `isCompletelyMonotoneSeq_infCoeffA`, canonical
  Hausdorff–Stieltjes measure `infMeasure`, positive first-moment bound
  `two_pow_neg_le_infCoeffA_one`, locally uniform convergence on `slitOne`, Stieltjes-class
  membership `inStieltjesT_infH`, and holomorphy of `infH k` and `infLi k` on `slitOne`.
* Theorem `\ref{cm}` (`thm_cm_i`, `thm_cm_ii`, `thm_cm_iii`, `thm_cm_iv`, `thm_cm`).

## Source correspondence

Corresponds to Theorem `\ref{hausdorff}`, Theorem `\ref{wirth}`, Lemma `\ref{closeconvex}`,
Lemma `\ref{shiftedunivalent}`, and Theorem `\ref{cm}` of
`The_derived_set_of_multiple_star_polylogarithms.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped unitInterval BigOperators

namespace Papers.arxiv_2609_03653

/-! ### 1. Cited Section 3 Theorems in Paper Notation -/

section Section3Cited

/-- **Hausdorff's moment theorem** (`Theorem \ref{hausdorff}`): a sequence `x : ℕ → ℝ` is
completely monotone if and only if there is a unique finite nonnegative Borel measure `μ` on
`unitInterval` with `∫ t : unitInterval, (t : ℝ) ^ n ∂μ = x n` for all `n`. -/
theorem hausdorff_theorem (x : ℕ → ℝ) :
    TauCeti.IsCompletelyMonotoneSeq x ↔
      ∃! μ : Measure unitInterval, TauCeti.RepresentsHausdorffMoment μ x :=
  TauCeti.hausdorff_moment_existsUnique x

/-- Probability-measure normalization in Hausdorff's moment theorem (`Theorem \ref{hausdorff}`):
if `x` is completely monotone and `x 0 = 1`, then its unique representing Borel measure on
`unitInterval` is a probability measure. -/
theorem hausdorff_theorem_prob {x : ℕ → ℝ} (hx : TauCeti.IsCompletelyMonotoneSeq x)
    (hx0 : x 0 = 1) :
    ∃! μ : Measure unitInterval,
      IsProbabilityMeasure μ ∧ ∀ n : ℕ, ∫ t : unitInterval, (t : ℝ) ^ n ∂μ = x n := by
  refine ⟨TauCeti.hausdorffMeasure x,
    ⟨(TauCeti.isProbabilityMeasure_hausdorffMeasure_iff hx).mpr hx0,
      TauCeti.integral_pow_hausdorffMeasure hx⟩,
    fun ν ⟨_, hmom⟩ ↦ TauCeti.eq_hausdorffMeasure ν
      (TauCeti.representsHausdorffMoment_iff.mpr ⟨inferInstance, hmom⟩)⟩

/-- **Wirths' univalence theorem** (`Theorem \ref{wirth}`): if `x : ℕ → ℝ` is completely monotone
with `x 0 = 1`, then the generating function `∑_{n=0}^∞ x_n z^{n+1}` extends holomorphically to
`slitOne` via `z ↦ z * Complex.unitStieltjesTransform (TauCeti.hausdorffMeasure x) z` and is
univalent on `halfPlaneD`. -/
theorem wirths_theorem {x : ℕ → ℝ} (hx : TauCeti.IsCompletelyMonotoneSeq x) (hx0 : x 0 = 1) :
    DifferentiableOn ℂ
        (fun z : ℂ ↦ z * Complex.unitStieltjesTransform (TauCeti.hausdorffMeasure x) z)
        slitOne ∧
      (∀ z ∈ unitDiscU,
        HasSum (fun n : ℕ ↦ (x n : ℂ) * z ^ (n + 1))
          (z * Complex.unitStieltjesTransform (TauCeti.hausdorffMeasure x) z)) ∧
      InjOn
        (fun z : ℂ ↦ z * Complex.unitStieltjesTransform (TauCeti.hausdorffMeasure x) z)
        halfPlaneD := by
  rw [slitOne_def, unitDiscU_def, halfPlaneD_def]
  exact Complex.wirths_univalent_halfPlane hx (by rw [hx0]; exact zero_lt_one)

/-- **Close-to-convexity criterion** (`Lemma \ref{closeconvex}`): if `G ⊆ ℂ` is open, `f` and
`g` are holomorphic on `G`, `g` is univalent on `G` with real-convex image `g '' G`, and
`0 < (deriv f z / deriv g z).re` for every `z ∈ G`, then `f` is univalent on `G`. -/
theorem closeToConvex_injOn {G : Set ℂ} (hG : IsOpen G) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f G) (hg : DifferentiableOn ℂ g G)
    (hg_inj : InjOn g G) (hg_conv : Convex ℝ (g '' G))
    (hre : ∀ z ∈ G, 0 < (deriv f z / deriv g z).re) : InjOn f G :=
  Complex.closeToConvex_injOn_of_isOpen hG hf hg hg_inj hg_conv hre

/-- **Shifted Stieltjes half-plane univalence** (`Lemma \ref{shiftedunivalent}`): if `μ` is a
Borel probability measure on `unitInterval` with strictly positive first moment
`0 < ∫ t : unitInterval, (t : ℝ) ∂μ`, then `Complex.unitStieltjesTransform μ` is univalent on
`halfPlaneD`. -/
theorem shiftedUnivalent (μ : Measure unitInterval) [IsProbabilityMeasure μ]
    (hpos : 0 < ∫ t : unitInterval, (t : ℝ) ∂μ) :
    InjOn (Complex.unitStieltjesTransform μ) halfPlaneD := by
  rw [halfPlaneD_def]
  exact Complex.unitStieltjesTransform_injOn_halfPlane μ hpos

end Section3Cited

/-! ### 2. Infinite-Index Complete Monotonicity and Hausdorff–Stieltjes Measure -/

section InfiniteMeasureAndStieltjes

/-- For every infinite positive index `k : ℕ → ℕ+`, the limiting Taylor coefficient sequence
`infCoeffA k` is completely monotone. -/
theorem isCompletelyMonotoneSeq_infCoeffA (k : ℕ → ℕ+) :
    TauCeti.IsCompletelyMonotoneSeq (infCoeffA k) := by
  rw [TauCeti.isCompletelyMonotoneSeq_iff_alternating_sum]
  intro m n
  have hlim : Tendsto
      (fun r : ℕ ↦ ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (m.choose j : ℝ) * coeffA (infPrefix k (r + 1)) (n + j))
      atTop
      (𝓝 (∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (m.choose j : ℝ) * infCoeffA k (n + j))) :=
    tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul (tendsto_coeffA_infPrefix k (n + j))
  refine ge_of_tendsto hlim (Eventually.of_forall fun r ↦ ?_)
  exact (TauCeti.isCompletelyMonotoneSeq_iff_alternating_sum.mp
    (isCompletelyMonotoneSeq_coeffA (infPrefix_succ_ne_nil k r))) m n

/-- The canonical Hausdorff representing Borel probability measure `μ_k` on `unitInterval`
associated with the infinite-index sequence `infCoeffA k`. -/
def infMeasure (k : ℕ → ℕ+) : Measure unitInterval :=
  TauCeti.hausdorffMeasure (infCoeffA k)

/-- Definitional unfolding lemma for `infMeasure`. -/
theorem infMeasure_def (k : ℕ → ℕ+) :
    infMeasure k = TauCeti.hausdorffMeasure (infCoeffA k) := by
  rw [infMeasure]

/-- For every infinite positive index `k`, `infMeasure k` represents `infCoeffA k` as its
Hausdorff moment sequence on `unitInterval`. -/
theorem representsHausdorffMoment_infMeasure (k : ℕ → ℕ+) :
    TauCeti.RepresentsHausdorffMoment (infMeasure k) (infCoeffA k) := by
  rw [infMeasure_def]
  exact TauCeti.representsHausdorffMoment_hausdorffMeasure (isCompletelyMonotoneSeq_infCoeffA k)

/-- For every infinite positive index `k`, `infMeasure k` is a Borel probability measure on
`unitInterval`. -/
theorem isProbabilityMeasure_infMeasure (k : ℕ → ℕ+) :
    IsProbabilityMeasure (infMeasure k) := by
  rw [infMeasure_def]
  exact (TauCeti.isProbabilityMeasure_hausdorffMeasure_iff
    (isCompletelyMonotoneSeq_infCoeffA k)).mpr (infCoeffA_zero k)

/-- The `n`-th Hausdorff moment of `infMeasure k` recovers `infCoeffA k n`. -/
theorem integral_pow_infMeasure (k : ℕ → ℕ+) (n : ℕ) :
    ∫ t : unitInterval, (t : ℝ) ^ n ∂(infMeasure k) = infCoeffA k n :=
  (representsHausdorffMoment_infMeasure k).integral_pow_eq n

/-- First-coefficient lower bound `2 ^ (-k 0) ≤ infCoeffA k 1` for every infinite index `k`. -/
theorem two_pow_neg_le_infCoeffA_one (k : ℕ → ℕ+) :
    (2 : ℝ)⁻¹ ^ (k 0 : ℕ) ≤ infCoeffA k 1 := by
  have hpre : infPrefix k (0 + 1) = [k 0] := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [infPrefix_length, Nat.zero_add, Nat.lt_one_iff] at hi
    subst hi
    simp
  have hval : coeffA (infPrefix k (0 + 1)) 1 = (2 : ℝ)⁻¹ ^ (k 0 : ℕ) := by
    rw [hpre, coeffA_singleton, one_div, inv_pow]
    norm_num
  rw [← hval]
  exact coeffA_prefix_le_infCoeffA k 0 1

/-- The first moment `∫ t : unitInterval, (t : ℝ) ∂(infMeasure k)` is strictly positive for every
infinite positive index `k`. -/
theorem integral_coe_infMeasure_pos (k : ℕ → ℕ+) :
    0 < ∫ t : unitInterval, (t : ℝ) ∂(infMeasure k) := by
  have hm := integral_pow_infMeasure k 1
  simp only [pow_one] at hm
  rw [hm]
  exact lt_of_lt_of_le (by positivity) (two_pow_neg_le_infCoeffA_one k)

private lemma tendstoLocallyUniformlyOn_finH_infPrefix_unitStieltjes_slitOne (k : ℕ → ℕ+) :
    TendstoLocallyUniformlyOn (fun r ↦ finH (infPrefix k (r + 1)))
      (Complex.unitStieltjesTransform (infMeasure k)) atTop slitOne := by
  have hprob_seq (r : ℕ) : IsProbabilityMeasure (sigmaMeasure (infPrefix k (r + 1))) :=
    isProbabilityMeasure_sigmaMeasure (infPrefix_succ_ne_nil k r)
  have hprob_inf : IsProbabilityMeasure (infMeasure k) := isProbabilityMeasure_infMeasure k
  have hmom : ∀ m : ℕ,
      Tendsto
        (fun r : ℕ ↦ ∫ t : unitInterval, (t : ℝ) ^ m ∂(sigmaMeasure (infPrefix k (r + 1))))
        atTop
        (𝓝 (∫ t : unitInterval, (t : ℝ) ^ m ∂(infMeasure k))) := by
    intro m
    have heq :
        (fun r : ℕ ↦ ∫ t : unitInterval, (t : ℝ) ^ m ∂(sigmaMeasure (infPrefix k (r + 1)))) =
          fun r : ℕ ↦ coeffA (infPrefix k (r + 1)) m :=
      funext fun r ↦
        (representsHausdorffMoment_sigmaMeasure (infPrefix_succ_ne_nil k r)).integral_pow_eq m
    rw [heq, integral_pow_infMeasure k m]
    exact tendsto_coeffA_infPrefix k m
  have hconv := tendstoLocallyUniformlyOn_unitStieltjesTransform_of_tendsto_moments hmom
  exact hconv.congr fun r z hz ↦
    (finH_eq_unitStieltjesTransform (infPrefix_succ_ne_nil k r) z hz).symm

/-- On `slitOne`, the infinite-depth shifted polylogarithm `infH k` coincides with the Stieltjes
transform `Complex.unitStieltjesTransform (infMeasure k)`. -/
theorem infH_eq_unitStieltjesTransform_slitOne (k : ℕ → ℕ+) :
    ∀ z ∈ slitOne, infH k z = Complex.unitStieltjesTransform (infMeasure k) z := by
  intro z hz
  have hne1 : z ≠ 1 := fun h ↦ by subst h; simp [mem_slitOne_iff] at hz
  rw [infH_of_ne_one k hne1]
  exact ((tendstoLocallyUniformlyOn_finH_infPrefix_unitStieltjes_slitOne k).tendsto_at
    hz).limUnder_eq

/-- On the entire cut plane `slitOne`, the prefix functions `finH (infPrefix k (r + 1))` converge
locally uniformly to `infH k`. -/
theorem tendstoLocallyUniformlyOn_finH_infPrefix_slitOne (k : ℕ → ℕ+) :
    TendstoLocallyUniformlyOn (fun r ↦ finH (infPrefix k (r + 1))) (infH k) atTop slitOne :=
  (tendstoLocallyUniformlyOn_finH_infPrefix_unitStieltjes_slitOne k).congr_right
    fun _ hz ↦ (infH_eq_unitStieltjesTransform_slitOne k _ hz).symm

/-- For every infinite positive index `k`, `infH k` belongs to the normalized Hausdorff–Stieltjes
class `InStieltjesT`. -/
theorem inStieltjesT_infH (k : ℕ → ℕ+) : InStieltjesT (infH k) := by
  have := isProbabilityMeasure_infMeasure k
  exact (inStieltjesT_unitStieltjesTransform (infMeasure k)).congr
    (infH_eq_unitStieltjesTransform_slitOne k)

/-- For every infinite positive index `k`, `infH k` is complex-differentiable on `slitOne`. -/
theorem differentiableOn_infH_slitOne (k : ℕ → ℕ+) :
    DifferentiableOn ℂ (infH k) slitOne :=
  (inStieltjesT_infH k).differentiableOn

/-- For every infinite positive index `k`, `infH k` is complex analytic on `slitOne`. -/
theorem analyticOnNhd_infH_slitOne (k : ℕ → ℕ+) :
    AnalyticOnNhd ℂ (infH k) slitOne :=
  (inStieltjesT_infH k).analyticOnNhd

/-- For every infinite positive index `k`, `infLi k` is complex-differentiable on `slitOne`. -/
theorem differentiableOn_infLi_slitOne (k : ℕ → ℕ+) :
    DifferentiableOn ℂ (infLi k) slitOne := by
  have hfun : infLi k = fun z ↦ z * infH k z := funext (infLi_def k)
  rw [hfun]
  exact differentiableOn_id.mul (differentiableOn_infH_slitOne k)

private lemma tendstoLocallyUniformlyOn_id_mul {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ}
    {f : ℂ → ℂ} {s : Set ℂ} (hF : TendstoLocallyUniformlyOn F f l s) :
    TendstoLocallyUniformlyOn (fun i z ↦ z * F i z) (fun z ↦ z * f z) l s := by
  rw [Metric.tendstoLocallyUniformlyOn_iff] at hF ⊢
  intro ε hε x hx
  let R : ℝ := ‖x‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨t, ht, H⟩ := hF (ε / R) (div_pos hε hR) x hx
  refine ⟨t ∩ Metric.ball x 1,
    inter_mem ht (nhdsWithin_le_nhds (Metric.ball_mem_nhds x zero_lt_one)),
    H.mono fun i hi y hy ↦ ?_⟩
  have hy_norm : ‖y‖ < R := by
    have hlt : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy.2
    have htr : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
    linarith
  calc dist (y * f y) (y * F i y) = ‖y * (f y - F i y)‖ := by rw [dist_eq_norm, mul_sub]
    _ = ‖y‖ * dist (f y) (F i y) := by rw [norm_mul, dist_eq_norm]
    _ ≤ R * dist (f y) (F i y) := mul_le_mul_of_nonneg_right hy_norm.le dist_nonneg
    _ < R * (ε / R) := mul_lt_mul_of_pos_left (hi y hy.1) hR
    _ = ε := mul_div_cancel₀ _ hR.ne'

/-- Prefix functions `finLi (infPrefix k (r + 1))` converge locally uniformly on `slitOne` to
`infLi k`. -/
theorem tendstoLocallyUniformlyOn_finLi_infPrefix_slitOne (k : ℕ → ℕ+) :
    TendstoLocallyUniformlyOn (fun r ↦ finLi (infPrefix k (r + 1))) (infLi k) atTop slitOne := by
  have hmul := tendstoLocallyUniformlyOn_id_mul (tendstoLocallyUniformlyOn_finH_infPrefix_slitOne k)
  simpa only [fun r ↦ funext (finLi_def (infPrefix k (r + 1))), funext (infLi_def k)] using hmul

/-- Prefix functions `finLi (infPrefix k (r + 1))` converge locally uniformly on `halfPlaneD` to
`infLi k`. -/
theorem tendstoLocallyUniformlyOn_finLi_infPrefix_halfPlaneD (k : ℕ → ℕ+) :
    TendstoLocallyUniformlyOn
      (fun r ↦ finLi (infPrefix k (r + 1))) (infLi k) atTop halfPlaneD :=
  (tendstoLocallyUniformlyOn_finLi_infPrefix_slitOne k).mono halfPlaneD_subset_slitOne

end InfiniteMeasureAndStieltjes

/-! ### 3. Main Complete Monotonicity and Univalence Theorem (`Theorem \ref{cm}`) -/

section TheoremCM

/-- For any nonempty finite index `k`, the density measure `sigmaMeasure k` equals the canonical
Hausdorff measure `TauCeti.hausdorffMeasure (coeffA k)`. -/
theorem sigmaMeasure_eq_hausdorffMeasure {k : List ℕ+} (hk : k ≠ []) :
    sigmaMeasure k = TauCeti.hausdorffMeasure (coeffA k) :=
  TauCeti.eq_hausdorffMeasure (sigmaMeasure k) (representsHausdorffMoment_sigmaMeasure hk)

/-- For any nonempty finite index `k`, `finLi k` is holomorphic on `slitOne`. -/
theorem differentiableOn_finLi_slitOne (k : List ℕ+) :
    DifferentiableOn ℂ (finLi k) slitOne := by
  have hfun : finLi k = fun z ↦ z * finH k z := funext (finLi_def k)
  rw [hfun]
  exact differentiableOn_id.mul (differentiableOn_finH_slitOne k)

/-- On `unitDiscU`, `∑' n, (coeffA k n : ℂ) * z ^ (n + 1)` has sum `finLi k z`. -/
theorem hasSum_finLi_ball {k : List ℕ+} (hk : k ≠ []) {z : ℂ} (hz : z ∈ unitDiscU) :
    HasSum (fun n : ℕ ↦ (coeffA k n : ℂ) * z ^ (n + 1)) (finLi k z) := by
  rw [finLi_def]
  refine ((hasSum_finH_ball hk hz).mul_left z).congr_fun fun n ↦ ?_
  rw [pow_succ']
  ring

/-- On `unitDiscU`, `∑' n, (infCoeffA k n : ℂ) * z ^ (n + 1)` has sum `infLi k z`. -/
theorem hasSum_infLi_ball (k : ℕ → ℕ+) {z : ℂ} (hz : z ∈ unitDiscU) :
    HasSum (fun n : ℕ ↦ (infCoeffA k n : ℂ) * z ^ (n + 1)) (infLi k z) := by
  rw [infLi_def]
  refine ((hasSum_infH_ball k hz).mul_left z).congr_fun fun n ↦ ?_
  rw [pow_succ']
  ring

/-- **Theorem `\ref{cm}` (i)**: for every nonempty finite index `k`, `coeffA k` is completely
monotone with `coeffA k 0 = 1`, sums to `finH k z` on `unitDiscU`, and `finH k ∈ InStieltjesT`. -/
theorem thm_cm_i {k : List ℕ+} (hk : k ≠ []) :
    TauCeti.IsCompletelyMonotoneSeq (coeffA k) ∧
      coeffA k 0 = 1 ∧
      (∀ z ∈ unitDiscU, HasSum (fun n : ℕ ↦ (coeffA k n : ℂ) * z ^ n) (finH k z)) ∧
      InStieltjesT (finH k) :=
  ⟨isCompletelyMonotoneSeq_coeffA hk, coeffA_zero hk,
    fun _ hz ↦ hasSum_finH_ball hk hz, inStieltjesT_finH hk⟩

/-- **Theorem `\ref{cm}` (ii)**: for every nonempty finite index `k`, `finLi k` extends
holomorphically to `slitOne` and is univalent on `halfPlaneD`. -/
theorem thm_cm_ii {k : List ℕ+} (hk : k ≠ []) :
    DifferentiableOn ℂ (finLi k) slitOne ∧ InjOn (finLi k) halfPlaneD := by
  have heq : ∀ z ∈ slitOne,
      finLi k z = z * Complex.unitStieltjesTransform (TauCeti.hausdorffMeasure (coeffA k)) z := by
    intro z hz
    rw [finLi_def, finH_eq_unitStieltjesTransform hk z hz, sigmaMeasure_eq_hausdorffMeasure hk]
  have hw := wirths_theorem (isCompletelyMonotoneSeq_coeffA hk) (coeffA_zero hk)
  refine ⟨differentiableOn_finLi_slitOne k, fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_⟩
  have h₁ := heq z₁ (halfPlaneD_subset_slitOne hz₁)
  have h₂ := heq z₂ (halfPlaneD_subset_slitOne hz₂)
  exact hw.2.2 hz₁ hz₂ (by simpa only [← h₁, ← h₂] using hEq)

/-- **Theorem `\ref{cm}` (iii)**: for every nonempty finite index `k`, `finH k` extends
holomorphically to `slitOne` and is univalent on `halfPlaneD`. -/
theorem thm_cm_iii {k : List ℕ+} (hk : k ≠ []) :
    DifferentiableOn ℂ (finH k) slitOne ∧ InjOn (finH k) halfPlaneD := by
  have := isProbabilityMeasure_sigmaMeasure hk
  have hpos : 0 < ∫ t : unitInterval, (t : ℝ) ∂(sigmaMeasure k) := by
    have hm := (representsHausdorffMoment_sigmaMeasure hk).integral_pow_eq 1
    simp only [pow_one] at hm
    rw [hm]
    exact coeffA_pos hk 1
  have hinj := shiftedUnivalent (sigmaMeasure k) hpos
  refine ⟨differentiableOn_finH_slitOne k, fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_⟩
  have h₁ := finH_eq_unitStieltjesTransform hk z₁ (halfPlaneD_subset_slitOne hz₁)
  have h₂ := finH_eq_unitStieltjesTransform hk z₂ (halfPlaneD_subset_slitOne hz₂)
  exact hinj hz₁ hz₂ (by simpa only [← h₁, ← h₂] using hEq)

/-- **Theorem `\ref{cm}` (iv)**: for every infinite index `k : ℕ → ℕ+`, the prefix functions
`finLi (infPrefix k (r + 1))` and `finH (infPrefix k (r + 1))` converge locally uniformly on
`halfPlaneD` to `infLi k` and `infH k`, both `infLi k` and `infH k` are univalent on
`halfPlaneD`, and `infH k ∈ InStieltjesT`. -/
theorem thm_cm_iv (k : ℕ → ℕ+) :
    TendstoLocallyUniformlyOn (fun r ↦ finLi (infPrefix k (r + 1))) (infLi k) atTop halfPlaneD ∧
      TendstoLocallyUniformlyOn (fun r ↦ finH (infPrefix k (r + 1))) (infH k) atTop halfPlaneD ∧
      InjOn (infLi k) halfPlaneD ∧
      InjOn (infH k) halfPlaneD ∧
      InStieltjesT (infH k) := by
  have := isProbabilityMeasure_infMeasure k
  have hinjH_tr := shiftedUnivalent (infMeasure k) (integral_coe_infMeasure_pos k)
  have hw := wirths_theorem (isCompletelyMonotoneSeq_infCoeffA k) (infCoeffA_zero k)
  refine ⟨tendstoLocallyUniformlyOn_finLi_infPrefix_halfPlaneD k,
    tendstoLocallyUniformlyOn_finH_infPrefix_halfPlaneD k, ?_, ?_, inStieltjesT_infH k⟩
  · intro z₁ hz₁ z₂ hz₂ hEq
    have h₁ : infLi k z₁ =
        z₁ * Complex.unitStieltjesTransform (TauCeti.hausdorffMeasure (infCoeffA k)) z₁ := by
      rw [infLi_def, infH_eq_unitStieltjesTransform_slitOne k z₁ (halfPlaneD_subset_slitOne hz₁),
        infMeasure_def]
    have h₂ : infLi k z₂ =
        z₂ * Complex.unitStieltjesTransform (TauCeti.hausdorffMeasure (infCoeffA k)) z₂ := by
      rw [infLi_def, infH_eq_unitStieltjesTransform_slitOne k z₂ (halfPlaneD_subset_slitOne hz₂),
        infMeasure_def]
    exact hw.2.2 hz₁ hz₂ (by simpa only [← h₁, ← h₂] using hEq)
  · intro z₁ hz₁ z₂ hz₂ hEq
    have h₁ := infH_eq_unitStieltjesTransform_slitOne k z₁ (halfPlaneD_subset_slitOne hz₁)
    have h₂ := infH_eq_unitStieltjesTransform_slitOne k z₂ (halfPlaneD_subset_slitOne hz₂)
    exact hinjH_tr hz₁ hz₂ (by simpa only [← h₁, ← h₂] using hEq)

/-- Standalone univalence of `finLi k` on `halfPlaneD` for nonempty `k`. -/
theorem finLi_injOn_halfPlaneD {k : List ℕ+} (hk : k ≠ []) :
    InjOn (finLi k) halfPlaneD :=
  (thm_cm_ii hk).2

/-- Standalone univalence of `finH k` on `halfPlaneD` for nonempty `k`. -/
theorem finH_injOn_halfPlaneD {k : List ℕ+} (hk : k ≠ []) :
    InjOn (finH k) halfPlaneD :=
  (thm_cm_iii hk).2

/-- Standalone univalence of `infLi k` on `halfPlaneD` for any infinite index `k`. -/
theorem infLi_injOn_halfPlaneD (k : ℕ → ℕ+) :
    InjOn (infLi k) halfPlaneD :=
  (thm_cm_iv k).2.2.1

/-- Standalone univalence of `infH k` on `halfPlaneD` for any infinite index `k`. -/
theorem infH_injOn_halfPlaneD (k : ℕ → ℕ+) :
    InjOn (infH k) halfPlaneD :=
  (thm_cm_iv k).2.2.2.1

/-- Combined statement of **Theorem `\ref{cm}`** (parts (i)–(iv)). -/
theorem thm_cm :
    (∀ {k : List ℕ+}, k ≠ [] →
      TauCeti.IsCompletelyMonotoneSeq (coeffA k) ∧
        coeffA k 0 = 1 ∧
        (∀ z ∈ unitDiscU, HasSum (fun n : ℕ ↦ (coeffA k n : ℂ) * z ^ n) (finH k z)) ∧
        InStieltjesT (finH k)) ∧
    (∀ {k : List ℕ+}, k ≠ [] →
      DifferentiableOn ℂ (finLi k) slitOne ∧ InjOn (finLi k) halfPlaneD) ∧
    (∀ {k : List ℕ+}, k ≠ [] →
      DifferentiableOn ℂ (finH k) slitOne ∧ InjOn (finH k) halfPlaneD) ∧
    (∀ k : ℕ → ℕ+,
      TendstoLocallyUniformlyOn (fun r ↦ finLi (infPrefix k (r + 1))) (infLi k) atTop halfPlaneD ∧
      TendstoLocallyUniformlyOn (fun r ↦ finH (infPrefix k (r + 1))) (infH k) atTop halfPlaneD ∧
      InjOn (infLi k) halfPlaneD ∧ InjOn (infH k) halfPlaneD ∧ InStieltjesT (infH k)) :=
  ⟨fun hk ↦ thm_cm_i hk, fun hk ↦ thm_cm_ii hk, fun hk ↦ thm_cm_iii hk, thm_cm_iv⟩

end TheoremCM

end Papers.arxiv_2609_03653

end
