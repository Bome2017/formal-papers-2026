module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Jasper, Xianfu Wang, "On a
   Non-Prox-Regularity Example by Rockafellar and Wets", arXiv:2609.23279,
   https://arxiv.org/abs/2609.23279. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23279.Basic

import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Locally Lipschitz Proximal Mappings Without Prox-Regularity

Sufficient conditions under which a right-continuous-at-zero function `f : ℝ → ℝ` bounded below by
`C |x|` with derivative oscillating between `-∞` and `+∞` as `x → 0⁺` has a locally Lipschitz
proximal mapping (`P_λ f(x) = {0}` and `e_λ f(x) = x^2 / (2λ)` for `|x| < Cλ`) and full limiting
subdifferential `∂ f(0) = ℝ`, yet fails to be prox-regular at `0` for `0`; together with the
explicit family `f_{m,n}(x) = |x|(m + sin(1/(nx)))` (`m > 1`, `n ≠ 0`) and a counterexample
demonstrating that right-continuity at `0` is necessary in Theorem 4.1.

## Main declarations

- `Papers.arxiv_2609_23279.moreauYosidaResolvent_eq_singleton_zero_of_abs_lt`,
  `Papers.arxiv_2609_23279.moreauYosida_eq_of_abs_lt`,
  `Papers.arxiv_2609_23279.isLipschitzSetValuedOn_moreauYosidaResolvent_ball`,
  `Papers.arxiv_2609_23279.hasDerivAt_toReal_moreauYosida_of_abs_lt`.
- `Papers.arxiv_2609_23279.Icc_subset_innerFrechetSubdiff_zero`,
  `Papers.arxiv_2609_23279.innerLimitingSubdiff_zero_eq_univ`,
  `Papers.arxiv_2609_23279.not_isProxRegularAtFor_zero_zero`.
- `Papers.arxiv_2609_23279.jasperWangFun`,
  `Papers.arxiv_2609_23279.jasperWangFun_example`.
- `Papers.arxiv_2609_23279.discontinuousOscillatingFun`,
  `Papers.arxiv_2609_23279.discontinuousOscillatingFun_isProxRegularAtFor`.

## Source correspondence

Anchored to Section 4 of `main.tex`
(`arXiv:2609.23279`):

- Theorem 4.1(a):
  `moreauYosidaResolvent_eq_singleton_zero_of_abs_lt`, `moreauYosida_eq_of_abs_lt`,
  `isLipschitzSetValuedOn_moreauYosidaResolvent_ball`, `hasDerivAt_toReal_moreauYosida_of_abs_lt`.
- Theorem 4.1(b): `Icc_subset_innerFrechetSubdiff_zero`,
  `innerLimitingSubdiff_zero_eq_univ`.
- Theorem 4.1(c): `not_isProxRegularAtFor_zero_zero`.
- Example 4.2: `jasperWangFun`, `jasperWangFun_example`.

## Formalization Notes

In Theorem 4.1, hypotheses `(i)`–`(iii)` omit right-continuity of `f`
at `0`, which is used in the proof (`x^ν \xrightarrow[f]{} 0` and `f(x^ν) < ε` along
`x^ν → 0⁺`). Without right-continuity at `0`, `discontinuousOscillatingFun` satisfies `(i)`–`(iii)`
yet is prox-regular at `0` for `0` (`discontinuousOscillatingFun_isProxRegularAtFor`). Adding
minimal right-continuity `ContinuousWithinAt f (Set.Ioi 0) 0` restores Theorem 4.1(b)–(c).
-/

public section

open Filter Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2609_23279

/-! ### Proximal Mapping, Subdifferentials, and Non-Prox-Regularity (Theorem 4.1) -/

section NotProxRegularTheorem

/-- **Proximal mapping near the origin** (Theorem 4.1(a), first part): if `f : ℝ → ℝ` satisfies
`f 0 = 0` and `C * |x| ≤ f x` for all `x` with `C > 0`, then for any `τ > 0` and `|x| < C * τ`,
`TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) τ x = {0}`. -/
theorem moreauYosidaResolvent_eq_singleton_zero_of_abs_lt {f : ℝ → ℝ} (hf0 : f 0 = 0)
    {C : ℝ} (hC : 0 < C) (hbound : ∀ x : ℝ, C * |x| ≤ f x)
    {τ : ℝ≥0} (hτ : 0 < τ) {x : ℝ} (hx : |x| < C * (τ : ℝ)) :
    TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) τ x = {0} := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  have hstrict : ∀ w : ℝ, w ≠ 0 →
      f 0 + (x - 0) ^ 2 / (2 * (τ : ℝ)) < f w + (x - w) ^ 2 / (2 * (τ : ℝ)) := by
    intro w hw
    rw [hf0, sub_zero, zero_add]
    have hw_abs_pos : 0 < |w| := abs_pos.2 hw
    have hw_sq_pos : 0 < w ^ 2 := sq_pos_of_ne_zero hw
    have hwx_le : w * x ≤ |w| * |x| := by
      rw [← abs_mul]
      exact le_abs_self (w * x)
    have hwx_lt : |w| * |x| < |w| * (C * (τ : ℝ)) :=
      mul_lt_mul_of_pos_left hx hw_abs_pos
    have hnum : x ^ 2 < 2 * (τ : ℝ) * (C * |w|) + (x - w) ^ 2 := by
      nlinarith
    have hdiv : x ^ 2 / (2 * (τ : ℝ)) < C * |w| + (x - w) ^ 2 / (2 * (τ : ℝ)) := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul : (C * |w| + (x - w) ^ 2 / (2 * (τ : ℝ))) * (2 * (τ : ℝ)) =
          2 * (τ : ℝ) * (C * |w|) + (x - w) ^ 2 := by
        field_simp [hτ_pos.ne']
      linarith
    linarith [hbound w]
  rw [Set.eq_singleton_iff_unique_mem]
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [mem_moreauYosidaResolvent_coe_real_iff hτ]
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · exact le_rfl
    · exact (hstrict z hz).le
  · by_contra hw0
    have hopt := (mem_moreauYosidaResolvent_coe_real_iff hτ).1 hw 0
    exact not_lt_of_ge hopt (hstrict w hw0)

/-- **Moreau envelope near the origin** (Theorem 4.1(a), second part): under the hypotheses of
`moreauYosidaResolvent_eq_singleton_zero_of_abs_lt`, `TauCeti.moreauYosida` equals
`((x ^ 2 / (2 * τ) : ℝ) : EReal)` for `|x| < C * τ`. -/
theorem moreauYosida_eq_of_abs_lt {f : ℝ → ℝ} (hf0 : f 0 = 0)
    {C : ℝ} (hC : 0 < C) (hbound : ∀ x : ℝ, C * |x| ≤ f x)
    {τ : ℝ≥0} (hτ : 0 < τ) {x : ℝ} (hx : |x| < C * (τ : ℝ)) :
    TauCeti.moreauYosida (fun z ↦ (f z : EReal)) τ x =
      ((x ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
  have hmem0 : (0 : ℝ) ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) τ x := by
    rw [moreauYosidaResolvent_eq_singleton_zero_of_abs_lt hf0 hC hbound hτ hx]
    exact Set.mem_singleton 0
  refine le_antisymm ?_ ?_
  · have hle := TauCeti.moreauYosida_le (fun z ↦ (f z : EReal)) τ (edist_ne_top x 0)
    rw [hf0, EReal.coe_zero, zero_add, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      Real.dist_eq, sub_zero, sq_abs] at hle
    exact hle
  · refine TauCeti.le_moreauYosida_iff.2 fun z _ ↦ ?_
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, Real.dist_eq, sq_abs,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hopt := (mem_moreauYosidaResolvent_coe_real_iff hτ).1 hmem0 z
    rw [hf0, sub_zero, zero_add] at hopt
    exact hopt

/-- **Lipschitz continuity of the proximal mapping on `Metric.ball 0 (C * τ)`** (Theorem 4.1(a),
consequence). -/
theorem isLipschitzSetValuedOn_moreauYosidaResolvent_ball {f : ℝ → ℝ} (hf0 : f 0 = 0)
    {C : ℝ} (hC : 0 < C) (hbound : ∀ x : ℝ, C * |x| ≤ f x)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    IsLipschitzSetValuedOn
      (TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) τ)
      (Metric.ball (0 : ℝ) (C * (τ : ℝ))) := by
  refine ⟨fun x hx ↦ ?_, 1, zero_lt_one, fun x hx x' hx' y hy ↦ ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    rw [moreauYosidaResolvent_eq_singleton_zero_of_abs_lt hf0 hC hbound hτ hx]
    exact ⟨Set.singleton_nonempty 0, isClosed_singleton⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx hx'
    rw [moreauYosidaResolvent_eq_singleton_zero_of_abs_lt hf0 hC hbound hτ hx'] at hy
    rw [moreauYosidaResolvent_eq_singleton_zero_of_abs_lt hf0 hC hbound hτ hx]
    rcases Set.mem_singleton_iff.1 hy with rfl
    refine Set.mem_add.2 ⟨0, Set.mem_singleton 0, 0, ?_, zero_add 0⟩
    refine ⟨0, ?_, smul_zero _⟩
    rw [Metric.mem_ball, dist_self]
    exact zero_lt_one

/-- **Differentiability of the Moreau envelope on `Metric.ball 0 (C * τ)`** (Theorem 4.1(a),
consequence): `d/dx (e_τ f(x)) = x / τ` for `|x| < C * τ`. -/
theorem hasDerivAt_toReal_moreauYosida_of_abs_lt {f : ℝ → ℝ} (hf0 : f 0 = 0)
    {C : ℝ} (hC : 0 < C) (hbound : ∀ x : ℝ, C * |x| ≤ f x)
    {τ : ℝ≥0} (hτ : 0 < τ) {x : ℝ} (hx : |x| < C * (τ : ℝ)) :
    HasDerivAt
      (fun y : ℝ ↦ (TauCeti.moreauYosida (fun z ↦ (f z : EReal)) τ y).toReal)
      (x / (τ : ℝ)) x := by
  have hev :
      (fun y : ℝ ↦ (TauCeti.moreauYosida (fun z ↦ (f z : EReal)) τ y).toReal) =ᶠ[𝓝 x]
        fun y : ℝ ↦ y ^ 2 / (2 * (τ : ℝ)) := by
    have hball : Metric.ball (0 : ℝ) (C * (τ : ℝ)) ∈ 𝓝 x :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, Real.dist_eq] using hx)
    filter_upwards [hball] with y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    rw [moreauYosida_eq_of_abs_lt hf0 hC hbound hτ hy, EReal.toReal_coe]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hdiv := hsq.div_const (2 * (τ : ℝ))
  have hτ_ne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hτ).ne'
  convert hdiv using 1
  field_simp [hτ_ne]

/-- **Regular subdifferential at `0` contains `[-C, C]`** (Theorem 4.1(b), first part). -/
theorem Icc_subset_innerFrechetSubdiff_zero {f : ℝ → ℝ} (hf0 : f 0 = 0)
    {C : ℝ} (hbound : ∀ x : ℝ, C * |x| ≤ f x) :
    Set.Icc (-C) C ⊆ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) 0 := by
  intro v hv
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and,
    EReal.toReal_coe, hf0, sub_zero, zero_add, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, EReal.coe_le_coe_iff]
  intro ε hε
  refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
  have hv_abs : |v| ≤ C := abs_le.2 hv
  have hvy : y * v ≤ C * |y| := by
    calc y * v ≤ |y * v| := le_abs_self _
      _ = |y| * |v| := abs_mul y v
      _ ≤ |y| * C := mul_le_mul_of_nonneg_left hv_abs (abs_nonneg y)
      _ = C * |y| := mul_comm _ _
  have hε_nn : 0 ≤ ε * |y| := mul_nonneg hε.le (abs_nonneg y)
  linarith [hbound y]

private lemma exists_seq_Ioo_deriv_eq_of_limsup_top_liminf_bot {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hdiff : DifferentiableOn ℝ f (Set.Ioo 0 a))
    (hlimsup : Filter.limsup (fun x : ℝ ↦ ((deriv f x : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) = ⊤)
    (hliminf : Filter.liminf (fun x : ℝ ↦ ((deriv f x : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) = ⊥)
    (v : ℝ) :
    ∃ u : ℕ → ℝ, (∀ k : ℕ, u k ∈ Set.Ioo 0 a ∧ u k < 1 / ((k : ℝ) + 1) ∧ deriv f (u k) = v) := by
  have hex_k : ∀ k : ℕ,
      ∃ u ∈ Set.Ioo 0 a, u < 1 / ((k : ℝ) + 1) ∧ deriv f u = v := by
    intro k
    let r : ℝ := min a (1 / ((k : ℝ) + 1))
    have hr : 0 < r := lt_min ha (by positivity)
    have hfreq_gt : ∃ᶠ x : ℝ in 𝓝[>] (0 : ℝ), v < deriv f x := by
      rw [Filter.Frequently]
      intro hev
      have hle :
          Filter.limsup (fun x : ℝ ↦ ((deriv f x : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤ (v : EReal) := by
        apply Filter.limsup_le_of_le (α := EReal)
        filter_upwards [hev] with x hx
        push Not at hx
        exact EReal.coe_le_coe_iff.2 hx
      rw [hlimsup] at hle
      exact not_le_of_gt (EReal.coe_lt_top v) hle
    have hfreq_lt : ∃ᶠ x : ℝ in 𝓝[>] (0 : ℝ), deriv f x < v := by
      rw [Filter.Frequently]
      intro hev
      have hge :
          (v : EReal) ≤ Filter.liminf (fun x : ℝ ↦ ((deriv f x : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) := by
        apply Filter.le_liminf_of_le (α := EReal)
        filter_upwards [hev] with x hx
        push Not at hx
        exact EReal.coe_le_coe_iff.2 hx
      rw [hliminf] at hge
      exact not_le_of_gt (EReal.bot_lt_coe v) hge
    obtain ⟨x₂, hx₂_gt, hx₂_mem⟩ := (hfreq_gt.and_eventually (Ioo_mem_nhdsGT hr)).exists
    obtain ⟨x₁, hx₁_lt, hx₁_mem⟩ := (hfreq_lt.and_eventually (Ioo_mem_nhdsGT hr)).exists
    have hsub_a : Set.Ioo 0 r ⊆ Set.Ioo 0 a := Set.Ioo_subset_Ioo_right (min_le_left _ _)
    have hord := ordConnected_Ioo.image_deriv
      (fun x hx ↦ (hdiff x (hsub_a hx)).differentiableAt (isOpen_Ioo.mem_nhds (hsub_a hx)))
    obtain ⟨u, hu_mem, hu_deriv⟩ := hord.out
      (Set.mem_image_of_mem (deriv f) hx₁_mem)
      (Set.mem_image_of_mem (deriv f) hx₂_mem)
      ⟨hx₁_lt.le, hx₂_gt.le⟩
    exact ⟨u, hsub_a hu_mem, hu_mem.2.trans_le (min_le_right _ _), hu_deriv⟩
  choose u hu_mem hu_lt hu_deriv using hex_k
  exact ⟨u, fun k ↦ ⟨hu_mem k, hu_lt k, hu_deriv k⟩⟩

/-- **Limiting subdifferential at `0` is all of `ℝ`** (Theorem 4.1(b), second part): if
`f : ℝ → ℝ` is right-continuous at `0` with `f 0 = 0`, differentiable on `(0, a)` (`a > 0`), and
has `limsup_{x → 0⁺} deriv f x = ⊤` and `liminf_{x → 0⁺} deriv f x = ⊥`, then
`VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) 0 = Set.univ`. -/
theorem innerLimitingSubdiff_zero_eq_univ {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_cont : ContinuousWithinAt f (Set.Ioi 0) 0) {a : ℝ} (ha : 0 < a)
    (hdiff : DifferentiableOn ℝ f (Set.Ioo 0 a))
    (hlimsup : Filter.limsup (fun x : ℝ ↦ ((deriv f x : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) = ⊤)
    (hliminf : Filter.liminf (fun x : ℝ ↦ ((deriv f x : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) = ⊥) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) 0 = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true]
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq]
  obtain ⟨u, hu⟩ := exists_seq_Ioo_deriv_eq_of_limsup_top_liminf_bot ha hdiff hlimsup hliminf v
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hu k).1.1.le) (fun k ↦ (hu k).2.1.le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hu_within : Tendsto u atTop (𝓝[Set.Ioi 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
      (Eventually.of_forall fun k ↦ (hu k).1.1)
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u, fun _ ↦ v, fun k ↦ ?_, hu_tendsto, ?_,
    tendsto_const_nhds⟩
  · have hder : HasDerivAt f v (u k) := by
      rw [← (hu k).2.2]
      exact ((hdiff (u k) (hu k).1).differentiableAt (isOpen_Ioo.mem_nhds (hu k).1)).hasDerivAt
    rw [hasDerivAt_innerFrechetSubdiff_coe_eq_singleton hder]
    exact Set.mem_singleton v
  · have hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f 0)) := hf_cont.tendsto.comp hu_within
    simpa [hf0] using hfu

/-- **Failure of prox-regularity at `0` for `0`** (Theorem 4.1(c)): under the hypotheses of
`innerLimitingSubdiff_zero_eq_univ` together with `C * |x| ≤ f x` (`C > 0`), `f` is not
prox-regular at `0` for `0`. -/
theorem not_isProxRegularAtFor_zero_zero {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_cont : ContinuousWithinAt f (Set.Ioi 0) 0) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x : ℝ, C * |x| ≤ f x) {a : ℝ} (ha : 0 < a)
    (hdiff : DifferentiableOn ℝ f (Set.Ioo 0 a))
    (hlimsup : Filter.limsup (fun x : ℝ ↦ ((deriv f x : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) = ⊤)
    (hliminf : Filter.liminf (fun x : ℝ ↦ ((deriv f x : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) = ⊥) :
    ¬ VariationalAnalysis.IsProxRegularAtFor (fun z ↦ (f z : EReal)) 0 0 := by
  intro hpr
  rcases hpr with ⟨_, _, ε, hε, r, hr, hquad⟩
  obtain ⟨u, hu⟩ := exists_seq_Ioo_deriv_eq_of_limsup_top_liminf_bot ha hdiff hlimsup hliminf 0
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hu k).1.1.le) (fun k ↦ (hu k).2.1.le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hu_within : Tendsto u atTop (𝓝[Set.Ioi 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
      (Eventually.of_forall fun k ↦ (hu k).1.1)
  have hfu_tendsto : Tendsto (f ∘ u) atTop (𝓝 0) := by
    simpa [hf0] using hf_cont.tendsto.comp hu_within
  let B : ℝ := min ε (2 * C / (r + 1))
  have hB : 0 < B := lt_min hε (by positivity)
  obtain ⟨k, hk_u, hk_fu⟩ :=
    ((hu_tendsto.eventually (Iio_mem_nhds hB)).and
      (hfu_tendsto.eventually (Iio_mem_nhds hε))).exists
  have huk_pos : 0 < u k := (hu k).1.1
  have huk_lt_ε : u k < ε := hk_u.trans_le (min_le_left _ _)
  have huk_lt_C : u k < 2 * C / (r + 1) := hk_u.trans_le (min_le_right _ _)
  have huk_ball : u k ∈ Metric.closedBall (0 : ℝ) ε := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos huk_pos]
    exact huk_lt_ε.le
  have h0_sub :
      (0 : ℝ) ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) (u k) := by
    apply VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff
    have hder : HasDerivAt f 0 (u k) := by
      rw [← (hu k).2.2]
      exact ((hdiff (u k) (hu k).1).differentiableAt (isOpen_Ioo.mem_nhds (hu k).1)).hasDerivAt
    rw [hasDerivAt_innerFrechetSubdiff_coe_eq_singleton hder]
    exact Set.mem_singleton 0
  have hineq := hquad (u k) huk_ball (0 : ℝ) (Metric.mem_closedBall_self hε.le)
    (by
      simp only [EReal.toReal_coe, hf0, zero_add, EReal.coe_le_coe_iff]
      exact hk_fu.le)
    0 ⟨h0_sub, Metric.mem_closedBall_self hε.le⟩
  simp only [EReal.toReal_coe, inner_zero_left, zero_sub, Real.norm_eq_abs, abs_neg,
    abs_of_pos huk_pos, hf0, EReal.coe_le_coe_iff] at hineq
  have hlow : C * u k ≤ f (u k) := by
    simpa [abs_of_pos huk_pos] using hbound (u k)
  have hquad_le : C * u k ≤ (r / 2) * (u k) ^ 2 := by linarith
  have hC_le : C ≤ (r / 2) * u k := by
    have h1 : C * u k ≤ ((r / 2) * u k) * u k := by
      linarith [show (r / 2) * (u k) ^ 2 = ((r / 2) * u k) * u k by ring]
    exact (mul_le_mul_iff_left₀ huk_pos).1 h1
  have hr_lt : (r / 2) * u k < C := by
    have h1 : u k * (r + 1) < 2 * C := (lt_div_iff₀ (by positivity)).1 huk_lt_C
    nlinarith
  linarith

end NotProxRegularTheorem

/-! ### Explicit Corrected Family of Non-Prox-Regular Examples (Example 4.2) -/

section ExplicitExample

/-- The Jasper–Wang family `f_{m,n}(x) = |x| (m + sin(1 / (n x)))` for `x ≠ 0` and `f_{m,n}(0) = 0`
(Example 4.2). -/
noncomputable def jasperWangFun (m n x : ℝ) : ℝ :=
  if x = 0 then 0 else |x| * (m + Real.sin (1 / (n * x)))

/-- Value of `jasperWangFun` at `0`. -/
@[simp] theorem jasperWangFun_zero (m n : ℝ) : jasperWangFun m n 0 = 0 := by
  simp [jasperWangFun]

/-- Evaluation of `jasperWangFun` away from `0`. -/
theorem jasperWangFun_of_ne_zero (m n : ℝ) {x : ℝ} (hx : x ≠ 0) :
    jasperWangFun m n x = |x| * (m + Real.sin (1 / (n * x))) := by
  simp [jasperWangFun, hx]

/-- Continuity of `jasperWangFun m n` at `0`. -/
theorem continuousAt_jasperWangFun_zero (m n : ℝ) : ContinuousAt (jasperWangFun m n) 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := |m| + 2
  have hM : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM, fun x hx ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hx
  rw [jasperWangFun_zero, Real.dist_eq, sub_zero]
  by_cases hx0 : x = 0
  · subst hx0; simpa using hε
  · rw [jasperWangFun_of_ne_zero m n hx0, abs_mul, abs_abs]
    have hfac : |m + Real.sin (1 / (n * x))| ≤ M := by
      have h1 : |m + Real.sin (1 / (n * x))| ≤ |m| + |Real.sin (1 / (n * x))| := abs_add_le _ _
      have h2 : |Real.sin (1 / (n * x))| ≤ 1 := Real.abs_sin_le_one _
      dsimp [M]
      linarith
    calc |x| * |m + Real.sin (1 / (n * x))| ≤ |x| * M :=
          mul_le_mul_of_nonneg_left hfac (abs_nonneg x)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right hx hM
      _ = ε := div_mul_cancel₀ ε hM.ne'

/-- Lower linear bound `f_{m,n}(x) ≥ (m - 1) |x|`. -/
theorem sub_one_mul_abs_le_jasperWangFun (m n x : ℝ) :
    (m - 1) * |x| ≤ jasperWangFun m n x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [jasperWangFun_of_ne_zero m n hx]
    have hsin : -1 ≤ Real.sin (1 / (n * x)) := Real.neg_one_le_sin _
    have hmul : |x| * (m - 1) ≤ |x| * (m + Real.sin (1 / (n * x))) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg x)
    linarith [show |x| * (m - 1) = (m - 1) * |x| by ring]

/-- Derivative of `jasperWangFun m n` for `x > 0` and `n ≠ 0` (Example 4.2). -/
theorem hasDerivAt_jasperWangFun_of_pos {m n x : ℝ} (hn : n ≠ 0) (hx : 0 < x) :
    HasDerivAt (jasperWangFun m n)
      (-(Real.cos (1 / (n * x)) / (n * x)) + Real.sin (1 / (n * x)) + m) x := by
  have hev : jasperWangFun m n =ᶠ[𝓝 x] fun y ↦ y * (m + Real.sin (1 / (n * y))) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [jasperWangFun_of_ne_zero m n hy.ne', abs_of_pos hy]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hnx : n * x ≠ 0 := mul_ne_zero hn hx.ne'
  have hinv : HasDerivAt (fun y : ℝ ↦ 1 / (n * y)) (-n / (n * x) ^ 2) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ n * y) n x := by
      simpa using (hasDerivAt_id x).const_mul n
    convert (hasDerivAt_const x (1 : ℝ)).div hlin hnx using 1
    ring
  have hsin : HasDerivAt (fun y : ℝ ↦ m + Real.sin (1 / (n * y)))
      (Real.cos (1 / (n * x)) * (-n / (n * x) ^ 2)) x :=
    (hinv.sin).const_add m
  have hprod := (hasDerivAt_id x).mul hsin
  have hfun : (id * fun y : ℝ ↦ m + Real.sin (1 / (n * y))) =
      fun y : ℝ ↦ y * (m + Real.sin (1 / (n * y))) := rfl
  rw [hfun] at hprod
  convert hprod using 1
  dsimp only [id_eq]
  field_simp [hn, hx.ne']
  ring

private lemma filter_limsup_coe_eq_top_of_forall_exists {f : ℝ → ℝ}
    (hex : ∀ M : ℝ, ∀ δ > (0 : ℝ), ∃ x ∈ Set.Ioo (0 : ℝ) δ, M ≤ f x) :
    Filter.limsup (fun x : ℝ ↦ (f x : EReal)) (𝓝[>] (0 : ℝ)) = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun z hz ↦ ?_
  induction z using EReal.rec with
  | bot =>
    refine bot_lt_iff_ne_bot.2 fun hbot ↦ ?_
    have hle : (0 : EReal) ≤ Filter.limsup (fun x : ℝ ↦ (f x : EReal)) (𝓝[>] (0 : ℝ)) := by
      refine Filter.le_limsup_of_le ⟨⊤, Eventually.of_forall fun _ ↦ le_top⟩ fun b hb ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hb
      obtain ⟨x, hx, hfx⟩ := hex 0 δ hδ
      have hx_mem : x ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
        ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx.1] using hx.2, hx.1⟩
      exact (EReal.coe_le_coe_iff.2 hfx).trans (hball hx_mem)
    rw [hbot] at hle
    exact not_le_of_gt (EReal.bot_lt_coe 0) hle
  | coe r =>
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (lt_add_one r)) ?_
    refine Filter.le_limsup_of_le ⟨⊤, Eventually.of_forall fun _ ↦ le_top⟩ fun b hb ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hb
    obtain ⟨x, hx, hfx⟩ := hex (r + 1) δ hδ
    have hx_mem : x ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
      ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx.1] using hx.2, hx.1⟩
    exact (EReal.coe_le_coe_iff.2 hfx).trans (hball hx_mem)
  | top => exact (lt_irrefl _ hz).elim

private lemma filter_liminf_coe_eq_bot_of_forall_exists {f : ℝ → ℝ}
    (hex : ∀ M : ℝ, ∀ δ > (0 : ℝ), ∃ x ∈ Set.Ioo (0 : ℝ) δ, f x ≤ M) :
    Filter.liminf (fun x : ℝ ↦ (f x : EReal)) (𝓝[>] (0 : ℝ)) = ⊥ := by
  rw [eq_bot_iff]
  refine le_of_forall_gt fun z hz ↦ ?_
  induction z using EReal.rec with
  | bot => exact (lt_irrefl _ hz).elim
  | coe r =>
    refine lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.2 (sub_one_lt r))
    refine Filter.liminf_le_of_le ⟨⊥, Eventually.of_forall fun _ ↦ bot_le⟩ fun b hb ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hb
    obtain ⟨x, hx, hfx⟩ := hex (r - 1) δ hδ
    have hx_mem : x ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
      ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx.1] using hx.2, hx.1⟩
    exact (hball hx_mem).trans (EReal.coe_le_coe_iff.2 hfx)
  | top =>
    refine lt_top_iff_ne_top.2 fun htop ↦ ?_
    have hge : Filter.liminf (fun x : ℝ ↦ (f x : EReal)) (𝓝[>] (0 : ℝ)) ≤ (0 : EReal) := by
      refine Filter.liminf_le_of_le ⟨⊥, Eventually.of_forall fun _ ↦ bot_le⟩ fun b hb ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hb
      obtain ⟨x, hx, hfx⟩ := hex 0 δ hδ
      have hx_mem : x ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
        ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx.1] using hx.2, hx.1⟩
      exact (hball hx_mem).trans (EReal.coe_le_coe_iff.2 hfx)
    rw [htop] at hge
    exact not_le_of_gt (EReal.coe_lt_top 0) hge

private lemma cos_sin_two_pi_mul_nat (k : ℕ) :
    Real.cos (2 * Real.pi * (k : ℝ)) = 1 ∧ Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
  have harg : 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) := by ring
  rw [harg]
  exact ⟨Real.cos_nat_mul_two_pi k, by simpa using Real.sin_add_nat_mul_two_pi 0 k⟩

private lemma cos_sin_two_pi_mul_nat_add_pi (k : ℕ) :
    Real.cos (2 * Real.pi * (k : ℝ) + Real.pi) = -1 ∧
      Real.sin (2 * Real.pi * (k : ℝ) + Real.pi) = 0 := by
  rw [Real.cos_add_pi, Real.sin_add_pi, (cos_sin_two_pi_mul_nat k).1,
    (cos_sin_two_pi_mul_nat k).2]
  norm_num

private lemma limsup_deriv_jasperWangFun_eq_top {m n : ℝ} (hn : n ≠ 0) :
    Filter.limsup (fun x : ℝ ↦ ((deriv (jasperWangFun m n) x : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) = ⊤ := by
  refine filter_limsup_coe_eq_top_of_forall_exists fun M δ hδ ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (max (|M - m| + 1) (1 / (|n| * δ) + 1))
  have hk_M : |M - m| + 1 < (k : ℝ) := (le_max_left _ _).trans_lt hk
  have hk_δ : 1 / (|n| * δ) + 1 < (k : ℝ) := (le_max_right _ _).trans_lt hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [abs_nonneg (M - m)]
  have hn_abs_pos : 0 < |n| := abs_pos.2 hn
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · let θ : ℝ := 2 * Real.pi * (k : ℝ)
    have hθ_pos : 0 < θ := by positivity [Real.pi_pos]
    let x : ℝ := 1 / ((-n) * θ)
    have hx_pos : 0 < x := by
      have hneg' : 0 < -n := neg_pos.2 hneg
      positivity
    have hx_lt_δ : x < δ := by
      dsimp [x, θ]
      rw [div_lt_iff₀ (by have : 0 < -n := neg_pos.2 hneg; positivity)]
      have h1 : 1 < (k : ℝ) * (|n| * δ) := by
        have h1' : 1 / (|n| * δ) < (k : ℝ) := by linarith
        rwa [div_lt_iff₀ (by positivity)] at h1'
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      rw [abs_of_neg hneg] at h1
      nlinarith
    have harg : 1 / (n * x) = -(2 * Real.pi * (k : ℝ)) := by
      dsimp [x, θ]
      field_simp [hn, Real.pi_ne_zero]
    have hcos : Real.cos (1 / (n * x)) = 1 := by
      rw [harg, Real.cos_neg, (cos_sin_two_pi_mul_nat k).1]
    have hsin : Real.sin (1 / (n * x)) = 0 := by
      rw [harg, Real.sin_neg, (cos_sin_two_pi_mul_nat k).2, neg_zero]
    have hder : deriv (jasperWangFun m n) x = 2 * Real.pi * (k : ℝ) + m := by
      rw [(hasDerivAt_jasperWangFun_of_pos hn hx_pos).deriv, hcos, hsin]
      have hinv : 1 / (n * x) = -(2 * Real.pi * (k : ℝ)) := harg
      linarith
    refine ⟨x, ⟨hx_pos, hx_lt_δ⟩, ?_⟩
    rw [hder]
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hMm : M - m ≤ |M - m| := le_abs_self _
    nlinarith
  · let θ : ℝ := 2 * Real.pi * (k : ℝ) + Real.pi
    have hθ_pos : 0 < θ := by positivity [Real.pi_pos]
    let x : ℝ := 1 / (n * θ)
    have hx_pos : 0 < x := by positivity
    have hx_lt_δ : x < δ := by
      dsimp [x, θ]
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (k : ℝ) * (|n| * δ) := by
        have h1' : 1 / (|n| * δ) < (k : ℝ) := by linarith
        rwa [div_lt_iff₀ (by positivity)] at h1'
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      rw [abs_of_pos hpos] at h1
      nlinarith [Real.pi_pos]
    have harg : 1 / (n * x) = 2 * Real.pi * (k : ℝ) + Real.pi := by
      dsimp [x, θ]
      field_simp [hn, Real.pi_ne_zero]
    have hcos : Real.cos (1 / (n * x)) = -1 := by
      rw [harg, (cos_sin_two_pi_mul_nat_add_pi k).1]
    have hsin : Real.sin (1 / (n * x)) = 0 := by
      rw [harg, (cos_sin_two_pi_mul_nat_add_pi k).2]
    have hder : deriv (jasperWangFun m n) x = 2 * Real.pi * (k : ℝ) + Real.pi + m := by
      rw [(hasDerivAt_jasperWangFun_of_pos hn hx_pos).deriv, hcos, hsin]
      have hinv : 1 / (n * x) = 2 * Real.pi * (k : ℝ) + Real.pi := harg
      linarith [show -(-1 / (n * x)) = 1 / (n * x) by ring]
    refine ⟨x, ⟨hx_pos, hx_lt_δ⟩, ?_⟩
    rw [hder]
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hMm : M - m ≤ |M - m| := le_abs_self _
    nlinarith [Real.pi_pos]

private lemma liminf_deriv_jasperWangFun_eq_bot {m n : ℝ} (hn : n ≠ 0) :
    Filter.liminf (fun x : ℝ ↦ ((deriv (jasperWangFun m n) x : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) = ⊥ := by
  refine filter_liminf_coe_eq_bot_of_forall_exists fun M δ hδ ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (max (|m - M| + 1) (1 / (|n| * δ) + 1))
  have hk_M : |m - M| + 1 < (k : ℝ) := (le_max_left _ _).trans_lt hk
  have hk_δ : 1 / (|n| * δ) + 1 < (k : ℝ) := (le_max_right _ _).trans_lt hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [abs_nonneg (m - M)]
  have hn_abs_pos : 0 < |n| := abs_pos.2 hn
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · let θ : ℝ := 2 * Real.pi * (k : ℝ) + Real.pi
    have hθ_pos : 0 < θ := by positivity [Real.pi_pos]
    let x : ℝ := 1 / ((-n) * θ)
    have hx_pos : 0 < x := by
      have hneg' : 0 < -n := neg_pos.2 hneg
      positivity
    have hx_lt_δ : x < δ := by
      dsimp [x, θ]
      rw [div_lt_iff₀ (by have : 0 < -n := neg_pos.2 hneg; positivity)]
      have h1 : 1 < (k : ℝ) * (|n| * δ) := by
        have h1' : 1 / (|n| * δ) < (k : ℝ) := by linarith
        rwa [div_lt_iff₀ (by positivity)] at h1'
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      rw [abs_of_neg hneg] at h1
      nlinarith [Real.pi_pos]
    have harg : 1 / (n * x) = -(2 * Real.pi * (k : ℝ) + Real.pi) := by
      dsimp [x, θ]
      field_simp [hn, Real.pi_ne_zero]
    have hcos : Real.cos (1 / (n * x)) = -1 := by
      rw [harg, Real.cos_neg, (cos_sin_two_pi_mul_nat_add_pi k).1]
    have hsin : Real.sin (1 / (n * x)) = 0 := by
      rw [harg, Real.sin_neg, (cos_sin_two_pi_mul_nat_add_pi k).2, neg_zero]
    have hder : deriv (jasperWangFun m n) x = -(2 * Real.pi * (k : ℝ) + Real.pi) + m := by
      rw [(hasDerivAt_jasperWangFun_of_pos hn hx_pos).deriv, hcos, hsin]
      have hinv : 1 / (n * x) = -(2 * Real.pi * (k : ℝ) + Real.pi) := harg
      linarith [show -(-1 / (n * x)) = 1 / (n * x) by ring]
    refine ⟨x, ⟨hx_pos, hx_lt_δ⟩, ?_⟩
    rw [hder]
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hmM : m - M ≤ |m - M| := le_abs_self _
    nlinarith [Real.pi_pos]
  · let θ : ℝ := 2 * Real.pi * (k : ℝ)
    have hθ_pos : 0 < θ := by positivity [Real.pi_pos]
    let x : ℝ := 1 / (n * θ)
    have hx_pos : 0 < x := by positivity
    have hx_lt_δ : x < δ := by
      dsimp [x, θ]
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (k : ℝ) * (|n| * δ) := by
        have h1' : 1 / (|n| * δ) < (k : ℝ) := by linarith
        rwa [div_lt_iff₀ (by positivity)] at h1'
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      rw [abs_of_pos hpos] at h1
      nlinarith
    have harg : 1 / (n * x) = 2 * Real.pi * (k : ℝ) := by
      dsimp [x, θ]
      field_simp [hn, Real.pi_ne_zero]
    have hcos : Real.cos (1 / (n * x)) = 1 := by
      rw [harg, (cos_sin_two_pi_mul_nat k).1]
    have hsin : Real.sin (1 / (n * x)) = 0 := by
      rw [harg, (cos_sin_two_pi_mul_nat k).2]
    have hder : deriv (jasperWangFun m n) x = -(2 * Real.pi * (k : ℝ)) + m := by
      rw [(hasDerivAt_jasperWangFun_of_pos hn hx_pos).deriv, hcos, hsin]
      have hinv : 1 / (n * x) = 2 * Real.pi * (k : ℝ) := harg
      linarith
    refine ⟨x, ⟨hx_pos, hx_lt_δ⟩, ?_⟩
    rw [hder]
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hmM : m - M ≤ |m - M| := le_abs_self _
    nlinarith

/-- **Corrected Rockafellar–Wets counterexample** (Example 4.2): for any `m > 1` and `n ≠ 0`,
`f_{m,n}(x) = |x| (m + sin(1 / (n x)))` (`f_{m,n}(0) = 0`) has a locally Lipschitz proximal
mapping (`P_τ f_{m,n}(x) = {0}` and `e_τ f_{m,n}(x) = x^2 / (2τ)` for `|x| < (m - 1)τ`), has
`[-(m - 1), m - 1] ⊆ innerFrechetSubdiff` and `innerLimitingSubdiff = Set.univ` at `0`, yet is not
prox-regular at `0` for `0`. -/
theorem jasperWangFun_example {m n : ℝ} (hm : 1 < m) (hn : n ≠ 0) :
    (∀ {τ : ℝ≥0}, 0 < τ → ∀ {x : ℝ}, |x| < (m - 1) * (τ : ℝ) →
      TauCeti.moreauYosidaResolvent (fun z ↦ (jasperWangFun m n z : EReal)) τ x = {0} ∧
        TauCeti.moreauYosida (fun z ↦ (jasperWangFun m n z : EReal)) τ x =
          ((x ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) ∧
      Set.Icc (-(m - 1)) (m - 1) ⊆
        VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (jasperWangFun m n z : EReal)) 0 ∧
      VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (jasperWangFun m n z : EReal)) 0 =
        Set.univ ∧
      ¬ VariationalAnalysis.IsProxRegularAtFor
        (fun z ↦ (jasperWangFun m n z : EReal)) 0 0 := by
  have hC : 0 < m - 1 := sub_pos.2 hm
  have hdiff : DifferentiableOn ℝ (jasperWangFun m n) (Set.Ioo 0 1) := fun x hx ↦
    (hasDerivAt_jasperWangFun_of_pos hn hx.1).differentiableAt.differentiableWithinAt
  have hlimsup := limsup_deriv_jasperWangFun_eq_top (m := m) hn
  have hliminf := liminf_deriv_jasperWangFun_eq_bot (m := m) hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ hτ x hx
    exact ⟨moreauYosidaResolvent_eq_singleton_zero_of_abs_lt
      (jasperWangFun_zero m n) hC (sub_one_mul_abs_le_jasperWangFun m n) hτ hx,
      moreauYosida_eq_of_abs_lt (jasperWangFun_zero m n) hC
        (sub_one_mul_abs_le_jasperWangFun m n) hτ hx⟩
  · exact Icc_subset_innerFrechetSubdiff_zero (jasperWangFun_zero m n)
      (sub_one_mul_abs_le_jasperWangFun m n)
  · exact innerLimitingSubdiff_zero_eq_univ (jasperWangFun_zero m n)
      (continuousAt_jasperWangFun_zero m n).continuousWithinAt zero_lt_one hdiff hlimsup hliminf
  · exact not_isProxRegularAtFor_zero_zero (jasperWangFun_zero m n)
      (continuousAt_jasperWangFun_zero m n).continuousWithinAt hC
      (sub_one_mul_abs_le_jasperWangFun m n) zero_lt_one hdiff hlimsup hliminf

end ExplicitExample

/-! ### Source Erratum Counterexample: Necessity of Continuity at `0` in Theorem 4.1 -/

section ErratumCounterexample

/-- Counterexample showing that continuity at `0` cannot be omitted from Theorem 4.1:
`g(0) = 0` and `g(x) = 2|x| + 1 + x sin(1 / x^2)` for `x ≠ 0` satisfies `(i)` `g(0) = 0`,
`(ii)` `g(x) ≥ |x|`, and `(iii)` `g` is differentiable on `(0, 1)` with derivative oscillating
between `-∞` and `+∞` as `x → 0⁺`, yet `g` IS prox-regular at `0` for `0`. -/
noncomputable def discontinuousOscillatingFun (x : ℝ) : ℝ :=
  if x = 0 then 0 else 2 * |x| + 1 + x * Real.sin (1 / x ^ 2)

/-- Value of `discontinuousOscillatingFun` at `0`. -/
@[simp] theorem discontinuousOscillatingFun_zero : discontinuousOscillatingFun 0 = 0 := by
  simp [discontinuousOscillatingFun]

/-- Evaluation of `discontinuousOscillatingFun` away from `0`. -/
theorem discontinuousOscillatingFun_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    discontinuousOscillatingFun x = 2 * |x| + 1 + x * Real.sin (1 / x ^ 2) := by
  simp [discontinuousOscillatingFun, hx]

/-- Lower bound `1 * |x| ≤ discontinuousOscillatingFun x` (hypothesis `(ii)` of Theorem 4.1). -/
theorem abs_le_discontinuousOscillatingFun (x : ℝ) :
    1 * |x| ≤ discontinuousOscillatingFun x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [discontinuousOscillatingFun_of_ne_zero hx]
    have hsin : -|x| ≤ x * Real.sin (1 / x ^ 2) := by
      have h1 : |x * Real.sin (1 / x ^ 2)| ≤ |x| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one _)
      exact (abs_le.1 h1).1
    linarith

/-- Away from `0`, `1 ≤ discontinuousOscillatingFun x`. -/
theorem one_le_discontinuousOscillatingFun_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    1 ≤ discontinuousOscillatingFun x := by
  rw [discontinuousOscillatingFun_of_ne_zero hx]
  have hsin : -|x| ≤ x * Real.sin (1 / x ^ 2) := by
    have h1 : |x * Real.sin (1 / x ^ 2)| ≤ |x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one _)
    exact (abs_le.1 h1).1
  linarith [abs_nonneg x]

/-- Derivative of `discontinuousOscillatingFun` for `x > 0`. -/
theorem hasDerivAt_discontinuousOscillatingFun_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt discontinuousOscillatingFun
      (2 + Real.sin (1 / x ^ 2) - 2 / x ^ 2 * Real.cos (1 / x ^ 2)) x := by
  have hev : discontinuousOscillatingFun =ᶠ[𝓝 x]
      fun y : ℝ ↦ 2 * y + 1 + y * Real.sin (1 / y ^ 2) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [discontinuousOscillatingFun_of_ne_zero hy.ne', abs_of_pos hy]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hinv : HasDerivAt (fun y : ℝ ↦ 1 / y ^ 2) (-(2 * x) / (x ^ 2) ^ 2) x := by
    convert (hasDerivAt_const x (1 : ℝ)).div hsq (pow_pos hx 2).ne' using 1
    ring
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (1 / y ^ 2))
      (Real.cos (1 / x ^ 2) * (-(2 * x) / (x ^ 2) ^ 2)) x :=
    hinv.sin
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y + 1) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul 2).add_const 1
  have hprod := hlin.add ((hasDerivAt_id x).mul hsin)
  have hfun : ((fun y : ℝ ↦ 2 * y + 1) + id * fun y : ℝ ↦ Real.sin (1 / y ^ 2)) =
      fun y : ℝ ↦ 2 * y + 1 + y * Real.sin (1 / y ^ 2) := rfl
  rw [hfun] at hprod
  convert hprod using 1
  dsimp only [id_eq]
  field_simp [hx.ne']
  ring

/-- `discontinuousOscillatingFun` satisfies all three stated hypotheses `(i)`–`(iii)` of
Theorem 4.1, yet IS prox-regular at `0` for `0`. -/
theorem discontinuousOscillatingFun_isProxRegularAtFor :
    discontinuousOscillatingFun 0 = 0 ∧
      (∀ x : ℝ, 1 * |x| ≤ discontinuousOscillatingFun x) ∧
      DifferentiableOn ℝ discontinuousOscillatingFun (Set.Ioo 0 1) ∧
      Filter.limsup (fun x : ℝ ↦ ((deriv discontinuousOscillatingFun x : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) = ⊤ ∧
      Filter.liminf (fun x : ℝ ↦ ((deriv discontinuousOscillatingFun x : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) = ⊥ ∧
      VariationalAnalysis.IsProxRegularAtFor
        (fun z ↦ (discontinuousOscillatingFun z : EReal)) 0 0 := by
  have hdiff : DifferentiableOn ℝ discontinuousOscillatingFun (Set.Ioo 0 1) := fun x hx ↦
    (hasDerivAt_discontinuousOscillatingFun_of_pos hx.1).differentiableAt.differentiableWithinAt
  have hlimsup : Filter.limsup (fun x : ℝ ↦ ((deriv discontinuousOscillatingFun x : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) = ⊤ := by
    refine filter_limsup_coe_eq_top_of_forall_exists fun M δ hδ ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (max (|M| + 4) (1 / δ ^ 2 + 1))
    have hk_M : |M| + 4 < (k : ℝ) := (le_max_left _ _).trans_lt hk
    have hk_δ : 1 / δ ^ 2 + 1 < (k : ℝ) := (le_max_right _ _).trans_lt hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [abs_nonneg M]
    let θ : ℝ := 2 * Real.pi * (k : ℝ) + Real.pi
    have hθ_pos : 0 < θ := by positivity [Real.pi_pos]
    let x : ℝ := 1 / Real.sqrt θ
    have hx_pos : 0 < x := by positivity
    have hx_sq : x ^ 2 = 1 / θ := by
      dsimp [x]
      rw [div_pow, one_pow, Real.sq_sqrt hθ_pos.le]
    have hx_lt_δ : x < δ := by
      have hsq_lt : x ^ 2 < δ ^ 2 := by
        rw [hx_sq, div_lt_iff₀ hθ_pos]
        have h1 : 1 < (k : ℝ) * δ ^ 2 := by
          have h1' : 1 / δ ^ 2 < (k : ℝ) := by linarith
          rwa [div_lt_iff₀ (sq_pos_of_pos hδ)] at h1'
        have hpi : 2 ≤ Real.pi := Real.two_le_pi
        dsimp [θ]
        nlinarith [Real.pi_pos, sq_pos_of_pos hδ]
      nlinarith [sq_nonneg (x - δ)]
    have harg : 1 / x ^ 2 = 2 * Real.pi * (k : ℝ) + Real.pi := by
      rw [hx_sq, one_div_one_div]
    have hcos : Real.cos (1 / x ^ 2) = -1 := by
      rw [harg, (cos_sin_two_pi_mul_nat_add_pi k).1]
    have hsin : Real.sin (1 / x ^ 2) = 0 := by
      rw [harg, (cos_sin_two_pi_mul_nat_add_pi k).2]
    have hder : deriv discontinuousOscillatingFun x = 2 + 2 * θ := by
      rw [(hasDerivAt_discontinuousOscillatingFun_of_pos hx_pos).deriv, hcos, hsin]
      have h2x : 2 / x ^ 2 = 2 * θ := by rw [hx_sq]; field_simp [hθ_pos.ne']
      linarith
    refine ⟨x, ⟨hx_pos, hx_lt_δ⟩, ?_⟩
    rw [hder]
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    dsimp [θ]
    nlinarith [le_abs_self M, Real.pi_pos]
  have hliminf : Filter.liminf (fun x : ℝ ↦ ((deriv discontinuousOscillatingFun x : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) = ⊥ := by
    refine filter_liminf_coe_eq_bot_of_forall_exists fun M δ hδ ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (max (|M| + 4) (1 / δ ^ 2 + 1))
    have hk_M : |M| + 4 < (k : ℝ) := (le_max_left _ _).trans_lt hk
    have hk_δ : 1 / δ ^ 2 + 1 < (k : ℝ) := (le_max_right _ _).trans_lt hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [abs_nonneg M]
    let θ : ℝ := 2 * Real.pi * (k : ℝ)
    have hθ_pos : 0 < θ := by positivity [Real.pi_pos]
    let x : ℝ := 1 / Real.sqrt θ
    have hx_pos : 0 < x := by positivity
    have hx_sq : x ^ 2 = 1 / θ := by
      dsimp [x]
      rw [div_pow, one_pow, Real.sq_sqrt hθ_pos.le]
    have hx_lt_δ : x < δ := by
      have hsq_lt : x ^ 2 < δ ^ 2 := by
        rw [hx_sq, div_lt_iff₀ hθ_pos]
        have h1 : 1 < (k : ℝ) * δ ^ 2 := by
          have h1' : 1 / δ ^ 2 < (k : ℝ) := by linarith
          rwa [div_lt_iff₀ (sq_pos_of_pos hδ)] at h1'
        have hpi : 2 ≤ Real.pi := Real.two_le_pi
        dsimp [θ]
        nlinarith [sq_pos_of_pos hδ]
      nlinarith [sq_nonneg (x - δ)]
    have harg : 1 / x ^ 2 = 2 * Real.pi * (k : ℝ) := by
      rw [hx_sq]
      field_simp [hθ_pos.ne']
      rfl
    have hcos : Real.cos (1 / x ^ 2) = 1 := by
      rw [harg, (cos_sin_two_pi_mul_nat k).1]
    have hsin : Real.sin (1 / x ^ 2) = 0 := by
      rw [harg, (cos_sin_two_pi_mul_nat k).2]
    have hder : deriv discontinuousOscillatingFun x = 2 - 2 * θ := by
      rw [(hasDerivAt_discontinuousOscillatingFun_of_pos hx_pos).deriv, hcos, hsin]
      have h2x : 2 / x ^ 2 = 2 * θ := by rw [hx_sq]; field_simp [hθ_pos.ne']
      linarith
    refine ⟨x, ⟨hx_pos, hx_lt_δ⟩, ?_⟩
    rw [hder]
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    dsimp [θ]
    nlinarith [neg_abs_le M]
  have hpr : VariationalAnalysis.IsProxRegularAtFor
      (fun z ↦ (discontinuousOscillatingFun z : EReal)) 0 0 := by
    rw [VariationalAnalysis.isProxRegularAtFor_iff]
    have h0_sub : (0 : ℝ) ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun z ↦ (discontinuousOscillatingFun z : EReal)) 0 := by
      apply VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff
      exact Icc_subset_innerFrechetSubdiff_zero discontinuousOscillatingFun_zero
        abs_le_discontinuousOscillatingFun ⟨by norm_num, zero_le_one⟩
    have hlsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt
        (fun z ↦ (discontinuousOscillatingFun z : EReal)) 0 := by
      rw [VariationalAnalysis.isLocallyLowerSemicontinuousAt_iff_isClosed_epigraph_inter]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, 1 / 2, by norm_num, ?_⟩
      have hset : (VariationalAnalysis.epigraph
          (fun z ↦ (discontinuousOscillatingFun z : EReal)) ∩
          Metric.closedBall (0 : ℝ) (1 / 2) ×ˢ
            Metric.closedBall ((discontinuousOscillatingFun 0 : EReal)).toReal (1 / 2)) =
          ({0} : Set ℝ) ×ˢ Set.Icc (0 : ℝ) (1 / 2) := by
        ext ⟨x, y⟩
        simp only [VariationalAnalysis.mem_epigraph_iff, EReal.coe_le_coe_iff,
          EReal.toReal_coe, discontinuousOscillatingFun_zero, Set.mem_inter_iff,
          Set.mem_prod, Metric.mem_closedBall, Real.dist_eq, sub_zero, Set.mem_singleton_iff,
          Set.mem_Icc]
        constructor
        · rintro ⟨hxy, hx_ball, hy_ball⟩
          have hx0 : x = 0 := by
            by_contra hne
            have h1 := one_le_discontinuousOscillatingFun_of_ne_zero hne
            have hy_le : y ≤ 1 / 2 := (abs_le.1 hy_ball).2
            linarith
          subst hx0
          simp only [discontinuousOscillatingFun_zero] at hxy
          exact ⟨rfl, hxy, (abs_le.1 hy_ball).2⟩
        · rintro ⟨rfl, hy0, hy_half⟩
          simp only [discontinuousOscillatingFun_zero, abs_zero]
          refine ⟨hy0, by norm_num, abs_le.2 ⟨by linarith, hy_half⟩⟩
      rw [hset]
      exact isClosed_singleton.prod isClosed_Icc
    refine ⟨hlsc, h0_sub, 1 / 2, by norm_num, 0, le_rfl, fun x _ x' _ hfx v hv ↦ ?_⟩
    simp only [EReal.toReal_coe, discontinuousOscillatingFun_zero, zero_add,
      EReal.coe_le_coe_iff] at hfx
    have hx0 : x = 0 := by
      by_contra hne
      have h1 := one_le_discontinuousOscillatingFun_of_ne_zero hne
      linarith
    subst hx0
    simp only [EReal.toReal_coe, discontinuousOscillatingFun_zero, zero_add,
      zero_div, sub_zero, EReal.coe_le_coe_iff]
    have hv_le : |v| ≤ 1 / 2 := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hv.2
    have hinner : inner ℝ v x' ≤ |x'| := by
      simp only [inner]
      calc x' * v ≤ |x' * v| := le_abs_self _
        _ = |x'| * |v| := abs_mul x' v
        _ ≤ |x'| * (1 / 2) := mul_le_mul_of_nonneg_left hv_le (abs_nonneg x')
        _ ≤ |x'| := by linarith [abs_nonneg x']
    have hx'_bound := abs_le_discontinuousOscillatingFun x'
    linarith
  exact ⟨discontinuousOscillatingFun_zero, abs_le_discontinuousOscillatingFun,
    hdiff, hlimsup, hliminf, hpr⟩

end ErratumCounterexample

end Papers.arxiv_2609_23279
