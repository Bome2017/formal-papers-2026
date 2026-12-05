module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Abin, Amin Gohari, "On the
   Subadditivity of Mutual f-Information", arXiv:2610.21231 (v1),
   https://arxiv.org/abs/2610.21231. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_21231.MutualMixtures

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Example 1: Explicit Subadditive Mutual $f$-Information Generators

Formalization of Example 1 and all four explicit cases in Appendix
`\label{ex;1:p}` of *On the Subadditivity of Mutual $f$-Information* (`arXiv:2610.21231v1`),
under standard Lean axioms:

* invariance of `InformationTheory.fDiv` and `IsSubadditiveFGenerator` under `(0, ∞)`-agreement
  and linear shifts `c * (x - 1)` (`fDiv_add_mul_sub_one`, `isSubadditiveFGenerator_congr`,
  `isSubadditiveFGenerator_add_mul_sub_one`);
* Case 1 (`ex1Case1F`, `isSubadditiveFGenerator_ex1_base`, `isSubadditiveFGenerator_ex1Case1`):
  the power family $s(t) = b t^\gamma$ ($\gamma \in (0, 1)$, $b > 0$) and
  $x \log x + \frac{2\alpha}{3}(\sqrt{x} - 1)^2$ for $\alpha \in [0, 1]$;
* Case 2 (`ex1Case2F`, `ex1Case2F_eq_integral`, `isSubadditiveFGenerator_ex1Case2`):
  the integral mixture $\frac{5}{6} x \log x + 1 - \frac{x - 1}{\log x}$ over $(0, 1)$;
* Case 3 (`ex1Case3F`, `isSubadditiveFGenerator_ex1Case3_family`,
  `isSubadditiveFGenerator_ex1Case3`): $s(t) = b t / (t + 1)$ and
  $2 x \log x - (x + 1) \log((x + 1) / 2)$;
* Case 4 (`ex1Case4F`, `isSubadditiveFGenerator_ex1Case4_family`,
  `isSubadditiveFGenerator_ex1Case4`): $s(t) = b \log(1 + t)$ and
  $x \log x + \frac{1}{4} \int_1^x (x - t) \frac{\log(1 + t)}{t^2}\,dt$.

## Source correspondence

* `For_ITW2_cleanedup.tex` (`arXiv:2610.21231v1`):
  Example 1 and Appendix.

## Formalization Notes

None.
-/

public section

universe u

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_21231

/-! ### 1. Congruence on `(0, ∞)` and linear shift invariance -/

private lemma fDiv_eq_of_eqOn_Ioi {α : Type*} [MeasurableSpace α] {f g : ℝ → ℝ}
    (heq : Set.EqOn f g (Set.Ioi 0)) (μ ν : Measure α) :
    InformationTheory.fDiv f μ ν = InformationTheory.fDiv g μ ν := by
  have h1 : f 1 = g 1 := heq (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
  have hsub : InformationTheory.fDivSubgrad f = InformationTheory.fDivSubgrad g := by
    rw [InformationTheory.fDivSubgrad_def, InformationTheory.fDivSubgrad_def, h1]
    congr 1; exact Set.image_congr fun t ht ↦ by rw [heq ht.1]
  have hinteg : ∀ t : ℝ,
      InformationTheory.fDivIntegrand f t = InformationTheory.fDivIntegrand g t := by
    intro t
    rw [InformationTheory.fDivIntegrand_def, InformationTheory.fDivIntegrand_def,
      InformationTheory.fDivShifted_def, InformationTheory.fDivShifted_def, hsub]
    split_ifs with ht
    · rw [heq ht]
    · exact iSup_congr fun s ↦ by rw [heq s.2.1]
  simp_rw [InformationTheory.fDiv_def, hinteg]

/-- Agreeing on `(0, ∞)` preserves `IsSubadditiveFGenerator`. -/
theorem isSubadditiveFGenerator_congr {f g : ℝ → ℝ} (heq : Set.EqOn f g (Set.Ioi 0))
    (hf : IsSubadditiveFGenerator.{u} f) : IsSubadditiveFGenerator.{u} g := by
  refine (isSubadditiveFGenerator_iff g).mpr ⟨hf.convexOn.congr heq, ?_, ?_⟩
  · rw [← heq (by norm_num : (1 : ℝ) ∈ Set.Ioi 0), hf.map_one]
  · intro Ω α β γ _ _ _ _ _ _ _ _ _ _ P _ X Y Z hX hY hZ hmk
    have hm : ∀ {τ : Type u} [MeasurableSpace τ] (V : Ω → τ),
        mutualFInfoRV g X V P = mutualFInfoRV f X V P := fun V ↦ by
      simp only [mutualFInfoRV_def, mutualFInfo_def]
      exact (fDiv_eq_of_eqOn_Ioi heq _ _).symm
    rw [hm (fun ω ↦ (Y ω, Z ω)), hm Y, hm Z]
    exact hf.le P X Y Z hX hY hZ hmk

private lemma convexOn_Ioi_add_mul_sub_one {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (c : ℝ) : ConvexOn ℝ (Set.Ioi 0) (fun x ↦ f x + c * (x - 1)) := by
  refine hf.add ⟨convex_Ioi 0, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  exact le_of_eq (by linear_combination c * hab)

/-- Adding `c * (x - 1)` leaves `InformationTheory.fDiv` invariant on probability measures. -/
theorem fDiv_add_mul_sub_one {α : Type*} [MeasurableSpace α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (c : ℝ)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    InformationTheory.fDiv (fun x ↦ f x + c * (x - 1)) μ ν = InformationTheory.fDiv f μ ν := by
  by_cases hμν : μ ≪ ν; swap
  · rw [InformationTheory.fDiv_of_not_ac _ hμν, InformationTheory.fDiv_of_not_ac _ hμν]
  have hfc := convexOn_Ioi_add_mul_sub_one hf c
  set a := InformationTheory.fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun _ ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
  have hac : ∀ t > 0, (a + c) * (t - 1) ≤ f t + c * (t - 1) :=
    fun t ht ↦ by linarith [ha t ht]
  rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hfc (by simp [hf1]) hac hμν,
    InformationTheory.fDiv_eq_lintegral_of_subgrad hf hf1 ha hμν]
  have hsh : ∀ s : ℝ, f s + c * (s - 1) - (a + c) * (s - 1) = f s - a * (s - 1) :=
    fun s ↦ by ring
  simp_rw [InformationTheory.fDivShifted_def, hsh]

/-- Linear shift invariance: adding `c * (x - 1)` preserves `IsSubadditiveFGenerator`. -/
theorem isSubadditiveFGenerator_add_mul_sub_one {f : ℝ → ℝ} (c : ℝ)
    (hf : IsSubadditiveFGenerator.{u} f) :
    IsSubadditiveFGenerator.{u} (fun x ↦ f x + c * (x - 1)) := by
  refine (isSubadditiveFGenerator_iff _).mpr
    ⟨convexOn_Ioi_add_mul_sub_one hf.convexOn c, by simp [hf.map_one], ?_⟩
  intro Ω α β γ _ _ _ _ _ _ _ _ _ _ P _ X Y Z hX hY hZ hmk
  have hm : ∀ {τ : Type u} [Finite τ] [MeasurableSpace τ] [MeasurableSingletonClass τ]
      (V : Ω → τ), Measurable V →
      mutualFInfoRV (fun x ↦ f x + c * (x - 1)) X V P = mutualFInfoRV f X V P := fun V hV ↦ by
    have : IsProbabilityMeasure (P.map (fun ω ↦ (X ω, V ω))) :=
      (Measure.isProbabilityMeasure_map_iff (hX.prodMk hV).aemeasurable).mpr inferInstance
    rw [mutualFInfoRV_def, mutualFInfo_def, mutualFInfoRV_def, mutualFInfo_def]
    exact fDiv_add_mul_sub_one hf.convexOn hf.map_one c _ _
  rw [hm (fun ω ↦ (Y ω, Z ω)) (hY.prodMk hZ), hm Y hY, hm Z hZ]
  exact hf.le P X Y Z hX hY hZ hmk

/-! ### 2. General power family and Example 1 Case 1 -/

/-- Generator for Example 1, Case 1:
$f_\alpha(x) = x \log x + \frac{2\alpha}{3}(\sqrt{x} - 1)^2$. -/
noncomputable def ex1Case1F (α x : ℝ) : ℝ :=
  x * Real.log x + (2 * α / 3) * (√x - 1) ^ 2

/-- Unapplied definitional unfolding of `ex1Case1F`. -/
theorem ex1Case1F_def (α : ℝ) :
    ex1Case1F α = fun x ↦ x * Real.log x + (2 * α / 3) * (√x - 1) ^ 2 := by rfl

/-- Pointwise evaluation of `ex1Case1F`. -/
@[simp] theorem ex1Case1F_apply (α x : ℝ) :
    ex1Case1F α x = x * Real.log x + (2 * α / 3) * (√x - 1) ^ 2 := by rfl

/-- Continuity of `ex1Case1F α` on `[0, ∞)`. -/
theorem ex1Case1_continuousOn (α : ℝ) : ContinuousOn (ex1Case1F α) (Set.Ici 0) :=
  (Real.continuous_mul_log.add
    (continuous_const.mul ((Real.continuous_sqrt.sub continuous_const).pow 2))).continuousOn

private lemma mem_Ioi_of_mem_uIcc_one {x t : ℝ} (hx : 0 < x) (ht : t ∈ Set.uIcc 1 x) : 0 < t := by
  rw [Set.uIcc_eq_union] at ht; rcases ht with ⟨ht1, _⟩ | ⟨ht1, _⟩ <;> linarith

private lemma deriv_mul_rpow {γ b t : ℝ} (ht : 0 < t) :
    deriv (fun u : ℝ ↦ b * u ^ γ) t = b * γ * t ^ (γ - 1) := by
  have h := ((Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := γ)).const_mul b).deriv
  rwa [← mul_assoc] at h

private lemma deriv2_mul_rpow {γ b x : ℝ} (hx : 0 < x) :
    deriv (deriv (fun u : ℝ ↦ b * u ^ γ)) x = b * γ * (γ - 1) * x ^ (γ - 2) := by
  have h := (((Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := γ - 1)).const_mul
    (b * γ)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun t ht ↦ deriv_mul_rpow ht)).deriv
  rwa [show γ - 1 - 1 = γ - 2 by ring, ← mul_assoc] at h

/-- Computation of $\mathtt{K}_s(x)$ for $s(t) = b t^\gamma$:
$\mathtt{K}_s(x) = b \frac{1 + \gamma}{1 - \gamma} x^\gamma$ on $(0, \infty)$. -/
theorem corollary1K_rpow_eq {γ b x : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) (hb : b ≠ 0) (hx : 0 < x) :
    corollary1K (fun t : ℝ ↦ b * t ^ γ) x = b * ((1 + γ) / (1 - γ)) * x ^ γ := by
  rw [corollary1K_apply, deriv_mul_rpow hx, deriv2_mul_rpow hx]
  have hxp : 0 < x ^ γ := Real.rpow_pos_of_pos hx γ
  have hsq : (x ^ (γ - 1)) ^ 2 = x ^ γ * x ^ (γ - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    congr 1; ring
  have hden : -(b * γ * (γ - 1) * x ^ (γ - 2)) ≠ 0 := by
    have h1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
    have h2 : x ^ (γ - 2) ≠ 0 := (Real.rpow_pos_of_pos hx (γ - 2)).ne'
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hγ0) h1) h2)
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.symm
  rw [show 2 * (b * γ * x ^ (γ - 1)) ^ 2 = 2 * b ^ 2 * γ ^ 2 * (x ^ (γ - 1)) ^ 2 by ring, hsq]
  field_simp [hden, h1γ]; ring

/-- Closed-form evaluation of the Corollary 1 integral for $s(t) = b t^\gamma$ on $(0, \infty)$. -/
theorem ex1_base_integral {γ b x : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) (hx : 0 < x) :
    (∫ t in (1 : ℝ)..x, (x - t) * (b * t ^ γ) / t ^ 2) =
      b / (γ * (γ - 1)) * (x ^ γ - 1) - (b / (γ - 1)) * (x - 1) := by
  have hγm : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
  have hi : IntervalIntegrable (fun t : ℝ ↦ (x - t) * (b * t ^ γ) / t ^ 2) volume 1 x :=
    ContinuousOn.intervalIntegrable (fun t ht ↦ by
      have hp := mem_Ioi_of_mem_uIcc_one hx ht
      exact (((continuousAt_const.sub continuousAt_id).mul
        (continuousAt_const.mul
          (Real.hasDerivAt_rpow_const (Or.inl hp.ne') (p := γ)).continuousAt)).div
        (continuousAt_id.pow 2) (pow_ne_zero 2 hp.ne')).continuousWithinAt)
  let F : ℝ → ℝ := fun t ↦ (b * x / (γ - 1)) * t ^ (γ - 1) - (b / γ) * t ^ γ
  have hd : ∀ t ∈ Set.uIcc 1 x,
      HasDerivAt F ((x - t) * (b * t ^ γ) / t ^ 2) t := fun t ht ↦ by
    have hp := mem_Ioi_of_mem_uIcc_one hx ht
    have d1 : HasDerivAt F
        ((b * x / (γ - 1)) * ((γ - 1) * t ^ (γ - 1 - 1)) - (b / γ) * (γ * t ^ (γ - 1))) t :=
      ((Real.hasDerivAt_rpow_const (Or.inl hp.ne') (p := γ - 1)).const_mul
        (b * x / (γ - 1))).fun_sub
        ((Real.hasDerivAt_rpow_const (Or.inl hp.ne') (p := γ)).const_mul (b / γ))
    refine d1.congr_deriv ?_
    have h2 : t ^ γ / t ^ 2 = t ^ (γ - 2) := by
      rw [← Real.rpow_two, ← Real.rpow_sub hp]
    have h1 : t * t ^ γ / t ^ 2 = t ^ (γ - 1) := by
      calc t * t ^ γ / t ^ 2 = t ^ γ / t := by field_simp [hp.ne']
        _ = t ^ γ / t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ (γ - 1) := by rw [← Real.rpow_sub hp]
    rw [show (x - t) * (b * t ^ γ) / t ^ 2 = b * x * (t ^ γ / t ^ 2) - b * (t * t ^ γ / t ^ 2)
      by ring, h2, h1, show γ - 1 - 1 = γ - 2 by ring]
    field_simp [hγ0, hγm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  dsimp only [F]
  have hxx : x * x ^ (γ - 1) = x ^ γ := by
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx, show (1 : ℝ) + (γ - 1) = γ by ring]
  rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one,
    show b * x / (γ - 1) * x ^ (γ - 1) = b / (γ - 1) * (x * x ^ (γ - 1)) by ring, hxx]
  field_simp [hγ0, hγm]; ring

/-- General power-law family from Appendix `\label{ex;1:p}` (First Case): for $\gamma \in (0, 1)$,
$b > 0$, $\alpha \ge b \frac{1 + \gamma}{1 - \gamma}$, and $\widetilde{a} \in \mathbb{R}$,
$\alpha x \log x + \frac{b}{\gamma(\gamma - 1)} (x^\gamma - 1) + \widetilde{a} (x - 1)$
is a subadditive generator. -/
theorem isSubadditiveFGenerator_ex1_base {γ b α aTilde : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hb : 0 < b) (hα : b * (1 + γ) / (1 - γ) ≤ α) :
    IsSubadditiveFGenerator.{u}
      (fun x : ℝ ↦ α * (x * Real.log x) + b / (γ * (γ - 1)) * (x ^ γ - 1) + aTilde * (x - 1)) := by
  have hγ0 : γ ≠ 0 := hγ.1.ne'
  have hγ1 : γ ≠ 1 := hγ.2.ne
  let s : ℝ → ℝ := fun t ↦ b * t ^ γ
  have hs_c2 : ContDiffOn ℝ 2 s (Set.Ioi 0) :=
    contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx)
  have hs_pos : ∀ x > 0, 0 < s x := fun x hx ↦ mul_pos hb (Real.rpow_pos_of_pos hx γ)
  have hs_neg : ∀ x > 0, deriv (deriv s) x < 0 := fun x hx ↦ by
    rw [show deriv (deriv s) x = b * γ * (γ - 1) * x ^ (γ - 2) from deriv2_mul_rpow hx]
    have h1 : γ - 1 < 0 := sub_neg.mpr hγ.2
    have h2 : 0 < x ^ (γ - 2) := Real.rpow_pos_of_pos hx _
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hb hγ.1) h1) h2
  have hK_eq : ∀ x > 0, corollary1K s x = b * ((1 + γ) / (1 - γ)) * x ^ γ :=
    fun x hx ↦ corollary1K_rpow_eq hγ0 hγ1 hb.ne' hx
  have hK_conc : ConcaveOn ℝ (Set.Ioi 0) (corollary1K s) := by
    have hc : 0 ≤ b * ((1 + γ) / (1 - γ)) := by
      have h1 : 0 < 1 - γ := sub_pos.mpr hγ.2
      have h2 : 0 < 1 + γ := by linarith [hγ.1]
      positivity
    exact ((Real.concaveOn_rpow hγ.1.le hγ.2.le).subset (Set.Ioi_subset_Ici le_rfl)
      (convex_Ioi 0) |>.smul hc).congr fun x hx ↦ (hK_eq x hx).symm
  have hα_pos : 0 < α := by
    have h1 : 0 < 1 - γ := sub_pos.mpr hγ.2
    have h2 : 0 < 1 + γ := by linarith [hγ.1]
    exact lt_of_lt_of_le (by positivity) hα
  have hK1 : corollary1K s 1 ≤ α := by
    rw [hK_eq 1 zero_lt_one, Real.one_rpow, mul_one]
    linarith [show b * ((1 + γ) / (1 - γ)) = b * (1 + γ) / (1 - γ) by ring]
  have hcor := isSubadditiveFGenerator_corollary1.{u} hs_c2 hs_pos hs_neg hK_conc hα_pos hK1
  have hsh := isSubadditiveFGenerator_add_mul_sub_one.{u} (aTilde + b / (γ - 1)) hcor
  refine isSubadditiveFGenerator_congr (fun x hx ↦ ?_) hsh
  rw [corollary1F_apply, ex1_base_integral hγ0 hγ1 hx]
  ring

/-- **Example 1, Case 1 (`\label{ex;1}` (1))**: for $\alpha \in [0, 1]$,
$x \log x + \frac{2\alpha}{3} (\sqrt{x} - 1)^2$ is a subadditive mutual $f$-information
generator. -/
theorem isSubadditiveFGenerator_ex1Case1 {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsSubadditiveFGenerator.{u} (ex1Case1F α) := by
  have h1 : IsSubadditiveFGenerator.{u} (ex1Case1F 1) := by
    have hbase := isSubadditiveFGenerator_ex1_base.{u} (γ := 1 / 2) (b := 1 / 3) (α := 1)
      (aTilde := 2 / 3) (⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
    refine isSubadditiveFGenerator_congr (fun x hx ↦ ?_) hbase
    have hsq : x ^ ((1 : ℝ) / 2) = √x := (Real.sqrt_eq_rpow x).symm
    have hsq2 : (√x) ^ 2 = x := Real.sq_sqrt hx.le
    rw [ex1Case1F_apply, hsq]
    nlinarith [hsq2]
  have heq : ex1Case1F α = fun x ↦ (1 - α) * (x * Real.log x) + α * ex1Case1F 1 x := by
    ext x; simp only [ex1Case1F_apply]; ring
  rw [heq]
  exact isSubadditiveFGenerator_add
    (isSubadditiveFGenerator_smul (sub_nonneg.mpr hα.2) isSubadditiveFGenerator_mul_log.{u})
    (isSubadditiveFGenerator_smul hα.1 h1)

/-! ### 3. Example 1 Case 2: uniform integral mixture over `(0, 1)` -/

/-- Generator for Example 1, Case 2: $\frac{5}{6} x \log x + 1 - \frac{x - 1}{\log x}$
continuously extended by $1$ at $x = 0$ and $0$ at $x = 1$. -/
noncomputable def ex1Case2F (x : ℝ) : ℝ :=
  (5 / 6) * (x * Real.log x) + 1 -
    if x = 0 then 0 else if x = 1 then 1 else (x - 1) / Real.log x

/-- Unapplied definitional unfolding of `ex1Case2F`. -/
theorem ex1Case2F_def :
    ex1Case2F = fun x ↦ (5 / 6) * (x * Real.log x) + 1 -
      if x = 0 then 0 else if x = 1 then 1 else (x - 1) / Real.log x := by rfl

/-- Pointwise evaluation of `ex1Case2F`. -/
@[simp] theorem ex1Case2F_apply (x : ℝ) :
    ex1Case2F x = (5 / 6) * (x * Real.log x) + 1 -
      if x = 0 then 0 else if x = 1 then 1 else (x - 1) / Real.log x := by rfl

/-- Value of `ex1Case2F` at `0`. -/
theorem ex1Case2F_zero : ex1Case2F 0 = 1 := by simp [ex1Case2F_apply]

/-- Value of `ex1Case2F` at `1`. -/
theorem ex1Case2F_one : ex1Case2F 1 = 0 := by simp [ex1Case2F_apply]

/-- Closed form of `ex1Case2F` for `x > 0`, `x ≠ 1`. -/
theorem ex1Case2F_of_pos_ne_one {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    ex1Case2F x = (5 / 6) * (x * Real.log x) + 1 - (x - 1) / Real.log x := by
  simp [ex1Case2F_apply, hx.ne', hx1]

/-- Integral representation of `ex1Case2F` on `[0, ∞)`:
$f(x) = \int_0^1 \bigl(\gamma(\gamma + 1) x \log x + (1 - x^\gamma)\bigr)\,d\gamma$. -/
theorem ex1Case2F_eq_integral {x : ℝ} (hx : 0 ≤ x) :
    ex1Case2F x = ∫ γ in Set.Ioo (0 : ℝ) 1, (γ * (γ + 1) * (x * Real.log x) + (1 - x ^ γ)) := by
  have h1 : (∫ γ in (0 : ℝ)..1, γ * (γ + 1)) = 5 / 6 := by
    have hi : IntervalIntegrable (fun γ : ℝ ↦ γ * (γ + 1)) volume 0 1 :=
      (continuous_id.mul (continuous_id.add continuous_const)).intervalIntegrable 0 1
    have hd : ∀ γ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3 + t ^ 2 / 2) (γ * (γ + 1)) γ := fun γ _ ↦ by
      have d := (((hasDerivAt_pow 3 γ).div_const 3).fun_add ((hasDerivAt_pow 2 γ).div_const 2))
      refine d.congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; norm_num
  have h2 : (∫ γ in (0 : ℝ)..1, (1 - x ^ γ)) =
      1 - if x = 0 then 0 else if x = 1 then 1 else (x - 1) / Real.log x := by
    have hi_one : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have hi_pow : IntervalIntegrable (fun γ : ℝ ↦ x ^ γ) volume 0 1 := by
      rcases eq_or_lt_of_le hx with rfl | hxp
      · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae (by
          rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
          exact ae_of_all _ fun γ hγ ↦ by
            rw [Set.uIoc_of_le zero_le_one] at hγ
            simp [Real.zero_rpow hγ.1.ne'])
      · exact (continuous_const.rpow continuous_id fun _ ↦ Or.inl hxp.ne').intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hi_one hi_pow, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
    congr 1
    rcases eq_or_lt_of_le hx with rfl | hxp
    · simp only [↓reduceIte]
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_eq_zero_of_forall_eq_zero fun γ hγ ↦ Real.zero_rpow hγ.1.ne'
    · by_cases hx1 : x = 1
      · subst hx1; simp
      · simp only [hxp.ne', hx1, ↓reduceIte]
        have hlog : Real.log x ≠ 0 := (Real.log_ne_zero_of_pos_of_ne_one hxp hx1)
        have hd : ∀ γ ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ ↦ Real.exp (Real.log x * t) / Real.log x) (x ^ γ) γ :=
          fun γ _ ↦ by
            have d := ((Real.hasDerivAt_exp _).comp γ
              ((hasDerivAt_id γ).const_mul (Real.log x))).div_const (Real.log x)
            refine d.congr_deriv ?_
            rw [Real.rpow_def_of_pos hxp]
            simp only [id_eq]; field_simp [hlog]
        have hpow_int : (∫ γ in (0 : ℝ)..1, x ^ γ) =
            Real.exp (Real.log x * 1) / Real.log x - Real.exp (Real.log x * 0) / Real.log x :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_pow
        rw [hpow_int, mul_one, mul_zero, Real.exp_log hxp, Real.exp_zero, sub_div]
  have hiA : IntervalIntegrable (fun γ : ℝ ↦ γ * (γ + 1) * (x * Real.log x)) volume 0 1 :=
    ((continuous_id.mul (continuous_id.add continuous_const)).mul
      continuous_const).intervalIntegrable 0 1
  have hiB : IntervalIntegrable (fun γ : ℝ ↦ 1 - x ^ γ) volume 0 1 := by
    have hi_one : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    rcases eq_or_lt_of_le hx with rfl | hxp
    · exact hi_one.congr_ae (by
        rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        exact ae_of_all _ fun γ hγ ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hγ
          simp [Real.zero_rpow hγ.1.ne'])
    · exact (continuous_const.sub
        (continuous_const.rpow continuous_id fun _ ↦ Or.inl hxp.ne')).intervalIntegrable 0 1
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_mul_const, h1, h2]
  simp only [ex1Case2F_apply]; ring

/-- Continuity of `ex1Case2F` on `[0, ∞)`. -/
theorem ex1Case2_continuousOn : ContinuousOn ex1Case2F (Set.Ici 0) := by
  let q : ℝ → ℝ := fun x ↦ if x = 0 then 0 else if x = 1 then 1 else (x - 1) / Real.log x
  have hq : ContinuousOn q (Set.Ici 0) := by
    intro x hx
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
    · rw [ContinuousWithinAt, ← Set.insert_Ioi, nhdsWithin_insert, tendsto_sup]
      refine ⟨tendsto_pure_nhds _ _, ?_⟩
      have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
      have hdiv : Tendsto (fun t : ℝ ↦ (t - 1) / Real.log t) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ t - (1 : ℝ)) (𝓝[>] 0) (𝓝 (-1)) := by
          simpa using ((tendsto_id.sub tendsto_const_nhds :
            Tendsto (fun t : ℝ ↦ t - (1 : ℝ)) (𝓝 0) (𝓝 (0 - 1)))).mono_left nhdsWithin_le_nhds
        exact h1.div_atBot Real.tendsto_log_nhdsGT_zero
      simpa [q] using hdiv.congr' (Eventually.mono hIoo fun t ht ↦ by
        simp [ht.1.ne', ht.2.ne])
    · by_cases hx1 : x = 1
      · subst hx1
        have hmem : Set.Ioi (0 : ℝ) \ {1} ∈ 𝓝[≠] (1 : ℝ) :=
          inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
        have hinv : Tendsto (fun t : ℝ ↦ (t - 1) / Real.log t) (𝓝[≠] 1) (𝓝 1) := by
          have hsl := (Real.hasDerivAt_log one_ne_zero).tendsto_slope.inv₀ (inv_ne_zero one_ne_zero)
          simp only [inv_inv, slope_def_field, Real.log_one, sub_zero] at hsl
          exact hsl.congr fun t ↦ by rw [inv_div]
        have hnhds : Tendsto q (𝓝[≠] 1) (𝓝 (q 1)) := by
          simpa [q] using hinv.congr' (Eventually.mono hmem fun t ht ↦ by
            have ht0 : t ≠ 0 := ht.1.ne'
            have ht1 : t ≠ 1 := ht.2
            simp [ht0, ht1])
        have hca : ContinuousAt q 1 := by
          rw [ContinuousAt, ← nhdsWithin_univ,
            show (Set.univ : Set ℝ) = insert 1 ({1}ᶜ) by
              ext y; exact ⟨fun _ ↦ by simpa using em (y = 1), fun _ ↦ trivial⟩,
            nhdsWithin_insert, tendsto_sup]
          exact ⟨tendsto_pure_nhds _ _, hnhds⟩
        exact hca.continuousWithinAt
      · have hopen : IsOpen (Set.Ioi (0 : ℝ) \ {1}) := isOpen_Ioi.sdiff isClosed_singleton
        have hcont : ContinuousAt (fun t : ℝ ↦ (t - 1) / Real.log t) x :=
          (continuousAt_id.sub continuousAt_const).div
            (Real.continuousAt_log hx_pos.ne') (Real.log_ne_zero_of_pos_of_ne_one hx_pos hx1)
        have hev : q =ᶠ[𝓝 x] fun t : ℝ ↦ (t - 1) / Real.log t :=
          Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨hx_pos, hx1⟩) fun t ht ↦ by
            have ht0 : t ≠ 0 := ht.1.ne'
            have ht1 : t ≠ 1 := ht.2
            dsimp [q]; simp [ht0, ht1]
        exact (hcont.congr_of_eventuallyEq hev).continuousWithinAt
  have heq : ex1Case2F = fun x ↦ (5 / 6) * (x * Real.log x) + 1 - q x := rfl
  rw [heq]
  exact ((continuousOn_const.mul Real.continuous_mul_log.continuousOn).add
    continuousOn_const).sub hq

/-- **Example 1, Case 2 (`\label{ex;1}` (2))**:
$f(x) = \frac{5}{6} x \log x + 1 - \frac{x - 1}{\log x}$ (continuously extended at $x = 0, 1$)
is a subadditive mutual $f$-information generator. -/
theorem isSubadditiveFGenerator_ex1Case2 : IsSubadditiveFGenerator.{u} ex1Case2F := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun γ x ↦ γ * (γ + 1) * (x * Real.log x) + (1 - x ^ γ)
  have hgen : ∀ᵐ γ ∂μ, IsSubadditiveFGenerator.{u} (F γ) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun γ hγ ↦ by
      have hα : γ * (1 - γ) * (1 + γ) / (1 - γ) ≤ γ * (γ + 1) :=
        le_of_eq (by field_simp [(sub_pos.mpr hγ.2).ne']; ring)
      have hbase := isSubadditiveFGenerator_ex1_base.{u} (aTilde := 0) hγ
        (mul_pos hγ.1 (sub_pos.mpr hγ.2)) hα
      refine isSubadditiveFGenerator_congr (fun x _ ↦ ?_) hbase
      have hcoeff : γ * (1 - γ) / (γ * (γ - 1)) = -1 := by
        field_simp [hγ.1.ne', (sub_ne_zero.mpr hγ.2.ne)]; ring
      simp only [F, hcoeff]; ring)
  have hcont : ∀ᵐ γ ∂μ, ContinuousOn (F γ) (Set.Ici 0) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun γ hγ ↦
      ((continuousOn_const.mul Real.continuous_mul_log.continuousOn)).add
        (continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hγ.1.le)))
  have hint : ∀ x ≥ 0, Integrable (fun γ ↦ F γ x) μ := fun x hx ↦ by
    have h1 : IntegrableOn (fun γ : ℝ ↦ γ * (γ + 1) * (x * Real.log x)) (Set.Ioo 0 1) volume :=
      (((continuous_id.mul (continuous_id.add continuous_const)).mul
        continuous_const).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have h2 : IntegrableOn (fun γ : ℝ ↦ 1 - x ^ γ) (Set.Ioo 0 1) volume := by
      rcases eq_or_lt_of_le hx with rfl | hxp
      · exact (continuousOn_const (c := (1 : ℝ)).integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self).congr_fun
          (fun γ hγ ↦ by simp [Real.zero_rpow hγ.1.ne']) measurableSet_Ioo
      · exact ((continuous_const.sub (continuous_const.rpow continuous_id
          fun _ ↦ Or.inl hxp.ne')).continuousOn.integrableOn_Icc).mono_set
          Set.Ioo_subset_Icc_self
    exact h1.add h2
  have hint_gen := isSubadditiveFGenerator_integral.{u} μ hgen hcont hint
  exact isSubadditiveFGenerator_congr (fun x hx ↦ (ex1Case2F_eq_integral hx.le).symm) hint_gen

/-! ### 4. Example 1 Case 3: logistic-type generator -/

/-- Generator for Example 1, Case 3: $2 x \log x - (x + 1) \log\left(\frac{x + 1}{2}\right)$. -/
noncomputable def ex1Case3F (x : ℝ) : ℝ :=
  2 * (x * Real.log x) - (x + 1) * Real.log ((x + 1) / 2)

/-- Unapplied definitional unfolding of `ex1Case3F`. -/
theorem ex1Case3F_def :
    ex1Case3F = fun x ↦ 2 * (x * Real.log x) - (x + 1) * Real.log ((x + 1) / 2) := by rfl

/-- Pointwise evaluation of `ex1Case3F`. -/
@[simp] theorem ex1Case3F_apply (x : ℝ) :
    ex1Case3F x = 2 * (x * Real.log x) - (x + 1) * Real.log ((x + 1) / 2) := by rfl

/-- Continuity of `ex1Case3F` on `[0, ∞)`. -/
theorem ex1Case3_continuousOn : ContinuousOn ex1Case3F (Set.Ici 0) :=
  (continuousOn_const.mul Real.continuous_mul_log.continuousOn).sub
    ((continuousOn_id.add continuousOn_const).mul
      (((continuousOn_id.add continuousOn_const).div_const 2).log
        fun x hx ↦ by simp only [Pi.add_apply, id_eq]; linarith [mem_Ici.mp hx]))

private lemma deriv_mul_div_add_one {b t : ℝ} (ht : 0 < t) :
    deriv (fun u : ℝ ↦ b * u / (u + 1)) t = b / (t + 1) ^ 2 := by
  have ht1 : t + 1 ≠ 0 := by linarith
  have d := ((hasDerivAt_id t).const_mul b).div ((hasDerivAt_id t).add_const 1) ht1
  refine (d.congr_deriv ?_).deriv
  simp only [id_eq]; field_simp [ht1]; ring

private lemma deriv2_mul_div_add_one {b x : ℝ} (hx : 0 < x) :
    deriv (deriv (fun u : ℝ ↦ b * u / (u + 1))) x = -2 * b / (x + 1) ^ 3 := by
  have hx1 : x + 1 ≠ 0 := by linarith
  have d := ((((hasDerivAt_id' x).add_const 1).fun_pow 2).fun_inv
    (pow_ne_zero 2 hx1)).const_mul b
  exact ((d.congr_deriv (by field_simp [hx1]; ring)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx)
      fun t ht ↦ by rw [deriv_mul_div_add_one ht, div_eq_mul_inv])).deriv

/-- Constant $\mathtt{K}_s(x) = b$ for $s(t) = b \frac{t}{t + 1}$ on $(0, \infty)$. -/
theorem corollary1K_div_add_one {b x : ℝ} (hb : b ≠ 0) (hx : 0 < x) :
    corollary1K (fun t : ℝ ↦ b * t / (t + 1)) x = b := by
  rw [corollary1K_apply, deriv_mul_div_add_one hx, deriv2_mul_div_add_one hx]
  have hx1 : x + 1 ≠ 0 := by linarith
  field_simp [hb, hx1]

/-- Closed form of `corollary1F` for $s(t) = b \frac{t}{t + 1}$ on $(0, \infty)$. -/
theorem corollary1F_div_add_one {α b x : ℝ} (hx : 0 < x) :
    corollary1F α (fun t : ℝ ↦ b * t / (t + 1)) x =
      (α + b) * (x * Real.log x) - b * (x + 1) * Real.log ((x + 1) / 2) := by
  have hi : IntervalIntegrable (fun t : ℝ ↦ (x - t) * (b * t / (t + 1)) / t ^ 2) volume 1 x :=
    ContinuousOn.intervalIntegrable (fun t ht ↦ by
      have hp := mem_Ioi_of_mem_uIcc_one hx ht
      exact (((continuousAt_const.sub continuousAt_id).mul
        ((continuousAt_const.mul continuousAt_id).div (continuousAt_id.add continuousAt_const)
          (by simp only [Pi.add_apply, id_eq]; linarith))).div (continuousAt_id.pow 2)
        (pow_ne_zero 2 hp.ne')).continuousWithinAt)
  let F : ℝ → ℝ := fun t ↦ b * (x * Real.log t - (x + 1) * Real.log (t + 1))
  have hd : ∀ t ∈ Set.uIcc 1 x,
      HasDerivAt F ((x - t) * (b * t / (t + 1)) / t ^ 2) t := fun t ht ↦ by
    have hp := mem_Ioi_of_mem_uIcc_one hx ht
    have ht1 : t + 1 ≠ 0 := by linarith
    have d := (((Real.hasDerivAt_log hp.ne').const_mul x).fun_sub
      (((Real.hasDerivAt_log ht1).comp t ((hasDerivAt_id t).add_const 1)).const_mul
        (x + 1))).const_mul b
    refine d.congr_deriv ?_
    simp only [mul_one]; field_simp [hp.ne', ht1]; ring
  rw [corollary1F_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  dsimp only [F]
  have hx1 : 0 < x + 1 := by linarith
  rw [Real.log_one, mul_zero, zero_sub, Real.log_div hx1.ne' (by norm_num)]
  ring

/-- General family from Appendix `\label{ex;1:p}` (Third Case): for $b > 0$, $\alpha \ge b$,
and $\widetilde{a} \in \mathbb{R}$,
$(\alpha + b) x \log x - b (x + 1) \log\left(\frac{x + 1}{2}\right) + \widetilde{a}(x - 1)$
is a subadditive generator. -/
theorem isSubadditiveFGenerator_ex1Case3_family {b α aTilde : ℝ} (hb : 0 < b) (hα : b ≤ α) :
    IsSubadditiveFGenerator.{u} (fun x : ℝ ↦
      (α + b) * (x * Real.log x) - b * (x + 1) * Real.log ((x + 1) / 2) + aTilde * (x - 1)) := by
  let s : ℝ → ℝ := fun t ↦ b * t / (t + 1)
  have hs_c2 : ContDiffOn ℝ 2 s (Set.Ioi 0) :=
    (contDiffOn_const.mul contDiffOn_id).div (contDiffOn_id.add contDiffOn_const)
      fun _ hx ↦ by linarith [mem_Ioi.mp hx]
  have hs_pos : ∀ x > 0, 0 < s x := fun x hx ↦ div_pos (mul_pos hb hx) (by linarith)
  have hs_neg : ∀ x > 0, deriv (deriv s) x < 0 := fun x hx ↦ by
    rw [show deriv (deriv s) x = -2 * b / (x + 1) ^ 3 from deriv2_mul_div_add_one hx]
    have hpos : 0 < (x + 1) ^ 3 := by positivity
    exact div_neg_of_neg_of_pos (by linarith) hpos
  have hK_conc : ConcaveOn ℝ (Set.Ioi 0) (corollary1K s) :=
    (concaveOn_const b (convex_Ioi 0)).congr fun x hx ↦ (corollary1K_div_add_one hb.ne' hx).symm
  have hK1 : corollary1K s 1 ≤ α := by rw [corollary1K_div_add_one hb.ne' zero_lt_one]; exact hα
  have hcor := isSubadditiveFGenerator_corollary1.{u} hs_c2 hs_pos hs_neg hK_conc
    (hb.trans_le hα) hK1
  have hsh := isSubadditiveFGenerator_add_mul_sub_one.{u} aTilde hcor
  refine isSubadditiveFGenerator_congr (fun x hx ↦ ?_) hsh
  rw [corollary1F_div_add_one hx]

/-- **Example 1, Case 3 (`\label{ex;1}` (3))**:
$f(x) = 2 x \log x - (x + 1) \log\left(\frac{x + 1}{2}\right)$ is a subadditive mutual
$f$-information generator. -/
theorem isSubadditiveFGenerator_ex1Case3 : IsSubadditiveFGenerator.{u} ex1Case3F := by
  have hfam := isSubadditiveFGenerator_ex1Case3_family.{u} (b := 1) (α := 1) (aTilde := 0)
    zero_lt_one le_rfl
  refine isSubadditiveFGenerator_congr (fun x _ ↦ ?_) hfam
  simp only [ex1Case3F_apply]; ring

/-! ### 5. Example 1 Case 4: logarithmic integral generator -/

/-- Generator for Example 1, Case 4:
$x \log x + \frac{1}{4} \int_1^x (x - t) \frac{\log(1 + t)}{t^2}\,dt$. -/
noncomputable def ex1Case4F (x : ℝ) : ℝ :=
  x * Real.log x + (1 / 4) * ∫ t in (1 : ℝ)..x, (x - t) * Real.log (1 + t) / t ^ 2

/-- Unapplied definitional unfolding of `ex1Case4F`. -/
theorem ex1Case4F_def :
    ex1Case4F = fun x ↦
      x * Real.log x + (1 / 4) * ∫ t in (1 : ℝ)..x, (x - t) * Real.log (1 + t) / t ^ 2 := by rfl

/-- Pointwise evaluation of `ex1Case4F`. -/
@[simp] theorem ex1Case4F_apply (x : ℝ) :
    ex1Case4F x =
      x * Real.log x + (1 / 4) * ∫ t in (1 : ℝ)..x, (x - t) * Real.log (1 + t) / t ^ 2 := by rfl

private lemma deriv_mul_log_one_add {b t : ℝ} (ht : 0 < t) :
    deriv (fun u : ℝ ↦ b * Real.log (1 + u)) t = b / (1 + t) := by
  have ht1 : 1 + t ≠ 0 := by linarith
  have d := ((Real.hasDerivAt_log ht1).comp t ((hasDerivAt_id t).const_add 1)).const_mul b
  refine (d.congr_deriv ?_).deriv; simp only [mul_one]; ring

private lemma deriv2_mul_log_one_add {b x : ℝ} (hx : 0 < x) :
    deriv (deriv (fun u : ℝ ↦ b * Real.log (1 + u))) x = -b / (1 + x) ^ 2 := by
  have hx1 : 1 + x ≠ 0 := by linarith
  have d := (((hasDerivAt_id' x).const_add 1).fun_inv hx1).const_mul b
  exact ((d.congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx)
      fun t ht ↦ by rw [deriv_mul_log_one_add ht, div_eq_mul_inv])).deriv

/-- Computation of $\mathtt{K}_s(x)$ for $s(t) = b \log(1 + t)$:
$\mathtt{K}_s(x) = b (\log(1 + x) + 2)$ on $(0, \infty)$. -/
theorem corollary1K_log_one_add {b x : ℝ} (hb : b ≠ 0) (hx : 0 < x) :
    corollary1K (fun t : ℝ ↦ b * Real.log (1 + t)) x = b * (Real.log (1 + x) + 2) := by
  rw [corollary1K_apply, deriv_mul_log_one_add hx, deriv2_mul_log_one_add hx]
  have hx1 : 1 + x ≠ 0 := by linarith
  field_simp [hb, hx1]

/-- General family from Appendix `\label{ex;1:p}` (Fourth Case): for $b > 0$ and
$\alpha \ge b (2 + \log 2)$, $\alpha x \log x + b \int_1^x (x - t) \frac{\log(1 + t)}{t^2}\,dt$
is a subadditive generator. -/
theorem isSubadditiveFGenerator_ex1Case4_family {b α : ℝ} (hb : 0 < b)
    (hα : b * (2 + Real.log 2) ≤ α) :
    IsSubadditiveFGenerator.{u} (corollary1F α (fun t : ℝ ↦ b * Real.log (1 + t))) := by
  let s : ℝ → ℝ := fun t ↦ b * Real.log (1 + t)
  have hs_c2 : ContDiffOn ℝ 2 s (Set.Ioi 0) :=
    contDiffOn_const.mul ((contDiffOn_const.add contDiffOn_id).log
      fun _ hx ↦ by simp only [id_eq]; linarith [mem_Ioi.mp hx])
  have hs_pos : ∀ x > 0, 0 < s x := fun x hx ↦
    mul_pos hb (Real.log_pos (by linarith))
  have hs_neg : ∀ x > 0, deriv (deriv s) x < 0 := fun x hx ↦ by
    rw [show deriv (deriv s) x = -b / (1 + x) ^ 2 from deriv2_mul_log_one_add hx]
    have hpos : 0 < (1 + x) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hb) hpos
  have hlog_conc : ConcaveOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ Real.log (1 + x)) := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b' ha hb' hab ↦ ?_⟩
    have hx1 : 1 + x ∈ Set.Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith [mem_Ioi.mp hx])
    have hy1 : 1 + y ∈ Set.Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith [mem_Ioi.mp hy])
    have hcv := strictConcaveOn_log_Ioi.concaveOn.2 hx1 hy1 ha hb' hab
    simp only [smul_eq_mul] at hcv ⊢
    rwa [show a * (1 + x) + b' * (1 + y) = 1 + (a * x + b' * y) by linear_combination hab] at hcv
  have hK_conc : ConcaveOn ℝ (Set.Ioi 0) (corollary1K s) :=
    ((hlog_conc.add (concaveOn_const 2 (convex_Ioi 0))).smul hb.le).congr
      fun x hx ↦ (corollary1K_log_one_add hb.ne' hx).symm
  have hα_pos : 0 < α := lt_of_lt_of_le (mul_pos hb (by linarith [Real.log_pos one_lt_two])) hα
  have hK1 : corollary1K s 1 ≤ α := by
    rw [corollary1K_log_one_add hb.ne' zero_lt_one, show (1 : ℝ) + 1 = 2 by ring, add_comm]
    exact hα
  exact isSubadditiveFGenerator_corollary1.{u} hs_c2 hs_pos hs_neg hK_conc hα_pos hK1

/-- Continuity of the Case 4 family on `[0, ∞)`. -/
theorem ex1Case4_family_continuousOn (α b : ℝ) :
    ContinuousOn (corollary1F α (fun t : ℝ ↦ b * Real.log (1 + t))) (Set.Ici 0) := by
  have hs_cont : ContinuousOn (fun t : ℝ ↦ b * Real.log (1 + t)) (Set.Ioi 0) :=
    continuousOn_const.mul ((continuousOn_const.add continuousOn_id).log
      fun _ ht ↦ by simp only [Pi.add_apply, id_eq]; linarith [mem_Ioi.mp ht])
  have hint : IntervalIntegrable (fun t : ℝ ↦ b * Real.log (1 + t) / t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ b * Real.log (1 + t) / t)
        (volume.restrict (Set.Ioc 0 1)) :=
      (hs_cont.div continuousOn_id fun _ ht ↦ ne_of_gt ht).mono Set.Ioc_subset_Ioi_self
        |>.aestronglyMeasurable measurableSet_Ioc
    refine IntegrableOn.of_bound
      (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) hmeas |b| ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦ ?_)
    have h1 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith [ht.1])
    have h2 : Real.log (1 + t) ≤ t := by
      linarith [Real.log_le_sub_one_of_pos (by linarith [ht.1] : 0 < 1 + t)]
    have hdiv : ‖Real.log (1 + t) / t‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (div_nonneg h1 ht.1.le), div_le_one ht.1]
      exact h2
    calc ‖b * Real.log (1 + t) / t‖ = |b| * ‖Real.log (1 + t) / t‖ := by
          rw [mul_div_assoc, norm_mul, Real.norm_eq_abs]
      _ ≤ |b| * 1 := mul_le_mul_of_nonneg_left hdiv (abs_nonneg b)
      _ = |b| := mul_one _
  exact corollary1_continuousOn α hs_cont hint

private lemma ex1Case4F_eq_corollary1F :
    ex1Case4F = corollary1F 1 (fun t : ℝ ↦ (1 / 4) * Real.log (1 + t)) := by
  ext x
  rw [ex1Case4F_apply, corollary1F_apply, one_mul, ← intervalIntegral.integral_const_mul]
  congr 1; apply intervalIntegral.integral_congr; intro t _; ring

/-- **Example 1, Case 4 (`\label{ex;1}` (4))**:
$f(x) = x \log x + \frac{1}{4} \int_1^x (x - t) \frac{\log(1 + t)}{t^2}\,dt$ is a subadditive
mutual $f$-information generator. -/
theorem isSubadditiveFGenerator_ex1Case4 : IsSubadditiveFGenerator.{u} ex1Case4F := by
  rw [ex1Case4F_eq_corollary1F]
  refine isSubadditiveFGenerator_ex1Case4_family.{u} (by norm_num) ?_
  linarith [Real.log_two_lt_d9]

/-- Continuity of `ex1Case4F` on `[0, ∞)`. -/
theorem ex1Case4_continuousOn : ContinuousOn ex1Case4F (Set.Ici 0) := by
  rw [ex1Case4F_eq_corollary1F]
  exact ex1Case4_family_continuousOn 1 (1 / 4)

end Papers.arxiv_2610_21231
