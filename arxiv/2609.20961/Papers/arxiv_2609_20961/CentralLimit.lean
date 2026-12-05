module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan X. Fang, Junwei Lu, Eran Nevo, Yuan
   Yao, Hailun Zheng, "Unimodality of Independence Polynomials for Sufficiently Large Forests",
   arXiv:2609.20961, https://arxiv.org/abs/2609.20961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20961.RevealStability
public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Uniform Central Limit Theorem for the Hard-Core Model on Finite Forests

Formalization of Section 5 ("A uniform central limit theorem") of `arXiv:2609.20961`,
establishing the normal shift-and-scale comparison bound and the uniform central limit theorem
for the standardized independent-set size `(X - μ) / σ` across all finite forests on `n` vertices
and all fugacities `lam ∈ [1/4, 12]`.

## Main declarations

- `Papers.arxiv_2609_20961.standardizedSizeLaw`: probability distribution of `(X - μ) / σ` on
  $\mathbb{R}$.
- `Papers.arxiv_2609_20961.abs_cdf_gaussianReal_sub_le`: normal shift-and-scale comparison
  inequality $|\Phi((x - h) / \sqrt{r}) - \Phi(x)| \le \sqrt{2}(|h| + |r - 1|)$ for $r \ge 1/2$.
- `Papers.arxiv_2609_20961.exists_uniform_forest_clt`,
  `Papers.arxiv_2609_20961.exists_uniform_standardized_cdf_clt`: uniform central limit theorem
  over all finite forests and all fugacities in `fugacityInterval`.

## Source correspondence

- `tree_unimodality_edited.tex` (`arXiv:2609.20961`), Section 5, Equation , Proposition 5.1, and
  Equation .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20961

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal

/-! ### 1. Standardized Size Distribution -/

section StandardizedLaw

/-- Law of the standardized independent-set size $(X - \mu) / \sigma$ on $\mathbb{R}$. -/
noncomputable def standardizedSizeLaw {V : Type*} [Fintype V] (F : SimpleGraph V) (lam : ℝ) :
    Measure ℝ :=
  (hardCoreSizeLaw F lam).map (fun x ↦ (x - hardCoreMean F lam) / Real.sqrt (hardCoreVar F lam))

/-- Definitional unfolding of `standardizedSizeLaw`. -/
lemma standardizedSizeLaw_def {V : Type*} [Fintype V] (F : SimpleGraph V) (lam : ℝ) :
    standardizedSizeLaw F lam =
      (hardCoreSizeLaw F lam).map
        (fun x ↦ (x - hardCoreMean F lam) / Real.sqrt (hardCoreVar F lam)) := by rfl

/-- `standardizedSizeLaw F lam` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureStandardizedSizeLaw {V : Type*} [Fintype V]
    (F : SimpleGraph V) (lam : ℝ) : IsProbabilityMeasure (standardizedSizeLaw F lam) := by
  rw [standardizedSizeLaw_def]; infer_instance

/-- Left-tail probability of `standardizedSizeLaw F lam` in terms of `hardCoreSizeLaw`. -/
lemma measureReal_standardizedSizeLaw_Iic {V : Type*} [Fintype V] (F : SimpleGraph V)
    (lam x : ℝ) :
    (standardizedSizeLaw F lam).real (Set.Iic x) =
      (hardCoreSizeLaw F lam).real
        {y | (y - hardCoreMean F lam) / Real.sqrt (hardCoreVar F lam) ≤ x} := by
  rw [standardizedSizeLaw_def, map_measureReal_apply (by fun_prop) measurableSet_Iic]; rfl

end StandardizedLaw

/-! ### 2. Normal Shift-and-Scale Comparison -/

section NormalComparison

private lemma gaussianPDFReal_zero_one_le_one (u : ℝ) : gaussianPDFReal 0 1 u ≤ 1 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hpi : 1 ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := (inv_le_one_iff₀).mpr (Or.inr hpi)
  have hexp : Real.exp (-(u ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  nlinarith [Real.exp_pos (-(u ^ 2 / 2))]

private lemma abs_mul_gaussianPDFReal_zero_one_le_one (u : ℝ) :
    |u| * gaussianPDFReal 0 1 u ≤ 1 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hpi : 1 ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  have hinv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := (inv_le_one_iff₀).mpr (Or.inr hpi)
  have hu_le : |u| ≤ u ^ 2 / 2 + 1 := by
    have hsq := sq_nonneg (|u| - 1); rw [sub_sq, sq_abs] at hsq; linarith
  have hexp_le : |u| * Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
    have h2 := mul_le_mul_of_nonneg_right
      (hu_le.trans (Real.add_one_le_exp (u ^ 2 / 2))) (Real.exp_pos (-(u ^ 2 / 2))).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  calc |u| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (|u| * Real.exp (-(u ^ 2 / 2))) := by ring
    _ ≤ 1 * 1 := mul_le_mul hinv_le hexp_le (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-- Shift-and-scale comparison for the standard normal cumulative distribution function
(`eq:normal-comparison`): for any $r \ge 1/2$ and $h, x \in \mathbb{R}$,
$|\Phi((x - h)/\sqrt{r}) - \Phi(x)| \le \sqrt{2}(|h| + |r - 1|)$. -/
theorem abs_cdf_gaussianReal_sub_le {r : ℝ} (hr : 1 / 2 ≤ r) (h x : ℝ) :
    |cdf (gaussianReal 0 1) ((x - h) / Real.sqrt r) - cdf (gaussianReal 0 1) x| ≤
      Real.sqrt 2 * (|h| + |r - 1|) := by
  have hr_pos : 0 < r := by linarith
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hinv_sqrt_le : (Real.sqrt r)⁻¹ ≤ Real.sqrt 2 := by
    refine (inv_le_iff_one_le_mul₀ hsqrt_pos).mpr ?_
    rw [← Real.sqrt_mul zero_le_two, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hshift :
      |cdf (gaussianReal 0 1) ((x - h) / Real.sqrt r) - cdf (gaussianReal 0 1) (x / Real.sqrt r)| ≤
        Real.sqrt 2 * |h| := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := cdf (gaussianReal 0 1)) (f' := gaussianPDFReal 0 1) (s := Set.univ) (C := 1)
      (fun u _ ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero u).hasDerivWithinAt)
      (fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 u)]
        exact gaussianPDFReal_zero_one_le_one u)
      convex_univ (Set.mem_univ (x / Real.sqrt r)) (Set.mem_univ ((x - h) / Real.sqrt r))
    have hdiff : |(x - h) / Real.sqrt r - x / Real.sqrt r| = |h| * (Real.sqrt r)⁻¹ := by
      rw [show (x - h) / Real.sqrt r - x / Real.sqrt r = -(h / Real.sqrt r) by ring, abs_neg,
        abs_div, abs_of_pos hsqrt_pos, div_eq_mul_inv]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, hdiff] at hmvt
    calc |cdf (gaussianReal 0 1) ((x - h) / Real.sqrt r) -
            cdf (gaussianReal 0 1) (x / Real.sqrt r)|
        ≤ |h| * (Real.sqrt r)⁻¹ := hmvt
      _ ≤ |h| * Real.sqrt 2 := mul_le_mul_of_nonneg_left hinv_sqrt_le (abs_nonneg h)
      _ = Real.sqrt 2 * |h| := mul_comm _ _
  have hscale :
      |cdf (gaussianReal 0 1) (x / Real.sqrt r) - cdf (gaussianReal 0 1) x| ≤
        Real.sqrt 2 * |r - 1| := by
    let g : ℝ → ℝ := fun s ↦ cdf (gaussianReal 0 1) (x / Real.sqrt s)
    let g' : ℝ → ℝ := fun s ↦ gaussianPDFReal 0 1 (x / Real.sqrt s) * (-(x / Real.sqrt s) / (2 * s))
    have hderiv : ∀ s ∈ Set.Ici (1 / 2 : ℝ), HasDerivWithinAt g (g' s) (Set.Ici (1 / 2 : ℝ)) s := by
      intro s hs
      have hs_ge : (1 / 2 : ℝ) ≤ s := hs
      have hs_pos : 0 < s := by linarith
      have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
      have hdiv : HasDerivAt (fun t : ℝ ↦ x / Real.sqrt t) (-(x / Real.sqrt s) / (2 * s)) s := by
        refine ((hasDerivAt_const s x).div (Real.hasDerivAt_sqrt hs_pos.ne')
          hsq_pos.ne').congr_deriv ?_
        rw [Real.sq_sqrt hs_pos.le]; field_simp [hs_pos.ne', hsq_pos.ne']; ring
      exact ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (x / Real.sqrt s)).comp
        s hdiv).hasDerivWithinAt
    have hbound : ∀ s ∈ Set.Ici (1 / 2 : ℝ), ‖g' s‖ ≤ Real.sqrt 2 := by
      intro s hs
      have hs_ge : (1 / 2 : ℝ) ≤ s := hs
      have hs_pos : 0 < s := by linarith
      have h2s : 1 ≤ 2 * s := by linarith
      dsimp only [g']
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _), abs_div,
        abs_neg, abs_of_pos (mul_pos zero_lt_two hs_pos)]
      have hnum : gaussianPDFReal 0 1 (x / Real.sqrt s) * (|x / Real.sqrt s| / (2 * s)) ≤ 1 := by
        rw [← mul_div_assoc, mul_comm (gaussianPDFReal 0 1 _)]
        exact div_le_one_of_le₀ ((abs_mul_gaussianPDFReal_zero_one_le_one _).trans h2s)
          (by positivity)
      exact hnum.trans (Real.one_le_sqrt.mpr one_le_two)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (convex_Ici (1 / 2 : ℝ)) (by norm_num : (1 : ℝ) ∈ Set.Ici (1 / 2 : ℝ)) hr
    simpa only [g, Real.sqrt_one, div_one, Real.norm_eq_abs] using hmvt
  calc |cdf (gaussianReal 0 1) ((x - h) / Real.sqrt r) - cdf (gaussianReal 0 1) x|
      ≤ |cdf (gaussianReal 0 1) ((x - h) / Real.sqrt r) -
            cdf (gaussianReal 0 1) (x / Real.sqrt r)| +
          |cdf (gaussianReal 0 1) (x / Real.sqrt r) - cdf (gaussianReal 0 1) x| :=
        abs_sub_le _ _ _
    _ ≤ Real.sqrt 2 * |h| + Real.sqrt 2 * |r - 1| := add_le_add hshift hscale
    _ = Real.sqrt 2 * (|h| + |r - 1|) := by ring

end NormalComparison

/-! ### 3. Conditional Berry–Esseen Estimate and Uniform Forest CLT -/

section UniformCLT

private lemma measure_list_sum_apply {α : Type*} [MeasurableSpace α]
    (l : List (Measure α)) (s : Set α) : l.sum s = (l.map (· s)).sum := by
  induction l with
  | nil => simp
  | cons m l ih => rw [List.sum_cons, add_apply, ih, List.map_cons, List.sum_cons]

private lemma ennreal_toReal_list_sum {l : List ℝ≥0∞} (hl : ∀ a ∈ l, a ≠ ⊤) :
    l.sum.toReal = (l.map ENNReal.toReal).sum ∧ l.sum ≠ ⊤ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ≠ ⊤ := hl a List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
    exact ⟨by rw [List.sum_cons, ENNReal.toReal_add ha ih2, ih1, List.map_cons, List.sum_cons],
      ENNReal.add_ne_top.mpr ⟨ha, ih2⟩⟩

private lemma list_sum_map_sub_const_prob {α : Type*} (l : List α) (w f : α → ℝ)
    (hw : (l.map w).sum = 1) (c : ℝ) :
    (l.map f).sum - c = (l.map fun a ↦ f a - w a * c).sum := by
  have hcomb (k : List α) :
      (k.map fun a ↦ f a - w a * c).sum = (k.map f).sum - (k.map w).sum * c := by
    induction k with
    | nil => simp
    | cons a k ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hcomb l, hw, one_mul]

private lemma abs_list_sum_le_sum_abs {α : Type*} (l : List α) (f : α → ℝ) :
    |(l.map f).sum| ≤ (l.map fun a ↦ |f a|).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

private lemma list_sum_map_le {α : Type*} (l : List α) {f g : α → ℝ}
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]

private lemma list_sum_map_nonneg {α : Type*} (l : List α) {f : α → ℝ}
    (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (h a List.mem_cons_self) (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private lemma list_sum_mul_abs_le_sqrt_sum_mul_sq {α : Type*} (l : List α) (w x : α → ℝ)
    (hw : ∀ a ∈ l, 0 ≤ w a) (hsum : (l.map w).sum = 1) :
    (l.map fun a ↦ w a * |x a|).sum ≤ Real.sqrt ((l.map fun a ↦ w a * x a ^ 2).sum) := by
  let S₁ : ℝ := (l.map fun a ↦ w a * |x a|).sum
  let S₂ : ℝ := (l.map fun a ↦ w a * x a ^ 2).sum
  refine Real.le_sqrt_of_sq_le ?_
  have hnn : 0 ≤ (l.map fun a ↦ w a * (|x a| - S₁) ^ 2).sum :=
    list_sum_map_nonneg l fun a ha ↦ mul_nonneg (hw a ha) (sq_nonneg _)
  have hquad : ∀ k : List α,
      (k.map fun a ↦ w a * (|x a| - S₁) ^ 2).sum =
        (k.map fun a ↦ w a * x a ^ 2).sum -
          2 * S₁ * (k.map fun a ↦ w a * |x a|).sum + S₁ ^ 2 * (k.map w).sum := by
    intro k; induction k with
    | nil => simp
    | cons a k ih => simp only [List.map_cons, List.sum_cons, ih]; rw [sub_sq, sq_abs]; ring
  rw [hquad l, hsum] at hnn
  dsimp only [S₁, S₂] at hnn
  linarith

private lemma hardCoreMean_le_card {W : Type*} [Fintype W] (H : SimpleGraph W) {lam : ℝ}
    (hlam : 0 ≤ lam) : hardCoreMean H lam ≤ (Fintype.card W : ℝ) := by
  rw [hardCoreMean_def, div_le_iff₀ (partitionFun_pos H hlam), partitionFun_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ J)) (pow_nonneg hlam _)

private lemma hardCoreSizeLaw_measureReal_sub_cdf_le_of_hasSmallComponents
    {W : Type*} [Fintype W] (G : SimpleGraph W) {b : ℕ} (hb : hasSmallComponents G b)
    {lam : ℝ} (hlam : 0 ≤ lam) (hS_pos : 0 < hardCoreVar G lam) (y : ℝ) :
    |(hardCoreSizeLaw G lam).real
        {z | (z - hardCoreMean G lam) / Real.sqrt (hardCoreVar G lam) ≤ y} -
      cdf (gaussianReal 0 1) y| ≤ 27 * (b : ℝ) / Real.sqrt (hardCoreVar G lam) := by
  classical
  rw [hasSmallComponents_def] at hb
  let C := G.ConnectedComponent
  let m : ℕ := Fintype.card C
  let e : Fin m ≃ C := (Fintype.equivFin C).symm
  let H (c : C) : SimpleGraph ↥(componentFinset c : Set W) := G.induce (componentFinset c : Set W)
  let ν (c : C) : Measure ℝ := hardCoreSizeLaw (H c) lam
  let P : Measure (C → ℝ) := Measure.pi ν
  let μc (c : C) : ℝ := hardCoreMean (H c) lam
  let X (j : ℕ) (ω : C → ℝ) : ℝ := if hj : j < m then ω (e ⟨j, hj⟩) - μc (e ⟨j, hj⟩) else 0
  have hX_meas : ∀ j < m, AEMeasurable (X j) P := fun j hj ↦ by
    have hfun : X j = fun ω : C → ℝ ↦ ω (e ⟨j, hj⟩) - μc (e ⟨j, hj⟩) := by ext ω; simp [X, hj]
    rw [hfun]; exact ((measurable_pi_apply (e ⟨j, hj⟩)).sub_const _).aemeasurable
  have hind : iIndepFun ((Finset.range m).restrict X) P := by
    let g : C → (C → ℝ) → ℝ := fun c ω ↦ ω c - μc c
    have hg : iIndepFun g P := iIndepFun_pi (fun c ↦ (measurable_id.sub_const (μc c)).aemeasurable)
    let ι_map : ↥(Finset.range m) → C := fun ⟨j, hj⟩ ↦ e ⟨j, Finset.mem_range.mp hj⟩
    have hinj : Function.Injective ι_map := by
      rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
      exact Subtype.ext (congrArg Fin.val (e.injective heq))
    have heq_fn : (Finset.range m).restrict X = fun p : ↥(Finset.range m) ↦ g (ι_map p) := by
      ext ⟨j, hj⟩ ω; simp [Finset.restrict, X, g, ι_map, Finset.mem_range.mp hj]
    rw [heq_fn]; exact hg.precomp hinj
  have hcomp_ae : ∀ c : C, ∀ᵐ u ∂(ν c), |u - μc c| ≤ (b : ℝ) := fun c ↦ by
    have hcard : Fintype.card ↥(componentFinset c : Set W) ≤ b := by
      simpa only [Finset.coe_sort_coe, Fintype.card_coe] using (card_componentFinset c).symm ▸ hb c
    have hμ0 : 0 ≤ μc c := hardCoreMean_nonneg (H c) hlam
    have hμb : μc c ≤ (b : ℝ) := (hardCoreMean_le_card (H c) hlam).trans (Nat.cast_le.mpr hcard)
    filter_upwards [ae_mem_Icc_hardCoreSizeLaw (H c) hlam] with u hu
    have hu_b : u ≤ (b : ℝ) := hu.2.trans (Nat.cast_le.mpr hcard)
    exact abs_le.mpr ⟨by linarith [hu.1, hμb], by linarith [hμ0, hu_b]⟩
  have hX_ae : ∀ j (hj : j < m), ∀ᵐ ω ∂P, |X j ω| ≤ (b : ℝ) := fun j hj ↦ by
    have hmp := measurePreserving_eval ν (e ⟨j, hj⟩)
    filter_upwards [hmp.quasiMeasurePreserving.ae (hcomp_ae (e ⟨j, hj⟩))] with ω hω
    simpa [X, hj] using hω
  have hint3 : ∀ j < m, Integrable (fun ω ↦ |X j ω| ^ 3) P := fun j hj ↦ by
    refine Integrable.of_mem_Icc 0 ((b : ℝ) ^ 3)
      ((continuous_abs.pow 3).measurable.comp_aemeasurable (hX_meas j hj)) ?_
    filter_upwards [hX_ae j hj] with ω hω
    exact ⟨pow_nonneg (abs_nonneg _) 3, pow_le_pow_left₀ (abs_nonneg _) hω 3⟩
  have hint2 : ∀ j < m, Integrable (fun ω ↦ X j ω ^ 2) P := fun j hj ↦ by
    refine Integrable.of_mem_Icc 0 ((b : ℝ) ^ 2)
      ((measurable_id.pow_const 2).comp_aemeasurable (hX_meas j hj)) ?_
    filter_upwards [hX_ae j hj] with ω hω
    refine ⟨sq_nonneg _, ?_⟩
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hmean : ∀ j < m, ∫ ω, X j ω ∂P = 0 := fun j hj ↦ by
    have hmp := measurePreserving_eval ν (e ⟨j, hj⟩)
    have h_int_eq : ∫ ω, X j ω ∂P = ∫ u, (u - μc (e ⟨j, hj⟩)) ∂(ν (e ⟨j, hj⟩)) := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply (e ⟨j, hj⟩)).aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [X, hj])
    have hint_u : Integrable (fun u : ℝ ↦ u) (ν (e ⟨j, hj⟩)) :=
      Integrable.of_mem_Icc 0 (b : ℝ) measurable_id.aemeasurable (by
        filter_upwards [ae_mem_Icc_hardCoreSizeLaw (H (e ⟨j, hj⟩)) hlam] with u hu
        have hcard : Fintype.card ↥(componentFinset (e ⟨j, hj⟩) : Set W) ≤ b := by
          simpa only [Finset.coe_sort_coe, Fintype.card_coe] using
            (card_componentFinset (e ⟨j, hj⟩)).symm ▸ hb (e ⟨j, hj⟩)
        exact ⟨hu.1, hu.2.trans (Nat.cast_le.mpr hcard)⟩)
    rw [h_int_eq, integral_sub hint_u (integrable_const _), integral_id_hardCoreSizeLaw _ hlam,
      integral_const, probReal_univ, one_smul, sub_self]
  have hvar_j : ∀ j (hj : j < m), ∫ ω, X j ω ^ 2 ∂P = hardCoreVar (H (e ⟨j, hj⟩)) lam :=
    fun j hj ↦ by
      have hmp := measurePreserving_eval ν (e ⟨j, hj⟩)
      have h_int_eq : ∫ ω, X j ω ^ 2 ∂P = ∫ u, (u - μc (e ⟨j, hj⟩)) ^ 2 ∂(ν (e ⟨j, hj⟩)) := by
        rw [← hmp.map_eq, integral_map (measurable_pi_apply (e ⟨j, hj⟩)).aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop))]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [X, hj])
      rw [h_int_eq,
        integral_hardCoreSizeLaw (H (e ⟨j, hj⟩)) hlam (fun u ↦ (u - μc (e ⟨j, hj⟩)) ^ 2),
        hardCoreVar_def, Finset.sum_div]
      refine Finset.sum_congr rfl fun J _ ↦ ?_; simp only [smul_eq_mul, μc]; ring
  have hB_eq : (∑ j ∈ Finset.range m, ∫ ω, X j ω ^ 2 ∂P) = hardCoreVar G lam := by
    calc (∑ j ∈ Finset.range m, ∫ ω, X j ω ^ 2 ∂P)
        = ∑ j ∈ Finset.range m, if hj : j < m then hardCoreVar (H (e ⟨j, hj⟩)) lam else 0 :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hjm := Finset.mem_range.mp hj
            rw [dite_eq_left hjm, hvar_j j hjm]
      _ = ∑ j : Fin m, hardCoreVar (H (e j)) lam :=
          (Finset.sum_fin_eq_sum_range (fun j ↦ hardCoreVar (H (e j)) lam)).symm
      _ = ∑ c : C, hardCoreVar (H c) lam := Equiv.sum_comp e fun c ↦ hardCoreVar (H c) lam
      _ = hardCoreVar G lam := (hardCoreVar_eq_sum_components G hlam).symm
  have hcube_le :
      (∑ j ∈ Finset.range m, ∫ ω, |X j ω| ^ 3 ∂P) ≤ (b : ℝ) * hardCoreVar G lam := by
    rw [← hB_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjm := Finset.mem_range.mp hj
    rw [← integral_const_mul]
    refine integral_mono_ae (hint3 j hjm) ((hint2 j hjm).const_mul (b : ℝ)) ?_
    filter_upwards [hX_ae j hjm] with ω hω
    calc |X j ω| ^ 3 = |X j ω| * |X j ω| ^ 2 := by ring
      _ = |X j ω| * X j ω ^ 2 := by rw [sq_abs]
      _ ≤ (b : ℝ) * X j ω ^ 2 := mul_le_mul_of_nonneg_right hω (sq_nonneg _)
  have hB_pos : 0 < ∑ j ∈ Finset.range m, ∫ ω, X j ω ^ 2 ∂P := hB_eq.symm ▸ hS_pos
  have hbe := abs_measureReal_sum_le_sub_cdf_gaussianReal_le hX_meas hind hint3 hmean hB_pos y
  have hsum_X : ∀ ω : C → ℝ, ∑ j ∈ Finset.range m, X j ω =
      (∑ c : C, ω c) - hardCoreMean G lam := fun ω ↦ by
    calc ∑ j ∈ Finset.range m, X j ω
        = ∑ j : Fin m, (ω (e j) - μc (e j)) :=
          (Finset.sum_fin_eq_sum_range (fun j ↦ ω (e j) - μc (e j))).symm
      _ = ∑ c : C, (ω c - μc c) := Equiv.sum_comp e fun c ↦ ω c - μc c
      _ = (∑ c : C, ω c) - ∑ c : C, μc c := by rw [Finset.sum_sub_distrib]
      _ = (∑ c : C, ω c) - hardCoreMean G lam := by rw [hardCoreMean_eq_sum_components G hlam]
  have hlaw_eq : P.real {ω | (√(∑ j ∈ Finset.range m, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ *
        ∑ j ∈ Finset.range m, X j ω ≤ y} =
      (hardCoreSizeLaw G lam).real
        {z | (z - hardCoreMean G lam) / Real.sqrt (hardCoreVar G lam) ≤ y} := by
    let E : Set ℝ := {z | (z - hardCoreMean G lam) / Real.sqrt (hardCoreVar G lam) ≤ y}
    have hE_meas : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
    have hmap : (hardCoreSizeLaw G lam).real E =
        P.real ((fun ω : C → ℝ ↦ ∑ c : C, ω c) ⁻¹' E) := by
      rw [hardCoreSizeLaw_eq_map_sum_pi_components G hlam]
      exact map_measureReal_apply (Finset.measurable_sum _ fun c _ ↦ measurable_pi_apply c) hE_meas
    rw [hmap]; congr 1; ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, hB_eq, hsum_X ω, div_eq_inv_mul]
  rw [hlaw_eq] at hbe
  refine hbe.trans ?_
  have hrpow : (∑ j ∈ Finset.range m, ∫ ω, X j ω ^ 2 ∂P) ^ (-(3 / 2 : ℝ)) =
      ((Real.sqrt (hardCoreVar G lam)) ^ 3)⁻¹ := by
    rw [hB_eq, Real.rpow_neg hS_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hS_pos.le]; norm_num
  have hsqrt_sq : Real.sqrt (hardCoreVar G lam) ^ 2 = hardCoreVar G lam :=
    Real.sq_sqrt hS_pos.le
  have hsqrt_ne : Real.sqrt (hardCoreVar G lam) ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
  calc 27 * (∑ j ∈ Finset.range m, ∫ ω, X j ω ^ 2 ∂P) ^ (-(3 / 2 : ℝ)) *
        ∑ j ∈ Finset.range m, ∫ ω, |X j ω| ^ 3 ∂P
      ≤ 27 * ((Real.sqrt (hardCoreVar G lam)) ^ 3)⁻¹ * ((b : ℝ) * hardCoreVar G lam) := by
        rw [hrpow]; exact mul_le_mul_of_nonneg_left hcube_le (by positivity)
    _ = 27 * ((Real.sqrt (hardCoreVar G lam)) ^ 3)⁻¹ *
          ((b : ℝ) * Real.sqrt (hardCoreVar G lam) ^ 2) := by rw [hsqrt_sq]
    _ = 27 * (b : ℝ) / Real.sqrt (hardCoreVar G lam) := by field_simp [hsqrt_ne]

private lemma outcome_cdf_error_le {V : Type*} [Fintype V] (F : SimpleGraph V) (b : ℕ)
    (lam : ℝ) (hlam : 0 ≤ lam) (o : RevealOutcome V)
    (hsmall : hasSmallComponents (F.induce (o.active : Set V)) b)
    (hvar_pos : 0 < hardCoreVar F lam) (x : ℝ) :
    let μ := hardCoreMean F lam
    let σsq := hardCoreVar F lam
    let σ := Real.sqrt σsq
    let p_o := ((hardCoreSizeLaw (F.induce (o.active : Set V)) lam).map
      (· + (o.occupiedOffset : ℝ))).real {y | (y - μ) / σ ≤ x}
    |p_o - cdf (gaussianReal 0 1) x| ≤
      27 * Real.sqrt 2 * (b : ℝ) / σ +
        Real.sqrt 2 * |outcomeMean F o lam - μ| / σ +
        2 / σsq * |outcomeVar F o lam - σsq| := by
  intro μ σsq σ p_o
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar_pos
  have hp_nonneg : 0 ≤ p_o := measureReal_nonneg
  have hp_le_one : p_o ≤ 1 := measureReal_le_one
  have hcdf_nonneg : 0 ≤ cdf (gaussianReal 0 1) x := cdf_nonneg _ x
  have hcdf_le_one : cdf (gaussianReal 0 1) x ≤ 1 := cdf_le_one _ x
  let M_o := outcomeMean F o lam
  let S_o := outcomeVar F o lam
  have hterm1 : 0 ≤ 27 * Real.sqrt 2 * (b : ℝ) / σ := by positivity
  have hterm2 : 0 ≤ Real.sqrt 2 * |M_o - μ| / σ := by positivity
  by_cases hS : σsq / 2 ≤ S_o
  · have hS_pos : 0 < S_o := by linarith
    have hσ_sq : σ ^ 2 = σsq := Real.sq_sqrt hvar_pos.le
    have hsqrtS_pos : 0 < Real.sqrt S_o := Real.sqrt_pos.mpr hS_pos
    have hr : 1 / 2 ≤ S_o / σsq := (le_div_iff₀ hvar_pos).mpr (by linarith)
    let h := (M_o - μ) / σ
    let r := S_o / σsq
    let y := (x - h) / Real.sqrt r
    have hy_eq : Real.sqrt r = Real.sqrt S_o / σ := by
      rw [Real.sqrt_div (outcomeVar_nonneg F o hlam), show Real.sqrt σsq = σ from rfl]
    have hpre_eq :
        ((fun z : ℝ ↦ z + (o.occupiedOffset : ℝ)) ⁻¹' {z | (z - μ) / σ ≤ x}) =
          {z | (z - hardCoreMean (F.induce (o.active : Set V)) lam) / Real.sqrt S_o ≤ y} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, y, h, hy_eq, M_o, outcomeMean_def]
      rw [div_le_iff₀ hσ_pos, div_le_iff₀ hsqrtS_pos]
      have hrhs : (x - ((o.occupiedOffset : ℝ) +
          hardCoreMean (F.induce (o.active : Set V)) lam - μ) / σ) /
          (Real.sqrt S_o / σ) * Real.sqrt S_o =
          x * σ - ((o.occupiedOffset : ℝ) +
            hardCoreMean (F.induce (o.active : Set V)) lam - μ) := by
        field_simp [hσ_pos.ne', hsqrtS_pos.ne']
      rw [hrhs]
      constructor <;> intro hle <;> linarith
    have hp_eq : p_o = (hardCoreSizeLaw (F.induce (o.active : Set V)) lam).real
        {z | (z - hardCoreMean (F.induce (o.active : Set V)) lam) / Real.sqrt S_o ≤ y} := by
      have hE_meas : MeasurableSet {z : ℝ | (z - μ) / σ ≤ x} :=
        measurableSet_le (by fun_prop) measurable_const
      rw [show p_o = ((hardCoreSizeLaw (F.induce (o.active : Set V)) lam).map
          (· + (o.occupiedOffset : ℝ))).real {z | (z - μ) / σ ≤ x} from rfl,
        map_measureReal_apply (measurable_add_const _) hE_meas, hpre_eq]
    have hbe : |p_o - cdf (gaussianReal 0 1) y| ≤ 27 * (b : ℝ) / Real.sqrt S_o := by
      have h0 := hardCoreSizeLaw_measureReal_sub_cdf_le_of_hasSmallComponents
        (F.induce (o.active : Set V)) hsmall hlam (by rwa [← outcomeVar_def F o lam]) y
      rw [← outcomeVar_def F o lam] at h0
      rw [hp_eq]; exact h0
    have hcomp : |cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) x| ≤
        Real.sqrt 2 * (|h| + |r - 1|) :=
      abs_cdf_gaussianReal_sub_le hr h x
    have hbe_bound : 27 * (b : ℝ) / Real.sqrt S_o ≤ 27 * Real.sqrt 2 * (b : ℝ) / σ := by
      have hsq_le : σ / Real.sqrt 2 ≤ Real.sqrt S_o := by
        rw [← Real.sqrt_sq hσ_pos.le, hσ_sq, ← Real.sqrt_div hvar_pos.le 2]
        exact Real.sqrt_le_sqrt hS
      rw [div_le_div_iff₀ hsqrtS_pos hσ_pos]
      have hmul : 27 * (b : ℝ) * σ ≤ 27 * Real.sqrt 2 * (b : ℝ) * (σ / Real.sqrt 2) := by
        have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        field_simp [h2ne]; rfl
      exact hmul.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))
    have hcomp_bound : Real.sqrt 2 * (|h| + |r - 1|) ≤
        Real.sqrt 2 * |M_o - μ| / σ + 2 / σsq * |S_o - σsq| := by
      have hr1 : |r - 1| = |S_o - σsq| / σsq := by
        rw [show r - 1 = (S_o - σsq) / σsq from by
            dsimp [r]; rw [sub_div, div_self hvar_pos.ne'],
          abs_div, abs_of_pos hvar_pos]
      have hh1 : |h| = |M_o - μ| / σ := by
        rw [show h = (M_o - μ) / σ from rfl, abs_div, abs_of_pos hσ_pos]
      have hrt2_le_2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [hh1, hr1, mul_add,
        show Real.sqrt 2 * (|M_o - μ| / σ) = Real.sqrt 2 * |M_o - μ| / σ by ring,
        show Real.sqrt 2 * (|S_o - σsq| / σsq) = Real.sqrt 2 / σsq * |S_o - σsq| by ring]
      gcongr
    have htri := abs_sub_le p_o (cdf (gaussianReal 0 1) y) (cdf (gaussianReal 0 1) x)
    linarith [hbe, hcomp, hbe_bound, hcomp_bound, htri]
  · have hlt : S_o < σsq / 2 := not_le.mp hS
    have h1_le : 1 ≤ 2 / σsq * |S_o - σsq| := by
      have hdiff : σsq / 2 < |S_o - σsq| := by rw [abs_of_neg (by linarith)]; linarith
      rw [show 2 / σsq * |S_o - σsq| = |S_o - σsq| / (σsq / 2) by field_simp [hvar_pos.ne']]
      exact (one_le_div (by linarith)).mpr hdiff.le
    have habs_le_1 : |p_o - cdf (gaussianReal 0 1) x| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

/-- Uniform central limit theorem (`prop:clt`, `eq:clt`): as $n \to \infty$,
$\sup_{F, \lambda \in K, x \in \mathbb{R}}
|\mathbb{P}_\lambda((X - \mu)/\sigma \le x) - \Phi(x)| \to 0$
across all finite forests $F$ on $n$ vertices and all fugacities $\lambda \in [1/4, 12]$. -/
theorem exists_uniform_forest_clt :
    ∀ ε > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {V : Type*} [Fintype V], N₀ ≤ Fintype.card V →
      ∀ (F : SimpleGraph V), F.IsAcyclic → ∀ lam ∈ fugacityInterval, ∀ x : ℝ,
        |(hardCoreSizeLaw F lam).real
            {y | (y - hardCoreMean F lam) / Real.sqrt (hardCoreVar F lam) ≤ x} -
          cdf (gaussianReal 0 1) x| < ε := by
  intro ε hε
  obtain ⟨a, ha, C₁, C₂, hC₁, hC₂, hstab⟩ := exists_reveal_stability_bounds
  obtain ⟨c, _, hc, _, hlinvar⟩ := exists_linear_variance_bounds
  let δ : ℝ := min (1 / 4 : ℝ) ((1 - a) / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith [ha.2])
  let K : ℝ := 54 * Real.sqrt 2 / Real.sqrt c +
    Real.sqrt 2 * Real.sqrt C₁ / Real.sqrt c + 4 * C₂ / c
  have hK_pos : 0 < K := by positivity
  let N₀ : ℕ := max 1 (Nat.floor ((K / ε) ^ (1 / δ)) + 1)
  refine ⟨N₀, le_max_left _ _, fun {V} _ hN F hF lam hlam x ↦ ?_⟩
  have hlam0 : 0 ≤ lam := nonneg_of_mem_fugacityInterval hlam
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < Fintype.card V := lt_of_lt_of_le (Nat.zero_lt_one.trans_le (le_max_left _ _)) hN
  have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
  have hn_r_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let b : ℕ := Nat.ceil (n ^ (1 / 4 : ℝ))
  have hb_ge_one : 1 ≤ b := Nat.one_le_ceil_iff.mpr (by positivity)
  have hb_ge_rpow : n ^ (1 / 4 : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
  have hb_lt_2rpow : (b : ℝ) < 2 * n ^ (1 / 4 : ℝ) := by
    have hceil : (b : ℝ) < n ^ (1 / 4 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [Real.one_le_rpow hn_ge_one (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hvar_low : c * n ≤ hardCoreVar F lam := (hlinvar F hF lam hlam).1
  have hvar_pos : 0 < hardCoreVar F lam := lt_of_lt_of_le (mul_pos hc hn_r_pos) hvar_low
  let μ := hardCoreMean F lam; let σsq := hardCoreVar F lam; let σ := Real.sqrt σsq
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar_pos
  have hσ_ge : Real.sqrt c * Real.sqrt n ≤ σ := by
    rw [← Real.sqrt_mul hc.le]; exact Real.sqrt_le_sqrt hvar_low
  let t := buildRevealTree F hF b Finset.univ
  have hw_nonneg : ∀ o ∈ t.outcomes lam, 0 ≤ o.prob := prob_nonneg_of_mem_outcomes t hlam0
  have hw_sum : ((t.outcomes lam).map (·.prob)).sum = 1 := sum_prob_outcomes_eq_one t lam
  let E : Set ℝ := {y | (y - μ) / σ ≤ x}
  let p_fn : RevealOutcome V → ℝ := fun o ↦
    ((hardCoreSizeLaw (F.induce (o.active : Set V)) lam).map
      (· + (o.occupiedOffset : ℝ))).real E
  have hlaw_sum : (hardCoreSizeLaw F lam).real E =
      ((t.outcomes lam).map fun o ↦ o.prob * p_fn o).sum := by
    let ms : List (Measure ℝ) := (t.outcomes lam).map fun o ↦
      ENNReal.ofReal o.prob •
        (hardCoreSizeLaw (F.induce (o.active : Set V)) lam).map (· + (o.occupiedOffset : ℝ))
    have hms_fin : ∀ z ∈ ms.map (· E), z ≠ ⊤ := fun z hz ↦ by
      rcases List.mem_map.mp hz with ⟨m, hm, rfl⟩
      rcases List.mem_map.mp hm with ⟨o, _, rfl⟩
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    rw [hardCoreSizeLaw_eq_sum_revealOutcomes F b t hlam0, Measure.real,
      measure_list_sum_apply ms E, (ennreal_toReal_list_sum hms_fin).1, List.map_map, List.map_map]
    congr 1; refine List.map_congr_left fun o ho ↦ ?_
    simp only [Function.comp_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hw_nonneg o ho), p_fn, Measure.real]
  have hdiff_le : |(hardCoreSizeLaw F lam).real E - cdf (gaussianReal 0 1) x| ≤
      27 * Real.sqrt 2 * (b : ℝ) / σ +
        Real.sqrt 2 / σ * ((t.outcomes lam).map fun o ↦ o.prob * |outcomeMean F o lam - μ|).sum +
        2 / σsq * ((t.outcomes lam).map fun o ↦ o.prob * |outcomeVar F o lam - σsq|).sum := by
    rw [hlaw_sum, list_sum_map_sub_const_prob _ (·.prob) (fun o ↦ o.prob * p_fn o) hw_sum
      (cdf (gaussianReal 0 1) x)]
    have h1 : |((t.outcomes lam).map fun o ↦
          o.prob * p_fn o - o.prob * cdf (gaussianReal 0 1) x).sum| ≤
        ((t.outcomes lam).map fun o ↦ o.prob * |p_fn o - cdf (gaussianReal 0 1) x|).sum := by
      refine (abs_list_sum_le_sum_abs _ _).trans_eq ?_
      congr 1; refine List.map_congr_left fun o ho ↦ ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw_nonneg o ho)]
    have h2 : ((t.outcomes lam).map fun o ↦ o.prob * |p_fn o - cdf (gaussianReal 0 1) x|).sum ≤
        ((t.outcomes lam).map fun o ↦ o.prob *
          (27 * Real.sqrt 2 * (b : ℝ) / σ +
            Real.sqrt 2 * |outcomeMean F o lam - μ| / σ +
            2 / σsq * |outcomeVar F o lam - σsq|)).sum :=
      list_sum_map_le (t.outcomes lam) fun o ho ↦ mul_le_mul_of_nonneg_left
        (outcome_cdf_error_le F b lam hlam0 o (hasSmallComponents_of_mem_outcomes t lam o ho)
          hvar_pos x) (hw_nonneg o ho)
    have hlin : ∀ l : List (RevealOutcome V),
        (l.map fun o ↦ o.prob *
          (27 * Real.sqrt 2 * (b : ℝ) / σ +
            Real.sqrt 2 * |outcomeMean F o lam - μ| / σ +
            2 / σsq * |outcomeVar F o lam - σsq|)).sum =
          (27 * Real.sqrt 2 * (b : ℝ) / σ) * (l.map (·.prob)).sum +
            Real.sqrt 2 / σ * (l.map fun o ↦ o.prob * |outcomeMean F o lam - μ|).sum +
            2 / σsq * (l.map fun o ↦ o.prob * |outcomeVar F o lam - σsq|).sum := by
      intro l; induction l with
      | nil => simp
      | cons o l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    exact h1.trans (h2.trans_eq (by rw [hlin (t.outcomes lam), hw_sum, mul_one]))
  have hrpow_le_negδ : ∀ p : ℝ, p ≤ -δ → n ^ p ≤ n ^ (-δ) := fun p hp ↦
    Real.rpow_le_rpow_of_exponent_le hn_ge_one hp
  have hb_rpow_neg : ∀ q : ℝ, q ≤ 0 → (b : ℝ) ^ q ≤ n ^ (q / 4) := fun q hq ↦ by
    calc (b : ℝ) ^ q ≤ (n ^ (1 / 4 : ℝ)) ^ q :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hb_ge_rpow hq
      _ = n ^ (1 / 4 * q) := (Real.rpow_mul hn_r_pos.le (1 / 4) q).symm
      _ = n ^ (q / 4) := by ring_nf
  have hterm1 : 27 * Real.sqrt 2 * (b : ℝ) / σ ≤ (54 * Real.sqrt 2 / Real.sqrt c) * n ^ (-δ) := by
    have hb_le : 27 * Real.sqrt 2 * (b : ℝ) / σ ≤
        54 * Real.sqrt 2 * n ^ (1 / 4 : ℝ) / (Real.sqrt c * Real.sqrt n) :=
      div_le_div₀ (by positivity) (by nlinarith [Real.sqrt_nonneg 2, hb_lt_2rpow])
        (mul_pos (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr hn_r_pos)) hσ_ge
    have hrpow_div : n ^ (1 / 4 : ℝ) / Real.sqrt n = n ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_r_pos]; norm_num
    refine (hb_le.trans_eq (by rw [← hrpow_div]; ring)).trans (mul_le_mul_of_nonneg_left
      (hrpow_le_negδ _ (by linarith [min_le_left (1 / 4 : ℝ) ((1 - a) / 8)])) (by positivity))
  have hstab_res :
      ((t.outcomes lam).map fun o ↦ o.prob * (outcomeMean F o lam - μ) ^ 2).sum ≤
        C₁ * n * (b : ℝ) ^ (a - 1) ∧
      ((t.outcomes lam).map fun o ↦ o.prob * |outcomeVar F o lam - σsq|).sum ≤
        C₂ * (n ^ a + n * (b : ℝ) ^ (a - 1)) :=
    hstab F hF b hb_ge_one lam hlam
  have hterm2 :
      Real.sqrt 2 / σ * ((t.outcomes lam).map fun o ↦ o.prob * |outcomeMean F o lam - μ|).sum ≤
        (Real.sqrt 2 * Real.sqrt C₁ / Real.sqrt c) * n ^ (-δ) := by
    have hcs := list_sum_mul_abs_le_sqrt_sum_mul_sq (t.outcomes lam) (·.prob)
      (fun o ↦ outcomeMean F o lam - μ) hw_nonneg hw_sum
    have hsqrt_le :
        Real.sqrt (((t.outcomes lam).map fun o ↦ o.prob * (outcomeMean F o lam - μ) ^ 2).sum) ≤
          Real.sqrt C₁ * Real.sqrt n * (b : ℝ) ^ ((a - 1) / 2) := by
      refine (Real.sqrt_le_sqrt hstab_res.1).trans_eq ?_
      rw [Real.sqrt_mul (mul_nonneg hC₁.le hn_r_pos.le), Real.sqrt_mul hC₁.le,
        show Real.sqrt ((b : ℝ) ^ (a - 1)) = (b : ℝ) ^ ((a - 1) / 2) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]; ring_nf]
    have hsum_nn : 0 ≤ ((t.outcomes lam).map fun o ↦ o.prob * |outcomeMean F o lam - μ|).sum :=
      list_sum_map_nonneg _ fun o ho ↦ mul_nonneg (hw_nonneg o ho) (abs_nonneg _)
    have hdiv_le : Real.sqrt 2 / σ *
          ((t.outcomes lam).map fun o ↦ o.prob * |outcomeMean F o lam - μ|).sum ≤
        (Real.sqrt 2 * Real.sqrt C₁ / Real.sqrt c) * (b : ℝ) ^ ((a - 1) / 2) := by
      have hprod := mul_le_mul (div_le_div_of_nonneg_left (Real.sqrt_nonneg 2)
        (mul_pos (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr hn_r_pos)) hσ_ge)
        (hcs.trans hsqrt_le) hsum_nn (by positivity)
      refine hprod.trans_eq ?_
      have hsqn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_r_pos).ne'
      field_simp [hsqn_ne]
    refine hdiv_le.trans ((mul_le_mul_of_nonneg_left (hb_rpow_neg _ (by linarith [ha.2]))
      (by positivity)).trans (mul_le_mul_of_nonneg_left
        (hrpow_le_negδ _ (by linarith [min_le_right (1 / 4 : ℝ) ((1 - a) / 8)])) (by positivity)))
  have hterm3 :
      2 / σsq * ((t.outcomes lam).map fun o ↦ o.prob * |outcomeVar F o lam - σsq|).sum ≤
        (4 * C₂ / c) * n ^ (-δ) := by
    have hsum_nn : 0 ≤ ((t.outcomes lam).map fun o ↦ o.prob * |outcomeVar F o lam - σsq|).sum :=
      list_sum_map_nonneg _ fun o ho ↦ mul_nonneg (hw_nonneg o ho) (abs_nonneg _)
    have hdiv_le : 2 / σsq *
          ((t.outcomes lam).map fun o ↦ o.prob * |outcomeVar F o lam - σsq|).sum ≤
        (2 * C₂ / c) * (n ^ (a - 1) + (b : ℝ) ^ (a - 1)) := by
      have hprod := mul_le_mul
        (div_le_div_of_nonneg_left zero_le_two (mul_pos hc hn_r_pos) hvar_low)
        hstab_res.2 hsum_nn (by positivity)
      refine hprod.trans_eq ?_
      have hna : n ^ a = n * n ^ (a - 1) := by
        rw [← Real.rpow_one_add' hn_r_pos.le (by linarith [ha.1] : 1 + (a - 1) ≠ 0)]; ring_nf
      rw [hna, ← mul_add]; field_simp [hn_r_pos.ne']
    have ha_le : n ^ (a - 1) ≤ n ^ (-δ) :=
      hrpow_le_negδ _ (by linarith [min_le_right (1 / 4 : ℝ) ((1 - a) / 8), ha.2])
    have hb_le' : (b : ℝ) ^ (a - 1) ≤ n ^ (-δ) :=
      (hb_rpow_neg _ (by linarith [ha.2])).trans
        (hrpow_le_negδ _ (by linarith [min_le_right (1 / 4 : ℝ) ((1 - a) / 8), ha.2]))
    exact hdiv_le.trans ((mul_le_mul_of_nonneg_left (add_le_add ha_le hb_le')
      (by positivity)).trans_eq (by ring))
  have hlt_eps : K * n ^ (-δ) < ε := by
    have hfloor : (K / ε) ^ (1 / δ) < n :=
      (Nat.lt_floor_add_one _).trans_le (by
        dsimp [n]; exact_mod_cast (le_max_right 1 (Nat.floor ((K / ε) ^ (1 / δ)) + 1)).trans hN)
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (div_pos hK_pos hε).le _) hfloor hδ_pos
    rw [← Real.rpow_mul (div_pos hK_pos hε).le, one_div_mul_cancel hδ_pos.ne',
      Real.rpow_one] at hpow
    rw [Real.rpow_neg hn_r_pos.le, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hn_r_pos δ), mul_comm ε]
    exact (div_lt_iff₀ hε).mp hpow
  linarith

/-- Uniform central limit theorem (`prop:clt`, `eq:clt`) stated in terms of `cdf` of
`standardizedSizeLaw`. -/
theorem exists_uniform_standardized_cdf_clt :
    ∀ ε > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {V : Type*} [Fintype V], N₀ ≤ Fintype.card V →
      ∀ (F : SimpleGraph V), F.IsAcyclic → ∀ lam ∈ fugacityInterval, ∀ x : ℝ,
        |cdf (standardizedSizeLaw F lam) x - cdf (gaussianReal 0 1) x| < ε := by
  intro ε hε
  obtain ⟨N₀, hN₀, hclt⟩ := exists_uniform_forest_clt ε hε
  refine ⟨N₀, hN₀, fun {V} _ hN F hF lam hlam x ↦ ?_⟩
  rw [cdf_eq_real, measureReal_standardizedSizeLaw_Iic]
  exact hclt hN F hF lam hlam x

end UniformCLT

end Papers.arxiv_2609_20961
