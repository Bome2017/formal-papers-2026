module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei ShuAng, "A Proof for Generalized
   Egalitarianism", arXiv:2610.40312 (v1), https://arxiv.org/abs/2610.40312v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40312.Defs
public import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Calculus on $[0, 1]$, Parameter Integration, Bernstein Density, and Reference-Gap Division

This module formalizes the calculus rules on $C^\infty([0, 1])$ and the endpoint-vanishing
direction space $V$, the curvature-shape criterion for convexity and monotonicity, parameter
integration on compact intervals, shape-preserving smooth Bernstein polynomial approximation on the
Lorenz domain $\mathcal{L}$, and division of smooth endpoint-vanishing directions by a reference
gap function $q \in V$.

## Main declarations

* `Papers.arxiv_2610_40312.hasDerivWithinAt_extendIcc`,
  `Papers.arxiv_2610_40312.hasDerivWithinAt_derivIcc`,
  `Papers.arxiv_2610_40312.integral_derivIcc`, and
  `Papers.arxiv_2610_40312.lorenzArea_smoothDeriv_of_mem_smoothDirection`: derivative algebra and
  fundamental theorem of calculus on $C^\infty([0, 1])$ and $V$.
* `Papers.arxiv_2610_40312.curvature_shape_double_integral`,
  `Papers.arxiv_2610_40312.curvature_shape_triple_integral`,
  `Papers.arxiv_2610_40312.convexOn_extendIcc_of_second_deriv_nonneg`,
  `Papers.arxiv_2610_40312.concaveOn_extendIcc_of_second_deriv_nonpos`,
  `Papers.arxiv_2610_40312.mem_lorenzDomain_of_smooth`,
  `Papers.arxiv_2610_40312.mem_strictLorenzDomain_of_smooth`, and
  `Papers.arxiv_2610_40312.mem_inverseLorenzDomain_of_smooth`: the curvature-shape criterion and
  smooth domain-membership criteria.
* `Papers.arxiv_2610_40312.parameter_integration`: parameter integration and endpoint smoothness
  of parameter integrals on a compact interval $J = [a, b]$.
* `Papers.arxiv_2610_40312.bernsteinCurve`, `Papers.arxiv_2610_40312.bernsteinModulus`,
  `Papers.arxiv_2610_40312.bernsteinCurve_mem_smoothIcc`,
  `Papers.arxiv_2610_40312.bernsteinCurve_mem_lorenzDomain`,
  `Papers.arxiv_2610_40312.norm_bernsteinCurve_sub_le`,
  `Papers.arxiv_2610_40312.norm_bernsteinCurve_sub_le_sInf`, and
  `Papers.arxiv_2610_40312.tendsto_bernsteinCurve`: shape-preserving smooth Bernstein density on
  $\mathcal{L}$ with quantitative uniform error bound.
* `Papers.arxiv_2610_40312.refCurvMin_pos`, `Papers.arxiv_2610_40312.refGap_ge_quad`,
  `Papers.arxiv_2610_40312.refGap_deriv_zero_ge`,
  `Papers.arxiv_2610_40312.lorenzArea_refGap_ge`, `Papers.arxiv_2610_40312.divRefGap`,
  `Papers.arxiv_2610_40312.divRefGap_mem_smoothIcc`,
  `Papers.arxiv_2610_40312.norm_divRefGap_le`, and
  `Papers.arxiv_2610_40312.refScaleConst_optimal`: reference-gap estimates and smooth division by
  $q \in V$ with sharp constant $C_q$.

## Source correspondence

* Subsection 3.2 (`\label{subsec:smooth-directions}`, lines 1096–1133) and Lemma 1
  (`\label{lem:quadratic-division}`, lines 1144–1252): reference-gap bounds and division by $q$.
* Appendix B Lemma 7 (`\label{lem:parameter-integration}`, lines 3802–3843): parameter integration.
* Appendix C Lemma 8 (`\label{lem:bernstein-density}`, lines 3849–3973) and curvature-shape
  identities (`\label{eq:curvature-shape}`, lines 3908–3928): Bernstein density and curvature
  criteria.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_40312

open MeasureTheory Filter Set
open scoped unitInterval Topology ContDiff Polynomial

/-! ### 1. Derivative algebra on `SmoothIcc` and `SmoothDirection`, and Curvature-Shape Criterion -/

theorem hasDerivWithinAt_extendIcc {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    HasDerivWithinAt (extendIcc f) (derivIcc f x) (Set.Icc 0 1) x :=
  (hf.differentiableOn (by simp) x hx).hasDerivWithinAt

theorem hasDerivWithinAt_iteratedDerivIcc (j : ℕ) {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    HasDerivWithinAt (iteratedDerivIcc j f) (iteratedDerivIcc (j + 1) f x) (Set.Icc 0 1) x := by
  have hdiff : DifferentiableWithinAt ℝ (iteratedDerivIcc j f) (Set.Icc 0 1) x :=
    hf.differentiableOn_iteratedDerivWithin (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top j))
      uniqueDiffOn_Icc_zero_one x hx
  rw [iteratedDerivIcc_def (j + 1), iteratedDerivWithin_succ]
  exact hdiff.hasDerivWithinAt

theorem hasDerivWithinAt_derivIcc {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    HasDerivWithinAt (derivIcc f) (iteratedDerivIcc 2 f x) (Set.Icc 0 1) x := by
  have h := hasDerivWithinAt_iteratedDerivIcc 1 hf hx
  have heq : iteratedDerivIcc 1 f = derivIcc f := funext (iteratedDerivIcc_one f)
  rwa [heq] at h

theorem contDiffOn_iteratedDerivIcc (j : ℕ) {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) :
    ContDiffOn ℝ ∞ (iteratedDerivIcc j f) (Set.Icc 0 1) := by
  induction j with
  | zero => exact hf.congr fun x _ ↦ iteratedDerivIcc_zero f x
  | succ j ih =>
    have heq : iteratedDerivIcc (j + 1) f = derivWithin (iteratedDerivIcc j f) (Set.Icc 0 1) :=
      funext fun x ↦ by rw [iteratedDerivIcc_def (j + 1), iteratedDerivWithin_succ]; rfl
    rw [heq]
    exact ih.derivWithin uniqueDiffOn_Icc_zero_one (by simp)

@[simp]
theorem derivIcc_zero {x : ℝ} (hx : x ∈ Set.Icc 0 1) : derivIcc 0 x = 0 :=
  (hasDerivWithinAt_const x (Set.Icc 0 1) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc_zero_one x hx)

@[simp]
theorem derivIcc_one {x : ℝ} (hx : x ∈ Set.Icc 0 1) : derivIcc 1 x = 0 :=
  (hasDerivWithinAt_const x (Set.Icc 0 1) (1 : ℝ)).derivWithin (uniqueDiffOn_Icc_zero_one x hx)

theorem derivIcc_equalityCurve {x : ℝ} (hx : x ∈ Set.Icc 0 1) : derivIcc equalityCurve x = 1 := by
  rw [derivIcc_def, derivWithin_congr (fun y hy ↦ extendIcc_equalityCurve_of_mem hy)
    (extendIcc_equalityCurve_of_mem hx)]
  exact (hasDerivWithinAt_id x (Set.Icc 0 1)).derivWithin (uniqueDiffOn_Icc_zero_one x hx)

theorem derivIcc_add {f g : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) (hg : g ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : derivIcc (f + g) x = derivIcc f x + derivIcc g x :=
  ((hasDerivWithinAt_extendIcc hf hx).add (hasDerivWithinAt_extendIcc hg hx)).derivWithin
    (uniqueDiffOn_Icc_zero_one x hx)

theorem derivIcc_sub {f g : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) (hg : g ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : derivIcc (f - g) x = derivIcc f x - derivIcc g x :=
  ((hasDerivWithinAt_extendIcc hf hx).sub (hasDerivWithinAt_extendIcc hg hx)).derivWithin
    (uniqueDiffOn_Icc_zero_one x hx)

theorem derivIcc_neg {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : derivIcc (-f) x = -derivIcc f x :=
  (hasDerivWithinAt_extendIcc hf hx).neg.derivWithin (uniqueDiffOn_Icc_zero_one x hx)

theorem derivIcc_smul (c : ℝ) {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : derivIcc (c • f) x = c * derivIcc f x :=
  ((hasDerivWithinAt_extendIcc hf hx).const_smul c).derivWithin (uniqueDiffOn_Icc_zero_one x hx)

theorem derivIcc_mul {f g : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) (hg : g ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    derivIcc (f * g) x = derivIcc f x * extendIcc g x + extendIcc f x * derivIcc g x :=
  ((hasDerivWithinAt_extendIcc hf hx).mul (hasDerivWithinAt_extendIcc hg hx)).derivWithin
    (uniqueDiffOn_Icc_zero_one x hx)

@[simp]
theorem smoothDeriv_zero : smoothDeriv 0 = 0 := by
  ext x; rw [smoothDeriv_apply_of_mem_smoothIcc zero_mem_smoothIcc, derivIcc_zero x.2]; rfl

@[simp]
theorem smoothDeriv_one : smoothDeriv 1 = 0 := by
  ext x; rw [smoothDeriv_apply_of_mem_smoothIcc one_mem_smoothIcc, derivIcc_one x.2]; rfl

@[simp]
theorem smoothDeriv_equalityCurve : smoothDeriv equalityCurve = 1 := by
  ext x
  rw [smoothDeriv_apply_of_mem_smoothIcc equalityCurve_mem_smoothIcc, derivIcc_equalityCurve x.2]
  rfl

theorem smoothDeriv_add {f g : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) (hg : g ∈ SmoothIcc) :
    smoothDeriv (f + g) = smoothDeriv f + smoothDeriv g := by
  ext x; rw [ContinuousMap.add_apply, smoothDeriv_apply_of_mem_smoothIcc (add_mem_smoothIcc hf hg),
    smoothDeriv_apply_of_mem_smoothIcc hf, smoothDeriv_apply_of_mem_smoothIcc hg,
    derivIcc_add hf hg x.2]

theorem smoothDeriv_sub {f g : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) (hg : g ∈ SmoothIcc) :
    smoothDeriv (f - g) = smoothDeriv f - smoothDeriv g := by
  ext x; rw [ContinuousMap.sub_apply, smoothDeriv_apply_of_mem_smoothIcc (sub_mem_smoothIcc hf hg),
    smoothDeriv_apply_of_mem_smoothIcc hf, smoothDeriv_apply_of_mem_smoothIcc hg,
    derivIcc_sub hf hg x.2]

theorem smoothDeriv_neg {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) :
    smoothDeriv (-f) = -smoothDeriv f := by
  ext x; rw [ContinuousMap.neg_apply, smoothDeriv_apply_of_mem_smoothIcc (neg_mem_smoothIcc hf),
    smoothDeriv_apply_of_mem_smoothIcc hf, derivIcc_neg hf x.2]

theorem smoothDeriv_smul (c : ℝ) {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) :
    smoothDeriv (c • f) = c • smoothDeriv f := by
  ext x; rw [ContinuousMap.smul_apply, smul_eq_mul,
    smoothDeriv_apply_of_mem_smoothIcc (smul_mem_smoothIcc c hf),
    smoothDeriv_apply_of_mem_smoothIcc hf, derivIcc_smul c hf x.2]

theorem smoothDeriv_mul {f g : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) (hg : g ∈ SmoothIcc) :
    smoothDeriv (f * g) = smoothDeriv f * g + f * smoothDeriv g := by
  ext x; rw [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.mul_apply,
    smoothDeriv_apply_of_mem_smoothIcc (mul_mem_smoothIcc hf hg),
    smoothDeriv_apply_of_mem_smoothIcc hf, smoothDeriv_apply_of_mem_smoothIcc hg,
    derivIcc_mul hf hg x.2, extendIcc_coe, extendIcc_coe]

theorem smoothDeriv_mul_mem_smoothDirection {h k : C(unitInterval, ℝ)}
    (hh : h ∈ SmoothDirection) (hk : k ∈ SmoothDirection) :
    smoothDeriv (h * k) ∈ SmoothDirection := by
  rw [smoothDeriv_mul hh.1 hk.1]
  exact SmoothDirection.add_mem
    (mul_mem_smoothDirection_left (smoothDeriv_mem_smoothIcc h) hk)
    (mul_mem_smoothDirection hh (smoothDeriv_mem_smoothIcc k))

/-- Fundamental theorem of calculus for functions with continuous derivative within $[a, b]$. -/
private theorem integral_hasDerivWithinAt_Icc {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (f' t) (Set.Icc a b) t)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    ∫ t in x..y, f' t = f y - f x := by
  have hsub : Set.uIcc x y ⊆ Set.Icc a b := (convex_Icc a b).ordConnected.uIcc_subset hx hy
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (hf.mono hsub)
    (fun t ht ↦ ?_) ((hf'.mono hsub).intervalIntegrable)
  have ht_ab : t ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_lt (le_min hx.1 hy.1) ht.1, lt_of_lt_of_le ht.2 (max_le hx.2 hy.2)⟩
  exact ((hderiv t ⟨ht_ab.1.le, ht_ab.2.le⟩).hasDerivAt
    (Icc_mem_nhds ht_ab.1 ht_ab.2)).hasDerivWithinAt

theorem integral_derivIcc {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    ∫ t in x..y, derivIcc f t = extendIcc f y - extendIcc f x :=
  integral_hasDerivWithinAt_Icc (continuousOn_extendIcc f _) (continuousOn_derivIcc hf)
    (fun _ ht ↦ hasDerivWithinAt_extendIcc hf ht) hx hy

theorem integral_iteratedDerivIcc (j : ℕ) {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    ∫ t in x..y, iteratedDerivIcc (j + 1) f t =
      iteratedDerivIcc j f y - iteratedDerivIcc j f x :=
  integral_hasDerivWithinAt_Icc (continuousOn_iteratedDerivIcc j hf)
    (continuousOn_iteratedDerivIcc (j + 1) hf)
    (fun _ ht ↦ hasDerivWithinAt_iteratedDerivIcc j hf ht) hx hy

theorem lorenzArea_smoothDeriv {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) :
    lorenzArea (smoothDeriv f) = f 1 - f 0 := by
  rw [lorenzArea_def]
  have hcongr : Set.EqOn (extendIcc (smoothDeriv f)) (derivIcc f) (Set.uIcc 0 1) := fun x hx ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact extendIcc_smoothDeriv_of_mem_smoothIcc hf hx
  rw [intervalIntegral.integral_congr hcongr,
    integral_derivIcc hf ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩,
    extendIcc_of_one_le _ le_rfl, extendIcc_of_le_zero _ le_rfl]

theorem lorenzArea_smoothDeriv_of_mem_smoothDirection {h : C(unitInterval, ℝ)}
    (hh : h ∈ SmoothDirection) :
    lorenzArea (smoothDeriv h) = 0 := by
  rw [lorenzArea_smoothDeriv hh.1, hh.2.1, hh.2.2, sub_self]

/-- Double-integral curvature-shape identity (`\label{eq:curvature-shape}`, lines 3911–3914). -/
theorem curvature_shape_double_integral {P : C(unitInterval, ℝ)} (hP : P ∈ SmoothIcc)
    {a b c : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1)
    (hac : a ≠ c) :
    (c - b) / (c - a) * extendIcc P a + (b - a) / (c - a) * extendIcc P c - extendIcc P b =
      1 / (c - a) * ∫ s in a..b, ∫ t in b..c, (derivIcc P t - derivIcc P s) := by
  have h_inner : ∀ s : ℝ, ∫ t in b..c, (derivIcc P t - derivIcc P s) =
      (extendIcc P c - extendIcc P b) - (c - b) * derivIcc P s := fun s ↦ by
    rw [intervalIntegral.integral_sub ((continuousOn_derivIcc hP).mono
      ((convex_Icc 0 1).ordConnected.uIcc_subset hb hc)).intervalIntegrable
      intervalIntegrable_const,
      integral_derivIcc hP hb hc, intervalIntegral.integral_const, smul_eq_mul]
  simp_rw [h_inner]
  have hint : IntervalIntegrable (derivIcc P) volume a b :=
    ((continuousOn_derivIcc hP).mono
      ((convex_Icc 0 1).ordConnected.uIcc_subset ha hb)).intervalIntegrable
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hint.const_mul (c - b)),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_derivIcc hP ha hb]
  have hca : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  field_simp [hca]
  ring

/-- Triple-integral curvature-shape identity (`\label{eq:curvature-shape}`, lines 3911–3916). -/
theorem curvature_shape_triple_integral {P : C(unitInterval, ℝ)} (hP : P ∈ SmoothIcc)
    {a b c : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1)
    (hac : a ≠ c) :
    (c - b) / (c - a) * extendIcc P a + (b - a) / (c - a) * extendIcc P c - extendIcc P b =
      1 / (c - a) * ∫ s in a..b, ∫ t in b..c, ∫ r in s..t, iteratedDerivIcc 2 P r := by
  rw [curvature_shape_double_integral hP ha hb hc hac]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_mem : s ∈ Set.Icc 0 1 := (convex_Icc 0 1).ordConnected.uIcc_subset ha hb hs
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht_mem : t ∈ Set.Icc 0 1 := (convex_Icc 0 1).ordConnected.uIcc_subset hb hc ht
  simpa using (integral_iteratedDerivIcc 1 hP hs_mem ht_mem).symm

theorem convexOn_extendIcc_of_second_deriv_nonneg {P : C(unitInterval, ℝ)} (hP : P ∈ SmoothIcc)
    (h2 : ∀ x ∈ Set.Icc 0 1, 0 ≤ iteratedDerivIcc 2 P x) :
    ConvexOn ℝ (Set.Icc 0 1) (extendIcc P) :=
  convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) (continuousOn_extendIcc P _)
    (fun _ hx ↦ (hasDerivWithinAt_extendIcc hP (interior_subset hx)).mono interior_subset)
    (fun _ hx ↦ (hasDerivWithinAt_derivIcc hP (interior_subset hx)).mono interior_subset)
    (fun x hx ↦ h2 x (interior_subset hx))

theorem concaveOn_extendIcc_of_second_deriv_nonpos {P : C(unitInterval, ℝ)} (hP : P ∈ SmoothIcc)
    (h2 : ∀ x ∈ Set.Icc 0 1, iteratedDerivIcc 2 P x ≤ 0) :
    ConcaveOn ℝ (Set.Icc 0 1) (extendIcc P) :=
  concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1) (continuousOn_extendIcc P _)
    (fun _ hx ↦ (hasDerivWithinAt_extendIcc hP (interior_subset hx)).mono interior_subset)
    (fun _ hx ↦ (hasDerivWithinAt_derivIcc hP (interior_subset hx)).mono interior_subset)
    (fun x hx ↦ h2 x (interior_subset hx))

theorem sub_ge_mul_of_derivIcc_ge {P : C(unitInterval, ℝ)} (hP : P ∈ SmoothIcc)
    {m : ℝ} (hm : ∀ x ∈ Set.Icc 0 1, m ≤ derivIcc P x)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hxy : x ≤ y) :
    m * (y - x) ≤ extendIcc P y - extendIcc P x := by
  rw [← integral_derivIcc hP hx hy]
  have hsub : Set.Icc x y ⊆ Set.Icc 0 1 := (convex_Icc 0 1).ordConnected.out hx hy
  have hint : IntervalIntegrable (derivIcc P) volume x y :=
    ((continuousOn_derivIcc hP).mono
      ((convex_Icc 0 1).ordConnected.uIcc_subset hx hy)).intervalIntegrable
  have hle := intervalIntegral.integral_mono_on hxy intervalIntegrable_const hint
    (fun t ht ↦ hm t (hsub ht))
  simpa [mul_comm] using hle

theorem monotone_of_derivIcc_nonneg {P : C(unitInterval, ℝ)} (hP : P ∈ SmoothIcc)
    (h1 : ∀ x ∈ Set.Icc 0 1, 0 ≤ derivIcc P x) :
    Monotone P := fun x y hxy ↦ by
  have h := sub_ge_mul_of_derivIcc_ge hP h1 x.2 y.2 hxy
  rwa [extendIcc_coe, extendIcc_coe, zero_mul, sub_nonneg] at h

theorem strictMono_of_derivIcc_pos {P : C(unitInterval, ℝ)} (hP : P ∈ SmoothIcc)
    (h1 : ∀ x ∈ Set.Icc 0 1, 0 < derivIcc P x) :
    StrictMono P := by
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) (continuousOn_derivIcc hP)
  have hm_pos : 0 < derivIcc P x₀ := h1 x₀ hx₀_mem
  intro x y hxy
  have h := sub_ge_mul_of_derivIcc_ge hP (fun t ht ↦ hx₀_min ht) x.2 y.2 (le_of_lt hxy)
  rw [extendIcc_coe, extendIcc_coe] at h
  linarith [mul_pos hm_pos (sub_pos.mpr hxy)]

theorem mem_lorenzDomain_of_smooth {P : C(unitInterval, ℝ)} (hP : P ∈ SmoothIcc)
    (h0 : P 0 = 0) (h1 : P 1 = 1)
    (hderiv1 : ∀ x ∈ Set.Icc 0 1, 0 ≤ derivIcc P x)
    (hderiv2 : ∀ x ∈ Set.Icc 0 1, 0 ≤ iteratedDerivIcc 2 P x) :
    P ∈ LorenzDomain :=
  ⟨h0, h1, monotone_of_derivIcc_nonneg hP hderiv1,
    convexOn_extendIcc_of_second_deriv_nonneg hP hderiv2⟩

theorem mem_strictLorenzDomain_of_smooth {P : C(unitInterval, ℝ)} (hP : P ∈ SmoothIcc)
    (h0 : P 0 = 0) (h1 : P 1 = 1)
    (hderiv1 : ∀ x ∈ Set.Icc 0 1, 0 < derivIcc P x)
    (hderiv2 : ∀ x ∈ Set.Icc 0 1, 0 ≤ iteratedDerivIcc 2 P x) :
    P ∈ StrictLorenzDomain :=
  ⟨mem_lorenzDomain_of_smooth hP h0 h1 (fun x hx ↦ (hderiv1 x hx).le) hderiv2,
    strictMono_of_derivIcc_pos hP hderiv1⟩

theorem mem_inverseLorenzDomain_of_smooth {P : C(unitInterval, ℝ)} (hP : P ∈ SmoothIcc)
    (h0 : P 0 = 0) (h1 : P 1 = 1)
    (hderiv1 : ∀ x ∈ Set.Icc 0 1, 0 < derivIcc P x)
    (hderiv2 : ∀ x ∈ Set.Icc 0 1, iteratedDerivIcc 2 P x ≤ 0) :
    P ∈ InverseLorenzDomain :=
  ⟨h0, h1, strictMono_of_derivIcc_pos hP hderiv1,
    concaveOn_extendIcc_of_second_deriv_nonpos hP hderiv2⟩

/-! ### 2. Appendix B Lemma 7: Parameter Integration -/

private theorem continuousOn_slice_left {a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.Icc a b))
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ContinuousOn (fun r ↦ f r x) (Set.Icc 0 1) :=
  hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ hr ↦ ⟨hr, hx⟩

private theorem continuousOn_slice_right {a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.Icc a b))
    {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    ContinuousOn (f r) (Set.Icc a b) :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨hr, hx⟩

/-- Continuity of a parameter integral $\int_0^1 f(r, x)\,dr$ on a compact interval $[a, b]$. -/
theorem continuousOn_paramIntegral {a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.Icc a b)) :
    ContinuousOn (fun x ↦ ∫ r in (0 : ℝ)..1, f r x) (Set.Icc a b) := by
  have huc : UniformContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun z hz hzx ↦ ?_⟩
  rw [Real.dist_eq]
  have hint_z : IntervalIntegrable (fun r ↦ f r z) volume 0 1 :=
    (continuousOn_slice_left hf hz).intervalIntegrable_of_Icc zero_le_one
  have hint_x : IntervalIntegrable (fun r ↦ f r x) volume 0 1 :=
    (continuousOn_slice_left hf hx).intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_sub hint_z hint_x]
  have hbound : ‖∫ r in (0 : ℝ)..1, (f r z - f r x)‖ ≤ ε / 2 * |1 - (0 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hr
    have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr
    have hdist : dist (r, z) (r, x) < δ := by simpa [Prod.dist_eq] using hzx
    exact le_of_lt (by simpa [Real.dist_eq] using hδ (r, z) ⟨hr_mem, hz⟩ (r, x) ⟨hr_mem, hx⟩ hdist)
  rw [Real.norm_eq_abs] at hbound
  linarith [abs_of_pos (zero_lt_one : (0 : ℝ) < 1)]

/-- Differentiation under the integral sign on a compact interval $[a, b]$ up to the endpoints
from interior differentiability on $(a, b)$ (Appendix B Lemma 7). -/
theorem hasDerivWithinAt_paramIntegral_of_Ioo {a b : ℝ} {f f' : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.Icc a b))
    (hf' : ContinuousOn (Function.uncurry f') (Set.Icc 0 1 ×ˢ Set.Icc a b))
    (hderiv : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Ioo a b,
      HasDerivWithinAt (f r) (f' r x) (Set.Ioo a b) x)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (fun y ↦ ∫ r in (0 : ℝ)..1, f r y)
      (∫ r in (0 : ℝ)..1, f' r x) (Set.Icc a b) x := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  have huc : UniformContinuousOn (Function.uncurry f') (Set.Icc 0 1 ×ˢ Set.Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf'
  rw [Metric.uniformContinuousOn_iff] at huc
  intro c hc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc c hc
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun z hzx hz ↦ ?_⟩
  by_cases hzeq : z = x
  · subst hzeq; simp
  have hint_z : IntervalIntegrable (fun r ↦ f r z) volume 0 1 :=
    (continuousOn_slice_left hf hz).intervalIntegrable_of_Icc zero_le_one
  have hint_x : IntervalIntegrable (fun r ↦ f r x) volume 0 1 :=
    (continuousOn_slice_left hf hx).intervalIntegrable_of_Icc zero_le_one
  have hint_x' : IntervalIntegrable (fun r ↦ f' r x) volume 0 1 :=
    (continuousOn_slice_left hf' hx).intervalIntegrable_of_Icc zero_le_one
  have heq : (∫ r in (0 : ℝ)..1, f r z) - (∫ r in (0 : ℝ)..1, f r x) -
      (z - x) • ∫ r in (0 : ℝ)..1, f' r x =
        ∫ r in (0 : ℝ)..1, (f r z - f r x - (z - x) * f' r x) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hint_z hint_x,
      ← intervalIntegral.integral_sub (hint_z.sub hint_x) (hint_x'.const_mul (z - x))]
  rw [heq]
  have hbound : ‖∫ r in (0 : ℝ)..1, (f r z - f r x - (z - x) * f' r x)‖ ≤
      (c * ‖z - x‖) * |1 - (0 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hr
    have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr
    have hsub_uv : Set.Icc (min x z) (max x z) ⊆ Set.Icc a b :=
      (convex_Icc a b).ordConnected.uIcc_subset hx hz
    have hlt_uv : min x z < max x z := min_lt_max.mpr (Ne.symm hzeq)
    have hcont_uv : ContinuousOn (f r) (Set.Icc (min x z) (max x z)) :=
      (continuousOn_slice_right hf hr_mem).mono hsub_uv
    have hderiv_uv : ∀ t ∈ Set.Ioo (min x z) (max x z), HasDerivAt (f r) (f' r t) t := fun t ht ↦ by
      have ht_ab : t ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_lt (le_min hx.1 hz.1) ht.1, lt_of_lt_of_le ht.2 (max_le hx.2 hz.2)⟩
      exact (hderiv r hr_mem t ht_ab).hasDerivAt (Ioo_mem_nhds ht_ab.1 ht_ab.2)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (f r) (f' r) hlt_uv hcont_uv hderiv_uv
    have hξ_ab : ξ ∈ Set.Icc a b := hsub_uv (Set.Ioo_subset_Icc_self hξ_mem)
    have hslope : f r z - f r x = (z - x) * f' r ξ := by
      rcases lt_or_gt_of_ne hzeq with hzx_lt | hxz_lt
      · rw [min_eq_right hzx_lt.le, max_eq_left hzx_lt.le] at hξ_eq
        linarith [(eq_div_iff (sub_ne_zero.mpr (Ne.symm hzeq))).mp hξ_eq]
      · rw [min_eq_left hxz_lt.le, max_eq_right hxz_lt.le] at hξ_eq
        linarith [(eq_div_iff (sub_ne_zero.mpr hzeq)).mp hξ_eq]
    have hdist_ξ : dist (r, ξ) (r, x) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      have hle : |ξ - x| ≤ |z - x| := by
        have h1 : min x z ≤ ξ := hξ_mem.1.le
        have h2 : ξ ≤ max x z := hξ_mem.2.le
        rw [abs_le]
        rcases le_total x z with hxz | hzx'
        · rw [min_eq_left hxz] at h1; rw [max_eq_right hxz] at h2
          rw [abs_of_nonneg (sub_nonneg.mpr hxz)]; exact ⟨by linarith, by linarith⟩
        · rw [min_eq_right hzx'] at h1; rw [max_eq_left hzx'] at h2
          rw [abs_of_nonpos (sub_nonpos.mpr hzx')]; exact ⟨by linarith, by linarith⟩
      rw [Real.dist_eq] at hzx ⊢
      exact lt_of_le_of_lt hle hzx
    have hξ_diff : |f' r ξ - f' r x| ≤ c :=
      le_of_lt (by simpa [Real.dist_eq] using hδ (r, ξ) ⟨hr_mem, hξ_ab⟩ (r, x) ⟨hr_mem, hx⟩ hdist_ξ)
    rw [hslope, show (z - x) * f' r ξ - (z - x) * f' r x = (z - x) * (f' r ξ - f' r x) by ring,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hξ_diff (abs_nonneg _)
  simpa using hbound

theorem hasDerivWithinAt_paramIntegral {a b : ℝ} {f f' : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.Icc a b))
    (hf' : ContinuousOn (Function.uncurry f') (Set.Icc 0 1 ×ˢ Set.Icc a b))
    (hderiv : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (f r) (f' r x) (Set.Icc a b) x)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (fun y ↦ ∫ r in (0 : ℝ)..1, f r y)
      (∫ r in (0 : ℝ)..1, f' r x) (Set.Icc a b) x :=
  hasDerivWithinAt_paramIntegral_of_Ioo hf hf'
    (fun r hr y hy ↦ (hderiv r hr y (Set.Ioo_subset_Icc_self hy)).mono Set.Ioo_subset_Icc_self) hx

/-- **Lemma 7 (Parameter integration)** (`\label{lem:parameter-integration}`, lines 3802–3843):
if $K_j : [0, 1] \times J \to \mathbb{R}$ ($j \ge 0$) are continuous on $[0, 1] \times J$ with
$J = [a, b]$ ($a < b$) and $\partial_x K_j = K_{j+1}$ on the interior $(a, b)$, then
$I_j(x) := \int_0^1 K_j(r,x)\,dr$ are continuous on $J$, satisfy $I_j' = I_{j+1}$ and
$I_0^{(j)} = I_j$ up to the endpoints of $J$, and $I_0$ is smooth on $J$. -/
theorem parameter_integration {a b : ℝ} (hab : a < b) {K : ℕ → ℝ → ℝ → ℝ}
    (hK_cont : ∀ j : ℕ, ContinuousOn (Function.uncurry (K j)) (Set.Icc 0 1 ×ˢ Set.Icc a b))
    (hK_deriv : ∀ j : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Ioo a b,
      HasDerivWithinAt (K j r) (K (j + 1) r x) (Set.Ioo a b) x) :
    let F : ℕ → ℝ → ℝ := fun j x ↦ ∫ r in (0 : ℝ)..1, K j r x
    (∀ j : ℕ, ContinuousOn (F j) (Set.Icc a b)) ∧
      (∀ j : ℕ, ∀ x ∈ Set.Icc a b, HasDerivWithinAt (F j) (F (j + 1) x) (Set.Icc a b) x) ∧
      (∀ j : ℕ, ∀ x ∈ Set.Icc a b, derivWithin (F j) (Set.Icc a b) x = F (j + 1) x) ∧
      (∀ j : ℕ, ∀ x ∈ Set.Icc a b, iteratedDerivWithin j (F 0) (Set.Icc a b) x = F j x) ∧
      ContDiffOn ℝ ∞ (F 0) (Set.Icc a b) := by
  intro F
  have hF_cont : ∀ j : ℕ, ContinuousOn (F j) (Set.Icc a b) :=
    fun j ↦ continuousOn_paramIntegral (hK_cont j)
  have hF_hd : ∀ j : ℕ, ∀ x ∈ Set.Icc a b, HasDerivWithinAt (F j) (F (j + 1) x) (Set.Icc a b) x :=
    fun j _ hx ↦ hasDerivWithinAt_paramIntegral_of_Ioo (hK_cont j) (hK_cont (j + 1)) (hK_deriv j) hx
  have hF_dw : ∀ j : ℕ, ∀ x ∈ Set.Icc a b, derivWithin (F j) (Set.Icc a b) x = F (j + 1) x :=
    fun j x hx ↦ (hF_hd j x hx).derivWithin (uniqueDiffOn_Icc hab x hx)
  have hF_iter : ∀ j : ℕ, ∀ x ∈ Set.Icc a b,
      iteratedDerivWithin j (F 0) (Set.Icc a b) x = F j x := by
    intro j
    induction j with
    | zero => intro x _; simp [F]
    | succ j ih =>
      intro x hx
      rw [iteratedDerivWithin_succ, derivWithin_congr (fun y hy ↦ ih y hy) (ih x hx)]
      exact hF_dw j x hx
  have hF_fin : ∀ (n j : ℕ), ContDiffOn ℝ n (F j) (Set.Icc a b) := by
    intro n
    induction n with
    | zero => exact fun j ↦ contDiffOn_zero.mpr (hF_cont j)
    | succ n ih =>
      intro j
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
      exact ⟨fun x hx ↦ (hF_hd j x hx).differentiableWithinAt, by simp,
        (ih (j + 1)).congr fun x hx ↦ hF_dw j x hx⟩
  exact ⟨hF_cont, hF_hd, hF_dw, hF_iter, contDiffOn_infty.mpr fun n ↦ hF_fin n 0⟩

theorem derivWithin_paramIntegral_seq {a b : ℝ} (hab : a < b) {K : ℕ → ℝ → ℝ → ℝ}
    (hK_cont : ∀ j : ℕ, ContinuousOn (Function.uncurry (K j)) (Set.Icc 0 1 ×ˢ Set.Icc a b))
    (hK_deriv : ∀ j : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (K j r) (K (j + 1) r x) (Set.Icc a b) x)
    (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    derivWithin (fun y ↦ ∫ r in (0 : ℝ)..1, K j r y) (Set.Icc a b) x =
      ∫ r in (0 : ℝ)..1, K (j + 1) r x :=
  (parameter_integration hab hK_cont (fun k r hr y hy ↦
    (hK_deriv k r hr y (Set.Ioo_subset_Icc_self hy)).mono Set.Ioo_subset_Icc_self)).2.2.1 j x hx

theorem iteratedDerivWithin_paramIntegral_seq {a b : ℝ} (hab : a < b) {K : ℕ → ℝ → ℝ → ℝ}
    (hK_cont : ∀ j : ℕ, ContinuousOn (Function.uncurry (K j)) (Set.Icc 0 1 ×ˢ Set.Icc a b))
    (hK_deriv : ∀ j : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (K j r) (K (j + 1) r x) (Set.Icc a b) x)
    (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    iteratedDerivWithin j (fun y ↦ ∫ r in (0 : ℝ)..1, K 0 r y) (Set.Icc a b) x =
      ∫ r in (0 : ℝ)..1, K j r x :=
  (parameter_integration hab hK_cont (fun k r hr y hy ↦
    (hK_deriv k r hr y (Set.Ioo_subset_Icc_self hy)).mono Set.Ioo_subset_Icc_self)).2.2.2.1 j x hx

theorem contDiffOn_paramIntegral_seq {a b : ℝ} (hab : a < b) {K : ℕ → ℝ → ℝ → ℝ}
    (hK_cont : ∀ j : ℕ, ContinuousOn (Function.uncurry (K j)) (Set.Icc 0 1 ×ˢ Set.Icc a b))
    (hK_deriv : ∀ j : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (K j r) (K (j + 1) r x) (Set.Icc a b) x) :
    ContDiffOn ℝ ∞ (fun y ↦ ∫ r in (0 : ℝ)..1, K 0 r y) (Set.Icc a b) :=
  (parameter_integration hab hK_cont (fun k r hr y hy ↦
    (hK_deriv k r hr y (Set.Ioo_subset_Icc_self hy)).mono Set.Ioo_subset_Icc_self)).2.2.2.2

/-! ### 3. Appendix C Lemma 8: Shape-Preserving Smooth Bernstein Density -/

/-- The $n$-th Bernstein polynomial approximation $B_n L \in C([0, 1])$ of $L \in C([0, 1])$
(Appendix C Lemma 8, lines 3853–3854). -/
noncomputable def bernsteinCurve (n : ℕ) (L : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  bernsteinApproximation n L

theorem bernsteinCurve_def (n : ℕ) (L : C(unitInterval, ℝ)) :
    bernsteinCurve n L = bernsteinApproximation n L :=
  rfl

theorem bernsteinCurve_apply (n : ℕ) (L : C(unitInterval, ℝ)) (x : unitInterval) :
    bernsteinCurve n L x =
      ∑ k : Fin (n + 1),
        L (bernstein.z k) *
          ((n.choose k : ℝ) * (x : ℝ) ^ (k : ℕ) * (1 - (x : ℝ)) ^ (n - (k : ℕ))) := by
  rw [bernsteinCurve, bernsteinApproximation.apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, mul_comm, bernstein_apply]

@[simp]
theorem bernsteinCurve_zero (n : ℕ) (L : C(unitInterval, ℝ)) :
    bernsteinCurve n L 0 = L 0 :=
  bernsteinApproximation.apply_zero n L

@[simp]
theorem bernsteinCurve_one {n : ℕ} (hn : n ≠ 0) (L : C(unitInterval, ℝ)) :
    bernsteinCurve n L 1 = L 1 :=
  bernsteinApproximation.apply_one hn L

/-- Polynomial representation of $\sum_{j=0}^m f(j)\,b_{m,j}(X)$ in $\mathbb{R}[X]$. -/
private noncomputable def bernsteinSumPoly (m : ℕ) (f : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.C (f j) * bernsteinPolynomial ℝ m j

private theorem eval_bernsteinSumPoly (m : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    (bernsteinSumPoly m f).eval x =
      ∑ j ∈ Finset.range (m + 1), f j * (bernsteinPolynomial ℝ m j).eval x := by
  rw [← Polynomial.coe_aeval_eq_eval]
  simp [bernsteinSumPoly, map_sum]

private theorem eval_bernsteinPolynomial_nonneg (m j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ (bernsteinPolynomial ℝ m j).eval x := by
  have h : (bernsteinPolynomial ℝ m j).eval x = bernstein m j ⟨x, hx⟩ := by
    rw [bernstein_apply]; simp [bernsteinPolynomial]
  rw [h]
  exact bernstein_nonneg

private theorem extendIcc_bernsteinCurve_eq_eval (n : ℕ) (L : C(unitInterval, ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    extendIcc (bernsteinCurve n L) x =
      (bernsteinSumPoly n (fun j ↦ extendIcc L ((j : ℝ) / (n : ℝ)))).eval x := by
  rw [extendIcc_of_mem _ hx, bernsteinCurve_apply, eval_bernsteinSumPoly,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hzk : extendIcc L ((k : ℝ) / (n : ℝ)) = L (bernstein.z k) := by
    rw [← extendIcc_coe L (bernstein.z k)]; rfl
  rw [hzk]
  congr 1
  simp [bernsteinPolynomial]

private theorem derivative_bernsteinSumPoly (m : ℕ) (f : ℕ → ℝ) :
    Polynomial.derivative (bernsteinSumPoly (m + 1) f) =
      Polynomial.C ((m + 1 : ℕ) : ℝ) * bernsteinSumPoly m (fun j ↦ f (j + 1) - f j) := by
  let S₁ : ℝ[X] := ∑ j ∈ Finset.range (m + 1), Polynomial.C (f (j + 1)) * bernsteinPolynomial ℝ m j
  let S₂ : ℝ[X] := ∑ j ∈ Finset.range (m + 1), Polynomial.C (f j) * bernsteinPolynomial ℝ m j
  have hS_sub : S₁ - S₂ = bernsteinSumPoly m (fun j ↦ f (j + 1) - f j) := by
    dsimp [S₁, S₂, bernsteinSumPoly]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [map_sub, sub_mul]
  have hS₂ : S₂ =
      (∑ j ∈ Finset.range (m + 1), Polynomial.C (f (j + 1)) * bernsteinPolynomial ℝ m (j + 1)) +
        Polynomial.C (f 0) * bernsteinPolynomial ℝ m 0 := by
    dsimp [S₂]
    rw [Finset.sum_range_succ' (fun j ↦ Polynomial.C (f j) * bernsteinPolynomial ℝ m j),
      Finset.sum_range_succ (fun j ↦ Polynomial.C (f (j + 1)) * bernsteinPolynomial ℝ m (j + 1)),
      bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self m), mul_zero, add_zero]
  unfold bernsteinSumPoly
  rw [map_sum, Finset.sum_range_succ']
  have hterm : ∀ k ∈ Finset.range (m + 1),
      Polynomial.derivative (Polynomial.C (f (k + 1)) * bernsteinPolynomial ℝ (m + 1) (k + 1)) =
        Polynomial.C ((m + 1 : ℕ) : ℝ) *
          (Polynomial.C (f (k + 1)) * bernsteinPolynomial ℝ m k -
            Polynomial.C (f (k + 1)) * bernsteinPolynomial ℝ m (k + 1)) := fun k _ ↦ by
    rw [Polynomial.derivative_C_mul, bernsteinPolynomial.derivative_succ_aux]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]; ring
  rw [Finset.sum_congr rfl hterm, Polynomial.derivative_C_mul,
    bernsteinPolynomial.derivative_zero]
  have hC : ((m + 1 : ℕ) : ℝ[X]) = Polynomial.C ((m + 1 : ℕ) : ℝ) := by simp
  rw [Nat.add_sub_cancel, ← Finset.mul_sum, Finset.sum_sub_distrib]
  change Polynomial.C ((m + 1 : ℕ) : ℝ) *
      (S₁ - ∑ x ∈ Finset.range (m + 1),
        Polynomial.C (f (x + 1)) * bernsteinPolynomial ℝ m (x + 1)) +
    Polynomial.C (f 0) * (-((m + 1 : ℕ) : ℝ[X]) * bernsteinPolynomial ℝ m 0) =
    Polynomial.C ((m + 1 : ℕ) : ℝ) * bernsteinSumPoly m (fun j ↦ f (j + 1) - f j)
  rw [hC, ← hS_sub, hS₂]
  ring

theorem bernsteinCurve_mem_smoothIcc (n : ℕ) (L : C(unitInterval, ℝ)) :
    bernsteinCurve n L ∈ SmoothIcc := by
  have hsmooth : ContDiffOn ℝ ∞
      (fun x : ℝ ↦ ∑ k : Fin (n + 1),
        L (bernstein.z k) *
          ((n.choose k : ℝ) * x ^ (k : ℕ) * (1 - x) ^ (n - (k : ℕ))))
      (Set.Icc 0 1) :=
    ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul
      ((contDiffOn_const.mul (contDiffOn_id.pow (k : ℕ))).mul
        ((contDiffOn_const.sub contDiffOn_id).pow (n - (k : ℕ))))
  refine hsmooth.congr fun x hx ↦ ?_
  rw [extendIcc_of_mem _ hx, bernsteinCurve_apply]

theorem derivIcc_bernsteinCurve (m : ℕ) (L : C(unitInterval, ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    derivIcc (bernsteinCurve (m + 1) L) x =
      ((m + 1 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (m + 1),
          (extendIcc L (((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) -
            extendIcc L ((j : ℝ) / ((m + 1 : ℕ) : ℝ))) *
            (bernsteinPolynomial ℝ m j).eval x := by
  let f : ℕ → ℝ := fun j ↦ extendIcc L ((j : ℝ) / ((m + 1 : ℕ) : ℝ))
  let P := bernsteinSumPoly (m + 1) f
  rw [derivIcc_def, derivWithin_congr
    (fun y hy ↦ extendIcc_bernsteinCurve_eq_eval (m + 1) L hy)
    (extendIcc_bernsteinCurve_eq_eval (m + 1) L hx)]
  have hderiv : derivWithin (fun y ↦ P.eval y) (Set.Icc 0 1) x = P.derivative.eval x :=
    P.hasDerivAt x |>.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x hx)
  rw [hderiv, derivative_bernsteinSumPoly, Polynomial.eval_mul, Polynomial.eval_C,
    eval_bernsteinSumPoly]

theorem iteratedDerivIcc_two_bernsteinCurve (m : ℕ) (L : C(unitInterval, ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    iteratedDerivIcc 2 (bernsteinCurve (m + 2) L) x =
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (m + 1),
          (extendIcc L (((j + 2 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) -
            2 * extendIcc L (((j + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) +
            extendIcc L ((j : ℝ) / ((m + 2 : ℕ) : ℝ))) *
            (bernsteinPolynomial ℝ m j).eval x := by
  let f : ℕ → ℝ := fun j ↦ extendIcc L ((j : ℝ) / ((m + 2 : ℕ) : ℝ))
  let P := bernsteinSumPoly (m + 2) f
  rw [iteratedDerivIcc_def, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  change derivWithin (derivIcc (bernsteinCurve (m + 2) L)) (Set.Icc 0 1) x = _
  have h1 : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      derivIcc (bernsteinCurve (m + 2) L) y = P.derivative.eval y := fun y hy ↦ by
    rw [derivIcc_def, derivWithin_congr
      (fun z hz ↦ extendIcc_bernsteinCurve_eq_eval (m + 2) L hz)
      (extendIcc_bernsteinCurve_eq_eval (m + 2) L hy)]
    exact P.hasDerivAt y |>.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one y hy)
  rw [derivWithin_congr h1 (h1 x hx)]
  have h2 : derivWithin (fun y ↦ P.derivative.eval y) (Set.Icc 0 1) x =
      P.derivative.derivative.eval x :=
    P.derivative.hasDerivAt x |>.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x hx)
  rw [h2]
  change (Polynomial.derivative
    (Polynomial.derivative (bernsteinSumPoly ((m + 1) + 1) f))).eval x = _
  rw [derivative_bernsteinSumPoly (m + 1) f, Polynomial.derivative_C_mul,
    derivative_bernsteinSumPoly m (fun j ↦ f (j + 1) - f j)]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_bernsteinSumPoly, mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ by dsimp [f]; ring

theorem bernsteinCurve_mem_lorenzDomain {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain)
    {n : ℕ} (hn : 2 ≤ n) :
    bernsteinCurve n L ∈ LorenzDomain := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := Nat.exists_eq_add_of_le' hn
  refine mem_lorenzDomain_of_smooth (bernsteinCurve_mem_smoothIcc (m + 2) L)
    (by rw [bernsteinCurve_zero, hL.1]) (by rw [bernsteinCurve_one (by omega), hL.2.1]) ?_ ?_
  · intro x hx
    change 0 ≤ derivIcc (bernsteinCurve ((m + 1) + 1) L) x
    rw [derivIcc_bernsteinCurve (m + 1) L hx]
    refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j hj ↦ ?_)
    refine mul_nonneg ?_ (eval_bernsteinPolynomial_nonneg (m + 1) j hx)
    rw [Finset.mem_range] at hj
    have hn_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hj0 : ((j : ℝ) / ((m + 2 : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : j ≤ m + 2))⟩
    have hj1 : (((j + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : j + 1 ≤ m + 2))⟩
    rw [extendIcc_of_mem L hj0, extendIcc_of_mem L hj1, sub_nonneg]
    refine hL.2.2.1 ?_
    change (j : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)
    gcongr
    exact_mod_cast Nat.le_succ j
  · intro x hx
    rw [iteratedDerivIcc_two_bernsteinCurve m L hx]
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun j hj ↦ ?_)
    refine mul_nonneg ?_ (eval_bernsteinPolynomial_nonneg m j hx)
    rw [Finset.mem_range] at hj
    have hn_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hj0 : ((j : ℝ) / ((m + 2 : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : j ≤ m + 2))⟩
    have hj2 : (((j + 2 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : j + 2 ≤ m + 2))⟩
    have hconv := (mem_lorenzDomain_iff_convex_comb L).mp hL |>.2.2.2
      ((j : ℝ) / ((m + 2 : ℕ) : ℝ)) (((j + 2 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) hj0 hj2
      (1 / 2) ⟨by norm_num, by norm_num⟩
    have hmid : (1 / 2 : ℝ) * ((j : ℝ) / ((m + 2 : ℕ) : ℝ)) +
        (1 - 1 / 2) * (((j + 2 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) =
        (((j + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) := by push_cast; ring
    rw [hmid] at hconv
    linarith

/-- The modulus of continuity $\omega_L(\delta) := \sup_{|x-y|\le\delta}|L(x)-L(y)|$ of
$L \in C([0, 1])$ (Appendix C Lemma 8, lines 3858–3859). -/
noncomputable def bernsteinModulus (L : C(unitInterval, ℝ)) (δ : ℝ) : ℝ :=
  sSup {|L x - L y| | (x : unitInterval) (y : unitInterval) (_ : |(x : ℝ) - (y : ℝ)| ≤ δ)}

theorem bernsteinModulus_def (L : C(unitInterval, ℝ)) (δ : ℝ) :
    bernsteinModulus L δ =
      sSup {|L x - L y| | (x : unitInterval) (y : unitInterval) (_ : |(x : ℝ) - (y : ℝ)| ≤ δ)} :=
  rfl

private theorem bddAbove_bernsteinModulus_set (L : C(unitInterval, ℝ)) (δ : ℝ) :
    BddAbove
      {|L x - L y| | (x : unitInterval) (y : unitInterval) (_ : |(x : ℝ) - (y : ℝ)| ≤ δ)} := by
  refine ⟨2 * ‖L‖, ?_⟩
  rintro _ ⟨x, y, _, rfl⟩
  have hx := ContinuousMap.norm_coe_le_norm L x
  have hy := ContinuousMap.norm_coe_le_norm L y
  rw [Real.norm_eq_abs] at hx hy
  linarith [abs_sub (L x) (L y)]

theorem le_bernsteinModulus (L : C(unitInterval, ℝ)) {δ : ℝ} {x y : unitInterval}
    (hxy : |(x : ℝ) - (y : ℝ)| ≤ δ) :
    |L x - L y| ≤ bernsteinModulus L δ :=
  le_csSup (bddAbove_bernsteinModulus_set L δ) ⟨x, y, hxy, rfl⟩

theorem bernsteinModulus_nonneg (L : C(unitInterval, ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ bernsteinModulus L δ := by
  have h := le_bernsteinModulus L (x := 0) (y := 0) (by simpa using hδ)
  simpa using h

/-- Quantitative uniform Bernstein approximation bound on $\mathcal{L}$
(`\label{eq:bernstein-uniform-bound}`, lines 3863–3865 and 3950–3956). -/
theorem norm_bernsteinCurve_sub_le {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain)
    {n : ℕ} (hn : n ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ‖bernsteinCurve n L - L‖ ≤ bernsteinModulus L δ + 1 / (4 * (n : ℝ) * δ ^ 2) := by
  have hbound_nonneg : 0 ≤ bernsteinModulus L δ + 1 / (4 * (n : ℝ) * δ ^ 2) :=
    add_nonneg (bernsteinModulus_nonneg L hδ.le) (by positivity)
  refine (ContinuousMap.norm_le _ hbound_nonneg).mpr fun x ↦ ?_
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs, bernsteinCurve, bernsteinApproximation.apply]
  have hsum_L : L x = ∑ k : Fin (n + 1), bernstein n k x * L x := by
    rw [← Finset.sum_mul, bernstein.probability, one_mul]
  have hdiff : (∑ k : Fin (n + 1), bernstein n k x • L (bernstein.z k)) - L x =
      ∑ k : Fin (n + 1), (L (bernstein.z k) - L x) * bernstein n k x := by
    conv_lhs => rw [hsum_L]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul]; ring
  rw [hdiff]
  have hterm_le : ∀ k : Fin (n + 1),
      |L (bernstein.z k) - L x| ≤
        bernsteinModulus L δ + ((x : ℝ) - (bernstein.z k : ℝ)) ^ 2 / δ ^ 2 := fun k ↦ by
    by_cases hk : |((bernstein.z k : unitInterval) : ℝ) - (x : ℝ)| ≤ δ
    · have h1 := le_bernsteinModulus L hk
      have h2 : 0 ≤ ((x : ℝ) - (bernstein.z k : ℝ)) ^ 2 / δ ^ 2 := by positivity
      linarith
    · push Not at hk
      have hL_le_one : |L (bernstein.z k) - L x| ≤ 1 := by
        have hk_mem := mem_Icc_of_mem_lorenzDomain hL (bernstein.z k)
        have hx_mem := mem_Icc_of_mem_lorenzDomain hL x
        rw [abs_le]
        constructor <;> linarith [hk_mem.1, hk_mem.2, hx_mem.1, hx_mem.2]
      have hsq : 1 ≤ ((x : ℝ) - (bernstein.z k : ℝ)) ^ 2 / δ ^ 2 := by
        rw [one_le_div (pow_pos hδ 2)]
        have hle : δ ≤ |(x : ℝ) - (bernstein.z k : ℝ)| := by
          rw [abs_sub_comm]; exact hk.le
        nlinarith [sq_abs ((x : ℝ) - (bernstein.z k : ℝ))]
      linarith [bernsteinModulus_nonneg L hδ.le]
  have hquad : (x : ℝ) * (1 - (x : ℝ)) ≤ 1 / 4 := by linarith [sq_nonneg ((x : ℝ) - 1 / 2)]
  calc
    |∑ k : Fin (n + 1), (L (bernstein.z k) - L x) * bernstein n k x|
      ≤ ∑ k : Fin (n + 1), |(L (bernstein.z k) - L x) * bernstein n k x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin (n + 1), |L (bernstein.z k) - L x| * bernstein n k x :=
      Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg bernstein_nonneg]
    _ ≤ ∑ k : Fin (n + 1),
        (bernsteinModulus L δ + ((x : ℝ) - (bernstein.z k : ℝ)) ^ 2 / δ ^ 2) *
          bernstein n k x := by gcongr with k; exact hterm_le k
    _ = bernsteinModulus L δ * (∑ k : Fin (n + 1), bernstein n k x) +
        (∑ k : Fin (n + 1), ((x : ℝ) - (bernstein.z k : ℝ)) ^ 2 * bernstein n k x) / δ ^ 2 := by
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, div_mul_eq_mul_div,
        ← Finset.sum_div]
    _ = bernsteinModulus L δ + ((x : ℝ) * (1 - (x : ℝ)) / (n : ℝ)) / δ ^ 2 := by
      rw [bernstein.probability, mul_one, bernstein.variance hn]
    _ ≤ bernsteinModulus L δ + ((1 / 4 : ℝ) / (n : ℝ)) / δ ^ 2 := by gcongr
    _ = bernsteinModulus L δ + 1 / (4 * (n : ℝ) * δ ^ 2) := by ring

/-- Infimum form of the quantitative uniform Bernstein approximation bound
(`\label{eq:bernstein-uniform-bound}`, lines 3863–3865). -/
theorem norm_bernsteinCurve_sub_le_sInf {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain)
    {n : ℕ} (hn : n ≠ 0) :
    ‖bernsteinCurve n L - L‖ ≤
      sInf {bernsteinModulus L δ + 1 / (4 * (n : ℝ) * δ ^ 2) | (δ : ℝ) (_ : 0 < δ)} := by
  refine le_csInf ⟨bernsteinModulus L 1 + 1 / (4 * (n : ℝ) * 1 ^ 2), 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨δ, hδ, rfl⟩
  exact norm_bernsteinCurve_sub_le hL hn hδ

/-- Uniform convergence of the Bernstein approximations $B_n L \to L$ in $C([0, 1])$
(Appendix C Lemma 8, line 3866). -/
theorem tendsto_bernsteinCurve (L : C(unitInterval, ℝ)) :
    Tendsto (fun n : ℕ ↦ bernsteinCurve n L) atTop (𝓝 L) :=
  bernsteinApproximation_uniform L

theorem tendsto_norm_bernsteinCurve_sub (L : C(unitInterval, ℝ)) :
    Tendsto (fun n : ℕ ↦ ‖bernsteinCurve n L - L‖) atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_bernsteinCurve L)

/-! ### 4. Subsection 3.2 Reference Gap Estimates and Lemma 1 -/

theorem refCurvMin_pos {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    0 < refCurvMin q := by
  have hcont := (continuousOn_iteratedDerivIcc 2 hq.mem_smoothDirection.1).neg
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hcont
  refine lt_of_lt_of_le (neg_pos.mpr (hq.second_deriv_neg x₀ hx₀_mem))
    (le_csInf ⟨-iteratedDerivIcc 2 q 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_)
  rintro _ ⟨x, hx, rfl⟩; exact hx₀_min hx

theorem le_neg_iteratedDerivIcc_two {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : refCurvMin q ≤ -iteratedDerivIcc 2 q x :=
  csInf_le (isCompact_Icc.bddBelow_image
    (continuousOn_iteratedDerivIcc 2 hq.mem_smoothDirection.1).neg) ⟨x, hx, rfl⟩

theorem neg_iteratedDerivIcc_two_le {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : -iteratedDerivIcc 2 q x ≤ refCurvMax q :=
  le_csSup (isCompact_Icc.bddAbove_image
    (continuousOn_iteratedDerivIcc 2 hq.mem_smoothDirection.1).neg) ⟨x, hx, rfl⟩

private theorem iteratedDerivIcc_two_sub_smul_defaultReferenceGap
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    iteratedDerivIcc 2 (q - (refCurvMin q / 2) • defaultReferenceGap) x =
      iteratedDerivIcc 2 q x + refCurvMin q := by
  have hq2 : ContDiffWithinAt ℝ 2 (extendIcc q) (Set.Icc 0 1) x :=
    (hq.mem_smoothDirection.1.of_le (by simp)) x hx
  have hd2 : ContDiffWithinAt ℝ 2 (extendIcc ((refCurvMin q / 2) • defaultReferenceGap))
      (Set.Icc 0 1) x :=
    ((smul_mem_smoothIcc (refCurvMin q / 2) defaultReferenceGap_mem_smoothIcc).of_le
      (by simp)) x hx
  have hsub : extendIcc (q - (refCurvMin q / 2) • defaultReferenceGap) =
      extendIcc q - extendIcc ((refCurvMin q / 2) • defaultReferenceGap) := rfl
  have hsmul : extendIcc ((refCurvMin q / 2) • defaultReferenceGap) =
      (refCurvMin q / 2) • extendIcc defaultReferenceGap := rfl
  rw [iteratedDerivIcc_def, hsub,
    iteratedDerivWithin_sub hx uniqueDiffOn_Icc_zero_one hq2 hd2,
    hsmul, iteratedDerivWithin_const_smul_field, smul_eq_mul,
    ← iteratedDerivIcc_def, ← iteratedDerivIcc_def,
    iteratedDerivIcc_two_defaultReferenceGap hx]
  ring

private theorem concaveOn_sub_smul_defaultReferenceGap
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    ConcaveOn ℝ (Set.Icc 0 1) (extendIcc (q - (refCurvMin q / 2) • defaultReferenceGap)) := by
  refine concaveOn_extendIcc_of_second_deriv_nonpos
    (sub_mem_smoothIcc hq.mem_smoothDirection.1
      (smul_mem_smoothIcc _ defaultReferenceGap_mem_smoothIcc)) fun x hx ↦ ?_
  rw [iteratedDerivIcc_two_sub_smul_defaultReferenceGap hq hx]
  linarith [le_neg_iteratedDerivIcc_two hq hx]

private theorem nonneg_sub_smul_defaultReferenceGap
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ extendIcc (q - (refCurvMin q / 2) • defaultReferenceGap) x := by
  have hcomb := (concaveOn_sub_smul_defaultReferenceGap hq).2 ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  have hpt : (1 - x) • (0 : ℝ) + x • (1 : ℝ) = x := by simp [smul_eq_mul]
  rw [hpt, extendIcc_of_le_zero _ le_rfl, extendIcc_of_one_le _ le_rfl] at hcomb
  have h0 : (q - (refCurvMin q / 2) • defaultReferenceGap) 0 = 0 := by
    simp [hq.mem_smoothDirection.2.1]
  have h1 : (q - (refCurvMin q / 2) • defaultReferenceGap) 1 = 0 := by
    simp [hq.mem_smoothDirection.2.2]
  rwa [h0, h1, smul_zero, smul_zero, add_zero] at hcomb

/-- Quadratic lower bound $q(x) \ge \frac{a_q}{2}x(1-x)$ on $[0, 1]$ (line 1116). -/
theorem refGap_ge_quad {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    refCurvMin q / 2 * (x * (1 - x)) ≤ extendIcc q x := by
  have h := nonneg_sub_smul_defaultReferenceGap hq hx
  rwa [extendIcc_sub, extendIcc_smul, extendIcc_defaultReferenceGap_of_mem hx, sub_nonneg] at h

theorem refGap_pos_on_Ioo {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < extendIcc q x := by
  refine lt_of_lt_of_le ?_ (refGap_ge_quad hq ⟨hx.1.le, hx.2.le⟩)
  have ha := refCurvMin_pos hq; have hx1 := sub_pos.mpr hx.2; have hx0 := hx.1
  positivity

theorem refGap_nonneg {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) (x : unitInterval) :
    0 ≤ q x := by
  have h := refGap_ge_quad hq x.2; rw [extendIcc_coe] at h
  refine le_trans ?_ h
  have ha := (refCurvMin_pos hq).le; have hx0 := x.2.1; have hx1 := sub_nonneg.mpr x.2.2
  positivity

theorem refGap_half_pos {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    0 < q ⟨1 / 2, by norm_num⟩ := by
  have h := refGap_pos_on_Ioo hq (x := 1 / 2) ⟨by norm_num, by norm_num⟩
  rwa [extendIcc_of_mem _ ⟨by norm_num, by norm_num⟩] at h

theorem refScaleConst_pos {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    0 < refScaleConst q := by
  rw [refScaleConst_def]; have h := refGap_half_pos hq; positivity

/-- Left endpoint slope bound $q'(0) \ge a_q / 2$ (line 1124). -/
theorem refGap_deriv_zero_ge {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    refCurvMin q / 2 ≤ derivIcc q 0 := by
  let w := q - (refCurvMin q / 2) • defaultReferenceGap
  have hw_smooth : w ∈ SmoothIcc :=
    sub_mem_smoothIcc hq.mem_smoothDirection.1
      (smul_mem_smoothIcc _ defaultReferenceGap_mem_smoothIcc)
  have hslope := (concaveOn_sub_smul_defaultReferenceGap hq).neg.le_slope_of_hasDerivWithinAt
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
    (hasDerivWithinAt_extendIcc hw_smooth ⟨le_rfl, zero_le_one⟩).neg
  have h0 : extendIcc w 0 = 0 := by
    rw [extendIcc_of_le_zero _ le_rfl]; simp [w, hq.mem_smoothDirection.2.1]
  have h1 : extendIcc w 1 = 0 := by
    rw [extendIcc_of_one_le _ le_rfl]; simp [w, hq.mem_smoothDirection.2.2]
  have hsl : slope (-extendIcc w) 0 1 = 0 := by simp [slope_def_field, h0, h1]
  rw [hsl] at hslope
  have hderiv_w : derivIcc w 0 = derivIcc q 0 - refCurvMin q / 2 := by
    rw [derivIcc_sub hq.mem_smoothDirection.1
      (smul_mem_smoothIcc _ defaultReferenceGap_mem_smoothIcc) ⟨le_rfl, zero_le_one⟩,
      derivIcc_smul _ defaultReferenceGap_mem_smoothIcc ⟨le_rfl, zero_le_one⟩,
      derivIcc_defaultReferenceGap ⟨le_rfl, zero_le_one⟩]; ring
  linarith

theorem refGap_deriv_zero_pos {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    0 < derivIcc q 0 :=
  lt_of_lt_of_le (half_pos (refCurvMin_pos hq)) (refGap_deriv_zero_ge hq)

/-- Right endpoint slope bound $-q'(1) \ge a_q / 2$ (line 1125). -/
theorem refGap_neg_deriv_one_ge {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    refCurvMin q / 2 ≤ -derivIcc q 1 := by
  let w := q - (refCurvMin q / 2) • defaultReferenceGap
  have hw_smooth : w ∈ SmoothIcc :=
    sub_mem_smoothIcc hq.mem_smoothDirection.1
      (smul_mem_smoothIcc _ defaultReferenceGap_mem_smoothIcc)
  have hslope := (concaveOn_sub_smul_defaultReferenceGap hq).neg.slope_le_of_hasDerivWithinAt
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
    (hasDerivWithinAt_extendIcc hw_smooth ⟨zero_le_one, le_rfl⟩).neg
  have h0 : extendIcc w 0 = 0 := by
    rw [extendIcc_of_le_zero _ le_rfl]; simp [w, hq.mem_smoothDirection.2.1]
  have h1 : extendIcc w 1 = 0 := by
    rw [extendIcc_of_one_le _ le_rfl]; simp [w, hq.mem_smoothDirection.2.2]
  have hsl : slope (-extendIcc w) 0 1 = 0 := by simp [slope_def_field, h0, h1]
  rw [hsl] at hslope
  have hderiv_w : derivIcc w 1 = derivIcc q 1 + refCurvMin q / 2 := by
    rw [derivIcc_sub hq.mem_smoothDirection.1
      (smul_mem_smoothIcc _ defaultReferenceGap_mem_smoothIcc) ⟨zero_le_one, le_rfl⟩,
      derivIcc_smul _ defaultReferenceGap_mem_smoothIcc ⟨zero_le_one, le_rfl⟩,
      derivIcc_defaultReferenceGap ⟨zero_le_one, le_rfl⟩]; ring
  linarith

theorem refGap_deriv_one_neg {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    derivIcc q 1 < 0 := by
  linarith [lt_of_lt_of_le (half_pos (refCurvMin_pos hq)) (refGap_neg_deriv_one_ge hq)]

theorem lorenzArea_defaultReferenceGap : lorenzArea defaultReferenceGap = 1 / 6 := by
  rw [lorenzArea_def]
  have hcongr : Set.EqOn (extendIcc defaultReferenceGap) (fun x ↦ x - x ^ 2) (Set.uIcc 0 1) := by
    intro x hx; rw [Set.uIcc_of_le zero_le_one] at hx
    rw [extendIcc_defaultReferenceGap_of_mem hx]; ring
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
      ((continuous_pow 2).intervalIntegrable _ _),
    integral_id, integral_pow]
  norm_num

/-- Area lower bound $A(q) \ge a_q / 12$ (line 1130). -/
theorem lorenzArea_refGap_ge {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    refCurvMin q / 12 ≤ lorenzArea q := by
  have hmono : lorenzArea ((refCurvMin q / 2) • defaultReferenceGap) ≤ lorenzArea q := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_extendIcc _ 0 1) (intervalIntegrable_extendIcc _ 0 1) fun x hx ↦ ?_
    rw [extendIcc_smul, extendIcc_defaultReferenceGap_of_mem hx]; exact refGap_ge_quad hq hx
  rw [lorenzArea_smul, lorenzArea_defaultReferenceGap] at hmono
  linarith

theorem lorenzArea_refGap_pos {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    0 < lorenzArea q :=
  lt_of_lt_of_le (by linarith [refCurvMin_pos hq]) (lorenzArea_refGap_ge hq)

theorem concaveOn_extendIcc_refGap {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    ConcaveOn ℝ (Set.Icc 0 1) (extendIcc q) :=
  concaveOn_extendIcc_of_second_deriv_nonpos hq.mem_smoothDirection.1
    fun x hx ↦ (hq.second_deriv_neg x hx).le

/-- Chord lower bound $q(x) \ge 2q(1/2)\min\{x, 1-x\}$ on $[0, 1]$ (line 1211). -/
theorem refGap_ge_two_mul_half_mul_min {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    2 * q ⟨1 / 2, by norm_num⟩ * min x (1 - x) ≤ extendIcc q x := by
  have hconc := concaveOn_extendIcc_refGap hq
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq0 : extendIcc q 0 = 0 := by
    rw [extendIcc_of_le_zero _ le_rfl, hq.mem_smoothDirection.2.1]
  have hq1 : extendIcc q 1 = 0 := by
    rw [extendIcc_of_one_le _ le_rfl, hq.mem_smoothDirection.2.2]
  have hqhalf : extendIcc q (1 / 2) = q ⟨1 / 2, by norm_num⟩ := extendIcc_of_mem q hhalf_mem
  rcases le_total x (1 / 2) with hx_le | hx_ge
  · rw [min_eq_left (by linarith)]
    have hcomb := hconc.2 ⟨le_rfl, zero_le_one⟩ hhalf_mem
      (by linarith : 0 ≤ 1 - 2 * x) (by linarith [hx.1] : 0 ≤ 2 * x) (by ring)
    have hpt : (1 - 2 * x) • (0 : ℝ) + (2 * x) • (1 / 2 : ℝ) = x := by
      simp only [smul_eq_mul]; ring
    rw [hpt, hq0, hqhalf] at hcomb
    simp only [smul_eq_mul, mul_zero, zero_add] at hcomb; linarith
  · rw [min_eq_right (by linarith)]
    have hcomb := hconc.2 hhalf_mem ⟨zero_le_one, le_rfl⟩
      (by linarith [hx.2] : 0 ≤ 2 * (1 - x)) (by linarith : 0 ≤ 2 * x - 1) (by ring)
    have hpt : (2 * (1 - x)) • (1 / 2 : ℝ) + (2 * x - 1) • (1 : ℝ) = x := by
      simp only [smul_eq_mul]; ring
    rw [hpt, hq1, hqhalf] at hcomb
    simp only [smul_eq_mul, mul_zero, add_zero] at hcomb; linarith


/-- Left endpoint integral factor $A_f(x) := \int_0^1 f'(rx)\,dr$ (line 1159). -/
noncomputable def leftFactor (f : C(unitInterval, ℝ)) (x : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, derivIcc f (r * x)

/-- Right endpoint integral factor $B_f(x) := -\int_0^1 f'(x + r(1 - x))\,dr$ (line 1160). -/
noncomputable def rightFactor (f : C(unitInterval, ℝ)) (x : ℝ) : ℝ :=
  -∫ r in (0 : ℝ)..1, derivIcc f (x + r * (1 - x))

private theorem mul_mem_Icc_zero_one {r x : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : r * x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor <;> nlinarith [hr.1, hr.2, hx.1, hx.2]

private theorem convex_comb_mem_Icc_zero_one {r x : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : x + r * (1 - x) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor <;> nlinarith [hr.1, hr.2, hx.1, hx.2]

private theorem contDiffOn_leftFactor {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) :
    ContDiffOn ℝ ∞ (leftFactor f) (Set.Icc 0 1) := by
  let K : ℕ → ℝ → ℝ → ℝ := fun j r x ↦ r ^ j * iteratedDerivIcc (j + 1) f (r * x)
  have hmap0 : Set.MapsTo (fun p : ℝ × ℝ ↦ p.1 * p.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 1) := fun _ hp ↦ mul_mem_Icc_zero_one hp.1 hp.2
  have hK_cont : ∀ j : ℕ, ContinuousOn (Function.uncurry (K j)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    fun j ↦ (continuous_fst.pow j).continuousOn.mul
      ((continuousOn_iteratedDerivIcc (j + 1) hf).comp
        (continuous_fst.mul continuous_snd).continuousOn hmap0)
  have hK_deriv : ∀ j : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (K j r) (K (j + 1) r x) (Set.Icc 0 1) x := fun j r hr x hx ↦ by
    have hmap : Set.MapsTo (fun y : ℝ ↦ r * y) (Set.Icc 0 1) (Set.Icc 0 1) :=
      fun _ hy ↦ mul_mem_Icc_zero_one hr hy
    have hinner : HasDerivWithinAt (fun y : ℝ ↦ r * y) r (Set.Icc 0 1) x := by
      simpa using ((hasDerivAt_id' x).const_mul r).hasDerivWithinAt
    have houter := hasDerivWithinAt_iteratedDerivIcc (j + 1) hf (mul_mem_Icc_zero_one hr hx)
    exact ((houter.scomp x hinner hmap).const_mul (r ^ j)).congr_deriv
      (by dsimp [K]; rw [pow_succ']; ring)
  exact (contDiffOn_paramIntegral_seq zero_lt_one hK_cont hK_deriv).congr fun x _ ↦ by
    dsimp [leftFactor, K]; simp

private theorem contDiffOn_rightFactor {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc) :
    ContDiffOn ℝ ∞ (rightFactor f) (Set.Icc 0 1) := by
  let K : ℕ → ℝ → ℝ → ℝ := fun j r x ↦
    -((1 - r) ^ j * iteratedDerivIcc (j + 1) f (x + r * (1 - x)))
  have hmap0 : Set.MapsTo (fun p : ℝ × ℝ ↦ p.2 + p.1 * (1 - p.2))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 1) :=
    fun _ hp ↦ convex_comb_mem_Icc_zero_one hp.1 hp.2
  have hK_cont : ∀ j : ℕ, ContinuousOn (Function.uncurry (K j)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    fun j ↦ (((continuous_const.sub continuous_fst).pow j).continuousOn.mul
      ((continuousOn_iteratedDerivIcc (j + 1) hf).comp
        (continuous_snd.add (continuous_fst.mul (continuous_const.sub continuous_snd))).continuousOn
        hmap0)).neg
  have hK_deriv : ∀ j : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (K j r) (K (j + 1) r x) (Set.Icc 0 1) x := fun j r hr x hx ↦ by
    have hmap : Set.MapsTo (fun y : ℝ ↦ y + r * (1 - y)) (Set.Icc 0 1) (Set.Icc 0 1) :=
      fun _ hy ↦ convex_comb_mem_Icc_zero_one hr hy
    have hinner : HasDerivWithinAt (fun y : ℝ ↦ y + r * (1 - y)) (1 - r) (Set.Icc 0 1) x := by
      have h : HasDerivAt (fun y : ℝ ↦ y + r * (1 - y)) (1 + r * (0 - 1)) x :=
        (hasDerivAt_id' x).add (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).const_mul r)
      exact (h.congr_deriv (by ring)).hasDerivWithinAt
    have houter := hasDerivWithinAt_iteratedDerivIcc (j + 1) hf (convex_comb_mem_Icc_zero_one hr hx)
    exact (((houter.scomp x hinner hmap).const_mul ((1 - r) ^ j)).neg).congr_deriv
      (by dsimp [K]; rw [pow_succ']; ring)
  exact (contDiffOn_paramIntegral_seq zero_lt_one hK_cont hK_deriv).congr fun x _ ↦ by
    dsimp [rightFactor, K]; simp [intervalIntegral.integral_neg]

private theorem mul_leftFactor_eq {h : C(unitInterval, ℝ)} (hh : h ∈ SmoothDirection)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : x * leftFactor h x = extendIcc h x := by
  rw [leftFactor, ← intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun r ↦ extendIcc h (r * x)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuous_extendIcc h).comp_continuousOn (continuous_id'.mul continuous_const).continuousOn
  have hg'_cont : ContinuousOn (fun r ↦ x * derivIcc h (r * x)) (Set.Icc 0 1) :=
    continuousOn_const.mul ((continuousOn_derivIcc hh.1).comp
      (continuous_id'.mul continuous_const).continuousOn fun _ hr ↦ mul_mem_Icc_zero_one hr hx)
  have hg_deriv : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (x * derivIcc h (r * x)) (Set.Icc 0 1) r := fun r hr ↦ by
    have hmap : Set.MapsTo (fun s : ℝ ↦ s * x) (Set.Icc 0 1) (Set.Icc 0 1) :=
      fun _ hs ↦ mul_mem_Icc_zero_one hs hx
    have hinner : HasDerivWithinAt (fun s : ℝ ↦ s * x) x (Set.Icc 0 1) r := by
      simpa using ((hasDerivAt_id' r).mul_const x).hasDerivWithinAt
    have hcomp := (hasDerivWithinAt_extendIcc hh.1 (mul_mem_Icc_zero_one hr hx)).scomp r hinner hmap
    exact hcomp.congr_deriv (by simp [smul_eq_mul])
  rw [integral_hasDerivWithinAt_Icc hg_cont hg'_cont hg_deriv
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩]
  dsimp [g]
  rw [one_mul, zero_mul, extendIcc_of_le_zero _ le_rfl, hh.2.1, sub_zero]

private theorem mul_rightFactor_eq {h : C(unitInterval, ℝ)} (hh : h ∈ SmoothDirection)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : (1 - x) * rightFactor h x = extendIcc h x := by
  have hint_eq : (1 - x) * (∫ r in (0 : ℝ)..1, derivIcc h (x + r * (1 - x))) =
      -extendIcc h x := by
    rw [← intervalIntegral.integral_const_mul]
    let g : ℝ → ℝ := fun r ↦ extendIcc h (x + r * (1 - x))
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      (continuous_extendIcc h).comp_continuousOn
        (continuous_const.add (continuous_id'.mul continuous_const)).continuousOn
    have hg'_cont : ContinuousOn (fun r ↦ (1 - x) * derivIcc h (x + r * (1 - x))) (Set.Icc 0 1) :=
      continuousOn_const.mul ((continuousOn_derivIcc hh.1).comp
        (continuous_const.add (continuous_id'.mul continuous_const)).continuousOn
        fun _ hr ↦ convex_comb_mem_Icc_zero_one hr hx)
    have hg_deriv : ∀ r ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt g ((1 - x) * derivIcc h (x + r * (1 - x))) (Set.Icc 0 1) r := fun r hr ↦ by
      have hmap : Set.MapsTo (fun s : ℝ ↦ x + s * (1 - x)) (Set.Icc 0 1) (Set.Icc 0 1) :=
        fun _ hs ↦ convex_comb_mem_Icc_zero_one hs hx
      have hinner : HasDerivWithinAt (fun s : ℝ ↦ x + s * (1 - x)) (1 - x) (Set.Icc 0 1) r :=
        (((hasDerivAt_const r x).add ((hasDerivAt_id' r).mul_const (1 - x))).congr_deriv
          (by ring)).hasDerivWithinAt
      have hcomp := (hasDerivWithinAt_extendIcc hh.1
        (convex_comb_mem_Icc_zero_one hr hx)).scomp r hinner hmap
      exact hcomp.congr_deriv (by simp [smul_eq_mul])
    rw [integral_hasDerivWithinAt_Icc hg_cont hg'_cont hg_deriv
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩]
    dsimp [g]
    have h1 : x + 1 * (1 - x) = 1 := by ring
    have h0 : x + 0 * (1 - x) = x := by ring
    rw [h1, h0, extendIcc_of_one_le _ le_rfl, hh.2.2, zero_sub]
  rw [rightFactor, mul_neg, hint_eq, neg_neg]

private theorem leftFactor_zero (f : C(unitInterval, ℝ)) : leftFactor f 0 = derivIcc f 0 := by
  simp [leftFactor]

private theorem rightFactor_zero {h : C(unitInterval, ℝ)} (hh : h ∈ SmoothDirection) :
    rightFactor h 0 = 0 := by
  have h0 := mul_rightFactor_eq hh (x := 0) ⟨le_rfl, zero_le_one⟩
  rwa [sub_zero, one_mul, extendIcc_of_le_zero _ le_rfl, hh.2.1] at h0

private theorem leftFactor_one {h : C(unitInterval, ℝ)} (hh : h ∈ SmoothDirection) :
    leftFactor h 1 = 0 := by
  have h1 := mul_leftFactor_eq hh (x := 1) ⟨zero_le_one, le_rfl⟩
  rwa [one_mul, extendIcc_of_one_le _ le_rfl, hh.2.2] at h1

private theorem rightFactor_one (f : C(unitInterval, ℝ)) : rightFactor f 1 = -derivIcc f 1 := by
  simp [rightFactor]

private theorem mul_leftFactor_add_rightFactor {h : C(unitInterval, ℝ)} (hh : h ∈ SmoothDirection)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    x * (1 - x) * (leftFactor h x + rightFactor h x) = extendIcc h x := by
  calc
    x * (1 - x) * (leftFactor h x + rightFactor h x)
      = (1 - x) * (x * leftFactor h x) + x * ((1 - x) * rightFactor h x) := by ring
    _ = (1 - x) * extendIcc h x + x * extendIcc h x := by
      rw [mul_leftFactor_eq hh hx, mul_rightFactor_eq hh hx]
    _ = extendIcc h x := by ring

private theorem leftFactor_add_rightFactor_refGap_pos {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 < leftFactor q x + rightFactor q x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [leftFactor_zero, rightFactor_zero hq.mem_smoothDirection, add_zero]
    exact refGap_deriv_zero_pos hq
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [leftFactor_one hq.mem_smoothDirection, rightFactor_one, zero_add, neg_pos]
      exact refGap_deriv_one_neg hq
    · have hprod := mul_leftFactor_add_rightFactor hq.mem_smoothDirection hx
      have hq_pos : 0 < extendIcc q x := refGap_pos_on_Ioo hq ⟨hx0, hx1⟩
      rw [← hprod] at hq_pos
      exact pos_of_mul_pos_right hq_pos (mul_pos hx0 (sub_pos.mpr hx1)).le

private theorem contDiffOn_divRefGap_aux {q h : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) (hh : h ∈ SmoothDirection) :
    ContDiffOn ℝ ∞
      (fun x ↦ (leftFactor h x + rightFactor h x) / (leftFactor q x + rightFactor q x))
      (Set.Icc 0 1) :=
  ((contDiffOn_leftFactor hh.1).add (contDiffOn_rightFactor hh.1)).div
    ((contDiffOn_leftFactor hq.mem_smoothDirection.1).add
      (contDiffOn_rightFactor hq.mem_smoothDirection.1))
    fun _ hx ↦ (leftFactor_add_rightFactor_refGap_pos hq hx).ne'

/-- Smooth quotient $h / q \in C^\infty([0, 1])$ of a smooth direction $h \in V$ by a reference gap
$q$ (Lemma 1, lines 1144–1197). -/
noncomputable def divRefGap (q h : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  @dite _ (IsReferenceGap q ∧ h ∈ SmoothDirection) (Classical.propDecidable _)
    (fun H ↦ ofContinuousOn
      (fun x ↦ (leftFactor h x + rightFactor h x) / (leftFactor q x + rightFactor q x))
      (by exact (contDiffOn_divRefGap_aux H.1 H.2).continuousOn))
    (fun _ ↦ 0)

theorem extendIcc_divRefGap_of_mem {q h : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) (hh : h ∈ SmoothDirection) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    extendIcc (divRefGap q h) x =
      (leftFactor h x + rightFactor h x) / (leftFactor q x + rightFactor q x) := by
  have hd : divRefGap q h =
      ofContinuousOn
        (fun y ↦ (leftFactor h y + rightFactor h y) / (leftFactor q y + rightFactor q y))
        (contDiffOn_divRefGap_aux hq hh).continuousOn := by
    dsimp [divRefGap]
    split_ifs with H
    · rfl
    · exact False.elim (H ⟨hq, hh⟩)
  rw [hd, extendIcc_ofContinuousOn_eq_on _ _ hx]

theorem divRefGap_mem_smoothIcc (q h : C(unitInterval, ℝ)) :
    divRefGap q h ∈ SmoothIcc := by
  dsimp [divRefGap]
  split_ifs with H
  · exact (contDiffOn_divRefGap_aux H.1 H.2).congr fun x hx ↦
      extendIcc_ofContinuousOn_eq_on _ _ hx
  · exact zero_mem_smoothIcc

theorem divRefGap_apply_of_mem_Ioo {q h : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) (hh : h ∈ SmoothDirection)
    (x : unitInterval) (hx : (x : ℝ) ∈ Set.Ioo 0 1) :
    divRefGap q h x = h x / q x := by
  rw [← extendIcc_coe (divRefGap q h) x, extendIcc_divRefGap_of_mem hq hh x.2]
  have hprod_h := mul_leftFactor_add_rightFactor hh x.2
  have hprod_q := mul_leftFactor_add_rightFactor hq.mem_smoothDirection x.2
  rw [extendIcc_coe] at hprod_h hprod_q
  have hx_ne : (x : ℝ) * (1 - (x : ℝ)) ≠ 0 := mul_ne_zero hx.1.ne' (sub_pos.mpr hx.2).ne'
  rw [← hprod_h, ← hprod_q, mul_div_mul_left _ _ hx_ne]

theorem mul_divRefGap {q h : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) (hh : h ∈ SmoothDirection) :
    q * divRefGap q h = h := by
  ext x
  rw [ContinuousMap.mul_apply]
  rcases eq_or_lt_of_le x.2.1 with hx0 | hx0
  · have hx_eq : x = 0 := Subtype.ext hx0.symm
    rw [hx_eq, hq.mem_smoothDirection.2.1, zero_mul, hh.2.1]
  · rcases eq_or_lt_of_le x.2.2 with hx1 | hx1
    · have hx_eq : x = 1 := Subtype.ext hx1
      rw [hx_eq, hq.mem_smoothDirection.2.2, zero_mul, hh.2.2]
    · rw [divRefGap_apply_of_mem_Ioo hq hh x ⟨hx0, hx1⟩]
      have hq_ne : q x ≠ 0 := by
        rw [← extendIcc_coe]; exact (refGap_pos_on_Ioo hq ⟨hx0, hx1⟩).ne'
      exact mul_div_cancel₀ (h x) hq_ne

theorem divRefGap_zero {q h : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) (hh : h ∈ SmoothDirection) :
    divRefGap q h 0 = derivIcc h 0 / derivIcc q 0 := by
  rw [← extendIcc_coe (divRefGap q h) 0, extendIcc_divRefGap_of_mem hq hh (0 : unitInterval).2]
  change (leftFactor h 0 + rightFactor h 0) / (leftFactor q 0 + rightFactor q 0) = _
  rw [leftFactor_zero, rightFactor_zero hh, leftFactor_zero,
    rightFactor_zero hq.mem_smoothDirection, add_zero, add_zero]

theorem divRefGap_one {q h : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) (hh : h ∈ SmoothDirection) :
    divRefGap q h 1 = derivIcc h 1 / derivIcc q 1 := by
  rw [← extendIcc_coe (divRefGap q h) 1, extendIcc_divRefGap_of_mem hq hh (1 : unitInterval).2]
  change (leftFactor h 1 + rightFactor h 1) / (leftFactor q 1 + rightFactor q 1) = _
  rw [leftFactor_one hh, rightFactor_one, leftFactor_one hq.mem_smoothDirection,
    rightFactor_one, zero_add, zero_add, neg_div_neg_eq]

private theorem exists_seq_Ioo_tendsto (x : unitInterval) :
    ∃ u : ℕ → unitInterval,
      (∀ n : ℕ, (u n : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧ Tendsto u atTop (𝓝 x) := by
  have hseq_mem : ∀ n : ℕ, (1 / ((n : ℝ) + 2)) * (1 / 2 : ℝ) +
      (1 - 1 / ((n : ℝ) + 2)) * (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      (one_div_le_one_div hn (by norm_num)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    constructor <;> nlinarith [one_div_pos.mpr hn, x.2.1, x.2.2]
  refine ⟨fun n ↦ ⟨(1 / ((n : ℝ) + 2)) * (1 / 2 : ℝ) + (1 - 1 / ((n : ℝ) + 2)) * (x : ℝ),
      Set.Ioo_subset_Icc_self (hseq_mem n)⟩, hseq_mem, ?_⟩
  rw [tendsto_subtype_rng]
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by dsimp; push_cast; ring
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 ((1 : ℝ) - 0)) :=
    tendsto_const_nhds.sub h0
  simpa using (h0.mul_const (1 / 2 : ℝ)).add (h1.mul_const (x : ℝ))

/-- Uniqueness of the continuous extension of $h / q$ to $[0, 1]$ (Lemma 1, line 1197). -/
theorem divRefGap_unique {q h k : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) (hh : h ∈ SmoothDirection)
    (hk : ∀ x : unitInterval, (x : ℝ) ∈ Set.Ioo 0 1 → k x = h x / q x) :
    k = divRefGap q h := by
  ext x
  obtain ⟨u, hu_mem, hu_tendsto⟩ := exists_seq_Ioo_tendsto x
  have heq : (fun n : ℕ ↦ k (u n)) = (fun n : ℕ ↦ divRefGap q h (u n)) :=
    funext fun n ↦ by rw [hk (u n) (hu_mem n), divRefGap_apply_of_mem_Ioo hq hh (u n) (hu_mem n)]
  have hk_lim : Tendsto (fun n : ℕ ↦ k (u n)) atTop (𝓝 (k x)) :=
    (k.continuous.tendsto x).comp hu_tendsto
  rw [heq] at hk_lim
  exact tendsto_nhds_unique hk_lim (((divRefGap q h).continuous.tendsto x).comp hu_tendsto)

/-- Endpoint integral bound $|h(x)| \le \min\{x, 1 - x\}\|h'\|_\infty$ for $h \in V$ (line 1204). -/
theorem abs_extendIcc_le_min_mul_norm_smoothDeriv {h : C(unitInterval, ℝ)}
    (hh : h ∈ SmoothDirection) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |extendIcc h x| ≤ min x (1 - x) * ‖smoothDeriv h‖ := by
  have hleft : |leftFactor h x| ≤ ‖smoothDeriv h‖ := by
    simpa [leftFactor, Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := ‖smoothDeriv h‖) (f := fun r ↦ derivIcc h (r * x)) fun r hr ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hr
          have hrx := mul_mem_Icc_zero_one (Set.Ioc_subset_Icc_self hr) hx
          rw [Real.norm_eq_abs, ← extendIcc_smoothDeriv_of_mem_smoothIcc hh.1 hrx]
          exact abs_extendIcc_le_norm (smoothDeriv h) (r * x)
  have hright : |rightFactor h x| ≤ ‖smoothDeriv h‖ := by
    simpa [rightFactor, Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := ‖smoothDeriv h‖) (f := fun r ↦ derivIcc h (x + r * (1 - x))) fun r hr ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hr
          have hrx := convex_comb_mem_Icc_zero_one (Set.Ioc_subset_Icc_self hr) hx
          rw [Real.norm_eq_abs, ← extendIcc_smoothDeriv_of_mem_smoothIcc hh.1 hrx]
          exact abs_extendIcc_le_norm (smoothDeriv h) (x + r * (1 - x))
  rcases le_total x (1 - x) with hle | hge
  · rw [min_eq_left hle, ← mul_leftFactor_eq hh hx, abs_mul, abs_of_nonneg hx.1]
    exact mul_le_mul_of_nonneg_left hleft hx.1
  · rw [min_eq_right hge, ← mul_rightFactor_eq hh hx, abs_mul, abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact mul_le_mul_of_nonneg_left hright (sub_nonneg.mpr hx.2)

/-- Uniform norm bound $\|h / q\|_\infty \le C_q \|h'\|_\infty$ for $h \in V$
(Lemma 1, line 1151). -/
theorem norm_divRefGap_le {q h : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) (hh : h ∈ SmoothDirection) :
    ‖divRefGap q h‖ ≤ refScaleConst q * ‖smoothDeriv h‖ := by
  have hC_nonneg : 0 ≤ refScaleConst q * ‖smoothDeriv h‖ :=
    mul_nonneg (refScaleConst_pos hq).le (norm_nonneg _)
  have h_Ioo : ∀ x : unitInterval, (x : ℝ) ∈ Set.Ioo 0 1 →
      |divRefGap q h x| ≤ refScaleConst q * ‖smoothDeriv h‖ := fun x hx ↦ by
    rw [divRefGap_apply_of_mem_Ioo hq hh x hx]
    have hq_pos : 0 < q x := by rw [← extendIcc_coe]; exact refGap_pos_on_Ioo hq hx
    rw [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos]
    have hchord := refGap_ge_two_mul_half_mul_min hq x.2
    rw [extendIcc_coe] at hchord
    let qhalf : ℝ := q ⟨1 / 2, by norm_num⟩
    have hqhalf_ne : qhalf ≠ 0 := (refGap_half_pos hq).ne'
    calc
      |h x| = |extendIcc h x| := by rw [extendIcc_coe]
      _ ≤ min (x : ℝ) (1 - (x : ℝ)) * ‖smoothDeriv h‖ :=
        abs_extendIcc_le_min_mul_norm_smoothDeriv hh x.2
      _ = refScaleConst q * ‖smoothDeriv h‖ * (2 * qhalf * min (x : ℝ) (1 - (x : ℝ))) := by
        change min (x : ℝ) (1 - (x : ℝ)) * ‖smoothDeriv h‖ =
          (1 / (2 * qhalf)) * ‖smoothDeriv h‖ * (2 * qhalf * min (x : ℝ) (1 - (x : ℝ)))
        field_simp [hqhalf_ne]
      _ ≤ refScaleConst q * ‖smoothDeriv h‖ * q x :=
        mul_le_mul_of_nonneg_left hchord hC_nonneg
  refine (ContinuousMap.norm_le _ hC_nonneg).mpr fun x ↦ ?_
  rw [Real.norm_eq_abs]
  obtain ⟨u, hu_mem, hu_tendsto⟩ := exists_seq_Ioo_tendsto x
  have hlim := ((continuous_abs.comp (divRefGap q h).continuous).tendsto x).comp hu_tendsto
  exact le_of_tendsto' hlim fun n ↦ h_Ioo (u n) (hu_mem n)

/-- Smooth test family $h_\varepsilon(x) := \sqrt{1/4 + \varepsilon^2} -
\sqrt{(x - 1/2)^2 + \varepsilon^2}$ in $V$ used to prove optimality of $C_q$ (line 1230). -/
private noncomputable def optTestDir (ε : ℝ) : C(unitInterval, ℝ) :=
  ofContinuousOn (fun x : ℝ ↦ Real.sqrt (1 / 4 + ε ^ 2) - Real.sqrt ((x - 1 / 2) ^ 2 + ε ^ 2))
    (by fun_prop)

private theorem optTestDir_mem_smoothDirection {ε : ℝ} (hε : 0 < ε) :
    optTestDir ε ∈ SmoothDirection := by
  have hpos : ∀ x : ℝ, (x - 1 / 2) ^ 2 + ε ^ 2 ≠ 0 :=
    fun x ↦ (by positivity : 0 < (x - 1 / 2) ^ 2 + ε ^ 2).ne'
  have hsmooth : ContDiffOn ℝ ∞
      (fun x : ℝ ↦ Real.sqrt (1 / 4 + ε ^ 2) - Real.sqrt ((x - 1 / 2) ^ 2 + ε ^ 2))
      (Set.Icc 0 1) := contDiffOn_const.sub fun x _ ↦ by
    have hpoly : ContDiffAt ℝ ∞ (fun y : ℝ ↦ (y - 1 / 2) ^ 2 + ε ^ 2) x := by fun_prop
    exact (ContDiffAt.sqrt hpoly (hpos x)).contDiffWithinAt
  refine ⟨hsmooth.congr (fun x hx ↦ extendIcc_ofContinuousOn_eq_on _ _ hx), ?_, ?_⟩
  · change Real.sqrt (1 / 4 + ε ^ 2) - Real.sqrt (((0 : ℝ) - 1 / 2) ^ 2 + ε ^ 2) = 0; ring_nf
  · change Real.sqrt (1 / 4 + ε ^ 2) - Real.sqrt (((1 : ℝ) - 1 / 2) ^ 2 + ε ^ 2) = 0; ring_nf

private theorem derivIcc_optTestDir {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    derivIcc (optTestDir ε) x = -(x - 1 / 2) / Real.sqrt ((x - 1 / 2) ^ 2 + ε ^ 2) := by
  rw [derivIcc_def, optTestDir, derivWithin_congr
    (fun y hy ↦ extendIcc_ofContinuousOn_eq_on _ _ hy) (extendIcc_ofContinuousOn_eq_on _ _ hx)]
  have hpos : 0 < (x - 1 / 2) ^ 2 + ε ^ 2 := by positivity
  have hpoly : HasDerivAt (fun y : ℝ ↦ (y - 1 / 2) ^ 2 + ε ^ 2) (2 * (x - 1 / 2)) x :=
    ((((hasDerivAt_id' x).sub (hasDerivAt_const x (1 / 2 : ℝ))).pow 2).add
      (hasDerivAt_const x (ε ^ 2))).congr_deriv (by dsimp; ring)
  have hsqrt : HasDerivAt
      (fun y : ℝ ↦ Real.sqrt (1 / 4 + ε ^ 2) - Real.sqrt ((y - 1 / 2) ^ 2 + ε ^ 2))
      (-(x - 1 / 2) / Real.sqrt ((x - 1 / 2) ^ 2 + ε ^ 2)) x := by
    refine ((hasDerivAt_const x (Real.sqrt (1 / 4 + ε ^ 2))).sub
      (hpoly.sqrt hpos.ne')).congr_deriv ?_
    have hne : Real.sqrt ((x - 1 / 2) ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]; ring
  exact hsqrt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x hx)

private theorem norm_smoothDeriv_optTestDir_le_one {ε : ℝ} (hε : 0 < ε) :
    ‖smoothDeriv (optTestDir ε)‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
  rw [Real.norm_eq_abs, smoothDeriv_apply_of_mem_smoothIcc (optTestDir_mem_smoothDirection hε).1,
    derivIcc_optTestDir hε x.2, abs_div, abs_neg]
  have hpos : 0 < Real.sqrt (((x : ℝ) - 1 / 2) ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_of_pos hpos, div_le_one hpos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])

/-- Optimality of $C_q = \frac{1}{2q(1/2)}$ within $V$
(Lemma 1, lines 1154 and 1227–1251). -/
theorem refScaleConst_optimal {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {C : ℝ} (hC : ∀ h ∈ SmoothDirection, ‖divRefGap q h‖ ≤ C * ‖smoothDeriv h‖) :
    refScaleConst q ≤ C := by
  have hqhalf : 0 < q ⟨1 / 2, by norm_num⟩ := refGap_half_pos hq
  have h_eps : ∀ ε > 0, (1 / 2 - ε) / q ⟨1 / 2, by norm_num⟩ ≤ C := fun ε hε ↦ by
    have hh : optTestDir ε ∈ SmoothDirection := optTestDir_mem_smoothDirection hε
    have h1 := hC (optTestDir ε) hh
    have h2 : |divRefGap q (optTestDir ε) ⟨1 / 2, by norm_num⟩| ≤ ‖divRefGap q (optTestDir ε)‖ :=
      ContinuousMap.norm_coe_le_norm (divRefGap q (optTestDir ε)) ⟨1 / 2, by norm_num⟩
    have hmid_val : optTestDir ε ⟨1 / 2, by norm_num⟩ = Real.sqrt (1 / 4 + ε ^ 2) - ε := by
      change Real.sqrt (1 / 4 + ε ^ 2) - Real.sqrt (((1 / 2 : ℝ) - 1 / 2) ^ 2 + ε ^ 2) = _
      rw [show ((1 / 2 : ℝ) - 1 / 2) ^ 2 + ε ^ 2 = ε ^ 2 by ring, Real.sqrt_sq hε.le]
    have hmid_ge : 1 / 2 - ε ≤ optTestDir ε ⟨1 / 2, by norm_num⟩ := by
      rw [hmid_val]
      have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 4 + ε ^ 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), show (1 / 2 : ℝ) ^ 2 = 1 / 4 by ring]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      linarith
    have hdiv_ge : (1 / 2 - ε) / q ⟨1 / 2, by norm_num⟩ ≤
        |divRefGap q (optTestDir ε) ⟨1 / 2, by norm_num⟩| := by
      refine le_trans ?_ (le_abs_self _)
      rw [divRefGap_apply_of_mem_Ioo hq hh ⟨1 / 2, by norm_num⟩ ⟨by norm_num, by norm_num⟩]
      exact div_le_div_of_nonneg_right hmid_ge hqhalf.le
    have hC_nonneg : 0 ≤ C := by
      by_contra! hC_neg
      have hpt := ContinuousMap.norm_coe_le_norm (smoothDeriv (optTestDir ε)) 1
      rw [Real.norm_eq_abs, smoothDeriv_apply_of_mem_smoothIcc hh.1,
        derivIcc_optTestDir hε (1 : unitInterval).2, abs_div, abs_neg] at hpt
      have hden : 0 < Real.sqrt (((1 : ℝ) - 1 / 2) ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hpos : 0 < |(1 : ℝ) - 1 / 2| / |Real.sqrt (((1 : ℝ) - 1 / 2) ^ 2 + ε ^ 2)| :=
        div_pos (by norm_num) (abs_pos.mpr hden.ne')
      linarith [mul_neg_of_neg_of_pos hC_neg (lt_of_lt_of_le hpos hpt),
        norm_nonneg (divRefGap q (optTestDir ε))]
    have h3 : C * ‖smoothDeriv (optTestDir ε)‖ ≤ C := by
      simpa using mul_le_mul_of_nonneg_left (norm_smoothDeriv_optTestDir_le_one hε) hC_nonneg
    linarith
  rw [refScaleConst_def]
  by_contra! hlt
  have hε_pos : 0 < (1 / 2 - C * q ⟨1 / 2, by norm_num⟩) / 2 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 2 * q ⟨1 / 2, by norm_num⟩)).mp hlt]
  linarith [(div_le_iff₀ hqhalf).mp (h_eps _ hε_pos)]

end Papers.arxiv_2610_40312
