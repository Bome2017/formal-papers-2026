module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heike Faßbender, Serkan Gugercin, Till
   Peters, "Bilinear Systems with Quadratic Outputs: $\mathcal{H}_2$ Analysis, Optimality
   Conditions for Model Reduction, and Algorithmic Solutions", arXiv:2607.19507v1,
   https://arxiv.org/abs/2607.19507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2607_19507.Sylvester

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Bilinear Systems with Quadratic Outputs: Input Spaces, State Flow, and Loewner Bound

Foundational $L^2$ input spaces, active-input projection, Carathéodory state trajectory,
quadratic output, fundamental solution matrix, Duhamel variation-of-constants representation,
Lyapunov matrix flow, and deterministic fundamental-solution Loewner bound for Section 5
(`\label{sec:5}`) of `arXiv:2607.19507` (*Bilinear Systems with Quadratic Outputs: $\mathcal{H}_2$
Analysis, Optimality Conditions for Model Reduction, and Algorithmic Solutions* by Heike Faßbender,
Serkan Gugercin, and Till Peters).

## Source correspondence

* Section 5 (`\label{sec:5}`): `zeroInactiveInput` (`u⁰`), `bqoState` (`\eqref{eq:BQO_state}`),
  `bqoOutput` (`\eqref{eq:BQO_output}`), `bqoFundMat` (`\Phi_u(t, s)`), `lyapFlow`
  (`\bar{Z}(t, Z_0)`), `finiteReachGramian` (`P_t`), and `posSemidef_fundMat_loewner_bound`
  (Loewner inequality in the proof of `\label{thm:bqo_out_est}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_19507

open Filter MeasureTheory Set Topology
open scoped Kronecker Matrix NNReal


/-! ### 1. L² Inputs, Active-Input Projection, Vector Kronecker, and Cauchy–Schwarz -/

section L2Inputs

/-- Tensor (Kronecker) product `v ⊗ w : a × b → ℝ` of two real vectors. -/
def vecKron {a b : Type*} (v : a → ℝ) (w : b → ℝ) : a × b → ℝ := fun ij ↦ v ij.1 * w ij.2

theorem vecKron_def {a b : Type*} (v : a → ℝ) (w : b → ℝ) :
    vecKron v w = fun ij ↦ v ij.1 * w ij.2 := rfl

@[simp, grind =]
theorem vecKron_apply {a b : Type*} (v : a → ℝ) (w : b → ℝ) (i : a) (j : b) :
    vecKron v w (i, j) = v i * w j := rfl

theorem vecNormSq_vecKron {a b : Type*} [Fintype a] [Fintype b] (v : a → ℝ) (w : b → ℝ) :
    vecNormSq (vecKron v w) = vecNormSq v * vecNormSq w := by
  simp only [vecNormSq_def, vecKron, Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum,
    ← Finset.sum_mul]

/-- Active-input projection `u⁰` retaining only input components with `S.N k ≠ 0`. -/
def zeroInactiveInput {n m p : Type*} (S : BqoRealization n m p)
    (u : ℝ → m → ℝ) (s : ℝ) (k : m) : ℝ :=
  @ite _ (S.N k = 0) (Classical.propDecidable _) 0 (u s k)

theorem zeroInactiveInput_def {n m p : Type*} (S : BqoRealization n m p)
    (u : ℝ → m → ℝ) (s : ℝ) (k : m) :
    zeroInactiveInput S u s k =
      @ite _ (S.N k = 0) (Classical.propDecidable _) 0 (u s k) := rfl

@[simp, grind =]
theorem zeroInactiveInput_apply_of_eq_zero {n m p : Type*} (S : BqoRealization n m p)
    (u : ℝ → m → ℝ) (s : ℝ) {k : m} (hk : S.N k = 0) :
    zeroInactiveInput S u s k = 0 := by
  classical
  simp [zeroInactiveInput_def, hk]

@[simp, grind =]
theorem zeroInactiveInput_apply_of_ne_zero {n m p : Type*} (S : BqoRealization n m p)
    (u : ℝ → m → ℝ) (s : ℝ) {k : m} (hk : S.N k ≠ 0) :
    zeroInactiveInput S u s k = u s k := by
  classical
  simp [zeroInactiveInput_def, hk]

theorem zeroInactiveInput_smul_N {n m p : Type*} (S : BqoRealization n m p)
    (u : ℝ → m → ℝ) (s : ℝ) (k : m) :
    u s k • S.N k = zeroInactiveInput S u s k • S.N k := by
  by_cases hk : S.N k = 0
  · simp [hk]
  · simp [zeroInactiveInput_apply_of_ne_zero S u s hk]

theorem zeroInactiveInput_err_apply {n m p r : Type*}
    (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (u : ℝ → m → ℝ) (s : ℝ) (k : m) :
    zeroInactiveInput (S.err Shat) u s k =
      @ite _ (S.N k = 0 ∧ Shat.N k = 0) (Classical.propDecidable _) 0 (u s k) := by
  classical
  have hiff : (S.err Shat).N k = 0 ↔ S.N k = 0 ∧ Shat.N k = 0 := by
    rw [BqoRealization.err_N]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    · ext i j; simpa using congrArg (fun M ↦ M (Sum.inl i) (Sum.inl j)) h
    · ext i j; simpa using congrArg (fun M ↦ M (Sum.inr i) (Sum.inr j)) h
    · rw [h1, h2]; ext i j; cases i <;> cases j <;> rfl
  by_cases h1 : (S.err Shat).N k = 0
  · rw [zeroInactiveInput_apply_of_eq_zero (S.err Shat) u s h1]; simp [hiff.mp h1]
  · rw [zeroInactiveInput_apply_of_ne_zero (S.err Shat) u s h1]
    simp [show ¬(S.N k = 0 ∧ Shat.N k = 0) from fun h ↦ h1 (hiff.mpr h)]

theorem vecNormSq_zeroInactiveInput_le {n m p : Type*} [Fintype m]
    (S : BqoRealization n m p) (u : ℝ → m → ℝ) (s : ℝ) :
    vecNormSq (zeroInactiveInput S u s) ≤ vecNormSq (u s) := by
  rw [vecNormSq_def, vecNormSq_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk : S.N k = 0
  · simp [zeroInactiveInput_apply_of_eq_zero S u s hk, sq_nonneg]
  · simp [zeroInactiveInput_apply_of_ne_zero S u s hk]

/-- Square-integrability predicate for control inputs `u ∈ L²([0, ∞), ℝᵐ)`. -/
def IsL2Input {m : Type*} [Fintype m] (u : ℝ → m → ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Set.Ici 0)) ∧
    IntegrableOn (fun s ↦ vecNormSq (u s)) (Set.Ici 0)

theorem isL2Input_def {m : Type*} [Fintype m] (u : ℝ → m → ℝ) :
    IsL2Input u =
      (AEStronglyMeasurable u (volume.restrict (Set.Ici 0)) ∧
        IntegrableOn (fun s ↦ vecNormSq (u s)) (Set.Ici 0)) := rfl

@[simp, grind =]
theorem isL2Input_iff {m : Type*} [Fintype m] (u : ℝ → m → ℝ) :
    IsL2Input u ↔
      AEStronglyMeasurable u (volume.restrict (Set.Ici 0)) ∧
        IntegrableOn (fun s ↦ vecNormSq (u s)) (Set.Ici 0) := Iff.rfl

theorem IsL2Input.aestronglyMeasurable {m : Type*} [Fintype m] {u : ℝ → m → ℝ}
    (hu : IsL2Input u) : AEStronglyMeasurable u (volume.restrict (Set.Ici 0)) := hu.1

theorem IsL2Input.integrableOn_vecNormSq {m : Type*} [Fintype m] {u : ℝ → m → ℝ}
    (hu : IsL2Input u) : IntegrableOn (fun s ↦ vecNormSq (u s)) (Set.Ici 0) := hu.2

theorem isL2Input_zeroInactiveInput {n m p : Type*} [Fintype m]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} (hu : IsL2Input u) :
    IsL2Input (zeroInactiveInput S u) := by
  classical
  let proj : (m → ℝ) →L[ℝ] (m → ℝ) :=
    ContinuousLinearMap.pi fun k ↦
      if S.N k = 0 then 0 else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k
  have hproj_eq : zeroInactiveInput S u = fun s ↦ proj (u s) := by
    ext s k
    by_cases hk : S.N k = 0
    · simp [proj, hk]
    · simp [proj, hk]
  have hmeas : AEStronglyMeasurable (zeroInactiveInput S u) (volume.restrict (Set.Ici 0)) := by
    rw [hproj_eq]; exact proj.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hcont_sq : Continuous fun v : m → ℝ ↦ vecNormSq v := by
    simp only [vecNormSq_def]; fun_prop
  refine ⟨hmeas, hu.integrableOn_vecNormSq.mono' (hcont_sq.comp_aestronglyMeasurable hmeas) ?_⟩
  filter_upwards with s
  rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
  exact vecNormSq_zeroInactiveInput_le S u s

theorem IsL2Input.integrableOn_vecNormSq_Icc {m : Type*} [Fintype m] {u : ℝ → m → ℝ}
    (hu : IsL2Input u) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun s ↦ vecNormSq (u s)) (Icc a b) :=
  hu.integrableOn_vecNormSq.mono_set fun _ hx ↦ ha.trans hx.1

theorem IsL2Input.integrableOn_Icc {m : Type*} [Fintype m] {u : ℝ → m → ℝ}
    (hu : IsL2Input u) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn u (Icc a b) := by
  have hsub : Icc a b ⊆ Ici (0 : ℝ) := fun _ hx ↦ ha.trans hx.1
  have hmeas := hu.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hdom : IntegrableOn (fun s ↦ (1 : ℝ) + vecNormSq (u s)) (Icc a b) :=
    continuousOn_const.integrableOn_Icc.add (hu.integrableOn_vecNormSq_Icc ha)
  refine hdom.mono' hmeas ?_
  filter_upwards with s
  rw [pi_norm_le_iff_of_nonneg (add_nonneg zero_le_one (vecNormSq_nonneg _))]
  intro k
  have hk_sq : (u s k) ^ 2 ≤ vecNormSq (u s) :=
    Finset.single_le_sum (f := fun j ↦ (u s j) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have habs : ‖u s k‖ ≤ 1 + (u s k) ^ 2 := by
    rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|u s k| - 1 / 2), sq_abs (u s k)]
  exact habs.trans (add_le_add le_rfl hk_sq)

/-- Squared $L^2([0, \infty), \mathbb{R}^m)$ norm `‖u‖_{L²}² = ∫ s in [0, ∞), ‖u s‖₂²`. -/
def l2InputNormSq {m : Type*} [Fintype m] (u : ℝ → m → ℝ) : ℝ :=
  ∫ s in Set.Ici (0 : ℝ), vecNormSq (u s)

theorem l2InputNormSq_def {m : Type*} [Fintype m] (u : ℝ → m → ℝ) :
    l2InputNormSq u = ∫ s in Set.Ici (0 : ℝ), vecNormSq (u s) := rfl

theorem l2InputNormSq_nonneg {m : Type*} [Fintype m] (u : ℝ → m → ℝ) :
    0 ≤ l2InputNormSq u :=
  setIntegral_nonneg measurableSet_Ici fun s _ ↦ vecNormSq_nonneg (u s)

theorem intervalIntegral_vecNormSq_le_l2InputNormSq {m : Type*} [Fintype m] {u : ℝ → m → ℝ}
    (hu : IsL2Input u) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, vecNormSq (u s) ≤ l2InputNormSq u := by
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc, l2InputNormSq_def]
  exact setIntegral_mono_set hu.integrableOn_vecNormSq
    (Eventually.of_forall fun s ↦ vecNormSq_nonneg (u s))
    (ae_of_all _ fun _ hs ↦ hs.1)

theorem l2InputNormSq_zeroInactiveInput_le {n m p : Type*} [Fintype m]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} (hu : IsL2Input u) :
    l2InputNormSq (zeroInactiveInput S u) ≤ l2InputNormSq u := by
  rw [l2InputNormSq_def, l2InputNormSq_def]
  exact setIntegral_mono_on (isL2Input_zeroInactiveInput S hu).integrableOn_vecNormSq
    hu.integrableOn_vecNormSq measurableSet_Ici fun s _ ↦ vecNormSq_zeroInactiveInput_le S u s

/-- Squared $L^2$ norm of `u ⊗ u`, defined as `(‖u‖_{L²}²)²`. -/
def l2TensorNormSq {m : Type*} [Fintype m] (u : ℝ → m → ℝ) : ℝ := l2InputNormSq u ^ 2

theorem l2TensorNormSq_def {m : Type*} [Fintype m] (u : ℝ → m → ℝ) :
    l2TensorNormSq u = l2InputNormSq u ^ 2 := rfl

theorem l2TensorNormSq_nonneg {m : Type*} [Fintype m] (u : ℝ → m → ℝ) :
    0 ≤ l2TensorNormSq u := sq_nonneg _

theorem l2TensorNormSq_eq_setIntegral_iterated {m : Type*} [Fintype m] (u : ℝ → m → ℝ) :
    l2TensorNormSq u =
      ∫ s₁ in Set.Ici (0 : ℝ), ∫ s₂ in Set.Ici (0 : ℝ),
        vecNormSq (vecKron (u s₁) (u s₂)) := by
  simp_rw [vecNormSq_vecKron, integral_const_mul, integral_mul_const, ← l2InputNormSq_def,
    l2TensorNormSq_def, sq]

theorem l2TensorNormSq_eq_setIntegral_prod {m : Type*} [Fintype m] (u : ℝ → m → ℝ) :
    l2TensorNormSq u =
      ∫ p in (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)),
        vecNormSq (vecKron (u p.1) (u p.2)) := by
  simp_rw [vecNormSq_vecKron]
  rw [Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (fun s ↦ vecNormSq (u s)) (fun s ↦ vecNormSq (u s)),
    ← l2InputNormSq_def, l2TensorNormSq_def, sq]

/-- Measure-theoretic Cauchy–Schwarz inequality for nonnegative square-integrable functions. -/
theorem integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    Integrable (fun x ↦ f x * g x) μ ∧
      ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hint : Integrable (fun x ↦ f x * g x) μ := by
    refine (hf2.add hg2).mono' (hf_m.mul hg_m) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn x) (hg_nn x))]
    change f x * g x ≤ f x ^ 2 + g x ^ 2
    nlinarith [sq_nonneg (f x - g x), mul_nonneg (hf_nn x) (hg_nn x)]
  refine ⟨hint, ?_⟩
  set A : ℝ := ∫ x, f x ^ 2 ∂μ
  set B : ℝ := ∫ x, g x ^ 2 ∂μ
  set C : ℝ := ∫ x, f x * g x ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (f x)
  have hB_nn : 0 ≤ B := integral_nonneg fun x ↦ sq_nonneg (g x)
  rcases hB_nn.eq_or_lt with hB0 | hB_pos
  · have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x ↦ sq_nonneg (g x)) hg2).mp hB0.symm
    have hfg0 : (fun x ↦ f x * g x) =ᵐ[μ] 0 := by
      filter_upwards [hae] with x hx; simp [sq_eq_zero_iff.mp hx]
    rw [show C = ∫ x, f x * g x ∂μ from rfl, integral_congr_ae hfg0]; simp [← hB0]
  have hquad : 0 ≤ ∫ x, (f x - (C / B) * g x) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have hexp : ∫ x, (f x - (C / B) * g x) ^ 2 ∂μ = A - C ^ 2 / B := by
    have h1 : (fun x ↦ (f x - (C / B) * g x) ^ 2) =
        fun x ↦ (f x ^ 2 - (2 * (C / B)) * (f x * g x)) + (C / B) ^ 2 * g x ^ 2 := by
      ext x; ring
    have h12 : Integrable (fun x ↦ f x ^ 2 - (2 * (C / B)) * (f x * g x)) μ :=
      hf2.sub (hint.const_mul _)
    rw [h1, integral_add h12 (hg2.const_mul _), integral_sub hf2 (hint.const_mul _),
      integral_const_mul, integral_const_mul]
    change A - 2 * (C / B) * C + (C / B) ^ 2 * B = A - C ^ 2 / B
    field_simp; ring
  have hsq_le : C ^ 2 ≤ A * B := by
    rw [hexp] at hquad
    exact (div_le_iff₀ hB_pos).mp (sub_nonneg.mp hquad)
  rw [← Real.sqrt_mul hA_nn]
  exact Real.le_sqrt_of_sq_le hsq_le

theorem intervalIntegral_mul_le_sqrt_mul_sqrt {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_m : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hg_m : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) (Icc a b))
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) (Icc a b)) :
    IntervalIntegrable (fun x ↦ f x * g x) volume a b ∧
      ∫ x in a..b, f x * g x ≤
        Real.sqrt (∫ x in a..b, f x ^ 2) * Real.sqrt (∫ x in a..b, g x ^ 2) := by
  have hcs := integral_mul_le_sqrt_mul_sqrt (μ := volume.restrict (Icc a b))
    hf_nn hg_nn hf_m hg_m hf2 hg2
  rw [← IntegrableOn, integrableOn_Icc_iff_integrableOn_Ioc,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hcs
  refine ⟨hcs.1, ?_⟩
  simpa only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] using hcs.2

theorem sqrt_vecNormSq_add_le {a : Type*} [Fintype a] (v w : a → ℝ) :
    Real.sqrt (vecNormSq (v + w)) ≤ Real.sqrt (vecNormSq v) + Real.sqrt (vecNormSq w) := by
  let e : EuclideanSpace ℝ a := (EuclideanSpace.equiv a ℝ).symm v
  let f : EuclideanSpace ℝ a := (EuclideanSpace.equiv a ℝ).symm w
  have hn : ∀ u : a → ℝ, ‖(EuclideanSpace.equiv a ℝ).symm u‖ = Real.sqrt (vecNormSq u) := fun u ↦ by
    rw [EuclideanSpace.norm_eq]; simp [vecNormSq_def]
  simpa only [← hn, map_add] using norm_add_le e f

theorem sqrt_vecNormSq_integral_le {α a : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype a] {f : α → a → ℝ} (hf : Integrable f μ) :
    Real.sqrt (vecNormSq (∫ x, f x ∂μ)) ≤ ∫ x, Real.sqrt (vecNormSq (f x)) ∂μ := by
  let L : (a → ℝ) →L[ℝ] EuclideanSpace ℝ a := (EuclideanSpace.equiv a ℝ).symm.toContinuousLinearMap
  have hcomm : L (∫ x, f x ∂μ) = ∫ x, L (f x) ∂μ := (L.integral_comp_comm hf).symm
  have hn : ∀ u : a → ℝ, ‖L u‖ = Real.sqrt (vecNormSq u) := fun u ↦ by
    rw [EuclideanSpace.norm_eq]; simp [L, vecNormSq_def]
  simpa only [← hn, hcomm] using norm_integral_le_integral_norm (fun x ↦ L (f x))

theorem sqrt_vecNormSq_intervalIntegral_le {a : Type*} [Fintype a] {f : ℝ → a → ℝ}
    {s t : ℝ} (hst : s ≤ t) (hf : IntervalIntegrable f volume s t) :
    Real.sqrt (vecNormSq (∫ r in s..t, f r)) ≤ ∫ r in s..t, Real.sqrt (vecNormSq (f r)) := by
  rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
  exact sqrt_vecNormSq_integral_le ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hf)

end L2Inputs

/-! ### 2. Matrix Positive-Semidefiniteness, Trace Monotonicity, and Integrals -/

section MatrixPosSemidefHelpers

theorem posSemidef_trace_mul_nonneg {n : Type*} [Fintype n]
    {X Y : Matrix n n ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (X * Y).trace := by
  classical
  let U : Matrix n n ℝ := (hX.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  let d : n → ℝ := fun i ↦ Real.sqrt (hX.isHermitian.eigenvalues i)
  let V : Matrix n n ℝ := U * Matrix.diagonal d
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hX.isHermitian.eigenvalues) =
      Matrix.diagonal d * Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
        Matrix.mul_diagonal]
      exact (Real.mul_self_sqrt (hX.eigenvalues_nonneg i)).symm
    · simp [Matrix.diagonal_apply_ne, hij]
  have hXeq : X = V * Vᵀ := by
    rw [hX.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply, hdiag, Matrix.mul_assoc]
    have hstar : (star hX.isHermitian.eigenvectorUnitary : Matrix n n ℝ) = Uᵀ := rfl
    rw [hstar]; dsimp only [V, U]
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [hXeq, Matrix.mul_assoc, Matrix.trace_mul_comm V (Vᵀ * Y)]
  have hpsd : (Vᵀ * Y * V).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hY.conjTranspose_mul_mul_same V
  simpa [Matrix.mul_assoc] using hpsd.trace_nonneg

theorem trace_mul_symm_mul_symm_le {n : Type*} [Fintype n]
    {P₁ P₂ Q₁ Q₂ M : Matrix n n ℝ}
    (hP₁ : (P₁ - Q₁).PosSemidef) (hP₂ : (P₂ - Q₂).PosSemidef)
    (hQ₁ : Q₁.PosSemidef) (hP₂₀ : P₂.PosSemidef) (hM : M.IsSymm) :
    (Q₂ * M * Q₁ * M).trace ≤ (P₂ * M * P₁ * M).trace := by
  have hdiff : (P₂ * M * P₁ * M).trace - (Q₂ * M * Q₁ * M).trace =
      (P₂ * (M * (P₁ - Q₁) * M)).trace + ((P₂ - Q₂) * (M * Q₁ * M)).trace := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]; ring
  have h1 : (M * (P₁ - Q₁) * M).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hM.eq] using
      hP₁.mul_mul_conjTranspose_same M
  have h2 : (M * Q₁ * M).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hM.eq] using
      hQ₁.mul_mul_conjTranspose_same M
  linarith [posSemidef_trace_mul_nonneg hP₂₀ h1, posSemidef_trace_mul_nonneg hP₂ h2]

theorem trace_mul_symm_mul_symm_nonneg {n : Type*} [Fintype n]
    {P M : Matrix n n ℝ} (hP : P.PosSemidef) (hM : M.IsSymm) :
    0 ≤ (P * M * P * M).trace := by
  simpa using trace_mul_symm_mul_symm_le (P₁ := P) (P₂ := P) (Q₁ := 0) (Q₂ := 0)
    (by simpa using hP) (by simpa using hP) Matrix.PosSemidef.zero hP hM

section L2OpHelpers
open scoped Matrix.Norms.L2Operator

theorem posSemidef_intervalIntegral {n : Type*} [Fintype n] [DecidableEq n]
    {f : ℝ → Matrix n n ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_int : IntervalIntegrable f volume a b)
    (hf_psd : ∀ s ∈ Icc a b, (f s).PosSemidef) :
    (∫ s in a..b, f s).PosSemidef := by
  let tCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hsymm : (∫ s in a..b, f s)ᵀ = ∫ s in a..b, f s := by
    have hc := tCLM.intervalIntegral_comp_comm hf_int
    change tCLM (∫ s in a..b, f s) = _
    rw [← hc]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [uIoc_of_le hab] at hs
    have hRs := (hf_psd s (Ioc_subset_Icc_self hs)).isHermitian.eq
    simpa [tCLM, Matrix.conjTranspose_eq_transpose_of_trivial] using hRs
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsymm,
    fun v ↦ ?_⟩
  rw [star_trivial]
  let qform : Matrix n n ℝ →L[ℝ] ℝ :=
    ({ toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v)
       map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
       map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] } :
      Matrix n n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
  change 0 ≤ qform (∫ s in a..b, f s)
  rw [← qform.intervalIntegral_comp_comm hf_int]
  refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  simpa [qform] using (hf_psd s hs).dotProduct_mulVec_nonneg v

private lemma isBoundedBilinearMap_matrix_mulVec {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq b] :
    IsBoundedBilinearMap ℝ (fun p : Matrix a b ℝ × (b → ℝ) ↦ p.1 *ᵥ p.2) :=
  { add_left := Matrix.add_mulVec
    smul_left := Matrix.smul_mulVec
    add_right := Matrix.mulVec_add
    smul_right := fun r x y ↦ Matrix.mulVec_smul x r y
    bound := ⟨Real.sqrt (Fintype.card b : ℝ) + 1, by positivity, fun x y ↦ by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have h1 : ‖(x *ᵥ y) i‖ ≤ ‖WithLp.toLp 2 (x *ᵥ y)‖ :=
        PiLp.norm_apply_le (WithLp.toLp 2 (x *ᵥ y)) i
      have h2 : ‖WithLp.toLp 2 (x *ᵥ y)‖ ≤ ‖x‖ * ‖WithLp.toLp 2 y‖ :=
        Matrix.l2_opNorm_mulVec x (WithLp.toLp 2 y)
      have h3 : ‖WithLp.toLp 2 y‖ ≤ Real.sqrt (Fintype.card b : ℝ) * ‖y‖ := by
        rw [PiLp.norm_eq_of_L2]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        calc ∑ k : b, ‖y k‖ ^ 2 ≤ ∑ _k : b, ‖y‖ ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y k) 2
          _ = (Fintype.card b : ℝ) * ‖y‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = (Real.sqrt (Fintype.card b : ℝ) * ‖y‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ‖(x *ᵥ y) i‖ ≤ ‖x‖ * (Real.sqrt (Fintype.card b : ℝ) * ‖y‖) :=
            h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)))
        _ = Real.sqrt (Fintype.card b : ℝ) * ‖x‖ * ‖y‖ := by ring
        _ ≤ (Real.sqrt (Fintype.card b : ℝ) + 1) * ‖x‖ * ‖y‖ := by
            have h0 : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
            nlinarith⟩ }

private lemma hasDerivAt_matrix_mulVec {a b : Type*} [Finite a] [Fintype b]
    {f : ℝ → Matrix a b ℝ} {f' : Matrix a b ℝ}
    {v : ℝ → b → ℝ} {v' : b → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ f s *ᵥ v s) (f' *ᵥ v t + f t *ᵥ v') t := by
  have := Fintype.ofFinite a
  classical
  have hcomp := ((isBoundedBilinearMap_matrix_mulVec.hasFDerivAt (f t, v t)).comp t
    (hf.prodMk hv)).hasDerivAt
  refine hcomp.congr_deriv ?_
  simp [add_comm]

private lemma integrableOn_smul_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ → ℝ} {Z : ℝ → E} {a b : ℝ}
    (hc : IntegrableOn c (Icc a b)) (hZ : ContinuousOn Z (Icc a b)) :
    IntegrableOn (fun s ↦ c s • Z s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hZ
  refine (hc.norm.mul_const (max M 0)).mono'
    (hc.aestronglyMeasurable.smul (hZ.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma integrableOn_mul_continuousOn_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {L G : ℝ → Matrix n n ℝ} {s₁ s₂ : ℝ}
    (hL : ContinuousOn L (Icc s₁ s₂)) (hG : IntegrableOn G (Icc s₁ s₂)) :
    IntegrableOn (fun r ↦ L r * G r) (Icc s₁ s₂) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  refine (hG.norm.const_mul (max M 0)).mono'
    ((hL.aestronglyMeasurable measurableSet_Icc).mul hG.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact (norm_mul_le (L r) (G r)).trans
    (mul_le_mul_of_nonneg_right ((hM r hr).trans (le_max_left M 0)) (norm_nonneg _))

private lemma integrableOn_continuousOn_mul_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {G R : ℝ → Matrix n n ℝ} {s₁ s₂ : ℝ}
    (hG : IntegrableOn G (Icc s₁ s₂)) (hR : ContinuousOn R (Icc s₁ s₂)) :
    IntegrableOn (fun r ↦ G r * R r) (Icc s₁ s₂) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hR
  refine (hG.norm.mul_const (max M 0)).mono'
    (hG.aestronglyMeasurable.mul (hR.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact (norm_mul_le (G r) (R r)).trans
    (mul_le_mul_of_nonneg_left ((hM r hr).trans (le_max_left M 0)) (norm_nonneg _))

end L2OpHelpers

end MatrixPosSemidefHelpers

/-! ### 3. BQO State Trajectory, Quadratic Output, Fundamental Solution, and Duhamel Formula -/

section StateAndFundamental

/-- Time-dependent drift matrix `A_u(s) = A + ∑ k, u_k(s) N_k` for the bilinear state ODE. -/
def bqoDriftMat {n m p : Type*} [Fintype m] (S : BqoRealization n m p)
    (u : ℝ → m → ℝ) (s : ℝ) : Matrix n n ℝ :=
  S.A + ∑ k : m, u s k • S.N k

theorem bqoDriftMat_def {n m p : Type*} [Fintype m] (S : BqoRealization n m p)
    (u : ℝ → m → ℝ) (s : ℝ) :
    bqoDriftMat S u s = S.A + ∑ k : m, u s k • S.N k := rfl

theorem bqoDriftMat_zeroInactiveInput {n m p : Type*} [Fintype m] (S : BqoRealization n m p)
    (u : ℝ → m → ℝ) (s : ℝ) :
    bqoDriftMat S (zeroInactiveInput S u) s = bqoDriftMat S u s := by
  simp only [bqoDriftMat_def]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ (zeroInactiveInput_smul_N S u s k).symm

theorem isCaratheodoryLipschitzOn_bqoState {n m p : Type*} [Fintype n] [Fintype m]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hu : IntegrableOn u (Icc a b)) :
    ∃ k : ℝ → ℝ, ODE.IsCaratheodoryLipschitzOn
      (fun s (x : n → ℝ) ↦ bqoDriftMat S u s *ᵥ x + S.B *ᵥ u s) a b k := by
  let A₀ : (n → ℝ) →L[ℝ] (n → ℝ) := (Matrix.mulVecLin S.A).toContinuousLinearMap
  let L_N : (m → ℝ) →L[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) :=
    (∑ k : m, (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k).smulRight
      (Matrix.mulVecLin (S.N k)).toContinuousLinearMap).toContinuousLinearMap
  let Aop : ℝ → (n → ℝ) →L[ℝ] (n → ℝ) := fun s ↦ A₀ + L_N (u s)
  let bop : (m → ℝ) →L[ℝ] (n → ℝ) := (Matrix.mulVecLin S.B).toContinuousLinearMap
  have hA_int : IntegrableOn Aop (Icc a b) :=
    continuousOn_const.integrableOn_Icc.add (L_N.integrableOn_comp hu)
  have hlin := ODE.isCaratheodoryLipschitzOn_linear hab hA_int.aestronglyMeasurable hA_int.norm
    (bop.integrableOn_comp hu)
  refine ⟨fun s ↦ ‖Aop s‖, ?_⟩
  have heq : (fun s (x : n → ℝ) ↦ Aop s x + bop (u s)) =
      fun s (x : n → ℝ) ↦ bqoDriftMat S u s *ᵥ x + S.B *ᵥ u s := by
    ext s x i
    simp [Aop, A₀, L_N, bop, bqoDriftMat_def, Matrix.add_mulVec, Matrix.sum_mulVec,
      Matrix.smul_mulVec]
  rwa [← heq]

/-- Carathéodory state trajectory `x(t)` of a BQO realization `S` with `x(0) = 0`. -/
def bqoState {n m p : Type*} [Fintype n] [Fintype m]
    (S : BqoRealization n m p) (u : ℝ → m → ℝ) (t : ℝ) : n → ℝ :=
  @dite _ (0 ≤ t ∧ IntegrableOn u (Icc 0 t)) (Classical.propDecidable _)
    (fun h ↦ (isCaratheodoryLipschitzOn_bqoState S h.1 h.2).choose_spec.forwardSol 0 t)
    (fun _ ↦ 0)

@[simp, grind =]
theorem bqoState_zero {n m p : Type*} [Fintype n] [Fintype m]
    (S : BqoRealization n m p) (u : ℝ → m → ℝ) : bqoState S u 0 = 0 := by
  classical
  simp only [bqoState]
  split_ifs with h
  · exact (isCaratheodoryLipschitzOn_bqoState S h.1 h.2).choose_spec.forwardSol_initial 0
  · rfl

theorem bqoState_eq_integral {n m p : Type*} [Fintype n] [Fintype m]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntegrableOn u (Icc 0 T)) :
    ContinuousOn (bqoState S u) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, bqoState S u t =
        ∫ s in (0 : ℝ)..t, (bqoDriftMat S u s *ᵥ bqoState S u s + S.B *ᵥ u s) := by
  classical
  obtain ⟨k, hf⟩ := isCaratheodoryLipschitzOn_bqoState S hT hu
  let x := hf.forwardSol 0
  have heq : ∀ t ∈ Icc 0 T, bqoState S u t = x t := fun t ht ↦ by
    have hcond : 0 ≤ t ∧ IntegrableOn u (Icc 0 t) :=
      ⟨ht.1, hu.mono_set (Icc_subset_Icc_right ht.2)⟩
    dsimp only [bqoState]
    rw [dite_eq_left hcond]
    have hf_t := (isCaratheodoryLipschitzOn_bqoState S hcond.1 hcond.2).choose_spec
    exact (hf_t.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((hf.continuousOn_forwardSol 0).mono (Icc_subset_Icc_right ht.2))
      (fun r hr ↦ hf.forwardSol_eq_add_intervalIntegral 0 r ⟨hr.1, hr.2.trans ht.2⟩)
      ⟨ht.1, le_rfl⟩).symm
  refine ⟨(hf.continuousOn_forwardSol 0).congr heq, fun t ht ↦ ?_⟩
  rw [heq t ht]
  dsimp only [x]
  rw [hf.forwardSol_eq_add_intervalIntegral 0 t ht, zero_add]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  rw [heq s ⟨hs.1, hs.2.trans ht.2⟩]

theorem eqOn_bqoState_of_eq_integral {n m p : Type*} [Fintype n] [Fintype m]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntegrableOn u (Icc 0 T)) {x : ℝ → n → ℝ} (hx : ContinuousOn x (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, x t = ∫ s in (0 : ℝ)..t, (bqoDriftMat S u s *ᵥ x s + S.B *ᵥ u s)) :
    EqOn x (bqoState S u) (Icc 0 T) := by
  obtain ⟨k, hf⟩ := isCaratheodoryLipschitzOn_bqoState S hT hu
  have ⟨hcont, hbqo⟩ := bqoState_eq_integral S hT hu
  intro t ht
  exact (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hx
    (fun r hr ↦ by rw [zero_add]; exact hsol r hr) ht).trans
    (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hcont
      (fun r hr ↦ by rw [zero_add]; exact hbqo r hr) ht).symm

theorem bqoState_eq_integral_of_isL2Input {n m p : Type*} [Fintype n] [Fintype m]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} (hu : IsL2Input u) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (bqoState S u) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, bqoState S u t =
        ∫ s in (0 : ℝ)..t, (bqoDriftMat S u s *ᵥ bqoState S u s + S.B *ᵥ u s) :=
  bqoState_eq_integral S hT (hu.integrableOn_Icc le_rfl)

/-- Quadratic output `y(t) = C x(t) + [x(t)ᵀ M_1 x(t), …, x(t)ᵀ M_p x(t)]ᵀ` of `S`. -/
def bqoOutput {n m p : Type*} [Fintype n] [Fintype m]
    (S : BqoRealization n m p) (u : ℝ → m → ℝ) (t : ℝ) : p → ℝ :=
  S.C *ᵥ bqoState S u t + fun j : p ↦ bqoState S u t ⬝ᵥ S.M j *ᵥ bqoState S u t

theorem bqoOutput_def {n m p : Type*} [Fintype n] [Fintype m]
    (S : BqoRealization n m p) (u : ℝ → m → ℝ) (t : ℝ) :
    bqoOutput S u t =
      S.C *ᵥ bqoState S u t + fun j : p ↦ bqoState S u t ⬝ᵥ S.M j *ᵥ bqoState S u t := rfl

@[simp, grind =]
theorem bqoOutput_zero {n m p : Type*} [Fintype n] [Fintype m]
    (S : BqoRealization n m p) (u : ℝ → m → ℝ) : bqoOutput S u 0 = 0 := by
  ext j; simp [bqoOutput_def]

theorem bqoOutput_eq_add_Mfrak {n m p : Type*} [Fintype n] [Fintype m]
    (S : BqoRealization n m p) (u : ℝ → m → ℝ) (t : ℝ) :
    bqoOutput S u t =
      S.C *ᵥ bqoState S u t +
        S.Mfrak *ᵥ (fun ab : n × n ↦ bqoState S u t ab.2 * bqoState S u t ab.1) := by
  rw [bqoOutput_def]; congr 1; ext j
  simp only [Matrix.mulVec, dotProduct, BqoRealization.Mfrak_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

theorem bqoOutput_eq_add_Mfrak_kronecker_of_isSymm {n m p : Type*} [Fintype n] [Fintype m]
    (S : BqoRealization n m p) (hM : ∀ j, (S.M j).IsSymm) (u : ℝ → m → ℝ) (t : ℝ) :
    let xcol : Matrix n (Fin 1) ℝ := Matrix.of fun i _ ↦ bqoState S u t i
    bqoOutput S u t =
      S.C *ᵥ bqoState S u t + S.Mfrak *ᵥ (fun ab : n × n ↦ (xcol ⊗ₖ xcol) ab (0, 0)) := by
  intro xcol; rw [bqoOutput_eq_add_Mfrak]; congr 1; ext j
  simp only [Matrix.mulVec, dotProduct, BqoRealization.Mfrak_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, xcol, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [(hM j).apply b a]

theorem bqoState_err {n m p r : Type*} [Fintype n] [Fintype m] [Fintype r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    {u : ℝ → m → ℝ} {t : ℝ} (ht : 0 ≤ t) (hu : IntegrableOn u (Icc 0 t)) :
    bqoState (S.err Shat) u t = Sum.elim (bqoState S u t) (bqoState Shat u t) := by
  have ⟨hc1, hs1⟩ := bqoState_eq_integral S ht hu
  have ⟨hc2, hs2⟩ := bqoState_eq_integral Shat ht hu
  let xsum : ℝ → (n ⊕ r) → ℝ := fun τ ↦ Sum.elim (bqoState S u τ) (bqoState Shat u τ)
  let elimL : (n → ℝ) →L[ℝ] (n ⊕ r → ℝ) :=
    ({ toFun := fun v ↦ Sum.elim v 0
       map_add' := fun _ _ ↦ by ext i; cases i <;> simp
       map_smul' := fun _ _ ↦ by ext i; cases i <;> simp } :
      (n → ℝ) →ₗ[ℝ] (n ⊕ r → ℝ)).toContinuousLinearMap
  let elimR : (r → ℝ) →L[ℝ] (n ⊕ r → ℝ) :=
    ({ toFun := fun w ↦ Sum.elim 0 w
       map_add' := fun _ _ ↦ by ext i; cases i <;> simp
       map_smul' := fun _ _ ↦ by ext i; cases i <;> simp } :
      (r → ℝ) →ₗ[ℝ] (n ⊕ r → ℝ)).toContinuousLinearMap
  have hxsum_eq : xsum = fun τ ↦ elimL (bqoState S u τ) + elimR (bqoState Shat u τ) := by
    ext τ i; cases i <;> simp [xsum, elimL, elimR]
  have hx_cont : ContinuousOn xsum (Icc 0 t) := by
    rw [hxsum_eq]
    exact (elimL.continuous.comp_continuousOn hc1).add (elimR.continuous.comp_continuousOn hc2)
  have hint1 : ∀ τ ∈ Icc 0 t,
      IntervalIntegrable (fun s ↦ bqoDriftMat S u s *ᵥ bqoState S u s + S.B *ᵥ u s)
        volume 0 τ := fun τ hτ ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
      ((isCaratheodoryLipschitzOn_bqoState S ht hu).choose_spec.integrableOn_comp hc1
        |>.mono_set (Icc_subset_Icc_right hτ.2))
  have hint2 : ∀ τ ∈ Icc 0 t,
      IntervalIntegrable (fun s ↦ bqoDriftMat Shat u s *ᵥ bqoState Shat u s + Shat.B *ᵥ u s)
        volume 0 τ := fun τ hτ ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
      ((isCaratheodoryLipschitzOn_bqoState Shat ht hu).choose_spec.integrableOn_comp hc2
        |>.mono_set (Icc_subset_Icc_right hτ.2))
  have hsol : ∀ τ ∈ Icc 0 t, xsum τ =
      ∫ s in (0 : ℝ)..τ, (bqoDriftMat (S.err Shat) u s *ᵥ xsum s + (S.err Shat).B *ᵥ u s) := by
    intro τ hτ
    have hiL : IntervalIntegrable (fun s ↦ elimL (bqoDriftMat S u s *ᵥ bqoState S u s + S.B *ᵥ u s))
        volume 0 τ := ⟨elimL.integrable_comp (hint1 τ hτ).1, elimL.integrable_comp (hint1 τ hτ).2⟩
    have hiR : IntervalIntegrable
        (fun s ↦ elimR (bqoDriftMat Shat u s *ᵥ bqoState Shat u s + Shat.B *ᵥ u s))
        volume 0 τ := ⟨elimR.integrable_comp (hint2 τ hτ).1, elimR.integrable_comp (hint2 τ hτ).2⟩
    have hsum : xsum τ = elimL (bqoState S u τ) + elimR (bqoState Shat u τ) := by
      ext i; cases i <;> simp [xsum, elimL, elimR]
    rw [hsum, hs1 τ hτ, hs2 τ hτ, (elimL.intervalIntegral_comp_comm (hint1 τ hτ)).symm,
      (elimR.intervalIntegral_comp_comm (hint2 τ hτ)).symm, ← intervalIntegral.integral_add hiL hiR]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ext i; cases i with
    | inl i₁ =>
      simp only [Pi.add_apply, elimL, elimR, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.zero_apply, add_zero, bqoDriftMat_def,
        BqoRealization.err_A, BqoRealization.err_N, BqoRealization.err_B, Matrix.add_mulVec,
        Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, stackRows_apply_inl, xsum]
      simp [Finset.sum_apply, Matrix.mulVec, dotProduct]
    | inr i₂ =>
      simp only [Pi.add_apply, elimL, elimR, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Pi.zero_apply, zero_add, bqoDriftMat_def,
        BqoRealization.err_A, BqoRealization.err_N, BqoRealization.err_B, Matrix.add_mulVec,
        Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, stackRows_apply_inr, xsum]
      simp [Finset.sum_apply, Matrix.mulVec, dotProduct]
  exact (eqOn_bqoState_of_eq_integral (S.err Shat) ht hu hx_cont hsol ⟨ht, le_rfl⟩).symm

theorem bqoOutput_err {n m p r : Type*} [Fintype n] [Fintype m] [Fintype r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    {u : ℝ → m → ℝ} {t : ℝ} (ht : 0 ≤ t) (hu : IntegrableOn u (Icc 0 t)) :
    bqoOutput (S.err Shat) u t = bqoOutput S u t - bqoOutput Shat u t := by
  rw [bqoOutput_def, bqoState_err S Shat ht hu, bqoOutput_def, bqoOutput_def]
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, BqoRealization.err_C, BqoRealization.err_M,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, concatCols_apply_inl, concatCols_apply_inr,
    Matrix.neg_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Sum.elim_inl, Sum.elim_inr, neg_mul]
  simp [Finset.sum_neg_distrib, sub_eq_add_neg]; abel

section FundMatAndDuhamel
open scoped Matrix.Norms.L2Operator

private lemma bqoDriftMat_integrableOn {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} {a b : ℝ} (hu : IntegrableOn u (Icc a b)) :
    IntegrableOn (bqoDriftMat S u) (Icc a b) := by
  let L : (m → ℝ) →L[ℝ] Matrix n n ℝ :=
    (∑ k : m, (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k).smulRight (S.N k)).toContinuousLinearMap
  have heq : bqoDriftMat S u = fun s ↦ S.A + L (u s) := by
    ext s i j; simp [bqoDriftMat_def, L, Matrix.sum_apply]
  rw [heq]
  exact continuousOn_const.integrableOn_Icc.add (L.integrableOn_comp hu)

theorem isCaratheodoryLipschitzOn_bqoFund {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hu : IntegrableOn u (Icc a b)) :
    ∃ k : ℝ → ℝ, ODE.IsCaratheodoryLipschitzOn
      (fun s (Φ : Matrix n n ℝ) ↦ bqoDriftMat S u s * Φ) a b k := by
  let mulOp := ContinuousLinearMap.mul ℝ (Matrix n n ℝ)
  have hdrift := bqoDriftMat_integrableOn S hu
  have hmeas :
      AEStronglyMeasurable (fun s ↦ mulOp (bqoDriftMat S u s)) (volume.restrict (Icc a b)) :=
    mulOp.continuous.comp_aestronglyMeasurable hdrift.aestronglyMeasurable
  have hint : IntegrableOn (fun s ↦ ‖mulOp (bqoDriftMat S u s)‖) (Icc a b) :=
    hdrift.norm.mono' hmeas.norm (ae_of_all _ fun s ↦ by
      rw [norm_norm]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun Φ ↦
        norm_mul_le (bqoDriftMat S u s) Φ)
  have hlin := ODE.isCaratheodoryLipschitzOn_linear (g := fun _ : ℝ ↦ (0 : Matrix n n ℝ))
    hab hmeas hint integrableOn_zero
  refine ⟨fun s ↦ ‖mulOp (bqoDriftMat S u s)‖, ?_⟩
  have heq : (fun s (Φ : Matrix n n ℝ) ↦ mulOp (bqoDriftMat S u s) Φ + 0) =
      fun s Φ ↦ bqoDriftMat S u s * Φ := by
    ext s Φ i j; simp [mulOp]
  rwa [← heq]

private lemma isCaratheodoryLipschitzOn_bqoFundInv {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (S : BqoRealization n m p) {u : ℝ → m → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hu : IntegrableOn u (Icc a b)) :
    ∃ k : ℝ → ℝ, ODE.IsCaratheodoryLipschitzOn
      (fun s (Ξ : Matrix n n ℝ) ↦ -(Ξ * bqoDriftMat S u s)) a b k := by
  let mulOp := -(ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).flip
  have hdrift := bqoDriftMat_integrableOn S hu
  have hmeas :
      AEStronglyMeasurable (fun s ↦ mulOp (bqoDriftMat S u s)) (volume.restrict (Icc a b)) :=
    mulOp.continuous.comp_aestronglyMeasurable hdrift.aestronglyMeasurable
  have hint : IntegrableOn (fun s ↦ ‖mulOp (bqoDriftMat S u s)‖) (Icc a b) :=
    hdrift.norm.mono' hmeas.norm (ae_of_all _ fun s ↦ by
      rw [norm_norm]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun Ξ ↦ by
        simp only [mulOp, neg_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.mul_apply', norm_neg, mul_comm]
        exact norm_mul_le Ξ (bqoDriftMat S u s))
  have hlin := ODE.isCaratheodoryLipschitzOn_linear (g := fun _ : ℝ ↦ (0 : Matrix n n ℝ))
    hab hmeas hint integrableOn_zero
  refine ⟨fun s ↦ ‖mulOp (bqoDriftMat S u s)‖, ?_⟩
  have heq : (fun s (Ξ : Matrix n n ℝ) ↦ mulOp (bqoDriftMat S u s) Ξ + 0) =
      fun s Ξ ↦ -(Ξ * bqoDriftMat S u s) := by
    ext s Ξ i j; simp [mulOp]
  rwa [← heq]

/-- Fundamental solution matrix `Φ_u(t, s)` of `S` solving
`Φ(t, s) = 1 + ∫ τ in s..t, bqoDriftMat S u τ * Φ(τ, s)` for `s ≤ t`. -/
def bqoFundMat {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) (u : ℝ → m → ℝ) (t s : ℝ) : Matrix n n ℝ :=
  @dite _ (s ≤ t ∧ IntegrableOn u (Icc s t)) (Classical.propDecidable _)
    (fun h ↦ (isCaratheodoryLipschitzOn_bqoFund S h.1 h.2).choose_spec.forwardSol 1 t)
    (fun _ ↦ 1)

@[simp, grind =]
theorem bqoFundMat_self {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) (u : ℝ → m → ℝ) (s : ℝ) :
    bqoFundMat S u s s = 1 := by
  classical
  simp only [bqoFundMat]
  split_ifs with h
  · exact (isCaratheodoryLipschitzOn_bqoFund S h.1 h.2).choose_spec.forwardSol_initial 1
  · rfl

theorem bqoFundMat_eq_integral {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} {s T : ℝ} (hsT : s ≤ T)
    (hu : IntegrableOn u (Icc s T)) :
    ContinuousOn (fun t ↦ bqoFundMat S u t s) (Icc s T) ∧
      ∀ t ∈ Icc s T, bqoFundMat S u t s =
        1 + ∫ τ in s..t, bqoDriftMat S u τ * bqoFundMat S u τ s := by
  classical
  obtain ⟨k, hf⟩ := isCaratheodoryLipschitzOn_bqoFund S hsT hu
  let Φ := hf.forwardSol 1
  have heq : ∀ t ∈ Icc s T, bqoFundMat S u t s = Φ t := fun t ht ↦ by
    have hcond : s ≤ t ∧ IntegrableOn u (Icc s t) :=
      ⟨ht.1, hu.mono_set (Icc_subset_Icc_right ht.2)⟩
    dsimp only [bqoFundMat]
    rw [dite_eq_left hcond]
    have hf_t := (isCaratheodoryLipschitzOn_bqoFund S hcond.1 hcond.2).choose_spec
    exact (hf_t.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((hf.continuousOn_forwardSol 1).mono (Icc_subset_Icc_right ht.2))
      (fun r hr ↦ hf.forwardSol_eq_add_intervalIntegral 1 r ⟨hr.1, hr.2.trans ht.2⟩)
      ⟨ht.1, le_rfl⟩).symm
  refine ⟨(hf.continuousOn_forwardSol 1).congr heq, fun t ht ↦ ?_⟩
  rw [heq t ht]
  dsimp only [Φ]
  rw [hf.forwardSol_eq_add_intervalIntegral 1 t ht]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht.1] at hτ
  rw [heq τ ⟨hτ.1, hτ.2.trans ht.2⟩]

theorem eqOn_bqoFundMat_of_eq_integral {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} {s T : ℝ} (hsT : s ≤ T)
    (hu : IntegrableOn u (Icc s T)) {Φ : ℝ → Matrix n n ℝ} (hΦ : ContinuousOn Φ (Icc s T))
    (hsol : ∀ t ∈ Icc s T, Φ t = 1 + ∫ τ in s..t, bqoDriftMat S u τ * Φ τ) :
    EqOn Φ (fun t ↦ bqoFundMat S u t s) (Icc s T) := by
  obtain ⟨k, hf⟩ := isCaratheodoryLipschitzOn_bqoFund S hsT hu
  have ⟨hcont, hbqo⟩ := bqoFundMat_eq_integral S hsT hu
  intro t ht
  exact (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hΦ hsol ht).trans
    (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hcont hbqo ht).symm

theorem bqoFundMat_zeroInactiveInput {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hu : IntegrableOn u (Icc s t)) (hu0 : IntegrableOn (zeroInactiveInput S u) (Icc s t)) :
    bqoFundMat S u t s = bqoFundMat S (zeroInactiveInput S u) t s := by
  have ⟨hcont, hsol⟩ := bqoFundMat_eq_integral S hst hu
  refine eqOn_bqoFundMat_of_eq_integral S hst hu0 hcont (fun τ hτ ↦ ?_) ⟨hst, le_rfl⟩
  rw [hsol τ hτ]; congr 1
  exact intervalIntegral.integral_congr fun r _ ↦ by rw [bqoDriftMat_zeroInactiveInput]

private lemma scalar_ac_of_integral {a b : ℝ} (hab : a ≤ b) {g g' : ℝ → ℝ}
    (hg'_int : IntegrableOn g' (Icc a b))
    (hg_eq : ∀ t ∈ Icc a b, g t = g a + ∫ r in a..t, g' r) :
    AbsolutelyContinuousOnInterval g a b :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := g) hab hg'_int).mpr hg_eq).1

private lemma scalar_ac_sum {ι : Type*} {a b : ℝ} (hab : a ≤ b) (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using scalar_ac_of_integral (g := fun _ ↦ (0 : ℝ)) (g' := 0) hab integrableOn_zero
      (fun _ _ ↦ by simp)
  | @insert x s hx ih =>
    have hsum := (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    convert hsum using 2 with t; simp [Finset.sum_insert hx]

private def evalMatCLM {n : Type*} [Fintype n] [DecidableEq n] (i j : n) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      rw [one_mul]
      change ‖M i j‖ ≤ ‖M‖
      let ej : n → ℝ := Pi.single (M := fun _ : n ↦ ℝ) j (1 : ℝ)
      have h1 : ‖(M *ᵥ ej) i‖ ≤ ‖WithLp.toLp 2 (M *ᵥ ej)‖ :=
        PiLp.norm_apply_le (WithLp.toLp 2 (M *ᵥ ej)) i
      have h2 : ‖WithLp.toLp 2 (M *ᵥ ej)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 ej‖ := by
        simpa using Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 ej)
      have h3 : ‖WithLp.toLp 2 ej‖ = 1 := by
        rw [PiLp.norm_eq_of_L2]
        simp [ej, Pi.single_apply]
      have hentry : (M *ᵥ ej) i = M i j := by
        simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hentry]
      calc ‖(M *ᵥ ej) i‖
          ≤ ‖M‖ * ‖WithLp.toLp 2 ej‖ := h1.trans h2
        _ = ‖M‖ := by rw [h3, mul_one])

private def evalVecCLM {n : Type*} [Fintype n] (i : n) : (n → ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun v ↦ v i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    (n → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma mat_ac_of_integral {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ} (hab : a ≤ b)
    {M D : ℝ → Matrix n n ℝ} (hD_int : IntegrableOn D (Icc a b))
    (hM_eq : ∀ t ∈ Icc a b, M t = M a + ∫ r in a..t, D r) (i j : n) :
    AbsolutelyContinuousOnInterval (fun r ↦ M r i j) a b :=
  scalar_ac_of_integral hab ((evalMatCLM i j).integrableOn_comp hD_int) fun t ht ↦ by
    have hi : IntervalIntegrable D volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hD_int.mono_set (Icc_subset_Icc_right ht.2))
    have hc := congrArg (evalMatCLM i j) (hM_eq t ht)
    rw [map_add, ← (evalMatCLM i j).intervalIntegral_comp_comm hi] at hc
    exact hc

private lemma bqoFundMat_inv_pair {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntegrableOn u (Icc 0 T)) :
    ∃ Ξ : ℝ → Matrix n n ℝ,
      ContinuousOn Ξ (Icc 0 T) ∧
      (∀ i j : n, AbsolutelyContinuousOnInterval (fun r ↦ Ξ r i j) 0 T) ∧
      (∀ s ∈ Icc 0 T, Ξ s * bqoFundMat S u s 0 = 1 ∧ bqoFundMat S u s 0 * Ξ s = 1) ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt Ξ (-(Ξ s * bqoDriftMat S u s)) s) := by
  obtain ⟨kInv, hfInv⟩ := isCaratheodoryLipschitzOn_bqoFundInv S hT hu
  obtain ⟨hΨ_cont, hΨ_eq⟩ := bqoFundMat_eq_integral S hT hu
  have hΨ_int : IntegrableOn (fun τ ↦ bqoDriftMat S u τ * bqoFundMat S u τ 0) (Icc 0 T) :=
    (isCaratheodoryLipschitzOn_bqoFund S hT hu).choose_spec.integrableOn_comp hΨ_cont
  have hΞ_int : IntegrableOn (fun τ ↦ -(hfInv.forwardSol 1 τ * bqoDriftMat S u τ)) (Icc 0 T) :=
    hfInv.integrableOn_comp (hfInv.continuousOn_forwardSol 1)
  have hΞ_ac_ij := mat_ac_of_integral (M := hfInv.forwardSol 1) hT hΞ_int fun t ht ↦ by
    rw [hfInv.forwardSol_initial 1]; exact hfInv.forwardSol_eq_add_intervalIntegral 1 t ht
  have hΨ_ac_ij := mat_ac_of_integral (M := fun t ↦ bqoFundMat S u t 0) hT hΨ_int fun t ht ↦ by
    rw [bqoFundMat_self]; exact hΨ_eq t ht
  have hΨ_deriv :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := fun t ↦ bqoFundMat S u t 0) hT hΨ_int).mpr fun t ht ↦ by
        rw [bqoFundMat_self]; exact hΨ_eq t ht).2
  have hprod_deriv : ∀ᵐ s, s ∈ uIoc 0 T →
      HasDerivAt (fun r ↦ hfInv.forwardSol 1 r * bqoFundMat S u r 0) 0 s := by
    rw [uIoc_of_le hT]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hfInv.ae_hasDerivAt_forwardSol 1),
      (ae_restrict_iff' measurableSet_Icc).mp hΨ_deriv] with s hsΞ hsΨ hs
    have hmem := Ioc_subset_Icc_self hs
    refine ((hsΞ hmem).mul (hsΨ hmem)).congr_deriv ?_
    simp only [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
  refine ⟨hfInv.forwardSol 1, hfInv.continuousOn_forwardSol 1, hΞ_ac_ij, fun s hs ↦ ?_,
    hfInv.ae_hasDerivAt_forwardSol 1⟩
  have hleft : hfInv.forwardSol 1 s * bqoFundMat S u s 0 = 1 := by
    ext i j
    have hac : AbsolutelyContinuousOnInterval
        (fun r ↦ (hfInv.forwardSol 1 r * bqoFundMat S u r 0) i j) 0 s :=
      scalar_ac_sum hs.1 Finset.univ fun k _ ↦ ((hΞ_ac_ij i k).mul (hΨ_ac_ij k j)).mono
        (by rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hs.2)
    have hd : ∀ᵐ r, r ∈ uIoc 0 s →
        HasDerivAt (fun τ ↦ (hfInv.forwardSol 1 τ * bqoFundMat S u τ 0) i j) 0 r := by
      rw [uIoc_of_le hs.1]
      filter_upwards [hprod_deriv] with r hr hrs
      exact (evalMatCLM i j).hasFDerivAt.comp_hasDerivAt r
        (hr (uIoc_of_le hT ▸ ⟨hrs.1, hrs.2.trans hs.2⟩))
    have hftc := hac.integral_eq_sub_of_ae_hasDerivAt hd
    rw [intervalIntegral.integral_zero, hfInv.forwardSol_initial 1, bqoFundMat_self,
      Matrix.one_mul] at hftc
    exact sub_eq_zero.mp hftc.symm
  exact ⟨hleft, mul_eq_one_comm.mp hleft⟩

private lemma bqoFundMat_eq_mul_inv {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntegrableOn u (Icc 0 T)) :
    ∃ Ξ : ℝ → Matrix n n ℝ,
      ContinuousOn Ξ (Icc 0 T) ∧
      (∀ i j : n, AbsolutelyContinuousOnInterval (fun r ↦ Ξ r i j) 0 T) ∧
      (∀ s ∈ Icc 0 T, Ξ s * bqoFundMat S u s 0 = 1 ∧ bqoFundMat S u s 0 * Ξ s = 1) ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt Ξ (-(Ξ s * bqoDriftMat S u s)) s) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T, bqoFundMat S u t s = bqoFundMat S u t 0 * Ξ s) := by
  obtain ⟨Ξ, hΞ_cont, hΞ_ac, hinv, hΞ_deriv⟩ := bqoFundMat_inv_pair S hT hu
  obtain ⟨hΨ_cont, hΨ_eq⟩ := bqoFundMat_eq_integral S hT hu
  have hΨ_int : IntegrableOn (fun τ ↦ bqoDriftMat S u τ * bqoFundMat S u τ 0) (Icc 0 T) :=
    (isCaratheodoryLipschitzOn_bqoFund S hT hu).choose_spec.integrableOn_comp hΨ_cont
  refine ⟨Ξ, hΞ_cont, hΞ_ac, hinv, hΞ_deriv, fun s hs t ht ↦ ?_⟩
  let rCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (mulRightLinearMap n ℝ (Ξ s)).toContinuousLinearMap
  have hG_sol : ∀ τ ∈ Icc s T, bqoFundMat S u τ 0 * Ξ s =
      1 + ∫ r in s..τ, bqoDriftMat S u r * (bqoFundMat S u r 0 * Ξ s) := fun τ hτ ↦ by
    have hτ0 : τ ∈ Icc 0 T := ⟨hs.1.trans hτ.1, hτ.2⟩
    have hi_s : IntervalIntegrable (fun r ↦ bqoDriftMat S u r * bqoFundMat S u r 0) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (hΨ_int.mono_set (Icc_subset_Icc_right hs.2))
    have hi_τ : IntervalIntegrable (fun r ↦ bqoDriftMat S u r * bqoFundMat S u r 0) volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ0.1).mpr
        (hΨ_int.mono_set (Icc_subset_Icc_right hτ0.2))
    have hi_sτ : IntervalIntegrable (fun r ↦ bqoDriftMat S u r * bqoFundMat S u r 0) volume s τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        (hΨ_int.mono_set (Icc_subset_Icc hs.1 hτ.2))
    have hsub : bqoFundMat S u τ 0 - bqoFundMat S u s 0 =
        ∫ r in s..τ, bqoDriftMat S u r * bqoFundMat S u r 0 := by
      rw [hΨ_eq τ hτ0, hΨ_eq s hs, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left hi_τ hi_s]
    have hmul : bqoFundMat S u τ 0 * Ξ s - bqoFundMat S u s 0 * Ξ s =
        rCLM (∫ r in s..τ, bqoDriftMat S u r * bqoFundMat S u r 0) := by
      rw [← hsub, ← Matrix.sub_mul]; rfl
    rw [← rCLM.intervalIntegral_comp_comm hi_sτ, (hinv s hs).2] at hmul
    refine (eq_add_of_sub_eq' (by simpa [sub_eq_add_neg] using hmul)).trans ?_
    congr 1; exact intervalIntegral.integral_congr fun r _ ↦ by simp [rCLM, Matrix.mul_assoc]
  have hG_cont : ContinuousOn (fun r ↦ bqoFundMat S u r 0 * Ξ s) (Icc s T) :=
    (hΨ_cont.mono (Icc_subset_Icc_left hs.1)).mul continuousOn_const
  exact (eqOn_bqoFundMat_of_eq_integral S hs.2 (hu.mono_set (Icc_subset_Icc_left hs.1))
    hG_cont hG_sol ht).symm

theorem continuousOn_bqoFundMat_snd {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hu : IntegrableOn u (Icc 0 t)) :
    ContinuousOn (fun s ↦ bqoFundMat S u t s) (Icc 0 t) := by
  obtain ⟨Ξ, hΞ_cont, _, _, _, hfac⟩ := bqoFundMat_eq_mul_inv S ht hu
  have hmul : ContinuousOn (fun s ↦ bqoFundMat S u t 0 * Ξ s) (Icc 0 t) :=
    continuousOn_const.mul hΞ_cont
  exact hmul.congr fun s hs ↦ hfac s hs t ⟨hs.2, le_rfl⟩

theorem bqoState_eq_integral_bqoFundMat {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hu : IntegrableOn u (Icc 0 t)) :
    bqoState S u t = ∫ s in (0 : ℝ)..t, bqoFundMat S u t s *ᵥ (S.B *ᵥ u s) := by
  obtain ⟨Ξ, hΞ_cont, hΞ_ac, hinv, hΞ_deriv, hfac⟩ := bqoFundMat_eq_mul_inv S ht hu
  obtain ⟨hx_cont, hx_eq⟩ := bqoState_eq_integral S ht hu
  have hx_int : IntegrableOn (fun s ↦ bqoDriftMat S u s *ᵥ bqoState S u s + S.B *ᵥ u s)
      (Icc 0 t) :=
    (isCaratheodoryLipschitzOn_bqoState S ht hu).choose_spec.integrableOn_comp hx_cont
  have hx_ac_j : ∀ j : n, AbsolutelyContinuousOnInterval (fun s ↦ bqoState S u s j) 0 t :=
    fun j ↦ scalar_ac_of_integral (g := fun s ↦ bqoState S u s j) ht
      ((evalVecCLM j).integrableOn_comp hx_int) fun r hr ↦ by
      have hi : IntervalIntegrable (fun s ↦ bqoDriftMat S u s *ᵥ bqoState S u s + S.B *ᵥ u s)
          volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hx_int.mono_set (Icc_subset_Icc_right hr.2))
      have hc := congrArg (evalVecCLM j) (hx_eq r hr)
      rw [← (evalVecCLM j).intervalIntegral_comp_comm hi] at hc
      simpa [evalVecCLM, Function.comp_def, bqoState_zero] using hc
  have hx_deriv :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := bqoState S u) ht hx_int).mpr
      (fun r hr ↦ by rw [bqoState_zero, zero_add]; exact hx_eq r hr)).2
  have hz_deriv : ∀ᵐ s, s ∈ uIoc 0 t →
      HasDerivAt (fun r ↦ Ξ r *ᵥ bqoState S u r) (Ξ s *ᵥ (S.B *ᵥ u s)) s := by
    rw [uIoc_of_le ht]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hΞ_deriv,
      (ae_restrict_iff' measurableSet_Icc).mp hx_deriv] with s hsΞ hsx hs
    have hmem := Ioc_subset_Icc_self hs
    refine (hasDerivAt_matrix_mulVec (hsΞ hmem) (hsx hmem)).congr_deriv ?_
    rw [Matrix.neg_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]; abel
  have hi_z : IntervalIntegrable (fun s ↦ Ξ s *ᵥ (S.B *ᵥ u s)) volume 0 t := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΞ_cont
    have hBu : IntegrableOn (fun s ↦ S.B *ᵥ u s) (Icc 0 t) :=
      (Matrix.mulVecLin S.B).toContinuousLinearMap.integrableOn_comp hu
    obtain ⟨C, hC_pos, hC_bound⟩ := (isBoundedBilinearMap_matrix_mulVec (a := n) (b := n)).bound
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      ((hBu.norm.const_mul (C * max M 0)).mono'
        (isBoundedBilinearMap_matrix_mulVec.continuous.comp_aestronglyMeasurable
          ((hΞ_cont.aestronglyMeasurable measurableSet_Icc).prodMk hBu.aestronglyMeasurable)) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have h1 := hC_bound (Ξ s) (S.B *ᵥ u s)
    have h2 : ‖Ξ s‖ ≤ max M 0 := (hM s hs).trans (le_max_left M 0)
    have hC : 0 ≤ C := hC_pos.le
    calc ‖Ξ s *ᵥ (S.B *ᵥ u s)‖ ≤ C * ‖Ξ s‖ * ‖S.B *ᵥ u s‖ := h1
      _ ≤ (C * max M 0) * ‖S.B *ᵥ u s‖ := by gcongr
  have hftc_vec : Ξ t *ᵥ bqoState S u t = ∫ s in (0 : ℝ)..t, Ξ s *ᵥ (S.B *ᵥ u s) := by
    ext i
    have hac := scalar_ac_sum ht Finset.univ fun j _ ↦ (hΞ_ac i j).mul (hx_ac_j j)
    have hd : ∀ᵐ s, s ∈ uIoc 0 t →
        HasDerivAt (fun r ↦ (Ξ r *ᵥ bqoState S u r) i) ((Ξ s *ᵥ (S.B *ᵥ u s)) i) s := by
      filter_upwards [hz_deriv] with s hs hst
      exact (evalVecCLM i).hasFDerivAt.comp_hasDerivAt s (hs hst)
    have hftc := hac.integral_eq_sub_of_ae_hasDerivAt hd
    change (∫ s in (0 : ℝ)..t, (evalVecCLM i) (Ξ s *ᵥ (S.B *ᵥ u s))) = _ at hftc
    rw [(evalVecCLM i).intervalIntegral_comp_comm hi_z] at hftc
    simp only [evalVecCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Pi.mul_apply, bqoState_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
      at hftc
    exact hftc.symm
  have hcomm :=
    ((Matrix.mulVecLin (bqoFundMat S u t 0)).toContinuousLinearMap).intervalIntegral_comp_comm hi_z
  change ∫ s in (0 : ℝ)..t, bqoFundMat S u t 0 *ᵥ (Ξ s *ᵥ (S.B *ᵥ u s)) =
    bqoFundMat S u t 0 *ᵥ (∫ s in (0 : ℝ)..t, Ξ s *ᵥ (S.B *ᵥ u s)) at hcomm
  rw [← hftc_vec, Matrix.mulVec_mulVec, (hinv t ⟨ht, le_rfl⟩).2, Matrix.one_mulVec] at hcomm
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  rw [Matrix.mulVec_mulVec, ← hfac s hs t ⟨hs.2, le_rfl⟩]

end FundMatAndDuhamel


end StateAndFundamental

end Papers.arxiv_2607_19507
