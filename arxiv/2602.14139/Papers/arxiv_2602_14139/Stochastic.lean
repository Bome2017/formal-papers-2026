/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Zhu, Yanhao Zhang, Yong Xia,
   "Subgradient Gliding Method for Nonsmooth Convex Optimization", arXiv:2602.14139,
   https://arxiv.org/abs/2602.14139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2602_14139.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Stochastic Subgradient Gliding Method

Formalization of Section 5 ("Stochastic Subgradient Gliding Method") of Zhu–Zhang–Xia
(*Subgradient Gliding Method for Nonsmooth Convex Optimization*, `arXiv:2602.14139`):
- `IsStochSubgradGlidingTraj` using `P[g s | MeasurableSpace.comap (x s) inferInstance]`.
- Case-1 boundary counterexample `thm5_boundary_counterexample` (`x 1 ∈ X` vs `interior X`).
- Repaired Theorem 5.1 (`stoch_sgm_weighted_sum`, `thm5_case1`--`3`, `thm5_stoch_gliding_design`).
- Joint design Theorem 5.2 (`cor_joint_design1_case1`--`3`, `cor_joint_design1`).
- Strongly convex convergence Theorem 5.3 (`thm6_strongly_convex_stoch`) and non-vacuity witness
  `stoch_sgm_nonvacuous_witness`.

## Source correspondence & errata
Section 5 (`\label{thm5}`, `\eqref{WeakConvergence4}`
--`\eqref{conver3}`) of `Subgradient_Gliding.tex`.
Theorem `\label{thm5}` (`x_1 ∈ X`) is repaired to `x_1 ∈ interior X`; see
`thm5_boundary_counterexample` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open BigOperators Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace MeasureTheory Topology

namespace Papers.arxiv_2602_14139

private lemma finset_Icc_one_succ (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
private lemma mem_Icc_one {t : ℕ} (ht : 1 ≤ t) : 1 ∈ Finset.Icc 1 t :=
  Finset.mem_Icc.mpr ⟨le_rfl, ht⟩
private lemma mem_Icc_top {t : ℕ} (ht : 1 ≤ t) : t ∈ Finset.Icc 1 t :=
  Finset.mem_Icc.mpr ⟨ht, le_rfl⟩
private lemma sum_Icc_sub_succ (f : ℕ → ℝ) (t : ℕ) :
    ∑ s ∈ Finset.Icc 1 t, (f s - f (s + 1)) = f 1 - f (t + 1) := by
  induction t with | zero => simp | succ m ih =>
    rw [finset_Icc_one_succ, Finset.sum_insert (by simp), ih]; ring
private lemma c2p_c_le_one {t : ℕ} (ht : 1 ≤ t) {c : ℝ} {β : ℕ → ℝ}
    (hC2 : ConditionC2Plus t c β) : c ≤ 1 :=
  let h := (conditionC2Plus_iff.mp hC2).2 1 (mem_Icc_one ht); h.1.trans h.2.le
private lemma stoch_power_weight_facts {t : ℕ} (ht : 1 ≤ t) (k : ℝ) :
    (∀ s ∈ Finset.Icc 1 t, 0 ≤ (s : ℝ) ^ (k / 2)) ∧
      0 < ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (k / 2) :=
  have hw : ∀ s ∈ Finset.Icc 1 t, 0 ≤ (s : ℝ) ^ (k / 2) :=
    fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  ⟨hw, lt_of_lt_of_le (by simp) (Finset.single_le_sum hw (mem_Icc_one ht))⟩

/-! ### 1. Conditional expectation, measurability, and Jensen helpers -/

private lemma measurable_comp_of_continuousOn_interior {Ω H : Type*} [MeasurableSpace Ω]
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] {X : Set H} {f : H → ℝ}
    (hf_cont : ContinuousOn f (interior X)) {u : Ω → H} (hu_meas : Measurable u)
    (hu_mem : ∀ ω, u ω ∈ interior X) : Measurable (fun ω ↦ f (u ω)) :=
  measurable_of_isOpen fun s hs ↦ by
    rw [show (fun ω ↦ f (u ω)) ⁻¹' s = u ⁻¹' (interior X ∩ f ⁻¹' s) by ext ω; simp [hu_mem ω]]
    exact hu_meas (hf_cont.isOpen_inter_preimage isOpen_interior hs).measurableSet

section CondExpHelpers
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma integrable_inner_mul_of_norm {u h : Ω → H} (hu : AEStronglyMeasurable u P)
    (hh : AEStronglyMeasurable h P) (hnorm : Integrable (fun ω ↦ ‖u ω‖ * ‖h ω‖) P) (v : H) :
    Integrable (fun ω ↦ ⟪u ω, v⟫_ℝ * ⟪v, h ω⟫_ℝ) P :=
  Integrable.mono' (hnorm.const_mul (‖v‖ ^ 2)) ((continuous_inner.comp_aestronglyMeasurable₂ hu
    aestronglyMeasurable_const).mul (continuous_inner.comp_aestronglyMeasurable₂
    aestronglyMeasurable_const hh)) (ae_of_all P fun _ ↦ by
    rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_mul (abs_real_inner_le_norm _ _)
      (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)).trans_eq (by ring))

private lemma integral_condExp_inner_eq [IsProbabilityMeasure P] [FiniteDimensional ℝ H]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {g h : Ω → H} (hg : Integrable g P)
    (hh_meas : AEStronglyMeasurable[m] h P) (hnl : Integrable (fun ω ↦ ‖P[g | m] ω‖ * ‖h ω‖) P)
    (hnr : Integrable (fun ω ↦ ‖g ω‖ * ‖h ω‖) P) :
    ∫ ω, ⟪P[g | m] ω, h ω⟫_ℝ ∂P = ∫ ω, ⟪g ω, h ω⟫_ℝ ∂P := by
  let b := stdOrthonormalBasis ℝ H; let ℓ := fun i ↦ innerSL ℝ (b i)
  have hl := integrable_inner_mul_of_norm (mΩ := mΩ) integrable_condExp.aestronglyMeasurable
    (hh_meas.mono hm) hnl
  have hr := integrable_inner_mul_of_norm (mΩ := mΩ) hg.aestronglyMeasurable (hh_meas.mono hm) hnr
  have hterm : ∀ i, ∫ ω, ⟪P[g | m] ω, b i⟫_ℝ * ⟪b i, h ω⟫_ℝ ∂P =
      ∫ ω, ⟪g ω, b i⟫_ℝ * ⟪b i, h ω⟫_ℝ ∂P := fun i ↦ by
    have hgh : Integrable ((fun ω ↦ ℓ i (g ω)) * (fun ω ↦ ℓ i (h ω))) P := by
      simpa only [Pi.mul_def, ℓ, innerSL_apply_apply, real_inner_comm (b i)] using hr (b i)
    simpa only [ℓ, innerSL_apply_apply, real_inner_comm (b i), Function.comp_apply, Pi.mul_apply]
      using (integral_congr_ae (((ℓ i).comp_condExp_comm (m := m) hg).mono fun ω hω ↦
      congrArg (· * ℓ i (h ω)) hω)).trans ((integral_congr_ae
      ((condExp_mul_of_aestronglyMeasurable_right ((ℓ i).continuous.comp_aestronglyMeasurable
      hh_meas) hgh ((ℓ i).integrable_comp hg)).mono fun _ hω ↦ hω.symm)).trans
      (integral_condExp hm))
  rw [integral_congr_ae (ae_of_all P fun _ ↦ (b.sum_inner_mul_inner _ _).symm),
    integral_finsetSum Finset.univ fun i _ ↦ hl (b i), Finset.sum_congr rfl fun i _ ↦ hterm i,
    ← integral_finsetSum Finset.univ fun i _ ↦ hr (b i)]
  exact integral_congr_ae (ae_of_all P fun _ ↦ b.sum_inner_mul_inner _ _)

private lemma integral_condExp_inner_eq_of_bounded [IsProbabilityMeasure P]
    [FiniteDimensional ℝ H] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {g h : Ω → H}
    (hg : Integrable g P) (hh_meas : AEStronglyMeasurable[m] h P) {C : ℝ}
    (hh_bdd : ∀ᵐ ω ∂P, ‖h ω‖ ≤ C) : ∫ ω, ⟪P[g | m] ω, h ω⟫_ℝ ∂P = ∫ ω, ⟪g ω, h ω⟫_ℝ ∂P :=
  have hn {u : Ω → H} (hu : Integrable u P) : Integrable (fun ω ↦ ‖u ω‖ * ‖h ω‖) P :=
    Integrable.mono' (hu.norm.const_mul (max C 0)) (hu.aestronglyMeasurable.norm.mul
      (hh_meas.mono hm).norm) (hh_bdd.mono fun _ hω ↦ by
      rw [Real.norm_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (hω.trans (le_max_left C 0)) (norm_nonneg _))
  integral_condExp_inner_eq (mΩ := mΩ) hm hg hh_meas (hn integrable_condExp) (hn hg)

private lemma integrable_inner_of_bounded {g h : Ω → H} (hg : Integrable g P)
    (hh_meas : AEStronglyMeasurable h P) {C : ℝ} (hh_bdd : ∀ᵐ ω ∂P, ‖h ω‖ ≤ C) :
    Integrable (fun ω ↦ ⟪g ω, h ω⟫_ℝ) P :=
  Integrable.mono' (hg.norm.const_mul (max C 0)) (continuous_inner.comp_aestronglyMeasurable₂
    hg.aestronglyMeasurable hh_meas) (hh_bdd.mono fun _ hω ↦ by
    rw [Real.norm_eq_abs, mul_comm]; exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hω.trans (le_max_left C 0)) (norm_nonneg _)))

private lemma integrable_inner_of_memLp {g h : Ω → H} (hg : MemLp g 2 P) (hh : MemLp h 2 P) :
    Integrable (fun ω ↦ ⟪g ω, h ω⟫_ℝ) P :=
  Integrable.mono' (hg.norm.integrable_mul hh.norm) (continuous_inner.comp_aestronglyMeasurable₂
    hg.aestronglyMeasurable hh.aestronglyMeasurable)
    (ae_of_all P fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)

omit [InnerProductSpace ℝ H] in
private lemma integral_sup'_norm_nonneg {t : ℕ} (ht : 1 ≤ t) (g : ℕ → Ω → H) :
    0 ≤ ∫ ω, (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s ω‖) ∂P :=
  integral_nonneg fun ω ↦ (norm_nonneg (g 1 ω)).trans
    (Finset.le_sup' (fun s ↦ ‖g s ω‖) (mem_Icc_one ht))

private lemma integral_glidingErgodicAvg_sub_le [IsProbabilityMeasure P] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H] {X : Set H} {f : H → ℝ} {xStar : H}
    (hmin : IsMinOn f X xStar) (hf : ConvexOn ℝ X f) {t : ℕ} {w : ℕ → ℝ} {x : ℕ → Ω → H}
    (hw : ∀ s ∈ Finset.Icc 1 t, 0 ≤ w s) (hsum : 0 < ∑ s ∈ Finset.Icc 1 t, w s)
    (hx_mem : ∀ s ∈ Finset.Icc 1 t, ∀ ω, x s ω ∈ interior X)
    (hx_meas : ∀ s ∈ Finset.Icc 1 t, Measurable (x s))
    (hf_int : ∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ f (x s ω)) P) :
    (∫ ω, f (glidingErgodicAvg t w (fun s ↦ x s ω)) ∂P) - f xStar ≤
      (∑ s ∈ Finset.Icc 1 t, w s)⁻¹ *
        ∑ s ∈ Finset.Icc 1 t, w s * ∫ ω, (f (x s ω) - f xStar) ∂P := by
  let avg : Ω → H := fun ω ↦ glidingErgodicAvg t w (fun s ↦ x s ω)
  set W : ℝ := ∑ s ∈ Finset.Icc 1 t, w s
  have havg_mem : ∀ ω, avg ω ∈ interior X :=
    fun ω ↦ glidingErgodicAvg_mem_interior hf.1 hw hsum fun s hs ↦ hx_mem s hs ω
  have havg_int : Integrable (fun ω ↦ f (avg ω)) P := Integrable.mono'
    ((integrable_const |f xStar|).add ((integrable_finsetSum _ fun s hs ↦
      (hf_int s hs).abs.const_mul (w s)).const_mul W⁻¹))
    (measurable_comp_of_continuousOn_interior hf.continuousOn_interior (by
      simp only [avg]; simp_rw [glidingErgodicAvg_def]
      exact (Finset.measurable_sum _ fun s _ ↦
        measurable_const.smul (hx_meas s ‹_›)).const_smul _) havg_mem).aestronglyMeasurable
    (ae_of_all P fun ω ↦ by
      have hlo : f xStar ≤ f (avg ω) := hmin (interior_subset (havg_mem ω))
      have hhi := (convexOn_glidingErgodicAvg_le hf hw hsum fun s hs ↦ interior_subset
        (hx_mem s hs ω)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs ↦
        mul_le_mul_of_nonneg_left (le_abs_self _) (hw s hs)) (inv_nonneg.mpr hsum.le))
      have hnn : 0 ≤ W⁻¹ * ∑ s ∈ Finset.Icc 1 t, w s * |f (x s ω)| := mul_nonneg
        (inv_nonneg.mpr hsum.le) (Finset.sum_nonneg fun s hs ↦ mul_nonneg (hw s hs) (abs_nonneg _))
      rw [Real.norm_eq_abs, abs_le]; dsimp only [Pi.add_apply]
      exact ⟨by linarith [neg_le_abs (f xStar)], by linarith [abs_nonneg (f xStar)]⟩)
  have hsub_int : ∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ f (x s ω) - f xStar) P :=
    fun s hs ↦ (hf_int s hs).sub (integrable_const (f xStar))
  have h1 : (∫ ω, f (avg ω) ∂P) - f xStar = ∫ ω, (f (avg ω) - f xStar) ∂P := by
    rw [integral_sub havg_int (integrable_const (f xStar)), integral_const, smul_eq_mul,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  have h2 := integral_mono_ae (havg_int.sub (integrable_const (f xStar)))
    ((integrable_finsetSum _ fun s hs ↦ (hsub_int s hs).const_mul (w s)).const_mul W⁻¹)
    (ae_of_all P fun ω ↦ by
      have hj := convexOn_glidingErgodicAvg_le hf hw hsum fun s hs ↦
        interior_subset (hx_mem s hs ω)
      have hrhs : W⁻¹ * ∑ s ∈ Finset.Icc 1 t, w s * (f (x s ω) - f xStar) =
          W⁻¹ * (∑ s ∈ Finset.Icc 1 t, w s * f (x s ω)) - f xStar := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
        rw [← Finset.sum_mul, ← mul_assoc, inv_mul_cancel₀ hsum.ne', one_mul]
      dsimp only [Pi.sub_apply]; linarith)
  refine h1.trans_le (h2.trans_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ fun s hs ↦ (hsub_int s hs).const_mul (w s)]
  exact congrArg (W⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _)
end CondExpHelpers

/-! ### 2. Stochastic subgradient gliding trajectory -/

section StochTrajectory
variable {Ω : Type*} [MeasurableSpace Ω] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  (P : Measure Ω) (X : Set H) (f : H → ℝ) (t : ℕ) (α β : ℕ → Ω → ℝ) (x y z g : ℕ → Ω → H)

/-- 1-based finite-horizon stochastic subgradient gliding trajectory `(x, y, z, g)` on `X` for
`f` over `(Ω, P)` with oracle `P[g s | comap (x s) inferInstance] ω ∈ subdiffOn X f (x s ω)`. -/
def IsStochSubgradGlidingTraj : Prop :=
  (∀ ω, x 1 ω ∈ X) ∧ (∀ s ∈ Finset.Icc 1 t, ∀ᵐ ω ∂P, P[g s |
      MeasurableSpace.comap (x s) inferInstance] ω ∈ Optimization.subdiffOn X f (x s ω)) ∧
    (∀ s ∈ Finset.Icc 1 t, ∀ ω, y (s + 1) ω = x s ω - α s ω • g s ω) ∧
    (∀ s ∈ Finset.Icc 1 t, ∀ ω, z (s + 1) ω = Optimization.metricProj X (y (s + 1) ω)) ∧
    (∀ s ∈ Finset.Icc 1 t, ∀ ω, x (s + 1) ω = (1 - β s ω) • x s ω + β s ω • z (s + 1) ω)

/-- Definitional unfolding of `IsStochSubgradGlidingTraj`. -/
theorem isStochSubgradGlidingTraj_def : IsStochSubgradGlidingTraj P X f t α β x y z g =
    ((∀ ω, x 1 ω ∈ X) ∧ (∀ s ∈ Finset.Icc 1 t, ∀ᵐ ω ∂P, P[g s |
        MeasurableSpace.comap (x s) inferInstance] ω ∈ Optimization.subdiffOn X f (x s ω)) ∧
      (∀ s ∈ Finset.Icc 1 t, ∀ ω, y (s + 1) ω = x s ω - α s ω • g s ω) ∧
      (∀ s ∈ Finset.Icc 1 t, ∀ ω, z (s + 1) ω = Optimization.metricProj X (y (s + 1) ω)) ∧
      (∀ s ∈ Finset.Icc 1 t, ∀ ω,
        x (s + 1) ω = (1 - β s ω) • x s ω + β s ω • z (s + 1) ω)) := by rfl

/-- Unfolding equivalence for `IsStochSubgradGlidingTraj`. -/
@[simp, grind =]
theorem isStochSubgradGlidingTraj_iff {P : Measure Ω} {X : Set H} {f : H → ℝ} {t : ℕ}
    {α β : ℕ → Ω → ℝ} {x y z g : ℕ → Ω → H} :
    IsStochSubgradGlidingTraj P X f t α β x y z g ↔
      (∀ ω, x 1 ω ∈ X) ∧ (∀ s ∈ Finset.Icc 1 t, ∀ᵐ ω ∂P, P[g s |
          MeasurableSpace.comap (x s) inferInstance] ω ∈ Optimization.subdiffOn X f (x s ω)) ∧
        (∀ s ∈ Finset.Icc 1 t, ∀ ω, y (s + 1) ω = x s ω - α s ω • g s ω) ∧
        (∀ s ∈ Finset.Icc 1 t, ∀ ω, z (s + 1) ω = Optimization.metricProj X (y (s + 1) ω)) ∧
        (∀ s ∈ Finset.Icc 1 t, ∀ ω,
          x (s + 1) ω = (1 - β s ω) • x s ω + β s ω • z (s + 1) ω) := by exact Iff.rfl

variable {P X f t α β x y z g}

/-- Samplewise update identity along `IsStochSubgradGlidingTraj`. -/
theorem IsStochSubgradGlidingTraj.step_eq
    (htraj : IsStochSubgradGlidingTraj P X f t α β x y z g) {s : ℕ} (hs : s ∈ Finset.Icc 1 t)
    (ω : Ω) : x (s + 1) ω = subgradGlidingStep X (α s ω) (β s ω) (g s ω) (x s ω) := by
  rw [subgradGlidingStep_def, htraj.2.2.2.2 s hs ω, htraj.2.2.2.1 s hs ω, htraj.2.2.1 s hs ω]

/-- On closed convex `X`, if `β s ω ∈ [0, 1]` on `1..t`, iterates stay in `X`. -/
theorem IsStochSubgradGlidingTraj.mem_of_le (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (htraj : IsStochSubgradGlidingTraj P X f t α β x y z g)
    (hβ : ∀ s ∈ Finset.Icc 1 t, ∀ ω, β s ω ∈ Set.Icc 0 1)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 (t + 1)) (ω : Ω) : x s ω ∈ X := by
  obtain ⟨hs1, hst⟩ := Finset.mem_Icc.mp hs; clear hs
  induction s, hs1 using Nat.le_induction with
  | base => exact htraj.1 ω
  | succ m hm ih =>
    have hk : m ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨hm, by omega⟩; rw [htraj.step_eq hk ω]
    exact subgradGlidingStep_mem hclosed hconv (hβ m hk ω).1 (hβ m hk ω).2 (ih (by omega))

/-- On closed convex `X`, if `x 1 ω ∈ interior X` and `β s ω ∈ [0, 1)`, iterates stay in
`interior X`. -/
theorem IsStochSubgradGlidingTraj.mem_interior_of_le (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (htraj : IsStochSubgradGlidingTraj P X f t α β x y z g) (hx1 : ∀ ω, x 1 ω ∈ interior X)
    (hβ0 : ∀ s ∈ Finset.Icc 1 t, ∀ ω, 0 ≤ β s ω) (hβ1 : ∀ s ∈ Finset.Icc 1 t, ∀ ω, β s ω < 1)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 (t + 1)) (ω : Ω) : x s ω ∈ interior X := by
  obtain ⟨hs1, hst⟩ := Finset.mem_Icc.mp hs; clear hs
  induction s, hs1 using Nat.le_induction with
  | base => exact hx1 ω
  | succ m hm ih =>
    have hk : m ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨hm, by omega⟩; rw [htraj.step_eq hk ω]
    exact subgradGlidingStep_mem_interior hclosed hconv (hβ0 m hk ω) (hβ1 m hk ω) (ih (by omega))

private lemma stoch_mem_interior_of_c2p (hclosed : IsClosed X) (hconv : Convex ℝ X) {c : ℝ}
    {β : ℕ → ℝ} (hC2 : ConditionC2Plus t c β)
    (htraj : IsStochSubgradGlidingTraj P X f t α (fun s _ ↦ β s) x y z g)
    (hx1 : ∀ ω, x 1 ω ∈ interior X) :
    ∀ s ∈ Finset.Icc 1 (t + 1), ∀ ω, x s ω ∈ interior X :=
  have ⟨hc, hβ⟩ := conditionC2Plus_iff.mp hC2
  fun _ hs ω ↦ htraj.mem_interior_of_le hclosed hconv hx1
    (fun s hs _ ↦ (hc.trans_le (hβ s hs).1).le) (fun s hs _ ↦ (hβ s hs).2) hs ω
end StochTrajectory

/-! ### 3. Case-1 boundary counterexample for Theorem 5.1 -/

/-- **Case-1 counterexample to literal Theorem 5.1 (`\label{thm5}`, line 945)**:
on `X = [0, 1] ⊂ ℝ`, `f = id`, `xStar = 0`, `R = L = 1`, `t = 1`, `w₀ = 1`, `β = 1/2`,
`constSubgradStep 1 1 1`, `Measure.dirac ()`, `x 1 () = 0 ∈ X`, `g 1 () = 1`, all standing and
Case-(1) local hypotheses of `\label{thm5}` hold (with `0 < α 1`), yet `x 1 () ∉ interior X`
and `x 2 () = 0 ∉ interior X`. -/
theorem thm5_boundary_counterexample :
    ∃ (X : Set ℝ) (f : ℝ → ℝ) (xStar R L c w₀ : ℝ) (β : ℕ → ℝ) (x y z g : ℕ → Unit → ℝ),
      IsClosed X ∧ Convex ℝ X ∧ (interior X).Nonempty ∧
        X ⊆ Metric.closedBall xStar R ∧ xStar ∈ X ∧ IsMinOn f X xStar ∧ ConvexOn ℝ X f ∧
        0 < R ∧ 0 < L ∧ 0 < c ∧ 0 < w₀ ∧ (∀ ω, x 1 ω ∈ X) ∧
        (∀ s ∈ Finset.Icc 1 1, Measurable (x s)) ∧
        (∀ s ∈ Finset.Icc 1 1, MemLp (g s) 2 (Measure.dirac ())) ∧
        (∀ s ∈ Finset.Icc 1 1, ∫ ω, ‖g s ω‖ ^ 2 ∂(Measure.dirac ()) ≤ L ^ 2) ∧
        (∀ s ∈ Finset.Icc 1 1, Integrable (fun ω ↦ f (x s ω)) (Measure.dirac ())) ∧
        ConditionC1 1 (fun _ ↦ w₀) (constSubgradStep R L 1) β ∧
        ConditionC2Plus 1 c β ∧
        IsStochSubgradGlidingTraj (Measure.dirac ()) X f 1
          (fun s _ ↦ constSubgradStep R L 1 s) (fun s _ ↦ β s) x y z g ∧
        x 1 () ∉ interior X ∧ x 2 () ∉ interior X := by
  refine ⟨Set.Icc 0 1, id, 0, 1, 1, 1 / 2, 1, (fun _ ↦ 1 / 2),
    (fun _ _ ↦ 0), (fun _ _ ↦ -1), (fun _ _ ↦ 0), (fun _ _ ↦ 1), ?_⟩
  have hx0 : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have htraj : IsStochSubgradGlidingTraj (Measure.dirac ()) (Set.Icc (0 : ℝ) 1) id 1
      (fun s _ ↦ constSubgradStep 1 1 1 s) (fun _ _ ↦ 1 / 2)
      (fun _ _ ↦ 0) (fun _ _ ↦ -1) (fun _ _ ↦ 0) (fun _ _ ↦ 1) := by
    rw [isStochSubgradGlidingTraj_iff]
    refine ⟨fun _ ↦ hx0, fun _ _ ↦ ?_, fun _ _ _ ↦ by simp [constSubgradStep_def],
      fun _ _ _ ↦ (Optimization.eq_metricProj_iff ⟨0, hx0⟩ isClosed_Icc (convex_Icc 0 1)).mpr
        ⟨hx0, fun u hu ↦ by simp [hu.1]⟩, fun _ _ _ ↦ by norm_num⟩
    rw [MeasureTheory.condExp_const ((measurable_const : Measurable
      (fun _ : Unit ↦ (0 : ℝ))).comap_le) (1 : ℝ)]
    exact ae_of_all _ fun _ ↦ (Optimization.mem_subdiffOn_iff hx0).mpr fun _ _ ↦ by simp
  refine ⟨isClosed_Icc, convex_Icc 0 1, ⟨1 / 2, by rw [interior_Icc]; norm_num⟩, fun u hu ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact ⟨by linarith [hu.1], hu.2⟩,
    hx0, fun _ hu ↦ hu.1, convexOn_id (convex_Icc 0 1), by norm_num, by norm_num, by norm_num,
    by norm_num, fun _ ↦ hx0, fun _ _ ↦ measurable_const, fun _ _ ↦ memLp_const (1 : ℝ),
    fun _ _ ↦ by simp, fun _ _ ↦ integrable_const (0 : ℝ),
    conditionC1_iff.mpr fun _ _ _ _ _ ↦ by simp [constSubgradStep_def],
    conditionC2Plus_iff.mpr ⟨by norm_num, fun _ _ ↦ ⟨le_rfl, by norm_num⟩⟩, htraj,
    by rw [interior_Icc]; norm_num, by rw [interior_Icc]; norm_num⟩

/-! ### 4. Stochastic ergodic convergence for convex objectives (Theorem 5.1) -/

section ConvexConvergence

private lemma stoch_step_inner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Set H} {xStar : H} (hxStar : xStar ∈ X) {α β : ℝ} (hα : 0 ≤ α)
    (hβ0 : 0 < β) (hβ1 : β < 1) {x y z g x' : H} (hα_zero : α = 0 → g = 0)
    (hy : y = x - α • g) (hz : z = Optimization.metricProj X y)
    (hx' : x' = (1 - β) • x + β • z) : ⟪g, x - xStar⟫_ℝ ≤
      (1 / (2 * α * β)) * (‖x - xStar‖ ^ 2 - ‖x' - xStar‖ ^ 2) + (α / 2) * ‖g‖ ^ 2 := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos; · simp [hα_zero rfl]
  have hy_sq : ‖y - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * α * ⟪g, x - xStar⟫_ℝ + α ^ 2 * ‖g‖ ^ 2 := by
    rw [show y - xStar = (x - xStar) - α • g by rw [hy]; module, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg hα_pos.le, real_inner_smul_right, real_inner_comm (x - xStar) g]; ring
  have hz_sq : ‖z - xStar‖ ^ 2 ≤ ‖y - xStar‖ ^ 2 := by
    rw [hz, hy, ← Optimization.projSubgradStep_def]
    exact pow_le_pow_left₀ (norm_nonneg _) (Optimization.norm_projSubgradStep_sub_le α g x hxStar) 2
  have hx_sq : ‖x' - xStar‖ ^ 2 ≤ (1 - β) * ‖x - xStar‖ ^ 2 + β * ‖z - xStar‖ ^ 2 := by
    set u := x - xStar; set v := z - xStar
    have h1 : ‖(1 - β) • u + β • v‖ ^ 2 = (1 - β) ^ 2 * ‖u‖ ^ 2 +
        2 * (1 - β) * β * ⟪u, v⟫_ℝ + β ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hβ1.le),
        Real.norm_of_nonneg hβ0.le, real_inner_smul_left, real_inner_smul_right]; ring
    rw [show x' - xStar = (1 - β) • u + β • v by rw [hx']; module]
    nlinarith [norm_sub_sq_real u v,
      mul_nonneg (mul_nonneg hβ0.le (sub_nonneg.mpr hβ1.le)) (sq_nonneg ‖u - v‖)]
  have hcomb : β * (2 * α * ⟪g, x - xStar⟫_ℝ - α ^ 2 * ‖g‖ ^ 2) ≤
      ‖x - xStar‖ ^ 2 - ‖x' - xStar‖ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hz_sq hβ0.le]
  rw [one_div]; linarith [mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (by positivity :
    0 ≤ 2 * α * β)), show (2 * α * β)⁻¹ * (β * (2 * α * ⟪g, x - xStar⟫_ℝ - α ^ 2 * ‖g‖ ^ 2)) =
    ⟪g, x - xStar⟫_ℝ - (α / 2) * ‖g‖ ^ 2 by field_simp [hα_pos.ne', hβ0.ne']]

private lemma sum_Icc_telescoping_bound {t : ℕ} (ht : 1 ≤ t) {A d : ℕ → ℝ} {R : ℝ}
    (hA1 : 0 ≤ A 1) (hA_mono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ t → A i ≤ A j)
    (hd_nn : ∀ s ∈ Finset.Icc 1 (t + 1), 0 ≤ d s) (hd_le : ∀ s ∈ Finset.Icc 1 t, d s ≤ R ^ 2) :
    ∑ s ∈ Finset.Icc 1 t, A s * (d s - d (s + 1)) ≤ A t * R ^ 2 := by
  have hstrong : ∀ k, 1 ≤ k → k ≤ t →
      ∑ s ∈ Finset.Icc 1 k, A s * (d s - d (s + 1)) ≤ A k * R ^ 2 - A k * d (k + 1) := by
    intro k hk hkt; induction k, hk using Nat.le_induction with
    | base =>
      have h1 := mul_le_mul_of_nonneg_left (hd_le 1 (mem_Icc_one ht)) hA1
      simp only [Finset.Icc_self, Finset.sum_singleton]; linarith
    | succ m hm ih =>
      rw [finset_Icc_one_succ, Finset.sum_insert (by simp)]; have hih := ih (Nat.le_of_succ_le hkt)
      have hd := mul_le_mul_of_nonneg_left (hd_le (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hkt⟩))
        (sub_nonneg.mpr (hA_mono m (m + 1) hm (Nat.le_succ m) hkt)); linarith
  linarith [hstrong t ht le_rfl, mul_nonneg (hA1.trans (hA_mono 1 t le_rfl ht le_rfl))
    (hd_nn (t + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))]

private lemma aestronglyMeasurable_adaptiveSubgradG {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Type*} [NormedAddCommGroup H] (a : ℝ) {t : ℕ} {g : ℕ → Ω → H}
    (hg_meas : ∀ s ∈ Finset.Icc 1 t, AEStronglyMeasurable (g s) P) {s : ℕ}
    (hs : s ∈ Finset.Icc 1 t) :
    AEStronglyMeasurable (fun ω ↦ adaptiveSubgradG a (fun j ↦ g j ω) s) P := by
  obtain ⟨hs1, hst⟩ := Finset.mem_Icc.mp hs; clear hs
  induction s, hs1 using Nat.le_induction with
  | base => simpa only [adaptiveSubgradG_one] using (hg_meas 1 (mem_Icc_one hst)).norm
  | succ m hm ih =>
    exact (continuous_max.comp_aestronglyMeasurable₂ (ih (by omega)) ((hg_meas (m + 1)
      (Finset.mem_Icc.mpr ⟨by omega, hst⟩)).norm.mul (measurable_const.aestronglyMeasurable :
      AEStronglyMeasurable (fun _ : Ω ↦ ((m + 1 : ℝ) ^ ((1 - a) / 2))) P))).congr
      (ae_of_all P fun ω ↦ (adaptiveSubgradG_succ a (fun j ↦ g j ω) hm).symm)

private lemma stoch_weighted_rhs_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Type*} [NormedAddCommGroup H] {t : ℕ} (R : ℝ) {w β : ℕ → ℝ} {α : ℕ → Ω → ℝ}
    {g : ℕ → Ω → H} (hα_g : ∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ α s ω * ‖g s ω‖ ^ 2) P)
    (hα_t : Integrable (fun ω ↦ (α t ω)⁻¹) P) :
    Integrable (fun ω ↦ R ^ 2 * w t / (2 * α t ω * β t) +
      ∑ s ∈ Finset.Icc 1 t, w s * α s ω / 2 * ‖g s ω‖ ^ 2) P :=
  ((hα_t.const_mul (R ^ 2 * w t / (2 * β t))).congr
    (ae_of_all P fun _ ↦ by dsimp only; ring)).add (integrable_finsetSum _ fun s hs ↦
    ((hα_g s hs).const_mul (w s / 2)).congr (ae_of_all P fun _ ↦ by dsimp only; ring))

private lemma stoch_timeVarying_rhs_eq {t : ℕ} {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (w : ℕ → ℝ) {β : ℕ → ℝ} (hβt : β t ≠ 0) :
    R ^ 2 * w t / (2 * timeVaryingSubgradStep R L t * β t) +
        (L ^ 2 / 2) * ∑ s ∈ Finset.Icc 1 t, w s * timeVaryingSubgradStep R L s =
      R * L / 2 * (w t * Real.sqrt t / β t + ∑ s ∈ Finset.Icc 1 t, w s / Real.sqrt s) := by
  have h1 : R ^ 2 * w t / (2 * timeVaryingSubgradStep R L t * β t) =
      R * L / 2 * (w t * Real.sqrt t / β t) := by
    rw [timeVaryingSubgradStep_def]; field_simp [hR.ne', hL.ne', hβt]
  have h2 : (L ^ 2 / 2) * ∑ s ∈ Finset.Icc 1 t, w s * timeVaryingSubgradStep R L s =
      R * L / 2 * ∑ s ∈ Finset.Icc 1 t, w s / Real.sqrt s := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1)
    rw [timeVaryingSubgradStep_def]; field_simp [hL.ne', hss.ne']
  rw [h1, h2, mul_add]

private lemma stoch_ergodic_power_factor_le {t : ℕ} (ht : 1 ≤ t) {c k : ℝ} {β : ℕ → ℝ}
    (hC2 : ConditionC2Plus t c β) :
    (t : ℝ) ^ (k / 2) * Real.sqrt t / β t + ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (k / 2) / Real.sqrt s ≤
      ((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) / c := by
  obtain ⟨hc_pos, hβ_bnd⟩ := conditionC2Plus_iff.mp hC2
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have h1 : (t : ℝ) ^ (k / 2) * Real.sqrt t / β t ≤ (t : ℝ) ^ ((k + 1) / 2) / c := by
    rw [show (t : ℝ) ^ (k / 2) * Real.sqrt t = (t : ℝ) ^ ((k + 1) / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos]; congr 1; ring]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg ht_pos.le _) hc_pos
      (hβ_bnd t (mem_Icc_top ht)).1
  have h2 : ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (k / 2) / Real.sqrt s ≤
      (∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) / c := by
    rw [Finset.sum_congr rfl fun s hs ↦ by
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hs_pos, show k / 2 - 1 / 2 = (k - 1) / 2 by ring],
      le_div_iff₀ hc_pos]
    exact mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (Nat.cast_nonneg _) _) (c2p_c_le_one ht hC2)
  linarith [add_div ((t : ℝ) ^ ((k + 1) / 2)) (∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) c]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
include mΩ P H

/-- General weighted ergodic convergence inequality `\eqref{Convergence1}` for the stochastic
subgradient gliding method, repaired with `x 1 ω ∈ interior X`. -/
theorem stoch_sgm_weighted_sum {X : Set H} {f : H → ℝ} {xStar : H} {R c : ℝ} {t : ℕ}
    {w : ℕ → ℝ} {α : ℕ → Ω → ℝ} {β : ℕ → ℝ} {x y z g : ℕ → Ω → H} (hclosed : IsClosed X)
    (hf : ConvexOn ℝ X f) (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hX_ball : X ⊆ Metric.closedBall xStar R) (ht : 1 ≤ t) (hw_nn : ∀ s ∈ Finset.Icc 1 t, 0 ≤ w s)
    (hw_sum : 0 < ∑ s ∈ Finset.Icc 1 t, w s) (hC1 : ∀ ω, ConditionC1 t w (fun s ↦ α s ω) β)
    (hC2 : ConditionC2Plus t c β)
    (htraj : IsStochSubgradGlidingTraj P X f t α (fun s _ ↦ β s) x y z g)
    (hx1 : ∀ ω, x 1 ω ∈ interior X) (hα_nn : ∀ s ∈ Finset.Icc 1 t, ∀ ω, 0 ≤ α s ω)
    (hα_zero : ∀ s ∈ Finset.Icc 1 t, ∀ ω, α s ω = 0 → g s ω = 0)
    (hx_meas : ∀ s ∈ Finset.Icc 1 t, Measurable (x s))
    (hg_int : ∀ s ∈ Finset.Icc 1 t, Integrable (g s) P)
    (hf_int : ∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ f (x s ω)) P)
    (halpha_g_int : ∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ α s ω * ‖g s ω‖ ^ 2) P)
    (halpha_t_int : Integrable (fun ω ↦ (α t ω)⁻¹) P) :
    (∀ s ∈ Finset.Icc 1 (t + 1), ∀ ω, x s ω ∈ interior X) ∧
      (∫ ω, f (glidingErgodicAvg t w (fun s ↦ x s ω)) ∂P) - f xStar ≤
        (∑ s ∈ Finset.Icc 1 t, w s)⁻¹ * ∫ ω, (R ^ 2 * w t / (2 * α t ω * β t) +
          ∑ s ∈ Finset.Icc 1 t, w s * α s ω / 2 * ‖g s ω‖ ^ 2) ∂P := by
  obtain ⟨hc_pos, hβ_bnd⟩ := conditionC2Plus_iff.mp hC2
  have hx_int := stoch_mem_interior_of_c2p hclosed hf.1 hC2 htraj hx1
  have hx_int_t := fun s hs ↦ hx_int s (Finset.Icc_subset_Icc_right (Nat.le_succ t) hs)
  have hx_ball : ∀ s ∈ Finset.Icc 1 t, ∀ ω, ‖x s ω - xStar‖ ≤ R := fun s hs ω ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hX_ball (interior_subset (hx_int_t s hs ω))
  have hint_terms : ∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ w s * ⟪g s ω, x s ω - xStar⟫_ℝ) P :=
    fun s hs ↦ (integrable_inner_of_bounded (hg_int s hs) ((hx_meas s hs).sub
      measurable_const).aestronglyMeasurable (ae_of_all P fun ω ↦ hx_ball s hs ω)).const_mul (w s)
  have hsum_in_int : ∑ s ∈ Finset.Icc 1 t, w s * ∫ ω, (f (x s ω) - f xStar) ∂P ≤
      ∫ ω, (∑ s ∈ Finset.Icc 1 t, w s * ⟪g s ω, x s ω - xStar⟫_ℝ) ∂P := by
    have hstep_exp : ∀ s ∈ Finset.Icc 1 t,
        ∫ ω, (f (x s ω) - f xStar) ∂P ≤ ∫ ω, ⟪g s ω, x s ω - xStar⟫_ℝ ∂P := fun s hs ↦ by
      have hx_sub : AEStronglyMeasurable[MeasurableSpace.comap (x s) inferInstance]
          (fun ω ↦ x s ω - xStar) P :=
        (Measurable.sub (comap_measurable (x s)) measurable_const).aestronglyMeasurable
      refine (integral_mono_ae ((hf_int s hs).sub (integrable_const _))
        (integrable_inner_of_bounded (integrable_condExp :
            Integrable (P[g s | MeasurableSpace.comap (x s) inferInstance]) P)
          (hx_sub.mono (hx_meas s hs).comap_le) (ae_of_all P fun ω ↦ hx_ball s hs ω)) ?_).trans_eq
        (integral_condExp_inner_eq_of_bounded (hx_meas s hs).comap_le (hg_int s hs) hx_sub
          (ae_of_all P fun ω ↦ hx_ball s hs ω))
      exact (htraj.2.1 s hs).mono fun ω hω ↦ by
        have hle := (Optimization.mem_subdiffOn_iff (interior_subset (hx_int_t s hs ω))).mp
          hω xStar hxStar
        rw [← neg_sub (x s ω) xStar, inner_neg_right] at hle; dsimp only [Pi.sub_apply]; linarith
    refine (Finset.sum_le_sum fun s hs ↦
      mul_le_mul_of_nonneg_left (hstep_exp s hs) (hw_nn s hs)).trans_eq ?_
    simp_rw [← integral_const_mul]; exact (integral_finsetSum (Finset.Icc 1 t) hint_terms).symm
  have hpt_bound : ∀ ω, ∑ s ∈ Finset.Icc 1 t, w s * ⟪g s ω, x s ω - xStar⟫_ℝ ≤
      R ^ 2 * w t / (2 * α t ω * β t) +
        ∑ s ∈ Finset.Icc 1 t, w s * α s ω / 2 * ‖g s ω‖ ^ 2 := fun ω ↦ by
    have hsum1 : ∑ s ∈ Finset.Icc 1 t, w s * ⟪g s ω, x s ω - xStar⟫_ℝ ≤
        ∑ s ∈ Finset.Icc 1 t, (w s / (2 * α s ω * β s)) *
          (‖x s ω - xStar‖ ^ 2 - ‖x (s + 1) ω - xStar‖ ^ 2) +
          ∑ s ∈ Finset.Icc 1 t, w s * α s ω / 2 * ‖g s ω‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun s hs ↦ (mul_le_mul_of_nonneg_left
        (stoch_step_inner_le hxStar (hα_nn s hs ω) (hc_pos.trans_le (hβ_bnd s hs).1)
          (hβ_bnd s hs).2 (hα_zero s hs ω) (htraj.2.2.1 s hs ω) (htraj.2.2.2.1 s hs ω)
          (htraj.2.2.2.2 s hs ω)) (hw_nn s hs)).trans_eq (by ring)
    have htel := sum_Icc_telescoping_bound (A := fun s ↦ w s / (2 * α s ω * β s)) ht
      (div_nonneg (hw_nn 1 (mem_Icc_one ht)) (mul_nonneg (mul_nonneg zero_le_two
        (hα_nn 1 (mem_Icc_one ht) ω)) (hc_pos.trans_le (hβ_bnd 1 (mem_Icc_one ht)).1).le))
      (fun i j hi hij hj ↦ by
        rw [show w i / (2 * α i ω * β i) = (1 / 2) * (w i / (α i ω * β i)) by ring,
          show w j / (2 * α j ω * β j) = (1 / 2) * (w j / (α j ω * β j)) by ring]
        exact mul_le_mul_of_nonneg_left ((conditionC1_iff.mp (hC1 ω)) i j hi hij hj) (by norm_num))
      (fun _ _ ↦ sq_nonneg _) (fun s hs ↦ pow_le_pow_left₀ (norm_nonneg _) (hx_ball s hs ω) 2)
    linarith [show w t / (2 * α t ω * β t) * R ^ 2 = R ^ 2 * w t / (2 * α t ω * β t) by ring]
  exact ⟨hx_int, (integral_glidingErgodicAvg_sub_le hmin hf hw_nn hw_sum hx_int_t hx_meas
    hf_int).trans (mul_le_mul_of_nonneg_left (hsum_in_int.trans (integral_mono_ae
    (integrable_finsetSum (Finset.Icc 1 t) hint_terms)
    (stoch_weighted_rhs_integrable R halpha_g_int halpha_t_int) (ae_of_all P hpt_bound)))
    (inv_nonneg.mpr hw_sum.le))⟩

private lemma stoch_detStep_weighted_le {X : Set H} {f : H → ℝ} {xStar : H} (R L : ℝ) {c : ℝ}
    {t : ℕ} {w α β : ℕ → ℝ} {x y z g : ℕ → Ω → H} (hclosed : IsClosed X) (hf : ConvexOn ℝ X f)
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar) (hX_ball : X ⊆ Metric.closedBall xStar R)
    (ht : 1 ≤ t) (hw_nn : ∀ s ∈ Finset.Icc 1 t, 0 ≤ w s) (hw_sum : 0 < ∑ s ∈ Finset.Icc 1 t, w s)
    (hα_pos : ∀ s ∈ Finset.Icc 1 t, 0 < α s) (hC1 : ConditionC1 t w α β)
    (hC2 : ConditionC2Plus t c β)
    (htraj : IsStochSubgradGlidingTraj P X f t (fun s _ ↦ α s) (fun s _ ↦ β s) x y z g)
    (hx1 : ∀ ω, x 1 ω ∈ interior X) (hx_meas : ∀ s ∈ Finset.Icc 1 t, Measurable (x s))
    (hg_lp : ∀ s ∈ Finset.Icc 1 t, MemLp (g s) 2 P)
    (hg_bdd : ∀ s ∈ Finset.Icc 1 t, ∫ ω, ‖g s ω‖ ^ 2 ∂P ≤ L ^ 2)
    (hf_int : ∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ f (x s ω)) P) :
    (∀ s ∈ Finset.Icc 1 (t + 1), ∀ ω, x s ω ∈ interior X) ∧
      (∫ ω, f (glidingErgodicAvg t w (fun s ↦ x s ω)) ∂P) - f xStar ≤
        (∑ s ∈ Finset.Icc 1 t, w s)⁻¹ *
          (R ^ 2 * w t / (2 * α t * β t) + (L ^ 2 / 2) * ∑ s ∈ Finset.Icc 1 t, w s * α s) := by
  have hgn : ∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ ‖g s ω‖ ^ 2) P := fun s hs ↦
    (memLp_two_iff_integrable_sq_norm (hg_lp s hs).aestronglyMeasurable).mp (hg_lp s hs)
  have hbase := stoch_sgm_weighted_sum hclosed hf hxStar hmin hX_ball ht hw_nn hw_sum
    (fun _ ↦ hC1) hC2 htraj hx1 (fun s hs _ ↦ (hα_pos s hs).le)
    (fun s hs _ h0 ↦ absurd h0 (hα_pos s hs).ne') hx_meas
    (fun s hs ↦ (hg_lp s hs).integrable one_le_two) hf_int
    (fun s hs ↦ (hgn s hs).const_mul _) (integrable_const _)
  refine ⟨hbase.1, hbase.2.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hw_sum.le))⟩
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun s hs ↦ (hgn s hs).const_mul _),
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_finsetSum _ fun s hs ↦ (hgn s hs).const_mul _]
  refine add_le_add_right ((Finset.sum_le_sum (g := fun s ↦ (L ^ 2 / 2) * (w s * α s))
    fun s hs ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm) _
  rw [integral_const_mul]; exact (mul_le_mul_of_nonneg_left (hg_bdd s hs)
    (div_nonneg (mul_nonneg (hw_nn s hs) (hα_pos s hs).le) zero_le_two)).trans_eq (by ring)

private lemma stoch_adaptiveStep_weighted_le {X : Set H} {f : H → ℝ} {xStar : H} {R c a : ℝ}
    {t : ℕ} {w β : ℕ → ℝ} {x y z g : ℕ → Ω → H} (hclosed : IsClosed X) (hf : ConvexOn ℝ X f)
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar) (hX_ball : X ⊆ Metric.closedBall xStar R)
    (ht : 1 ≤ t) (hR : 0 < R) (ha1 : a ≤ 1) (hw_nn : ∀ s ∈ Finset.Icc 1 t, 0 ≤ w s)
    (hw_sum : 0 < ∑ s ∈ Finset.Icc 1 t, w s)
    (hC1 : ∀ ω, ConditionC1 t w (fun s ↦ adaptiveSubgradStep R a (fun j ↦ g j ω) s) β)
    (hC2 : ConditionC2Plus t c β)
    (htraj : IsStochSubgradGlidingTraj P X f t
      (fun s ω ↦ adaptiveSubgradStep R a (fun j ↦ g j ω) s) (fun s _ ↦ β s) x y z g)
    (hx1 : ∀ ω, x 1 ω ∈ interior X) (hx_meas : ∀ s ∈ Finset.Icc 1 t, Measurable (x s))
    (hg_meas : ∀ s ∈ Finset.Icc 1 t, AEStronglyMeasurable (g s) P)
    (hsup_int : Integrable (fun ω ↦
      (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s ω‖)) P)
    (hf_int : ∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ f (x s ω)) P) :
    (∀ s ∈ Finset.Icc 1 (t + 1), ∀ ω, x s ω ∈ interior X) ∧
      (∫ ω, f (glidingErgodicAvg t w (fun s ↦ x s ω)) ∂P) - f xStar ≤
        (∑ s ∈ Finset.Icc 1 t, w s)⁻¹ *
          (R / 2 * (w t * Real.sqrt t / β t + ∑ s ∈ Finset.Icc 1 t, w s / Real.sqrt s) *
            ∫ ω, (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s ω‖) ∂P) := by
  obtain ⟨hc_pos, hβ_bnd⟩ := conditionC2Plus_iff.mp hC2
  let M : Ω → ℝ := fun ω ↦ (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s ω‖)
  have hM_nn : ∀ ω, 0 ≤ M ω :=
    fun ω ↦ (norm_nonneg (g 1 ω)).trans (Finset.le_sup' (fun s ↦ ‖g s ω‖) (mem_Icc_one ht))
  have hG0_g0 : ∀ (s : ℕ), 1 ≤ s → ∀ ω, adaptiveSubgradG a (fun j ↦ g j ω) s = 0 → g s ω = 0 :=
    fun s hs ω hG0 ↦ norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left (by
      simpa [hG0] using le_adaptiveSubgradG a (fun j ↦ g j ω) hs le_rfl)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hs) _)) (norm_nonneg _))
  have hα_nn : ∀ s ∈ Finset.Icc 1 t, ∀ ω, 0 ≤ adaptiveSubgradStep R a (fun j ↦ g j ω) s :=
    fun s _ ω ↦ by
      rw [adaptiveSubgradStep_def]; positivity [adaptiveSubgradG_nonneg a (fun j ↦ g j ω) s]
  have hα_zero : ∀ s ∈ Finset.Icc 1 t, ∀ ω,
      adaptiveSubgradStep R a (fun j ↦ g j ω) s = 0 → g s ω = 0 := fun s hs ω h0 ↦ by
    rw [adaptiveSubgradStep_def, div_eq_zero_iff] at h0
    rcases h0 with hR0 | hden; · linarith
    rcases mul_eq_zero.mp hden with hG0 | hpow0
    · exact hG0_g0 s (Finset.mem_Icc.mp hs).1 ω hG0
    · exact absurd hpow0 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1) _).ne'
  have hα_mul : ∀ s ∈ Finset.Icc 1 t, ∀ ω,
      adaptiveSubgradStep R a (fun j ↦ g j ω) s * ‖g s ω‖ ^ 2 ≤ R / Real.sqrt s * M ω :=
    fun s hs ω ↦ by
      have hs1 := (Finset.mem_Icc.mp hs).1
      rcases eq_or_lt_of_le (adaptiveSubgradG_nonneg a (fun j ↦ g j ω) s) with hG0 | hGpos
      · rw [hG0_g0 s hs1 ω hG0.symm, norm_zero, sq, mul_zero, mul_zero]; positivity [hM_nn ω]
      · rw [show adaptiveSubgradStep R a (fun j ↦ g j ω) s * ‖g s ω‖ ^ 2 =
          (adaptiveSubgradStep R a (fun j ↦ g j ω) s * ‖g s ω‖) * ‖g s ω‖ by ring]
        exact (mul_le_mul_of_nonneg_right (adaptiveSubgradStep_mul_norm_le hR.le _ hs1 hGpos)
          (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ ‖g j ω‖) hs) (by positivity))
  have hα_g_int : ∀ s ∈ Finset.Icc 1 t,
      Integrable (fun ω ↦ adaptiveSubgradStep R a (fun j ↦ g j ω) s * ‖g s ω‖ ^ 2) P :=
    fun s hs ↦ Integrable.mono' (hsup_int.const_mul (R / Real.sqrt s)) (by
      simp_rw [adaptiveSubgradStep_def]; exact ((aemeasurable_const.div
        ((aestronglyMeasurable_adaptiveSubgradG a hg_meas hs).aemeasurable.mul
        aemeasurable_const)).aestronglyMeasurable).mul (((hg_meas s hs).norm).pow 2))
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hα_nn s hs ω) (sq_nonneg _))]; exact hα_mul s hs ω)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hinv_eq : ∀ ω, (adaptiveSubgradStep R a (fun j ↦ g j ω) t)⁻¹ =
      adaptiveSubgradG a (fun j ↦ g j ω) t * (t : ℝ) ^ (a / 2) / R :=
    fun ω ↦ by rw [adaptiveSubgradStep_def, inv_div]
  have hinv_bnd : ∀ ω, (adaptiveSubgradStep R a (fun j ↦ g j ω) t)⁻¹ ≤
      (Real.sqrt t / R) * M ω := fun ω ↦ by
    rw [hinv_eq ω]
    have hpow : (t : ℝ) ^ ((1 - a) / 2) * (t : ℝ) ^ (a / 2) = Real.sqrt t := by
      rw [← Real.rpow_add ht_pos, Real.sqrt_eq_rpow]; congr 1; ring
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (adaptiveSubgradG_le_of_le
      (M := M ω) ha1 (fun j ↦ g j ω) ht fun j hj ↦ Finset.le_sup' (fun k ↦ ‖g k ω‖) hj)
      (by positivity)) hR.le).trans_eq (by rw [mul_assoc, hpow]; ring)
  have hα_t_int : Integrable (fun ω ↦ (adaptiveSubgradStep R a (fun j ↦ g j ω) t)⁻¹) P :=
    Integrable.mono' (hsup_int.const_mul (Real.sqrt t / R)) (by simp_rw [hinv_eq]; exact
      (((aestronglyMeasurable_adaptiveSubgradG a hg_meas (mem_Icc_top ht)).aemeasurable.mul
        aemeasurable_const).div_const R).aestronglyMeasurable) (ae_of_all P fun ω ↦ by
        have hGnn := adaptiveSubgradG_nonneg a (fun j ↦ g j ω) t
        rw [Real.norm_of_nonneg (by rw [hinv_eq]; positivity)]; exact hinv_bnd ω)
  have hbase := stoch_sgm_weighted_sum hclosed hf hxStar hmin hX_ball ht hw_nn hw_sum hC1 hC2
    htraj hx1 hα_nn hα_zero hx_meas (fun s hs ↦ Integrable.mono' hsup_int (hg_meas s hs)
      (ae_of_all P fun ω ↦ Finset.le_sup' (fun j ↦ ‖g j ω‖) hs)) hf_int hα_g_int hα_t_int
  have hβt_pos : 0 < β t := hc_pos.trans_le (hβ_bnd t (mem_Icc_top ht)).1
  have hint_le := integral_mono_ae (stoch_weighted_rhs_integrable R hα_g_int hα_t_int)
    (hsup_int.const_mul (R / 2 * (w t * Real.sqrt t / β t + ∑ s ∈ Finset.Icc 1 t,
      w s / Real.sqrt s))) (ae_of_all P fun ω ↦ by
      have h1 : R ^ 2 * w t / (2 * adaptiveSubgradStep R a (fun j ↦ g j ω) t * β t) ≤
          R / 2 * (w t * Real.sqrt t / β t) * M ω :=
        (mul_le_mul_of_nonneg_left (hinv_bnd ω) (div_nonneg (mul_nonneg (sq_nonneg R)
          (hw_nn t (mem_Icc_top ht))) (mul_nonneg zero_le_two hβt_pos.le))).trans_eq' (by ring)
          |>.trans_eq (by field_simp [hR.ne', hβt_pos.ne'])
      have h2 : ∑ s ∈ Finset.Icc 1 t, w s * adaptiveSubgradStep R a (fun j ↦ g j ω) s / 2 *
            ‖g s ω‖ ^ 2 ≤ R / 2 * (∑ s ∈ Finset.Icc 1 t, w s / Real.sqrt s) * M ω := by
        refine (Finset.sum_le_sum fun s hs ↦ ?_).trans_eq
          (by rw [← Finset.sum_mul, ← Finset.mul_sum])
        exact (mul_le_mul_of_nonneg_left (hα_mul s hs ω) (div_nonneg (hw_nn s hs)
          zero_le_two)).trans_eq' (by ring) |>.trans_eq (by ring)
      exact (add_le_add h1 h2).trans_eq (by dsimp only; ring))
  rw [integral_const_mul] at hint_le
  exact ⟨hbase.1, hbase.2.trans (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hw_sum.le))⟩

/-- **Theorem 5.1 (Case 1, `\eqref{WeakConvergence4}`, repaired with `x 1 ω ∈ interior X`)**. -/
theorem thm5_case1 {X : Set H} {f : H → ℝ} {xStar : H} {R L c w₀ : ℝ} {t : ℕ} {β : ℕ → ℝ}
    {x y z g : ℕ → Ω → H} (hclosed : IsClosed X) (hf : ConvexOn ℝ X f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hX_ball : X ⊆ Metric.closedBall xStar R) (ht : 1 ≤ t)
    (hR : 0 < R) (hL : 0 < L) (hw₀ : 0 < w₀)
    (hC1 : ConditionC1 t (fun _ ↦ w₀) (constSubgradStep R L t) β) (hC2 : ConditionC2Plus t c β)
    (htraj : IsStochSubgradGlidingTraj P X f t (fun s _ ↦ constSubgradStep R L t s)
      (fun s _ ↦ β s) x y z g) (hx1 : ∀ ω, x 1 ω ∈ interior X)
    (hx_meas : ∀ s ∈ Finset.Icc 1 t, Measurable (x s))
    (hg_lp : ∀ s ∈ Finset.Icc 1 t, MemLp (g s) 2 P)
    (hg_bdd : ∀ s ∈ Finset.Icc 1 t, ∫ ω, ‖g s ω‖ ^ 2 ∂P ≤ L ^ 2)
    (hf_int : ∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ f (x s ω)) P) :
    (∀ s ∈ Finset.Icc 1 (t + 1), ∀ ω, x s ω ∈ interior X) ∧
      (∫ ω, f ((t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, x s ω) ∂P) - f xStar ≤
        R * L / (c * Real.sqrt t) := by
  obtain ⟨hc_pos, hβ_bnd⟩ := conditionC2Plus_iff.mp hC2
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hw_sum : ∑ _s ∈ Finset.Icc 1 t, w₀ = (t : ℝ) * w₀ := by
    rw [Finset.sum_const, Nat.card_Icc, show t + 1 - 1 = t by omega, nsmul_eq_mul]
  have hw_pos : 0 < ∑ _s ∈ Finset.Icc 1 t, w₀ := hw_sum ▸ mul_pos ht_pos hw₀
  have hbase := stoch_detStep_weighted_le R L hclosed hf hxStar hmin hX_ball ht
    (fun _ _ ↦ hw₀.le) hw_pos (fun _ _ ↦ by rw [constSubgradStep_def]; positivity)
    hC1 hC2 htraj hx1 hx_meas hg_lp hg_bdd hf_int
  refine ⟨hbase.1, ?_⟩; simp_rw [← glidingErgodicAvg_const hw₀.ne' t (fun s ↦ x s _)]
  refine hbase.2.trans ?_
  have hβt : β t ≠ 0 := (hc_pos.trans_le (hβ_bnd t (mem_Icc_top ht)).1).ne'
  have hbrac : w₀ / β t + w₀ ≤ w₀ / c + w₀ / c := add_le_add
    (div_le_div_of_nonneg_left hw₀.le hc_pos (hβ_bnd t (mem_Icc_top ht)).1)
    ((le_div_iff₀ hc_pos).mpr (mul_le_of_le_one_right hw₀.le (c2p_c_le_one ht hC2)))
  rw [show (L ^ 2 / 2) * ∑ _s ∈ Finset.Icc 1 t, w₀ * constSubgradStep R L t _s =
      R * L * Real.sqrt t / 2 * w₀ by
      simp_rw [constSubgradStep_def]; rw [Finset.sum_const, Nat.card_Icc, show t + 1 - 1 = t by
        omega, nsmul_eq_mul]; field_simp [hL.ne', (Real.sqrt_pos.mpr ht_pos).ne']
      exact (Real.sq_sqrt ht_pos.le).symm,
    show R ^ 2 * w₀ / (2 * constSubgradStep R L t t * β t) = R * L * Real.sqrt t / 2 * (w₀ / β t)
      by rw [constSubgradStep_def]; field_simp [hR.ne', hL.ne', hβt], ← mul_add]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbrac (by positivity))
    (inv_nonneg.mpr hw_pos.le)).trans_eq ?_
  rw [hw_sum]; field_simp [hw₀.ne', ht_pos.ne', hc_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne']
  nlinarith [Real.mul_self_sqrt ht_pos.le]

/-- **Theorem 5.1 (Case 2, `\eqref{WeakConvergence5}`, repaired with `x 1 ω ∈ interior X`)**,
generalized to arbitrary `k : ℝ` since `(C1)` is assumed directly. -/
theorem thm5_case2 {X : Set H} {f : H → ℝ} {xStar : H} {R L c k : ℝ} {t : ℕ} {β : ℕ → ℝ}
    {x y z g : ℕ → Ω → H} (hclosed : IsClosed X) (hf : ConvexOn ℝ X f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hX_ball : X ⊆ Metric.closedBall xStar R) (ht : 1 ≤ t)
    (hR : 0 < R) (hL : 0 < L)
    (hC1 : ConditionC1 t (fun s ↦ (s : ℝ) ^ (k / 2)) (timeVaryingSubgradStep R L) β)
    (hC2 : ConditionC2Plus t c β)
    (htraj : IsStochSubgradGlidingTraj P X f t (fun s _ ↦ timeVaryingSubgradStep R L s)
      (fun s _ ↦ β s) x y z g) (hx1 : ∀ ω, x 1 ω ∈ interior X)
    (hx_meas : ∀ s ∈ Finset.Icc 1 t, Measurable (x s))
    (hg_lp : ∀ s ∈ Finset.Icc 1 t, MemLp (g s) 2 P)
    (hg_bdd : ∀ s ∈ Finset.Icc 1 t, ∫ ω, ‖g s ω‖ ^ 2 ∂P ≤ L ^ 2)
    (hf_int : ∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ f (x s ω)) P) :
    (∀ s ∈ Finset.Icc 1 (t + 1), ∀ ω, x s ω ∈ interior X) ∧
      (∫ ω, f (glidingErgodicAvg t (fun s ↦ (s : ℝ) ^ (k / 2)) (fun s ↦ x s ω)) ∂P) -
          f xStar ≤
        ((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
          (2 * c * ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (k / 2)) * (R * L) := by
  obtain ⟨hc_pos, hβ_bnd⟩ := conditionC2Plus_iff.mp hC2
  obtain ⟨hw_nn, hw_sum⟩ := stoch_power_weight_facts ht k
  have hbase := stoch_detStep_weighted_le R L hclosed hf hxStar hmin hX_ball ht hw_nn hw_sum
    (fun s hs ↦ by
      have : (0 : ℝ) < s := Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1
      rw [timeVaryingSubgradStep_def]; positivity) hC1 hC2 htraj hx1 hx_meas hg_lp hg_bdd hf_int
  refine ⟨hbase.1, hbase.2.trans ?_⟩
  rw [stoch_timeVarying_rhs_eq hR hL (fun s ↦ (s : ℝ) ^ (k / 2))
    (hc_pos.trans_le (hβ_bnd t (mem_Icc_top ht)).1).ne']
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (stoch_ergodic_power_factor_le
    (k := k) ht hC2) (by positivity : 0 ≤ R * L / 2)) (inv_nonneg.mpr hw_sum.le)).trans_eq
    (by ring)

/-- **Theorem 5.1 (Case 3, `\eqref{WeakConvergence6}`, repaired with `x 1 ω ∈ interior X`)**,
generalized to `a ≤ 1` and arbitrary `k : ℝ` since `(C1)` is assumed directly. -/
theorem thm5_case3 {X : Set H} {f : H → ℝ} {xStar : H} {R c a k : ℝ} {t : ℕ} {β : ℕ → ℝ}
    {x y z g : ℕ → Ω → H} (hclosed : IsClosed X) (hf : ConvexOn ℝ X f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hX_ball : X ⊆ Metric.closedBall xStar R) (ht : 1 ≤ t)
    (hR : 0 < R) (ha1 : a ≤ 1)
    (hC1 : ∀ ω, ConditionC1 t (fun s ↦ (s : ℝ) ^ (k / 2))
      (fun s ↦ adaptiveSubgradStep R a (fun j ↦ g j ω) s) β) (hC2 : ConditionC2Plus t c β)
    (htraj : IsStochSubgradGlidingTraj P X f t
      (fun s ω ↦ adaptiveSubgradStep R a (fun j ↦ g j ω) s) (fun s _ ↦ β s) x y z g)
    (hx1 : ∀ ω, x 1 ω ∈ interior X) (hx_meas : ∀ s ∈ Finset.Icc 1 t, Measurable (x s))
    (hg_meas : ∀ s ∈ Finset.Icc 1 t, AEStronglyMeasurable (g s) P)
    (hsup_int : Integrable (fun ω ↦
      (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s ω‖)) P)
    (hf_int : ∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ f (x s ω)) P) :
    (∀ s ∈ Finset.Icc 1 (t + 1), ∀ ω, x s ω ∈ interior X) ∧
      (∫ ω, f (glidingErgodicAvg t (fun s ↦ (s : ℝ) ^ (k / 2)) (fun s ↦ x s ω)) ∂P) -
          f xStar ≤
        ((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
          (2 * c * ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (k / 2)) * R *
            ∫ ω, (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s ω‖) ∂P := by
  obtain ⟨hw_nn, hw_sum⟩ := stoch_power_weight_facts ht k
  have hbase := stoch_adaptiveStep_weighted_le hclosed hf hxStar hmin hX_ball ht hR ha1
    hw_nn hw_sum hC1 hC2 htraj hx1 hx_meas hg_meas hsup_int hf_int
  exact ⟨hbase.1, hbase.2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (stoch_ergodic_power_factor_le (k := k) ht hC2)
      (by positivity : 0 ≤ R / 2)) (integral_sup'_norm_nonneg ht g))
    (inv_nonneg.mpr hw_sum.le)).trans_eq (by ring))⟩

/-- **Theorem 5.1 (`\label{thm5}`, repaired with `x 1 ω ∈ interior X`)**:
combined statement of Cases (1)--(3) under `(C1)` and `(C2+)` (generalizing Cases (2)--(3) to
arbitrary `k : ℝ` and `a ≤ 1`). -/
theorem thm5_stoch_gliding_design {X : Set H} {f : H → ℝ} {xStar : H} {R c : ℝ} {t : ℕ}
    {β : ℕ → ℝ} (hclosed : IsClosed X) (hf : ConvexOn ℝ X f) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hX_ball : X ⊆ Metric.closedBall xStar R) (ht : 1 ≤ t)
    (hR : 0 < R) (hC2 : ConditionC2Plus t c β) :
    (∀ (L w₀ : ℝ) (x y z g : ℕ → Ω → H), 0 < L → 0 < w₀ →
        ConditionC1 t (fun _ ↦ w₀) (constSubgradStep R L t) β →
        IsStochSubgradGlidingTraj P X f t (fun s _ ↦ constSubgradStep R L t s)
          (fun s _ ↦ β s) x y z g → (∀ ω, x 1 ω ∈ interior X) →
        (∀ s ∈ Finset.Icc 1 t, Measurable (x s)) → (∀ s ∈ Finset.Icc 1 t, MemLp (g s) 2 P) →
        (∀ s ∈ Finset.Icc 1 t, ∫ ω, ‖g s ω‖ ^ 2 ∂P ≤ L ^ 2) →
        (∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ f (x s ω)) P) →
        (∀ s ∈ Finset.Icc 1 (t + 1), ∀ ω, x s ω ∈ interior X) ∧
          (∫ ω, f ((t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, x s ω) ∂P) - f xStar ≤
            R * L / (c * Real.sqrt t)) ∧
      (∀ (L k : ℝ) (x y z g : ℕ → Ω → H), 0 < L →
        ConditionC1 t (fun s ↦ (s : ℝ) ^ (k / 2)) (timeVaryingSubgradStep R L) β →
        IsStochSubgradGlidingTraj P X f t (fun s _ ↦ timeVaryingSubgradStep R L s)
          (fun s _ ↦ β s) x y z g → (∀ ω, x 1 ω ∈ interior X) →
        (∀ s ∈ Finset.Icc 1 t, Measurable (x s)) → (∀ s ∈ Finset.Icc 1 t, MemLp (g s) 2 P) →
        (∀ s ∈ Finset.Icc 1 t, ∫ ω, ‖g s ω‖ ^ 2 ∂P ≤ L ^ 2) →
        (∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ f (x s ω)) P) →
        (∀ s ∈ Finset.Icc 1 (t + 1), ∀ ω, x s ω ∈ interior X) ∧
          (∫ ω, f (glidingErgodicAvg t (fun s ↦ (s : ℝ) ^ (k / 2)) (fun s ↦ x s ω)) ∂P) -
              f xStar ≤
            ((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
              (2 * c * ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (k / 2)) * (R * L)) ∧
      (∀ (a k : ℝ) (x y z g : ℕ → Ω → H), a ≤ 1 →
        (∀ ω, ConditionC1 t (fun s ↦ (s : ℝ) ^ (k / 2))
          (fun s ↦ adaptiveSubgradStep R a (fun j ↦ g j ω) s) β) →
        IsStochSubgradGlidingTraj P X f t
          (fun s ω ↦ adaptiveSubgradStep R a (fun j ↦ g j ω) s) (fun s _ ↦ β s) x y z g →
        (∀ ω, x 1 ω ∈ interior X) → (∀ s ∈ Finset.Icc 1 t, Measurable (x s)) →
        (∀ s ∈ Finset.Icc 1 t, AEStronglyMeasurable (g s) P) → Integrable (fun ω ↦
          (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s ω‖)) P →
        (∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ f (x s ω)) P) →
        (∀ s ∈ Finset.Icc 1 (t + 1), ∀ ω, x s ω ∈ interior X) ∧
          (∫ ω, f (glidingErgodicAvg t (fun s ↦ (s : ℝ) ^ (k / 2)) (fun s ↦ x s ω)) ∂P) -
              f xStar ≤
            ((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
              (2 * c * ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (k / 2)) * R *
                ∫ ω, (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s ω‖) ∂P) :=
  ⟨fun _ _ _ _ _ _ hL hw₀ hC1 htraj hx1 hxm hgl hgb hfi ↦
    thm5_case1 hclosed hf hxStar hmin hX_ball ht hR hL hw₀ hC1 hC2 htraj hx1 hxm hgl hgb hfi,
   fun _ _ _ _ _ _ hL hC1 htraj hx1 hxm hgl hgb hfi ↦
    thm5_case2 hclosed hf hxStar hmin hX_ball ht hR hL hC1 hC2 htraj hx1 hxm hgl hgb hfi,
   fun _ _ _ _ _ _ ha1 hC1 htraj hx1 hxm hgm hsup hfi ↦
    thm5_case3 hclosed hf hxStar hmin hX_ball ht hR ha1 hC1 hC2 htraj hx1 hxm hgm hsup hfi⟩

end ConvexConvergence

/-! ### 5. Joint design eliminating `(C1)` (Theorem 5.2) -/

section JointDesign

private lemma stoch_joint_weight_facts {t : ℕ} (ht : 1 ≤ t) {c : ℝ} {β : ℕ → ℝ}
    (hC2 : ConditionC2Plus t c β) :
    0 < ∑ s ∈ Finset.Icc 1 t, β s ∧ (∑ s ∈ Finset.Icc 1 t, β s)⁻¹ * Real.sqrt t ≤
        (c * Real.sqrt t)⁻¹ ∧
      β t * Real.sqrt t / β t + ∑ s ∈ Finset.Icc 1 t, β s / Real.sqrt s ≤ 3 * Real.sqrt t := by
  obtain ⟨hc_pos, hβ_bnd⟩ := conditionC2Plus_iff.mp hC2
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hβ_lb : c * (t : ℝ) ≤ ∑ s ∈ Finset.Icc 1 t, β s := by
    have h := Finset.sum_le_sum fun s hs ↦ (hβ_bnd s hs).1
    rwa [Finset.sum_const, Nat.card_Icc, show t + 1 - 1 = t by omega, nsmul_eq_mul, mul_comm] at h
  have hsum_sqrt : ∑ s ∈ Finset.Icc 1 t, β s / Real.sqrt s ≤ 2 * Real.sqrt t :=
    (Finset.sum_le_sum fun s hs ↦ div_le_div_of_nonneg_right (hβ_bnd s hs).2.le
      (Real.sqrt_nonneg _)).trans (sum_Icc_inv_sqrt_le_two_sqrt t)
  refine ⟨(mul_pos hc_pos ht_pos).trans_le hβ_lb, (mul_le_mul_of_nonneg_right (inv_anti₀
    (mul_pos hc_pos ht_pos) hβ_lb) (Real.sqrt_nonneg _)).trans_eq (by
    field_simp [hc_pos.ne', ht_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne']; exact Real.sq_sqrt
      ht_pos.le), ?_⟩
  rw [mul_div_cancel_left₀ _ (hc_pos.trans_le (hβ_bnd t (mem_Icc_top ht)).1).ne']; linarith

private lemma stoch_c1_joint_adaptive {H : Type*} [NormedAddCommGroup H] {t : ℕ} {R a : ℝ}
    (hR : 0 < R) (ha0 : 0 ≤ a) (g : ℕ → H) {β : ℕ → ℝ}
    (hβ_ne : ∀ s ∈ Finset.Icc 1 t, β s ≠ 0) : ConditionC1 t β (adaptiveSubgradStep R a g) β := by
  rw [conditionC1_iff]; intro i j hi hij hj
  rw [div_mul_cancel_right₀ (hβ_ne i (Finset.mem_Icc.mpr ⟨hi, hij.trans hj⟩)),
    div_mul_cancel_right₀ (hβ_ne j (Finset.mem_Icc.mpr ⟨hi.trans hij, hj⟩)),
    adaptiveSubgradStep_def, adaptiveSubgradStep_def, inv_div, inv_div]
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  exact div_le_div_of_nonneg_right (mul_le_mul (adaptiveSubgradG_mono a g hi hij)
    (Real.rpow_le_rpow hi_pos.le (Nat.cast_le.mpr hij) (by linarith))
    (Real.rpow_nonneg hi_pos.le _) (adaptiveSubgradG_nonneg _ _ _)) hR.le

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
include mΩ P H

/-- **Theorem 5.2 (Case 1, `\eqref{WeakConvergence5pd}`)**:
under `(C2+)` and `x 1 ω ∈ interior X`, setting ergodic weights `w s = β s` with
`constSubgradStep R L t` satisfies `(C1)` automatically and gives bound `R * L / (c * √t)`. -/
theorem cor_joint_design1_case1 {X : Set H} {f : H → ℝ} {xStar : H} {R L c : ℝ} {t : ℕ}
    {β : ℕ → ℝ} {x y z g : ℕ → Ω → H} (hclosed : IsClosed X) (hf : ConvexOn ℝ X f)
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar) (hX_ball : X ⊆ Metric.closedBall xStar R)
    (ht : 1 ≤ t) (hR : 0 < R) (hL : 0 < L) (hC2 : ConditionC2Plus t c β)
    (htraj : IsStochSubgradGlidingTraj P X f t (fun s _ ↦ constSubgradStep R L t s)
      (fun s _ ↦ β s) x y z g) (hx1 : ∀ ω, x 1 ω ∈ interior X)
    (hx_meas : ∀ s ∈ Finset.Icc 1 t, Measurable (x s))
    (hg_lp : ∀ s ∈ Finset.Icc 1 t, MemLp (g s) 2 P)
    (hg_bdd : ∀ s ∈ Finset.Icc 1 t, ∫ ω, ‖g s ω‖ ^ 2 ∂P ≤ L ^ 2)
    (hf_int : ∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ f (x s ω)) P) :
    (∀ s ∈ Finset.Icc 1 (t + 1), ∀ ω, x s ω ∈ interior X) ∧
      (∫ ω, f (glidingErgodicAvg t β (fun s ↦ x s ω)) ∂P) - f xStar ≤
        R * L / (c * Real.sqrt t) := by
  obtain ⟨hc_pos, hβ_bnd⟩ := conditionC2Plus_iff.mp hC2
  obtain ⟨hsum_pos, hinv_sqrt, _⟩ := stoch_joint_weight_facts ht hC2
  have hβ_pos : ∀ s ∈ Finset.Icc 1 t, 0 < β s := fun s hs ↦ hc_pos.trans_le (hβ_bnd s hs).1
  have hC1 : ConditionC1 t β (constSubgradStep R L t) β :=
    conditionC1_iff.mpr fun i j hi hij hj ↦ by
      rw [constSubgradStep_def, constSubgradStep_def,
        div_mul_cancel_right₀ (hβ_pos i (Finset.mem_Icc.mpr ⟨hi, hij.trans hj⟩)).ne',
        div_mul_cancel_right₀ (hβ_pos j (Finset.mem_Icc.mpr ⟨hi.trans hij, hj⟩)).ne']
  have hbase := stoch_detStep_weighted_le R L hclosed hf hxStar hmin hX_ball ht
    (fun s hs ↦ (hβ_pos s hs).le) hsum_pos (fun _ _ ↦ by rw [constSubgradStep_def]; positivity)
    hC1 hC2 htraj hx1 hx_meas hg_lp hg_bdd hf_int
  refine ⟨hbase.1, hbase.2.trans ?_⟩
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hsum_le : ∑ s ∈ Finset.Icc 1 t, β s ≤ t := by
    simpa [Nat.card_Icc, show t + 1 - 1 = t by omega] using
      Finset.sum_le_sum fun s hs ↦ (hβ_bnd s hs).2.le
  have h1 : R ^ 2 * β t / (2 * constSubgradStep R L t t * β t) = R * L * Real.sqrt t / 2 := by
    rw [constSubgradStep_def]; field_simp [hR.ne', hL.ne', (hβ_pos t (mem_Icc_top ht)).ne']
  have h2 : (L ^ 2 / 2) * ∑ s ∈ Finset.Icc 1 t, β s * constSubgradStep R L t s ≤
      R * L * Real.sqrt t / 2 := by
    simp_rw [constSubgradStep_def]; rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_le (by positivity))
      (by positivity)).trans_eq ?_
    field_simp [hL.ne', (Real.sqrt_pos.mpr ht_pos).ne']; exact (Real.sq_sqrt ht_pos.le).symm
  refine (mul_le_mul_of_nonneg_left (add_le_add h1.le h2) (inv_nonneg.mpr hsum_pos.le)).trans ?_
  exact (mul_le_mul_of_nonneg_left hinv_sqrt (by positivity : 0 ≤ R * L)).trans_eq' (by ring)
    |>.trans_eq (by ring)

/-- **Theorem 5.2 (Case 2, `\eqref{WeakConvergence6pd}`)**:
under `(C2+)` and `x 1 ω ∈ interior X`, setting ergodic weights `w s = β s` with
`timeVaryingSubgradStep R L` satisfies `(C1)` automatically and gives bound `3RL / (2 c √t)`. -/
theorem cor_joint_design1_case2 {X : Set H} {f : H → ℝ} {xStar : H} {R L c : ℝ} {t : ℕ}
    {β : ℕ → ℝ} {x y z g : ℕ → Ω → H} (hclosed : IsClosed X) (hf : ConvexOn ℝ X f)
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar) (hX_ball : X ⊆ Metric.closedBall xStar R)
    (ht : 1 ≤ t) (hR : 0 < R) (hL : 0 < L) (hC2 : ConditionC2Plus t c β)
    (htraj : IsStochSubgradGlidingTraj P X f t (fun s _ ↦ timeVaryingSubgradStep R L s)
      (fun s _ ↦ β s) x y z g) (hx1 : ∀ ω, x 1 ω ∈ interior X)
    (hx_meas : ∀ s ∈ Finset.Icc 1 t, Measurable (x s))
    (hg_lp : ∀ s ∈ Finset.Icc 1 t, MemLp (g s) 2 P)
    (hg_bdd : ∀ s ∈ Finset.Icc 1 t, ∫ ω, ‖g s ω‖ ^ 2 ∂P ≤ L ^ 2)
    (hf_int : ∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ f (x s ω)) P) :
    (∀ s ∈ Finset.Icc 1 (t + 1), ∀ ω, x s ω ∈ interior X) ∧
      (∫ ω, f (glidingErgodicAvg t β (fun s ↦ x s ω)) ∂P) - f xStar ≤
        3 * R * L / (2 * c * Real.sqrt t) := by
  obtain ⟨hc_pos, hβ_bnd⟩ := conditionC2Plus_iff.mp hC2
  obtain ⟨hsum_pos, hinv_sqrt, hbrac⟩ := stoch_joint_weight_facts ht hC2
  have hβ_pos : ∀ s ∈ Finset.Icc 1 t, 0 < β s := fun s hs ↦ hc_pos.trans_le (hβ_bnd s hs).1
  have hC1 : ConditionC1 t β (timeVaryingSubgradStep R L) β :=
    conditionC1_iff.mpr fun i j hi hij hj ↦ by
      rw [div_mul_cancel_right₀ (hβ_pos i (Finset.mem_Icc.mpr ⟨hi, hij.trans hj⟩)).ne',
        div_mul_cancel_right₀ (hβ_pos j (Finset.mem_Icc.mpr ⟨hi.trans hij, hj⟩)).ne',
        timeVaryingSubgradStep_def, timeVaryingSubgradStep_def, inv_div, inv_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hij)) hL.le) hR.le
  have hbase := stoch_detStep_weighted_le R L hclosed hf hxStar hmin hX_ball ht
    (fun s hs ↦ (hβ_pos s hs).le) hsum_pos (fun s hs ↦ by
      have : (0 : ℝ) < s := Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1
      rw [timeVaryingSubgradStep_def]; positivity) hC1 hC2 htraj hx1 hx_meas hg_lp hg_bdd hf_int
  refine ⟨hbase.1, hbase.2.trans ?_⟩
  rw [stoch_timeVarying_rhs_eq hR hL β (hβ_pos t (mem_Icc_top ht)).ne']
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbrac (by positivity))
    (inv_nonneg.mpr hsum_pos.le)).trans ?_
  exact (mul_le_mul_of_nonneg_left hinv_sqrt (by positivity : 0 ≤ 3 * R * L / 2)).trans_eq'
    (by ring) |>.trans_eq (by ring)

/-- **Theorem 5.2 (Case 3, `\eqref{WeakConvergence7pd}`)**:
under `(C2+)` and `x 1 ω ∈ interior X`, setting ergodic weights `w s = β s` with
`adaptiveSubgradStep R a` (`a ∈ [0, 1]`) satisfies `(C1)` automatically (uniformly including
`G_s = 0`) and yields `3R / (2 c √t) * 𝔼[max_{s ≤ t} ‖g s‖]`. -/
theorem cor_joint_design1_case3 {X : Set H} {f : H → ℝ} {xStar : H} {R c a : ℝ} {t : ℕ}
    {β : ℕ → ℝ} {x y z g : ℕ → Ω → H} (hclosed : IsClosed X) (hf : ConvexOn ℝ X f)
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar) (hX_ball : X ⊆ Metric.closedBall xStar R)
    (ht : 1 ≤ t) (hR : 0 < R) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hC2 : ConditionC2Plus t c β)
    (htraj : IsStochSubgradGlidingTraj P X f t
      (fun s ω ↦ adaptiveSubgradStep R a (fun j ↦ g j ω) s) (fun s _ ↦ β s) x y z g)
    (hx1 : ∀ ω, x 1 ω ∈ interior X) (hx_meas : ∀ s ∈ Finset.Icc 1 t, Measurable (x s))
    (hg_meas : ∀ s ∈ Finset.Icc 1 t, AEStronglyMeasurable (g s) P)
    (hsup_int : Integrable (fun ω ↦
      (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s ω‖)) P)
    (hf_int : ∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ f (x s ω)) P) :
    (∀ s ∈ Finset.Icc 1 (t + 1), ∀ ω, x s ω ∈ interior X) ∧
      (∫ ω, f (glidingErgodicAvg t β (fun s ↦ x s ω)) ∂P) - f xStar ≤
        3 * R / (2 * c * Real.sqrt t) *
          ∫ ω, (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s ω‖) ∂P := by
  obtain ⟨hc_pos, hβ_bnd⟩ := conditionC2Plus_iff.mp hC2
  obtain ⟨hsum_pos, hinv_sqrt, hbrac⟩ := stoch_joint_weight_facts ht hC2
  have hβ_pos : ∀ s ∈ Finset.Icc 1 t, 0 < β s := fun s hs ↦ hc_pos.trans_le (hβ_bnd s hs).1
  have hbase := stoch_adaptiveStep_weighted_le hclosed hf hxStar hmin hX_ball ht hR ha1
    (fun s hs ↦ (hβ_pos s hs).le) hsum_pos
    (fun ω ↦ stoch_c1_joint_adaptive hR ha0 (fun j ↦ g j ω) fun s hs ↦ (hβ_pos s hs).ne')
    hC2 htraj hx1 hx_meas hg_meas hsup_int hf_int
  have hM_nn := integral_sup'_norm_nonneg (P := P) ht g
  refine ⟨hbase.1, hbase.2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbrac (by positivity : 0 ≤ R / 2)) hM_nn)
    (inv_nonneg.mpr hsum_pos.le)).trans ?_)⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_sqrt
    (by positivity : 0 ≤ 3 * R / 2)) hM_nn).trans_eq' (by ring) |>.trans_eq (by ring)

/-- **Theorem 5.2**:
combined joint step-size and weight design (`w s = β s`) eliminating `(C1)` under `(C2+)`
and `x 1 ω ∈ interior X`. -/
theorem cor_joint_design1 {X : Set H} {f : H → ℝ} {xStar : H} {R c : ℝ} {t : ℕ} {β : ℕ → ℝ}
    (hclosed : IsClosed X) (hf : ConvexOn ℝ X f) (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hX_ball : X ⊆ Metric.closedBall xStar R) (ht : 1 ≤ t) (hR : 0 < R)
    (hC2 : ConditionC2Plus t c β) :
    (∀ (L : ℝ) (x y z g : ℕ → Ω → H), 0 < L →
        IsStochSubgradGlidingTraj P X f t (fun s _ ↦ constSubgradStep R L t s)
          (fun s _ ↦ β s) x y z g → (∀ ω, x 1 ω ∈ interior X) →
        (∀ s ∈ Finset.Icc 1 t, Measurable (x s)) → (∀ s ∈ Finset.Icc 1 t, MemLp (g s) 2 P) →
        (∀ s ∈ Finset.Icc 1 t, ∫ ω, ‖g s ω‖ ^ 2 ∂P ≤ L ^ 2) →
        (∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ f (x s ω)) P) →
        (∀ s ∈ Finset.Icc 1 (t + 1), ∀ ω, x s ω ∈ interior X) ∧
          (∫ ω, f (glidingErgodicAvg t β (fun s ↦ x s ω)) ∂P) - f xStar ≤
            R * L / (c * Real.sqrt t)) ∧
      (∀ (L : ℝ) (x y z g : ℕ → Ω → H), 0 < L →
        IsStochSubgradGlidingTraj P X f t (fun s _ ↦ timeVaryingSubgradStep R L s)
          (fun s _ ↦ β s) x y z g → (∀ ω, x 1 ω ∈ interior X) →
        (∀ s ∈ Finset.Icc 1 t, Measurable (x s)) → (∀ s ∈ Finset.Icc 1 t, MemLp (g s) 2 P) →
        (∀ s ∈ Finset.Icc 1 t, ∫ ω, ‖g s ω‖ ^ 2 ∂P ≤ L ^ 2) →
        (∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ f (x s ω)) P) →
        (∀ s ∈ Finset.Icc 1 (t + 1), ∀ ω, x s ω ∈ interior X) ∧
          (∫ ω, f (glidingErgodicAvg t β (fun s ↦ x s ω)) ∂P) - f xStar ≤
            3 * R * L / (2 * c * Real.sqrt t)) ∧
      (∀ (a : ℝ) (x y z g : ℕ → Ω → H), 0 ≤ a → a ≤ 1 →
        IsStochSubgradGlidingTraj P X f t
          (fun s ω ↦ adaptiveSubgradStep R a (fun j ↦ g j ω) s) (fun s _ ↦ β s) x y z g →
        (∀ ω, x 1 ω ∈ interior X) → (∀ s ∈ Finset.Icc 1 t, Measurable (x s)) →
        (∀ s ∈ Finset.Icc 1 t, AEStronglyMeasurable (g s) P) → Integrable (fun ω ↦
          (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s ω‖)) P →
        (∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ f (x s ω)) P) →
        (∀ s ∈ Finset.Icc 1 (t + 1), ∀ ω, x s ω ∈ interior X) ∧
          (∫ ω, f (glidingErgodicAvg t β (fun s ↦ x s ω)) ∂P) - f xStar ≤
            3 * R / (2 * c * Real.sqrt t) *
              ∫ ω, (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s ω‖) ∂P) :=
  ⟨fun _ _ _ _ _ hL htraj hx1 hxm hgl hgb hfi ↦
    cor_joint_design1_case1 hclosed hf hxStar hmin hX_ball ht hR hL hC2 htraj hx1 hxm hgl hgb hfi,
   fun _ _ _ _ _ hL htraj hx1 hxm hgl hgb hfi ↦
    cor_joint_design1_case2 hclosed hf hxStar hmin hX_ball ht hR hL hC2 htraj hx1 hxm hgl hgb hfi,
   fun _ _ _ _ _ ha0 ha1 htraj hx1 hxm hgm hsup hfi ↦
    cor_joint_design1_case3 hclosed hf hxStar hmin hX_ball ht hR ha0 ha1 hC2 htraj hx1 hxm hgm
      hsup hfi⟩

end JointDesign

/-! ### 6. Strongly convex stochastic ergodic convergence (Theorem 5.3) -/

section StrongConvexConvergence

private lemma strongConvexOn_subdiffOn_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} {μ : ℝ} {f : E → ℝ} (hf : StrongConvexOn X μ f)
    {x xStar g : E} (hx : x ∈ X) (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hg : g ∈ Optimization.subdiffOn X f x) (hμ : 0 < μ) :
    f x - f xStar ≤ ⟪g, x - xStar⟫_ℝ - μ / 2 * ‖x - xStar‖ ^ 2 ∧
      (μ / 2) * ‖x - xStar‖ ≤ ‖g‖ ∧ ‖f x - f xStar‖ ≤ ‖g‖ * ‖x - xStar‖ := by
  have hsub := strongConvexOn_subdiffOn_ineq hf hx hxStar hg
  rw [← neg_sub x xStar, inner_neg_right, norm_neg] at hsub
  have hin := (le_abs_self ⟪g, x - xStar⟫_ℝ).trans (abs_real_inner_le_norm g (x - xStar))
  have hfx : f xStar ≤ f x := hmin hx
  refine ⟨by linarith, ?_, ?_⟩
  · rcases eq_or_lt_of_le (norm_nonneg (x - xStar)) with hn0 | hn_pos
    · rw [← hn0, mul_zero]; exact norm_nonneg _
    · rw [sq] at hsub; exact le_of_mul_le_mul_right (by linarith) hn_pos
  · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hfx)]
    linarith [mul_nonneg (by positivity : 0 ≤ μ / 2) (sq_nonneg ‖x - xStar‖)]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
include mΩ P H

/-- **Theorem 5.3 (`\label{thm6}`, `\eqref{conver3}`)**:
under `StrongConvexOn X μ f` (`0 < μ`), `(C2+)`, `(C3)`, and `x 1 ω ∈ interior X`, every
stochastic iterate stays in `interior X` and the linearly weighted ergodic average achieves
`2 * 𝔼[max_{s ≤ t} ‖g s‖ ^ 2] / (c * μ * (t + 1))`. -/
theorem thm6_strongly_convex_stoch {X : Set H} {f : H → ℝ} {xStar : H} {μ c : ℝ} {t : ℕ}
    {α β : ℕ → ℝ} {x y z g : ℕ → Ω → H} (hclosed : IsClosed X) (hf : StrongConvexOn X μ f)
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar) (ht : 1 ≤ t) (hμ : 0 < μ)
    (hC2 : ConditionC2Plus t c β) (hC3 : ConditionC3 t μ α β)
    (htraj : IsStochSubgradGlidingTraj P X f t (fun s _ ↦ α s) (fun s _ ↦ β s) x y z g)
    (hx1 : ∀ ω, x 1 ω ∈ interior X) (hx_meas : ∀ s ∈ Finset.Icc 1 t, Measurable (x s))
    (hg_meas : ∀ s ∈ Finset.Icc 1 t, AEStronglyMeasurable (g s) P)
    (hsup_sq_int : Integrable (fun ω ↦
      ((Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s ω‖)) ^ 2) P) :
    (∀ s ∈ Finset.Icc 1 (t + 1), ∀ ω, x s ω ∈ interior X) ∧
      (∫ ω, f (glidingErgodicAvg t (fun s ↦ 2 * (s : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)))
          (fun s ↦ x s ω)) ∂P) - f xStar ≤
        2 * (∫ ω, ((Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht)
            (fun s ↦ ‖g s ω‖)) ^ 2 ∂P) / (c * μ * ((t : ℝ) + 1)) := by
  obtain ⟨hc_pos, hβ_bnd⟩ := conditionC2Plus_iff.mp hC2
  have hf_conv : ConvexOn ℝ X f := hf.convexOn fun _ ↦ by positivity
  have hx_int := stoch_mem_interior_of_c2p hclosed hf.1 hC2 htraj hx1
  have hx_int_t := fun s hs ↦ hx_int s (Finset.Icc_subset_Icc_right (Nat.le_succ t) hs)
  have hα_pos : ∀ s ∈ Finset.Icc 1 t, 0 < α s := fun s hs ↦ by
    by_contra h; push Not at h
    have hle := mul_nonpos_of_nonpos_of_nonneg h (hc_pos.trans_le (hβ_bnd s hs).1).le
    rw [conditionC3_iff.mp hC3 s hs] at hle
    linarith [div_pos zero_lt_two (mul_pos hμ (by positivity : (0 : ℝ) < s + 1))]
  have hg_lp : ∀ s ∈ Finset.Icc 1 t, MemLp (g s) 2 P := fun s hs ↦
    (memLp_two_iff_integrable_sq_norm (hg_meas s hs)).mpr
      (Integrable.mono' hsup_sq_int (((hg_meas s hs).norm).pow 2) (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (Finset.le_sup' (fun j ↦ ‖g j ω‖) hs) 2))
  have hx_lp : ∀ s ∈ Finset.Icc 1 t, MemLp (fun ω ↦ x s ω - xStar) 2 P := fun s hs ↦ by
    have hce := (hg_lp s hs).condExp one_le_two (m := MeasurableSpace.comap (x s) inferInstance)
    have hx_m : AEStronglyMeasurable (fun ω ↦ x s ω - xStar) P :=
      ((hx_meas s hs).sub measurable_const).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hx_m).mpr (Integrable.mono'
      (((memLp_two_iff_integrable_sq_norm hce.aestronglyMeasurable).mp hce).const_mul ((2 / μ) ^ 2))
      (hx_m.norm.pow 2) ((htraj.2.1 s hs).mono fun ω hω ↦ by
        have hnorm := (strongConvexOn_subdiffOn_bounds hf (interior_subset (hx_int_t s hs ω))
          hxStar hmin hω hμ).2.1
        rw [Real.norm_of_nonneg (sq_nonneg _), show ‖x s ω - xStar‖ ^ 2 =
          (2 / μ) ^ 2 * ((μ / 2) * ‖x s ω - xStar‖) ^ 2 by field_simp [hμ.ne']]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (by positivity) (norm_nonneg _)) hnorm 2) (sq_nonneg _)))
  have hf_int : ∀ s ∈ Finset.Icc 1 t, Integrable (fun ω ↦ f (x s ω)) P := fun s hs ↦ by
    have hce := (hg_lp s hs).condExp one_le_two (m := MeasurableSpace.comap (x s) inferInstance)
    have hf_sub : Integrable (fun ω ↦ f (x s ω) - f xStar) P := Integrable.mono'
      (hce.norm.integrable_mul (hx_lp s hs).norm) ((measurable_comp_of_continuousOn_interior
        hf_conv.continuousOn_interior (hx_meas s hs) (hx_int_t s hs)).sub
        measurable_const).aestronglyMeasurable ((htraj.2.1 s hs).mono fun ω hω ↦
          (strongConvexOn_subdiffOn_bounds hf (interior_subset (hx_int_t s hs ω))
            hxStar hmin hω hμ).2.2)
    exact (hf_sub.add (integrable_const (f xStar))).congr
      (ae_of_all P fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  let w : ℕ → ℝ := fun s ↦ 2 * (s : ℝ) / ((t : ℝ) * ((t : ℝ) + 1))
  have hint_avg := integral_glidingErgodicAvg_sub_le (w := w) hmin hf_conv
    (fun _ _ ↦ by dsimp [w]; positivity)
    (by dsimp [w]; rw [sum_Icc_two_mul_div_eq_one ht]; exact zero_lt_one) hx_int_t hx_meas hf_int
  rw [show ∑ s ∈ Finset.Icc 1 t, w s = 1 from sum_Icc_two_mul_div_eq_one ht, inv_one, one_mul]
    at hint_avg
  have hint_terms : ∀ s ∈ Finset.Icc 1 t,
      Integrable (fun ω ↦ (s : ℝ) * (⟪g s ω, x s ω - xStar⟫_ℝ - μ / 2 * ‖x s ω - xStar‖ ^ 2)) P :=
    fun s hs ↦ ((integrable_inner_of_memLp (hg_lp s hs) (hx_lp s hs)).sub
      (((memLp_two_iff_integrable_sq_norm (hx_lp s hs).aestronglyMeasurable).mp
        (hx_lp s hs)).const_mul (μ / 2))).const_mul (s : ℝ)
  have hsum_in_int : ∑ s ∈ Finset.Icc 1 t, (s : ℝ) * ∫ ω, (f (x s ω) - f xStar) ∂P ≤
      ∫ ω, (∑ s ∈ Finset.Icc 1 t,
        (s : ℝ) * (⟪g s ω, x s ω - xStar⟫_ℝ - μ / 2 * ‖x s ω - xStar‖ ^ 2)) ∂P := by
    have hstep_exp : ∀ s ∈ Finset.Icc 1 t, ∫ ω, (f (x s ω) - f xStar) ∂P ≤
        ∫ ω, (⟪g s ω, x s ω - xStar⟫_ℝ - μ / 2 * ‖x s ω - xStar‖ ^ 2) ∂P := fun s hs ↦ by
      have hx_sub : AEStronglyMeasurable[MeasurableSpace.comap (x s) inferInstance]
          (fun ω ↦ x s ω - xStar) P :=
        (Measurable.sub (comap_measurable (x s)) measurable_const).aestronglyMeasurable
      have hce := (hg_lp s hs).condExp one_le_two (m := MeasurableSpace.comap (x s) inferInstance)
      have hnsq := (memLp_two_iff_integrable_sq_norm (hx_lp s hs).aestronglyMeasurable).mp
        (hx_lp s hs)
      have hmono := integral_mono_ae ((hf_int s hs).sub (integrable_const _))
        ((integrable_inner_of_memLp hce (hx_lp s hs)).sub (hnsq.const_mul (μ / 2)))
        ((htraj.2.1 s hs).mono fun ω hω ↦ (strongConvexOn_subdiffOn_bounds hf
          (interior_subset (hx_int_t s hs ω)) hxStar hmin hω hμ).1)
      simp only [Pi.sub_def] at hmono
      rwa [integral_sub (integrable_inner_of_memLp hce (hx_lp s hs)) (hnsq.const_mul (μ / 2)),
        integral_condExp_inner_eq (mΩ := mΩ) (hx_meas s hs).comap_le ((hg_lp s hs).integrable
          one_le_two) hx_sub (hce.norm.integrable_mul (hx_lp s hs).norm)
          ((hg_lp s hs).norm.integrable_mul (hx_lp s hs).norm),
        ← integral_sub (integrable_inner_of_memLp (hg_lp s hs) (hx_lp s hs))
          (hnsq.const_mul (μ / 2))] at hmono
    refine (Finset.sum_le_sum fun s hs ↦
      mul_le_mul_of_nonneg_left (hstep_exp s hs) (Nat.cast_nonneg s)).trans_eq ?_
    simp_rw [← integral_const_mul]; exact (integral_finsetSum (Finset.Icc 1 t) hint_terms).symm
  let T : ℕ → Ω → ℝ := fun s ω ↦ ((s : ℝ) - 1) * (s : ℝ) * ‖x s ω - xStar‖ ^ 2
  have hpt_bound : ∀ ω, ∑ s ∈ Finset.Icc 1 t,
        (s : ℝ) * (⟪g s ω, x s ω - xStar⟫_ℝ - μ / 2 * ‖x s ω - xStar‖ ^ 2) ≤
      (c * μ)⁻¹ * (t : ℝ) *
        ((Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s ω‖)) ^ 2 := fun ω ↦ by
    have hstep_pt : ∀ s ∈ Finset.Icc 1 t,
        (s : ℝ) * (⟪g s ω, x s ω - xStar⟫_ℝ - μ / 2 * ‖x s ω - xStar‖ ^ 2) ≤
          μ / 4 * (T s ω - T (s + 1) ω) + (c * μ)⁻¹ * ‖g s ω‖ ^ 2 := fun s hs ↦ by
      have hβs_pos := hc_pos.trans_le (hβ_bnd s hs).1; have hC3s := conditionC3_iff.mp hC3 s hs
      have hgeo := stoch_step_inner_le hxStar (hα_pos s hs).le hβs_pos (hβ_bnd s hs).2
        (fun h0 ↦ absurd h0 (hα_pos s hs).ne') (htraj.2.2.1 s hs ω) (htraj.2.2.2.1 s hs ω)
        (htraj.2.2.2.2 s hs ω)
      rw [show 1 / (2 * α s * β s) = μ * ((s : ℝ) + 1) / 4 by
        rw [show 2 * α s * β s = 2 * (α s * β s) by ring, hC3s]
        field_simp [hμ.ne', (show (s : ℝ) + 1 ≠ 0 by positivity)]; norm_num] at hgeo
      have hα_le : (s : ℝ) * (α s / 2) ≤ (c * μ)⁻¹ := by
        rw [show α s = 2 / (μ * ((s : ℝ) + 1) * β s) by
          rw [← div_div, ← hC3s, mul_div_cancel_right₀ _ hβs_pos.ne'],
          show (s : ℝ) * (2 / (μ * ((s : ℝ) + 1) * β s) / 2) =
            (s : ℝ) / (μ * ((s : ℝ) + 1) * β s) by ring, ← one_div,
          div_le_div_iff₀ (mul_pos (mul_pos hμ (by positivity : (0 : ℝ) < s + 1)) hβs_pos)
            (mul_pos hc_pos hμ)]
        nlinarith [mul_nonneg (Nat.cast_nonneg s) (mul_nonneg (sub_nonneg.mpr (hβ_bnd s hs).1)
          hμ.le), mul_nonneg hβs_pos.le hμ.le]
      have htel : (s : ℝ) * ((μ * ((s : ℝ) + 1) / 4 - μ / 2) * ‖x s ω - xStar‖ ^ 2 -
            (μ * ((s : ℝ) + 1) / 4) * ‖x (s + 1) ω - xStar‖ ^ 2) =
          μ / 4 * (T s ω - T (s + 1) ω) := by dsimp [T]; push_cast; ring
      have h1 := mul_le_mul_of_nonneg_left (by linarith :
        ⟪g s ω, x s ω - xStar⟫_ℝ - μ / 2 * ‖x s ω - xStar‖ ^ 2 ≤
          (μ * ((s : ℝ) + 1) / 4 - μ / 2) * ‖x s ω - xStar‖ ^ 2 -
            (μ * ((s : ℝ) + 1) / 4) * ‖x (s + 1) ω - xStar‖ ^ 2 + (α s / 2) * ‖g s ω‖ ^ 2)
        (Nat.cast_nonneg s)
      linarith [h1, htel, mul_le_mul_of_nonneg_right hα_le (sq_nonneg ‖g s ω‖),
        show (s : ℝ) * (α s / 2 * ‖g s ω‖ ^ 2) = (s : ℝ) * (α s / 2) * ‖g s ω‖ ^ 2 by ring]
    have hT1 : T 1 ω = 0 := by dsimp [T]; norm_num
    have hTt1 : 0 ≤ T (t + 1) ω := by dsimp [T]; push_cast; rw [add_sub_cancel_right]; positivity
    have hsum_g' : ∑ s ∈ Finset.Icc 1 t, ‖g s ω‖ ^ 2 ≤ (t : ℝ) * ((Finset.Icc 1 t).sup'
        (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s ω‖)) ^ 2 := (Finset.sum_le_sum (f := fun s ↦
        ‖g s ω‖ ^ 2) (g := fun _ ↦ ((Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht)
        (fun s ↦ ‖g s ω‖)) ^ 2) fun s hs ↦ pow_le_pow_left₀ (norm_nonneg _)
        (Finset.le_sup' (fun j ↦ ‖g j ω‖) hs) 2).trans_eq
      (by rw [Finset.sum_const, Nat.card_Icc, show t + 1 - 1 = t by omega, nsmul_eq_mul])
    have hsum1 := (Finset.sum_le_sum hstep_pt).trans_eq (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_Icc_sub_succ (fun s ↦ T s ω) t])
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ μ / 4) (by linarith :
      T 1 ω - T (t + 1) ω ≤ 0), mul_le_mul_of_nonneg_left hsum_g' (inv_nonneg.mpr
      (mul_pos hc_pos hμ).le)]
  have hint_mono := integral_mono_ae (integrable_finsetSum (Finset.Icc 1 t) hint_terms)
    (hsup_sq_int.const_mul ((c * μ)⁻¹ * (t : ℝ))) (ae_of_all P hpt_bound)
  rw [integral_const_mul] at hint_mono
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hw_eq : ∑ s ∈ Finset.Icc 1 t, w s * ∫ ω, (f (x s ω) - f xStar) ∂P =
      (2 / ((t : ℝ) * ((t : ℝ) + 1))) *
        ∑ s ∈ Finset.Icc 1 t, (s : ℝ) * ∫ ω, (f (x s ω) - f xStar) ∂P := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by dsimp [w]; ring
  refine ⟨hx_int, hint_avg.trans ((hw_eq ▸ mul_le_mul_of_nonneg_left (hsum_in_int.trans hint_mono)
    (by positivity : 0 ≤ 2 / ((t : ℝ) * ((t : ℝ) + 1)))).trans_eq ?_)⟩
  field_simp [ht_pos.ne', (show (t : ℝ) + 1 ≠ 0 by positivity), hc_pos.ne', hμ.ne']

end StrongConvexConvergence

/-! ### 7. Non-vacuity witness on a nontrivial probability space -/

/-- Non-vacuity witness on `(Bool, (1/2) δ_true + (1/2) δ_false)`: for `X = [-1, 1] ⊂ ℝ`,
`f u = u ^ 2`, `β ≡ 1/2`, `x 1 _ = 0 ∈ interior X`, and `g 1 ω = if ω then 1 else -1`,
every step-size rule satisfies `(C1)` and `IsStochSubgradGlidingTraj`. -/
theorem stoch_sgm_nonvacuous_witness :
    let P : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let X : Set ℝ := Set.Icc (-1) 1
    let f : ℝ → ℝ := fun u ↦ u ^ 2
    let β : ℕ → ℝ := fun _ ↦ 1 / 2
    let g : ℕ → Bool → ℝ := fun _ ω ↦ if ω then 1 else -1
    IsProbabilityMeasure P ∧ 0 < P {true} ∧ P {true} < 1 ∧ g 1 true ≠ g 1 false ∧
      IsClosed X ∧ StrongConvexOn X 2 f ∧ (0 : ℝ) ∈ X ∧ IsMinOn f X 0 ∧
      X ⊆ Metric.closedBall 0 1 ∧ ConditionC2Plus 1 (1 / 2) β ∧
      ConditionC3 1 2 (fun _ ↦ 1) β ∧
      (∀ (w : ℕ → ℝ) (α : ℕ → Bool → ℝ) (ω : Bool), ConditionC1 1 w (fun s ↦ α s ω) β) ∧
      (∀ α : ℕ → Bool → ℝ, ∃ x y z : ℕ → Bool → ℝ,
        (∀ ω, x 1 ω ∈ interior X) ∧ (∀ s ∈ Finset.Icc 1 1, Measurable (x s)) ∧
          (∀ s ∈ Finset.Icc 1 1, MemLp (g s) 2 P) ∧
          (∀ s ∈ Finset.Icc 1 1, ∫ ω, ‖g s ω‖ ^ 2 ∂P ≤ 1 ^ 2) ∧
          (∀ s ∈ Finset.Icc 1 1, Integrable (fun ω ↦ f (x s ω)) P) ∧
          IsStochSubgradGlidingTraj P X f 1 α (fun s _ ↦ β s) x y z g) := by
  dsimp only
  let P : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P := ⟨by simp [P, one_div, ENNReal.inv_two_add_inv_two]⟩
  have hP_true : P {true} = 2⁻¹ := by simp [P, one_div]
  have hf_sc : StrongConvexOn (Set.Icc (-1 : ℝ) 1) 2 (fun u : ℝ ↦ u ^ 2) := by
    refine ⟨convex_Icc (-1) 1, fun u _ v _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have h1 : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 - a * b * (u - v) ^ 2 =
        (1 - (a + b)) * (a * u ^ 2 + b * v ^ 2) := by ring
    rw [hab, sub_self, zero_mul] at h1; nlinarith [h1]
  have hce0 : P[fun ω : Bool ↦ if ω then (1 : ℝ) else (-1 : ℝ) |
      MeasurableSpace.comap (fun _ : Bool ↦ (0 : ℝ)) inferInstance] = fun _ ↦ 0 := by
    rw [MeasurableSpace.comap_const, condExp_bot, integral_add_measure
      ((integrable_dirac eNorm_lt_top).smul_measure (by simp))
      ((integrable_dirac eNorm_lt_top).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; simp
  have htraj_all : ∀ α : ℕ → Bool → ℝ, ∃ x y z : ℕ → Bool → ℝ,
      (∀ ω, x 1 ω ∈ interior (Set.Icc (-1 : ℝ) 1)) ∧ (∀ s ∈ Finset.Icc 1 1, Measurable (x s)) ∧
        (∀ s ∈ Finset.Icc 1 1, MemLp (fun ω ↦ if ω then (1 : ℝ) else (-1 : ℝ)) 2 P) ∧
        (∀ s ∈ Finset.Icc 1 1, ∫ ω, ‖if ω then (1 : ℝ) else (-1 : ℝ)‖ ^ 2 ∂P ≤ 1 ^ 2) ∧
        (∀ s ∈ Finset.Icc 1 1, Integrable (fun ω ↦ (x s ω) ^ 2) P) ∧
        IsStochSubgradGlidingTraj P (Set.Icc (-1 : ℝ) 1) (fun u ↦ u ^ 2) 1 α (fun _ _ ↦ 1 / 2)
          x y z (fun _ ω ↦ if ω then 1 else -1) := by
    intro α
    let x : ℕ → Bool → ℝ := fun s ω ↦ if s = 1 then 0 else
      Optimization.metricProj (Set.Icc (-1) 1) (0 - α 1 ω * (if ω then 1 else -1)) / 2
    let y : ℕ → Bool → ℝ := fun s ω ↦ x (s - 1) ω - α (s - 1) ω * (if ω then 1 else -1)
    let z : ℕ → Bool → ℝ := fun s ω ↦ Optimization.metricProj (Set.Icc (-1) 1) (y s ω)
    have hgm : Measurable (fun ω : Bool ↦ if ω then (1 : ℝ) else -1) :=
      Measurable.ite (measurableSet_singleton true) measurable_const measurable_const
    have hgnorm : ∀ ω : Bool, ‖if ω then (1 : ℝ) else (-1 : ℝ)‖ = 1 := fun ω ↦ by cases ω <;> simp
    have htraj : IsStochSubgradGlidingTraj P (Set.Icc (-1 : ℝ) 1) (fun u ↦ u ^ 2) 1 α
        (fun _ _ ↦ 1 / 2) x y z (fun _ ω ↦ if ω then 1 else -1) := by
      rw [isStochSubgradGlidingTraj_iff]
      refine ⟨fun _ ↦ by simp [x], fun s hs ↦ ?_, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
        fun s hs ω ↦ ?_⟩
      · obtain rfl : s = 1 := by simpa using hs
        simp only [show x 1 = fun _ ↦ (0 : ℝ) by ext ω; simp [x], hce0]
        exact ae_of_all _ fun _ ↦ (Optimization.mem_subdiffOn_iff (by norm_num)).mpr fun u _ ↦ by
          simp only [zero_pow (by norm_num : 2 ≠ 0), inner_zero_left, zero_add]; exact sq_nonneg u
      · obtain rfl : s = 1 := by simpa using hs
        simp only [x, y, z, Nat.add_sub_cancel, show (1 + 1 = 1 ↔ False) by decide, ↓reduceIte,
          smul_eq_mul, zero_sub]; ring
    refine ⟨x, y, z, fun _ ↦ by rw [interior_Icc]; simp [x],
      fun s hs ↦ by obtain rfl : s = 1 := (by simpa using hs); simp [x],
      fun _ _ ↦ (memLp_two_iff_integrable_sq_norm hgm.aestronglyMeasurable).mpr (by simp [hgnorm]),
      fun _ _ ↦ by simp [hgnorm],
      fun s hs ↦ by obtain rfl : s = 1 := (by simpa using hs); simp [x], htraj⟩
  have hC2 : ConditionC2Plus 1 (1 / 2) (fun _ ↦ 1 / 2) :=
    conditionC2Plus_iff.mpr ⟨by norm_num, fun _ _ ↦ ⟨le_rfl, by norm_num⟩⟩
  have hC3 : ConditionC3 1 2 (fun _ ↦ 1) (fun _ ↦ 1 / 2) :=
    conditionC3_iff.mpr fun s hs ↦ by obtain rfl : s = 1 := (by simpa using hs); norm_num
  have hC1 : ∀ (w : ℕ → ℝ) (α : ℕ → Bool → ℝ) (ω : Bool),
      ConditionC1 1 w (fun s ↦ α s ω) (fun _ ↦ 1 / 2) := fun _ _ _ ↦
    conditionC1_iff.mpr fun i j _ _ _ ↦ by rw [show i = j by omega]
  refine ⟨hP_prob, by rw [hP_true]; norm_num, by rw [hP_true]; norm_num, by norm_num,
    isClosed_Icc, hf_sc, by norm_num,
    fun u _ ↦ by dsimp only; rw [zero_pow (by norm_num)]; exact sq_nonneg u,
    fun u hu ↦ by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact ⟨hu.1, hu.2⟩,
    hC2, hC3, hC1, htraj_all⟩

end Papers.arxiv_2602_14139
