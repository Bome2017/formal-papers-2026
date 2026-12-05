module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bogdan, Bartłomiej Dyda, Antoni
   Szczukiewicz, "Critical fractional Hardy inequalities", arXiv:2608.24389v1,
   https://arxiv.org/abs/2608.24389v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bogdan, Bartłomiej Dyda, and Antoni
Szczukiewicz, "Critical fractional Hardy inequalities", arXiv:2608.24389v1 (2026),
https://arxiv.org/abs/2608.24389v1. Original paper copyright (c) 2026 Krzysztof Bogdan, Bartłomiej
Dyda, and Antoni Szczukiewicz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2608.24389/README.md.
-/

public import Papers.arxiv_2608_24389.Preliminaries
public import Papers.arxiv_2608_24389.Constants
public import Papers.arxiv_2608_24389.GroundState
public import Papers.arxiv_2608_24389.RemainderSpace

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Criticality of Fractional Hardy Weights and Half-Line Corollaries

Formalization of the remainder criticality lemma (`\label{lemma: critical weight of remainder}`),
the remainder comparison lemma (`\label{lemma: pfrom R comparison}`), the main criticality
theorem (Theorem `\label{theorem: Hardy Inequality}`), and the half-line Hardy inequality and
criticality corollary (Corollary `\label{c.pnH}`) from Bogdan, Dyda, and Szczukiewicz (*Critical
fractional Hardy inequalities*, `arXiv:2608.24389`).

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2608.24389»`:

- **Lemma 4.9 (`\label{lemma: critical weight of remainder}`)**:
  `ae_eq_zero_of_lintegral_le_remainderForm` and `ae_eq_zero_of_integral_le_remainderForm`.
- **Lemma 4.11 (`\label{lemma: pfrom R comparison}`)**:
  `exists_groundStateRemainder_signedPow_le_remainderForm`.
- **Theorem 3.3 (`\label{theorem: Hardy Inequality}`)**:
  `isCriticalHardyWeight_critHardyWeight`.
- **Corollary 3.4 (`\label{c.pnH}`)**:
  `halfLine_hardy_inequality` and `isCriticalHardyWeightOnHalfLine_gammaPlus`.

## Source correspondence

- `cHi-3-arXiv.tex` (`arXiv:2608.24389`):
  - Section 3 (`\label{theorem: Hardy Inequality}`, `\label{c.pnH}`, lines 531–545):
    `isCriticalHardyWeight_critHardyWeight`, `halfLine_hardy_inequality`,
    `isCriticalHardyWeightOnHalfLine_gammaPlus`.
  - Section 4.2 (`\label{lemma: critical weight of remainder}`, `\label{lemma: pfrom R comparison}`,
    and Proof of Theorem `\label{theorem: Hardy Inequality}`, lines 1153–1245):
    `ae_eq_zero_of_lintegral_le_remainderForm`, `ae_eq_zero_of_integral_le_remainderForm`,
    `exists_groundStateRemainder_signedPow_le_remainderForm`,
    `isCriticalHardyWeight_critHardyWeight`.
-/

public section

namespace Papers.arxiv_2608_24389

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Hilbert-space weak sequential compactness and Mazur's lemma -/

private lemma hilbert_exists_weak_tendsto_subseq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {x : ℕ → H} {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ n, ‖x n‖ ≤ B) :
    ∃ (v : H) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ w : H, Tendsto (fun k ↦ inner ℝ (x (φ k)) w) atTop (𝓝 (inner ℝ v w)) := by
  let S : Set (ℕ → ℝ) := Set.univ.pi fun _ : ℕ ↦ Icc (-(B ^ 2)) (B ^ 2)
  have hS : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hf_mem : ∀ n, (fun m ↦ inner ℝ (x n) (x m)) ∈ S := fun n m _ ↦ abs_le.mp <|
    (abs_real_inner_le_norm (x n) (x m)).trans <| by
      rw [sq]; exact mul_le_mul (hx n) (hx m) (norm_nonneg _) hB
  obtain ⟨L, _, φ, hφ_mono, hL⟩ := hS.tendsto_subseq hf_mem
  have hL_coord : ∀ m, Tendsto (fun k ↦ inner ℝ (x (φ k)) (x m)) atTop (𝓝 (L m)) :=
    tendsto_pi_nhds.mp hL
  let U : Submodule ℝ H := Submodule.span ℝ (Set.range x)
  have hU_conv : ∀ u ∈ U, ∃ a, Tendsto (fun k ↦ inner ℝ (x (φ k)) u) atTop (𝓝 a) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem y hy => obtain ⟨m, rfl⟩ := hy; exact ⟨L m, hL_coord m⟩
    | zero => exact ⟨0, by simp⟩
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      obtain ⟨a₁, ha₁⟩ := ih₁; obtain ⟨a₂, ha₂⟩ := ih₂
      exact ⟨a₁ + a₂, by simpa [inner_add_right] using ha₁.add ha₂⟩
    | smul c y _ ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨c * a, by simpa [inner_smul_right] using ha.const_mul c⟩
  let V : Submodule ℝ H := U.topologicalClosure
  have hV_conv : ∀ u ∈ V, ∃ a, Tendsto (fun k ↦ inner ℝ (x (φ k)) u) atTop (𝓝 a) := by
    intro u hu
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hB1 : 0 < B + 1 := by linarith
    obtain ⟨u₀, hu₀U, hdist⟩ := Metric.mem_closure_iff.mp hu (ε / (3 * (B + 1))) (by positivity)
    obtain ⟨a₀, ha₀⟩ := hU_conv u₀ hu₀U
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha₀.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hsub : ‖u - u₀‖ < ε / (3 * (B + 1)) := by rwa [dist_eq_norm] at hdist
    have hterm : ∀ n, |inner ℝ (x (φ n)) (u - u₀)| < ε / 3 := fun n ↦
      calc |inner ℝ (x (φ n)) (u - u₀)| ≤ ‖x (φ n)‖ * ‖u - u₀‖ := abs_real_inner_le_norm _ _
        _ ≤ (B + 1) * ‖u - u₀‖ := by
            have := mul_le_mul_of_nonneg_right (hx (φ n)) (norm_nonneg (u - u₀))
            nlinarith [norm_nonneg (u - u₀)]
        _ < (B + 1) * (ε / (3 * (B + 1))) := mul_lt_mul_of_pos_left hsub hB1
        _ = ε / 3 := by field_simp [hB1.ne']
    have hsplit : inner ℝ (x (φ j)) u - inner ℝ (x (φ k)) u =
        inner ℝ (x (φ j)) (u - u₀) + (inner ℝ (x (φ j)) u₀ - inner ℝ (x (φ k)) u₀) -
          inner ℝ (x (φ k)) (u - u₀) := by simp only [inner_sub_right]; ring
    have hmid : |inner ℝ (x (φ j)) u₀ - inner ℝ (x (φ k)) u₀| < ε / 3 := by
      simpa [Real.dist_eq] using hN j hj k hk
    rw [Real.dist_eq, hsplit]
    have htri1 := abs_sub
      (inner ℝ (x (φ j)) (u - u₀) + (inner ℝ (x (φ j)) u₀ - inner ℝ (x (φ k)) u₀))
      (inner ℝ (x (φ k)) (u - u₀))
    have htri2 := abs_add_le
      (inner ℝ (x (φ j)) (u - u₀)) (inner ℝ (x (φ j)) u₀ - inner ℝ (x (φ k)) u₀)
    linarith [hterm j, hmid, hterm k]
  have : CompleteSpace V := U.isClosed_topologicalClosure.completeSpace_coe
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  have hall : ∀ w : H, ∃ a, Tendsto (fun k ↦ inner ℝ (x (φ k)) w) atTop (𝓝 a) := by
    intro w
    obtain ⟨w₁, hw₁V, hw_orth⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := V) w
    obtain ⟨a, ha⟩ := hV_conv w₁ hw₁V
    refine ⟨a, ha.congr fun k ↦ ?_⟩
    have h0 : inner ℝ (x (φ k)) (w - w₁) = 0 := by
      rw [real_inner_comm]
      exact (V.mem_orthogonal' _).mp hw_orth _
        (U.le_topologicalClosure (Submodule.subset_span ⟨φ k, rfl⟩))
    rw [inner_sub_right] at h0; linarith
  choose ℓfun hℓ_lim using hall
  let ℓlin : H →ₗ[ℝ] ℝ :=
    { toFun := ℓfun
      map_add' := fun w₁ w₂ ↦ tendsto_nhds_unique (hℓ_lim (w₁ + w₂))
        (by simpa [inner_add_right] using (hℓ_lim w₁).add (hℓ_lim w₂))
      map_smul' := fun c w ↦ tendsto_nhds_unique (hℓ_lim (c • w))
        (by simpa [inner_smul_right] using (hℓ_lim w).const_mul c) }
  let ℓ : StrongDual ℝ H := ℓlin.mkContinuous B fun w ↦ by
    change |ℓfun w| ≤ B * ‖w‖
    exact le_of_tendsto (hℓ_lim w).abs (Eventually.of_forall fun k ↦
      (abs_real_inner_le_norm (x (φ k)) w).trans
        (mul_le_mul_of_nonneg_right (hx (φ k)) (norm_nonneg w)))
  refine ⟨(InnerProductSpace.toDual ℝ H).symm ℓ, φ, hφ_mono, fun w ↦ ?_⟩
  have hinner : inner ℝ ((InnerProductSpace.toDual ℝ H).symm ℓ) w = ℓfun w := by
    change (InnerProductSpace.toDual ℝ H) ((InnerProductSpace.toDual ℝ H).symm ℓ) w = ℓfun w
    simp [ℓ, ℓlin]
  rw [hinner]; exact hℓ_lim w

private lemma hilbert_mazur {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {y : ℕ → H} {v : H}
    (hweak : ∀ w : H, Tendsto (fun k ↦ inner ℝ (y k) w) atTop (𝓝 (inner ℝ v w))) :
    ∀ ε > 0, ∃ (s : Finset ℕ) (c : ℕ → ℝ),
      (∀ i ∈ s, 0 ≤ c i) ∧ (∑ i ∈ s, c i = 1) ∧ ‖(∑ i ∈ s, c i • y i) - v‖ < ε := by
  let C : Set H := convexHull ℝ (Set.range y)
  let K : Set H := closure C
  have hK_ne : K.Nonempty := ⟨y 0, subset_closure (subset_convexHull ℝ _ ⟨0, rfl⟩)⟩
  have hK_convex : Convex ℝ K := (convex_convexHull ℝ _).closure
  obtain ⟨w, hwK, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hK_ne isClosed_closure.isComplete hK_convex v
  have hle_zero := (norm_eq_iInf_iff_real_inner_le_zero hK_convex hwK).mp hmin
  have hv_eq_w : v = w := by
    have h1 : Tendsto (fun k ↦ inner ℝ (y k) (v - w) - inner ℝ (v - w) w) atTop
        (𝓝 (inner ℝ v (v - w) - inner ℝ (v - w) w)) := (hweak (v - w)).sub_const _
    have h2 : inner ℝ v (v - w) - inner ℝ (v - w) w = inner ℝ (v - w) (v - w) := by
      rw [real_inner_comm (v - w) v, ← inner_sub_right]
    rw [h2] at h1
    have hlim : Tendsto (fun k ↦ inner ℝ (v - w) (y k - w)) atTop (𝓝 (inner ℝ (v - w) (v - w))) :=
      h1.congr fun k ↦ by rw [real_inner_comm (v - w) (y k), ← inner_sub_right]
    have hself : inner ℝ (v - w) (v - w) ≤ 0 := le_of_tendsto hlim (Eventually.of_forall fun k ↦
      hle_zero (y k) (subset_closure (subset_convexHull ℝ _ ⟨k, rfl⟩)))
    rw [real_inner_self_eq_norm_sq] at hself
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (v - w)]) (norm_nonneg _)))
  intro ε hε
  obtain ⟨z, hzC, hdist⟩ := Metric.mem_closure_iff.mp (hv_eq_w ▸ hwK) ε hε
  dsimp [C] at hzC
  rw [convexHull_range_eq_exists_affineCombination] at hzC
  obtain ⟨s, c, hc_nn, hc_sum, hcomb⟩ := hzC
  refine ⟨s, c, hc_nn, hc_sum, ?_⟩
  rw [← Finset.affineCombination_eq_linear_combination s y c hc_sum, hcomb]
  rwa [dist_comm, dist_eq_norm] at hdist

/-! ### Measure-theoretic and algebraic helpers -/

private lemma lintegral_comp_mul_left_ne_zero {r : ℝ} (hr : r ≠ 0) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f (r * x) = ENNReal.ofReal |r⁻¹| * ∫⁻ t, f t := by
  have h := (lintegral_map_equiv (μ := volume) f
    (Homeomorph.mulLeft₀ r hr).toMeasurableEquiv).symm
  change ∫⁻ x, f (r * x) = ∫⁻ t, f t ∂(Measure.map (r * ·) volume) at h
  rw [h, Real.map_volume_mul_left hr, lintegral_smul_measure]; rfl

private lemma lintegral_set_comp_mul_left_crit {r : ℝ} (hr : 0 < r) {s : Set ℝ}
    (hs : MeasurableSet s) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in (r * ·) ⁻¹' s, f (r * x) = ENNReal.ofReal r⁻¹ * ∫⁻ t in s, f t := by
  rw [← lintegral_indicator (hs.preimage (measurable_const_mul r)), ← lintegral_indicator hs]
  have hcomp : ((r * ·) ⁻¹' s).indicator (fun x ↦ f (r * x)) = fun x ↦ s.indicator f (r * x) := by
    ext x; by_cases hx : r * x ∈ s <;> simp [Set.indicator, hx]
  rw [hcomp, lintegral_comp_mul_left_ne_zero hr.ne', abs_of_pos (inv_pos.mpr hr)]

private lemma lintegral_Ioi_zero_comp_mul_left_crit {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi (0 : ℝ), f (r * x) = ENNReal.ofReal r⁻¹ * ∫⁻ t in Ioi (0 : ℝ), f t := by
  have hpre : (r * ·) ⁻¹' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x; simp [mul_pos_iff_of_pos_left hr]
  simpa [hpre] using lintegral_set_comp_mul_left_crit hr (s := Ioi (0 : ℝ)) measurableSet_Ioi f

private lemma lintegral_Iio_zero_eq_Ioi_neg (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Iio (0 : ℝ), f x = ∫⁻ x in Ioi (0 : ℝ), f (-x) := by
  have hneg := lintegral_comp_mul_left_ne_zero (r := -1) (by norm_num) ((Iio (0 : ℝ)).indicator f)
  simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at hneg
  rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi, ← hneg]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · have hnx : -x ∈ Iio (0 : ℝ) := mem_Iio.mpr (neg_lt_zero.mpr (mem_Ioi.mp hx))
    rw [Set.indicator_of_mem hnx, Set.indicator_of_mem hx]
  · have hnx : -x ∉ Iio (0 : ℝ) := fun h ↦ hx (mem_Ioi.mpr (neg_lt_zero.mp (mem_Iio.mp h)))
    rw [Set.indicator_of_notMem hnx, Set.indicator_of_notMem hx]

private lemma lintegral_eq_add_Ioi_Iio (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x = (∫⁻ x in Ioi (0 : ℝ), f x) + ∫⁻ x in Iio (0 : ℝ), f x := by
  rw [← lintegral_add_compl f measurableSet_Ioi, compl_Ioi,
    Measure.restrict_congr_set Iio_ae_eq_Iic]

private lemma ofReal_le_of_ereal_le {a : ℝ} {b : ℝ≥0∞}
    (h : ((a : ℝ) : EReal) ≤ (b : EReal)) : ENNReal.ofReal a ≤ b := by
  by_cases hb : b = ⊤
  · rw [hb]; exact le_top
  · rw [← EReal.coe_ennreal_toReal hb, EReal.coe_le_coe_iff] at h
    exact (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_toReal hb).le

private lemma holderConjugate_of_one_lt_crit {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (p / (p - 1)) :=
  Real.holderConjugate_iff.mpr ⟨hp, by
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
    field_simp [hp0, hp1]; ring⟩

private lemma isCompactlySupportedContinuousOn_sum_smul {D : Set ℝ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IsCompactlySupportedContinuousOn D (f i)) :
    IsCompactlySupportedContinuousOn D (fun x ↦ ∑ i ∈ s, c i * f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨continuous_const, HasCompactSupport.zero, by simp⟩
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, c i * f i x) =
        c a • f a + fun x ↦ ∑ i ∈ s, c i * f i x := by ext x; simp [Finset.sum_insert ha]
    rw [hsum]
    exact ((hf a (Finset.mem_insert_self a s)).smul (c a)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Lemma 4.9 (`lemma: critical weight of remainder`) -/

private lemma lintegral_Ioo_one_two_eq_zero_of_le_remainderForm {α p : ℝ} (hα₀ : 0 < α)
    (hα₂ : α < 2) (hp : 1 < p) {φ : ℝ → ℝ}
    (hle : ∀ v : ℝ → ℝ, IsCompactlySupportedContinuousOn (Ioi 0) v →
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (v x ^ 2 * φ x) ≤ remainderForm α p v) :
    ∫⁻ x in Ioo (1 : ℝ) 2, ENNReal.ofReal (φ x) = 0 := by
  let H := RemainderHilbertSpace α p
  have : CompleteSpace H := completeSpace_remainderHilbertSpace α p
  let x : ℕ → H := fun n ↦ tentCutoffHilbert hα₀ hα₂ hp (Nat.le_add_left 2 n)
  obtain ⟨B, hB0, hB⟩ := norm_tentCutoffHilbert_bdd hα₀ hα₂ hp
  obtain ⟨v, ψ, hψ_mono, hweak⟩ :=
    hilbert_exists_weak_tendsto_subseq hB0 fun n ↦ hB (n + 2) (Nat.le_add_left 2 n)
  have hv_eq : v = constOneHilbert (p := p) hα₀ := by
    let fstCLM : H →L[ℝ] Lp ℝ 2 (refMeasure α) :=
      (WithLp.fstL 2 ℝ (Lp ℝ 2 (refMeasure α)) (Lp ℝ 2 (remainderMeasure α p))).comp
        (remainderHilbertSubmodule α p).subtypeL
    let g : Lp ℝ 2 (refMeasure α) := fstCLM v - fstCLM (constOneHilbert (p := p) hα₀)
    let L : StrongDual ℝ H := (innerSL ℝ g).comp fstCLM
    let w₀ : H := (InnerProductSpace.toDual ℝ H).symm L
    have hw₀ : ∀ z : H, inner ℝ z w₀ = inner ℝ (fstCLM z) g := fun z ↦ by
      rw [real_inner_comm]
      change (InnerProductSpace.toDual ℝ H) w₀ z = inner ℝ (fstCLM z) g
      simp only [w₀, LinearIsometryEquiv.apply_symm_apply, L, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply]
      exact real_inner_comm _ _
    have hlim1 : Tendsto (fun k ↦ inner ℝ (fstCLM (x (ψ k))) g) atTop (𝓝 (inner ℝ (fstCLM v) g)) :=
      (hweak w₀).congr (fun k ↦ hw₀ (x (ψ k))) |>.trans (by rw [hw₀ v])
    have hlim2 : Tendsto (fun k ↦ inner ℝ (fstCLM (x (ψ k))) g) atTop
        (𝓝 (inner ℝ (fstCLM (constOneHilbert (p := p) hα₀)) g)) :=
      ((tendsto_fst_tentCutoffHilbert hα₀ hα₂ hp).comp hψ_mono.tendsto_atTop).inner
        tendsto_const_nhds
    have hgg : inner ℝ g g = 0 := by
      dsimp [g]; rw [inner_sub_left]
      exact sub_eq_zero.mpr (tendsto_nhds_unique hlim1 hlim2)
    have hfst : (WithLp.ofLp (v : ambientProductSpace α p)).1 =
        (WithLp.ofLp (constOneHilbert (p := p) hα₀ : ambientProductSpace α p)).1 :=
      sub_eq_zero.mp (inner_self_eq_zero.mp hgg)
    apply Subtype.ext; apply WithLp.ofLp_injective 2; refine Prod.ext hfst ?_
    apply Lp.ext
    filter_upwards [mem_remainderHilbertSubmodule_iff.mp v.2,
      mem_remainderHilbertSubmodule_iff.mp (constOneHilbert (p := p) hα₀).2] with xy hv2 h12
    rw [hv2, h12, hfst]
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      ∫⁻ t in Ioo (1 : ℝ) 2, ENNReal.ofReal (φ t) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨s, c, _, hc_sum, hnorm⟩ := hilbert_mazur hweak (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    rw [hv_eq] at hnorm
    let f : ℝ → ℝ := fun t ↦ ∑ i ∈ s, c i * tentCutoff (ψ i + 2) t
    have hf_Cc : IsCompactlySupportedContinuousOn (Ioi (0 : ℝ)) f :=
      isCompactlySupportedContinuousOn_sum_smul s c (fun i ↦ tentCutoff (ψ i + 2)) fun i _ ↦
        isCompactlySupportedContinuousOn_tentCutoff (Nat.le_add_left 2 _)
    have hf_one : ∀ t ∈ Ioo (1 : ℝ) 2, f t = 1 := fun t ht ↦ by
      dsimp [f]
      simp_rw [tentCutoff_eq_one_of_mem_Ioo (Nat.le_add_left 2 _) ht, mul_one]
      exact hc_sum
    let z : H := ∑ i ∈ s, c i • x (ψ i)
    have hz_ae : (WithLp.ofLp (z : ambientProductSpace α p)).1 =ᵐ[refMeasure α] f :=
      fst_sum_smul_ae s c (fun i ↦ x (ψ i)) (fun i ↦ tentCutoff (ψ i + 2)) fun i _ ↦
        tentCutoffHilbert_fst_ae hα₀ hα₂ hp (Nat.le_add_left 2 _)
    have hrem_le : remainderForm α p f ≤ ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_toReal (remainderForm_lt_top_of_ae_fst z hf_Cc.measurable hz_ae).ne]
      refine ENNReal.ofReal_le_ofReal <|
        (remainderForm_le_norm_sub_constOneHilbert_sq hα₀ z hf_Cc.measurable hz_ae).trans <|
          (pow_le_pow_left₀ (norm_nonneg _) hnorm.le 2).trans_eq (Real.sq_sqrt hε.le)
    calc ∫⁻ t in Ioo (1 : ℝ) 2, ENNReal.ofReal (φ t)
        = ∫⁻ t in Ioo (1 : ℝ) 2, ENNReal.ofReal (f t ^ 2 * φ t) :=
          setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hf_one t ht, one_pow, one_mul]
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t ^ 2 * φ t) :=
          lintegral_mono_set fun _ ht ↦ zero_lt_one.trans ht.1
      _ ≤ remainderForm α p f := hle f hf_Cc
      _ ≤ ENNReal.ofReal ε := hrem_le
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]
  simpa [ENNReal.ofReal_coe_nnreal] using hle_eps (ε : ℝ) (NNReal.coe_pos.mpr hε)

/-- If `0 < α < 2`, `1 < p`, and a measurable function `φ : ℝ → ℝ` is nonnegative on `(0, ∞)` and
satisfies `∫⁻ x in Ioi 0, ENNReal.ofReal (v x ^ 2 * φ x) ≤ remainderForm α p v` for every
`v ∈ C_c(0, ∞)`, then `φ = 0` a.e. on `(0, ∞)`. -/
theorem ae_eq_zero_of_lintegral_le_remainderForm {α p : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hp : 1 < p) {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_nonneg : ∀ x, 0 < x → 0 ≤ φ x)
    (hle : ∀ v : ℝ → ℝ, IsCompactlySupportedContinuousOn (Ioi 0) v →
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (v x ^ 2 * φ x) ≤ remainderForm α p v) :
    ∀ᵐ x ∂(volume.restrict (Ioi 0)), φ x = 0 := by
  have hscale : ∀ r : ℝ, 0 < r → ∫⁻ y in Ioo r (2 * r), ENNReal.ofReal (φ y) = 0 := by
    intro r hr
    let φr : ℝ → ℝ := fun t ↦ r * φ (r * t)
    have hφr_le : ∀ v : ℝ → ℝ, IsCompactlySupportedContinuousOn (Ioi 0) v →
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (v t ^ 2 * φr t) ≤ remainderForm α p v := by
      intro v hv
      let vr : ℝ → ℝ := fun y ↦ v (r⁻¹ * y)
      have hsub : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (v t ^ 2 * φr t) =
          ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (vr y ^ 2 * φ y) := by
        have hmul : ∀ t : ℝ, t ∈ Ioi (0 : ℝ) → ENNReal.ofReal (v t ^ 2 * φr t) =
            ENNReal.ofReal r * ENNReal.ofReal (vr (r * t) ^ 2 * φ (r * t)) := fun t _ ↦ by
          dsimp [φr, vr]
          rw [inv_mul_cancel_left₀ hr.ne',
            show v t ^ 2 * (r * φ (r * t)) = r * (v t ^ 2 * φ (r * t)) by ring,
            ENNReal.ofReal_mul hr.le]
        rw [setLIntegral_congr_fun measurableSet_Ioi hmul,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_Ioi_zero_comp_mul_left_crit hr (fun y ↦ ENNReal.ofReal (vr y ^ 2 * φ y)),
          ← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne',
          ENNReal.ofReal_one, one_mul]
      rw [hsub, ← remainderForm_comp_mul hp (inv_pos.mpr hr) v]
      exact hle vr (hv.comp_mul_Ioi (inv_pos.mpr hr))
    have hpre : (r * ·) ⁻¹' Ioo r (2 * r) = Ioo (1 : ℝ) 2 := by
      ext t; simp only [mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
    have hchg : ∫⁻ t in Ioo (1 : ℝ) 2, ENNReal.ofReal (φr t) =
        ∫⁻ y in Ioo r (2 * r), ENNReal.ofReal (φ y) := by
      simp_rw [show ∀ t, ENNReal.ofReal (φr t) = ENNReal.ofReal r * ENNReal.ofReal (φ (r * t)) from
        fun t ↦ ENNReal.ofReal_mul hr.le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hpre,
        lintegral_set_comp_mul_left_crit hr measurableSet_Ioo (fun y ↦ ENNReal.ofReal (φ y)),
        ← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne',
        ENNReal.ofReal_one, one_mul]
    exact hchg.symm.trans (lintegral_Ioo_one_two_eq_zero_of_le_remainderForm hα₀ hα₂ hp hφr_le)
  let S : ℚ → Set ℝ := fun q ↦ if 0 < q then Ioo (q : ℝ) (2 * (q : ℝ)) else ∅
  have hcov : Ioi (0 : ℝ) ⊆ ⋃ q : ℚ, S q := fun x hx ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (half_lt_self hx)
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast (by linarith : (0 : ℝ) < (q : ℝ))
    refine mem_iUnion.mpr ⟨q, ?_⟩
    simp only [S, hq_pos, ↓reduceIte, mem_Ioo]; exact ⟨hq2, by linarith⟩
  have hzero : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x) = 0 := by
    refine le_antisymm ?_ bot_le
    calc ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x)
        ≤ ∫⁻ x in ⋃ q : ℚ, S q, ENNReal.ofReal (φ x) := lintegral_mono_set hcov
      _ ≤ ∑' q : ℚ, ∫⁻ x in S q, ENNReal.ofReal (φ x) := lintegral_iUnion_le S _
      _ = ∑' _ : ℚ, (0 : ℝ≥0∞) := by
          congr 1; ext q; by_cases hq : (0 : ℚ) < q
          · simp only [S, hq, ↓reduceIte]; exact hscale (q : ℝ) (by exact_mod_cast hq)
          · simp [S, hq]
      _ = 0 := by simp
  have hae0 := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hφ_meas)).mp hzero
  filter_upwards [hae0, ae_restrict_mem measurableSet_Ioi] with x hx hpos
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (hφ_nonneg x hpos)

/-- If `0 < α < 2`, `1 < p`, and `φ : ℝ → ℝ` is measurable, locally integrable, and nonnegative on
`(0, ∞)` with `∫ x in Ioi 0, v x ^ 2 * φ x ≤ remainderForm α p v` in `EReal` for every
`v ∈ C_c(0, ∞)`, then `φ = 0` a.e. on `(0, ∞)`. -/
theorem ae_eq_zero_of_integral_le_remainderForm {α p : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hp : 1 < p) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_loc : LocallyIntegrableOn φ (Ioi 0) volume)
    (hφ_nonneg : ∀ x, 0 < x → 0 ≤ φ x)
    (hle : ∀ v : ℝ → ℝ, IsCompactlySupportedContinuousOn (Ioi 0) v →
      ((∫ x in Ioi (0 : ℝ), v x ^ 2 * φ x : ℝ) : EReal) ≤ (remainderForm α p v : EReal)) :
    ∀ᵐ x ∂(volume.restrict (Ioi 0)), φ x = 0 := by
  refine ae_eq_zero_of_lintegral_le_remainderForm hα₀ hα₂ hp hφ_meas hφ_nonneg fun v hv ↦ ?_
  have hint : IntegrableOn (fun x ↦ v x ^ 2 * φ x) (Ioi (0 : ℝ)) volume :=
    ((hv.integrable_abs_rpow_mul hφ_loc two_pos).integrableOn (s := Ioi (0 : ℝ))).congr_fun
      (fun x _ ↦ by simp [sq_abs]) measurableSet_Ioi
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x ↦ v x ^ 2 * φ x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ mul_nonneg (sq_nonneg _) (hφ_nonneg x hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact ofReal_le_of_ereal_le (hle v hv)

/-! ### Lemma 4.11 (`lemma: pfrom R comparison`) -/

private lemma groundState_le_max_abs_rpow (r β s x : ℝ) :
    groundState r β s x ≤ max 1 (s ^ (1 / r)) * |x| ^ (β / r) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [groundState_of_neg r β s hx, abs_of_neg hx]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (neg_pos.mpr hx).le _)
  · rw [groundState_zero]
    exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg (abs_nonneg 0) _)
  · rw [groundState_of_pos r β s hx, abs_of_pos hx]
    simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (s ^ (1 / r))) (Real.rpow_nonneg hx.le _)

private lemma nuAlpha_neg_left_le {α x y : ℝ} (hα : -1 ≤ α) (hx : 0 < x) (hy : 0 < y) :
    nuAlpha α (-x) y ≤ nuAlpha α x y := by
  rw [nuAlpha_def, nuAlpha_def]
  have hle : |x - y| ≤ |-x - y| := by
    rw [abs_of_neg (by linarith : -x - y < 0), abs_le]; constructor <;> linarith
  have hmono := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) (show 0 ≤ α + 1 by linarith)
  simpa [← ENNReal.rpow_neg, show -(α + 1) = -α - 1 by ring] using ENNReal.inv_le_inv.mpr hmono

private lemma nuAlpha_neg_right_le {α x y : ℝ} (hα : -1 ≤ α) (hx : 0 < x) (hy : 0 < y) :
    nuAlpha α x (-y) ≤ nuAlpha α x y := by
  rw [nuAlpha_symm, nuAlpha_symm α x y]; exact nuAlpha_neg_left_le hα hy hx

/-- For `0 < α`, conjugate exponents `p, q`, `0 < s`, and `k ∈ K_\alpha`, there exists `c > 0`
such that for every measurable even function `v : ℝ → ℝ`, the ground state remainder double
integral of `v^{\langle 2/p \rangle}` with respect to `k` is bounded by
`c * remainderForm α p v`. -/
theorem exists_groundStateRemainder_signedPow_le_remainderForm {α p q s : ℝ}
    {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] (hα₀ : 0 < α)
    (hpq : p.HolderConjugate q) (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : ℝ → ℝ, Measurable v → (∀ x, v (-x) = v x) →
      ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal (bregmanPow p (signedPow (v x) (2 / p)) (signedPow (v y) (2 / p)) *
          groundState q (α - 1) s x * groundState p (α - 1) s y) * k x y ≤
        ENNReal.ofReal c * remainderForm α p v := by
  obtain ⟨c_k, hc_k, hk_bd⟩ := IsHomogKernel.bound_nu (α := α) (k := k)
  obtain ⟨c_p, hc_p, hb_bd⟩ := exists_bregmanPow_signedPow_two_div_le hpq.lt
  let M_q : ℝ := max 1 (s ^ (1 / q))
  let M_p : ℝ := max 1 (s ^ (1 / p))
  have hM_q : 0 < M_q := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hM_p : 0 < M_p := lt_of_lt_of_le one_pos (le_max_left _ _)
  let C₀ : ℝ := c_p * M_q * M_p * c_k
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨4 * C₀, by positivity, fun v _ hv_even ↦ ?_⟩
  let G : ℝ → ℝ → ℝ≥0∞ := fun x y ↦
    ENNReal.ofReal ((v x - v y) ^ 2 * |x| ^ ((α - 1) / q) * |y| ^ ((α - 1) / p)) * nuAlpha α x y
  have hpt : ∀ x y : ℝ,
      ENNReal.ofReal (bregmanPow p (signedPow (v x) (2 / p)) (signedPow (v y) (2 / p)) *
        groundState q (α - 1) s x * groundState p (α - 1) s y) * k x y ≤
      ENNReal.ofReal C₀ * G x y := fun x y ↦ by
    have hmul :
        bregmanPow p (signedPow (v x) (2 / p)) (signedPow (v y) (2 / p)) *
          groundState q (α - 1) s x * groundState p (α - 1) s y ≤
        (c_p * M_q * M_p) * ((v x - v y) ^ 2 * |x| ^ ((α - 1) / q) * |y| ^ ((α - 1) / p)) := by
      have h12 := mul_le_mul (hb_bd (v x) (v y)) (groundState_le_max_abs_rpow q (α - 1) s x)
        (groundState_nonneg q (α - 1) hs.le x) (by positivity)
      calc _ ≤ ((c_p * (v x - v y) ^ 2) * (M_q * |x| ^ ((α - 1) / q))) *
              (M_p * |y| ^ ((α - 1) / p)) :=
            mul_le_mul h12 (groundState_le_max_abs_rpow p (α - 1) s y)
              (groundState_nonneg p (α - 1) hs.le y)
              (mul_nonneg (by positivity) (mul_nonneg hM_q.le (Real.rpow_nonneg (abs_nonneg _) _)))
        _ = _ := by ring
    calc _ ≤ ENNReal.ofReal ((c_p * M_q * M_p) *
            ((v x - v y) ^ 2 * |x| ^ ((α - 1) / q) * |y| ^ ((α - 1) / p))) *
            (ENNReal.ofReal c_k * nuAlpha α x y) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hmul) (hk_bd x y)
      _ = ENNReal.ofReal C₀ * G x y := by
          dsimp [C₀, G]
          have hc3 : 0 ≤ c_p * M_q * M_p := by positivity
          rw [ENNReal.ofReal_mul hc3, ENNReal.ofReal_mul hc3, mul_assoc,
            mul_left_comm _ (ENNReal.ofReal c_k), ← mul_assoc (ENNReal.ofReal (c_p * M_q * M_p))]
  have hG_pos : ∀ {x y : ℝ}, 0 < x → 0 < y →
      G x y = ENNReal.ofReal ((v x - v y) ^ 2) * remainderKernel α p x y := fun {x y} hx hy ↦ by
    dsimp [G]
    rw [remainderKernel_eq hpq, abs_of_pos hx, abs_of_pos hy, mul_assoc ((v x - v y) ^ 2),
      ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  have hG_nr : ∀ {x y : ℝ}, 0 < x → 0 < y → G x (-y) ≤ G x y := fun {x y} hx hy ↦ by
    dsimp [G]; rw [hv_even y, abs_neg]; gcongr; exact nuAlpha_neg_right_le (by linarith) hx hy
  have hG_nl : ∀ {x y : ℝ}, 0 < x → 0 < y → G (-x) y ≤ G x y := fun {x y} hx hy ↦ by
    dsimp [G]; rw [hv_even x, abs_neg]; gcongr; exact nuAlpha_neg_left_le (by linarith) hx hy
  have hG_nn : ∀ {x y : ℝ}, 0 < x → 0 < y → G (-x) (-y) = G x y := fun {x y} _ _ ↦ by
    dsimp [G]; rw [hv_even x, hv_even y, abs_neg, abs_neg, nuAlpha_neg]
  have hG_total : ∫⁻ x, ∫⁻ y, G x y ≤ ENNReal.ofReal 4 * remainderForm α p v := by
    have hI : ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), G x y = remainderForm α p v := by
      rw [remainderForm_def]
      exact setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦
        setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hG_pos hx hy
    rw [lintegral_eq_add_Ioi_Iio, lintegral_Iio_zero_eq_Ioi_neg]
    calc (∫⁻ x in Ioi (0 : ℝ), ∫⁻ y, G x y) + ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y, G (-x) y
        ≤ (∫⁻ x in Ioi (0 : ℝ), 2 * ∫⁻ y in Ioi (0 : ℝ), G x y) +
            ∫⁻ x in Ioi (0 : ℝ), 2 * ∫⁻ y in Ioi (0 : ℝ), G x y :=
          add_le_add
            (setLIntegral_mono' measurableSet_Ioi fun x hx ↦ by
              rw [lintegral_eq_add_Ioi_Iio, lintegral_Iio_zero_eq_Ioi_neg, two_mul]
              exact add_le_add le_rfl (setLIntegral_mono' measurableSet_Ioi fun y hy ↦ hG_nr hx hy))
            (setLIntegral_mono' measurableSet_Ioi fun x hx ↦ by
              rw [lintegral_eq_add_Ioi_Iio, lintegral_Iio_zero_eq_Ioi_neg, two_mul]
              exact add_le_add (setLIntegral_mono' measurableSet_Ioi fun y hy ↦ hG_nl hx hy)
                (setLIntegral_mono' measurableSet_Ioi fun y hy ↦ (hG_nn hx hy).le))
      _ = 2 * remainderForm α p v + 2 * remainderForm α p v := by
          rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, hI]
      _ = ENNReal.ofReal 4 * remainderForm α p v := by
          rw [← add_mul, show (2 : ℝ≥0∞) + 2 = ENNReal.ofReal 4 by norm_num]
  calc _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal C₀ * G x y :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y
    _ = ENNReal.ofReal C₀ * ∫⁻ x, ∫⁻ y, G x y := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal 4 * remainderForm α p v) := by gcongr
    _ = ENNReal.ofReal (4 * C₀) * remainderForm α p v := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC₀.le, mul_comm C₀ 4]

/-! ### Theorem 3.3 (`theorem: Hardy Inequality`) -/

private lemma ereal_sub_le_of_le_add {a b : ℝ} {r : ℝ≥0∞}
    (h : ((a : ℝ) : EReal) ≤ ((b : ℝ) : EReal) + (r : EReal)) :
    ((a - b : ℝ) : EReal) ≤ (r : EReal) := by
  by_cases hr : r = ⊤
  · rw [hr, EReal.coe_ennreal_top]; exact le_top
  · rw [← EReal.coe_ennreal_toReal hr, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    rw [← EReal.coe_ennreal_toReal hr, EReal.coe_le_coe_iff]; linarith

/-- For `0 < α < 2`, `1 < p`, `0 < s`, and `k ∈ K_\alpha`, the weight
`critHardyWeight α k p s` (`W_{k, p, s}`) is a critical `(k, p)`-Hardy weight. -/
theorem isCriticalHardyWeight_critHardyWeight {α p s : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsHomogKernel α k] (hα₀ : 0 < α) (hα₂ : α < 2) (hp : 1 < p) (hs : 0 < s) :
    IsCriticalHardyWeight k p (critHardyWeight α k p s) := by
  rw [isCriticalHardyWeight_iff]
  refine ⟨isHardyWeight_critHardyWeight hα₀ hα₂ hp hs, fun W hW hle ↦ ?_⟩
  set q := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_of_one_lt_crit hp
  have hp0 : 0 < p := hpq.pos
  have hbp := critBeta_bounds hα₀ hp; have hbq := critBeta_bounds hα₀ hpq.symm.lt
  obtain ⟨c₀, hc₀, hcomp⟩ :=
    exists_groundStateRemainder_signedPow_le_remainderForm (k := k) hα₀ hpq hs
  let c : ℝ := p / c₀; have hc : 0 < c := div_pos hp0 hc₀
  let ψ : ℝ → ℝ := fun x ↦ max (W x - critHardyWeight α k p s x) 0
  have hψ_meas : Measurable ψ :=
    (hW.1.sub (measurable_critHardyWeight α k p s)).max measurable_const
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun _ ↦ le_max_right _ _
  have hψ_ae : ψ =ᵐ[volume] fun x ↦ W x - critHardyWeight α k p s x :=
    hle.mono fun x hx ↦ max_eq_left (sub_nonneg.mpr hx)
  let φ : ℝ → ℝ := fun x ↦
    c * (groundStateBase (α - 1) s x * ψ x + groundStateBase (α - 1) s (-x) * ψ (-x))
  have hφ_meas : Measurable φ :=
    measurable_const.mul (((measurable_groundStateBase (α - 1) s).mul hψ_meas).add
      (((measurable_groundStateBase (α - 1) s).comp measurable_neg).mul
        (hψ_meas.comp measurable_neg)))
  have hφ_nn : ∀ x, 0 < x → 0 ≤ φ x := fun x _ ↦ mul_nonneg hc.le (add_nonneg
    (mul_nonneg (groundStateBase_nonneg (α - 1) hs.le x) (hψ_nn x))
    (mul_nonneg (groundStateBase_nonneg (α - 1) hs.le (-x)) (hψ_nn (-x))))
  have hφ_le : ∀ v : ℝ → ℝ, IsCompactlySupportedContinuousOn (Ioi 0) v →
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (v x ^ 2 * φ x) ≤ remainderForm α p v := by
    intro v hv
    let w : ℝ → ℝ := fun x ↦ v |x|
    let u : ℝ → ℝ := fun x ↦ groundState p (α - 1) s x * signedPow (w x) (2 / p)
    have hu_Cc : IsCompactlySupportedContinuousOn ({0}ᶜ) u :=
      ((hv.comp_abs).comp_signedPow (div_pos two_pos hp0)).continuousOn_mul
        isOpen_compl_singleton (continuousOn_groundState p (α - 1) s)
    have habs_u : ∀ x : ℝ, |u x| ^ p = groundStateBase (α - 1) s x * w x ^ 2 := fun x ↦ by
      dsimp [u]
      rw [abs_mul, abs_of_nonneg (groundState_nonneg p (α - 1) hs.le x),
        Real.mul_rpow (groundState_nonneg p (α - 1) hs.le x) (abs_nonneg _),
        groundState_rpow_self hp0.ne' hs, abs_signedPow (div_pos two_pos hp0).ne',
        ← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ 2 hp0.ne', Real.rpow_two, sq_abs]
    have hgsr := ground_state_representation (k := k) hα₀ hα₂ hpq hbp.1 hbp.2 hbq.1 hbq.2 hs
      hu_Cc.measurable (memLp_weightMeasure_of_isCompactlySupportedContinuousOn _ hu_Cc)
    have hineq : ((∫ x, |u x| ^ p * W x : ℝ) : EReal) ≤
        ((∫ x, |u x| ^ p * critHardyWeight α k p s x : ℝ) : EReal) +
          (groundStateRemainder k p q (α - 1) s u : EReal) := by
      simpa only [critHardyWeight_def, ← hgsr] using hW.2.2 u hu_Cc
    have hint_W := hu_Cc.integrable_abs_rpow_mul hW.2.1 hp0
    have hint_crit :=
      hu_Cc.integrable_abs_rpow_mul (locallyIntegrableOn_critHardyWeight α k p s) hp0
    have hint_ψ : Integrable (fun x ↦ |u x| ^ p * ψ x) volume :=
      (hint_W.sub hint_crit).congr (hψ_ae.mono fun x hx ↦ by simp only [Pi.sub_apply, hx]; ring)
    have hdiff_eq : (∫ x, |u x| ^ p * W x) - (∫ x, |u x| ^ p * critHardyWeight α k p s x) =
        ∫ x, |u x| ^ p * ψ x := by
      rw [← integral_sub hint_W hint_crit]
      exact integral_congr_ae (hψ_ae.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
    have hlint_ψ : ∫⁻ x, ENNReal.ofReal (|u x| ^ p * ψ x) ≤
        groundStateRemainder k p q (α - 1) s u := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_ψ (Eventually.of_forall fun x ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hψ_nn x))]
      exact ofReal_le_of_ereal_le (hdiff_eq ▸ ereal_sub_le_of_le_add hineq)
    have hrem_eq : groundStateRemainder k p q (α - 1) s u =
        (ENNReal.ofReal p)⁻¹ * ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal (bregmanPow p (signedPow (w x) (2 / p)) (signedPow (w y) (2 / p)) *
            groundState q (α - 1) s x * groundState p (α - 1) s y) * k x y := by
      rw [groundStateRemainder_def]; congr 1
      refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
      by_cases hx : x = 0; · subst hx; simp
      by_cases hy : y = 0; · subst hy; simp
      dsimp [u]
      rw [mul_div_cancel_left₀ _ (groundState_pos_of_ne_zero p (α - 1) hs hx).ne',
        mul_div_cancel_left₀ _ (groundState_pos_of_ne_zero p (α - 1) hs hy).ne']
    have hrem_le : groundStateRemainder k p q (α - 1) s u ≤
        ENNReal.ofReal (c₀ / p) * remainderForm α p v := by
      have hrem_wv : remainderForm α p w = remainderForm α p v := by
        rw [remainderForm_def, remainderForm_def]
        exact setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦
          setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
            dsimp [w]; rw [abs_of_pos hx, abs_of_pos hy]
      calc groundStateRemainder k p q (α - 1) s u
          ≤ (ENNReal.ofReal p)⁻¹ * (ENNReal.ofReal c₀ * remainderForm α p w) := by
            rw [hrem_eq]; gcongr
            exact hcomp w (hv.measurable.comp continuous_abs.measurable)
              fun x ↦ by dsimp [w]; rw [abs_neg]
        _ = ENNReal.ofReal (c₀ / p) * remainderForm α p v := by
            rw [hrem_wv, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos hp0,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hp0.le), inv_mul_eq_div]
    have hfold : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (v x ^ 2 * φ x) =
        ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (|u x| ^ p * ψ x) := by
      have h1_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (|u x| ^ p * ψ x)) :=
        ENNReal.measurable_ofReal.comp
          (((continuous_abs.measurable.comp hu_Cc.measurable).pow_const p).mul hψ_meas)
      have hsplit : ∫⁻ x, ENNReal.ofReal (|u x| ^ p * ψ x) =
          ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (v x ^ 2 *
            (groundStateBase (α - 1) s x * ψ x + groundStateBase (α - 1) s (-x) * ψ (-x))) := by
        rw [lintegral_eq_add_Ioi_Iio, lintegral_Iio_zero_eq_Ioi_neg, ← lintegral_add_left h1_meas]
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        rw [habs_u x, habs_u (-x), ← ENNReal.ofReal_add
          (mul_nonneg (mul_nonneg (groundStateBase_nonneg (α - 1) hs.le x) (sq_nonneg _))
            (hψ_nn x))
          (mul_nonneg (mul_nonneg (groundStateBase_nonneg (α - 1) hs.le (-x)) (sq_nonneg _))
            (hψ_nn (-x)))]
        dsimp [w]; rw [abs_neg, abs_of_pos hx]; congr 1; ring
      rw [hsplit, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        dsimp [φ]; rw [← ENNReal.ofReal_mul hc.le]; congr 1; ring
    calc ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (v x ^ 2 * φ x)
        = ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (|u x| ^ p * ψ x) := hfold
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (c₀ / p) * remainderForm α p v) := by
          gcongr; exact hlint_ψ.trans hrem_le
      _ = remainderForm α p v := by
          dsimp [c]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hp0.le hc₀.le),
            div_mul_div_cancel₀ hc₀.ne', div_self hp0.ne', ENNReal.ofReal_one, one_mul]
  have hψ_pos_neg : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), ψ x = 0 ∧ ψ (-x) = 0 := by
    filter_upwards [ae_eq_zero_of_lintegral_le_remainderForm hα₀ hα₂ hp hφ_meas hφ_nn hφ_le,
      ae_restrict_mem measurableSet_Ioi] with x hx hpos
    have hsum0 := (mul_eq_zero.mp hx).resolve_left hc.ne'
    have h1nn := mul_nonneg (groundStateBase_nonneg (α - 1) hs.le x) (hψ_nn x)
    have h2nn := mul_nonneg (groundStateBase_nonneg (α - 1) hs.le (-x)) (hψ_nn (-x))
    exact ⟨(mul_eq_zero.mp (by linarith)).resolve_left
        (groundStateBase_pos_of_ne_zero (α - 1) hs hpos.ne').ne',
      (mul_eq_zero.mp (by linarith)).resolve_left
        (groundStateBase_pos_of_ne_zero (α - 1) hs (neg_ne_zero.mpr hpos.ne')).ne'⟩
  have hψ_Iio : ∀ᵐ x ∂(volume.restrict (Iio (0 : ℝ))), ψ x = 0 := by
    have hz : ∫⁻ x in Iio (0 : ℝ), ENNReal.ofReal (ψ x) = 0 := by
      rw [lintegral_Iio_zero_eq_Ioi_neg,
        lintegral_congr_ae (g := fun _ ↦ 0) (hψ_pos_neg.mono fun _ h ↦ by simp [h.2]),
        lintegral_zero]
    have hae := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hψ_meas)).mp hz
    filter_upwards [hae] with x hx
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (hψ_nn x)
  have hψ_all : ∀ᵐ x ∂volume, ψ x = 0 := by
    have h1 := (ae_restrict_iff' measurableSet_Ioi).mp (hψ_pos_neg.mono fun _ h ↦ h.1)
    have h2 := (ae_restrict_iff' measurableSet_Iio).mp hψ_Iio
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [h1, h2, hne] with x hx1 hx2 hx0
    exact hx0.lt_or_gt.elim (fun h ↦ hx2 h) (fun h ↦ hx1 h)
  filter_upwards [hle, hψ_all] with x hxle hx0
  have hsub : W x - critHardyWeight α k p s x ≤ 0 := (le_max_left _ _).trans_eq hx0
  linarith

/-! ### Corollary 3.4 (first `c.pnH`): half-line Hardy inequality and criticality -/

private lemma gammaPlus_restrictPos (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (ρ : ℝ) :
    gammaPlus α (fun x y ↦ if 0 < x ∧ 0 < y then k x y else 0) ρ = gammaPlus α k ρ := by
  simp only [gammaPlus_def]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ ht ↦ by simp [ht.1]

private lemma constPlus_restrictPos (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (r ρ : ℝ) :
    constPlus α (fun x y ↦ if 0 < x ∧ 0 < y then k x y else 0) r ρ = gammaPlus α k ρ := by
  simp only [constPlus_def, gammaPlus_restrictPos]
  have h1 : ∫ t in Ioi (0 : ℝ), (if 0 < (1 : ℝ) ∧ 0 < -t then k 1 (-t) else 0).toReal = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      simp [(neg_lt_zero.mpr ht).not_gt], integral_zero]
  have h2 : ∫ t in Ioi (0 : ℝ),
      t ^ ρ * (if 0 < (1 : ℝ) ∧ 0 < -t then k 1 (-t) else 0).toReal = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      simp [(neg_lt_zero.mpr ht).not_gt], integral_zero]
  rw [h1, h2, add_zero, mul_zero, sub_zero]

private lemma constMinus_restrictPos (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (r ρ : ℝ) :
    constMinus α (fun x y ↦ if 0 < x ∧ 0 < y then k x y else 0) r ρ = 0 := by
  simp [constMinus_def, gammaMinus_def, show ¬ (0 < (-1 : ℝ)) by norm_num]

private lemma critHardyWeight_restrictPos_of_pos {α p : ℝ} (hp : 1 < p)
    (k : ℝ → ℝ → ℝ≥0∞) {x : ℝ} (hx : 0 < x) :
    critHardyWeight α (fun a b ↦ if 0 < a ∧ 0 < b then k a b else 0) p 1 x =
      gammaPlus α k ((α - 1) / p) * x ^ (-α) := by
  have hpq := holderConjugate_of_one_lt_crit hp
  rw [critHardyWeight_of_pos _ _ _ _ hx, coeffPlus_eq hpq, constPlus_restrictPos,
    constPlus_restrictPos, gammaPlus_div_conj hpq, ← add_mul, hpq.inv_add_inv_eq_one, one_mul,
    mul_comm]

private lemma critHardyWeight_restrictPos_of_nonpos {α p : ℝ} (k : ℝ → ℝ → ℝ≥0∞) {x : ℝ}
    (hx : x ≤ 0) :
    critHardyWeight α (fun a b ↦ if 0 < a ∧ 0 < b then k a b else 0) p 1 x = 0 := by
  rcases hx.eq_or_lt with rfl | hlt
  · exact critHardyWeight_zero _ _ _ _
  · simp [critHardyWeight_of_neg _ _ _ _ hlt, coeffMinus_def, constMinus_restrictPos]

/-- Half-line Hardy inequality: for `0 < α < 2`, `1 < p`, `k ∈ K_\alpha`, and measurable
`u ∈ L^p((0, ∞), x^{-α} dx)`,
`gammaPlus α k ((α - 1) / p) * ∫ x in Ioi 0, |u x| ^ p * x ^ (-α) ≤`
`p⁻¹ * ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (bregmanPow p (u x) (u y)) * k x y` in
`EReal`. -/
theorem halfLine_hardy_inequality {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) (hp : 1 < p) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) ((weightMeasure α).restrict (Ioi 0))) :
    ((gammaPlus α k ((α - 1) / p) * ∫ x in Ioi (0 : ℝ), |u x| ^ p * x ^ (-α) : ℝ) : EReal) ≤
      (((ENNReal.ofReal p)⁻¹ *
        ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (bregmanPow p (u x) (u y)) * k x y : ℝ≥0∞) : EReal) := by
  let kPos : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ if 0 < x ∧ 0 < y then k x y else 0
  have : IsHomogKernel α kPos := isHomogKernel_restrictPos
  let uPos : ℝ → ℝ := (Ioi (0 : ℝ)).indicator u
  have huPos_meas : Measurable uPos := hu_meas.indicator measurableSet_Ioi
  have hineq := crit_hardy_inequality_of_memLp (k := kPos) hα₀ hα₂ hp one_pos huPos_meas
    ((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hu)
  have hLHS : ∫ x, |uPos x| ^ p * critHardyWeight α kPos p 1 x =
      gammaPlus α k ((α - 1) / p) * ∫ x in Ioi (0 : ℝ), |u x| ^ p * x ^ (-α) := by
    have hfun : (fun x ↦ |uPos x| ^ p * critHardyWeight α kPos p 1 x) =
        (Ioi (0 : ℝ)).indicator (fun x ↦ gammaPlus α k ((α - 1) / p) * (|u x| ^ p * x ^ (-α))) := by
      ext x; by_cases hx : x ∈ Ioi (0 : ℝ)
      · dsimp only [uPos, kPos]
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
          critHardyWeight_restrictPos_of_pos hp k (mem_Ioi.mp hx)]; ring
      · dsimp only [uPos]
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, abs_zero,
          Real.zero_rpow (zero_lt_one.trans hp).ne', zero_mul]
    rw [hfun, integral_indicator measurableSet_Ioi, integral_const_mul]
  have hRHS : sobolevBregmanForm kPos p uPos = (ENNReal.ofReal p)⁻¹ *
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (bregmanPow p (u x) (u y)) * k x y := by
    rw [sobolevBregmanForm_restrictPos_eq (α := α) (k := k) hp.le huPos_meas]; congr 1
    exact setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        dsimp only [uPos]; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  rwa [hLHS, hRHS] at hineq

private lemma isCompactlySupportedContinuousOn_indicator_Ioi {u : ℝ → ℝ}
    (hu : IsCompactlySupportedContinuousOn ({0}ᶜ) u) :
    IsCompactlySupportedContinuousOn (Ioi (0 : ℝ)) ((Ioi (0 : ℝ)).indicator u) := by
  let uPos : ℝ → ℝ := (Ioi (0 : ℝ)).indicator u
  have hcont : Continuous uPos := by
    rw [continuous_iff_continuousAt]; intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact continuousAt_const.congr ((isOpen_Iio.eventually_mem hx).mono fun y hy ↦
        (Set.indicator_of_notMem (show y ∉ Ioi (0 : ℝ) by
          intro h; linarith [mem_Iio.mp hy, mem_Ioi.mp h]) u).symm)
    · have h0 : (0 : ℝ) ∉ tsupport u := fun h ↦ hu.tsupport_subset h rfl
      exact continuousAt_const.congr (((isClosed_tsupport u).isOpen_compl.eventually_mem h0).mono
        fun y hy ↦ by
          dsimp only [uPos]; by_cases hypos : y ∈ Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem hypos, image_eq_zero_of_notMem_tsupport hy]
          · rw [Set.indicator_of_notMem hypos])
    · exact hu.continuous.continuousAt.congr ((isOpen_Ioi.eventually_mem hx).mono fun y hy ↦
        (Set.indicator_of_mem hy u).symm)
  let K : Set ℝ := tsupport u ∩ Ici (0 : ℝ)
  have hsupp_sub : Function.support uPos ⊆ K := fun x hx ↦ by
    by_cases hxpos : x ∈ Ioi (0 : ℝ)
    · rw [Function.mem_support] at hx
      dsimp only [uPos] at hx; rw [Set.indicator_of_mem hxpos] at hx
      exact ⟨subset_tsupport u hx, (mem_Ioi.mp hxpos).le⟩
    · rw [Function.mem_support] at hx
      dsimp only [uPos] at hx; rw [Set.indicator_of_notMem hxpos] at hx; exact absurd rfl hx
  have htsupp_sub : tsupport uPos ⊆ K :=
    closure_minimal hsupp_sub ((isClosed_tsupport u).inter isClosed_Ici)
  have hK_Ioi : K ⊆ Ioi (0 : ℝ) := fun x hx ↦
    lt_of_le_of_ne hx.2 (Ne.symm (hu.tsupport_subset hx.1))
  exact ⟨hcont, (hu.hasCompactSupport.inter_right isClosed_Ici).of_isClosed_subset
    (isClosed_tsupport uPos) htsupp_sub, htsupp_sub.trans hK_Ioi⟩

private lemma locallyIntegrableOn_indicator_Ioi {W : ℝ → ℝ}
    (hW : LocallyIntegrableOn W (Ioi (0 : ℝ)) volume) :
    LocallyIntegrableOn ((Ioi (0 : ℝ)).indicator W) ({0}ᶜ) volume := by
  intro x hx
  rcases (show x ≠ 0 from hx).lt_or_gt with hx' | hx'
  · refine ⟨Iio 0, nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hx'),
      (integrableOn_zero (μ := volume) (s := Iio (0 : ℝ))).congr_fun (fun y hy ↦
        (Set.indicator_of_notMem (show y ∉ Ioi (0 : ℝ) by
          intro h; linarith [mem_Iio.mp hy, mem_Ioi.mp h]) W).symm) measurableSet_Iio⟩
  · obtain ⟨s, hs, hWs⟩ := hW x hx'
    rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds hx')] at hs
    refine ⟨s ∩ Ioi 0, nhdsWithin_le_nhds (Filter.inter_mem hs (isOpen_Ioi.mem_nhds hx')), ?_⟩
    exact (hWs.mono_set inter_subset_left).congr
      ((ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (ae_restrict_mem measurableSet_Ioi)).mono fun y hy ↦ (Set.indicator_of_mem hy W).symm)

/-- For `0 < α < 2`, `1 < p`, and `k ∈ K_\alpha`, the weight
`x ↦ gammaPlus α k ((α - 1) / p) * x ^ (-α)` is a critical `(k, p)`-Hardy weight on `(0, ∞)`. -/
theorem isCriticalHardyWeightOnHalfLine_gammaPlus {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsHomogKernel α k] (hα₀ : 0 < α) (hα₂ : α < 2) (hp : 1 < p) :
    IsCriticalHardyWeightOnHalfLine k p (fun x ↦ gammaPlus α k ((α - 1) / p) * x ^ (-α)) := by
  let w₀ : ℝ → ℝ := fun x ↦ gammaPlus α k ((α - 1) / p) * x ^ (-α)
  let kPos : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ if 0 < x ∧ 0 < y then k x y else 0
  have : IsHomogKernel α kPos := isHomogKernel_restrictPos
  rw [isCriticalHardyWeightOnHalfLine_iff]
  refine ⟨?_, fun W hW hle ↦ ?_⟩
  · refine ⟨measurable_const.mul (measurable_id.pow_const (-α)), ?_, fun u hu ↦ ?_⟩
    · exact ContinuousOn.locallyIntegrableOn (fun x hx ↦
        (continuousAt_const.mul (Real.continuousAt_rpow_const x (-α)
          (Or.inl hx.ne'))).continuousWithinAt) measurableSet_Ioi
    · have hu_memLp : MemLp u (ENNReal.ofReal p) ((weightMeasure α).restrict (Ioi 0)) :=
        (memLp_weightMeasure_of_isCompactlySupportedContinuousOn (ENNReal.ofReal p)
          (hu.mono fun _ hx ↦ ne_of_gt hx)).restrict (Ioi 0)
      have hmul : ∫ x in Ioi (0 : ℝ), |u x| ^ p * w₀ x =
          gammaPlus α k ((α - 1) / p) * ∫ x in Ioi (0 : ℝ), |u x| ^ p * x ^ (-α) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by dsimp [w₀]; ring
      rw [hmul]; exact halfLine_hardy_inequality hα₀ hα₂ hp hu.measurable hu_memLp
  · let Wext : ℝ → ℝ := (Ioi (0 : ℝ)).indicator W
    have hWext : IsHardyWeight kPos p Wext := by
      refine ⟨hW.1.indicator measurableSet_Ioi, locallyIntegrableOn_indicator_Ioi hW.2.1,
        fun u hu ↦ ?_⟩
      let uPos : ℝ → ℝ := (Ioi (0 : ℝ)).indicator u
      have hLHS : ∫ x, |u x| ^ p * Wext x = ∫ x in Ioi (0 : ℝ), |uPos x| ^ p * W x := by
        have hfun : (fun x ↦ |u x| ^ p * Wext x) =
            (Ioi (0 : ℝ)).indicator (fun x ↦ |uPos x| ^ p * W x) := by
          ext x; by_cases hx : x ∈ Ioi (0 : ℝ)
          · dsimp only [Wext, uPos]; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
              Set.indicator_of_mem hx]
          · dsimp only [Wext]; rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
        rw [hfun, integral_indicator measurableSet_Ioi]
      have hRHS : sobolevBregmanForm kPos p u = (ENNReal.ofReal p)⁻¹ *
          ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
            ENNReal.ofReal (bregmanPow p (uPos x) (uPos y)) * k x y := by
        rw [sobolevBregmanForm_restrictPos_eq (α := α) (k := k) hp.le hu.measurable]; congr 1
        exact setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦
          setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
            dsimp only [uPos]; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
      rw [hLHS, hRHS]; exact hW.2.2 uPos (isCompactlySupportedContinuousOn_indicator_Ioi hu)
    have hle_ext : ∀ᵐ x ∂volume, critHardyWeight α kPos p 1 x ≤ Wext x := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hle] with x hx
      by_cases hxpos : x ∈ Ioi (0 : ℝ)
      · dsimp only [Wext, kPos]
        rw [critHardyWeight_restrictPos_of_pos hp k (mem_Ioi.mp hxpos), Set.indicator_of_mem hxpos]
        exact hx hxpos
      · dsimp only [Wext, kPos]
        rw [critHardyWeight_restrictPos_of_nonpos k (not_lt.mp (mt mem_Ioi.mpr hxpos)),
          Set.indicator_of_notMem hxpos]
    have hae_eq :=
      (isCriticalHardyWeight_critHardyWeight (k := kPos) hα₀ hα₂ hp one_pos).2 Wext hWext hle_ext
    filter_upwards [ae_restrict_of_ae hae_eq, ae_restrict_mem measurableSet_Ioi] with x hxeq hxpos
    dsimp only [Wext, kPos] at hxeq
    rw [Set.indicator_of_mem hxpos,
      critHardyWeight_restrictPos_of_pos hp k (mem_Ioi.mp hxpos)] at hxeq
    exact hxeq

end Papers.arxiv_2608_24389
