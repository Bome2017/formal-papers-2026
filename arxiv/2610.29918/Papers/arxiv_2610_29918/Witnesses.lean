module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam N. Elmachtoub, Tianyi Lin, Wenxuan
   Liu, "Preventing Model Extraction in Contextual Linear Optimization", arXiv:2610.29918 (v1),
   https://arxiv.org/abs/2610.29918. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29918.BoundarySampling
public import Papers.arxiv_2610_29918.Defense

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Concrete Convex Sets, Polytope Instances, and Joint Non-Vacuity Witnesses

Concrete feasible sets (`optSet_closedUnitBall`, `hypercubePolytope`, `knapsackPolytope`,
`irredundantKnapsackPolytope`, `syntheticKnapsackPolytope`, `kuaiRandPolytope`) and joint
intended-domain witnesses (`witness_loss_calibration_and_diagnostic`,
`witness_regret_and_security_expected`, `witness_sample_global_error`).

## Source correspondence
- `sec/attacker.tex` (L18–L20, L35): `arXiv:2610.29918v1`.
- `sec/app.tex` (L270–L276, L290–L295; `\label{eq:knapsack-prob}`,
  `\label{thm:sample-global-error}`).
- `sec/exp.tex` (L4, L10), `sec/defender.tex`
  (`\label{prop:DM-regret}`, `\label{thm:DM-def-BS}`).

## Formalization notes
None.
-/

public section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_2610_29918

/-! ### 1. Euclidean unit ball -/
/-- On the closed Euclidean unit ball, every nonzero cost `c` has unique minimizer `-c / ‖c‖`. -/
theorem optSet_closedUnitBall {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0) :
    optSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) c = {-(‖c‖)⁻¹ • c} := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc; let wStar : EuclideanSpace ℝ (Fin n) := -(‖c‖)⁻¹ • c
  have hw_norm : ‖wStar‖ = 1 := by
    dsimp only [wStar]; rw [neg_smul, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne']
  have hw_mem : wStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hw_norm]
  have hw_inner : ⟪c, wStar⟫_ℝ = -‖c‖ := by
    dsimp only [wStar]; rw [neg_smul, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]; field_simp [hc_pos.ne']
  ext w; rw [mem_optSet_iff, mem_singleton_iff]; refine ⟨fun ⟨hw_ball, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hw_le : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_ball
    have hcw_le : ⟪c, w⟫_ℝ ≤ -‖c‖ := hw_inner ▸ hmin wStar hw_mem
    have hww_ge : 1 ≤ ⟪w, wStar⟫_ℝ := by
      rw [real_inner_comm]; dsimp only [wStar]; rw [neg_smul, inner_neg_left, real_inner_smul_left]
      linarith [(inv_mul_le_iff₀ hc_pos).mpr (by linarith : ⟪c, w⟫_ℝ ≤ ‖c‖ * (-1))]
    have hsq : ‖w - wStar‖ ^ 2 ≤ 0 := by
      rw [norm_sub_pow_two_real, hw_norm]; nlinarith [norm_nonneg w]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  · subst h; refine ⟨hw_mem, fun y hy ↦ ?_⟩
    have hy_le : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hcs : ⟪-c, y⟫_ℝ ≤ ‖c‖ := (real_inner_le_norm (-c) y).trans
      (by rw [norm_neg]; exact mul_le_of_le_one_right hc_pos.le hy_le)
    rw [inner_neg_left] at hcs; linarith [hw_inner]

/-- Optimal decisions on the closed Euclidean unit ball for `c ≠ 0` satisfy `-w = (‖c‖)⁻¹ • c`. -/
theorem neg_eq_inv_norm_smul_of_mem_optSet_closedUnitBall {n : ℕ} {c w : EuclideanSpace ℝ (Fin n)}
    (hc : c ≠ 0) (hw : w ∈ optSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) c) :
    -w = (‖c‖)⁻¹ • c := by
  rw [optSet_closedUnitBall hc, mem_singleton_iff] at hw; rw [hw, neg_smul, neg_neg]

/-! ### 2. Strict-witness and box-budget criteria for irredundant compact polytopes -/
private lemma sum_euclidean_apply {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (j : Fin n) : (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih => simp [ha, ih]

private lemma isCompact_of_subset_unitBox {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hclosed : IsClosed S) (hsub : S ⊆ {w | ∀ j : Fin n, w j ∈ Set.Icc (0 : ℝ) 1}) :
    IsCompact S := by
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [Metric.isBounded_iff_subset_closedBall (c := (0 : EuclideanSpace ℝ (Fin n)))]
  refine ⟨Real.sqrt n, fun w hw ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg w)]
  have hsq : ∑ j : Fin n, ‖w j‖ ^ 2 ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
    have hj := hsub hw j; rw [Real.norm_of_nonneg hj.1]; nlinarith [hj.1, hj.2]
  exact Real.sqrt_le_sqrt (by rw [EuclideanSpace.norm_sq_eq]; simpa using hsq)

private lemma isIrredundantCompactPolytope_of_strict_witnesses {n m : ℕ} (P : LinearPolytope n m)
    (hrow : ∀ i : Fin m, P.rowVec i ≠ 0) (hcomp : IsCompact P.carrier)
    (hstrict_int : ∃ w₀ : EuclideanSpace ℝ (Fin n), ∀ i : Fin m, ⟪P.rowVec i, w₀⟫_ℝ < P.b i)
    (hstrict_facet : ∀ i : Fin m, ∃ x : EuclideanSpace ℝ (Fin n),
      ⟪P.rowVec i, x⟫_ℝ = P.b i ∧ ∀ j : Fin m, j ≠ i → ⟪P.rowVec j, x⟫_ℝ < P.b j) :
    IsIrredundantCompactPolytope P := by
  have hint_ne : (interior P.carrier).Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hstrict_int
    have hU : IsOpen (⋂ i : Fin m, {w | ⟪P.rowVec i, w⟫_ℝ < P.b i}) := isOpen_iInter_of_finite
      fun i ↦ isOpen_lt (continuous_const.inner continuous_id) continuous_const
    exact ⟨w₀, interior_maximal (fun w hw ↦ P.mem_carrier_iff.mpr fun i ↦
      le_of_lt (mem_iInter.mp hw i)) hU (mem_iInter.mpr hw₀)⟩
  have hvspan_P : vectorSpan ℝ P.carrier = ⊤ := by
    obtain ⟨p, hp⟩ := hint_ne; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    rw [eq_top_iff]; intro v _; let t : ℝ := r / (2 * (‖v‖ + 1))
    have ht : 0 < t := div_pos hr (by positivity)
    have hmem : p + t • v ∈ P.carrier := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp only [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
      nlinarith [norm_nonneg v]
    have hsub : t • v ∈ vectorSpan ℝ P.carrier := by
      simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hmem (interior_subset hp)
    simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ P.carrier).smul_mem t⁻¹ hsub
  have hmem_f : ∀ i : Fin m, ∃ x ∈ P.facet i, ∀ j ≠ i, ⟪P.rowVec j, x⟫_ℝ < P.b j := fun i ↦ by
    obtain ⟨x, hxi, hxj⟩ := hstrict_facet i
    exact ⟨x, P.mem_facet_iff.mpr ⟨P.mem_carrier_iff.mpr fun j ↦
      if hj : j = i then hj ▸ hxi.le else (hxj j hj).le, hxi⟩, hxj⟩
  refine ⟨hrow, hcomp, hint_ne, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨x, hx_facet, hxj⟩ := hmem_f i
    have hxi : ⟪P.rowVec i, x⟫_ℝ = P.b i := (P.mem_facet_iff.mp hx_facet).2
    have hsupp : P.facet i = Convex.supportFaceSet P.carrier (P.rowVec i) := by
      ext y; rw [P.mem_facet_iff, Convex.mem_supportFaceSet_iff]
      refine ⟨fun ⟨hyP, hyi⟩ ↦ ⟨hyP, fun z hzP ↦ ?_⟩, fun ⟨hyP, hmax⟩ ↦ ⟨hyP, ?_⟩⟩
      · rw [real_inner_comm (P.rowVec i) z, real_inner_comm (P.rowVec i) y, hyi]
        exact P.mem_carrier_iff.mp hzP i
      · refine le_antisymm (P.mem_carrier_iff.mp hyP i) ?_
        have := hmax x (P.mem_facet_iff.mp hx_facet).1
        rwa [real_inner_comm (P.rowVec i) x, hxi, real_inner_comm (P.rowVec i) y] at this
    have hvspan_F : vectorSpan ℝ (P.facet i) =
        (Submodule.span ℝ ({P.rowVec i} : Set (EuclideanSpace ℝ (Fin n))))ᗮ := by
      refine le_antisymm ?_ fun v hv ↦ ?_
      · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩; dsimp only
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub,
          inner_sub_right, (P.mem_facet_iff.mp ha).2, (P.mem_facet_iff.mp hb).2, sub_self]
      · rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hv; classical
        let J : Finset (Fin m) := Finset.univ.filter (fun j ↦ j ≠ i)
        have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ j ∈ J, ⟪P.rowVec j, x + t • v⟫_ℝ < P.b j :=
          (Filter.eventually_all_finset J).mpr fun j hj ↦ by
            have hcont : Continuous fun t : ℝ ↦ ⟪P.rowVec j, x + t • v⟫_ℝ :=
              continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
            exact (hcont.continuousAt (x := (0 : ℝ))).eventually_lt continuousAt_const
              (by simpa using hxj j (Finset.mem_filter.mp hj).2)
        obtain ⟨t, ht_pos, ht_lt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
          (hev.filter_mono nhdsWithin_le_nhds)).exists
        have hi_eq : ⟪P.rowVec i, x + t • v⟫_ℝ = P.b i := by
          rw [inner_add_right, real_inner_smul_right, hxi, hv, mul_zero, add_zero]
        have hxt_facet : x + t • v ∈ P.facet i := P.mem_facet_iff.mpr ⟨P.mem_carrier_iff.mpr
          fun j ↦ if hj : j = i then hj ▸ hi_eq.le
            else (ht_lt j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).le, hi_eq⟩
        have hsub : t • v ∈ vectorSpan ℝ (P.facet i) := by
          simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hxt_facet hx_facet
        simpa [inv_smul_smul₀ (mem_Ioi.mp ht_pos).ne'] using
          (vectorSpan ℝ (P.facet i)).smul_mem t⁻¹ hsub
    rw [Convex.isFacet_iff_finrank_vectorSpan]
    refine ⟨hsupp ▸ Convex.isFace_supportFaceSet P.carrier (P.rowVec i), ⟨x, hx_facet⟩, ?_⟩
    rw [hvspan_F, hvspan_P, finrank_top]
    have horth := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ ({P.rowVec i} : Set (EuclideanSpace ℝ (Fin n))))
    rwa [finrank_span_singleton (hrow i), add_comm] at horth
  · by_contra hne; obtain ⟨x, hx_fi, hxj⟩ := hmem_f i
    exact (hxj j (Ne.symm hne)).ne (P.mem_facet_iff.mp (hij ▸ hx_fi)).2
private lemma single_neg_linearIndependent (n : ℕ) :
    LinearIndependent ℝ (fun i : Fin n ↦ -EuclideanSpace.single i (1 : ℝ)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg j
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hg
  rw [sum_euclidean_apply, PiLp.zero_apply] at hj
  simp only [PiLp.smul_apply, PiLp.neg_apply, PiLp.single_apply, smul_eq_mul] at hj
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp)] at hj; simpa using hj
private def IsBoxBudgetPresentation {n m u : ℕ} (P : LinearPolytope n m) (u_coord : Fin u → Fin n)
    (a : Fin n → ℝ) (b : ℝ) : Prop :=
  m = n + u + 1 ∧ (∀ (i : Fin m) (hi : i.val < n),
    P.rowVec i = -EuclideanSpace.single ⟨i.val, hi⟩ 1 ∧ P.b i = 0) ∧
  (∀ (i : Fin m) (_ : ¬ i.val < n) (hi2 : i.val < n + u),
    P.rowVec i = EuclideanSpace.single (u_coord ⟨i.val - n, by omega⟩) 1 ∧ P.b i = 1) ∧
  (∀ (i : Fin m), ¬ i.val < n + u → P.rowVec i = WithLp.toLp 2 a ∧ P.b i = b)
private lemma carrier_of_boxBudget {n m u : ℕ} {P : LinearPolytope n m} {u_coord : Fin u → Fin n}
    {a : Fin n → ℝ} {b : ℝ} (hbox : IsBoxBudgetPresentation P u_coord a b)
    (hcov : ∀ r : Fin n,
      (∃ k : Fin u, u_coord k = r) ∨ (0 < a r ∧ b ≤ a r ∧ ∀ j : Fin n, 0 ≤ a j)) :
    P.carrier = {w | (∀ i : Fin n, w i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i : Fin n, a i * w i ≤ b} := by
  obtain ⟨hm, hlow, hup, hbud⟩ := hbox; ext w; rw [LinearPolytope.mem_carrier_iff, mem_ofPred_eq]
  refine ⟨fun hw ↦ ?_, fun ⟨hw_box, hw_bud⟩ i ↦ ?_⟩
  · have hw0 : ∀ r : Fin n, 0 ≤ w r := fun r ↦ by
      obtain ⟨hrv, hb0⟩ := hlow ⟨r.val, by omega⟩ r.isLt; have h := hw ⟨r.val, by omega⟩
      rw [hrv, hb0, inner_neg_left, EuclideanSpace.inner_single_left] at h; simp at h; linarith
    have hw_b : ∑ j : Fin n, a j * w j ≤ b := by
      let idx : Fin m := ⟨n + u, by omega⟩
      obtain ⟨hrv, hbb⟩ := hbud idx (by simp [idx]); have h := hw idx
      rw [hrv, hbb] at h; simpa [PiLp.inner_apply, mul_comm] using h
    refine ⟨fun r ↦ ⟨hw0 r, ?_⟩, hw_b⟩
    rcases hcov r with ⟨k, rfl⟩ | ⟨har_pos, hb_le, ha_nn⟩
    · let idx : Fin m := ⟨n + k.val, by omega⟩
      have hi12 : ¬ idx.val < n ∧ idx.val < n + u := ⟨by dsimp [idx]; omega, by dsimp [idx]; omega⟩
      obtain ⟨hrv, hb1⟩ := hup idx hi12.1 hi12.2; have h := hw idx
      rw [hrv, hb1, EuclideanSpace.inner_single_left] at h
      have hk_eq : (⟨idx.val - n, by omega⟩ : Fin u) = k := Fin.ext (by dsimp [idx]; omega)
      simpa [hk_eq] using h
    · have := Finset.single_le_sum (fun j _ ↦ mul_nonneg (ha_nn j) (hw0 j)) (Finset.mem_univ r)
      exact le_of_mul_le_mul_left (by linarith : a r * w r ≤ a r * 1) har_pos
  · by_cases hi1 : i.val < n
    · rw [(hlow i hi1).1, (hlow i hi1).2, inner_neg_left, EuclideanSpace.inner_single_left]
      simpa using (hw_box ⟨i.val, hi1⟩).1
    · by_cases hi2 : i.val < n + u
      · obtain ⟨hrv, hb1⟩ := hup i hi1 hi2; rw [hrv, hb1, EuclideanSpace.inner_single_left]
        simpa using (hw_box (u_coord ⟨i.val - n, by omega⟩)).2
      · obtain ⟨hrv, hbb⟩ := hbud i hi2; rw [hrv, hbb]
        simpa [PiLp.inner_apply, mul_comm] using hw_bud
private lemma isIrredundantCompactPolytope_of_boxBudget {n m u : ℕ} {P : LinearPolytope n m}
    {u_coord : Fin u → Fin n} {a : Fin n → ℝ} {b : ℝ} (hbox : IsBoxBudgetPresentation P u_coord a b)
    (hu_inj : Function.Injective u_coord) (ha : ∀ i : Fin n, 0 < a i) (hb : 0 < b)
    (hbsum : b < ∑ i : Fin n, a i) (hu_lt : ∀ k : Fin u, a (u_coord k) < b)
    (hcar : P.carrier = {w | (∀ i : Fin n, w i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i : Fin n, a i * w i ≤ b}) :
    IsIrredundantCompactPolytope P := by
  obtain ⟨hm, hlow, hup, hbud⟩ := hbox
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; rw [Finset.univ_eq_empty, Finset.sum_empty] at hbsum; linarith
  let S : ℝ := ∑ j : Fin n, a j; have hS_pos : 0 < S := lt_trans hb hbsum
  let t : ℝ := min (1 / 2) (b / (2 * S))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hb (by positivity))
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have htS_lt : S * t < b := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right (1 / 2) (b / (2 * S))) hS_pos.le
    linarith [show S * (b / (2 * S)) = b / 2 by field_simp [hS_pos.ne']]
  have hlt_all : ∀ (j : Fin m) {f : Fin n → ℝ}, (∀ hj : j.val < n, 0 < f ⟨j.val, hj⟩) →
      (∀ (_ : ¬ j.val < n) (hj2 : j.val < n + u), f (u_coord ⟨j.val - n, by omega⟩) < 1) →
      (¬ j.val < n + u → ∑ k : Fin n, a k * f k < b) →
      ⟪P.rowVec j, WithLp.toLp 2 f⟫_ℝ < P.b j := fun j {f} h1 h2 h3 ↦ by
    by_cases hj1 : j.val < n
    · rw [(hlow j hj1).1, (hlow j hj1).2, inner_neg_left, EuclideanSpace.inner_single_left]
      simpa using h1 hj1
    · by_cases hj2 : j.val < n + u
      · rw [(hup j hj1 hj2).1, (hup j hj1 hj2).2, EuclideanSpace.inner_single_left]
        simpa using h2 hj1 hj2
      · rw [(hbud j hj2).1, (hbud j hj2).2]; simpa [PiLp.inner_apply, mul_comm] using h3 hj2
  refine isIrredundantCompactPolytope_of_strict_witnesses P (fun i ↦ ?_)
    (isCompact_of_subset_unitBox P.isClosed_carrier fun w hw ↦ (hcar ▸ hw).1)
    ⟨WithLp.toLp 2 (fun _ ↦ t), fun j ↦ hlt_all j (fun _ ↦ ht_pos) (fun _ _ ↦ ht_lt1)
      fun _ ↦ by rwa [← Finset.sum_mul]⟩ (fun i ↦ ?_)
  · by_cases hi1 : i.val < n
    · rw [(hlow i hi1).1, neg_ne_zero]; intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨i.val, hi1⟩) h0; simp at this
    · by_cases hi2 : i.val < n + u
      · rw [(hup i hi1 hi2).1]; intro h0
        have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v (u_coord ⟨i.val - n, by omega⟩)) h0
        simp at this
      · rw [(hbud i hi2).1]; intro h0
        have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h0
        simp only [PiLp.zero_apply] at this; change a ⟨0, hn⟩ = 0 at this; linarith [ha ⟨0, hn⟩]
  · by_cases hi1 : i.val < n
    · let r : Fin n := ⟨i.val, hi1⟩
      refine ⟨WithLp.toLp 2 (fun k ↦ if k = r then (0 : ℝ) else t), ?_,
        fun j hj ↦ hlt_all j (fun hj1 ↦ ?_) (fun _ _ ↦ by split_ifs <;> linarith) fun _ ↦ ?_⟩
      · rw [(hlow i hi1).1, (hlow i hi1).2, inner_neg_left, EuclideanSpace.inner_single_left]
        simp [r]
      · have hkr : (⟨j.val, hj1⟩ : Fin n) ≠ r := fun heq ↦
          hj (Fin.ext (by have := congrArg Fin.val heq; simpa [r] using this))
        simpa [hkr] using ht_pos
      · have hle : ∑ k : Fin n, a k * (if k = r then (0 : ℝ) else t) ≤ ∑ k : Fin n, a k * t :=
          Finset.sum_le_sum fun k _ ↦ by
            rcases eq_or_ne k r with rfl | hkr
            · simp only [↓reduceIte, mul_zero]; exact mul_nonneg (ha r).le ht_pos.le
            · simp [hkr]
        rw [← Finset.sum_mul] at hle; linarith
    · by_cases hi2 : i.val < n + u
      · let ku : Fin u := ⟨i.val - n, by omega⟩; let r : Fin n := u_coord ku
        have har : a r < b := hu_lt ku; let ε : ℝ := min (1 / 2) ((b - a r) / (2 * S))
        have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr har) (by positivity))
        have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        refine ⟨WithLp.toLp 2 (fun k ↦ if k = r then (1 : ℝ) else ε), ?_,
          fun j hj ↦ hlt_all j (fun _ ↦ by split_ifs <;> linarith) (fun _ hj2 ↦ ?_) fun _ ↦ ?_⟩
        · rw [(hup i hi1 hi2).1, (hup i hi1 hi2).2, EuclideanSpace.inner_single_left]; simp [r, ku]
        · have hkr : u_coord ⟨j.val - n, by omega⟩ ≠ r := fun heq ↦ by
            have hfin := congrArg Fin.val (hu_inj heq)
            dsimp only [ku] at hfin; exact hj (Fin.ext (by omega))
          simpa [hkr] using hε_lt1
        · have hsum_le : ∑ k : Fin n, a k * (if k = r then (1 : ℝ) else ε) ≤ a r + S * ε := calc
            ∑ k : Fin n, a k * (if k = r then (1 : ℝ) else ε) ≤
                ∑ k : Fin n, ((if k = r then a r else 0) + a k * ε) :=
              Finset.sum_le_sum fun k _ ↦ by
                rcases eq_or_ne k r with rfl | hkr
                · simp only [↓reduceIte, mul_one]
                  exact le_add_of_nonneg_right (mul_nonneg (ha r).le hε_pos.le)
                · simp [hkr]
            _ = a r + S * ε := by rw [Finset.sum_add_distrib]; simp [S, ← Finset.sum_mul]
          have hmul := mul_le_mul_of_nonneg_left
            (min_le_right (1 / 2) ((b - a r) / (2 * S))) hS_pos.le
          linarith [show S * ((b - a r) / (2 * S)) = (b - a r) / 2 by field_simp [hS_pos.ne']]
      · refine ⟨WithLp.toLp 2 (fun _ ↦ b / S), ?_, fun j hj ↦ hlt_all j
          (fun _ ↦ div_pos hb hS_pos) (fun _ _ ↦ (div_lt_one hS_pos).mpr hbsum)
          fun hj2 ↦ False.elim (hj (Fin.ext (by omega)))⟩
        rw [(hbud i hi2).1, (hbud i hi2).2]; simp only [PiLp.inner_apply, RCLike.inner_apply,
          starRingEnd_apply, star_trivial, mul_comm (b / S), ← Finset.sum_mul]
        exact mul_div_cancel₀ b hS_pos.ne'
private lemma hasDependentFacetNormals_of_boxBudget {n m u : ℕ} {P : LinearPolytope n m}
    {u_coord : Fin u → Fin n} {a : Fin n → ℝ} {b : ℝ} (hbox : IsBoxBudgetPresentation P u_coord a b)
    (ha : ∀ i : Fin n, 0 < a i) : HasDependentFacetNormals P := by
  obtain ⟨hm, hlow, _, hbud⟩ := hbox
  rw [hasDependentFacetNormals_def, hasDependentFacetNormalsOn_def]
  let idx : Fin n → Fin m := fun i ↦ ⟨i.val, by omega⟩; let k : Fin m := ⟨n + u, by omega⟩
  have hrow : ∀ i : Fin n, P.rowVec (idx i) = -EuclideanSpace.single i 1 :=
    fun i ↦ (hlow (idx i) i.isLt).1
  refine ⟨idx, k, fun i ↦ -a i, fun _ ↦ Finset.mem_univ _, Finset.mem_univ _, ?_,
    by simpa [hrow] using single_neg_linearIndependent n, fun i ↦ neg_ne_zero.mpr (ha i).ne', ?_⟩
  · rintro ⟨i, hi⟩; have hval := congrArg Fin.val hi; dsimp only [idx, k] at hval; omega
  · rw [(hbud k (by simp [k])).1]; ext j; rw [sum_euclidean_apply]
    simp only [hrow, PiLp.smul_apply, PiLp.neg_apply, PiLp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp)]; simp

/-! ### 3. Unit hypercube $[0, 1]^n$ -/
/-- Standard half-space presentation of $[0, 1]^n$ with `n` lower and `n` upper rows. -/
def hypercubePolytope (n : ℕ) : LinearPolytope n (2 * n) where
  A i j := if i.val < n then (if j.val = i.val then -1 else 0)
    else (if j.val = i.val - n then 1 else 0)
  b i := if i.val < n then 0 else 1
private lemma hypercube_row_lt {n : ℕ} {i : Fin (2 * n)} (hi : i.val < n) :
    (hypercubePolytope n).rowVec i = -EuclideanSpace.single ⟨i.val, hi⟩ (1 : ℝ) := by
  ext j; simp only [LinearPolytope.rowVec_apply, hypercubePolytope, hi, ↓reduceIte,
    PiLp.neg_apply, PiLp.single_apply, Fin.ext_iff]; split_ifs <;> ring
private lemma hypercube_row_ge {n : ℕ} {i : Fin (2 * n)} (hi : ¬ i.val < n) :
    (hypercubePolytope n).rowVec i = EuclideanSpace.single ⟨i.val - n, by omega⟩ (1 : ℝ) := by
  ext j; simp [LinearPolytope.rowVec_apply, hypercubePolytope, hi, PiLp.single_apply, Fin.ext_iff]
private lemma hypercube_in_lt {n : ℕ} {i : Fin (2 * n)} (hi : i.val < n)
    (w : EuclideanSpace ℝ (Fin n)) : ⟪(hypercubePolytope n).rowVec i, w⟫_ℝ = -w ⟨i.val, hi⟩ := by
  rw [hypercube_row_lt hi, inner_neg_left, EuclideanSpace.inner_single_left]; simp
private lemma hypercube_in_ge {n : ℕ} {i : Fin (2 * n)} (hi : ¬ i.val < n)
    (w : EuclideanSpace ℝ (Fin n)) :
    ⟪(hypercubePolytope n).rowVec i, w⟫_ℝ = w ⟨i.val - n, by omega⟩ := by
  rw [hypercube_row_ge hi, EuclideanSpace.inner_single_left]; simp

/-- The feasible set of `hypercubePolytope n` is the unit hypercube $[0, 1]^n$. -/
theorem carrier_hypercubePolytope (n : ℕ) :
    (hypercubePolytope n).carrier = {w | ∀ i : Fin n, w i ∈ Set.Icc (0 : ℝ) 1} := by
  ext w; rw [LinearPolytope.mem_carrier_iff, mem_ofPred_eq]
  refine ⟨fun hw r ↦ ⟨?_, ?_⟩, fun hw i ↦ ?_⟩
  · have h := hw ⟨r.val, by omega⟩; rw [hypercube_in_lt r.isLt] at h
    simp only [hypercubePolytope, r.isLt, ↓reduceIte] at h; linarith
  · have h := hw ⟨n + r.val, by omega⟩; have hge : ¬ (n + r.val < n) := by omega
    rw [hypercube_in_ge (i := ⟨n + r.val, by omega⟩) hge] at h
    simp only [hypercubePolytope, hge, ↓reduceIte] at h; simpa [Nat.add_sub_cancel_left] using h
  · by_cases hi : i.val < n
    · rw [hypercube_in_lt hi]; simp only [hypercubePolytope, hi, ↓reduceIte]
      linarith [(hw ⟨i.val, hi⟩).1]
    · rw [hypercube_in_ge hi]; simpa [hypercubePolytope, hi] using (hw ⟨i.val - n, by omega⟩).2

/-- `hypercubePolytope n` is a compact, full-dimensional, irredundant polytope. -/
theorem isIrredundantCompactPolytope_hypercubePolytope (n : ℕ) :
    IsIrredundantCompactPolytope (hypercubePolytope n) := by
  have hlt : ∀ (j : Fin (2 * n)) {f : Fin n → ℝ}, (∀ hj : j.val < n, 0 < f ⟨j.val, hj⟩) →
      (∀ _ : ¬ j.val < n, f ⟨j.val - n, by omega⟩ < 1) →
      ⟪(hypercubePolytope n).rowVec j, WithLp.toLp 2 f⟫_ℝ < (hypercubePolytope n).b j :=
    fun j {f} h1 h2 ↦ by
      by_cases hj : j.val < n
      · rw [hypercube_in_lt hj]; simp only [hypercubePolytope, hj, ↓reduceIte]; linarith [h1 hj]
      · rw [hypercube_in_ge hj]; simpa [hypercubePolytope, hj] using h2 hj
  refine isIrredundantCompactPolytope_of_strict_witnesses (hypercubePolytope n) (fun i ↦ ?_)
    (isCompact_of_subset_unitBox (hypercubePolytope n).isClosed_carrier
      (carrier_hypercubePolytope n).subset)
    ⟨WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ)), fun j ↦ hlt j (fun _ ↦ by norm_num) fun _ ↦ by norm_num⟩
    fun i ↦ ?_
  · by_cases hi : i.val < n
    · rw [hypercube_row_lt hi, neg_ne_zero]; intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨i.val, hi⟩) h0; simp at this
    · rw [hypercube_row_ge hi]; intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨i.val - n, by omega⟩) h0; simp at this
  · by_cases hi : i.val < n
    · let r : Fin n := ⟨i.val, hi⟩
      refine ⟨WithLp.toLp 2 (fun k ↦ if k = r then (0 : ℝ) else 1 / 2), ?_, fun j hj ↦
        hlt j (fun hj_lt ↦ ?_) fun _ ↦ by split_ifs <;> norm_num⟩
      · rw [hypercube_in_lt hi]; simp [hypercubePolytope, hi, r]
      · simp [show (⟨j.val, hj_lt⟩ : Fin n) ≠ r from fun heq ↦
          hj (Fin.ext (by have := congrArg Fin.val heq; simpa [r] using this))]
    · let r : Fin n := ⟨i.val - n, by omega⟩
      refine ⟨WithLp.toLp 2 (fun k ↦ if k = r then (1 : ℝ) else 1 / 2), ?_, fun j hj ↦
        hlt j (fun _ ↦ by split_ifs <;> norm_num) fun _ ↦ ?_⟩
      · rw [hypercube_in_ge hi]; simp [hypercubePolytope, hi, r]
      · have hkr : (⟨j.val - n, by omega⟩ : Fin n) ≠ r := fun heq ↦ by
          have hval := congrArg Fin.val heq; dsimp only [r] at hval; exact hj (Fin.ext (by omega))
        simp [hkr]; norm_num

/-- For $n \ge 2$, the unit hypercube $[0, 1]^n$ does not satisfy `HasDependentFacetNormals`. -/
theorem not_hasDependentFacetNormals_hypercubePolytope {n : ℕ} (hn2 : 2 ≤ n) :
    ¬ HasDependentFacetNormals (hypercubePolytope n) := by
  rw [hasDependentFacetNormals_def, hasDependentFacetNormalsOn_def]
  rintro ⟨idx, k, β, -, -, -, hlin, hβ, hsum⟩
  let coord : Fin (2 * n) → Fin n := fun m ↦
    if hm : m.val < n then ⟨m.val, hm⟩ else ⟨m.val - n, by omega⟩
  let sgn : Fin (2 * n) → ℝ := fun m ↦ if m.val < n then -1 else 1
  have hrow_eq : ∀ m : Fin (2 * n),
      (hypercubePolytope n).rowVec m = sgn m • EuclideanSpace.single (coord m) 1 := fun m ↦ by
    by_cases hm : m.val < n <;> simp [coord, sgn, hm, hypercube_row_lt, hypercube_row_ge]
  have hsgn_ne : ∀ m : Fin (2 * n), sgn m ≠ 0 := fun m ↦ by dsimp [sgn]; split_ifs <;> norm_num
  have hinj : Function.Injective (fun i : Fin n ↦ coord (idx i)) := by
    intro i₁ i₂ heq; dsimp only at heq; by_contra hne
    let g (i : Fin n) := if i = i₁ then sgn (idx i₂) else if i = i₂ then -sgn (idx i₁) else 0
    have hg0 : ∑ i : Fin n, g i • (hypercubePolytope n).rowVec (idx i) = 0 := by
      rw [← Finset.sum_subset (s₁ := {i₁, i₂}) (Finset.subset_univ _) fun i _ hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; simp [g, hi.1, hi.2]]
      rw [Finset.sum_pair hne]; simp only [g, ↓reduceIte, Ne.symm hne, hrow_eq, smul_smul, heq]
      rw [← add_smul, show sgn (idx i₂) * sgn (idx i₁) + -sgn (idx i₁) * sgn (idx i₂) = 0 by ring,
        zero_smul]
    have hi₁ := Fintype.linearIndependent_iff.mp hlin g hg0 i₁
    simp only [g, ↓reduceIte] at hi₁; exact hsgn_ne (idx i₂) hi₁
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  obtain ⟨iStar, hiStar_ne⟩ : ∃ iStar : Fin n, coord (idx iStar) ≠ coord k :=
    if h0 : coord (idx i₀) = coord k then
      ⟨i₁, fun h1 ↦ by have := hinj (h0.trans h1.symm); simp [i₀, i₁, Fin.ext_iff] at this⟩
    else ⟨i₀, h0⟩
  have heval := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v (coord (idx iStar))) hsum
  rw [hrow_eq k, sum_euclidean_apply] at heval; simp only [PiLp.smul_apply, smul_eq_mul] at heval
  have hlhs : sgn k * (EuclideanSpace.single (coord k) (1 : ℝ)) (coord (idx iStar)) = 0 := by
    simp [hiStar_ne]
  have hrhs : (∑ i : Fin n, β i * ((hypercubePolytope n).rowVec (idx i) (coord (idx iStar)))) =
      β iStar * sgn (idx iStar) := by
    rw [Finset.sum_eq_single iStar (fun i _ hi_ne ↦ ?_) (by simp)]; · rw [hrow_eq (idx iStar)]; simp
    rw [hrow_eq (idx i)]; simp [show coord (idx iStar) ≠ coord (idx i) from fun h ↦
      hi_ne (hinj h.symm)]
  rw [hlhs, hrhs] at heval
  exact hβ iStar ((mul_eq_zero.mp heval.symm).resolve_right (hsgn_ne (idx iStar)))

/-- No inverse feasibility loss calibrates prediction loss on `hypercubePolytope n` ($n \ge 2$). -/
theorem hypercubePolytope_not_calibratesPredLoss {n d : ℕ} (hn2 : 2 ≤ n)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector (hypercubePolytope n).carrier wStar)
    {P_DM : Matrix (Fin n) (Fin d) ℝ} (hrank : P_DM.rank = n) :
    ∀ L, IsInvFeasibilityLoss (isIrredundantCompactPolytope_hypercubePolytope n) L →
      ¬ CalibratesPredLoss (isIrredundantCompactPolytope_hypercubePolytope n) wStar P_DM L := by
  refine lem_invariant_calibration_hypercube hn2 (isIrredundantCompactPolytope_hypercubePolytope n)
    0 zero_lt_one (U := (1 : Matrix (Fin n) (Fin n) ℝ)) (by simp) ?_ hwStar hrank
  rw [carrier_hypercubePolytope]; ext w
  simp only [mem_ofPred_eq, Matrix.one_mulVec, WithLp.toLp_ofLp, one_smul, zero_add]
  exact ⟨fun hw ↦ ⟨w, hw, rfl⟩, fun ⟨z, hz, hwz⟩ ↦ hwz ▸ hz⟩

/-! ### 4. Fractional knapsack polytopes -/
/-- Full $(2n + 1)$-constraint half-space presentation of $\{w \in [0, 1]^n : a^\top w \le b\}$. -/
def knapsackPolytope {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : LinearPolytope n (2 * n + 1) where
  A i j := if i.val < n then (if j.val = i.val then -1 else 0)
    else if i.val < 2 * n then (if j.val = i.val - n then 1 else 0) else a j
  b i := if i.val < n then 0 else if i.val < 2 * n then 1 else b
private lemma isBoxBudget_knapsackPolytope {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    IsBoxBudgetPresentation (knapsackPolytope a b) id a b := by
  refine ⟨by omega, fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi2 ↦ ?_⟩
  · exact ⟨by ext j; simp only [LinearPolytope.rowVec_apply, knapsackPolytope, hi, ↓reduceIte,
      PiLp.neg_apply, PiLp.single_apply, Fin.ext_iff]; split_ifs <;> ring,
      by simp [knapsackPolytope, hi]⟩
  · have hi2' : i.val < 2 * n := by omega
    exact ⟨by ext j; simp [LinearPolytope.rowVec_apply, knapsackPolytope, hi1, hi2',
      PiLp.single_apply, Fin.ext_iff], by simp [knapsackPolytope, hi1, hi2']⟩
  · have hi12 : ¬ i.val < n ∧ ¬ i.val < 2 * n := ⟨by omega, by omega⟩
    exact ⟨by ext j; simp [LinearPolytope.rowVec_apply, knapsackPolytope, hi12.1, hi12.2],
      by simp [knapsackPolytope, hi12.1, hi12.2]⟩

/-- The feasible set of `knapsackPolytope a b` is $\{w \in [0, 1]^n : \sum_i a_i w_i \le b\}$. -/
theorem carrier_knapsackPolytope {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : (knapsackPolytope a b).carrier =
    {w | (∀ i : Fin n, w i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i : Fin n, a i * w i ≤ b} :=
  carrier_of_boxBudget (isBoxBudget_knapsackPolytope a b) fun r ↦ Or.inl ⟨r, rfl⟩

/-- For $n \ge 1$, $0 < a_i < b$, and $b < \sum_i a_i$, `knapsackPolytope a b` is irredundant. -/
theorem isIrredundantCompactPolytope_knapsackPolytope {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℝ} {b : ℝ} (ha : ∀ i : Fin n, 0 < a i) (hab : ∀ i : Fin n, a i < b)
    (hbsum : b < ∑ i : Fin n, a i) : IsIrredundantCompactPolytope (knapsackPolytope a b) :=
  isIrredundantCompactPolytope_of_boxBudget (isBoxBudget_knapsackPolytope a b)
    Function.injective_id ha (lt_trans (ha ⟨0, hn⟩) (hab ⟨0, hn⟩)) hbsum hab
    (carrier_knapsackPolytope a b)

/-- Whenever `∀ i, 0 < a i`, `knapsackPolytope a b` satisfies `HasDependentFacetNormals`. -/
theorem hasDependentFacetNormals_knapsackPolytope {n : ℕ} {a : Fin n → ℝ} (b : ℝ)
    (ha : ∀ i : Fin n, 0 < a i) : HasDependentFacetNormals (knapsackPolytope a b) :=
  hasDependentFacetNormals_of_boxBudget (isBoxBudget_knapsackPolytope a b) ha

/-- Finset of coordinate indices `i` with non-redundant upper bound $w_i \le 1$ (`a i < b`). -/
noncomputable def knapsackUpperFinset {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : Finset (Fin n) :=
  (Set.toFinite {i : Fin n | a i < b}).toFinset

@[simp, grind =]
theorem mem_knapsackUpperFinset_iff {n : ℕ} {a : Fin n → ℝ} {b : ℝ} {i : Fin n} :
    i ∈ knapsackUpperFinset a b ↔ a i < b := by
  dsimp [knapsackUpperFinset]; rw [Set.Finite.mem_toFinset]; rfl

/-- Irredundant knapsack presentation keeping $w_i \le 1$ only on `knapsackUpperFinset a b`. -/
noncomputable def irredundantKnapsackPolytope {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    LinearPolytope n (n + (knapsackUpperFinset a b).card + 1) where
  A i j := if _h0 : i.val < n then (if j.val = i.val then -1 else 0)
    else if _h1 : i.val < n + (knapsackUpperFinset a b).card then
      if j = ((knapsackUpperFinset a b).equivFin.symm ⟨i.val - n, by omega⟩).1 then 1 else 0
    else a j
  b i := if i.val < n then 0 else if i.val < n + (knapsackUpperFinset a b).card then 1 else b
private lemma isBoxBudget_irredundantKnapsack {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    IsBoxBudgetPresentation (irredundantKnapsackPolytope a b)
      (fun k ↦ ((knapsackUpperFinset a b).equivFin.symm k).1) a b := by
  refine ⟨rfl, fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi2 ↦ ?_⟩
  · exact ⟨by ext j; simp only [LinearPolytope.rowVec_apply, irredundantKnapsackPolytope, hi,
      ↓reduceDIte, PiLp.neg_apply, PiLp.single_apply, Fin.ext_iff]; split_ifs <;> ring,
      by simp [irredundantKnapsackPolytope, hi]⟩
  · exact ⟨by ext j; simp [LinearPolytope.rowVec_apply, irredundantKnapsackPolytope, hi1, hi2,
      PiLp.single_apply], by simp [irredundantKnapsackPolytope, hi1, hi2]⟩
  · have hi1 : ¬ i.val < n := by omega
    exact ⟨by ext j; simp [LinearPolytope.rowVec_apply, irredundantKnapsackPolytope, hi1, hi2],
      by simp [irredundantKnapsackPolytope, hi1, hi2]⟩

/-- For `∀ i, 0 < a i`, `(irredundantKnapsackPolytope a b).carrier` is the knapsack polytope. -/
theorem carrier_irredundantKnapsackPolytope {n : ℕ} {a : Fin n → ℝ} (b : ℝ)
    (ha : ∀ i : Fin n, 0 < a i) : (irredundantKnapsackPolytope a b).carrier =
      {w | (∀ i : Fin n, w i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i : Fin n, a i * w i ≤ b} :=
  carrier_of_boxBudget (isBoxBudget_irredundantKnapsack a b) fun r ↦ if hr : a r < b then
    Or.inl ⟨(knapsackUpperFinset a b).equivFin ⟨r, mem_knapsackUpperFinset_iff.mpr hr⟩, by simp⟩
  else Or.inr ⟨ha r, not_lt.mp hr, fun j ↦ (ha j).le⟩

/-- For $a_i > 0$ and $0 < b < \sum_i a_i$, `irredundantKnapsackPolytope a b` is irredundant. -/
theorem isIrredundantCompactPolytope_irredundantKnapsackPolytope {n : ℕ} {a : Fin n → ℝ} {b : ℝ}
    (ha : ∀ i : Fin n, 0 < a i) (hb : 0 < b) (hbsum : b < ∑ i : Fin n, a i) :
    IsIrredundantCompactPolytope (irredundantKnapsackPolytope a b) :=
  isIrredundantCompactPolytope_of_boxBudget (isBoxBudget_irredundantKnapsack a b)
    (Subtype.val_injective.comp (knapsackUpperFinset a b).equivFin.symm.injective) ha hb hbsum
    (fun k ↦ mem_knapsackUpperFinset_iff.mp ((knapsackUpperFinset a b).equivFin.symm k).2)
    (carrier_irredundantKnapsackPolytope b ha)

/-- For `∀ i, 0 < a i`, `irredundantKnapsackPolytope a b` satisfies `HasDependentFacetNormals`. -/
theorem hasDependentFacetNormals_irredundantKnapsackPolytope {n : ℕ} {a : Fin n → ℝ} (b : ℝ)
    (ha : ∀ i : Fin n, 0 < a i) : HasDependentFacetNormals (irredundantKnapsackPolytope a b) :=
  hasDependentFacetNormals_of_boxBudget (isBoxBudget_irredundantKnapsack a b) ha

/-- Weight vector $a_j = 1 + 0.5 j$ (`0`-indexed) of the synthetic knapsack family. -/
noncomputable def syntheticKnapsackWeights (n : ℕ) : Fin n → ℝ := fun j ↦ 1 + 0.5 * (j.val : ℝ)

@[simp, grind =]
theorem syntheticKnapsackWeights_apply {n : ℕ} (j : Fin n) :
    syntheticKnapsackWeights n j = 1 + 0.5 * (j.val : ℝ) := (rfl)

/-- Budget $b = 0.6 \sum_{j=1}^n a_j$ of the synthetic knapsack family. -/
noncomputable def syntheticKnapsackBudget (n : ℕ) : ℝ := 0.6 * ∑ j, syntheticKnapsackWeights n j

/-- Synthetic fractional knapsack polytope family $\{w \in [0, 1]^n : a^\top w \le b\}$. -/
noncomputable def syntheticKnapsackPolytope (n : ℕ) : LinearPolytope n (2 * n + 1) :=
  knapsackPolytope (syntheticKnapsackWeights n) (syntheticKnapsackBudget n)
private lemma sum_syntheticKnapsackWeights (n : ℕ) :
    ∑ j : Fin n, syntheticKnapsackWeights n j = (n : ℝ) * ((n : ℝ) + 3) / 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | _; · simp
  have hrev : ∑ j : Fin n, syntheticKnapsackWeights n j.rev = ∑ j, syntheticKnapsackWeights n j :=
    Equiv.sum_comp Fin.revPerm (syntheticKnapsackWeights n)
  have hpair : ∑ j : Fin n, (syntheticKnapsackWeights n j + syntheticKnapsackWeights n j.rev) =
      (n : ℝ) * ((n : ℝ) + 3) / 2 := by
    rw [Finset.sum_congr rfl fun j _ ↦ show syntheticKnapsackWeights n j +
        syntheticKnapsackWeights n j.rev = ((n : ℝ) + 3) / 2 by
      simp only [syntheticKnapsackWeights_apply, Fin.val_rev]
      rw [Nat.cast_sub j.isLt, Nat.cast_succ]; ring]
    simp [nsmul_eq_mul]; ring
  rw [Finset.sum_add_distrib, hrev] at hpair; linarith

/-- Carrier characterization of `syntheticKnapsackPolytope n`. -/
theorem carrier_syntheticKnapsackPolytope (n : ℕ) : (syntheticKnapsackPolytope n).carrier =
    {w | (∀ j : Fin n, w j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ j : Fin n, syntheticKnapsackWeights n j * w j ≤ syntheticKnapsackBudget n} :=
  carrier_knapsackPolytope _ _

/-- For $n \ge 3$, `syntheticKnapsackPolytope n` is irredundant, compact, and full-dimensional. -/
theorem isIrredundantCompactPolytope_syntheticKnapsackPolytope {n : ℕ} (hn3 : 3 ≤ n) :
    IsIrredundantCompactPolytope (syntheticKnapsackPolytope n) := by
  have ha : ∀ j : Fin n, 0 < syntheticKnapsackWeights n j := fun j ↦ by
    rw [syntheticKnapsackWeights_apply]; positivity
  have hsum := sum_syntheticKnapsackWeights n; have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  refine isIrredundantCompactPolytope_knapsackPolytope (by omega) ha (fun j ↦ ?_) ?_
  · rw [syntheticKnapsackWeights_apply]; dsimp [syntheticKnapsackBudget]; rw [hsum]
    have hcast : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
    nlinarith
  · dsimp [syntheticKnapsackBudget]; rw [hsum]; nlinarith

/-- `syntheticKnapsackPolytope n` satisfies `HasDependentFacetNormals`. -/
theorem hasDependentFacetNormals_syntheticKnapsackPolytope (n : ℕ) :
    HasDependentFacetNormals (syntheticKnapsackPolytope n) :=
  hasDependentFacetNormals_knapsackPolytope _ fun j ↦ by
    rw [syntheticKnapsackWeights_apply]; positivity

/-- Recommendation polytope $\{w \in [0, 1]^5 : \sum_{i=1}^5 w_i \le 3\}$ for KuaiRand-1K. -/
def kuaiRandPolytope : LinearPolytope 5 11 := knapsackPolytope (fun _ : Fin 5 ↦ (1 : ℝ)) 3

/-- Carrier characterization of `kuaiRandPolytope`. -/
theorem carrier_kuaiRandPolytope : kuaiRandPolytope.carrier =
    {w | (∀ i : Fin 5, w i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i : Fin 5, w i ≤ 3} := by
  dsimp [kuaiRandPolytope]; rw [carrier_knapsackPolytope]; simp only [one_mul]

/-- `kuaiRandPolytope` is a compact, full-dimensional, irredundant 11-facet polytope. -/
theorem isIrredundantCompactPolytope_kuaiRandPolytope :
    IsIrredundantCompactPolytope kuaiRandPolytope :=
  isIrredundantCompactPolytope_knapsackPolytope (by omega)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by norm_num)

/-- `kuaiRandPolytope` satisfies `HasDependentFacetNormals`. -/
theorem hasDependentFacetNormals_kuaiRandPolytope : HasDependentFacetNormals kuaiRandPolytope :=
  hasDependentFacetNormals_knapsackPolytope 3 (fun _ ↦ by norm_num)

/-! ### 5. Concrete intended-domain joint non-vacuity witnesses -/
private lemma ne_zero_of_mem_interior_normalConeVertex {n m : ℕ} {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) (hn : 1 ≤ n) {v c : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ hP.vertices) (hc : c ∈ interior (normalConeVertex P.carrier v)) : c ≠ 0 := fun h0 ↦ by
  obtain ⟨z, hz, hne⟩ := exists_ne_vertex hP hn v
  have hz_m : z ∈ optSet P.carrier c := by rw [h0, optSet_zero]; exact hP.vertices_subset_carrier hz
  rw [(mem_interior_normalConeVertex_iff hP hv).mp hc, mem_singleton_iff] at hz_m; exact hne hz_m

/-- Strict interior membership in `normalConeVertex` yields `0 < coneBoundaryMargin`. -/
theorem coneBoundaryMargin_pos_of_mem_interior {n m : ℕ} {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) (hn : 1 ≤ n)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar)
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ interior (normalConeVertex P.carrier (wStar c))) :
    0 < coneBoundaryMargin hP wStar c := by
  classical
  have hw0 : wStar c ∈ hP.vertices :=
    hP.mem_vertices_iff.mpr ((isOptimalVertexSelector_iff.mp hwStar) c).2
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr (ne_zero_of_mem_interior_normalConeVertex hP hn hw0 hc)
  rw [coneBoundaryMargin_eq_sInf_of_mem_interior hP hwStar hc]
  obtain ⟨v₀, hv₀, hv₀_min⟩ := Finset.exists_min_image _ (fun v ↦
    angularDistToCone c (normalConeVertex P.carrier v)) (neighborVertices_nonempty hP hn hw0)
  refine lt_of_lt_of_le ?_ (le_csInf ⟨_, v₀, hv₀, rfl⟩
    (by rintro _ ⟨v, hv, rfl⟩; exact hv₀_min v hv))
  have hv₀_ne : v₀ ≠ wStar c := fun heq ↦ by
    have hnv := (mem_neighborVertices_iff hP).mp hv₀
    rw [heq, inter_self, finrank_vectorSpan_normalConeVertex hP hw0] at hnv; omega
  have hc_not_v₀ : c ∉ normalConeVertex P.carrier v₀ := fun hmem ↦ by
    rw [mem_normalConeVertex_iff, (mem_interior_normalConeVertex_iff hP hw0).mp hc,
      mem_singleton_iff] at hmem; exact hv₀_ne hmem
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.isOpen_iff.mp (normalConeVertex_isClosed P.carrier v₀).isOpen_compl c hc_not_v₀
  have hv₀_v : v₀ ∈ hP.vertices := ((mem_neighborVertices_iff hP).mp hv₀).1
  obtain ⟨u₀, hu₀⟩ := interior_normalConeVertex_nonempty hP hv₀_v
  rw [angularDistToCone_def]; refine lt_of_lt_of_le (div_pos hδ_pos hc_pos) (le_csInf ⟨_, u₀,
    interior_subset hu₀, ne_zero_of_mem_interior_normalConeVertex hP hn hv₀_v hu₀, rfl⟩ ?_)
  rintro _ ⟨u, hu_cone, hu_ne, rfl⟩; have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let r : ℝ := ‖c‖ / ‖u‖; have hr_pos : 0 < r := div_pos hc_pos hu_pos
  let u' : EuclideanSpace ℝ (Fin n) := r • u
  have hu'_norm : ‖u'‖ = ‖c‖ := by
    dsimp only [u', r]; rw [norm_smul, Real.norm_of_nonneg hr_pos.le, div_mul_cancel₀ _ hu_pos.ne']
  have hdist_ge : δ ≤ ‖c - u'‖ := by
    by_contra hlt; push Not at hlt
    exact hball (by rwa [Metric.mem_ball, dist_comm, dist_eq_norm])
      (smul_mem_normalConeVertex hr_pos.le hu_cone)
  set θ := InnerProductGeometry.angle c u' with hθ_def
  have hθ_nn : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
  have hθ_le : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have hnorm_le : ‖c - u'‖ ≤ ‖c‖ * θ := by
    have hcos := InnerProductGeometry.cos_angle c u'; rw [← hθ_def, hu'_norm] at hcos
    have hinner : ⟪c, u'⟫_ℝ = ‖c‖ * ‖c‖ * Real.cos θ := by field_simp [hc_pos.ne'] at hcos; linarith
    have hsq : ‖c - u'‖ ^ 2 = (2 * ‖c‖ * Real.sin (θ / 2)) ^ 2 := by
      rw [norm_sub_pow_two_real, hu'_norm, hinner]
      have h := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h
      rw [show Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 by linarith]; ring
    have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ / 2) (by linarith) (by linarith)
    have hrt := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
    nlinarith [Real.sin_le (by linarith : 0 ≤ θ / 2)]
  rw [← InnerProductGeometry.angle_smul_right_of_pos c u hr_pos, ← hθ_def, div_le_iff₀ hc_pos]
  linarith

/-- Concrete 2D fractional knapsack polytope $\{w \in [0, 1]^2 : w_1 + w_2 \le 3/2\}$. -/
noncomputable def witnessKnapsackPolytope : LinearPolytope 2 5 := knapsackPolytope ![1, 1] (3 / 2)

/-- `witnessKnapsackPolytope` is irredundant, compact, and full-dimensional. -/
theorem isIrredundantCompactPolytope_witnessKnapsackPolytope :
    IsIrredundantCompactPolytope witnessKnapsackPolytope :=
  isIrredundantCompactPolytope_knapsackPolytope (by omega) (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])

/-- `witnessKnapsackPolytope` satisfies `HasDependentFacetNormals`. -/
theorem hasDependentFacetNormals_witnessKnapsackPolytope :
    HasDependentFacetNormals witnessKnapsackPolytope :=
  hasDependentFacetNormals_knapsackPolytope (3 / 2) (by intro i; fin_cases i <;> norm_num)

/-- Concrete full-row-rank deployed prediction matrix $P^{DM} \in \mathbb{R}^{2 \times 3}$. -/
def witnessPredictorDM : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0]]

/-- `witnessPredictorDM` has full row rank `2`. -/
theorem rank_witnessPredictorDM : witnessPredictorDM.rank = 2 := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  have htop : LinearMap.range witnessPredictorDM.toEuclideanLin = ⊤ := eq_top_iff.mpr fun c _ ↦
    ⟨WithLp.toLp 2 ![c 0, c 1, 0], by
      ext i; fin_cases i <;> simp [witnessPredictorDM, Matrix.toLpLin_apply]⟩
  rw [htop, finrank_top, finrank_euclideanSpace_fin]

/-- Empirical suboptimality loss $\sum_{(x, w) \in D} ((P^a x)^\top w - z^\star(P^a x))$. -/
noncomputable def witnessSuboptLoss {n d : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (P_a _P_DM : Matrix (Fin n) (Fin d) ℝ)
    (D : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))) : ℝ :=
  (D.map fun p ↦ ⟪P_a.toEuclideanLin p.1, p.2⟫_ℝ - optVal S (P_a.toEuclideanLin p.1)).sum
private lemma list_map_sum_nonneg_and_eq_zero_iff {α : Type*} (f : α → ℝ) (D : List α)
    (hnn : ∀ p ∈ D, 0 ≤ f p) : 0 ≤ (D.map f).sum ∧ ((D.map f).sum = 0 ↔ ∀ p ∈ D, f p = 0) := by
  induction D with
  | nil => simp
  | cons hd tl ih =>
    have hhd : 0 ≤ f hd := hnn hd List.mem_cons_self
    obtain ⟨htl_nn, htl_iff⟩ := ih fun p hp ↦ hnn p (List.mem_cons_of_mem hd hp)
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨add_nonneg hhd htl_nn, ⟨fun h0 ↦ ⟨by linarith, htl_iff.mp (by linarith)⟩,
      fun ⟨h1, h2⟩ ↦ by rw [h1, htl_iff.mpr h2, add_zero]⟩⟩

/-- `witnessSuboptLoss P.carrier` satisfies `IsInvFeasibilityLoss hP`. -/
theorem isInvFeasibilityLoss_witnessSuboptLoss {n m d : ℕ} {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) :
    IsInvFeasibilityLoss (d := d) hP (witnessSuboptLoss P.carrier) := by
  rw [isInvFeasibilityLoss_def]; intro P_DM D hD P_a hPa
  obtain ⟨hnn, hiff⟩ := list_map_sum_nonneg_and_eq_zero_iff
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
      ⟪P_a.toEuclideanLin p.1, p.2⟫_ℝ - optVal P.carrier (P_a.toEuclideanLin p.1)) D
    fun p hp ↦ sub_nonneg.mpr <|
      optVal_le_of_mem hP.isCompact _ (hP.vertices_subset_carrier (hD p hp))
  dsimp [witnessSuboptLoss]; refine ⟨hnn, hiff.trans ?_⟩
  rw [mem_invFeasibleSet_iff]; simp only [sub_eq_zero, mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨hPa, fun p hpD ↦ (mem_optSet_iff_optVal hP.carrier_nonempty hP.isCompact).mpr
      ⟨hP.vertices_subset_carrier (hD p hpD), h p hpD⟩⟩,
    fun ⟨_, h⟩ p hpD ↦ ((mem_optSet_iff_optVal hP.carrier_nonempty hP.isCompact).mp (h p hpD)).2⟩

/-- Joint witness for `thm_loss_cali_cond`, `prop_one_dim_suff_condition`, and
`coro_calibrate_condition_DM` on `(n, d) = (2, 3)`. -/
theorem witness_loss_calibration_and_diagnostic :
    ∃ (wStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (P_a : Matrix (Fin 2) (Fin 3) ℝ),
      IsOptimalVertexSelector witnessKnapsackPolytope.carrier wStar ∧ witnessPredictorDM.rank = 2 ∧
      Module.finrank ℝ (candidateSpace witnessKnapsackPolytope witnessPredictorDM) = 1 ∧ P_a ≠ 0 ∧
      (∀ x, witnessPredictorDM.toEuclideanLin x ≠ 0 → wStar (witnessPredictorDM.toEuclideanLin x) ∈
        optSet witnessKnapsackPolytope.carrier (P_a.toEuclideanLin x)) ∧
      (∃ γ : ℝ, 0 < γ ∧ P_a = γ • witnessPredictorDM) ∧
      CalibratesPredLoss isIrredundantCompactPolytope_witnessKnapsackPolytope wStar
        witnessPredictorDM (witnessSuboptLoss witnessKnapsackPolytope.carrier) := by
  let hP := isIrredundantCompactPolytope_witnessKnapsackPolytope
  let hdep := hasDependentFacetNormals_witnessKnapsackPolytope
  obtain ⟨wStar, hwStar⟩ := exists_isOptimalVertexSelector hP.carrier_nonempty hP.isPolytope
  have hrank := rank_witnessPredictorDM
  have hdim := (prop_one_dim_suff_condition (by omega) hP hdep hrank).2
  let P_a : Matrix (Fin 2) (Fin 3) ℝ := (2 : ℝ) • witnessPredictorDM
  have hPa_ne : P_a ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0; simp [P_a, witnessPredictorDM] at h00
  have hcons : ∀ x, witnessPredictorDM.toEuclideanLin x ≠ 0 →
      wStar (witnessPredictorDM.toEuclideanLin x) ∈
        optSet witnessKnapsackPolytope.carrier (P_a.toEuclideanLin x) := fun x _ ↦ by
    have hsmul : P_a.toEuclideanLin x = (2 : ℝ) • witnessPredictorDM.toEuclideanLin x := by
      dsimp only [P_a]; rw [map_smul, LinearMap.smul_apply]
    rw [hsmul, optSet_smul_pos _ zero_lt_two]; exact ((isOptimalVertexSelector_iff.mp hwStar) _).1
  exact ⟨wStar, P_a, hwStar, hrank, hdim, hPa_ne, hcons,
    thm_loss_cali_cond hP hdep hwStar hrank hPa_ne hcons,
    coro_calibrate_condition_DM hP hwStar hrank hdim (isInvFeasibilityLoss_witnessSuboptLoss hP)⟩

/-- Concrete near-boundary query context $x_0 = (1, 1/10, 0) \in \mathbb{R}^3$. -/
noncomputable def witnessContext : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1 / 10, 0]

/-- Joint witness for `prop_DM_regret` and `thm_DM_def_BS_expected` with `0 < defenseLowerBound`. -/
theorem witness_regret_and_security_expected :
    let hP := isIrredundantCompactPolytope_witnessKnapsackPolytope
    let Q : Measure (EuclideanSpace ℝ (Fin 3)) := Measure.dirac witnessContext
    ∃ (wStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hwStar : IsOptimalVertexSelector witnessKnapsackPolytope.carrier wStar)
      (P_a : CacheSpace hP → Unit → Matrix (Fin 2) (Fin 3) ℝ),
      Measurable wStar ∧ Measurable (Function.uncurry P_a) ∧
      Integrable (fun x ↦ ‖witnessPredictorDM.toEuclideanLin x‖) Q ∧
      (∀ ω : CacheSpace hP, ∫ x, regret witnessPredictorDM wStar
          (decisionDefense hP witnessPredictorDM 1 x hwStar ω) x ∂Q ≤
        maxVertexDiam hP * 1 * ∫ x, ‖witnessPredictorDM.toEuclideanLin x‖ ∂Q) ∧
      (∀ᵐ p : (CacheSpace hP × Unit) × EuclideanSpace ℝ (Fin 3)
          ∂(((cacheMeasure hP).prod (Measure.dirac ())).prod Q),
        (P_a p.1.1 p.1.2).toEuclideanLin p.2 ≠ 0 ∧ witnessPredictorDM.toEuclideanLin p.2 ≠ 0 ∧
        decisionDefense hP witnessPredictorDM 1 p.2 hwStar p.1.1 ∈
          optSet witnessKnapsackPolytope.carrier ((P_a p.1.1 p.1.2).toEuclideanLin p.2)) ∧
      0 < defenseLowerBound hP wStar witnessPredictorDM 1 Q ∧
      defenseLowerBound hP wStar witnessPredictorDM 1 Q ≤
        ∫ ω_att, ∫ ω, ∫ x, predLoss (P_a ω ω_att) witnessPredictorDM x
          ∂Q ∂(cacheMeasure hP) ∂(Measure.dirac ()) := by
  classical
  intro hP Q; obtain ⟨wStar, hwStar, hwStar_meas⟩ :=
    exists_measurable_isOptimalVertexSelector hP.carrier_nonempty hP.isPolytope
  let P_DM := witnessPredictorDM; let x₀ := witnessContext; let c₀ := P_DM.toEuclideanLin x₀
  have hc₀_eq : c₀ = WithLp.toLp 2 ![1, 1 / 10] := by
    ext i; fin_cases i <;>
      simp [c₀, P_DM, x₀, witnessPredictorDM, witnessContext, Matrix.toLpLin_apply]
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (·.ofLp 0) (hc₀_eq.symm.trans h0); norm_num at this
  have hcar_iff : ∀ y : EuclideanSpace ℝ (Fin 2), y ∈ witnessKnapsackPolytope.carrier ↔
      (y 0 ∈ Set.Icc (0 : ℝ) 1 ∧ y 1 ∈ Set.Icc (0 : ℝ) 1) ∧ y 0 + y 1 ≤ 3 / 2 := fun y ↦ by
    dsimp [witnessKnapsackPolytope]; rw [carrier_knapsackPolytope]
    simp [Fin.forall_fin_two, Fin.sum_univ_two]
  have hinner_c₀ : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪c₀, y⟫_ℝ = y 0 + (1 / 10) * y 1 := fun y ↦ by
    rw [hc₀_eq]; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hopt_c₀ : optSet witnessKnapsackPolytope.carrier c₀ = {0} := by
    ext y; rw [mem_optSet_iff, mem_singleton_iff]; refine ⟨fun ⟨hyP, hmin⟩ ↦ ?_, fun hy0 ↦ ?_⟩
    · have hy_box := (hcar_iff y).mp hyP; have hle0 := hmin 0 (by rw [hcar_iff]; norm_num)
      rw [hinner_c₀, inner_zero_right] at hle0
      ext i; fin_cases i <;> simp [show y 0 = 0 by linarith [hy_box.1.1.1, hy_box.1.2.1],
        show y 1 = 0 by linarith [hy_box.1.1.1, hy_box.1.2.1]]
    · subst hy0; refine ⟨by rw [hcar_iff]; norm_num, fun z hzP ↦ ?_⟩
      have hz_box := (hcar_iff z).mp hzP; rw [inner_zero_right, hinner_c₀]
      linarith [hz_box.1.1.1, hz_box.1.2.1]
  have hwStar_c₀ : wStar c₀ = 0 :=
    mem_singleton_iff.mp (hopt_c₀ ▸ ((isOptimalVertexSelector_iff.mp hwStar) c₀).1)
  have hw0_vert : (0 : EuclideanSpace ℝ (Fin 2)) ∈ hP.vertices :=
    hwStar_c₀ ▸ hP.mem_vertices_iff.mpr ((isOptimalVertexSelector_iff.mp hwStar) c₀).2
  have hc₀_int : c₀ ∈ interior (normalConeVertex witnessKnapsackPolytope.carrier (wStar c₀)) := by
    rw [hwStar_c₀, mem_interior_normalConeVertex_iff hP hw0_vert]; exact hopt_c₀
  have hmargin_pos : 0 < coneBoundaryMargin hP wStar c₀ :=
    coneBoundaryMargin_pos_of_mem_interior hP (by omega) hwStar hc₀_int
  let u := EuclideanSpace.single (0 : Fin 2) (1 : ℝ); have hu_norm : ‖u‖ = 1 := by simp [u]
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have hu_cone0 : u ∈ normalConeVertex witnessKnapsackPolytope.carrier 0 := by
    rw [mem_normalConeVertex_iff, mem_optSet_iff]
    refine ⟨by rw [hcar_iff]; norm_num, fun y hyP ↦ ?_⟩
    rw [inner_zero_right, show ⟪u, y⟫_ℝ = y 0 by simp [u, EuclideanSpace.inner_single_left]]
    exact ((hcar_iff y).mp hyP).1.1.1
  have hu_nint0 : u ∉ interior (normalConeVertex witnessKnapsackPolytope.carrier 0) := by
    rw [mem_interior_normalConeVertex_iff hP hw0_vert]; intro heq
    let y₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    have hy₁_opt : y₁ ∈ optSet witnessKnapsackPolytope.carrier u := mem_optSet_iff.mpr
      ⟨by rw [hcar_iff]; simp [y₁]; norm_num, fun z hzP ↦ by
        rw [show ⟪u, y₁⟫_ℝ = 0 by simp [u, y₁, EuclideanSpace.inner_single_left],
          show ⟪u, z⟫_ℝ = z 0 by simp [u, EuclideanSpace.inner_single_left]]
        exact ((hcar_iff z).mp hzP).1.1.1⟩
    rw [heq, mem_singleton_iff] at hy₁_opt
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hy₁_opt; simp [y₁] at this
  obtain ⟨v₁, hv₁_nb, hu_cone_v₁⟩ :=
    frontier_normalConeVertex_subset_biUnion_neighborVertices hP hw0_vert hu_cone0 hu_nint0
  have hv₁_ne0 : v₁ ≠ 0 := fun h0 ↦ by
    have hnv := (mem_neighborVertices_iff hP).mp hv₁_nb
    rw [h0, inter_self, finrank_vectorSpan_normalConeVertex hP hw0_vert] at hnv; omega
  have hang_le1 : InnerProductGeometry.angle c₀ u ≤ 1 := by
    rw [InnerProductGeometry.angle, show ⟪c₀, u⟫_ℝ = 1 by
      rw [hc₀_eq]; simp [u, EuclideanSpace.inner_single_right], hu_norm, mul_one]
    have hnorm_c : ‖c₀‖ = Real.sqrt (101 / 100) := by
      rw [← Real.sqrt_sq (norm_nonneg c₀), ← real_inner_self_eq_norm_sq, hc₀_eq]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
        starRingEnd_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    rw [hnorm_c]; have hcos_le : Real.cos (Real.pi / 4) ≤ 1 / Real.sqrt (101 / 100) := by
      rw [Real.cos_pi_div_four, div_le_div_iff₀ (by norm_num) (by positivity),
        ← Real.sqrt_mul (by norm_num), one_mul]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have harccos_le : Real.arccos (1 / Real.sqrt (101 / 100)) ≤ Real.pi / 4 := by
      rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 4) (by linarith [Real.pi_pos])]
      exact Real.strictAntiOn_arccos.antitoneOn
        ⟨by linarith [Real.cos_pi_div_four, Real.sqrt_nonneg 2], Real.cos_le_one _⟩
        ⟨by linarith [show (0 : ℝ) ≤ 1 / Real.sqrt (101 / 100) by positivity],
          div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (by norm_num)) (by positivity)⟩ hcos_le
    linarith [Real.pi_lt_four]
  have hv₁_cand : v₁ ∈ candidateSet hP wStar P_DM 1 x₀ :=
    (mem_candidateSet_iff hP).mpr (Or.inr ⟨hc₀_ne, zero_lt_one, hwStar_c₀.symm ▸ hv₁_nb,
      (angularDistToCone_le_angle hu_cone_v₁ hu_ne).trans hang_le1⟩)
  have h0_cand := hwStar_c₀ ▸ wStar_mem_candidateSet hP wStar P_DM 1 x₀
  have hcard : (2 : ℝ) ≤ (candidateSet hP wStar P_DM 1 x₀).card := by
    exact_mod_cast Finset.one_lt_card.mpr ⟨v₁, hv₁_cand, 0, h0_cand, hv₁_ne0⟩
  have hinv_le : ((candidateSet hP wStar P_DM 1 x₀).card : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) hcard
  have hlb_pos : 0 < defenseLowerBound hP wStar P_DM 1 Q := by
    dsimp [Q]; rw [defenseLowerBound_def, integral_dirac]
    exact mul_pos hmargin_pos (by norm_num at hinv_le; linarith)
  let W₀ := candidateVertexSubset hP P_DM 1 x₀ hwStar
  have hex_cost : ∀ v : ↥W₀.carrier, ∃ c : EuclideanSpace ℝ (Fin 2),
      c ≠ 0 ∧ v.1 ∈ optSet witnessKnapsackPolytope.carrier c := fun v ↦ by
    have hv_vert : v.1 ∈ hP.vertices := W₀.subset_vertices v.2
    obtain ⟨c, hc_int⟩ := interior_normalConeVertex_nonempty hP hv_vert
    exact ⟨c, ne_zero_of_mem_interior_normalConeVertex hP (by omega) hv_vert hc_int,
      ((mem_interior_normalConeVertex_iff hP hv_vert).mp hc_int) ▸ mem_singleton v.1⟩
  choose costOf hcost_ne hcost_opt using hex_cost
  let matOf : ↥W₀.carrier → Matrix (Fin 2) (Fin 3) ℝ := fun v ↦
    Matrix.of ![![costOf v 0, 0, 0], ![costOf v 1, 0, 0]]
  have : Finite ↥W₀.carrier := W₀.carrier.finite_toSet.to_subtype
  have hmatOf_meas : Measurable matOf := fun s _ ↦ by
    have hpre : matOf ⁻¹' s =
        ⋃ v : ↥W₀.carrier, if matOf v ∈ s then Subtype.val ⁻¹' ({v.1} : Set _) else ∅ := by
      ext q; simp only [mem_preimage, mem_iUnion]
      refine ⟨fun hq ↦ ⟨q, by simp [hq]⟩, fun ⟨v, hv⟩ ↦ ?_⟩
      by_cases h : matOf v ∈ s
      · simp only [h, ↓reduceIte, mem_preimage, mem_singleton_iff] at hv; exact Subtype.ext hv ▸ h
      · simp [h] at hv
    rw [hpre]; refine MeasurableSet.iUnion fun v ↦ ?_
    split_ifs; exacts [(measurableSet_singleton v.1).preimage measurable_subtype_coe, .empty]
  let P_a : CacheSpace hP → Unit → Matrix (Fin 2) (Fin 3) ℝ := fun ω _ ↦ matOf (ω W₀)
  have hPa_meas : Measurable (Function.uncurry P_a) :=
    hmatOf_meas.comp ((measurable_pi_apply W₀).comp measurable_fst)
  have hQ_int : Integrable (fun x ↦ ‖P_DM.toEuclideanLin x‖) Q := integrable_dirac (by simp)
  have hae_x₀ : ∀ᵐ p : (CacheSpace hP × Unit) × EuclideanSpace ℝ (Fin 3)
      ∂(((cacheMeasure hP).prod (Measure.dirac ())).prod Q), p.2 = x₀ := by
    rw [ae_iff, show {p : (CacheSpace hP × Unit) × EuclideanSpace ℝ (Fin 3) | p.2 ≠ x₀} =
      Set.univ ×ˢ ({x₀}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) by ext p; simp, Measure.prod_prod]
    simp [show Q ({x₀}ᶜ) = 0 by
      dsimp [Q]; rw [Measure.dirac_apply' x₀ (measurableSet_singleton x₀).compl]; simp]
  have h_ae : ∀ᵐ p : (CacheSpace hP × Unit) × EuclideanSpace ℝ (Fin 3)
      ∂(((cacheMeasure hP).prod (Measure.dirac ())).prod Q),
      (P_a p.1.1 p.1.2).toEuclideanLin p.2 ≠ 0 ∧ P_DM.toEuclideanLin p.2 ≠ 0 ∧
      decisionDefense hP P_DM 1 p.2 hwStar p.1.1 ∈
        optSet witnessKnapsackPolytope.carrier ((P_a p.1.1 p.1.2).toEuclideanLin p.2) := by
    filter_upwards [hae_x₀] with p hp; rw [hp]
    have happly : (P_a p.1.1 p.1.2).toEuclideanLin x₀ = costOf (p.1.1 W₀) := by
      ext i; fin_cases i <;> simp [P_a, matOf, x₀, witnessContext, Matrix.toLpLin_apply]
    rw [happly, decisionDefense_def]; exact ⟨hcost_ne (p.1.1 W₀), hc₀_ne, hcost_opt (p.1.1 W₀)⟩
  exact ⟨wStar, hwStar, P_a, hwStar_meas, hPa_meas, hQ_int,
    fun ω ↦ prop_DM_regret hP hwStar hwStar_meas P_DM zero_le_one ω Q hQ_int, h_ae, hlb_pos,
    thm_DM_def_BS_expected hP P_DM 1 Q (by omega) hwStar hwStar_meas (Measure.dirac ()) P_a
      hPa_meas h_ae⟩

section AttackWitness

open scoped Matrix.Norms.Frobenius

private lemma mem_toList_cases {n m d r : ℕ} {P : LinearPolytope n m}
    {hP : IsIrredundantCompactPolytope P} {P_a P_DM : Matrix (Fin n) (Fin d) ℝ} {M : ℝ}
    (call : BoundarySamplingCall P hP P_a M r)
    (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ call.toList wStar P_DM) :
    q.2 = wStar (P_DM.toEuclideanLin q.1) ∧
      ((∃ (i : Fin m) (j : Fin r), q.1 = call.xBar i j) ∨
        ∃ (i : Fin m) (k : facetVertices hP i) (j : Fin r),
          q.1 = call.nearBoundaryQuery i k j) := by
  rw [call.toList_def, call.toListOn_def, List.mem_flatMap] at hq
  rcases hq with ⟨i, _, hq⟩
  rw [List.mem_flatMap] at hq
  rcases hq with ⟨j, _, hq⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨rfl, Or.inl ⟨i, j, rfl⟩⟩
  · rw [List.mem_map] at hq
    rcases hq with ⟨⟨w, hw⟩, _, rfl⟩
    exact ⟨rfl, Or.inr ⟨i, ⟨w, Finset.mem_toList.mp hw⟩, j, rfl⟩⟩

private lemma colsToMatrix_singularValue_pos {d r : ℕ} (hr : 1 ≤ r)
    {v : Fin r → EuclideanSpace ℝ (Fin d)} (hv : LinearIndependent ℝ v) :
    0 < (colsToMatrix v).singularValue (r - 1) := by
  rw [Matrix.singularValue_pos_iff, Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hker : LinearMap.ker (colsToMatrix v).toEuclideanLin = ⊥ := by
    rw [eq_bot_iff]; intro g hg; rw [LinearMap.mem_ker] at hg
    have hsum : ∑ j : Fin r, g j • v j = 0 := by
      have hlin : (colsToMatrix v).toEuclideanLin (WithLp.toLp 2 g.ofLp) =
          ∑ j : Fin r, g j • v j := by
        classical
        ext row; rw [sum_euclidean_apply]
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
      simpa [← hlin] using hg
    ext j; exact Fintype.linearIndependent_iff.mp hv (fun j ↦ g j) hsum j
  have hrn := LinearMap.finrank_range_add_finrank_ker (colsToMatrix v).toEuclideanLin
  rw [hker, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hrn
  omega

/-- Joint non-vacuity witness for `thm_sample_global_error` (and hence
`lem_restricted_boundary_sampling_convergence`) on `witnessKnapsackPolytope` (`n = 2`, `m = 5`,
`d = 3`), `witnessPredictorDM`, and `defaultProximitySchedule`, starting from a unit-norm full-rank
initial matrix `P_0 ≠ ‖P_DM‖⁻¹ • P_DM`. -/
theorem witness_sample_global_error :
    let hP := isIrredundantCompactPolytope_witnessKnapsackPolytope
    let P_DM := witnessPredictorDM
    let M : ℝ → ℝ := defaultProximitySchedule
    ∃ (wStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (P_stream : ℝ → ℕ → Matrix (Fin 2) (Fin 3) ℝ)
      (D_stream : ℝ → ℕ → List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)))
      (call : ∀ (Δ : ℝ) (t : ℕ),
        BoundarySamplingCall witnessKnapsackPolytope hP (P_stream Δ t) (M Δ) (3 - 2 + 1))
      (R κ : ℝ),
      P_stream 1 0 ≠ ‖P_DM‖⁻¹ • P_DM ∧
      IsOptimalVertexSelector witnessKnapsackPolytope.carrier wStar ∧
      P_DM.rank = 2 ∧
      (∀ Δ > 0, 1 ≤ M Δ) ∧
      (∀ Δ > 0, IsAttackTrajectory hP Δ (P_stream Δ) (D_stream Δ)) ∧
      (∀ Δ > 0, ∀ t : ℕ, (call Δ t).RetainsQueries wStar P_DM (D_stream Δ t)) ∧
      0 < R ∧ 0 < κ ∧
      (∀ Δ > 0, ∀ t : ℕ, ∀ p ∈ D_stream Δ t, ‖p.1‖ ≤ R) ∧
      (∀ Δ > 0, ∀ (t : ℕ) (i : Fin 5), κ ≤ ((call Δ t).repMatrix i).singularValue (3 - 2)) ∧
      Tendsto M (𝓝[>] 0) atTop ∧
      (∀ᶠ Δ in 𝓝[>] 0, Δ * (M Δ + (maxActiveCount hP : ℝ) - 1) < etaS hP) ∧
      (∀ Δ > 0,
        (∃! T, IsAttackRun hP Δ T (fun s ↦ P_stream Δ s.val) (fun s ↦ D_stream Δ s.val) ∧
            (T : ℝ) ≤ (1 + 2 * R * maxVertexDiam hP / Δ) ^ (2 * 3)) ∧
        IsAttackRun hP Δ (attackStoppingTime hP Δ (P_stream Δ) (D_stream Δ))
          (fun s ↦ P_stream Δ s.val) (fun s ↦ D_stream Δ s.val) ∧
        (attackStoppingTime hP Δ (P_stream Δ) (D_stream Δ) : ℝ) ≤
          (1 + 2 * R * maxVertexDiam hP / Δ) ^ (2 * 3)) ∧
      Tendsto (fun Δ ↦ attackOutput hP Δ (P_stream Δ) (D_stream Δ))
        (𝓝[>] 0) (𝓝 (‖P_DM‖⁻¹ • P_DM)) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), P_DM.toEuclideanLin x ≠ 0 →
        Tendsto (fun Δ ↦ predLoss (attackOutput hP Δ (P_stream Δ) (D_stream Δ)) P_DM x)
          (𝓝[>] 0) (𝓝 0) := by
  classical
  intro hP P_DM M
  have hdep := hasDependentFacetNormals_witnessKnapsackPolytope
  have hrank_DM := rank_witnessPredictorDM
  obtain ⟨wStar, hwStar⟩ := exists_isOptimalVertexSelector hP.carrier_nonempty hP.isPolytope
  let P0_raw : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![1, 0, 0]]
  have hnorm_P0_raw : ‖P0_raw‖ = Real.sqrt 2 := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (norm_nonneg _), ← sq]
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp [P0_raw, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  have hnorm_DM : ‖P_DM‖ = Real.sqrt 2 := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (norm_nonneg _), ← sq]
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp [P_DM, witnessPredictorDM, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  let P_0 : Matrix (Fin 2) (Fin 3) ℝ := (Real.sqrt 2)⁻¹ • P0_raw
  let P_1 : Matrix (Fin 2) (Fin 3) ℝ := ‖P_DM‖⁻¹ • P_DM
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hnorm_P0 : ‖P_0‖ = 1 := by
    dsimp only [P_0]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm_P0_raw,
      inv_mul_cancel₀ hs2_pos.ne']
  have hnorm_P1 : ‖P_1‖ = 1 := by
    dsimp only [P_1]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm_DM,
      inv_mul_cancel₀ hs2_pos.ne']
  have hrank_P0 : P_0.rank = 2 := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have htop : LinearMap.range P_0.toEuclideanLin = ⊤ := eq_top_iff.mpr fun c _ ↦ by
      let v : EuclideanSpace ℝ (Fin 3) :=
        WithLp.toLp 2 ![Real.sqrt 2 * c 1, Real.sqrt 2 * c 0, 0]
      refine ⟨v, ?_⟩
      ext i; fin_cases i
      · trans Real.sqrt 2 * c.ofLp 0 * (Real.sqrt 2)⁻¹
        · simp [v, P_0, P0_raw, Matrix.toLpLin_apply]
        · rw [mul_right_comm, mul_inv_cancel₀ hs2_pos.ne', one_mul]; rfl
      · trans Real.sqrt 2 * c.ofLp 1 * (Real.sqrt 2)⁻¹
        · simp [v, P_0, P0_raw, Matrix.toLpLin_apply]
        · rw [mul_right_comm, mul_inv_cancel₀ hs2_pos.ne', one_mul]; rfl
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  have hrank_P1 : P_1.rank = 2 := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have htop : LinearMap.range P_1.toEuclideanLin = ⊤ := eq_top_iff.mpr fun c _ ↦ by
      obtain ⟨x, hx⟩ := exists_preimage_of_rank_eq hrank_DM (‖P_DM‖ • c)
      exact ⟨x, by dsimp only [P_1]; rw [map_smul, LinearMap.smul_apply, hx, smul_smul,
        inv_mul_cancel₀ (hnorm_DM ▸ hs2_pos.ne'), one_smul]⟩
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  have hP0_ne : P_0 ≠ P_1 := fun heq ↦ by
    have h00 : P_0 0 0 = P_1 0 0 := congrFun (congrFun heq 0) 0
    have hL : P_0 0 0 = 0 := by simp [P_0, P0_raw]
    have hR : P_1 0 0 = (Real.sqrt 2)⁻¹ := by
      dsimp only [P_1]; rw [hnorm_DM]; simp [P_DM, witnessPredictorDM]
    rw [hL, hR, eq_comm, inv_eq_zero] at h00
    exact hs2_pos.ne' h00
  let call0_base := Classical.choice (exists_boundarySamplingCall hP hrank_P0 1)
  let call1_base := Classical.choice (exists_boundarySamplingCall hP hrank_P1 1)
  let P_stream : ℝ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ t ↦ if t = 0 then P_0 else P_1
  let call : ∀ (Δ : ℝ) (t : ℕ),
      BoundarySamplingCall witnessKnapsackPolytope hP (P_stream Δ t) (M Δ) (3 - 2 + 1) :=
    fun _ t ↦ if ht : t = 0 then
      ⟨call0_base.xBar, fun i j ↦ by simp [P_stream, ht, call0_base.map_xBar],
        call0_base.linearIndependent_xBar⟩
    else
      ⟨call1_base.xBar, fun i j ↦ by simp [P_stream, ht, call1_base.map_xBar],
        call1_base.linearIndependent_xBar⟩
  let D_stream : ℝ → ℕ → List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) :=
    fun Δ t ↦ if t = 0 then (call Δ 0).toList wStar P_DM
      else (call Δ 0).toList wStar P_DM ++ (call Δ 1).toList wStar P_DM
  let xBarNorm : Bool × Fin 5 × Fin 2 → ℝ := fun p ↦
    ‖(if p.1 then call0_base.xBar else call1_base.xBar) p.2.1 p.2.2‖
  have hmem_true : (true, (0 : Fin 5), (0 : Fin 2)) ∈
      (Finset.univ : Finset (Bool × Fin 5 × Fin 2)) := Finset.mem_univ _
  let R₀ : ℝ := 1 + Finset.univ.sup' ⟨(true, 0, 0), hmem_true⟩ xBarNorm
  have hR₀_pos : 0 < R₀ := by
    have hnn : 0 ≤ Finset.univ.sup' ⟨(true, 0, 0), hmem_true⟩ xBarNorm :=
      le_trans (norm_nonneg _) (Finset.le_sup' xBarNorm hmem_true)
    dsimp only [R₀]; linarith
  have hxBar_le (b : Bool) (ℓ : Fin 5) (j : Fin 2) :
      ‖(if b then call0_base.xBar else call1_base.xBar) ℓ j‖ ≤ R₀ := by
    have hsup : xBarNorm (b, ℓ, j) ≤ Finset.univ.sup' ⟨(true, 0, 0), hmem_true⟩ xBarNorm :=
      Finset.le_sup' xBarNorm (Finset.mem_univ (b, ℓ, j))
    dsimp only [R₀, xBarNorm] at hsup ⊢; linarith
  let K1 : ℝ := (maxActiveCount hP : ℝ) - 1
  have hK1_nn : 0 ≤ K1 := by
    obtain ⟨w₀, hw₀⟩ := hP.vertices_nonempty
    have h1 : 1 ≤ maxActiveCount hP := (Finset.one_le_card.mpr
      (activeFacets_nonempty hP (by omega) hw₀)).trans (card_activeFacets_le_maxActiveCount hP hw₀)
    have : (1 : ℝ) ≤ (maxActiveCount hP : ℝ) := by exact_mod_cast h1
    dsimp only [K1]; linarith
  let dirNorm (i : Fin 5) (k : facetVertices hP i) (m_val : ℝ) : ℝ :=
    ‖m_val • witnessKnapsackPolytope.inwardNormal i +
      ∑ ℓ ∈ activeFacets witnessKnapsackPolytope k.1 \ {i},
        witnessKnapsackPolytope.inwardNormal ℓ‖
  have hdir_pos (i : Fin 5) (k : facetVertices hP i) :
      ∃ c > 0, ∀ m_val ∈ Set.Icc (1 : ℝ) (K1 + 1), c ≤ dirNorm i k m_val := by
    have hcont : Continuous (dirNorm i k) :=
      ((continuous_id.smul continuous_const).add continuous_const).norm
    obtain ⟨m₀, hm₀, hm₀_min⟩ :=
      (isCompact_Icc (a := (1 : ℝ)) (b := K1 + 1)).exists_isMinOn
        ⟨1, le_rfl, by linarith⟩ hcont.continuousOn
    refine ⟨dirNorm i k m₀, norm_pos_iff.mpr (nearBoundaryDir_mem_interior_and_ne_zero hP
      (by linarith [hm₀.1]) i k).2, fun m_val hm ↦ hm₀_min hm⟩
  choose c_ik hc_ik_pos hc_ik_le using hdir_pos
  have hex_pair : (Finset.univ : Finset (Σ i : Fin 5, facetVertices hP i)).Nonempty :=
    let ⟨w₀, hw₀⟩ := facetVertices_nonempty hP 0; ⟨⟨0, ⟨w₀, hw₀⟩⟩, Finset.mem_univ _⟩
  obtain ⟨p_min, _, hp_min_le⟩ :=
    Finset.exists_min_image Finset.univ (fun p : Σ i : Fin 5, facetVertices hP i ↦ c_ik p.1 p.2)
      hex_pair
  let c_min : ℝ := c_ik p_min.1 p_min.2
  have hc_min_pos : 0 < c_min := hc_ik_pos p_min.1 p_min.2
  let R : ℝ := max R₀ (max (c_min⁻¹ * ((2 * K1 + 1) * R₀)) ((1 + 2 * K1) * R₀))
  have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos (le_max_left _ _)
  have hnb_le (Δ : ℝ) (hΔ : 0 < Δ) (t : ℕ) (i : Fin 5) (k : facetVertices hP i) (j : Fin 2) :
      ‖(call Δ t).nearBoundaryQuery i k j‖ ≤ R := by
    have hM1 : 1 ≤ M Δ := defaultProximitySchedule_spec.1 Δ
    obtain ⟨hk_vert, hi_act⟩ := (mem_facetVertices_iff hP).mp k.2
    let xB := if t = 0 then call0_base.xBar else call1_base.xBar
    have hxB_eq : (call Δ t).xBar = xB := by by_cases ht : t = 0 <;> simp [call, xB, ht]
    have hxB_bd (ℓ : Fin 5) : ‖xB ℓ j‖ ≤ R₀ := by
      by_cases ht : t = 0
      · simpa [xB, ht] using hxBar_le true ℓ j
      · simpa [xB, ht] using hxBar_le false ℓ j
    have hcard_le : ((activeFacets witnessKnapsackPolytope k.1 \ {i}).card : ℝ) ≤ K1 := by
      have hpos := Finset.one_le_card.mpr ⟨i, hi_act⟩
      have hle := card_activeFacets_le_maxActiveCount hP hk_vert
      have hsdiff : (activeFacets witnessKnapsackPolytope k.1 \ {i}).card + 1 =
          (activeFacets witnessKnapsackPolytope k.1).card := by
        rw [Finset.sdiff_singleton_eq_erase]; exact Finset.card_erase_add_one hi_act
      have hcast : ((maxActiveCount hP - 1 : ℕ) : ℝ) = K1 := by
        dsimp only [K1]; rw [Nat.cast_sub (le_trans hpos hle), Nat.cast_one]
      exact hcast ▸ Nat.cast_le.mpr (by omega)
    let s := ∑ ℓ ∈ activeFacets witnessKnapsackPolytope k.1 \ {i},
      witnessKnapsackPolytope.inwardNormal ℓ
    have hs_le : ‖s‖ ≤ K1 := (norm_sum_le _ _).trans <| by
      rw [Finset.sum_congr rfl fun ℓ _ ↦
        witnessKnapsackPolytope.norm_inwardNormal (hP.row_ne_zero ℓ),
        Finset.sum_const, nsmul_eq_mul, mul_one]; exact hcard_le
    have hnum_le : ‖M Δ • xB i j + ∑ ℓ ∈ activeFacets witnessKnapsackPolytope k.1 \ {i}, xB ℓ j‖ ≤
        (M Δ + K1) * R₀ := by
      have h1 : ‖M Δ • xB i j‖ ≤ M Δ * R₀ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left (hxB_bd i) (by linarith)
      have h2 : ‖∑ ℓ ∈ activeFacets witnessKnapsackPolytope k.1 \ {i}, xB ℓ j‖ ≤ K1 * R₀ :=
        (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun ℓ _ ↦ hxB_bd ℓ).trans <| by
          rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard_le hR₀_pos.le
      linarith [norm_add_le (M Δ • xB i j)
        (∑ ℓ ∈ activeFacets witnessKnapsackPolytope k.1 \ {i}, xB ℓ j)]
    have hden_pos : 0 < dirNorm i k (M Δ) :=
      norm_pos_iff.mpr (nearBoundaryDir_mem_interior_and_ne_zero hP (by linarith) i k).2
    rw [(call Δ t).nearBoundaryQuery_def, hxB_eq, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le)]
    change (dirNorm i k (M Δ))⁻¹ * ‖M Δ • xB i j +
        ∑ ℓ ∈ activeFacets witnessKnapsackPolytope k.1 \ {i}, xB ℓ j‖ ≤ R
    by_cases hM_le : M Δ ≤ K1 + 1
    · have hc_le : c_min ≤ dirNorm i k (M Δ) := (hp_min_le ⟨i, k⟩ (Finset.mem_univ _)).trans
        (hc_ik_le i k (M Δ) ⟨hM1, hM_le⟩)
      have hnum' : ‖M Δ • xB i j +
          ∑ ℓ ∈ activeFacets witnessKnapsackPolytope k.1 \ {i}, xB ℓ j‖ ≤ (2 * K1 + 1) * R₀ :=
        hnum_le.trans (mul_le_mul_of_nonneg_right (by linarith) hR₀_pos.le)
      exact (mul_le_mul (inv_anti₀ hc_min_pos hc_le) hnum' (norm_nonneg _)
        (inv_nonneg.mpr hc_min_pos.le)).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · push Not at hM_le
      have hrev := abs_norm_sub_norm_le (M Δ • witnessKnapsackPolytope.inwardNormal i)
        (M Δ • witnessKnapsackPolytope.inwardNormal i + s)
      rw [norm_smul, Real.norm_of_nonneg (by linarith),
        witnessKnapsackPolytope.norm_inwardNormal (hP.row_ne_zero i), mul_one,
        show M Δ • witnessKnapsackPolytope.inwardNormal i -
          (M Δ • witnessKnapsackPolytope.inwardNormal i + s) = -s by abel, norm_neg] at hrev
      have hMK1 : 1 ≤ M Δ - K1 := by linarith
      have hden_ge : M Δ - K1 ≤ dirNorm i k (M Δ) := by linarith [(abs_le.mp hrev).2]
      have hdiv : (M Δ + K1) / (M Δ - K1) ≤ 1 + 2 * K1 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      calc (dirNorm i k (M Δ))⁻¹ * ‖M Δ • xB i j +
            ∑ ℓ ∈ activeFacets witnessKnapsackPolytope k.1 \ {i}, xB ℓ j‖
          ≤ (M Δ - K1)⁻¹ * ((M Δ + K1) * R₀) := mul_le_mul
            (inv_anti₀ (by linarith) hden_ge) hnum_le (norm_nonneg _) (by positivity)
        _ = ((M Δ + K1) / (M Δ - K1)) * R₀ := by rw [← div_eq_inv_mul, div_mul_eq_mul_div]
        _ ≤ (1 + 2 * K1) * R₀ := mul_le_mul_of_nonneg_right hdiv hR₀_pos.le
        _ ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  let svFn : Bool × Fin 5 → ℝ := fun q ↦
    (colsToMatrix (if q.1 then call0_base.xBar q.2 else call1_base.xBar q.2)).singularValue 1
  obtain ⟨q_min, _, hq_min_le⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Bool × Fin 5)) svFn ⟨(true, 0), Finset.mem_univ _⟩
  let κ : ℝ := svFn q_min
  have hκ_pos : 0 < κ := by
    dsimp only [κ, svFn]
    by_cases hq : q_min.1
    · simpa [hq] using colsToMatrix_singularValue_pos (by omega)
        (call0_base.linearIndependent_xBar q_min.2)
    · simpa [hq] using colsToMatrix_singularValue_pos (by omega)
        (call1_base.linearIndependent_xBar q_min.2)
  have htraj : ∀ Δ > 0, IsAttackTrajectory hP Δ (P_stream Δ) (D_stream Δ) := fun Δ hΔ ↦ by
    rw [isAttackTrajectory_def]
    refine ⟨hnorm_P0, fun t hviol ↦ ?_⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have hopt : ∀ p ∈ D_stream Δ 0,
          p.2 ∈ optSet witnessKnapsackPolytope.carrier (P_1.toEuclideanLin p.1) := fun p hp ↦ by
        obtain ⟨hp2, _⟩ := mem_toList_cases (call Δ 0) wStar hp
        rw [hp2]; dsimp only [P_1]; rw [map_smul, LinearMap.smul_apply,
          optSet_smul_pos _ (inv_pos.mpr (hnorm_DM ▸ hs2_pos))]
        exact ((isOptimalVertexSelector_iff.mp hwStar) _).1
      refine ⟨hnorm_P1, hopt, fun p hp ↦ ?_⟩
      dsimp only [D_stream]; exact List.mem_append_left _ hp
    · obtain ⟨p, hp, v, hv, hgt⟩ := hviol
      have hp_D : p ∈ (call Δ 0).toList wStar P_DM ∨ p ∈ (call Δ 1).toList wStar P_DM := by
        dsimp only [D_stream] at hp
        simp only [ht_pos.ne', ↓reduceIte, List.mem_append] at hp
        exact hp
      have hp_snd : p.2 = wStar (P_DM.toEuclideanLin p.1) := hp_D.elim
        (fun h ↦ (mem_toList_cases (call Δ 0) wStar h).1)
        (fun h ↦ (mem_toList_cases (call Δ 1) wStar h).1)
      have hopt : p.2 ∈ optSet witnessKnapsackPolytope.carrier (P_1.toEuclideanLin p.1) := by
        rw [hp_snd]; dsimp only [P_1]; rw [map_smul, LinearMap.smul_apply,
          optSet_smul_pos _ (inv_pos.mpr (hnorm_DM ▸ hs2_pos))]
        exact ((isOptimalVertexSelector_iff.mp hwStar) _).1
      have hle : ⟪P_1.toEuclideanLin p.1, p.2 - v⟫_ℝ ≤ 0 := by
        rw [inner_sub_right, sub_nonpos]
        exact (mem_optSet_iff.mp hopt).2 v (hP.vertices_subset_carrier hv)
      have hgt' : Δ < ⟪P_1.toEuclideanLin p.1, p.2 - v⟫_ℝ := by
        simpa [P_stream, ht_pos.ne'] using hgt
      linarith
  have hret : ∀ Δ > 0, ∀ t : ℕ, (call Δ t).RetainsQueries wStar P_DM (D_stream Δ t) :=
    fun Δ _ t ↦ by
      by_cases ht : t = 0
      · subst ht; simpa [D_stream] using (call Δ 0).retainsQueries_toList wStar P_DM
      · have hret1 := (call Δ 1).retainsQueries_toList wStar P_DM
        have hsub : ∀ q ∈ (call Δ 1).toList wStar P_DM, q ∈ D_stream Δ t := fun q hq ↦ by
          dsimp only [D_stream]; simp only [ht, ↓reduceIte]; exact List.mem_append_right _ hq
        have hxBar_eq : (call Δ t).xBar = (call Δ 1).xBar := by simp [call, ht]
        have hnb_eq : (call Δ t).nearBoundaryQuery = (call Δ 1).nearBoundaryQuery := by
          ext i k j; simp [BoundarySamplingCall.nearBoundaryQuery_def, hxBar_eq]
        rw [BoundarySamplingCall.retainsQueries_def, BoundarySamplingCall.retainsQueriesOn_def]
        rw [BoundarySamplingCall.retainsQueries_def,
          BoundarySamplingCall.retainsQueriesOn_def] at hret1
        refine ⟨fun i hi j ↦ hsub _ ?_, fun i hi k j ↦ hsub _ ?_⟩
        · simpa [hxBar_eq] using hret1.1 i hi j
        · simpa [hnb_eq] using hret1.2 i hi k j
  have hbdd_D : ∀ Δ > 0, ∀ t : ℕ, ∀ p ∈ D_stream Δ t, ‖p.1‖ ≤ R := fun Δ hΔ t p hp ↦ by
    have hmem_c : ∀ s : ℕ, ∀ q ∈ (call Δ s).toList wStar P_DM, ‖q.1‖ ≤ R := fun s q hq ↦ by
      rcases (mem_toList_cases (call Δ s) wStar hq).2 with ⟨i, j, hq_eq⟩ | ⟨i, k, j, hq_eq⟩
      · rw [hq_eq]; have hle : ‖(call Δ s).xBar i j‖ ≤ R₀ := by
          by_cases hs : s = 0
          · simpa [call, hs] using hxBar_le true i j
          · simpa [call, hs] using hxBar_le false i j
        exact hle.trans (le_max_left _ _)
      · rw [hq_eq]; exact hnb_le Δ hΔ s i k j
    dsimp only [D_stream] at hp; split_ifs at hp
    · exact hmem_c 0 p hp
    · rcases List.mem_append.mp hp with h | h; exacts [hmem_c 0 p h, hmem_c 1 p h]
  have hcond : ∀ Δ > 0, ∀ (t : ℕ) (i : Fin 5),
      κ ≤ ((call Δ t).repMatrix i).singularValue (3 - 2) := fun Δ _ t i ↦ by
    by_cases ht : t = 0
    · simpa [κ, svFn, call, ht, BoundarySamplingCall.repMatrix_def] using
        hq_min_le (true, i) (Finset.mem_univ _)
    · simpa [κ, svFn, call, ht, BoundarySamplingCall.repMatrix_def] using
        hq_min_le (false, i) (Finset.mem_univ _)
  have hM_ge1 : ∀ Δ > 0, 1 ≤ M Δ := fun Δ _ ↦ defaultProximitySchedule_spec.1 Δ
  have hM_top : Tendsto M (𝓝[>] 0) atTop := defaultProximitySchedule_spec.2.1
  have hstop_ev : ∀ᶠ Δ in 𝓝[>] 0, Δ * (M Δ + (maxActiveCount hP : ℝ) - 1) < etaS hP :=
    defaultProximitySchedule_spec.2.2.2 (maxActiveCount hP) (etaS_pos hP (by omega))
  have hmain := thm_sample_global_error (by omega) hP hdep hwStar hrank_DM (S_Δ := Set.Ioi 0)
    (fun _ hΔ ↦ hΔ) call hM_ge1 htraj hret hR_pos hκ_pos hbdd_D hcond hM_top hstop_ev
  exact ⟨wStar, P_stream, D_stream, call, R, κ, hP0_ne, hwStar, hrank_DM, hM_ge1, htraj, hret,
    hR_pos, hκ_pos, hbdd_D, hcond, hM_top, hstop_ev, hmain.1, hmain.2⟩

end AttackWitness

end Papers.arxiv_2610_29918
