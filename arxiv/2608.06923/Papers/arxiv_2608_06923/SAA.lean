module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaojun Chen, Jian Guo, Xin Guo, and Guan Wang, "Stability of Differential Stochastic
Variational Inequalities with History-Dependent Responses and Transfer Learning",
arXiv:2608.06923v1 (2026-08-07), https://arxiv.org/abs/2608.06923v1.
Original paper copyright (c) 2026 Xiaojun Chen, Jian Guo, Xin Guo, and Guan Wang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.SkorokhodSpace.HalfLine
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Papers.arxiv_2608_06923.Defs
public import Papers.arxiv_2608_06923.WellPosedness

import PaperLib.Probability.EmpiricalProcess.Bracketing
import PaperLib.Probability.SkorokhodSpace.Cylindrical
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.MeasurableSpace.Analytic
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Section 3: Sample Average Approximation and Path-Space Formulation

Section 3 (`sec:SAA_HD_DSVI`) of Chen, Guo, Guo, and Wang (`arXiv:2608.06923`) under standard Lean
axioms (`eq:bar_Phi_def`, Remark 1, `lem:SAA_drift_as_convergence`, `thm:SAA_convergence`).
Errata: none.
-/

public section
open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2608_06923
private abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)
private lemma measurable_comp_continuousOn {α β γ : Type*} [MeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β] [TopologicalSpace γ]
    [MeasurableSpace γ] [BorelSpace γ] {s : Set β} {f : β → γ} (hf : ContinuousOn f s)
    {g : α → β} (hg : Measurable g) (hgs : ∀ a, g a ∈ s) : Measurable (fun a ↦ f (g a)) :=
  (continuousOn_iff_continuous_domRestrict.mp hf).measurable.comp
    (hg.subtype_mk : Measurable fun a ↦ (⟨g a, hgs a⟩ : s))

/-! ### Path Congruence on `[0, t]` -/
section PathCongruence
variable {ℓ n m : ℕ} {R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
  EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m))}
/-- Path-congruence of `secondStageOp R F t γ x y` on `[0, t]`. -/
theorem secondStageOp_congr_Icc {t : ℝ} (ht : 0 ≤ t) {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin ℓ)}
    (hγ : ∀ s ∈ Icc 0 t, γ₁ s = γ₂ s) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : secondStageOp R F t γ₁ x y = secondStageOp R F t γ₂ x y := by
  rw [secondStageOp_def, secondStageOp_def, hγ t ⟨ht, le_rfl⟩]; congr 1
  exact intervalIntegral.integral_congr fun s hs ↦ by rw [uIcc_of_le ht] at hs; rw [hγ s hs]
/-- Path-congruence of `IsSecondStageVISol R F Y t γ x y` on `[0, t]`. -/
theorem isSecondStageVISol_congr_Icc {t : ℝ} (ht : 0 ≤ t) {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin ℓ)}
    (hγ : ∀ s ∈ Icc 0 t, γ₁ s = γ₂ s) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    IsSecondStageVISol R F Y t γ₁ x y ↔ IsSecondStageVISol R F Y t γ₂ x y := by
  simp only [isSecondStageVISol_iff, hγ t ⟨ht, le_rfl⟩, secondStageOp_congr_Icc ht hγ x y]
/-- Path-congruence of `secondStageSol R F Y t γ x` on `[0, t]`. -/
theorem secondStageSol_congr_Icc {t : ℝ} (ht : 0 ≤ t) {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin ℓ)}
    (hγ : ∀ s ∈ Icc 0 t, γ₁ s = γ₂ s) (x : EuclideanSpace ℝ (Fin n))
    (huniq : ∃! y, IsSecondStageVISol R F Y t γ₁ x y) :
    secondStageSol R F Y t γ₁ x = secondStageSol R F Y t γ₂ x :=
  let ⟨y, hy, hyu⟩ := huniq
  eq_secondStageSol_of_existsUnique ⟨y, (isSecondStageVISol_congr_Icc ht hγ x y).mp hy, fun z hz ↦
    hyu z ((isSecondStageVISol_congr_Icc ht hγ x z).mpr hz)⟩ ((isSecondStageVISol_congr_Icc ht hγ
      x _).mp (isSecondStageVISol_secondStageSol_of_existsUnique huniq))
end PathCongruence

/-! ### History-Space Formulation (`eq:bar_Phi_def`) -/
section HistorySpace
variable {ℓ n m : ℕ} {T : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))} {Y : ℝ → EuclideanSpace ℝ
  (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m))} {YBar : Set (EuclideanSpace ℝ (Fin m))} {R F : ℝ →
  EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
  EuclideanSpace ℝ (Fin m)} {Φ : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
  EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {ℓR ℓF : ℝ → ℝ} {mF : ℝ}
/-- Joint Borel measurability of `(γ, x, y) ↦ secondStageOp R F t (eval γ) x y`. -/
theorem measurable_secondStageOp_historySpace {M : Type*} [MeasurableSpace M] {t : ℝ}
    (ht : t ∈ Icc 0 T) (eval : M → ℝ → EuclideanSpace ℝ (Fin ℓ))
    (heval_meas : ∀ γ, Measurable (eval γ)) (heval_mem : ∀ γ, ∀ s ∈ Icc 0 t, eval γ s ∈ Ξ)
    (heval_end : Measurable fun γ : M ↦ eval γ t)
    (hR_meas : ∀ x y, Measurable fun γ : M ↦ ∫ s in (0 : ℝ)..t, R s (eval γ s) x y)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) : Measurable (fun p : M × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ secondStageOp R F t (eval p.1) p.2.1 p.2.2) := by
  refine (measurable_uncurry_of_continuous_of_measurable (u := fun (q : E n × E m) (γ : M) ↦
    secondStageOp R F t (eval γ) q.1 q.2) (fun γ ↦ (LipschitzWith.of_dist_le_mul (K :=
    Real.toNNReal (2 * max 0 (ℓF t + ∫ s in 0..t, ℓR s))) fun q₁ q₂ ↦ by
      rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      have hd : ‖q₁.1 - q₂.1‖ + ‖q₁.2 - q₂.2‖ ≤ 2 * dist q₁ q₂ := by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
        linarith [le_max_left ‖q₁.1 - q₂.1‖ ‖q₁.2 - q₂.2‖,
          le_max_right ‖q₁.1 - q₂.1‖ ‖q₁.2 - q₂.2‖]
      exact (norm_secondStageOp_sub_le ht (heval_meas γ) (heval_mem γ) hY hA1 hA2 q₁.1 q₂.1
        q₁.2 q₂.2).trans ((mul_le_mul (le_max_right 0 _) hd (by positivity)
        (le_max_left 0 _)).trans_eq (by ring))).continuous) fun ⟨x, y⟩ ↦ by
    simp_rw [secondStageOp_def]
    exact (hR_meas x y).add (measurable_comp_continuousOn (hasAssumptionA2_iff.mp hA2).1
      (measurable_const.prodMk (heval_end.prodMk (measurable_const (a := (x, y))))) fun γ ↦
        ⟨ht.1, heval_mem γ t ⟨ht.1, le_rfl⟩, trivial, trivial⟩)).comp measurable_swap
private lemma measurable_secondStageSol_historySpace_of_factor {M Z : Type*} [MeasurableSpace M]
    [MeasurableSpace Z] {π : Z → M} (hπ : Measurable π) {t : ℝ} (ht : t ∈ Icc 0 T)
    (ev : M → ℝ → E ℓ) (hevm : ∀ γ, Measurable (ev γ)) (hevmem : ∀ γ, ∀ s ∈ Icc 0 t, ev γ s ∈ Ξ)
    (hevend : Measurable fun γ : M ↦ ev γ t) (hRm : ∀ x y, Measurable fun γ : M ↦
      ∫ s in 0..t, R s (ev γ s) x y) (hEf : IsEffrosMeasurable fun z : Z ↦ Y t (ev (π z) t))
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) :
    Measurable (fun p : Z × E n ↦ secondStageSol R F Y t (ev (π p.1)) p.2) := by
  let ΦZ z := Y t (ev (π z) t); let hm z := hevm (π z); let hmem z := hevmem (π z)
  obtain ⟨hYBc, _, hYa⟩ := isAdmissibleResponseSet_iff.mp hY
  obtain ⟨C, hC⟩ := hYBc.isBounded.exists_norm_le
  have hΦ z : (ΦZ z).Nonempty ∧ IsClosed (ΦZ z) ∧ Convex ℝ (ΦZ z) ∧ ΦZ z ⊆ YBar :=
    hYa t ht _ (hmem z t ⟨ht.1, le_rfl⟩)
  obtain ⟨σ, hσm, hσmem, hσd⟩ := exists_castaing_seq (fun z ↦ (hΦ z).1) (fun z ↦ (hΦ z).2.1) hEf
  let Mg (p : Z × E n) (y : E m) :=
    max (infDist y (ΦZ p.1)) (secondStageGap R F Y t (ev (π p.1)) p.2 y)
  have hinf y (p : Z × E n) : infDist y (ΦZ p.1) = ⨅ k, dist y (σ k p.1) := by
    have hb0 : BddBelow (range fun k ↦ dist y (σ k p.1)) :=
      ⟨0, forall_mem_range.mpr fun _ ↦ dist_nonneg⟩
    exact le_antisymm (le_ciInf fun k ↦ infDist_le_dist_of_mem (hσmem k p.1)) ((le_infDist
      (hΦ p.1).1).mpr fun w hw ↦ ((isClosed_Ici.preimage (continuous_const.dist
      continuous_id)).closure_subset_iff.mpr (range_subset_iff.mpr fun k ↦ ciInf_le hb0 k))
      (hσd p.1 ▸ hw))
  have hgap y (p : Z × E n) : secondStageGap R F Y t (ev (π p.1)) p.2 y =
      ⨆ k : ℕ, inner ℝ (secondStageOp R F t (ev (π p.1)) p.2 y) (y - σ k p.1) := by
    rw [secondStageGap_def]; let op := secondStageOp R F t (ev (π p.1)) p.2 y
    let φ : E m → ℝ := fun z ↦ inner ℝ op (y - z)
    have hb : BddAbove (φ '' ΦZ p.1) := ⟨‖op‖ * (‖y‖ + max C 0), forall_mem_image.mpr fun z hz ↦
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((norm_sub_le y z).trans
      (add_le_add le_rfl ((hC z ((hΦ p.1).2.2.2 hz)).trans (le_max_left _ _)))) (norm_nonneg _))⟩
    have hs : BddAbove (range fun k ↦ φ (σ k p.1)) :=
      hb.mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, hσmem k p.1, rfl⟩)
    have hcl : closure (φ '' range fun k ↦ σ k p.1) ⊆ Iic (⨆ k, φ (σ k p.1)) :=
      isClosed_Iic.closure_subset_iff.mpr (by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact le_ciSup hs k)
    exact le_antisymm (csSup_le ⟨_, σ 0 p.1, hσmem 0 p.1, rfl⟩ fun _ ⟨w, hw, he⟩ ↦ he ▸ hcl
      (image_closure_subset_closure_image (continuous_const.inner (continuous_const.sub
      continuous_id)) ⟨w, hσd p.1 ▸ hw, rfl⟩)) (ciSup_le fun k ↦ le_csSup hb ⟨_, hσmem k p.1, rfl⟩)
  have hMm y : Measurable (fun p ↦ Mg p y) := by
    simp_rw [Mg, hinf, hgap]
    refine Measurable.max (Measurable.iInf fun k ↦ continuous_dist.measurable.comp
      (measurable_const.prodMk ((hσm k).comp measurable_fst))) (Measurable.iSup fun k ↦
      Continuous.measurable2 continuous_inner ((measurable_secondStageOp_historySpace ht ev hevm
        hevmem hevend hRm hY hA1 hA2).comp ((hπ.comp measurable_fst).prodMk
        (measurable_snd.prodMk measurable_const))) (measurable_const.sub ((hσm k).comp
        measurable_fst)))
  have hMc p : Continuous (Mg p) := (continuous_infDist_pt (s := ΦZ p.1)).max <|
    (funext fun y ↦ secondStageGap_def R F Y t (ev (π p.1)) p.2 y) ▸
    (hYBc.of_isClosed_subset (hΦ p.1).2.1 (hΦ p.1).2.2.2).continuous_sSup
      (((LipschitzWith.of_dist_le_mul (K := Real.toNNReal (max 0 (ℓF t + ∫ s in 0..t, ℓR s)))
        fun y₁ y₂ ↦ by
          rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_left _ _)]
          have h := norm_secondStageOp_sub_le ht (hm p.1) (hmem p.1) hY hA1 hA2 p.2 p.2 y₁ y₂
          rw [sub_self, norm_zero, zero_add] at h
          exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
        ).continuous.comp continuous_fst).inner (continuous_fst.sub continuous_snd))
  let yS (p : Z × E n) := secondStageSol R F Y t (ev (π p.1)) p.2
  have hMn p y : 0 ≤ Mg p y := infDist_nonneg.trans (le_max_left _ _)
  have hMz p y : Mg p y = 0 ↔ y = yS p := by
    have hK := hYBc.isBounded.subset (hΦ p.1).2.2.2; refine ⟨fun h0 ↦ ?_, fun hy ↦ ?_⟩
    · have hm0 := ((hΦ p.1).2.1.mem_iff_infDist_zero (hΦ p.1).1).mpr
        (le_antisymm ((le_max_left _ _).trans h0.le) infDist_nonneg)
      exact (isSecondStageVISol_iff_eq_secondStageSol ht (hm p.1) (hmem p.1) hY hA1 hA2).mp
        ((secondStageGap_eq_zero_iff hK hm0).mp (le_antisymm ((le_max_right _ _).trans h0.le)
        (secondStageGap_nonneg hK hm0)))
    · subst hy; have hm0 := secondStageSol_mem ht (hm p.1) (hmem p.1) hY hA1 hA2 p.2
      dsimp only [Mg]; rw [((hΦ p.1).2.1.mem_iff_infDist_zero (hΦ p.1).1).mp (hm0 : yS p ∈ ΦZ p.1),
        (secondStageGap_eq_zero_iff hK hm0).mpr (isSecondStageVISol_secondStageSol ht (hm p.1)
        (hmem p.1) hY hA1 hA2 p.2), max_self]
  rw [BorelSpace.measurable_eq (α := E m), borel_eq_generateFrom_isClosed]
  refine measurable_generateFrom fun C hC ↦ ?_; let K := C ∩ YBar
  rw [show yS ⁻¹' C = yS ⁻¹' K from Set.ext fun p ↦ ⟨fun h ↦ ⟨h, secondStageSol_mem_YBar ht
    (hm p.1) (hmem p.1) hY hA1 hA2 p.2⟩, And.left⟩]
  rcases K.eq_empty_or_nonempty with hKe | hKne; · simp [hKe]
  have : Nonempty K := hKne.to_subtype; obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq K
  rw [show yS ⁻¹' K = ⋂ j : ℕ, ⋃ k : ℕ, {p | Mg p (d k).1 < 1 / ((j : ℝ) + 1)} from by
    ext p; simp only [mem_preimage, mem_iInter, mem_iUnion, mem_ofPred_eq]; refine ⟨fun hp j ↦ ?_,
      fun hp ↦ ?_⟩
    · obtain ⟨δ, hδ, hb⟩ := continuousAt_iff.mp (hMc p).continuousAt (1 / ((j : ℝ) + 1))
        (by positivity); obtain ⟨k, hk⟩ := hd.exists_dist_lt ⟨yS p, hp⟩ hδ
      have hl := hb (by simpa [Subtype.dist_eq, dist_comm] using hk : dist (d k).1 (yS p) < δ)
      rw [(hMz p (yS p)).mpr rfl, Real.dist_eq, sub_zero, abs_of_nonneg (hMn p _)] at hl
      exact ⟨k, hl⟩
    · obtain ⟨w₀, _, hwm⟩ := (hYBc.inter_left hC).exists_isMinOn hKne (hMc p).continuousOn
      rwa [← (hMz p w₀).mp (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        fun j ↦ let ⟨k, hk⟩ := hp j; (hwm (d k).2).trans hk.le) (hMn p w₀))]]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iUnion fun k ↦
    (hMm (d k).1) isOpen_Iio.measurableSet
/-- Joint Borel measurability of `(γ, x) ↦ secondStageSol R F Y t (eval γ) x`. -/
theorem measurable_secondStageSol_historySpace_of_isEffrosMeasurable {M : Type*}
    [MeasurableSpace M] {t : ℝ} (ht : t ∈ Icc 0 T) (eval : M → ℝ → EuclideanSpace ℝ (Fin ℓ))
    (heval_meas : ∀ γ, Measurable (eval γ)) (heval_mem : ∀ γ, ∀ s ∈ Icc 0 t, eval γ s ∈ Ξ)
    (heval_end : Measurable fun γ : M ↦ eval γ t)
    (hR_meas : ∀ x y, Measurable fun γ : M ↦ ∫ s in (0 : ℝ)..t, R s (eval γ s) x y)
    (hEffros : IsEffrosMeasurable fun γ : M ↦ Y t (eval γ t))
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) : Measurable (fun p : M × EuclideanSpace ℝ (Fin n) ↦
      secondStageSol R F Y t (eval p.1) p.2) :=
  measurable_secondStageSol_historySpace_of_factor measurable_id ht eval heval_meas heval_mem
    heval_end hR_meas hEffros hY hA1 hA2
/-- Universal measurability of `(γ, x) ↦ secondStageSol R F Y t (eval γ) x`. -/
theorem measurable_secondStageSol_historySpace_nullMeasurableSpace {M : Type*} [MeasurableSpace M]
    (μ : Measure M) [SFinite μ] {t : ℝ} (ht : t ∈ Icc 0 T)
    (eval : M → ℝ → EuclideanSpace ℝ (Fin ℓ)) (heval_meas : ∀ γ, Measurable (eval γ))
    (heval_mem : ∀ γ, ∀ s ∈ Icc 0 t, eval γ s ∈ Ξ)
    (heval_end : Measurable fun γ : M ↦ eval γ t)
    (hR_meas : ∀ x y, Measurable fun γ : M ↦ ∫ s in (0 : ℝ)..t, R s (eval γ s) x y)
    (hGraph : MeasurableSet {p : M × EuclideanSpace ℝ (Fin m) | p.2 ∈ Y t (eval p.1 t)})
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) : Measurable (fun p : NullMeasurableSpace M μ ×
      EuclideanSpace ℝ (Fin n) ↦ secondStageSol R F Y t (eval p.1) p.2) := by
  obtain ⟨q, r, g, hq, hr, hg, hfg⟩ :=
    ((measurable_const (a := (1 : ℝ))).indicator hGraph).exists_eq_measurable_comp_prodMap
  have hmG γ y : y ∈ Y t (eval γ t) ↔ g (q γ, r y) = 1 := by
    have hv := congrFun hfg (γ, y)
    by_cases h : y ∈ Y t (eval γ t) <;> simp [h] at hv <;> simp [h, ← hv]
  obtain ⟨ν, _, hμν, _⟩ := exists_isFiniteMeasure_absolutelyContinuous (μ := μ)
  refine measurable_secondStageSol_historySpace_of_factor ((measurable_id (α := M)).nullMeasurable
    (μ := μ).measurable') ht eval heval_meas heval_mem heval_end hR_meas (fun V hV ↦ ?_) hY hA1 hA2
  have := Measure.isFiniteMeasure_map ν q
  change NullMeasurableSet {γ : M | (Y t (eval γ t) ∩ V).Nonempty} μ
  rw [show {γ : M | (Y t (eval γ t) ∩ V).Nonempty} = q ⁻¹' (Prod.fst '' {p : (ℕ → Bool) × E m |
    g (p.1, r p.2) = 1 ∧ p.2 ∈ V}) from Set.ext fun γ ↦ by simp only [mem_ofPred_eq, Set.Nonempty,
    mem_inter_iff, mem_preimage, mem_image, Prod.exists, hmG]; exact ⟨fun ⟨y, h1, hV⟩ ↦
    ⟨q γ, y, ⟨h1, hV⟩, rfl⟩, fun ⟨_, y, ⟨h1, hV⟩, hq⟩ ↦ ⟨y, hq ▸ h1, hV⟩⟩]
  exact (((((hg.comp (measurable_fst.prodMk (hr.comp measurable_snd))) (measurableSet_singleton
    (1 : ℝ))).inter (hV.measurableSet.preimage measurable_snd)).analyticSet_image
    measurable_fst).nullMeasurableSet (ν.map q)).preimage
      ⟨hq.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
    |>.mono_ac hμν
/-- **History-law representation (`eq:bar_Phi_def`)**. -/
theorem expectedDrift_eq_integral_historyLaw {M Ω : Type*} [MeasurableSpace M] [MeasurableSpace Ω]
    (P : Measure Ω) {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)} {t : ℝ}
    (ht : 0 ≤ t) (eval : M → ℝ → EuclideanSpace ℝ (Fin ℓ)) {pathMap : Ω → M}
    (hpath_meas : Measurable pathMap)
    (hpath_eq : ∀ ω, ∀ s ∈ Icc 0 t, eval (pathMap ω) s = historyPath ξ t ω s)
    (x : EuclideanSpace ℝ (Fin n))
    (huniq : ∀ ω, ∃! y, IsSecondStageVISol R F Y t (historyPath ξ t ω) x y)
    (haesm : AEStronglyMeasurable (fun γ : M ↦ Φ t (eval γ t) x (secondStageSol R F Y t
      (eval γ) x)) (P.map pathMap)) : expectedDrift P R F Φ Y ξ t x = ∫ γ, Φ t (eval γ t) x
      (secondStageSol R F Y t (eval γ) x) ∂(P.map pathMap) := by
  rw [integral_map hpath_meas.aemeasurable haesm, expectedDrift_def]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp only
  rw [show eval (pathMap ω) t = ξ t.toNNReal ω from (hpath_eq ω t ⟨ht, le_rfl⟩).trans
    (historyPath_apply_self ξ t ω), (secondStageSol_congr_Icc ht (fun s hs ↦
    (hpath_eq ω s hs).symm) x (huniq ω)).symm]
end HistorySpace

/-! ### Canonical Continuous and Càdlàg Path Spaces (Remark 1) -/
section CanonicalPathSpaces
open ProbabilityTheory (SkorokhodSpace stronglyMeasurable_of_isRightContinuous)
variable {ℓ n m : ℕ} {T : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))} {YBar : Set (EuclideanSpace ℝ
  (Fin m))} {R : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ
  (Fin m) → EuclideanSpace ℝ (Fin m)} {ℓR : ℝ → ℝ}
private lemma isFiniteMeasure_comap_Icc (T : ℝ) :
    IsFiniteMeasure (volume.comap (Subtype.val : Icc 0 T → ℝ)) :=
  ⟨by rw [comap_subtype_coe_apply measurableSet_Icc, image_univ, Subtype.range_coe]; exact
    measure_Icc_lt_top⟩
private lemma measurePreserving_subtype_Icc (T : ℝ) : MeasurePreserving (Subtype.val : Icc 0 T → ℝ)
    (volume.comap (Subtype.val : Icc 0 T → ℝ)) (volume.restrict (Icc 0 T)) :=
  ⟨measurable_subtype_coe, map_comap_subtype_coe measurableSet_Icc volume⟩
private lemma intIcc_comap {F : Type*} [NormedAddCommGroup F] (T : ℝ) (f : ℝ → F) :
    Integrable (fun t : Icc 0 T ↦ f t.1) (volume.comap Subtype.val) ↔ IntegrableOn f (Icc 0 T) :=
  (measurePreserving_subtype_Icc T).integrable_comp_emb
    (MeasurableEmbedding.subtype_coe measurableSet_Icc)
private lemma measurable_intervalIntegral_R_of_eval_prod {M : Type*} [MeasurableSpace M]
    (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) {t : ℝ} (ht : 0 ≤ t) (eval : M → ℝ → E ℓ)
    (heval_mem : ∀ γ, ∀ s ∈ Ioc 0 t, eval γ s ∈ Ξ)
    (heval_prod : Measurable fun p : Ioc 0 t × M ↦ eval p.2 p.1.1) (x : E n) (y : E m) :
    Measurable (fun γ : M ↦ ∫ s in 0..t, R s (eval γ s) x y) := by
  have : IsFiniteMeasure (volume.comap (Subtype.val : Ioc 0 t → ℝ)) :=
    ⟨by rw [comap_subtype_coe_apply measurableSet_Ioc, image_univ, Subtype.range_coe]; exact
      measure_Ioc_lt_top⟩
  rw [show (fun γ : M ↦ ∫ s in 0..t, R s (eval γ s) x y) = fun γ ↦ ∫ s : Ioc 0 t,
    R s.1 (eval γ s.1) x y ∂(volume.comap Subtype.val) from funext fun γ ↦ by
      rw [intervalIntegral.integral_of_le ht]
      exact (integral_subtype_comap measurableSet_Ioc (fun s : ℝ ↦ R s (eval γ s) x y)).symm]
  exact (measurable_comp_continuousOn (hasAssumptionA1_iff.mp hA1).1
    ((measurable_subtype_coe.comp measurable_fst).prodMk (heval_prod.prodMk
      (measurable_const (a := (x, y))))) fun p ↦ ⟨p.1.2.1.le, heval_mem p.2 p.1.1 p.1.2, trivial,
      trivial⟩).stronglyMeasurable.integral_prod_left' (μ := volume.comap Subtype.val)
    |>.measurable
/-- Canonical continuous path space $C([0, t]; \Xi)$. -/
abbrev ContinuousHistorySpace (t : ℝ) (Ξ : Set (EuclideanSpace ℝ (Fin ℓ))) : Type :=
  {γ : C(Icc (0 : ℝ) t, EuclideanSpace ℝ (Fin ℓ)) // ∀ s, γ s ∈ Ξ}
/-- Evaluation of `γ : ContinuousHistorySpace t Ξ` at `s ∈ ℝ`, clamped to `[0, t]`. -/
noncomputable def continuousHistoryEval {t : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))}
    (ht : 0 ≤ t) (γ : ContinuousHistorySpace t Ξ) (s : ℝ) : EuclideanSpace ℝ (Fin ℓ) :=
  γ.1 (projIcc 0 t ht s)
lemma continuousHistoryEval_def {t : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))} (ht : 0 ≤ t)
    (γ : ContinuousHistorySpace t Ξ) (s : ℝ) :
    continuousHistoryEval ht γ s = γ.1 (projIcc 0 t ht s) := by rfl
lemma continuousHistoryEval_mem {t : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))} (ht : 0 ≤ t)
    (γ : ContinuousHistorySpace t Ξ) (s : ℝ) : continuousHistoryEval ht γ s ∈ Ξ := γ.2 _
lemma measurable_continuousHistoryEval {t : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))}
    (ht : 0 ≤ t) (γ : ContinuousHistorySpace t Ξ) : Measurable (continuousHistoryEval ht γ) :=
  (γ.1.continuous.comp continuous_projIcc).measurable
lemma measurable_continuousHistoryEval_end {t : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))}
    (ht : 0 ≤ t) :
    Measurable (fun γ : ContinuousHistorySpace t Ξ ↦ continuousHistoryEval ht γ t) :=
  (funext fun γ ↦ by simp [continuousHistoryEval_def] :
    (fun γ : ContinuousHistorySpace t Ξ ↦ continuousHistoryEval ht γ t) = fun γ ↦ γ.1
      ⟨t, right_mem_Icc.mpr ht⟩) ▸ (ContinuousMap.measurable_eval
    (⟨t, right_mem_Icc.mpr ht⟩ : Icc 0 t)).comp measurable_subtype_coe
lemma measurable_continuousHistoryEval_prod {t : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))}
    (ht : 0 ≤ t) :
    Measurable (fun p : ℝ × ContinuousHistorySpace t Ξ ↦ continuousHistoryEval ht p.2 p.1) := by
  simp_rw [continuousHistoryEval_def]
  exact (continuous_eval.comp ((continuous_subtype_val.comp continuous_snd).prodMk
    ((continuous_projIcc (a := 0) (b := t) (h := ht)).comp continuous_fst))).measurable
/-- Borel measurability of the `R`-integral functional on `ContinuousHistorySpace t Ξ`. -/
theorem measurable_intervalIntegral_R_continuousHistory (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    Measurable (fun γ : ContinuousHistorySpace t Ξ ↦
      ∫ s in (0 : ℝ)..t, R s (continuousHistoryEval ht γ s) x y) :=
  measurable_intervalIntegral_R_of_eval_prod hA1 ht (continuousHistoryEval ht)
    (fun γ s _ ↦ continuousHistoryEval_mem ht γ s) ((measurable_continuousHistoryEval_prod ht).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)) x y
/-- Borel measurability of the sample-path realization map `Ω → ContinuousHistorySpace t Ξ`. -/
theorem measurable_toContinuousHistorySpace {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {t : ℝ} {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hξ : IsProgressive ℱ ξ) (hξ_cont : ∀ ω, Continuous fun s : ℝ≥0 ↦ ξ s ω)
    (hξ_mem : ∀ s ∈ Icc 0 t, ∀ ω, ξ s.toNNReal ω ∈ Ξ) :
    Measurable (fun ω : Ω ↦ (⟨⟨fun s : Icc (0 : ℝ) t ↦ ξ s.1.toNNReal ω,
        (hξ_cont ω).comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩,
      fun s ↦ hξ_mem s.1 s.2 ω⟩ : ContinuousHistorySpace t Ξ)) :=
  Measurable.subtype_mk (ContinuousMap.measurable_iff_eval.mpr fun s ↦ ((hξ s.1.toNNReal).comp
    (measurable_prodMk_left (x := (⟨s.1.toNNReal, mem_Iic.mpr le_rfl⟩ : Iic _)))).mono
    (ℱ.le s.1.toNNReal) le_rfl)
/-- Canonical càdlàg path space $D([0, t]; \Xi)$ inside `SkorokhodSpace`. -/
abbrev CadlagHistorySpace (t : ℝ) (Ξ : Set (EuclideanSpace ℝ (Fin ℓ))) : Type :=
  {γ : SkorokhodSpace (EuclideanSpace ℝ (Fin ℓ)) // ∀ s ∈ Icc 0 t, γ s.toNNReal ∈ Ξ}
/-- Stopped evaluation of `γ : CadlagHistorySpace t Ξ` at `s ∈ ℝ`. -/
noncomputable def cadlagHistoryEval {t : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))}
    (γ : CadlagHistorySpace t Ξ) (s : ℝ) : EuclideanSpace ℝ (Fin ℓ) := γ.1 (min s t).toNNReal
lemma cadlagHistoryEval_def {t : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))}
    (γ : CadlagHistorySpace t Ξ) (s : ℝ) :
    cadlagHistoryEval γ s = γ.1 (min s t).toNNReal := by rfl
/-- Coordinate-wise Borel measurability of evaluation on `SkorokhodSpace`. -/
theorem measurable_skorokhod_eval (u : ℝ≥0) :
    Measurable (fun γ : SkorokhodSpace (EuclideanSpace ℝ (Fin ℓ)) ↦ γ u) :=
  (EuclideanSpace.equiv (Fin ℓ) ℝ).symm.continuous.measurable.comp (Measurable.of_eval fun i ↦
    (SkorokhodSpace.measurable_eval u).comp
      (SkorokhodSpace.continuous_mapCLM (EuclideanSpace.proj (𝕜 := ℝ) i)).measurable)
/-- Joint Borel measurability of evaluation on `Icc (0 : ℝ) T × SkorokhodSpace _`. -/
theorem measurable_skorokhod_eval_prod (T : ℝ) : Measurable (fun p : Icc (0 : ℝ) T ×
    SkorokhodSpace (EuclideanSpace ℝ (Fin ℓ)) ↦ p.2 p.1.1.toNNReal) := by
  let Sk := SkorokhodSpace (E ℓ); let dy (n k : ℕ) : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n
  let ix (n : ℕ) (s : Icc 0 T) : ℕ := ⌊(2 : ℝ) ^ n * s.1⌋₊
  refine measurable_of_tendsto_metrizable (f := fun n (p : Icc 0 T × Sk) ↦ p.2 (dy n (ix n p.1)))
    (fun n A hA ↦ ?_) (tendsto_pi_nhds.mpr fun ⟨s, γ⟩ ↦ ?_)
  · rw [show (fun p : Icc 0 T × Sk ↦ p.2 (dy n (ix n p.1))) ⁻¹' A =
      ⋃ k, (ix n ⁻¹' {k}) ×ˢ ((fun γ : Sk ↦ γ (dy n k)) ⁻¹' A) from Set.ext fun p ↦ by
        simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
        exact ⟨fun h ↦ ⟨ix n p.1, rfl, by simpa using h⟩, fun ⟨k, h, hk⟩ ↦ by simpa [h] using hk⟩]
    exact MeasurableSet.iUnion fun k ↦ ((Nat.measurable_floor.comp (measurable_const.mul
      measurable_subtype_coe)) (measurableSet_singleton k)).prod
      ((measurable_skorokhod_eval (dy n k)) hA)
  · have hgt n : s.1.toNNReal < dy n (ix n s) := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ s.2.1]; push_cast [dy, ix]
      rw [lt_div_iff₀ (by positivity), mul_comm s.1]; exact Nat.lt_floor_add_one _
    refine (γ.isRightContinuous s.1.toNNReal).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall hgt))
    rw [← NNReal.tendsto_coe]; refine tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero
      (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
    have h1 : s.1 ≤ (dy n (ix n s) : ℝ) := by
      simpa [Real.coe_toNNReal _ s.2.1] using NNReal.coe_le_coe.mpr (hgt n).le
    have h2 : (dy n (ix n s) : ℝ) ≤ s.1 + (1 / 2 : ℝ) ^ n := by
      push_cast [dy, ix]; rw [add_div, one_div_pow]; gcongr; rw [div_le_iff₀ (by positivity),
        mul_comm s.1]; exact Nat.floor_le (mul_nonneg (by positivity) s.2.1)
    rw [Real.dist_eq, Real.coe_toNNReal _ s.2.1, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
lemma cadlagHistoryEval_mem {t : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))} (ht : 0 ≤ t)
    (γ : CadlagHistorySpace t Ξ) (s : ℝ) : cadlagHistoryEval γ s ∈ Ξ := by
  rw [cadlagHistoryEval_def]; by_cases hs : 0 ≤ min s t
  · exact γ.2 (min s t) ⟨hs, min_le_right s t⟩
  · rw [Real.toNNReal_of_nonpos (not_le.mp hs).le, ← Real.toNNReal_zero]; exact γ.2 0 ⟨le_rfl, ht⟩
lemma measurable_cadlagHistoryEval {t : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))}
    (γ : CadlagHistorySpace t Ξ) : Measurable (cadlagHistoryEval γ) :=
  (stronglyMeasurable_of_isRightContinuous γ.1.isRightContinuous).measurable.comp
    (measurable_id.min measurable_const).real_toNNReal
lemma measurable_cadlagHistoryEval_end {t : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))} :
    Measurable (fun γ : CadlagHistorySpace t Ξ ↦ cadlagHistoryEval γ t) := by
  simp only [cadlagHistoryEval_def, min_self]
  exact (measurable_skorokhod_eval t.toNNReal).comp measurable_subtype_coe
/-- Borel measurability of the `R`-integral functional on `CadlagHistorySpace t Ξ`. -/
theorem measurable_intervalIntegral_R_cadlagHistory (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    Measurable (fun γ : CadlagHistorySpace t Ξ ↦
      ∫ s in (0 : ℝ)..t, R s (cadlagHistoryEval γ s) x y) :=
  measurable_intervalIntegral_R_of_eval_prod hA1 ht cadlagHistoryEval
    (fun γ s _ ↦ cadlagHistoryEval_mem ht γ s) ((show (fun p : Ioc 0 t × CadlagHistorySpace t Ξ
      ↦ cadlagHistoryEval p.2 p.1.1) = fun p ↦ p.2.1 p.1.1.toNNReal from funext fun p ↦ by
      simp [cadlagHistoryEval_def, p.1.2.2]) ▸ (measurable_skorokhod_eval_prod t).comp
    (((continuous_subtype_val.subtype_mk fun (p : Ioc 0 t) ↦
      Ioc_subset_Icc_self p.2).measurable.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd))) x y
end CanonicalPathSpaces

/-! ### SAA Drift, Empirical Measure, Lemma 3, and Theorem 4 -/
section SAAConvergence
open ProbabilityTheory (empiricalSupDiscrepancy empiricalExpectation empiricalExpectation_def
  bracketingNumber_range_lt_top_of_lipschitz
  isGlivenkoCantelliAlong_of_integrable_of_bracketingNumber_lt_top empiricalSupDiscrepancy_nonneg
  abs_sub_le_empiricalSupDiscrepancy strong_law_ae_real)
variable {ℓ n m : ℕ}

/-- Sample average approximation (SAA) drift $\bar{\Phi}_N(t, \mathbf{x})$ (`eq:SAA_of_Phi`). -/
noncomputable def saaDrift {Ω ΩS : Type*} (R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ
    (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (Φ : ℝ → EuclideanSpace ℝ
    (Fin ℓ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m))) (ξ : ℝ≥0 → Ω →
    EuclideanSpace ℝ (Fin ℓ)) (Z : ℕ → ΩS → Ω) (N : ℕ) (ωs : ΩS) (t : ℝ) (x : EuclideanSpace ℝ
    (Fin n)) : EuclideanSpace ℝ (Fin n) := (1 / (N : ℝ)) • ∑ i : Fin N,
  Φ t (ξ t.toNNReal (Z i ωs)) x (secondStageSol R F Y t (historyPath ξ t (Z i ωs)) x)
lemma saaDrift_def {Ω ΩS : Type*} (R F Φ Y ξ Z N ωs t x) :
    saaDrift (ℓ := ℓ) (n := n) (m := m) (Ω := Ω) (ΩS := ΩS) R F Φ Y ξ Z N ωs t x =
      (1 / (N : ℝ)) • ∑ i : Fin N, Φ t (ξ t.toNNReal (Z i ωs)) x
        (secondStageSol R F Y t (historyPath ξ t (Z i ωs)) x) := by rfl
/-- Empirical probability measure $\frac{1}{N} \sum_{i=1}^N \delta_{Z_i(\omega_s)}$ on `Ω`. -/
noncomputable def empiricalMeasure {Ω ΩS : Type*} [MeasurableSpace Ω] (Z : ℕ → ΩS → Ω) (N : ℕ)
    (ωs : ΩS) : Measure Ω := (1 / (N : ℝ≥0∞)) • ∑ i : Fin N, Measure.dirac (Z i ωs)
lemma empiricalMeasure_def {Ω ΩS : Type*} [MeasurableSpace Ω] (Z : ℕ → ΩS → Ω) (N : ℕ)
    (ωs : ΩS) : empiricalMeasure Z N ωs =
      (1 / (N : ℝ≥0∞)) • ∑ i : Fin N, Measure.dirac (Z i ωs) := by rfl
lemma isProbabilityMeasure_empiricalMeasure {Ω ΩS : Type*} [MeasurableSpace Ω] (Z : ℕ → ΩS → Ω)
    {N : ℕ} (hN : 0 < N) (ωs : ΩS) : IsProbabilityMeasure (empiricalMeasure Z N ωs) := ⟨by
  rw [empiricalMeasure_def, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_of_mem (mem_univ _), Pi.one_apply,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul, one_div]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)⟩
/-- Uniform spatial SAA drift error
$\sup_{\mathbf{x} \in K} \|\bar{\Phi}_N(t, \mathbf{x}) - \bar{\Phi}(t, \mathbf{x})\|$. -/
noncomputable def saaDriftSupError {Ω ΩS : Type*} [MeasurableSpace Ω] (R F : ℝ → EuclideanSpace ℝ
    (Fin ℓ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Φ : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)) (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m)))
    (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)) (P : Measure Ω) (K : Set (EuclideanSpace ℝ (Fin n)))
    (Z : ℕ → ΩS → Ω) (N : ℕ) (ωs : ΩS) (t : ℝ) : ℝ :=
  sSup ((fun x ↦ ‖saaDrift R F Φ Y ξ Z N ωs t x - expectedDrift P R F Φ Y ξ t x‖) '' K)
lemma saaDriftSupError_def {Ω ΩS : Type*} [MeasurableSpace Ω] (R F Φ Y ξ P K Z N ωs t) :
    saaDriftSupError (ℓ := ℓ) (n := n) (m := m) (Ω := Ω) (ΩS := ΩS) R F Φ Y ξ P K Z N ωs t =
      sSup ((fun x ↦
        ‖saaDrift R F Φ Y ξ Z N ωs t x - expectedDrift P R F Φ Y ξ t x‖) '' K) := by rfl
variable {T : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))} {Y : ℝ → EuclideanSpace ℝ (Fin ℓ) →
  Set (EuclideanSpace ℝ (Fin m))} {YBar : Set (EuclideanSpace ℝ (Fin m))} {R F : ℝ →
  EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
  EuclideanSpace ℝ (Fin m)} {Φ : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
  EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {ℓR ℓF ℓΦ : ℝ → ℝ}
  {bΦ : ℝ → EuclideanSpace ℝ (Fin ℓ) → ℝ} {mF : ℝ}
private lemma saaDriftSupError_nonneg {Ω ΩS : Type*} [MeasurableSpace Ω] {ξ : ℝ≥0 → Ω → E ℓ}
    {P : Measure Ω} {K : Set (E n)} {Z : ℕ → ΩS → Ω} {N : ℕ} {ωs : ΩS} {t : ℝ} :
    0 ≤ saaDriftSupError R F Φ Y ξ P K Z N ωs t :=
  saaDriftSupError_def R F Φ Y ξ P K Z N ωs t ▸ Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
private lemma hpMem {Ω : Type*} {ξ : ℝ≥0 → Ω → E ℓ} {T t : ℝ} (ht : t ≤ T)
    (hξm : ∀ s ∈ Icc 0 T, ∀ ω, ξ s.toNNReal ω ∈ Ξ) (ω : Ω) :
    ∀ s ∈ Icc 0 t, historyPath ξ t ω s ∈ Ξ := fun s hs ↦
  (historyPath_apply_of_le ξ hs.2 ω).symm ▸ hξm s ⟨hs.1, hs.2.trans ht⟩ ω
private lemma measurable_xi_at {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {ξ : ℝ≥0 → Ω → E ℓ} (hξ : IsProgressive ℱ ξ) (t : ℝ) : Measurable (fun ω ↦ ξ t.toNNReal ω) :=
  ((hξ t.toNNReal).comp (measurable_prodMk_left (x := (⟨t.toNNReal, mem_Iic.mpr le_rfl⟩ :
    Iic _)))).mono (ℱ.le t.toNNReal) le_rfl
private lemma measurable_Phi_comp {α : Type*} [MeasurableSpace α] (hΦc : ContinuousOn (fun p :
    ℝ × E ℓ × E n × E m ↦ Φ p.1 p.2.1 p.2.2.1 p.2.2.2) (Ici 0 ×ˢ Ξ ×ˢ univ ×ˢ univ)) {t : α → ℝ}
    {ξv : α → E ℓ} {x : α → E n} {y : α → E m} (ht : Measurable t) (hξv : Measurable ξv)
    (hx : Measurable x) (hy : Measurable y) (htn : ∀ a, 0 ≤ t a) (hξm : ∀ a, ξv a ∈ Ξ) :
    Measurable (fun a ↦ Φ (t a) (ξv a) (x a) (y a)) :=
  measurable_comp_continuousOn hΦc (ht.prodMk (hξv.prodMk (hx.prodMk hy))) fun a ↦
    ⟨htn a, hξm a, trivial, trivial⟩
private lemma integrable_of_nonneg_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hg : Integrable g ν) (hm : AEStronglyMeasurable f ν) (h0 : ∀ a, 0 ≤ f a)
    (hle : ∀ a, f a ≤ g a) : Integrable f ν :=
  hg.mono' hm (Eventually.of_forall fun a ↦ (Real.norm_of_nonneg (h0 a)).trans_le (hle a))
/-- Identification of `saaDrift` with `expectedDrift` under `empiricalMeasure`. -/
theorem saaDrift_eq_expectedDrift_empiricalMeasure {Ω ΩS : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)} {t : ℝ}
    (ht : t ∈ Icc 0 T) (hξ : IsProgressive ℱ ξ) (hξ_mem : ∀ s ∈ Icc 0 T, ∀ ω, ξ s.toNNReal ω ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (hA3 : HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ)
    (hGraph : MeasurableSet {p : (Icc (0 : ℝ) T × Ω) × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ Y p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)}) (Z : ℕ → ΩS → Ω) {N : ℕ} (ωs : ΩS)
    (x : EuclideanSpace ℝ (Fin n)) :
    saaDrift R F Φ Y ξ Z N ωs t x = expectedDrift (empiricalMeasure Z N ωs) R F Φ Y ξ t x := by
  let f ω := Φ t (ξ t.toNNReal ω) x (secondStageSol R F Y t (historyPath ξ t ω) x)
  let δ (i : Fin N) := Measure.dirac (Z i ωs)
  have ha i : AEStronglyMeasurable f (δ i) := by
    have hπ := (measurable_id (α := Ω)).nullMeasurable (μ := δ i).measurable'
    have hnull : NullMeasurable f (δ i) := measurable_Phi_comp (hasAssumptionA3_iff.mp hA3).1
      measurable_const ((measurable_xi_at hξ t).comp hπ) measurable_const
      ((measurable_secondStageSol_historySpace_nullMeasurableSpace (δ i) ht (historyPath ξ t)
        (measurable_historyPath hξ t) (hpMem ht.2 hξ_mem)
        (by simpa only [historyPath_apply_self] using measurable_xi_at hξ t)
        (fun x₀ y₀ ↦ measurable_intervalIntegral_R_of_eval_prod hA1 ht.1 (historyPath ξ t)
          (fun ω s hs ↦ hpMem ht.2 hξ_mem ω s ⟨hs.1.le, hs.2⟩) (by
            rw [show (fun p : Ioc 0 t × Ω ↦ historyPath ξ t p.2 p.1.1) = fun p ↦
              ξ p.1.1.toNNReal p.2 from funext fun p ↦ historyPath_apply_of_le ξ p.1.2.2 p.2]
            exact (measurable_historyPath_prod hξ T).comp (((measurable_subtype_coe.comp
              measurable_fst).subtype_mk : Measurable fun p : Ioc 0 t × Ω ↦ (⟨p.1.1,
                ⟨p.1.2.1.le, p.1.2.2.trans ht.2⟩⟩ : Icc 0 T)).prodMk measurable_snd)) x₀ y₀)
        (by
          rw [show {p : Ω × E m | p.2 ∈ Y t (historyPath ξ t p.1 t)} = (fun p : Ω × E m ↦
            ((⟨t, ht⟩, p.1), p.2)) ⁻¹' {p : (Icc 0 T × Ω) × E m | p.2 ∈ Y p.1.1.1
            (ξ p.1.1.1.toNNReal p.1.2)} by ext p; simp]
          exact hGraph.preimage ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
        hY hA1 hA2).comp (measurable_id.prodMk measurable_const)) (fun _ ↦ ht.1) (hξ_mem t ht)
    exact hnull.aemeasurable.aestronglyMeasurable
  have hd i : ∫ ω, f ω ∂(δ i) = f (Z i ωs) := by
    have hfa : f (Z i ωs) = (ha i).mk f (Z i ωs) := by
      by_contra hne; obtain ⟨_, hs, _, h0⟩ :=
        exists_measurable_superset_of_null (ae_iff.mp (ha i).ae_eq_mk)
      exact absurd ((indicator_of_mem (hs hne) 1).symm.trans_le
        (Measure.le_dirac_apply.trans_eq h0)) (by norm_num)
    rw [integral_congr_ae (ha i).ae_eq_mk, integral_dirac' _ _ (ha i).stronglyMeasurable_mk, hfa]
  rw [saaDrift_def, expectedDrift_def, empiricalMeasure_def, integral_smul_measure,
    integral_finsetSum_measure fun i _ ↦ (integrable_dirac' (ha i).stronglyMeasurable_mk
      (by simp)).congr (ha i).ae_eq_mk.symm]
  dsimp only [δ] at hd; simp_rw [hd]; simp [f]
private lemma norm_feedback_sub_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {ξ : ℝ≥0 → Ω → E ℓ} (hξ : IsProgressive ℱ ξ)
    (hξm : ∀ s ∈ Icc 0 T, ∀ ω, ξ s.toNNReal ω ∈ Ξ) (hY : IsAdmissibleResponseSet T Ξ Y YBar)
    (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) (hA2 : HasAssumptionA2 T Ξ F ℓF mF)
    (hA3 : HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ) {t : ℝ} (ht : t ∈ Icc 0 T) (ω : Ω) (x₁ x₂ : E n) :
    ‖Φ t (ξ t.toNNReal ω) x₁ (secondStageSol R F Y t (historyPath ξ t ω) x₁) -
      Φ t (ξ t.toNNReal ω) x₂ (secondStageSol R F Y t (historyPath ξ t ω) x₂)‖ ≤
        ℓΦ t * (1 + kappaY ℓR ℓF mF t) * ‖x₁ - x₂‖ := by
  obtain ⟨_, _, hℓn, hΦl, _, _, _⟩ := hasAssumptionA3_iff.mp hA3
  have hΦ := hΦl t ht _ (hξm t ht ω) _ (hξm t ht ω) x₁ x₂ (secondStageSol R F Y t
    (historyPath ξ t ω) x₁) (secondStageSol R F Y t (historyPath ξ t ω) x₂)
  rw [sub_self, norm_zero, zero_add] at hΦ
  exact hΦ.trans ((mul_le_mul_of_nonneg_left (add_le_add_right (norm_secondStageSol_sub_le ht
    (measurable_historyPath hξ t ω) (hpMem ht.2 hξm ω) hY hA1 hA2 x₁ x₂) _) (hℓn t ht)).trans_eq
    (by ring))
private lemma continuous_saaDrift_sub_expectedDrift {Ω ΩS : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {ξ : ℝ≥0 → Ω → E ℓ} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hξ : IsProgressive ℱ ξ) (hξm : ∀ s ∈ Icc 0 T, ∀ ω, ξ s.toNNReal ω ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (hA3 : HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ) (Z : ℕ → ΩS → Ω)
    (N : ℕ) (ωs : ΩS) (hexp : ∀ x₁ x₂ : E n, ‖expectedDrift P R F Φ Y ξ t x₁ -
      expectedDrift P R F Φ Y ξ t x₂‖ ≤ ℓΦ t * (1 + kappaY ℓR ℓF mF t) * ‖x₁ - x₂‖) : Continuous
    (fun x : E n ↦ ‖saaDrift R F Φ Y ξ Z N ωs t x - expectedDrift P R F Φ Y ξ t x‖) := by
  let Lt := ℓΦ t * (1 + kappaY ℓR ℓF mF t)
  have hL : 0 ≤ Lt := mul_nonneg ((hasAssumptionA3_iff.mp hA3).2.2.1 t ht) (add_nonneg zero_le_one
    (kappaY_nonneg ht.1 (hasAssumptionA2_iff.mp hA2).2.2.2.1 ((hasAssumptionA2_iff.mp hA2).2.2.1 t
      ht) fun s hs ↦ (hasAssumptionA1_iff.mp hA1).2.2.2.2.1 s ⟨hs.1, hs.2.trans ht.2⟩))
  have hsL x₁ x₂ : ‖saaDrift R F Φ Y ξ Z N ωs t x₁ - saaDrift R F Φ Y ξ Z N ωs t x₂‖ ≤
      Lt * ‖x₁ - x₂‖ := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [saaDrift_def, mul_nonneg hL (norm_nonneg _)]
    · rw [saaDrift_def, saaDrift_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      calc (1 / (N : ℝ)) * ‖∑ i : Fin N, _‖
          ≤ (1 / (N : ℝ)) * ∑ i : Fin N, (Lt * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
              norm_feedback_sub_le hξ hξm hY hA1 hA2 hA3 ht (Z i ωs) x₁ x₂)) (by positivity)
        _ = Lt * ‖x₁ - x₂‖ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← mul_assoc, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (2 * Lt)) fun x₁ x₂ ↦ ?_).continuous
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have h1 := hsL x₁ x₂; have h2 := hexp x₁ x₂
  let sD := saaDrift R F Φ Y ξ Z N ωs t; let eD := expectedDrift P R F Φ Y ξ t
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [show (sD x₁ - eD x₁) - (sD x₂ - eD x₂) = (sD x₁ - sD x₂) - (eD x₁ - eD x₂) by abel]
  exact (norm_sub_le _ _).trans (by rw [dist_eq_norm]; linarith)
private lemma integrable_Phi_zero_prod {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 ‹_›} {ξ : ℝ≥0 → Ω → E ℓ} (hξ : IsProgressive ℱ ξ)
    (hξm : ∀ s ∈ Icc 0 T, ∀ ω, ξ s.toNNReal ω ∈ Ξ) (hA3 : HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ) :
    Integrable (fun p : Icc 0 T × Ω ↦ ‖Φ p.1.1 (ξ p.1.1.toNNReal p.2) 0 0‖)
      ((volume.comap (Subtype.val : Icc 0 T → ℝ)).prod P) := by
  have := isFiniteMeasure_comap_Icc T; have hmp := measurePreserving_subtype_Icc T
  obtain ⟨hΦc, _, _, _, hb0, hbi, hbe⟩ := hasAssumptionA3_iff.mp hA3
  have hm : Measurable (fun p : Icc 0 T × Ω ↦ ‖Φ p.1.1 (ξ p.1.1.toNNReal p.2) 0 0‖) :=
    (measurable_Phi_comp hΦc (measurable_subtype_coe.comp measurable_fst)
      (measurable_historyPath_prod hξ T) measurable_const measurable_const (fun p ↦ p.1.2.1)
      (fun p ↦ hξm p.1.1 p.1.2 p.2)).norm
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) ((hmp.integrable_comp_emb
    (MeasurableEmbedding.subtype_coe measurableSet_Icc)).mpr hbe).hasFiniteIntegral
  filter_upwards [hmp.quasiMeasurePreserving.ae hbi] with t ht
  calc ∫⁻ ω, ENNReal.ofReal ‖Φ t.1 (ξ t.1.toNNReal ω) 0 0‖ ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (bΦ t.1 (ξ t.1.toNNReal ω)) ∂P :=
        lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hb0 t.1 t.2 _ (hξm t.1 t.2 ω)).2
    _ = ENNReal.ofReal (∫ ω, bΦ t.1 (ξ t.1.toNNReal ω) ∂P) := (ofReal_integral_eq_lintegral_ofReal
        ht (Eventually.of_forall fun ω ↦ (hb0 t.1 t.2 _ (hξm t.1 t.2 ω)).1)).symm
    _ ≤ ‖∫ ω, bΦ t.1 (ξ t.1.toNNReal ω) ∂P‖ₑ :=
        by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
private lemma ae_integrableOn_Phi_zero_sample {Ω ΩS : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ΩS] (P : Measure Ω) [IsProbabilityMeasure P] (μS : Measure ΩS)
    {ℱ : Filtration ℝ≥0 ‹_›} {ξ : ℝ≥0 → Ω → E ℓ} (hξ : IsProgressive ℱ ξ) (hξm : ∀ s ∈ Icc 0 T,
    ∀ ω, ξ s.toNNReal ω ∈ Ξ) (hA3 : HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ) {Z : ℕ → ΩS → Ω} (hZm :
    ∀ i, Measurable (Z i)) (hZmap : ∀ i, μS.map (Z i) = P) : ∀ᵐ ωs ∂μS, ∀ i : ℕ, IntegrableOn
    (fun t ↦ ‖Φ t (ξ t.toNNReal (Z i ωs)) 0 0‖) (Icc 0 T) := by
  have := isFiniteMeasure_comap_Icc T; have hi := integrable_Phi_zero_prod P hξ hξm hA3
  rw [ae_all_iff]; intro i
  filter_upwards [(⟨hZm i, hZmap i⟩ : MeasurePreserving (Z i) μS P).quasiMeasurePreserving.ae
    ((integrable_prod_iff' hi.aestronglyMeasurable).mp hi).1] with ωs hωs
  exact ((measurePreserving_subtype_Icc T).integrable_comp_emb
    (MeasurableEmbedding.subtype_coe measurableSet_Icc)).mp hωs
private lemma csSup_image_eq_ciSup_of_denseRange {α : Type*} [TopologicalSpace α] {K : Set α}
    (hKne : K.Nonempty) {d : ℕ → K} (hd : DenseRange d) {f : α → ℝ} (hf : Continuous f)
    (hbdd : BddAbove (f '' K)) : sSup (f '' K) = ⨆ j : ℕ, f (d j).1 := by
  have hd' : BddAbove (range fun j ↦ f (d j).1) :=
    hbdd.mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, (d j).2, rfl⟩)
  refine le_antisymm (csSup_le (hKne.image f) ?_) (ciSup_le fun j ↦ le_csSup hbdd ⟨_, (d j).2, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.mp
    (hf.continuousAt.preimage_mem_nhds (ball_mem_nhds (f x) hε))
  obtain ⟨j, hj⟩ := hd.exists_mem_open (hUo.preimage continuous_subtype_val) ⟨⟨x, hx⟩, hxU⟩
  have hm := hU hj; rw [mem_preimage, mem_ball, Real.dist_eq, abs_lt] at hm
  linarith [le_ciSup hd' j]
private lemma norm_avg_sub_le_two_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N : ℕ) {Kc : ℝ} {g : Fin (N + 1) → F} (hg : ∀ i, ‖g i‖ ≤ Kc) {e : F} (he : ‖e‖ ≤ Kc) :
    ‖(1 / ((N + 1 : ℕ) : ℝ)) • ∑ i, g i - e‖ ≤ 2 * Kc := by
  have h1 : ‖(1 / ((N + 1 : ℕ) : ℝ)) • ∑ i, g i‖ ≤ Kc := (norm_smul _ _).trans_le <|
    (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hg i))
      (norm_nonneg _)).trans_eq (by rw [Real.norm_of_nonneg (by positivity), Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr
      (Nat.succ_ne_zero N))])
  exact (norm_sub_le _ _).trans (by linarith)
private lemma tendsto_empirical_sup_trunc_zero {Ω ΩS : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ΩS] (P : Measure Ω) [IsProbabilityMeasure P] (μS : Measure ΩS)
    {K : Set (E n)} (hKc : IsCompact K) {xs : ℕ → K} (hxs : DenseRange xs)
    {Z : ℕ → ΩS → Ω} (hZm : ∀ i, Measurable (Z i)) (hZmap : ∀ i, μS.map (Z i) = P)
    (hZi : Pairwise fun i j ↦ Z i ⟂ᵢ[μS] Z j) {L : ℝ} (hLn : 0 ≤ L) (Kc : ℕ) {J : Ω → ℝ}
    (hJm : Measurable J) {G : K → Ω → E n} (hGl : ∀ x ω, ‖G x ω‖ ≤ J ω)
    (hGL : ∀ x₁ x₂ ω, ‖G x₁ ω - G x₂ ω‖ ≤ L * ‖x₁.1 - x₂.1‖) {g : ℕ → Ω → E n}
    (hgm : ∀ j, Measurable (g j)) (hω : ∀ j, ∀ᵐ ω ∂P, G (xs j) ω = g j ω) :
    ∀ᵐ ωs ∂μS, Tendsto (fun N : ℕ ↦ ⨆ j : ℕ, ‖(1 / ((N + 1 : ℕ) : ℝ)) • ∑ i : Fin (N + 1),
      (if J (Z i ωs) ≤ (Kc : ℝ) ∧ ‖g j (Z i ωs)‖ ≤ (Kc : ℝ) then g j (Z i ωs) else 0) -
      ∫ ω, (if J ω ≤ (Kc : ℝ) ∧ ‖g j ω‖ ≤ (Kc : ℝ) then g j ω else 0) ∂P‖) atTop (𝓝 0) := by
  let Gc (x : K) (ω : Ω) := if J ω ≤ (Kc : ℝ) then G x ω else 0
  let gc (j : ℕ) (ω : Ω) := if J ω ≤ (Kc : ℝ) ∧ ‖g j ω‖ ≤ (Kc : ℝ) then g j ω else 0
  have hGa (x : K) : AEStronglyMeasurable (G x) P := by
    choose kS hkS using fun m : ℕ ↦ hxs.exists_dist_lt x (by positivity : 0 < 1 / ((m : ℝ) + 1))
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hgm (kS m)).aestronglyMeasurable.congr
      ((hω (kS m)).mono fun _ h ↦ h.symm)) (Eventually.of_forall fun ω ↦
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦
      (hGL (xs (kS m)) x ω).trans (mul_le_mul_of_nonneg_left (by simpa [Subtype.dist_eq,
      dist_eq_norm, norm_sub_rev] using (hkS m).le) hLn)) (by simpa [mul_zero] using
      ((tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
        Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0)).const_mul L))))
  have hGcn x ω : ‖Gc x ω‖ ≤ (Kc : ℝ) := by
    dsimp [Gc]; split_ifs with h <;> first | exact (hGl x ω).trans h | simp
  have hGci (x : K) : Integrable (Gc x) P := (integrable_const (Kc : ℝ)).mono'
    ((show Gc x = {ω : Ω | J ω ≤ (Kc : ℝ)}.indicator (G x) from funext fun ω ↦ by
      by_cases h : J ω ≤ (Kc : ℝ) <;> simp [Gc, h]) ▸ (hGa x).indicator
      (measurableSet_le hJm measurable_const)) (Eventually.of_forall (hGcn x))
  have hGC (r : Fin n) : ∀ᵐ ωs ∂μS, Tendsto (fun N ↦ empiricalSupDiscrepancy P (range fun
      x : K ↦ fun ω ↦ (Gc x ω) r) (fun i : Fin (N + 1) ↦ Z i ωs)) atTop (𝓝 0) :=
    isGlivenkoCantelliAlong_of_integrable_of_bracketingNumber_lt_top (forall_mem_range.mpr fun x ↦
      (EuclideanSpace.proj (𝕜 := ℝ) r).integrable_comp (hGci x)) (fun _ hε ↦
      bracketingNumber_range_lt_top_of_lipschitz (integrable_const L) (fun _ ↦ hLn)
        (isCompact_iff_isCompact_univ.mp hKc).totallyBounded (fun x ↦
          (EuclideanSpace.proj (𝕜 := ℝ) r).integrable_comp (hGci x)) (fun x₁ x₂ ω ↦ by
          dsimp [Gc]; split_ifs with h
          · exact ((PiLp.norm_apply_le (G x₁ ω - G x₂ ω) r).trans (hGL x₁ x₂ ω)).trans_eq rfl
          · rw [sub_self, abs_zero]; exact mul_nonneg hLn dist_nonneg) hε) hZm hZmap hZi
  have hce {j ω} (h : G (xs j) ω = g j ω) : gc j ω = Gc (xs j) ω := by
    have hn : ‖g j ω‖ ≤ J ω := h ▸ hGl (xs j) ω
    by_cases hJ : J ω ≤ (Kc : ℝ)
    · simp [gc, Gc, hJ, hn.trans hJ, h]
    · simp [gc, Gc, hJ]
  have hns (v : E n) : ‖v‖ ≤ ∑ r : Fin n, |v r| := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_; simp_rw [Real.norm_eq_abs, sq, Finset.sum_mul]
    exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (v i)) (Finset.mem_univ r)) (abs_nonneg (v r))
  filter_upwards [ae_all_iff.mpr hGC, ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun i ↦
    ((⟨hZm i, hZmap i⟩ : MeasurePreserving (Z i) μS P).quasiMeasurePreserving.ae
      (hω j)).mono fun _ h ↦ hce h] with ωs hGCs hcutZ
  refine squeeze_zero (fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _) (fun N ↦ Real.iSup_le
    (fun j ↦ ?_) (Finset.sum_nonneg fun r _ ↦ empiricalSupDiscrepancy_nonneg _ _ _))
    (by simpa using tendsto_finsetSum Finset.univ fun r _ ↦ hGCs r)
  change ‖(1 / ((N + 1 : ℕ) : ℝ)) • ∑ i : Fin (N + 1), gc j (Z i ωs) - ∫ ω, gc j ω ∂P‖ ≤ _
  rw [congrArg ((1 / ((N + 1 : ℕ) : ℝ)) • ·) (Finset.sum_congr rfl fun i _ ↦ hcutZ j i.1),
    integral_congr_ae ((hω j).mono fun _ h ↦ hce h)]
  refine (hns _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  have hpi : (∫ ω, Gc (xs j) ω ∂P) r = ∫ ω, (Gc (xs j) ω) r ∂P :=
    ((EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm (hGci (xs j))).symm
  change |((1 / ((N + 1 : ℕ) : ℝ)) • ∑ i : Fin (N + 1), Gc (xs j) (Z i ωs)) r -
      (∫ ω, Gc (xs j) ω ∂P) r| ≤ _
  rw [show ((1 / ((N + 1 : ℕ) : ℝ)) • ∑ i : Fin (N + 1), Gc (xs j) (Z i ωs)) r =
      empiricalExpectation (fun i : Fin (N + 1) ↦ Z i ωs) (fun ω ↦ (Gc (xs j) ω) r) by
      simp [empiricalExpectation_def, PiLp.smul_apply, Finset.sum_apply, one_div], hpi]
  refine abs_sub_le_empiricalSupDiscrepancy ⟨2 * (Kc : ℝ), ?_⟩ ⟨xs j, rfl⟩
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul _).symm)
  · rw [empiricalExpectation_def, Fintype.card_fin, abs_mul, abs_of_nonneg (inv_nonneg.mpr
      (Nat.cast_nonneg _)), inv_mul_le_iff₀ (by positivity)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ Real.norm_eq_abs _ ▸
      (PiLp.norm_apply_le _ r).trans (hGcn x (Z i.1 ωs))).trans_eq (by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]))
  · exact abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
      abs_nonneg _) (integrable_const _) (Eventually.of_forall fun ω ↦ Real.norm_eq_abs _ ▸
      (PiLp.norm_apply_le _ r).trans (hGcn x ω))).trans_eq (by simp [integral_const]))

private lemma saa_drift_as_convergence_core {Ω ΩS : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩS]
    (P : Measure Ω) [IsProbabilityMeasure P] (μS : Measure ΩS) [IsProbabilityMeasure μS]
    {ℱ : Filtration ℝ≥0 ‹_›} (hT : 0 ≤ T) (K : Set (E n)) (hKc : IsCompact K) (hKne : K.Nonempty)
    {ξ : ℝ≥0 → Ω → E ℓ} (hξ : IsProgressive ℱ ξ) (hξm : ∀ s ∈ Icc 0 T, ∀ ω, ξ s.toNNReal ω ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (hA3 : HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ)
    (hG : MeasurableSet {p : (Icc 0 T × Ω) × E m | p.2 ∈ Y p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)})
    {Z : ℕ → ΩS → Ω} (hZm : ∀ i, Measurable (Z i)) (hZmap : ∀ i, μS.map (Z i) = P)
    (hZi : Pairwise fun i j ↦ Z i ⟂ᵢ[μS] Z j) : ∀ᵐ ωs ∂μS, (∀ N : ℕ, IntervalIntegrable
      (saaDriftSupError R F Φ Y ξ P K Z (N + 1) ωs) volume 0 T) ∧ Tendsto (fun N : ℕ ↦
      ∫ t in 0..T, saaDriftSupError R F Φ Y ξ P K Z (N + 1) ωs t) atTop (𝓝 0) := by
  let μT := volume.comap (Subtype.val : Icc 0 T → ℝ); let err := saaDriftSupError R F Φ Y ξ P K Z
  have : IsFiniteMeasure μT := isFiniteMeasure_comap_Icc T
  have hmp := measurePreserving_subtype_Icc T
  let hmZ i : MeasurePreserving (Z i) μS P := ⟨hZm i, hZmap i⟩
  obtain ⟨_, _, _, _, hℓRn, _⟩ := hasAssumptionA1_iff.mp hA1
  obtain ⟨_, _, hℓFn, hmF, _, _⟩ := hasAssumptionA2_iff.mp hA2
  obtain ⟨hΦc, hℓΦi, hℓΦn, hΦl, _, _, _⟩ := hasAssumptionA3_iff.mp hA3
  obtain ⟨MK₀, hMK⟩ := hKc.isBounded.exists_norm_le; let MK := max MK₀ 0
  obtain ⟨MY₀, hMY⟩ := (isAdmissibleResponseSet_iff.mp hY).1.isBounded.exists_norm_le
  let MY := max MY₀ 0; let ℓ0 t := max 0 (hℓΦi.aestronglyMeasurable.mk ℓΦ t)
  have hℓm : Measurable ℓ0 := measurable_const.max hℓΦi.aestronglyMeasurable.measurable_mk
  have hℓae : ∀ᵐ t ∂volume.restrict (Icc 0 T), ℓΦ t = ℓ0 t := (ae_restrict_mem
    measurableSet_Icc).mp (hℓΦi.aestronglyMeasurable.ae_eq_mk.mono fun t hmk ht ↦ by
      simp only [ℓ0, ← hmk, max_eq_right (hℓΦn t ht)])
  have hℓi := (intIcc_comap T ℓ0).mpr (hℓΦi.congr hℓae)
  let J (p : Icc 0 T × Ω) := ‖Φ p.1.1 (ξ p.1.1.toNNReal p.2) 0 0‖ + ℓ0 p.1.1 * (MK + MY)
  have hJm : Measurable J := (measurable_Phi_comp hΦc (measurable_subtype_coe.comp measurable_fst)
    (measurable_historyPath_prod hξ T) measurable_const measurable_const (fun p ↦ p.1.2.1)
    fun p ↦ hξm p.1.1 p.1.2 p.2).norm.add ((hℓm.comp (measurable_subtype_coe.comp
    measurable_fst)).mul measurable_const)
  have hJnn p : 0 ≤ J p := add_nonneg (norm_nonneg _) (mul_nonneg (le_max_left _ _) (by positivity))
  have hJi : Integrable J (μT.prod P) :=
    (integrable_Phi_zero_prod P hξ hξm hA3).add ((hℓi.comp_fst P).mul_const (MK + MY))
  have : Nonempty K := hKne.to_subtype; obtain ⟨xs, hxs⟩ := TopologicalSpace.exists_dense_seq K
  let G (t : Icc 0 T) (x : E n) ω :=
    Φ t.1 (ξ t.1.toNNReal ω) x (secondStageSol R F Y t.1 (historyPath ξ t.1 ω) x)
  have hGJ (t : Icc 0 T) (htℓ : ℓΦ t.1 = ℓ0 t.1) {x} (hx : x ∈ K) ω : ‖G t x ω‖ ≤ J (t, ω) := by
    have hΦ := hΦl t.1 t.2 _ (hξm t.1 t.2 ω) _ (hξm t.1 t.2 ω) x 0
      (secondStageSol R F Y t.1 (historyPath ξ t.1 ω) x) 0
    simp only [sub_self, norm_zero, zero_add, sub_zero] at hΦ
    have htri := norm_add_le (Φ t.1 (ξ t.1.toNNReal ω) 0 0) (G t x ω - Φ t.1 (ξ t.1.toNNReal ω) 0 0)
    rw [add_sub_cancel] at htri; exact htri.trans (add_le_add le_rfl (hΦ.trans (htℓ ▸
      mul_le_mul_of_nonneg_left (add_le_add ((hMK x hx).trans (le_max_left _ _)) ((hMY _
        (secondStageSol_mem_YBar t.2 (measurable_historyPath hξ t.1 ω) (hpMem t.2.2 hξm ω) hY hA1
        hA2 x)).trans (le_max_left _ _))) (hℓΦn t.1 t.2))))
  have hGja j : AEStronglyMeasurable (fun u : Icc 0 T × Ω ↦ G u.1 (xs j).1 u.2) (μT.prod P) := by
    have hπ := (measurable_id (α := Icc 0 T × Ω)).nullMeasurable (μ := μT.prod P).measurable'
    have hnull : NullMeasurable (fun u : Icc 0 T × Ω ↦ G u.1 (xs j).1 u.2) (μT.prod P) :=
      measurable_Phi_comp hΦc (measurable_subtype_coe.comp (measurable_fst.comp hπ))
        ((measurable_historyPath_prod hξ T).comp hπ) (measurable_const (a := (xs j).1))
        ((measurable_secondStageSol_nullMeasurableSpace P hG hξ hξm hY hA1 hA2).comp
        (measurable_id.prodMk (measurable_const (a := (xs j).1)))) (fun u ↦ u.1.2.1)
        (fun u ↦ hξm u.1.1 u.1.2 u.2)
    exact hnull.aemeasurable.aestronglyMeasurable
  let g j := (hGja j).mk _
  have hgm j : Measurable (g j) := (hGja j).stronglyMeasurable_mk.measurable
  have hgae j : (fun u : Icc 0 T × Ω ↦ G u.1 (xs j).1 u.2) =ᵐ[μT.prod P] g j := (hGja j).ae_eq_mk
  let gc (Kc j : ℕ) (p : Icc 0 T × Ω) := if J p ≤ (Kc : ℝ) ∧ ‖g j p‖ ≤ (Kc : ℝ) then g j p else 0
  have hgcm Kc j : Measurable (gc Kc j) := Measurable.ite ((measurableSet_le hJm
    measurable_const).inter (measurableSet_le (hgm j).norm measurable_const))
    (hgm j) measurable_const
  have hgcn Kc j p : ‖gc Kc j p‖ ≤ (Kc : ℝ) := by
    dsimp [gc]; split_ifs with h; exacts [h.2, by simp]
  let iv (N : ℕ) := 1 / ((N + 1 : ℕ) : ℝ); let eF (j : ℕ) (t : Icc 0 T) := ∫ ω, g j (t, ω) ∂P
  let av (h : Icc 0 T × Ω → E n) N t ωs := iv N • ∑ i : Fin (N + 1), h (t, Z i ωs)
  let eC (Kc j : ℕ) (t : Icc 0 T) := ∫ ω, gc Kc j (t, ω) ∂P
  have heCm Kc j : Measurable (eC Kc j) :=
    (hgcm Kc j).stronglyMeasurable.integral_prod_right'.measurable
  have heCn Kc j t : ‖eC Kc j t‖ ≤ (Kc : ℝ) := (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
    (Eventually.of_forall fun ω ↦ hgcn Kc j (t, ω))).trans_eq (by simp [integral_const]))
  let Dc (Kc N : ℕ) (q : Icc 0 T × ΩS) := ⨆ j : ℕ, ‖av (gc Kc j) N q.1 q.2 - eC Kc j q.1‖
  have hDcm Kc N : Measurable (Dc Kc N) := Measurable.iSup fun j ↦ continuous_norm.measurable.comp
    (((measurable_const (a := iv N)).smul (Finset.measurable_sum Finset.univ fun i _ ↦
      (hgcm Kc j).comp (measurable_fst.prodMk ((hZm i.1).comp measurable_snd)))).sub
      ((heCm Kc j).comp measurable_fst))
  have hDcnn Kc N q : 0 ≤ Dc Kc N q := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hDcl Kc N q : Dc Kc N q ≤ 2 * (Kc : ℝ) := Real.iSup_le (fun j ↦
    norm_avg_sub_le_two_mul N (fun i ↦ hgcn Kc j (q.1, Z i.1 q.2)) (heCn Kc j q.1)) (by positivity)
  have hℓT := hmp.quasiMeasurePreserving.ae hℓae
  have hgjT := ae_all_iff.mpr fun j ↦ Measure.ae_ae_of_ae_prod (hgae j)
  have hD0 (Kc : ℕ) : ∀ᵐ ωs ∂μS, Tendsto (fun N ↦ ∫ t, Dc Kc N (t, ωs) ∂μT) atTop (𝓝 0) := by
    have hsl : ∀ᵐ t : Icc 0 T ∂μT, ∀ᵐ ωs ∂μS, Tendsto (fun N ↦ Dc Kc N (t, ωs)) atTop (𝓝 0) := by
      filter_upwards [hℓT, hgjT] with t htℓ hω
      exact tendsto_empirical_sup_trunc_zero P μS hKc hxs hZm hZmap hZi (mul_nonneg (hℓΦn t.1 t.2)
        (add_nonneg zero_le_one (kappaY_nonneg t.2.1 hmF (hℓFn t.1 t.2) fun s hs ↦ hℓRn s
        ⟨hs.1, hs.2.trans t.2.2⟩))) Kc (J := fun ω ↦ J (t, ω)) (hJm.comp (measurable_const.prodMk
        measurable_id)) (G := fun x ω ↦ G t x.1 ω) (fun x ω ↦ hGJ t htℓ x.2 ω) (fun x₁ x₂ ω ↦
        norm_feedback_sub_le hξ hξm hY hA1 hA2 hA3 t.2 ω x₁.1 x₂.1) (g := fun j ω ↦ g j (t, ω))
        (fun j ↦ (hgm j).comp (measurable_prodMk_left (x := t))) hω
    let Eb := {p : Icc 0 T × ΩS | ¬ Tendsto (fun N ↦ Dc Kc N p) atTop (𝓝 0)}
    have hEm : MeasurableSet Eb := (measurableSet_tendsto (𝓝 (0 : ℝ)) (hDcm Kc)).compl
    filter_upwards [(Measure.measure_prod_null (hEm.preimage measurable_swap)).mp
      (((Measure.measurePreserving_swap (μ := μS) (ν := μT)).measure_preimage
        hEm.nullMeasurableSet).trans (Measure.measure_prod_null_of_ae_null hEm
        (hsl.mono fun t ht ↦ mem_ae_iff.mp ht)))] with ωs hωs
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (F := fun N t ↦
      Dc Kc N (t, ωs)) (fun _ ↦ 2 * (Kc : ℝ)) (fun N ↦ ((hDcm Kc N).comp (measurable_prodMk_right
      (y := ωs))).aestronglyMeasurable) (integrable_const _) (fun N ↦ Eventually.of_forall fun t ↦
      (Real.norm_of_nonneg (hDcnn Kc N (t, ωs))).trans_le (hDcl Kc N (t, ωs))) (ae_iff.mpr hωs)
  let tl (Kc : ℕ) (p : Icc 0 T × Ω) := if (Kc : ℝ) < J p then J p else 0
  have htlm Kc : Measurable (tl Kc) :=
    Measurable.ite (measurableSet_lt measurable_const hJm) hJm measurable_const
  have htlb Kc p : 0 ≤ tl Kc p ∧ tl Kc p ≤ J p := by
    dsimp [tl]; split_ifs; exacts [⟨hJnn p, le_rfl⟩, ⟨le_rfl, hJnn p⟩]
  have htli Kc : Integrable (tl Kc) (μT.prod P) := integrable_of_nonneg_le hJi
    (htlm Kc).aestronglyMeasurable (fun p ↦ (htlb Kc p).1) (fun p ↦ (htlb Kc p).2)
  have hslln (Kc : ℕ) : ∀ᵐ ωs ∂μS, Tendsto (fun N ↦ iv N * ∑ i : Fin (N + 1),
      ∫ t, tl Kc (t, Z i ωs) ∂μT) atTop (𝓝 (∫ p, tl Kc p ∂(μT.prod P))) := by
    let Yt ω := ∫ t : Icc 0 T, tl Kc (t, ω) ∂μT
    have hYm : Measurable Yt := (htlm Kc).stronglyMeasurable.integral_prod_left'.measurable
    have hYi := (hmZ 0).integrable_comp_of_integrable (htli Kc).integral_prod_right
    filter_upwards [strong_law_ae_real (fun i ωs ↦ Yt (Z i ωs)) hYi (fun _ _ hij ↦
      (hZi hij).comp hYm hYm) fun i ↦ ⟨(hYm.comp (hZm i)).aemeasurable,
        (hYm.comp (hZm 0)).aemeasurable, by
          change Measure.map (Yt ∘ Z i) μS = Measure.map (Yt ∘ Z 0) μS
          rw [← Measure.map_map hYm (hZm i), ← Measure.map_map hYm (hZm 0), hZmap i, hZmap 0]⟩]
      with ωs hωs
    rw [← integral_map (hZm 0).aemeasurable hYm.aestronglyMeasurable, hZmap 0,
      ← integral_prod_symm _ (htli Kc)] at hωs
    refine (hωs.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_; dsimp only [comp_apply, Yt, iv]
    rw [div_eq_inv_mul, ← one_div, Fin.sum_univ_eq_sum_range fun i ↦ ∫ t, tl Kc (t, Z i ωs) ∂μT]
  have hJ0Z : ∀ᵐ ωs ∂μS, ∀ i : ℕ, Integrable (fun t : Icc 0 T ↦ J (t, Z i ωs)) μT :=
    (ae_integrableOn_Phi_zero_sample P μS hξ hξm hA3 hZm hZmap).mono fun _ hωs i ↦
      ((intIcc_comap T _).mpr (hωs i)).add (hℓi.mul_const (MK + MY))
  filter_upwards [hJ0Z, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := μS) (ν := μT)).quasiMeasurePreserving.ae
      (((MeasurePreserving.id μT).prod (hmZ i)).quasiMeasurePreserving.ae (hgae j))),
    ae_all_iff.mpr hD0, ae_all_iff.mpr hslln] with ωs hJZ hgjZ hD0ω hsllnω
  have hT_ae N : ∀ᵐ t : Icc 0 T ∂μT, (err (N + 1) ωs t.1 = ⨆ j : ℕ, ‖av (g j) N t ωs - eF j t‖) ∧
      ∀ Kc : ℕ, err (N + 1) ωs t.1 ≤
        Dc Kc N (t, ωs) + iv N * ∑ i : Fin (N + 1), tl Kc (t, Z i ωs) + ∫ ω, tl Kc (t, ω) ∂P := by
    filter_upwards [hℓT, hmp.quasiMeasurePreserving.ae (norm_expectedDrift_sub_le P hG hξ hξm hY
        hA1 hA2 hA3), hgjT, (integrable_prod_iff hJi.aestronglyMeasurable).mp hJi |>.1,
        ae_all_iff.mpr fun i : Fin (N + 1) ↦ ae_all_iff.mpr fun j ↦ hgjZ i j]
      with t htℓ hexp hωg hJt hZg
    have hgi j : Integrable (fun ω ↦ g j (t, ω)) P := (hJt.mono' (((hgm j).comp
      (measurable_prodMk_left (x := t))).aestronglyMeasurable.congr ((hωg j).mono fun _ h ↦
      h.symm)) (Eventually.of_forall fun ω ↦ hGJ t htℓ (xs j).2 ω)).congr (hωg j)
    have hcont := continuous_saaDrift_sub_expectedDrift t.2 hξ hξm hY hA1 hA2 hA3 Z (N + 1) ωs hexp
    have hsup : err (N + 1) ωs t.1 = ⨆ j : ℕ, ‖av (g j) N t ωs - eF j t‖ := by
      dsimp only [err]; rw [saaDriftSupError_def, csSup_image_eq_ciSup_of_denseRange hKne hxs hcont
        (hKc.image hcont).bddAbove]; refine iSup_congr fun j ↦ ?_; dsimp only [av, iv, eF]
      rw [saaDrift_def, expectedDrift_def, integral_congr_ae (hωg j)]; congr 2; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ hZg i j
    refine ⟨hsup, fun Kc ↦ ?_⟩; rw [hsup]
    have hgci j : Integrable (fun ω ↦ gc Kc j (t, ω)) P := (integrable_const _).mono'
      ((hgcm Kc j).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ hgcn Kc j (t, ω))
    have hsub j ω (h : G t (xs j).1 ω = g j (t, ω)) : ‖g j (t, ω) - gc Kc j (t, ω)‖ ≤
        tl Kc (t, ω) := by
      have hn : ‖g j (t, ω)‖ ≤ J (t, ω) := h ▸ hGJ t htℓ (xs j).2 ω
      by_cases hJ : J (t, ω) ≤ (Kc : ℝ)
      · simp [gc, tl, hJ, hn.trans hJ, not_lt.mpr hJ]
      · simp [gc, tl, hJ, lt_of_not_ge hJ, hn]
    refine Real.iSup_le (fun j ↦ ?_) (add_nonneg (add_nonneg (hDcnn Kc N (t, ωs)) (mul_nonneg
      (by positivity) (Finset.sum_nonneg fun i _ ↦ (htlb Kc _).1)))
      (integral_nonneg fun ω ↦ (htlb Kc _).1))
    rw [show av (g j) N t ωs - eF j t = (av (gc Kc j) N t ωs - eC Kc j t) +
      ((av (g j) N t ωs - av (gc Kc j) N t ωs) - (eF j t - eC Kc j t)) by abel]
    refine ((norm_add_le _ _).trans (add_le_add (le_ciSup ⟨2 * (Kc : ℝ), forall_mem_range.mpr fun
      j' ↦ norm_avg_sub_le_two_mul N (fun i ↦ hgcn Kc j' (t, Z i.1 ωs)) (heCn Kc j' t)⟩ j)
      (norm_sub_le _ _))).trans ?_
    rw [add_assoc]; refine add_le_add le_rfl (add_le_add ?_ ?_)
    · dsimp only [av, iv]; rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        hsub _ _ (hZg i j))) (by positivity)
    · dsimp [eF, eC]; rw [← integral_sub (hgi j) (hgci j)]
      exact (norm_integral_le_integral_norm _).trans (integral_mono_ae ((hgi j).sub
        (hgci j)).norm (integrable_of_nonneg_le hJt ((htlm Kc).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable (fun _ ↦ (htlb Kc _).1)
        (fun _ ↦ (htlb Kc _).2)) ((hωg j).mono fun _ h ↦ hsub _ _ h))
  have hDi Kc N : Integrable (fun t : Icc 0 T ↦ Dc Kc N (t, ωs)) μT := integrable_of_nonneg_le
    (integrable_const _) ((hDcm Kc N).comp (measurable_prodMk_right (y := ωs))).aestronglyMeasurable
    (fun t ↦ hDcnn Kc N (t, ωs)) (fun t ↦ hDcl Kc N (t, ωs))
  have hti Kc i : Integrable (fun t : Icc 0 T ↦ tl Kc (t, Z i ωs)) μT := integrable_of_nonneg_le
    (hJZ i) ((htlm Kc).comp (measurable_prodMk_right (y := Z i ωs))).aestronglyMeasurable
    (fun _ ↦ (htlb Kc _).1) (fun _ ↦ (htlb Kc _).2)
  have hsumi Kc N : Integrable (fun t : Icc 0 T ↦ iv N * ∑ i : Fin (N + 1),
      tl Kc (t, Z i ωs)) μT := (integrable_finsetSum Finset.univ fun i _ ↦ hti Kc i.1).const_mul _
  have hSi N : Integrable (fun t : Icc 0 T ↦ err (N + 1) ωs t.1) μT :=
    (((hDi 0 N).add (hsumi 0 N)).add (htli 0).integral_prod_left).mono' ((Measurable.iSup fun j ↦
      continuous_norm.measurable.comp (((measurable_const (a := iv N)).smul (Finset.measurable_sum
      Finset.univ fun i _ ↦ (hgm j).comp (measurable_prodMk_right (y := Z i.1 ωs)))).sub ((hgm
      j).stronglyMeasurable.integral_prod_right'.measurable))).aestronglyMeasurable.congr
      ((hT_ae N).mono fun t ht ↦ ht.1.symm)) ((hT_ae N).mono fun t ht ↦
      (Real.norm_of_nonneg saaDriftSupError_nonneg).trans_le (ht.2 0))
  have hint_le Kc N : ∫ t in 0..T, err (N + 1) ωs t ≤ (∫ t, Dc Kc N (t, ωs) ∂μT) +
      iv N * ∑ i : Fin (N + 1), (∫ t, tl Kc (t, Z i ωs) ∂μT) + ∫ p, tl Kc p ∂(μT.prod P) := by
    have h12 : Integrable (fun t : Icc 0 T ↦
        Dc Kc N (t, ωs) + iv N * ∑ i : Fin (N + 1), tl Kc (t, Z i ωs)) μT :=
      (hDi Kc N).add (hsumi Kc N)
    have h123 : Integrable (fun t : Icc 0 T ↦ (Dc Kc N (t, ωs) +
        iv N * ∑ i : Fin (N + 1), tl Kc (t, Z i ωs)) + ∫ ω, tl Kc (t, ω) ∂P) μT :=
      h12.add (htli Kc).integral_prod_left
    rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← integral_subtype_comap measurableSet_Icc]
    refine (integral_mono_ae (hSi N) h123 ((hT_ae N).mono fun t ht ↦ ht.2 Kc)).trans_eq ?_
    rw [integral_add h12 (htli Kc).integral_prod_left, integral_add (hDi Kc N) (hsumi Kc N),
      integral_const_mul, integral_finsetSum _ fun i _ ↦ hti Kc i.1, ← integral_prod _ (htli Kc)]
  have htl0 : Tendsto (fun Kc ↦ ∫ p, tl Kc p ∂(μT.prod P)) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (f := fun _ ↦ 0) J
      (fun Kc ↦ (htlm Kc).aestronglyMeasurable) hJi (fun Kc ↦ Eventually.of_forall fun p ↦
      (Real.norm_of_nonneg (htlb Kc p).1).trans_le (htlb Kc p).2) (Eventually.of_forall fun p ↦
      let ⟨K₀, hK₀⟩ := exists_nat_gt (J p)
      tendsto_atTop_of_eventually_const (i₀ := K₀) fun Kc hKK₀ ↦ by
        simp [tl, not_lt.mpr (hK₀.le.trans (Nat.cast_le.mpr hKK₀))])
  refine ⟨fun N ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    ((intIcc_comap T _).mp (hSi N)), tendsto_order.2 ⟨fun _ ha ↦ Eventually.of_forall fun _ ↦
    ha.trans_le (intervalIntegral.integral_nonneg hT fun _ _ ↦ saaDriftSupError_nonneg),
    fun ε hε ↦ ?_⟩⟩
  obtain ⟨Kc, hKc⟩ := (htl0.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).exists
  let I := ∫ p, tl Kc p ∂(μT.prod P)
  exact (((hD0ω Kc).eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).and
    ((hsllnω Kc).eventually (Iio_mem_nhds (by linarith : I < I + ε / 4)))).mono
    fun N ⟨h1, h2⟩ ↦ by linarith [hint_le Kc N]

/-- Almost-sure $L^1([0, T])$ uniform SAA drift convergence over any nonempty compact set
`K ⊆ ℝⁿ`. -/
theorem saa_drift_as_convergence_compact {Ω ΩS : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩS]
    (P : Measure Ω) [IsProbabilityMeasure P] (μS : Measure ΩS) [IsProbabilityMeasure μS]
    {ℱ : Filtration ℝ≥0 ‹_›} (hT : 0 ≤ T) (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hξ : IsProgressive ℱ ξ) (hξ_mem : ∀ s ∈ Icc 0 T, ∀ ω, ξ s.toNNReal ω ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (hA3 : HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ)
    (hGraph : MeasurableSet {p : (Icc (0 : ℝ) T × Ω) × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ Y p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)}) {Z : ℕ → ΩS → Ω}
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_map : ∀ i, μS.map (Z i) = P)
    (hZ_indep : Pairwise fun i j ↦ Z i ⟂ᵢ[μS] Z j) : ∀ᵐ ωs ∂μS, Tendsto (fun N : ℕ ↦
      ∫ t in (0 : ℝ)..T, saaDriftSupError R F Φ Y ξ P K Z (N + 1) ωs t) atTop (𝓝 0) :=
  (saa_drift_as_convergence_core P μS hT K hK_comp hK_ne hξ hξ_mem hY hA1 hA2 hA3 hGraph hZ_meas
    hZ_map hZ_indep).mono fun _ h ↦ h.2
/-- Almost-sure $L^1([0, T])$ uniform SAA drift convergence over a compact admissible state set
`X` (supplying an integrable truncation envelope directly from compactness of `X`). -/
theorem lem_SAA_drift_as_convergence {Ω ΩS : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩS]
    (P : Measure Ω) [IsProbabilityMeasure P] (μS : Measure ΩS) [IsProbabilityMeasure μS]
    {ℱ : Filtration ℝ≥0 ‹_›} (hT : 0 ≤ T) {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsAdmissibleStateSet X) (hX_comp : IsCompact X)
    {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)} (hξ : IsProgressive ℱ ξ)
    (hξ_mem : ∀ s ∈ Icc 0 T, ∀ ω, ξ s.toNNReal ω ∈ Ξ) (hY : IsAdmissibleResponseSet T Ξ Y YBar)
    (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) (hA2 : HasAssumptionA2 T Ξ F ℓF mF)
    (hA3 : HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ) (hGraph : MeasurableSet {p : (Icc (0 : ℝ) T × Ω) ×
      EuclideanSpace ℝ (Fin m) | p.2 ∈ Y p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)}) {Z : ℕ → ΩS → Ω}
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_map : ∀ i, μS.map (Z i) = P)
    (hZ_indep : Pairwise fun i j ↦ Z i ⟂ᵢ[μS] Z j) : ∀ᵐ ωs ∂μS, Tendsto (fun N : ℕ ↦
      ∫ t in (0 : ℝ)..T, saaDriftSupError R F Φ Y ξ P X Z (N + 1) ωs t) atTop (𝓝 0) :=
  saa_drift_as_convergence_compact P μS hT X hX_comp hX.nonempty hξ hξ_mem hY hA1 hA2 hA3 hGraph
    hZ_meas hZ_map hZ_indep
/-- Almost-sure existence, uniqueness, and uniform convergence on `[0, T]` of finite-sample SAA
closed-loop solutions without compactness of `X`. -/
theorem thm_SAA_convergence {Ω ΩS : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩS]
    (P : Measure Ω) [IsProbabilityMeasure P] (μS : Measure ΩS) [IsProbabilityMeasure μS]
    {ℱ : Filtration ℝ≥0 ‹_›} (hT : 0 ≤ T) {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsAdmissibleStateSet X) {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hξ : IsProgressive ℱ ξ) (hξ_mem : ∀ s ∈ Icc 0 T, ∀ ω, ξ s.toNNReal ω ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (hA3 : HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ)
    (hGraph : MeasurableSet {p : (Icc (0 : ℝ) T × Ω) × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ Y p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)}) (hbeta : IntegrableOn
      (betaModulus ℓR ℓF ℓΦ mF) (Icc 0 T)) {Z : ℕ → ΩS → Ω} (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_map : ∀ i, μS.map (Z i) = P) (hZ_indep : Pairwise fun i j ↦ Z i ⟂ᵢ[μS] Z j)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ X) :
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin n)) (xN : ℕ → ΩS → ℝ → EuclideanSpace ℝ (Fin n)),
      IsClosedLoopDSVISol P T X hX R F Φ Y ξ x0 x (fun t γ ↦ secondStageSol R F Y t γ (x t)) ∧
      (∀ᵐ ωs ∂μS, (∀ N : ℕ, let PN := empiricalMeasure Z (N + 1) ωs; IsClosedLoopDSVISol PN T X hX
        R F Φ Y ξ x0 (xN N ωs) (fun t γ ↦ secondStageSol R F Y t γ (xN N ωs t)) ∧ ∀ ⦃x' : ℝ →
        EuclideanSpace ℝ (Fin n)⦄ ⦃y' : ℝ → (ℝ → EuclideanSpace ℝ (Fin ℓ)) → EuclideanSpace ℝ
        (Fin m)⦄, IsClosedLoopDSVISol PN T X hX R F Φ Y ξ x0 x' y' → EqOn x' (xN N ωs) (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂PN, y' t (historyPath ξ t ω) = secondStageSol R F Y t
        (historyPath ξ t ω) (x' t)) ∧ Tendsto (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) T,
        ‖xN N ωs t.1 - x t.1‖) atTop (𝓝 0)) := by
  classical
  obtain ⟨⟨x, hxs⟩, _⟩ :=
    exists_unique_isClosedLoopDSVISol P hT hX hξ hξ_mem hY hA1 hA2 hA3 hGraph hbeta hx0
  obtain ⟨hxac, _, hxi, _, _, hxeq, _⟩ := isClosedLoopDSVISol_iff.mp hxs
  have hxc : ContinuousOn x (Icc 0 T) := uIcc_of_le hT ▸ hxac.continuousOn
  let K := x '' Icc 0 T; have hKc := isCompact_Icc.image_of_continuousOn hxc
  let gd ωs := ∀ i : ℕ, IntegrableOn (fun t ↦ ‖Φ t (ξ t.toNNReal (Z i ωs)) 0 0‖) (Icc 0 T)
  let PN N ωs := empiricalMeasure Z (N + 1) ωs
  have hA3g ωs (hωs : gd ωs) N :
      HasAssumptionA3 (PN N ωs) T Ξ Φ ℓΦ (fun t v ↦ ‖Φ t v 0 0‖) ξ := by
    obtain ⟨hΦc, hℓi, hℓn, hΦl, _, _, _⟩ := hasAssumptionA3_iff.mp hA3
    have hm t (ht : t ∈ Icc 0 T) : StronglyMeasurable fun ω ↦ ‖Φ t (ξ t.toNNReal ω) 0 0‖ :=
      (measurable_Phi_comp hΦc measurable_const (measurable_xi_at hξ t) measurable_const
        measurable_const (fun _ ↦ ht.1) (hξ_mem t ht)).norm.stronglyMeasurable
    refine hasAssumptionA3_iff.mpr ⟨hΦc, hℓi, hℓn, hΦl, fun _ _ _ _ ↦ ⟨norm_nonneg _, le_rfl⟩,
      (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦
        (integrable_smul_measure (by simp) (by simp)).mpr (integrable_finsetSum_measure.mpr
          fun _ _ ↦ integrable_dirac' (hm t ht) (by simp))),
      IntegrableOn.congr_fun ((integrable_finsetSum Finset.univ fun i : Fin (N + 1) ↦ fun _ ↦
        hωs i.1).const_mul (1 / ((N + 1 : ℕ) : ℝ))) (fun t ht ↦ ?_) measurableSet_Icc⟩
    dsimp only [PN]; rw [empiricalMeasure_def, integral_smul_measure, integral_finsetSum_measure
      fun _ _ ↦ integrable_dirac' (hm t ht) (by simp)]
    simp_rw [integral_dirac' _ _ (hm t ht), ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_natCast, smul_eq_mul]
  let xN N ωs := if h : gd ωs then (
    let _ := isProbabilityMeasure_empiricalMeasure Z (Nat.succ_pos N) ωs
    Classical.choose (exists_unique_isClosedLoopDSVISol (PN N ωs) hT hX hξ
      hξ_mem hY hA1 hA2 (hA3g ωs h N) hGraph hbeta hx0).1) else fun _ ↦ x0
  refine ⟨x, xN, hxs, ?_⟩
  filter_upwards [ae_integrableOn_Phi_zero_sample P μS hξ hξ_mem hA3 hZ_meas hZ_map,
    saa_drift_as_convergence_core P μS hT K hKc ⟨x 0, 0, left_mem_Icc.mpr hT, rfl⟩ hξ hξ_mem hY
    hA1 hA2 hA3 hGraph hZ_meas hZ_map hZ_indep] with ωs hωs ⟨hSii, hStend⟩
  have hPN N : IsClosedLoopDSVISol (PN N ωs) T X hX R F Φ Y ξ x0 (xN N ωs)
      (fun t γ ↦ secondStageSol R F Y t γ (xN N ωs t)) := by
    let _ := isProbabilityMeasure_empiricalMeasure Z (Nat.succ_pos N) ωs
    rw [show xN N ωs = _ from dite_eq_left_of_eq_true (eq_true hωs)]
    exact Classical.choose_spec (exists_unique_isClosedLoopDSVISol (PN N ωs) hT hX hξ hξ_mem hY hA1
      hA2 (hA3g ωs hωs N) hGraph hbeta hx0).1
  refine ⟨fun N ↦ ⟨hPN N, fun {x' y'} h' ↦ ?_⟩, ?_⟩
  · let _ := isProbabilityMeasure_empiricalMeasure Z (Nat.succ_pos N) ωs
    obtain ⟨h1, h2⟩ := (exists_unique_isClosedLoopDSVISol (PN N ωs) hT hX hξ hξ_mem hY hA1 hA2
      (hA3g ωs hωs N) hGraph hbeta hx0).2 h' (hPN N)
    exact ⟨h1, fun t ht ↦ (h2 t ht).mono fun _ h ↦ h.1⟩
  · obtain ⟨_, _, _, _, hℓRn, _⟩ := hasAssumptionA1_iff.mp hA1
    obtain ⟨_, _, hℓFn, hmF, _, _⟩ := hasAssumptionA2_iff.mp hA2
    obtain ⟨_, hℓΦi, hℓΦn, _, _, _, _⟩ := hasAssumptionA3_iff.mp hA3
    let k (t : ℝ) := 2 + ℓΦ t * (1 + kappaY ℓR ℓF mF t)
    have hkii : IntervalIntegrable k volume 0 T := (intervalIntegrable_iff_integrableOn_Icc_of_le
      hT).mpr ((show k = fun t ↦ (2 + ℓΦ t) + betaModulus ℓR ℓF ℓΦ mF t from funext fun t ↦ by
        simp [k, betaModulus_def]; ring) ▸ ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      hℓΦi).add hbeta)
    have hknn s (hs : s ∈ Icc 0 T) : 0 ≤ k s := add_nonneg zero_le_two (mul_nonneg (hℓΦn s hs)
      (add_nonneg zero_le_one (kappaY_nonneg hs.1 hmF (hℓFn s hs) fun r hr ↦ hℓRn r
        ⟨hr.1, hr.2.trans hs.2⟩)))
    have hf2 := (isCaratheodoryLipschitzOn_projectedDrift P hT hX hGraph hξ hξ_mem hY hA1 hA2 hA3
      hbeta).integrableOn_comp hxc
    refine squeeze_zero (fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa only [mul_zero] using hStend.const_mul (Real.exp (∫ s in 0..T, k s)))
    let _ := isProbabilityMeasure_empiricalMeasure Z (Nat.succ_pos N) ωs
    have hCN := isCaratheodoryLipschitzOn_projectedDrift (PN N ωs) hT hX hGraph hξ hξ_mem hY hA1
      hA2 (hA3g ωs hωs N) hbeta
    obtain ⟨hxNac, _, hxNi, _, _, hxNeq, _⟩ := isClosedLoopDSVISol_iff.mp (hPN N)
    let pDP s := projectedDrift P X hX R F Φ Y ξ s (x s)
    let pDN s := projectedDrift (PN N ωs) X hX R F Φ Y ξ s (x s)
    have hdii : IntervalIntegrable (fun s ↦ ‖pDN s - pDP s‖) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ((hCN.integrableOn_comp hxc).sub
        hf2).norm
    have hpt : ∀ᵐ s ∂volume.restrict (Icc 0 T),
        ‖pDN s - pDP s‖ ≤ saaDriftSupError R F Φ Y ξ P K Z (N + 1) ωs s := by
      filter_upwards [norm_expectedDrift_sub_le P hGraph hξ hξ_mem hY hA1 hA2 hA3,
        ae_restrict_mem measurableSet_Icc] with s hsl hs
      have h1 := (GameTheory.lipschitzWith_one_hilbertProjection X hX.nonempty
        hX.isClosed.isComplete hX.convex).dist_le_mul (x s - expectedDrift (PN N ωs) R F Φ Y ξ s
        (x s)) (x s - expectedDrift P R F Φ Y ξ s (x s))
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, sub_sub_sub_cancel_left] at h1
      dsimp only [pDN, pDP]; rw [projectedDrift_def, projectedDrift_def, sub_sub_sub_cancel_right]
      exact (h1.trans_eq ((norm_sub_rev _ _).trans (congrArg (‖· - _‖)
        (saaDrift_eq_expectedDrift_empiricalMeasure hs hξ hξ_mem hY hA1 hA2 hA3 hGraph Z ωs
        (x s)).symm))).trans (le_csSup ((hKc.image_of_continuousOn
        (continuous_saaDrift_sub_expectedDrift hs hξ hξ_mem hY hA1 hA2 hA3 Z (N + 1) ωs
        hsl).continuousOn).bddAbove) ⟨x s, ⟨s, hs, rfl⟩, rfl⟩)
    refine Real.iSup_le (fun t ↦ ?_) (mul_nonneg (Real.exp_pos _).le
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ saaDriftSupError_nonneg))
    have htl := ODE.norm_sub_le_of_eq_add_intervalIntegral hCN (uIcc_of_le hT ▸ hxNac.continuousOn)
      hxc hf2 (fun s hs ↦ by
        rw [hxNi]; simpa only [projectedDrift_def, expectedDrift_def] using hxNeq s hs)
      (fun s hs ↦ by
        rw [hxi]; simpa only [projectedDrift_def, expectedDrift_def] using hxeq s hs) t.1 t.2
    rw [hxNi, hxi, sub_self, norm_zero, zero_add] at htl
    exact htl.trans ((mul_le_mul ((intervalIntegral.integral_mono_interval le_rfl t.2.1 t.2.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hdii).trans
      (intervalIntegral.integral_mono_ae_restrict hT hdii (hSii N) hpt)) (Real.exp_le_exp.mpr
      (intervalIntegral.integral_mono_interval le_rfl t.2.1 t.2.2 ((ae_restrict_mem
      measurableSet_Ioc).mono fun s hs ↦ hknn s ⟨hs.1.le, hs.2⟩) hkii)) (Real.exp_pos _).le
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ saaDriftSupError_nonneg)).trans_eq
      (mul_comm _ _))

end SAAConvergence
end Papers.arxiv_2608_06923
