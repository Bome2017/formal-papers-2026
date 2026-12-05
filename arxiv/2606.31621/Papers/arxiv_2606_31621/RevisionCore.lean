module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Wilkinson, Christopher Ferro,
   "Calibrated Probability Forecast Sequences and Measure-Valued Martingales", arXiv:2606.31621,
   https://arxiv.org/abs/2606.31621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2606_31621.PITCore
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Generalized Quantile Functions and Probability Forecast Revisions

This module formalizes the lower generalized quantile function $F^{-1}(t)$ and the probability
forecast revision operator $R(F, G)$ from Sections 4 and 5 of
*Calibrated Probability Forecast Sequences and Measure-Valued Martingales* (`arXiv:2606.31621v1`):

* `quantileCdf`: the lower generalized inverse
  $F^{-1}(t) = \inf \{y \in \mathbb{R} \mid t \le F(y)\}$ on $(0, 1)$, its Galois connection
  `quantileCdf_le_iff`, monotonicity, continuous strict-monotone inverse identities, and joint
  measurability `measurable_quantileCdf` (Section 4, Eqs. 374–380).
* `RevisionFun`, `revId`, and `revInv`: non-decreasing right-continuous revision functions on
  $(0, 1)$ equipped with the evaluation $\sigma$-algebra, the identity revision $I(t) = t$, and the
  lower inverse $R^{-1}(u) = \inf \{t \in (0, 1) \mid u \le R(t)\}$ with its Galois connection
  `revInv_le_iff` and joint measurability (Section 5, lines 488–490, 570).
* `forecastRevision`: the forecast revision $R(F, G)$ (Definition 5.1, Eq. 464), its PIT formula
  $R(F, G)(t) = Z(G, y_t, v_t)$ (Eq. 467), strict-monotone continuous specialization
  $G(F^{-1}(t))$, Dirac specialization (Eq. 469), identity characterization
  `forecastRevision_eq_id_iff` (line 488), and joint measurability `measurable_forecastRevision`
  (line 490).

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_31621

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

/-! ### Section 1: Lower Generalized Quantile Function `F⁻¹` (Section 4, Eqs. 374–380) -/

/-- The lower generalized quantile function `F⁻¹(t) = \inf \{y \in \mathbb{R} \mid t \le F(y)\}`
for `F : CdfFun` and `t ∈ (0, 1)` (Section 4, Eq. 374). -/
noncomputable def quantileCdf (F : CdfFun) (t : ℝ) : ℝ :=
  sInf {y : ℝ | t ≤ F y}

private lemma nonempty_le_cdf {F : CdfFun} {t : ℝ} (ht1 : t < 1) :
    {y : ℝ | t ≤ F y}.Nonempty := by
  obtain ⟨y, hy⟩ := (F.tendsto_atTop.eventually (eventually_gt_nhds ht1)).exists
  exact ⟨y, hy.le⟩

private lemma bddBelow_le_cdf {F : CdfFun} {t : ℝ} (ht0 : 0 < t) :
    BddBelow {y : ℝ | t ≤ F y} := by
  obtain ⟨a, ha⟩ := (F.tendsto_atBot.eventually (eventually_lt_nhds ht0)).exists
  refine ⟨a, fun y hy ↦ ?_⟩
  by_contra hay
  have hmono : F y ≤ F a := F.mono (le_of_not_ge hay)
  have hlt : F a < t := ha
  have hle : t ≤ F y := hy
  linarith

/-- Galois connection `F⁻¹(t) ≤ y ↔ t ≤ F(y)` for `t ∈ (0, 1)` and `y ∈ ℝ`
(Section 4, Eq. 378). -/
theorem quantileCdf_le_iff (F : CdfFun) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    quantileCdf F t ≤ y ↔ t ≤ F y := by
  constructor
  · intro hle
    have hlim : Tendsto (fun n : ℕ ↦ F (y + 1 / ((n : ℝ) + 1))) atTop (𝓝 (F y)) := by
      refine (F.rightContinuous y).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n ↦ ?_))
      · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add h0
      · simp only [mem_Ici, le_add_iff_nonneg_right]
        positivity
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hlt : quantileCdf F t < y + 1 / ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨z, hz_mem, hzy⟩ := exists_lt_of_csInf_lt (nonempty_le_cdf ht.2) hlt
    exact hz_mem.trans (F.mono hzy.le)
  · intro hty
    exact csInf_le (bddBelow_le_cdf ht.1) hty

/-- Strict inequality equivalence `y < F⁻¹(t) ↔ F(y) < t` for `t ∈ (0, 1)`. -/
theorem lt_quantileCdf_iff (F : CdfFun) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    y < quantileCdf F t ↔ F y < t := by
  rw [← not_le, quantileCdf_le_iff F ht y, not_le]

/-- Monotonicity of `F⁻¹` on `(0, 1)` (Section 4, line 380). -/
theorem monotoneOn_quantileCdf (F : CdfFun) : MonotoneOn (quantileCdf F) (Ioo (0 : ℝ) 1) := by
  intro s hs t ht hst
  rw [quantileCdf_le_iff F hs]
  exact hst.trans ((quantileCdf_le_iff F ht (quantileCdf F t)).mp le_rfl)

/-- Joint measurability of `(F, t) ↦ F⁻¹(t)` on `CdfFun × Ioo (0 : ℝ) 1`
(Section 4, line 380). -/
theorem measurable_quantileCdf :
    Measurable (fun p : CdfFun × Ioo (0 : ℝ) 1 ↦ quantileCdf p.1 p.2.1) := by
  refine measurable_of_Iic fun y ↦ ?_
  have hpre : (fun p : CdfFun × Ioo (0 : ℝ) 1 ↦ quantileCdf p.1 p.2.1) ⁻¹' Iic y =
      {p : CdfFun × Ioo (0 : ℝ) 1 | (p.2 : ℝ) ≤ p.1 y} := by
    ext p
    simp only [mem_preimage, mem_Iic, Set.mem_ofPred_eq]
    exact quantileCdf_le_iff p.1 p.2.2 y
  rw [hpre]
  have hm1 : Measurable (fun p : CdfFun × Ioo (0 : ℝ) 1 ↦ (p.2 : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  have hm2 : Measurable (fun p : CdfFun × Ioo (0 : ℝ) 1 ↦ p.1 y) :=
    (measurable_eval_cdfFun y).comp measurable_fst
  exact measurableSet_le hm1 hm2

/-- When `F` is continuous and strictly increasing, `F(F⁻¹(t)) = t` for `t ∈ (0, 1)`. -/
theorem apply_quantileCdf_eq_of_strictMono_continuous {F : CdfFun} (hsm : StrictMono F)
    (hc : Continuous F) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    F (quantileCdf F t) = t := by
  obtain ⟨a, ha⟩ := (F.tendsto_atBot.eventually (eventually_lt_nhds ht.1)).exists
  obtain ⟨b, hb⟩ := (F.tendsto_atTop.eventually (eventually_gt_nhds ht.2)).exists
  have hab : a ≤ b := by
    by_contra hba
    have hmono : F b ≤ F a := F.mono (le_of_not_ge hba)
    have ha' : F a < t := ha
    have hb' : t < F b := hb
    linarith
  obtain ⟨y, _, hy⟩ := intermediate_value_Icc hab hc.continuousOn ⟨ha.le, hb.le⟩
  have hq : quantileCdf F t = y := by
    apply le_antisymm
    · exact (quantileCdf_le_iff F ht y).mpr hy.ge
    · by_contra hlt
      push Not at hlt
      have hle : t ≤ F (quantileCdf F t) := (quantileCdf_le_iff F ht (quantileCdf F t)).mp le_rfl
      have hltF : F (quantileCdf F t) < F y := hsm hlt
      linarith
  rw [hq, hy]

/-- When `F` is strictly increasing, `F⁻¹(F(y)) = y` whenever `F(y) ∈ (0, 1)`. -/
theorem quantileCdf_apply_eq_of_strictMono {F : CdfFun} (hsm : StrictMono F) {y : ℝ}
    (hy : F y ∈ Ioo (0 : ℝ) 1) :
    quantileCdf F (F y) = y := by
  apply le_antisymm
  · exact (quantileCdf_le_iff F hy y).mpr le_rfl
  · by_contra hlt
    push Not at hlt
    have hle : F y ≤ F (quantileCdf F (F y)) :=
      (quantileCdf_le_iff F hy (quantileCdf F (F y))).mp le_rfl
    have hltF : F (quantileCdf F (F y)) < F y := hsm hlt
    linarith

/-! ### Section 2: Forecast Revision Functions `RevisionFun` and Lower Inverse `revInv` -/

/-- A non-decreasing, right-continuous function from `(0, 1)` to `[0, 1]`, extended canonically
by `0` on `(-∞, 0]` and `1` on `[1, ∞)` (Section 5, line 490). -/
structure RevisionFun where
  /-- Underlying real function. -/
  toFun : ℝ → ℝ
  /-- Monotonicity on `(0, 1)`. -/
  monotoneOn_Ioo : MonotoneOn toFun (Ioo (0 : ℝ) 1)
  /-- Right-continuity on `(0, 1)`. -/
  rightContinuous_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, ContinuousWithinAt toFun (Ioi t) t
  /-- Values on `(0, 1)` lie in `[0, 1]`. -/
  mapsTo_Ioo : MapsTo toFun (Ioo (0 : ℝ) 1) (Icc (0 : ℝ) 1)
  /-- Canonical extension `0` for `t ≤ 0`. -/
  eq_zero_of_le_zero : ∀ t ≤ 0, toFun t = 0
  /-- Canonical extension `1` for `1 ≤ t`. -/
  eq_one_of_one_le : ∀ t ≥ 1, toFun t = 1

instance instFunLikeRevisionFun : FunLike RevisionFun ℝ ℝ where
  coe R := R.toFun
  coe_injective R₁ R₂ h := by
    cases R₁
    cases R₂
    congr

@[simp]
theorem RevisionFun.apply_eq_zero_of_le_zero (R : RevisionFun) {t : ℝ} (ht : t ≤ 0) :
    R t = 0 :=
  R.eq_zero_of_le_zero t ht

@[simp]
theorem RevisionFun.apply_eq_one_of_one_le (R : RevisionFun) {t : ℝ} (ht : 1 ≤ t) :
    R t = 1 :=
  R.eq_one_of_one_le t ht

@[ext]
theorem RevisionFun.ext_Ioo {R₁ R₂ : RevisionFun} (h : ∀ t ∈ Ioo (0 : ℝ) 1, R₁ t = R₂ t) :
    R₁ = R₂ := by
  refine DFunLike.ext R₁ R₂ fun t ↦ ?_
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [R₁.apply_eq_zero_of_le_zero ht0, R₂.apply_eq_zero_of_le_zero ht0]
  · rcases lt_or_ge t 1 with ht1 | ht1
    · exact h t ⟨ht0, ht1⟩
    · rw [R₁.apply_eq_one_of_one_le ht1, R₂.apply_eq_one_of_one_le ht1]

/-- Evaluation `σ`-algebra on `RevisionFun`, generated by `R ↦ R t` for `t ∈ (0, 1)`
(Section 5, line 490). -/
instance instMeasurableSpaceRevisionFun : MeasurableSpace RevisionFun :=
  ⨆ (t : ℝ) (_ : t ∈ Ioo (0 : ℝ) 1), MeasurableSpace.comap (fun R : RevisionFun ↦ R t) inferInstance

/-- Point evaluation `R ↦ R t` is measurable for every `t ∈ (0, 1)`. -/
theorem measurable_eval_revisionFun {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Measurable (fun R : RevisionFun ↦ R t) := by
  refine Measurable.of_comap_le ?_
  exact le_biSup (fun s : ℝ ↦ MeasurableSpace.comap (fun R : RevisionFun ↦ R s) inferInstance) ht

/-- A map into `RevisionFun` is measurable if each evaluation at `t ∈ (0, 1)` is measurable. -/
theorem measurable_to_revisionFun {α : Type*} [MeasurableSpace α] {f : α → RevisionFun}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, Measurable fun a ↦ f a t) : Measurable f := by
  change @Measurable α RevisionFun _
    (⨆ (t : ℝ) (_ : t ∈ Ioo (0 : ℝ) 1),
      MeasurableSpace.comap (fun R : RevisionFun ↦ R t) inferInstance) f
  rw [measurable_iff_comap_le, MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro ht
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  exact h t ht

/-- The identity revision `I : (0, 1) → [0, 1]`, `I(t) = t` (Section 5, line 488). -/
noncomputable def revId : RevisionFun where
  toFun t := if t ≤ 0 then 0 else if 1 ≤ t then 1 else t
  monotoneOn_Ioo s hs t ht hst := by
    have hs0 : ¬ s ≤ 0 := not_le.mpr hs.1
    have hs1 : ¬ 1 ≤ s := not_le.mpr hs.2
    have ht0 : ¬ t ≤ 0 := not_le.mpr ht.1
    have ht1 : ¬ 1 ≤ t := not_le.mpr ht.2
    simp [hs0, hs1, ht0, ht1, hst]
  rightContinuous_Ioo t ht := by
    have h_eq : EqOn (fun s : ℝ ↦ if s ≤ 0 then 0 else if 1 ≤ s then 1 else s) id (Ioo 0 1) := by
      intro s hs
      simp [not_le.mpr hs.1, not_le.mpr hs.2]
    have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝[Ioi t] t :=
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)
    exact (continuous_id.continuousWithinAt).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hnhds h_eq) (h_eq ht)
  mapsTo_Ioo t ht := by
    simp [not_le.mpr ht.1, not_le.mpr ht.2, ht.1.le, ht.2.le]
  eq_zero_of_le_zero t ht := by simp [ht]
  eq_one_of_one_le t ht := by
    have ht0 : ¬ t ≤ 0 := by linarith
    simp [ht0, ht]

/-- Evaluation of `revId` on `(0, 1)`: `I(t) = t`. -/
@[simp]
theorem revId_apply_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    revId t = t := by
  change (if t ≤ 0 then 0 else if 1 ≤ t then 1 else t) = t
  simp [not_le.mpr ht.1, not_le.mpr ht.2]

/-- The lower generalized inverse `R⁻¹(u) = \inf \{t \in [0, 1] \mid u \le R(t)\}` of a revision
function `R` on `(0, 1)` (Section 5, line 562 & Eq. 570). -/
noncomputable def revInv (R : RevisionFun) (u : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ u ≤ R t}

private lemma nonempty_le_rev (R : RevisionFun) {u : ℝ} (hu1 : u ≤ 1) :
    {t : ℝ | 0 ≤ t ∧ u ≤ R t}.Nonempty :=
  ⟨1, zero_le_one, by rw [R.apply_eq_one_of_one_le le_rfl]; exact hu1⟩

private lemma bddBelow_le_rev (R : RevisionFun) (u : ℝ) :
    BddBelow {t : ℝ | 0 ≤ t ∧ u ≤ R t} :=
  ⟨0, fun _ ht ↦ ht.1⟩

/-- Galois connection `R⁻¹(u) ≤ t ↔ u ≤ R(t)` for `u ∈ (0, 1)` and `t ∈ (0, 1)`
(Section 5, Eq. 570). -/
theorem revInv_le_iff (R : RevisionFun) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    revInv R u ≤ t ↔ u ≤ R t := by
  constructor
  · intro hle
    have hlim : Tendsto (fun n : ℕ ↦ R (t + (1 - t) / ((n : ℝ) + 2))) atTop (𝓝 (R t)) := by
      refine (R.rightContinuous_Ioo t ht).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n ↦ ?_))
      · have h0 : Tendsto (fun n : ℕ ↦ (1 - t) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add h0
      · simp only [mem_Ioi, lt_add_iff_pos_right]
        have : 0 < 1 - t := sub_pos.mpr ht.2
        positivity
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hpos : 0 < (1 - t) / ((n : ℝ) + 2) := by
      have : 0 < 1 - t := sub_pos.mpr ht.2
      positivity
    have hlt_s : revInv R u < t + (1 - t) / ((n : ℝ) + 2) := by linarith
    obtain ⟨s, hs_mem, hst⟩ := exists_lt_of_csInf_lt (nonempty_le_rev R hu.2.le) hlt_s
    have ht_lt1 : t + (1 - t) / ((n : ℝ) + 2) < 1 := by
      have hdiv_lt : (1 - t) / ((n : ℝ) + 2) < 1 - t := by
        rw [div_lt_iff₀ (by positivity)]
        have : 0 < 1 - t := sub_pos.mpr ht.2
        nlinarith
      linarith
    have h_next_mem : t + (1 - t) / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [ht.1], ht_lt1⟩
    rcases eq_or_lt_of_le hs_mem.1 with rfl | hs0
    · have hle0 : u ≤ R 0 := hs_mem.2
      rw [R.apply_eq_zero_of_le_zero le_rfl] at hle0
      linarith [hu.1]
    · have hs_mem_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs0, hst.trans ht_lt1⟩
      exact hs_mem.2.trans (R.monotoneOn_Ioo hs_mem_Ioo h_next_mem hst.le)
  · intro hut
    exact csInf_le (bddBelow_le_rev R u) ⟨ht.1.le, hut⟩

/-- Joint measurability of `(R, u) ↦ R⁻¹(u)` on `RevisionFun × Ioo (0 : ℝ) 1`. -/
theorem measurable_revInv :
    Measurable (fun p : RevisionFun × Ioo (0 : ℝ) 1 ↦ revInv p.1 p.2.1) := by
  refine measurable_of_Iic fun t ↦ ?_
  rcases lt_trichotomy t 0 with ht_lt | rfl | ht_gt
  · have hemp : (fun p : RevisionFun × Ioo (0 : ℝ) 1 ↦ revInv p.1 p.2.1) ⁻¹' Iic t = ∅ := by
      ext ⟨R, u⟩
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      have hnonneg : 0 ≤ revInv R u.1 := le_csInf (nonempty_le_rev R u.2.2.le) fun _ hs ↦ hs.1
      linarith
    rw [hemp]
    exact MeasurableSet.empty
  · have heq : (fun p : RevisionFun × Ioo (0 : ℝ) 1 ↦ revInv p.1 p.2.1) ⁻¹' Iic 0 =
        ⋂ n : ℕ, {p : RevisionFun × Ioo (0 : ℝ) 1 | (p.2 : ℝ) ≤ p.1 (1 / ((n : ℝ) + 2))} := by
      ext ⟨R, u⟩
      simp only [mem_preimage, mem_Iic, mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h0 n
        have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
        have hlt1 : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        exact (revInv_le_iff R u.2 ⟨hpos, hlt1⟩).mp (h0.trans hpos.le)
      · intro hall
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
        have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
        have hlt1 : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        have hle_n : revInv R u.1 ≤ 1 / ((n : ℝ) + 2) :=
          (revInv_le_iff R u.2 ⟨hpos, hlt1⟩).mpr (hall n)
        have hlt_eps : 1 / ((n : ℝ) + 2) ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
          nlinarith
        linarith
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ ?_
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hlt1 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    exact measurableSet_le (measurable_subtype_coe.comp measurable_snd)
      ((measurable_eval_revisionFun ⟨hpos, hlt1⟩).comp measurable_fst)
  · rcases lt_or_ge t 1 with ht1 | ht1
    · have heq : (fun p : RevisionFun × Ioo (0 : ℝ) 1 ↦ revInv p.1 p.2.1) ⁻¹' Iic t =
          {p : RevisionFun × Ioo (0 : ℝ) 1 | (p.2 : ℝ) ≤ p.1 t} := by
        ext ⟨R, u⟩
        simp only [mem_preimage, mem_Iic, Set.mem_ofPred_eq]
        exact revInv_le_iff R u.2 ⟨ht_gt, ht1⟩
      rw [heq]
      exact measurableSet_le (measurable_subtype_coe.comp measurable_snd)
        ((measurable_eval_revisionFun ⟨ht_gt, ht1⟩).comp measurable_fst)
    · have huniv : (fun p : RevisionFun × Ioo (0 : ℝ) 1 ↦ revInv p.1 p.2.1) ⁻¹' Iic t = univ := by
        ext ⟨R, u⟩
        simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        have hle1 : revInv R u.1 ≤ 1 :=
          csInf_le (bddBelow_le_rev R u.1)
            ⟨zero_le_one, by rw [R.apply_eq_one_of_one_le le_rfl]; exact u.2.2.le⟩
        linarith
      rw [huniv]
      exact MeasurableSet.univ

/-! ### Section 3: Probability Forecast Revisions `R(F, G)` (Definition 5.1) -/

private noncomputable def forecastRevisionRaw (F G : CdfFun) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else pitZ G (quantileLevelPt F t) (quantileWeight F t)

private lemma forecastRevisionRaw_eq_integral (F G : CdfFun) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    forecastRevisionRaw F G t =
      ∫ y, (∫ v in Ioc (0 : ℝ) 1,
        ({q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (y, v))
      ∂(phiCdf.symm G : Measure ℝ) := by
  have ht0 : ¬ t ≤ 0 := not_le.mpr ht.1
  have ht1 : ¬ 1 ≤ t := not_le.mpr ht.2
  simp only [forecastRevisionRaw, ht0, ht1, ↓reduceIte]
  exact (integral_pitZ_le_eq F G ht).symm

private lemma measurable_pitZ_section_le (F : CdfFun) (t : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦
      ({r : ℝ × ℝ | pitZ F r.1 r.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) q) := by
  refine measurable_const.indicator ?_
  have hpit : Measurable (fun q : ℝ × ℝ ↦ pitZ F q.1 q.2) :=
    measurable_pitZ.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  exact hpit measurableSet_Iic

private lemma integrableOn_pitZ_section_le (F : CdfFun) (t y : ℝ) :
    IntegrableOn (fun v : ℝ ↦
      ({r : ℝ × ℝ | pitZ F r.1 r.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (y, v))
      (Ioc (0 : ℝ) 1) := by
  have hm : Measurable (fun v : ℝ ↦
      ({r : ℝ × ℝ | pitZ F r.1 r.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (y, v)) :=
    (measurable_pitZ_section_le F t).comp (measurable_const.prodMk measurable_id)
  refine Integrable.mono'
    (integrableOn_const (by simp) :
      IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc (0 : ℝ) 1) volume)
    hm.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
  exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _

private lemma integrable_pitZ_inner (F G : CdfFun) (t : ℝ) :
    Integrable (fun y : ℝ ↦ ∫ v in Ioc (0 : ℝ) 1,
      ({q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (y, v))
      (phiCdf.symm G : Measure ℝ) := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall fun y ↦ ?_)
  · have hm : Measurable (fun q : ℝ × ℝ ↦
        ({r : ℝ × ℝ | pitZ F r.1 r.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) q) :=
      measurable_pitZ_section_le F t
    exact (StronglyMeasurable.integral_prod_right hm.stronglyMeasurable).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun v _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    have hfin : (volume.restrict (Ioc (0 : ℝ) 1)) univ ≠ ∞ := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨lt_top_iff_ne_top.mpr hfin⟩
    calc ∫ v in Ioc (0 : ℝ) 1,
          ({q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (y, v)
      _ ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) := by
          refine setIntegral_mono_on (integrableOn_pitZ_section_le F t y)
            (integrableOn_const (by simp)) measurableSet_Ioc fun v _ ↦ ?_
          exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
      _ = 1 := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal zero_le_one]

private lemma forecastRevisionRaw_mono_Ioo (F G : CdfFun) :
    MonotoneOn (forecastRevisionRaw F G) (Ioo (0 : ℝ) 1) := by
  intro s hs t ht hst
  rw [forecastRevisionRaw_eq_integral F G hs, forecastRevisionRaw_eq_integral F G ht]
  refine integral_mono (integrable_pitZ_inner F G s) (integrable_pitZ_inner F G t) fun y ↦ ?_
  refine setIntegral_mono_on (integrableOn_pitZ_section_le F s y)
    (integrableOn_pitZ_section_le F t y) measurableSet_Ioc fun v _ ↦ ?_
  by_cases hys : pitZ F y v ≤ s
  · have hmem_s : (y, v) ∈ {q : ℝ × ℝ | pitZ F q.1 q.2 ≤ s} := hys
    have hmem_t : (y, v) ∈ {q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t} := hys.trans hst
    rw [Set.indicator_of_mem hmem_s, Set.indicator_of_mem hmem_t]
  · have hmem_s : (y, v) ∉ {q : ℝ × ℝ | pitZ F q.1 q.2 ≤ s} := hys
    rw [Set.indicator_of_notMem hmem_s]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

private lemma forecastRevisionRaw_rightContinuous_Ioo (F G : CdfFun) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContinuousWithinAt (forecastRevisionRaw F G) (Ioi t) t := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  suffices hseq : ∀ u : ℕ → ℝ, (∀ n, t < u n) → Tendsto u atTop (𝓝 t) →
      Tendsto (fun n ↦ forecastRevisionRaw F G (u n)) atTop (𝓝 (forecastRevisionRaw F G t)) by
    by_contra hnot
    push Not at hnot
    have hex : ∀ n : ℕ, ∃ s ∈ Ioi t, dist s t < 1 / ((n : ℝ) + 1) ∧
        ε ≤ dist (forecastRevisionRaw F G s) (forecastRevisionRaw F G t) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨s, hs_mem, hdist, hfar⟩ := hnot (1 / ((n : ℝ) + 1)) hpos
      exact ⟨s, hs_mem, hdist, hfar⟩
    choose u hu_gt hu_dist hu_far using hex
    have hu_lim : Tendsto u atTop (𝓝 t) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hu_dist n).le) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim := hseq u hu_gt hu_lim
    obtain ⟨N, hN⟩ :=
      (tendsto_iff_dist_tendsto_zero.mp hlim |>.eventually (eventually_lt_nhds hε)).exists
    linarith [hu_far N]
  intro u hu_gt hu_lim
  have hev_Ioo : ∀ᶠ n in atTop, u n ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [hu_lim.eventually (eventually_lt_nhds ht.2)] with n hn
    exact ⟨ht.1.trans (hu_gt n), hn⟩
  have hfin : (volume.restrict (Ioc (0 : ℝ) 1)) univ ≠ ∞ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨lt_top_iff_ne_top.mpr hfin⟩
  have hlim_int : Tendsto (fun n ↦ ∫ y, (∫ v in Ioc (0 : ℝ) 1,
        ({q : ℝ × ℝ | pitZ F q.1 q.2 ≤ u n}).indicator (fun _ ↦ (1 : ℝ)) (y, v))
      ∂(phiCdf.symm G : Measure ℝ)) atTop
      (𝓝 (∫ y, (∫ v in Ioc (0 : ℝ) 1,
        ({q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (y, v))
      ∂(phiCdf.symm G : Measure ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (integrable_pitZ_inner F G (u n)).aestronglyMeasurable)
      (integrable_const (1 : ℝ)) (fun n ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ ?_)
    · rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun v _ ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
      calc ∫ v in Ioc (0 : ℝ) 1,
            ({q : ℝ × ℝ | pitZ F q.1 q.2 ≤ u n}).indicator (fun _ ↦ (1 : ℝ)) (y, v)
        _ ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) := by
            refine setIntegral_mono_on (integrableOn_pitZ_section_le F (u n) y)
              (integrableOn_const (by simp)) measurableSet_Ioc fun v _ ↦ ?_
            exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
        _ = 1 := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal zero_le_one]
    · refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (integrableOn_pitZ_section_le F (u n) y).aestronglyMeasurable)
        (integrableOn_const (by simp))
        (fun n ↦ Eventually.of_forall fun v ↦ by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
          exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _)
        (Eventually.of_forall fun v ↦ ?_)
      by_cases hle : pitZ F y v ≤ t
      · have hev_le : ∀ n, pitZ F y v ≤ u n := fun n ↦ hle.trans (hu_gt n).le
        have hconst : (fun n : ℕ ↦
            ({q : ℝ × ℝ | pitZ F q.1 q.2 ≤ u n}).indicator (fun _ ↦ (1 : ℝ)) (y, v)) =
            fun _ ↦ ({q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (y, v) := by
          ext n
          have hm1 : (y, v) ∈ {q : ℝ × ℝ | pitZ F q.1 q.2 ≤ u n} := hev_le n
          have hm2 : (y, v) ∈ {q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t} := hle
          rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
        rw [hconst]
        exact tendsto_const_nhds
      · push Not at hle
        have hev_gt : ∀ᶠ n in atTop, u n < pitZ F y v := hu_lim.eventually (eventually_lt_nhds hle)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev_gt] with n hn
        have hm1 : (y, v) ∉ {q : ℝ × ℝ | pitZ F q.1 q.2 ≤ u n} := not_le.mpr hn
        have hm2 : (y, v) ∉ {q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t} := not_le.mpr hle
        rw [Set.indicator_of_notMem hm2, Set.indicator_of_notMem hm1]
  rw [forecastRevisionRaw_eq_integral F G ht]
  refine hlim_int.congr' ?_
  filter_upwards [hev_Ioo] with n hn
  exact (forecastRevisionRaw_eq_integral F G hn).symm

/-- The probability forecast revision `R(F, G) : (0, 1) → [0, 1]` from distribution function `F`
to distribution function `G` (Section 5, Definition 5.1, Eq. 464). -/
noncomputable def forecastRevision (F G : CdfFun) : RevisionFun where
  toFun := forecastRevisionRaw F G
  monotoneOn_Ioo := forecastRevisionRaw_mono_Ioo F G
  rightContinuous_Ioo _ ht := forecastRevisionRaw_rightContinuous_Ioo F G ht
  mapsTo_Ioo t ht := by
    have ht0 : ¬ t ≤ 0 := not_le.mpr ht.1
    have ht1 : ¬ 1 ≤ t := not_le.mpr ht.2
    change forecastRevisionRaw F G t ∈ Icc (0 : ℝ) 1
    simp only [forecastRevisionRaw, ht0, ht1, ↓reduceIte]
    exact pitZ_mem_Icc G (quantileLevelPt F t) (quantileWeight_mem_Icc F ht)
  eq_zero_of_le_zero t ht := by
    simp [forecastRevisionRaw, ht]
  eq_one_of_one_le t ht := by
    have ht0 : ¬ t ≤ 0 := by linarith
    simp [forecastRevisionRaw, ht0, ht]

/-- Integral representation of `R(F, G)(t)` for `t ∈ (0, 1)` (Definition 5.1, Eq. 464). -/
theorem forecastRevision_apply_Ioo (F G : CdfFun) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    forecastRevision F G t =
      ∫ y, (∫ v in Ioc (0 : ℝ) 1,
        ({q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (y, v))
      ∂(phiCdf.symm G : Measure ℝ) :=
  forecastRevisionRaw_eq_integral F G ht

/-- Closed-form PIT evaluation `R(F, G)(t) = Z(G, y_t, v_t)` for `t ∈ (0, 1)`
(Section 5, line 467). -/
theorem forecastRevision_eq_pitZ (F G : CdfFun) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    forecastRevision F G t = pitZ G (quantileLevelPt F t) (quantileWeight F t) := by
  rw [forecastRevision_apply_Ioo F G ht, integral_pitZ_le_eq F G ht]

/-- Continuous strictly-increasing specialization `R(F, G)(t) = G(F⁻¹(t))` (Section 5, line 467). -/
theorem forecastRevision_of_strictMono_continuous {F G : CdfFun} (hsm : StrictMono F)
    (hcF : Continuous F) (hcG : Continuous G) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    forecastRevision F G t = G (quantileCdf F t) := by
  have hF_eq : F (quantileLevelPt F t) = t := by
    apply le_antisymm _ (le_apply_quantileLevelPt F ht)
    have hlim : Tendsto (fun n : ℕ ↦ F (quantileLevelPt F t - 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (F (quantileLevelPt F t))) := by
      refine (hcF.continuousAt).tendsto.comp ?_
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub h0
    refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ apply_le_of_lt_quantileLevelPt ht.1 ?_)
    simp only [sub_lt_self_iff]
    positivity
  have hq_eq : quantileLevelPt F t = quantileCdf F t := by
    apply hsm.injective
    rw [hF_eq, apply_quantileCdf_eq_of_strictMono_continuous hsm hcF ht]
  rw [forecastRevision_eq_pitZ F G ht, hq_eq, pitZ_eq_of_continuousAt hcG.continuousAt]

/-- Dirac specialization of `R(F, φ(δ_y))(t)` for `t ∈ (0, 1)` (Section 5, Eq. 469–474). -/
theorem forecastRevision_dirac (F : CdfFun) (y : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    forecastRevision F (phiCdf (Measure.dirac y).toProbabilityMeasure) t =
      if t < leftLimCdf F y then 0
      else if t < F y then (t - leftLimCdf F y) / (F y - leftLimCdf F y)
      else 1 := by
  rw [forecastRevision_apply_Ioo F _ ht]
  have hdirac : (phiCdf.symm (phiCdf (Measure.dirac y).toProbabilityMeasure) : Measure ℝ) =
      Measure.dirac y := by
    rw [phiCdf.symm_apply_apply, Measure.coe_toProbabilityMeasure]
  rw [hdirac, integral_dirac]
  set a := leftLimCdf F y
  set b := F y
  have hab : a ≤ b := leftLimCdf_le F y
  by_cases hta : t < a
  · have h_ind : EqOn (fun v : ℝ ↦
        ({q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (y, v))
        (fun _ ↦ (0 : ℝ)) (Ioc 0 1) := by
      intro v hv
      have hnot : (y, v) ∉ {q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t} := by
        rw [Set.mem_ofPred_eq, pitZ_apply]
        have hge : a ≤ (1 - v) * a + v * b := by nlinarith [hv.1, hv.2]
        linarith
      exact Set.indicator_of_notMem hnot (fun _ ↦ (1 : ℝ))
    rw [setIntegral_congr_fun measurableSet_Ioc h_ind, integral_zero,
      ite_eq_left_iff.mpr fun hnot ↦ absurd hta hnot]
  push Not at hta
  by_cases htb : t < b
  · have hlt_ab : a < b := lt_of_le_of_lt hta htb
    have hden_pos : 0 < b - a := sub_pos.mpr hlt_ab
    set r := (t - a) / (b - a)
    have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hta) hden_pos.le
    have hr1 : r ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    have h_ind : EqOn (fun v : ℝ ↦
        ({q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (y, v))
        ((Iic r).indicator (fun _ ↦ (1 : ℝ))) (Ioc 0 1) := by
      intro v hv
      by_cases hvr : v ≤ r
      · have hmem : (y, v) ∈ {q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t} := by
          rw [Set.mem_ofPred_eq, pitZ_apply]
          have hmul : v * (b - a) ≤ t - a := (le_div_iff₀ hden_pos).mp hvr
          linarith
        exact (Set.indicator_of_mem hmem (fun _ ↦ (1 : ℝ))).trans
          (Set.indicator_of_mem hvr (fun _ ↦ (1 : ℝ))).symm
      · have hmem : (y, v) ∉ {q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t} := by
          rw [Set.mem_ofPred_eq, pitZ_apply]
          have hmul : t - a < v * (b - a) := (div_lt_iff₀ hden_pos).mp (lt_of_not_ge hvr)
          linarith
        exact (Set.indicator_of_notMem hmem (fun _ ↦ (1 : ℝ))).trans
          (Set.indicator_of_notMem hvr (fun _ ↦ (1 : ℝ))).symm
    rw [setIntegral_congr_fun measurableSet_Ioc h_ind,
      integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hinter : Iic r ∩ Ioc (0 : ℝ) 1 = Ioc 0 r := by
      ext v
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hr1⟩⟩
    rw [hinter, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hr0, ite_eq_right_iff.mpr fun hlt ↦ absurd hta (not_le.mpr hlt),
      ite_eq_left_iff.mpr fun hnot ↦ absurd htb hnot]
  · push Not at htb
    have h_ind : EqOn (fun v : ℝ ↦
        ({q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (y, v))
        (fun _ ↦ (1 : ℝ)) (Ioc 0 1) := by
      intro v hv
      have hmem : (y, v) ∈ {q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t} := by
        rw [Set.mem_ofPred_eq, pitZ_apply]
        have hle : (1 - v) * a + v * b ≤ b := by nlinarith [hv.1, hv.2]
        linarith
      exact Set.indicator_of_mem hmem (fun _ ↦ (1 : ℝ))
    rw [setIntegral_congr_fun measurableSet_Ioc h_ind, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one,
      ite_eq_right_iff.mpr fun hlt ↦ absurd hta (not_le.mpr hlt),
      ite_eq_right_iff.mpr fun hlt ↦ absurd htb (not_le.mpr hlt)]

/-- Identity characterization `R(F, G) = I ↔ F = G` (Section 5, line 488). -/
theorem forecastRevision_eq_id_iff (F G : CdfFun) :
    forecastRevision F G = revId ↔ F = G := by
  constructor
  · intro h
    rw [cdfFun_eq_iff_integral_pitZ_le]
    intro t ht
    rw [← forecastRevision_apply_Ioo F G ht, h, revId_apply_of_mem_Ioo ht]
  · rintro rfl
    refine RevisionFun.ext_Ioo fun t ht ↦ ?_
    rw [forecastRevision_eq_pitZ F F ht, pitZ_quantileLevelPt_quantileWeight F ht,
      revId_apply_of_mem_Ioo ht]

/-- Joint measurability of `(F, G) ↦ R(F, G)` on `CdfFun × CdfFun` (Section 5, line 490). -/
theorem measurable_forecastRevision :
    Measurable (fun p : CdfFun × CdfFun ↦ forecastRevision p.1 p.2) := by
  refine measurable_to_revisionFun fun t ht ↦ ?_
  have h_eq : (fun p : CdfFun × CdfFun ↦ forecastRevision p.1 p.2 t) =
      fun p : CdfFun × CdfFun ↦
        (∫⁻ q : ℝ × ℝ,
          ({r : (CdfFun × ℝ) × ℝ | pitZ r.1.1 r.1.2 r.2 ≤ t}).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, q.1), q.2)
          ∂((phiCdf.symm p.2 : Measure ℝ).prod (volume.restrict (Ioc (0 : ℝ) 1)))).toReal := by
    ext ⟨F, G⟩
    rw [forecastRevision_apply_Ioo F G ht]
    have hfin : (volume.restrict (Ioc (0 : ℝ) 1)) univ ≠ ∞ := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨lt_top_iff_ne_top.mpr hfin⟩
    have h_fub :
        ∫ y, (∫ v in Ioc (0 : ℝ) 1,
          ({q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (y, v))
        ∂(phiCdf.symm G : Measure ℝ) =
        ∫ q : ℝ × ℝ,
          ({q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) q
        ∂((phiCdf.symm G : Measure ℝ).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      have hm : Measurable (fun q : ℝ × ℝ ↦
          ({q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) q) :=
        measurable_pitZ_section_le F t
      have hint : Integrable (fun q : ℝ × ℝ ↦
          ({q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) q)
          ((phiCdf.symm G : Measure ℝ).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
        refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
          (Eventually.of_forall fun q ↦ ?_)
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
        exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
      exact (integral_prod _ hint).symm
    rw [h_fub]
    have hnonneg : ∀ q : ℝ × ℝ,
        0 ≤ ({q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) q :=
      fun q ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) q
    have h_ofReal : (fun q : ℝ × ℝ ↦
        ENNReal.ofReal (({q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) q)) =
        fun q : ℝ × ℝ ↦
          ({r : (CdfFun × ℝ) × ℝ | pitZ r.1.1 r.1.2 r.2 ≤ t}).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) ((F, q.1), q.2) := by
      ext q
      by_cases hq : pitZ F q.1 q.2 ≤ t
      · have hm1 : q ∈ {q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t} := hq
        have hm2 : ((F, q.1), q.2) ∈ {r : (CdfFun × ℝ) × ℝ | pitZ r.1.1 r.1.2 r.2 ≤ t} := hq
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, ENNReal.ofReal_one]
      · have hm1 : q ∉ {q : ℝ × ℝ | pitZ F q.1 q.2 ≤ t} := hq
        have hm2 : ((F, q.1), q.2) ∉ {r : (CdfFun × ℝ) × ℝ | pitZ r.1.1 r.1.2 r.2 ≤ t} := hq
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2, ENNReal.ofReal_zero]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg)
      (measurable_pitZ_section_le F t).aestronglyMeasurable, h_ofReal]
  rw [h_eq]
  have hprob : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  let κ : ProbabilityTheory.Kernel (CdfFun × CdfFun) (ℝ × ℝ) :=
    { toFun := fun p ↦ (phiCdf.symm p.2 : Measure ℝ).prod (volume.restrict (Ioc (0 : ℝ) 1))
      measurable' := by
        have h_pair : Measurable (fun p : CdfFun × CdfFun ↦
            (phiCdf.symm p.2,
              (⟨volume.restrict (Ioc (0 : ℝ) 1), hprob⟩ : ProbabilityMeasure ℝ))) :=
          Measurable.prodMk (phiCdf.symm.measurable.comp measurable_snd) measurable_const
        exact ProbabilityMeasure.measurable_fun_prod.comp h_pair }
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun p ↦ ⟨by
    change ((phiCdf.symm p.2 : Measure ℝ).prod (volume.restrict (Ioc (0 : ℝ) 1))) univ = 1
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ, hprob.measure_univ, one_mul]⟩⟩
  have h_s : MeasurableSet {r : (CdfFun × ℝ) × ℝ | pitZ r.1.1 r.1.2 r.2 ≤ t} :=
    measurable_pitZ measurableSet_Iic
  have h_f : Measurable (fun pq : (CdfFun × CdfFun) × (ℝ × ℝ) ↦
      ({r : (CdfFun × ℝ) × ℝ | pitZ r.1.1 r.1.2 r.2 ≤ t}).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ((pq.1.1, pq.2.1), pq.2.2)) := by
    refine (measurable_const.indicator h_s).comp ?_
    exact ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  exact ENNReal.measurable_toReal.comp
    (Measurable.lintegral_kernel_prod_right (κ := κ) h_f)

end Papers.arxiv_2606_31621
