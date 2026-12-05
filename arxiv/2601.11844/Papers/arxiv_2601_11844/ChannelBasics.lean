module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11844.ChannelCutSet

import Mathlib.Data.Fintype.BigOperators

/-!
# Basic Properties of Cooperative, Non-Cooperative, and NDT Operational Regions

Establishes foundational operational relations for the $\mathsf{r}$-fold cooperative and
non-cooperative sub-IVA wireless channels and Wireless MapReduce NDT tradeoffs:

- Embedding of `NonCoopSubIvaCode` into `CoopBlockCode` with exact power, error-probability, and
  sum-rate preservation, yielding `BddAbove` for `achievableNonCoopRates` and
  `nonCoopSDoF K r μ ≤ sdof K r μ`.
- Zero-rate achievability for all `0 ≤ P` and unconditional nonnegativity `0 ≤ sdof K r μ` and
  `0 ≤ nonCoopSDoF K r μ`.
- Boundary characterization at `r = K`: `sdof K K μ = 0`, `nonCoopSDoF K K μ = 0`,
  `combinatorialNDT K K μ = 0`, and `optimalNDT K (K : ℝ) μ = 0`.
- Optimal-vs-combinatorial NDT inequality `optimalNDT K (r : ℝ) μ ≤ combinatorialNDT K r μ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-! ### 1. Finite Singleton Measure Helpers -/

private lemma measure_eq_of_singleton_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ₁ μ₂ : Measure α}
    (hsing : ∀ x : α, μ₁ {x} = μ₂ {x}) : μ₁ = μ₂ := by
  ext s _
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ hsing x

private lemma subIvaMsgMeasure_singleton {K r : ℕ} (L : SubIvaIdx K r → ℕ)
    (hL : ∀ a, 1 ≤ L a) (sub : ∀ a : SubIvaIdx K r, Fin (L a)) :
    subIvaMsgMeasure L hL {sub} = ∏ a : SubIvaIdx K r, (L a : ℝ≥0∞)⁻¹ := by
  rw [subIvaMsgMeasure_def]
  have hsing : ({sub} : Set (∀ a : SubIvaIdx K r, Fin (L a))) =
      Set.univ.pi fun a ↦ ({sub a} : Set (Fin (L a))) := by
    ext x
    simp [Set.mem_pi, funext_iff]
  rw [hsing, Measure.pi_pi]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  let _ : Nonempty (Fin (L a)) := ⟨⟨0, hL a⟩⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, Fintype.card_fin]

private lemma coopMsgMeasure_singleton {K r : ℕ} (L : CoopMsgIdx K r → ℕ)
    (hL : ∀ m, 1 ≤ L m) (msg : ∀ m : CoopMsgIdx K r, Fin (L m)) :
    coopMsgMeasure L hL {msg} = ∏ m : CoopMsgIdx K r, (L m : ℝ≥0∞)⁻¹ := by
  rw [coopMsgMeasure_def]
  have hsing : ({msg} : Set (∀ m : CoopMsgIdx K r, Fin (L m))) =
      Set.univ.pi fun m ↦ ({msg m} : Set (Fin (L m))) := by
    ext x
    simp [Set.mem_pi, funext_iff]
  rw [hsing, Measure.pi_pi]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  let _ : Nonempty (Fin (L m)) := ⟨⟨0, hL m⟩⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, Fintype.card_fin]

/-! ### 2. Embedding `NonCoopSubIvaCode` into `CoopBlockCode` and `nonCoopSDoF ≤ sdof` -/

/-- Bundled cooperative message alphabet size $L_{k, \mathcal{T}} = \prod_{t \in \mathcal{T}}
L^k_{t, \mathcal{T}}$ obtained by aggregating all sub-IVAs sharing `(k, T)`. -/
def bundledMsgCard {K r : ℕ} (L : SubIvaIdx K r → ℕ) (m : CoopMsgIdx K r) : ℕ :=
  ∏ t : {x : Fin K // x ∈ m.1.2}, L ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩

lemma bundledMsgCard_def {K r : ℕ} (L : SubIvaIdx K r → ℕ) (m : CoopMsgIdx K r) :
    bundledMsgCard L m =
      ∏ t : {x : Fin K // x ∈ m.1.2}, L ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩ := by
  rfl

lemma one_le_bundledMsgCard {K r : ℕ} {L : SubIvaIdx K r → ℕ} (hL : ∀ a, 1 ≤ L a)
    (m : CoopMsgIdx K r) : 1 ≤ bundledMsgCard L m := by
  rw [bundledMsgCard_def]
  exact Finset.prod_pos fun t _ ↦ Nat.succ_le_iff.mp (hL _)

private def bundledMsgEquiv {K r : ℕ} (L : SubIvaIdx K r → ℕ) (m : CoopMsgIdx K r) :
    Fin (bundledMsgCard L m) ≃
      ∀ t : {x : Fin K // x ∈ m.1.2}, Fin (L ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩) :=
  (Fintype.equivFinOfCardEq (by simp [bundledMsgCard_def, Fintype.card_pi])).symm

private def subIvaSigmaEquiv (K r : ℕ) :
    SubIvaIdx K r ≃ Σ m : CoopMsgIdx K r, {x : Fin K // x ∈ m.1.2} where
  toFun a := ⟨⟨(a.1.1, a.1.2.2), a.2.1, a.2.2.2⟩, ⟨a.1.2.1, a.2.2.1⟩⟩
  invFun p := ⟨(p.1.1.1, p.2.1, p.1.1.2), p.1.2.1, p.2.2, p.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def msgSpaceEquiv {K r : ℕ} (L : SubIvaIdx K r → ℕ) :
    (∀ m : CoopMsgIdx K r, Fin (bundledMsgCard L m)) ≃
      (∀ a : SubIvaIdx K r, Fin (L a)) where
  toFun msg a :=
    (bundledMsgEquiv L ⟨(a.1.1, a.1.2.2), a.2.1, a.2.2.2⟩
      (msg ⟨(a.1.1, a.1.2.2), a.2.1, a.2.2.2⟩)) ⟨a.1.2.1, a.2.2.1⟩
  invFun sub m :=
    (bundledMsgEquiv L m).symm fun t ↦ sub ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩
  left_inv msg := funext fun m ↦ (bundledMsgEquiv L m).symm_apply_apply (msg m)
  right_inv sub := funext fun a ↦
    congrArg (fun f ↦ f ⟨a.1.2.1, a.2.2.1⟩)
      ((bundledMsgEquiv L ⟨(a.1.1, a.1.2.2), a.2.1, a.2.2.2⟩).apply_symm_apply
        (fun t ↦ sub ⟨(a.1.1, t.1, a.1.2.2), a.2.1, t.2, a.2.2.2⟩))

private lemma coopMsgMeasure_map_msgSpaceEquiv {K r : ℕ} (L : SubIvaIdx K r → ℕ)
    (hL : ∀ a, 1 ≤ L a) :
    (coopMsgMeasure (bundledMsgCard L) (one_le_bundledMsgCard hL)).map (msgSpaceEquiv L) =
      subIvaMsgMeasure L hL := by
  refine measure_eq_of_singleton_eq fun sub ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton sub)]
  have hpre :
      (msgSpaceEquiv L) ⁻¹' ({sub} : Set (∀ a : SubIvaIdx K r, Fin (L a))) =
        {(msgSpaceEquiv L).symm sub} := by
    ext msg
    simp [Equiv.eq_symm_apply]
  rw [hpre, coopMsgMeasure_singleton, subIvaMsgMeasure_singleton]
  have hprod_m :
      (∏ m : CoopMsgIdx K r, (bundledMsgCard L m : ℝ≥0∞)⁻¹) =
        ∏ m : CoopMsgIdx K r, ∏ t : {x : Fin K // x ∈ m.1.2},
          (L ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩ : ℝ≥0∞)⁻¹ := by
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [bundledMsgCard_def, Nat.cast_prod,
      ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _)]
  rw [hprod_m]
  symm
  rw [← (subIvaSigmaEquiv K r).symm.prod_comp (fun a ↦ (L a : ℝ≥0∞)⁻¹), Fintype.prod_sigma]
  rfl

private lemma coopSampleMeasure_map_msgSpaceEquiv {K r n : ℕ} (L : SubIvaIdx K r → ℕ)
    (hL : ∀ a, 1 ≤ L a) (μ : Measure ℝ) :
    (coopSampleMeasure n (bundledMsgCard L) (one_le_bundledMsgCard hL) μ).map
        (Prod.map (msgSpaceEquiv L) id) =
      nonCoopSampleMeasure n L hL μ := by
  rw [coopSampleMeasure_def, nonCoopSampleMeasure_def]
  by_cases hν : SFinite ((channelFadingMeasure K n μ).prod (channelNoiseMeasure K n))
  · rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id,
      coopMsgMeasure_map_msgSpaceEquiv L hL, Measure.map_id]
  · rw [Measure.prod_eq_zero_of_not_sfinite hν, Measure.prod_eq_zero_of_not_sfinite hν,
      Measure.map_zero]

/-- Canonical embedding of a `NonCoopSubIvaCode` into a `CoopBlockCode` by bundling sub-IVAs
sharing `(q, T)` into a single cooperative message. -/
def NonCoopSubIvaCode.toCoopBlockCode {K r n : ℕ} {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) :
    CoopBlockCode K r n (bundledMsgCard L) where
  enc t loc H :=
    code.enc t
      (fun a ↦
        let m : CoopMsgIdx K r := ⟨(a.1.1.1, a.1.1.2.2), a.1.2.1, a.1.2.2.2⟩
        let S : Finset (Fin K) := m.1.2
        have ht : t ∈ S :=
          (fun x (hx : x = t) (hmem : x ∈ S) ↦ hx ▸ hmem) a.1.1.2.1 a.2 a.1.2.2.1
        bundledMsgEquiv L m (loc ⟨m, ht⟩) ⟨a.1.1.2.1, a.1.2.2.1⟩)
      H
  measurable_enc t _ := code.measurable_enc t _
  dec m loc Y H :=
    (bundledMsgEquiv L m).symm fun t ↦
      code.dec ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩
        (fun a' ↦
          let m' : CoopMsgIdx K r := ⟨(a'.1.1.1, a'.1.1.2.2), a'.1.2.1, a'.1.2.2.2⟩
          bundledMsgEquiv L m' (loc ⟨m', a'.2⟩) ⟨a'.1.1.2.1, a'.1.2.2.1⟩)
        Y H
  measurable_dec m loc := by
    have hm :
        Function.uncurry
            (fun Y H ↦
              (bundledMsgEquiv L m).symm fun t ↦
                code.dec ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩
                  (fun a' ↦
                    let m' : CoopMsgIdx K r := ⟨(a'.1.1.1, a'.1.1.2.2), a'.1.2.1, a'.1.2.2.2⟩
                    bundledMsgEquiv L m' (loc ⟨m', a'.2⟩) ⟨a'.1.1.2.1, a'.1.2.2.1⟩)
                  Y H) =
          (bundledMsgEquiv L m).symm ∘
            (fun (p : (Fin n → ℂ) × ChannelRealization K n)
                 (t : {x : Fin K // x ∈ m.1.2}) ↦
              code.dec ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩
                (fun a' ↦
                  let m' : CoopMsgIdx K r := ⟨(a'.1.1.1, a'.1.1.2.2), a'.1.2.1, a'.1.2.2.2⟩
                  bundledMsgEquiv L m' (loc ⟨m', a'.2⟩) ⟨a'.1.1.2.1, a'.1.2.2.1⟩)
                p.1 p.2) := rfl
    rw [hm]
    refine Measurable.of_discrete.comp ?_
    exact Measurable.of_eval fun t ↦ code.measurable_dec _ _

private lemma NonCoopSubIvaCode.toCoopBlockCode_txSignal {K r n : ℕ} {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L)
    (ω : (∀ m : CoopMsgIdx K r, Fin (bundledMsgCard L m)) ×
      ChannelRealization K n × (Fin n → Fin K → ℂ))
    (u : Fin K) :
    code.toCoopBlockCode.txSignal ω u = code.txSignal (Prod.map (msgSpaceEquiv L) id ω) u := by
  rw [CoopBlockCode.txSignal_apply, NonCoopSubIvaCode.txSignal_apply]
  rfl

private lemma NonCoopSubIvaCode.toCoopBlockCode_rxSignal {K r n : ℕ} {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L)
    (ω : (∀ m : CoopMsgIdx K r, Fin (bundledMsgCard L m)) ×
      ChannelRealization K n × (Fin n → Fin K → ℂ))
    (k : Fin K) :
    code.toCoopBlockCode.rxSignal ω k = code.rxSignal (Prod.map (msgSpaceEquiv L) id ω) k := by
  have htx :
      code.toCoopBlockCode.txSignal ω = code.txSignal (Prod.map (msgSpaceEquiv L) id ω) :=
    funext fun u ↦ code.toCoopBlockCode_txSignal ω u
  rw [CoopBlockCode.rxSignal_apply, NonCoopSubIvaCode.rxSignal_apply, htx]
  rfl

lemma NonCoopSubIvaCode.toCoopBlockCode_satisfiesPower_iff {K r n : ℕ} {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (hL : ∀ a, 1 ≤ L a) (μ : Measure ℝ) (P : ℝ) :
    code.toCoopBlockCode.SatisfiesPower (one_le_bundledMsgCard hL) μ P ↔
      code.SatisfiesPower hL μ P := by
  rw [CoopBlockCode.satisfiesPower_iff, NonCoopSubIvaCode.satisfiesPower_iff]
  let e : ((∀ m : CoopMsgIdx K r, Fin (bundledMsgCard L m)) ×
        ChannelRealization K n × (Fin n → Fin K → ℂ)) ≃ᵐ
      ((∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n × (Fin n → Fin K → ℂ)) :=
    { toEquiv := (msgSpaceEquiv L).prodCongr (Equiv.refl _)
      measurable_toFun := Measurable.of_discrete.prodMap measurable_id
      measurable_invFun := Measurable.of_discrete.prodMap measurable_id }
  have he_map :
      (coopSampleMeasure n (bundledMsgCard L) (one_le_bundledMsgCard hL) μ).map e =
        nonCoopSampleMeasure n L hL μ :=
    coopSampleMeasure_map_msgSpaceEquiv L hL μ
  have hint_eq : ∀ u t,
      Integrable (fun ω ↦ ‖code.toCoopBlockCode.txSignal ω u t‖ ^ 2)
          (coopSampleMeasure n (bundledMsgCard L) (one_le_bundledMsgCard hL) μ) ↔
        Integrable (fun ω' ↦ ‖code.txSignal ω' u t‖ ^ 2) (nonCoopSampleMeasure n L hL μ) := by
    intro u t
    rw [← he_map]
    have hfun : (fun ω ↦ ‖code.toCoopBlockCode.txSignal ω u t‖ ^ 2) =
        (fun ω' ↦ ‖code.txSignal ω' u t‖ ^ 2) ∘ e := by
      ext ω
      exact congrArg (fun z : Fin n → ℂ ↦ ‖z t‖ ^ 2) (code.toCoopBlockCode_txSignal ω u)
    rw [hfun]
    exact (e.measurableEmbedding.integrable_map_iff).symm
  have hsum_eq : ∀ u,
      (∑ t : Fin n,
          ∫ ω, ‖code.toCoopBlockCode.txSignal ω u t‖ ^ 2
            ∂coopSampleMeasure n (bundledMsgCard L) (one_le_bundledMsgCard hL) μ) =
        ∑ t : Fin n,
          ∫ ω', ‖code.txSignal ω' u t‖ ^ 2 ∂nonCoopSampleMeasure n L hL μ := by
    intro u
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← he_map, e.measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact congrArg (fun z : Fin n → ℂ ↦ ‖z t‖ ^ 2) (code.toCoopBlockCode_txSignal ω u)
  simp_rw [hint_eq, hsum_eq]

lemma NonCoopSubIvaCode.toCoopBlockCode_errorProb {K r n : ℕ} {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (hL : ∀ a, 1 ≤ L a) (μ : Measure ℝ) :
    code.toCoopBlockCode.errorProb (one_le_bundledMsgCard hL) μ = code.errorProb hL μ := by
  rw [CoopBlockCode.errorProb_def, NonCoopSubIvaCode.errorProb_def,
    ← coopSampleMeasure_map_msgSpaceEquiv L hL μ]
  let f : ((∀ m : CoopMsgIdx K r, Fin (bundledMsgCard L m)) ×
      ChannelRealization K n × (Fin n → Fin K → ℂ)) →
      ((∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n × (Fin n → Fin K → ℂ)) :=
    Prod.map (msgSpaceEquiv L) id
  have hf_meas : Measurable f := Measurable.of_discrete.prodMap measurable_id
  have hset_meas :
      MeasurableSet
        {ω' : (∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n × (Fin n → Fin K → ℂ) |
          ∃ a : SubIvaIdx K r,
            code.dec a (fun a' ↦ ω'.1 a'.1) (code.rxSignal ω' a.1.1) ω'.2.1 ≠ ω'.1 a} := by
    have hset_eq :
        {ω' : (∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n × (Fin n → Fin K → ℂ) |
          ∃ a : SubIvaIdx K r,
            code.dec a (fun a' ↦ ω'.1 a'.1) (code.rxSignal ω' a.1.1) ω'.2.1 ≠ ω'.1 a} =
          ⋃ msg : (∀ a : SubIvaIdx K r, Fin (L a)), ⋃ a : SubIvaIdx K r,
            ({msg} : Set _) ×ˢ
              {p : ChannelRealization K n × (Fin n → Fin K → ℂ) |
                code.dec a (fun a' ↦ msg a'.1) (code.rxSignal (msg, p) a.1.1) p.1 ≠ msg a} := by
      ext ⟨msg0, p0⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨msg0, a, rfl, ha⟩
      · rintro ⟨msg, a, rfl, ha⟩
        exact ⟨a, ha⟩
    rw [hset_eq]
    refine MeasurableSet.iUnion fun msg ↦ MeasurableSet.iUnion fun a ↦ ?_
    refine (measurableSet_singleton msg).prod ?_
    have hrx : Measurable (fun p : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
        code.rxSignal (msg, p) a.1.1) := by
      have hsum :
          (fun p : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
              code.rxSignal (msg, p) a.1.1) =
            fun p s ↦
              (∑ k' : {k' : Fin K // k' ≠ a.1.1},
                p.1 s ⟨(a.1.1, k'.1), k'.2.symm⟩ *
                  code.enc k'.1 (fun a' ↦ msg a'.1) p.1 s) + p.2 s a.1.1 := by
        ext p s
        simp [NonCoopSubIvaCode.rxSignal_apply, channelOutput_apply,
          NonCoopSubIvaCode.txSignal_apply]
      rw [hsum]
      refine Measurable.add (Measurable.of_eval fun s ↦ Finset.measurable_sum _ fun k' _ ↦
        Measurable.mul ?_ ?_) (by fun_prop)
      · fun_prop
      · exact ((measurable_pi_apply s).comp (code.measurable_enc k'.1 _)).comp measurable_fst
    have hdec_m : Measurable (fun p : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
        code.dec a (fun a' ↦ msg a'.1) (code.rxSignal (msg, p) a.1.1) p.1) :=
      (code.measurable_dec a _).comp (hrx.prodMk measurable_fst)
    exact hdec_m (measurableSet_singleton (msg a)).compl
  rw [Measure.real, Measure.real, Measure.map_apply hf_meas hset_meas]
  congr 2
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, f]
  constructor
  · rintro ⟨m, hm⟩
    by_contra hnot
    push Not at hnot
    apply hm
    have hrx_m :
        code.toCoopBlockCode.rxSignal ω m.1.1 = code.rxSignal (f ω) m.1.1 :=
      code.toCoopBlockCode_rxSignal ω m.1.1
    rw [hrx_m]
    apply (bundledMsgEquiv L m).injective
    simp only [NonCoopSubIvaCode.toCoopBlockCode, Equiv.apply_symm_apply]
    funext t
    let a : SubIvaIdx K r := ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩
    exact hnot a
  · rintro ⟨a, ha⟩
    let m : CoopMsgIdx K r := ⟨(a.1.1, a.1.2.2), a.2.1, a.2.2.2⟩
    refine ⟨m, ?_⟩
    intro heq
    apply ha
    have hrx_m :
        code.toCoopBlockCode.rxSignal ω m.1.1 = code.rxSignal (f ω) m.1.1 :=
      code.toCoopBlockCode_rxSignal ω m.1.1
    rw [hrx_m] at heq
    have hcon := congrArg (fun x ↦ (bundledMsgEquiv L m x) ⟨a.1.2.1, a.2.2.1⟩) heq
    dsimp only [NonCoopSubIvaCode.toCoopBlockCode] at hcon
    rw [Equiv.apply_symm_apply] at hcon
    exact hcon

/-- Any achievable non-cooperative sub-IVA rate tuple induces an achievable cooperative rate tuple
with identical sum-rate via sub-IVA bundling. -/
theorem isAchievableCoopRateTuple_of_nonCoop {K r : ℕ} {μ : Measure ℝ} {P : ℝ}
    {R : SubIvaIdx K r → ℝ} (hR : IsAchievableNonCoopRateTuple K r μ P R) :
    ∃ R' : CoopMsgIdx K r → ℝ,
      IsAchievableCoopRateTuple K r μ P R' ∧
        ∑ m : CoopMsgIdx K r, R' m = ∑ a : SubIvaIdx K r, R a := by
  rcases (isAchievableNonCoopRateTuple_iff.mp hR) with
    ⟨hRnn, n, L, hL, code, hn_top, hn1, hPow, hlim, herr⟩
  let R' : CoopMsgIdx K r → ℝ := fun m ↦
    ∑ t : {x : Fin K // x ∈ m.1.2}, R ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩
  refine ⟨R', isAchievableCoopRateTuple_iff.mpr ⟨?_, n, fun l ↦ bundledMsgCard (L l),
    fun l ↦ one_le_bundledMsgCard (hL l), fun l ↦ (code l).toCoopBlockCode, hn_top, hn1,
    ?_, ?_, ?_⟩, ?_⟩
  · exact fun m ↦ Finset.sum_nonneg fun t _ ↦ hRnn _
  · exact fun l ↦ ((code l).toCoopBlockCode_satisfiesPower_iff (hL l) μ P).mpr (hPow l)
  · intro m
    by_contra hlt
    push Not at hlt
    set L_inf : EReal :=
      Filter.liminf (fun l ↦ ((Real.logb 2 (bundledMsgCard (L l) m) / (n l : ℝ) : ℝ) : EReal))
        Filter.atTop
    have hr0_ex : ∃ r0 : ℝ, L_inf < (r0 : EReal) ∧ r0 < R' m := by
      cases hL_eq : L_inf with
      | bot => exact ⟨R' m - 1, EReal.bot_lt_coe _, by linarith⟩
      | top => rw [hL_eq] at hlt; exact False.elim (hlt.not_ge le_top)
      | coe y =>
        have hy : y < R' m := by
          rw [hL_eq] at hlt
          exact EReal.coe_lt_coe_iff.mp hlt
        exact ⟨(y + R' m) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
    obtain ⟨r0, hr0_gt, hr0_lt⟩ := hr0_ex
    let kCard : ℝ := Fintype.card {x : Fin K // x ∈ m.1.2}
    let η : ℝ := (R' m - r0) / (kCard + 1)
    have hη : 0 < η := by positivity
    have hcoord : ∀ t : {x : Fin K // x ∈ m.1.2},
        ∀ᶠ l in Filter.atTop,
          R ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩ - η <
            Real.logb 2 (L l ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩) / (n l : ℝ) := by
      intro t
      have hlt_t :
          ((R ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩ - η : ℝ) : EReal) <
            Filter.liminf (fun l ↦
              ((Real.logb 2 (L l ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩) /
                (n l : ℝ) : ℝ) : EReal)) Filter.atTop :=
        (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le (hlim _)
      filter_upwards [Filter.eventually_lt_of_lt_liminf hlt_t] with l hl
      exact EReal.coe_lt_coe_iff.mp hl
    have hall :
        ∀ᶠ l in Filter.atTop,
          ∀ t ∈ (Finset.univ : Finset {x : Fin K // x ∈ m.1.2}),
            R ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩ - η <
              Real.logb 2 (L l ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩) / (n l : ℝ) :=
      (Filter.eventually_all_finset (Finset.univ : Finset {x : Fin K // x ∈ m.1.2})).mpr
        fun t _ ↦ hcoord t
    have hev :
        ∀ᶠ l in Filter.atTop,
          (r0 : EReal) ≤
            ((Real.logb 2 (bundledMsgCard (L l) m) / (n l : ℝ) : ℝ) : EReal) := by
      filter_upwards [hall] with l hl
      rw [EReal.coe_le_coe_iff]
      have hsum_log :
          Real.logb 2 (bundledMsgCard (L l) m) / (n l : ℝ) =
            ∑ t : {x : Fin K // x ∈ m.1.2},
              Real.logb 2 (L l ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩) / (n l : ℝ) := by
        simp only [Real.logb, bundledMsgCard_def, Nat.cast_prod]
        rw [Real.log_prod, Finset.sum_div, Finset.sum_div]
        intro t _
        exact (Nat.cast_pos.mpr (hL l _)).ne'
      rw [hsum_log]
      have hlow :
          ∑ t : {x : Fin K // x ∈ m.1.2},
              (R ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩ - η) ≤
            ∑ t : {x : Fin K // x ∈ m.1.2},
              Real.logb 2 (L l ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩) / (n l : ℝ) :=
        Finset.sum_le_sum fun t ht ↦ (hl t ht).le
      have hsub :
          ∑ t : {x : Fin K // x ∈ m.1.2},
              (R ⟨(m.1.1, t.1, m.1.2), m.2.1, t.2, m.2.2⟩ - η) =
            R' m - kCard * η := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hk_eta : kCard * η ≤ R' m - r0 := by
        dsimp [η]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [show (0 : ℝ) ≤ kCard from Nat.cast_nonneg _]
      linarith
    have hle_inf : (r0 : EReal) ≤ L_inf := Filter.le_liminf_of_le (by isBoundedDefault) hev
    exact not_lt_of_ge hle_inf hr0_gt
  · have herr_eq :
        (fun l ↦ (code l).toCoopBlockCode.errorProb (fun m ↦ one_le_bundledMsgCard (hL l) m) μ) =
          fun l ↦ (code l).errorProb (hL l) μ :=
      funext fun l ↦ (code l).toCoopBlockCode_errorProb (hL l) μ
    rwa [herr_eq]
  · symm
    rw [← (subIvaSigmaEquiv K r).symm.sum_comp R, Fintype.sum_sigma]
    rfl

theorem sum_le_of_isAchievableNonCoopRateTuple {K r H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) {P : ℝ} {R : SubIvaIdx K r → ℝ}
    (hR : IsAchievableNonCoopRateTuple K r μ P R) :
    ∑ a : SubIvaIdx K r, R a ≤
      (K : ℝ) * Real.logb 2 (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2) := by
  obtain ⟨R', hR', hsum⟩ := isAchievableCoopRateTuple_of_nonCoop hR
  rw [← hsum]
  exact sum_le_of_isAchievableCoopRateTuple hμ hR'

theorem bddAbove_sum_achievableNonCoopRates {K r H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) (P : ℝ) :
    BddAbove ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a, R a) '' achievableNonCoopRates K r μ P) := by
  refine ⟨(K : ℝ) * Real.logb 2 (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2), ?_⟩
  rintro x ⟨R, hR, rfl⟩
  exact sum_le_of_isAchievableNonCoopRateTuple hμ (mem_achievableNonCoopRates_iff.mp hR)

private lemma sSup_nonCoop_le_sSup_coop {K r H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) (P : ℝ) :
    sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a, R a) '' achievableNonCoopRates K r μ P) ≤
      sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P) := by
  rcases (Set.eq_empty_or_nonempty
      ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a, R a) '' achievableNonCoopRates K r μ P)) with
      hEmp | hNe
  · rw [hEmp, Real.sSup_empty]
    refine Real.sSup_nonneg ?_
    rintro x ⟨R, hR, rfl⟩
    exact Finset.sum_nonneg fun m _ ↦
      (isAchievableCoopRateTuple_iff.mp (mem_achievableCoopRates_iff.mp hR)).1 m
  · refine csSup_le hNe ?_
    rintro x ⟨R, hR, rfl⟩
    change ∑ a : SubIvaIdx K r, R a ≤ _
    obtain ⟨R', hR', hsum⟩ :=
      isAchievableCoopRateTuple_of_nonCoop (mem_achievableNonCoopRates_iff.mp hR)
    rw [← hsum]
    exact le_csSup (bddAbove_sum_achievableCoopRates hμ P)
      ⟨R', mem_achievableCoopRates_iff.mpr hR', rfl⟩

theorem isBoundedUnder_nonCoopSDoFRatio_le {K r H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun P : ℝ ↦
        sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a, R a) '' achievableNonCoopRates K r μ P) /
          Real.logb 2 P) := by
  obtain ⟨M, hM⟩ := isBoundedUnder_sdofRatio_le (K := K) (r := r) hμ
  rw [Filter.eventually_map] at hM
  refine ⟨M, ?_⟩
  rw [Filter.eventually_map]
  filter_upwards [hM, Filter.eventually_ge_atTop (2 : ℝ)] with P hPM hP2
  have hlogP : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) (by linarith)
  exact (div_le_div_of_nonneg_right (sSup_nonCoop_le_sSup_coop hμ P) hlogP.le).trans hPM

theorem isBoundedUnder_nonCoopSDoFRatio_ge (K r : ℕ) (μ : Measure ℝ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun P : ℝ ↦
        sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a, R a) '' achievableNonCoopRates K r μ P) /
          Real.logb 2 P) := by
  refine ⟨0, ?_⟩
  rw [Filter.eventually_map]
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with P hP2
  have hlogP : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) (by linarith)
  have hsSup_nn :
      0 ≤ sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a, R a) '' achievableNonCoopRates K r μ P) := by
    refine Real.sSup_nonneg ?_
    rintro x ⟨R, hR, rfl⟩
    exact Finset.sum_nonneg fun a _ ↦
      (isAchievableNonCoopRateTuple_iff.mp (mem_achievableNonCoopRates_iff.mp hR)).1 a
  exact div_nonneg hsSup_nn hlogP.le

theorem nonCoopSDoF_le_sdof {K r H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) :
    nonCoopSDoF K r μ ≤ sdof K r μ := by
  rw [nonCoopSDoF_def, sdof_def]
  have hle :
      ∀ᶠ P : ℝ in Filter.atTop,
        sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a, R a) '' achievableNonCoopRates K r μ P) /
            Real.logb 2 P ≤
          sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P) /
            Real.logb 2 P := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with P hP2
    have hlogP : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) (by linarith)
    exact div_le_div_of_nonneg_right (sSup_nonCoop_le_sSup_coop hμ P) hlogP.le
  exact Filter.limsup_le_limsup hle
    (isBoundedUnder_nonCoopSDoFRatio_ge K r μ).isCoboundedUnder_le
    (isBoundedUnder_sdofRatio_le (K := K) (r := r) hμ)

/-! ### 3. Zero-Rate Achievability and Unconditional Nonnegativity -/

private def zeroCoopCode (K r n : ℕ) : CoopBlockCode K r n (fun _ ↦ 1) where
  enc _ _ _ := 0
  measurable_enc _ _ := measurable_const
  dec _ _ _ _ := ⟨0, Nat.one_pos⟩
  measurable_dec _ _ := measurable_const

theorem zero_mem_achievableCoopRates {K r : ℕ} {μ : Measure ℝ} {P : ℝ} (hP : 0 ≤ P) :
    (0 : CoopMsgIdx K r → ℝ) ∈ achievableCoopRates K r μ P := by
  rw [mem_achievableCoopRates_iff, isAchievableCoopRateTuple_iff]
  refine ⟨fun _ ↦ le_rfl, fun l ↦ l + 1, fun _ _ ↦ 1, fun _ _ ↦ le_rfl,
    fun l ↦ zeroCoopCode K r (l + 1), ?_, fun l ↦ Nat.succ_pos l, ?_, ?_, ?_⟩
  · exact Filter.tendsto_add_atTop_nat 1
  · intro l
    rw [CoopBlockCode.satisfiesPower_iff]
    refine ⟨hP, fun u t ↦ ?_, fun u ↦ ?_⟩
    · have h0 :
          (fun ω ↦ ‖(zeroCoopCode K r (l + 1)).txSignal ω u t‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
        ext ω
        simp [CoopBlockCode.txSignal_apply, zeroCoopCode]
      rw [h0]
      exact integrable_zero _ _ _
    · have h0 :
          (∑ t : Fin (l + 1),
            ∫ ω, ‖(zeroCoopCode K r (l + 1)).txSignal ω u t‖ ^ 2
              ∂coopSampleMeasure (l + 1) (fun _ ↦ 1) (fun _ ↦ le_rfl) μ) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hf :
            (fun ω ↦ ‖(zeroCoopCode K r (l + 1)).txSignal ω u t‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
          ext ω
          simp [CoopBlockCode.txSignal_apply, zeroCoopCode]
        rw [hf, integral_zero]
      rw [h0]
      exact mul_nonneg (Nat.cast_nonneg _) hP
  · intro m
    simp [Real.logb_one]
  · have herr0 :
        ∀ l, (zeroCoopCode K r (l + 1)).errorProb (fun _ ↦ le_rfl) μ = 0 := by
      intro l
      rw [CoopBlockCode.errorProb_def]
      have hemp :
          {ω : (∀ m : CoopMsgIdx K r, Fin 1) × ChannelRealization K (l + 1) ×
              (Fin (l + 1) → Fin K → ℂ) |
            ∃ m : CoopMsgIdx K r,
              (zeroCoopCode K r (l + 1)).dec m (fun m' ↦ ω.1 m'.1)
                ((zeroCoopCode K r (l + 1)).rxSignal ω m.1.1) ω.2.1 ≠ ω.1 m} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        intro m
        exact not_not.mpr (Subsingleton.elim _ _)
      rw [hemp, measureReal_empty]
    simp_rw [herr0]
    exact tendsto_const_nhds

private def zeroNonCoopCode (K r n : ℕ) : NonCoopSubIvaCode K r n (fun _ ↦ 1) where
  enc _ _ _ := 0
  measurable_enc _ _ := measurable_const
  dec _ _ _ _ := ⟨0, Nat.one_pos⟩
  measurable_dec _ _ := measurable_const

theorem zero_mem_achievableNonCoopRates {K r : ℕ} {μ : Measure ℝ} {P : ℝ} (hP : 0 ≤ P) :
    (0 : SubIvaIdx K r → ℝ) ∈ achievableNonCoopRates K r μ P := by
  rw [mem_achievableNonCoopRates_iff, isAchievableNonCoopRateTuple_iff]
  refine ⟨fun _ ↦ le_rfl, fun l ↦ l + 1, fun _ _ ↦ 1, fun _ _ ↦ le_rfl,
    fun l ↦ zeroNonCoopCode K r (l + 1), ?_, fun l ↦ Nat.succ_pos l, ?_, ?_, ?_⟩
  · exact Filter.tendsto_add_atTop_nat 1
  · intro l
    rw [NonCoopSubIvaCode.satisfiesPower_iff]
    refine ⟨hP, fun t s ↦ ?_, fun t ↦ ?_⟩
    · have h0 :
          (fun ω ↦ ‖(zeroNonCoopCode K r (l + 1)).txSignal ω t s‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
        ext ω
        simp [NonCoopSubIvaCode.txSignal_apply, zeroNonCoopCode]
      rw [h0]
      exact integrable_zero _ _ _
    · have h0 :
          (∑ s : Fin (l + 1),
            ∫ ω, ‖(zeroNonCoopCode K r (l + 1)).txSignal ω t s‖ ^ 2
              ∂nonCoopSampleMeasure (l + 1) (fun _ ↦ 1) (fun _ ↦ le_rfl) μ) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hf :
            (fun ω ↦ ‖(zeroNonCoopCode K r (l + 1)).txSignal ω t s‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
          ext ω
          simp [NonCoopSubIvaCode.txSignal_apply, zeroNonCoopCode]
        rw [hf, integral_zero]
      rw [h0]
      exact mul_nonneg (Nat.cast_nonneg _) hP
  · intro a
    simp [Real.logb_one]
  · have herr0 :
        ∀ l, (zeroNonCoopCode K r (l + 1)).errorProb (fun _ ↦ le_rfl) μ = 0 := by
      intro l
      rw [NonCoopSubIvaCode.errorProb_def]
      have hemp :
          {ω : (∀ a : SubIvaIdx K r, Fin 1) × ChannelRealization K (l + 1) ×
              (Fin (l + 1) → Fin K → ℂ) |
            ∃ a : SubIvaIdx K r,
              (zeroNonCoopCode K r (l + 1)).dec a (fun a' ↦ ω.1 a'.1)
                ((zeroNonCoopCode K r (l + 1)).rxSignal ω a.1.1) ω.2.1 ≠ ω.1 a} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        intro a
        exact not_not.mpr (Subsingleton.elim _ _)
      rw [hemp, measureReal_empty]
    simp_rw [herr0]
    exact tendsto_const_nhds

theorem sdof_nonneg (K r : ℕ) (μ : Measure ℝ) : 0 ≤ sdof K r μ := by
  rw [sdof_def, Filter.limsup_eq]
  refine Real.sInf_nonneg fun a ha ↦ ?_
  have h0 :
      ∀ᶠ P : ℝ in Filter.atTop,
        0 ≤ sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P) /
          Real.logb 2 P := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with P hP2
    have hlogP : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) (by linarith)
    refine div_nonneg (Real.sSup_nonneg ?_) hlogP.le
    rintro x ⟨R, hR, rfl⟩
    exact Finset.sum_nonneg fun m _ ↦
      (isAchievableCoopRateTuple_iff.mp (mem_achievableCoopRates_iff.mp hR)).1 m
  obtain ⟨P, hP0, hPa⟩ := (h0.and ha).exists
  exact hP0.trans hPa

theorem nonCoopSDoF_nonneg (K r : ℕ) (μ : Measure ℝ) : 0 ≤ nonCoopSDoF K r μ := by
  rw [nonCoopSDoF_def, Filter.limsup_eq]
  refine Real.sInf_nonneg fun a ha ↦ ?_
  have h0 :
      ∀ᶠ P : ℝ in Filter.atTop,
        0 ≤ sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a, R a) '' achievableNonCoopRates K r μ P) /
          Real.logb 2 P := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with P hP2
    have hlogP : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) (by linarith)
    refine div_nonneg (Real.sSup_nonneg ?_) hlogP.le
    rintro x ⟨R, hR, rfl⟩
    exact Finset.sum_nonneg fun a _ ↦
      (isAchievableNonCoopRateTuple_iff.mp (mem_achievableNonCoopRates_iff.mp hR)).1 a
  obtain ⟨P, hP0, hPa⟩ := (h0.and ha).exists
  exact hP0.trans hPa

/-! ### 4. Boundary Case `r = K` -/

theorem isEmpty_coopMsgIdx_self (K : ℕ) : IsEmpty (CoopMsgIdx K K) := by
  refine ⟨fun m ↦ ?_⟩
  have hcard : m.1.2.card = K := mem_rSubsets_iff.mp m.2.1
  have huniv : m.1.2 = Finset.univ :=
    Finset.eq_univ_of_card m.1.2 (by simpa using hcard)
  exact m.2.2 (huniv ▸ Finset.mem_univ m.1.1)

theorem isEmpty_subIvaIdx_self (K : ℕ) : IsEmpty (SubIvaIdx K K) := by
  refine ⟨fun a ↦ ?_⟩
  have hcard : a.1.2.2.card = K := mem_rSubsets_iff.mp a.2.1
  have huniv : a.1.2.2 = Finset.univ :=
    Finset.eq_univ_of_card a.1.2.2 (by simpa using hcard)
  exact a.2.2.2 (huniv ▸ Finset.mem_univ a.1.1)

theorem sdof_self_eq_zero (K : ℕ) (μ : Measure ℝ) : sdof K K μ = 0 := by
  rw [sdof_def]
  have _ : IsEmpty (CoopMsgIdx K K) := isEmpty_coopMsgIdx_self K
  have h0 :
      (fun P : ℝ ↦
        sSup ((fun R : CoopMsgIdx K K → ℝ ↦ ∑ m, R m) '' achievableCoopRates K K μ P) /
          Real.logb 2 P) = fun _ ↦ 0 := by
    ext P
    have hs : ((fun R : CoopMsgIdx K K → ℝ ↦ ∑ m, R m) '' achievableCoopRates K K μ P) ⊆
        {(0 : ℝ)} := by
      rintro x ⟨R, _, rfl⟩
      simp
    rcases Set.eq_empty_or_nonempty
        ((fun R : CoopMsgIdx K K → ℝ ↦ ∑ m, R m) '' achievableCoopRates K K μ P) with
        hEmp | hNe
    · rw [hEmp, Real.sSup_empty, zero_div]
    · have hEq : ((fun R : CoopMsgIdx K K → ℝ ↦ ∑ m, R m) '' achievableCoopRates K K μ P) =
          {(0 : ℝ)} := Set.Subset.antisymm hs (Set.singleton_subset_iff.mpr (by
            rcases hNe with ⟨y, hy⟩
            simpa [Set.mem_singleton_iff.mp (hs hy)] using hy))
      rw [hEq, csSup_singleton, zero_div]
  rw [h0]
  exact Filter.limsup_const 0

theorem nonCoopSDoF_self_eq_zero (K : ℕ) (μ : Measure ℝ) : nonCoopSDoF K K μ = 0 := by
  rw [nonCoopSDoF_def]
  have _ : IsEmpty (SubIvaIdx K K) := isEmpty_subIvaIdx_self K
  have h0 :
      (fun P : ℝ ↦
        sSup ((fun R : SubIvaIdx K K → ℝ ↦ ∑ a, R a) '' achievableNonCoopRates K K μ P) /
          Real.logb 2 P) = fun _ ↦ 0 := by
    ext P
    have hs : ((fun R : SubIvaIdx K K → ℝ ↦ ∑ a, R a) '' achievableNonCoopRates K K μ P) ⊆
        {(0 : ℝ)} := by
      rintro x ⟨R, _, rfl⟩
      simp
    rcases Set.eq_empty_or_nonempty
        ((fun R : SubIvaIdx K K → ℝ ↦ ∑ a, R a) '' achievableNonCoopRates K K μ P) with
        hEmp | hNe
    · rw [hEmp, Real.sSup_empty, zero_div]
    · have hEq : ((fun R : SubIvaIdx K K → ℝ ↦ ∑ a, R a) '' achievableNonCoopRates K K μ P) =
          {(0 : ℝ)} := Set.Subset.antisymm hs (Set.singleton_subset_iff.mpr (by
            rcases hNe with ⟨y, hy⟩
            simpa [Set.mem_singleton_iff.mp (hs hy)] using hy))
      rw [hEq, csSup_singleton, zero_div]
  rw [h0]
  exact Filter.limsup_const 0

private lemma notMem_combinatorialFileAssignment_self_false {K B : ℕ} {k : Fin K}
    {p : Fin (Nat.choose K K * B)} (hp : p ∉ combinatorialFileAssignment K K B k) :
    False := by
  apply hp
  rw [mem_combinatorialFileAssignment_iff]
  have hT := ((combinatorialFileEquiv K K B).symm p).1.2
  have hcard : ((combinatorialFileEquiv K K B).symm p).1.1.card = K := mem_rSubsets_iff.mp hT
  have huniv : ((combinatorialFileEquiv K K B).symm p).1.1 = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard)
  rw [huniv]
  exact Finset.mem_univ k

private def zeroBlockShuffleCode {K M A : ℕ} (assign : FileAssignment K M) :
    MapReduceShuffleCode K M A 0 assign where
  enc _ _ _ := 0
  measurable_enc _ _ := measurable_const
  dec _ _ _ _ _ _ := fun _ ↦ false
  measurable_dec _ _ _ _ := measurable_const

theorem isAchievableCombinatorialNDT_self_zero (K : ℕ) (μ : Measure ℝ) :
    IsAchievableCombinatorialNDT K K μ 0 := by
  rw [isAchievableCombinatorialNDT_iff]
  refine ⟨le_rfl, 1, fun _ _ ↦ 0,
    fun _ A ↦ zeroBlockShuffleCode (A := A) (combinatorialFileAssignment K K 1),
    le_rfl, fun P hP ↦ ⟨fun A _ ↦ ?_, ?_⟩, ?_⟩
  · rw [MapReduceShuffleCode.satisfiesPower_iff]
    refine ⟨by linarith, fun k t ↦ Fin.elim0 t, fun k ↦ ?_⟩
    simp
  · have herr0 :
        ∀ A : ℕ,
          (zeroBlockShuffleCode (A := A) (combinatorialFileAssignment K K 1)).errorProb μ = 0 := by
      intro A
      rw [MapReduceShuffleCode.errorProb_def]
      have hemp :
          {ω : (Fin K → Fin (Nat.choose K K * 1) → Fin A → Bool) ×
              ChannelRealization K 0 × (Fin 0 → Fin K → ℂ) |
            ∃ (k : Fin K) (p : Fin (Nat.choose K K * 1))
              (hp : p ∉ combinatorialFileAssignment K K 1 k),
              (zeroBlockShuffleCode (A := A) (combinatorialFileAssignment K K 1)).dec k p hp
                (localIvas (combinatorialFileAssignment K K 1) ω.1 k)
                ((zeroBlockShuffleCode (A := A)
                  (combinatorialFileAssignment K K 1)).rxSignal ω k)
                ω.2.1 ≠ ω.1 k p} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        intro k p hp
        exact False.elim (notMem_combinatorialFileAssignment_self_false hp)
      rw [hemp, measureReal_empty]
    simp_rw [herr0]
    exact tendsto_const_nhds
  · simp

theorem combinatorialNDT_self_eq_zero (K : ℕ) (μ : Measure ℝ) :
    combinatorialNDT K K μ = 0 := by
  rw [combinatorialNDT_def]
  refine le_antisymm (csInf_le ⟨0, fun Δ hΔ ↦ (isAchievableCombinatorialNDT_iff.mp hΔ).1⟩
    (isAchievableCombinatorialNDT_self_zero K μ)) ?_
  exact Real.sInf_nonneg fun Δ hΔ ↦ (isAchievableCombinatorialNDT_iff.mp hΔ).1

/-! ### 5. Optimal vs. Combinatorial NDT Monotonicity -/

theorem optimalNDT_le_combinatorialNDT {K r : ℕ} (hr : r ≤ K) {μ : Measure ℝ}
    (hne : {Δ | IsAchievableCombinatorialNDT K r μ Δ}.Nonempty) :
    optimalNDT K (r : ℝ) μ ≤ combinatorialNDT K r μ := by
  rw [optimalNDT_def, combinatorialNDT_def]
  refine csInf_le_csInf ⟨0, fun Δ hΔ ↦ (isAchievableNDT_iff.mp hΔ).1⟩ hne ?_
  intro Δ hΔ
  rcases isAchievableCombinatorialNDT_iff.mp hΔ with
    ⟨hΔ0, B, n, code, hB, hP, hlim⟩
  refine isAchievableNDT_iff.mpr
    ⟨hΔ0, Nat.choose K r * B, combinatorialFileAssignment K r B, n, code, ?_, ?_, hP, hlim⟩
  · exact Nat.mul_pos (Nat.choose_pos hr) hB
  · exact (computationLoad_combinatorialFileAssignment hr hB).le

theorem optimalNDT_self_eq_zero (K : ℕ) (μ : Measure ℝ) :
    optimalNDT K (K : ℝ) μ = 0 := by
  have hle : optimalNDT K (K : ℝ) μ ≤ combinatorialNDT K K μ :=
    optimalNDT_le_combinatorialNDT le_rfl ⟨0, isAchievableCombinatorialNDT_self_zero K μ⟩
  rw [combinatorialNDT_self_eq_zero] at hle
  have hnn : 0 ≤ optimalNDT K (K : ℝ) μ := by
    rw [optimalNDT_def]
    exact Real.sInf_nonneg fun Δ hΔ ↦ (isAchievableNDT_iff.mp hΔ).1
  exact le_antisymm hle hnn

end Papers.arxiv_2601_11844
