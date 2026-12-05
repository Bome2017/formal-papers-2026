module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Wang, "On the hitting time of
   Hamiltonicity in bipartite Dirac graphs", arXiv:2606.11992v1, https://arxiv.org/abs/2606.11992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.BinomialMedian
public import Papers.arxiv_2606_11992.Defs

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Probability.Distributions.SetBernoulli
import Mathlib.Probability.UniformOn
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Tail

/-!
# Equivalence of Random Subgraph Models and Hitting-Time Monotonicity Transfers

This module formalizes Section 2.2 (Propositions 2.1 and 2.3) and Corollary 3.2 of
arXiv:2606.11992v1 (*On the hitting time of Hamiltonicity in bipartite Dirac graphs*, Yiting Wang):

1. **Monotone coupling of `G_m` via random edge orderings** (Proposition 2.3):
   `processGraph_mono`, `map_edgeOrderMeasure_processGraph`, and
   `uniformSubgraph_monotone_coupling`, realizing `G_{m₁} ≤ G_t ≤ G_{m₂}` everywhere (with
   probability `1`) under `edgeOrderMeasure G`.
2. **Asymptotic equivalence of `G_p` and `G_m`** (Proposition 2.1):
   `half_uniform_not_mem_le_binomial_not_mem`, `whp_uniform_of_whp_binomial`, and the antitone
   counterpart `whp_uniform_of_whp_binomial_antitone`, derived via Lord's median inequality
   (`one_half_lt_binomial_real_Iic_of_eq_div` / `one_half_lt_binomial_real_Ici_of_eq_div`).
3. **Monotonicity transfer from `G^±` to `G_{τ_2}`** (Corollary 3.2):
   `whp_processGraph_tauTwo_of_antitone` and `whp_processGraph_tauTwo_of_monotone`.

## Main declarations

* `Papers.«arxiv-2606.11992».processGraph_mono`,
  `Papers.«arxiv-2606.11992».map_edgeOrderMeasure_processGraph`,
  `Papers.«arxiv-2606.11992».uniformSubgraph_monotone_coupling`: coupling of uniform `m`-edge
  random subgraphs along the random edge ordering.
* `Papers.«arxiv-2606.11992».whp_uniform_of_whp_binomial`,
  `Papers.«arxiv-2606.11992».whp_uniform_of_whp_binomial_antitone`: transfer of monotone and
  antitone high-probability properties from `G_p` (`p = m / e(G)`) to `G_m`.
* `Papers.«arxiv-2606.11992».whp_processGraph_tauTwo_of_antitone`,
  `Papers.«arxiv-2606.11992».whp_processGraph_tauTwo_of_monotone`: transferring monotone
  decreasing/increasing properties from `G^+` / `G^-` to `G_{τ_2}`.

## Source correspondence

* `arxiv__1_.tex`: Proposition 2.1 (lines 283–286),
  Proposition 2.3 (lines 295–303), Corollary 3.2 (lines 406–408).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_11992

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

private lemma uniformOn_apply_finite {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {s t : Set α} (hs : s.Finite) (hs_meas : MeasurableSet s) :
    ProbabilityTheory.uniformOn s t = (s ∩ t).encard / s.encard := by
  rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply hs_meas,
    Measure.count_apply_finite _ hs, Measure.count_apply_finite _ (hs.inter_of_left _),
    div_eq_mul_inv, mul_comm, hs.encard_eq_coe_toFinset_card,
    (hs.inter_of_left _).encard_eq_coe_toFinset_card]
  rfl

/-! ### 1. Monotone Coupling of Uniform Random Subgraphs (Proposition 2.3) -/

section MonotoneCoupling

variable {V : Type*} [Fintype V]

/-- Discrete measurable space on permutations of `edgeFin G`. -/
local instance instMeasurableSpacePermEdgeFinCoupling (G : SimpleGraph V) :
    MeasurableSpace (Equiv.Perm (edgeFin G)) := ⊤

/-- Along any fixed edge ordering `σ`, `processGraph G σ t` is monotone in `t`. -/
theorem processGraph_mono (G : SimpleGraph V) (σ : Equiv.Perm (edgeFin G))
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    processGraph G σ t₁ ≤ processGraph G σ t₂ := by
  intro u v hadj
  rw [processGraph_def, fromEdgeSet_adj] at hadj ⊢
  obtain ⟨⟨i, hi, he⟩, huv⟩ := hadj
  exact ⟨⟨i, lt_of_lt_of_le hi ht, he⟩, huv⟩

/-- Every `processGraph G σ t` is a spanning subgraph of `G`. -/
theorem processGraph_le (G : SimpleGraph V) (σ : Equiv.Perm (edgeFin G)) (t : ℕ) :
    processGraph G σ t ≤ G := by
  intro u v hadj
  rw [processGraph_def, fromEdgeSet_adj] at hadj
  obtain ⟨⟨i, _, he⟩, _⟩ := hadj
  have hmem : (σ ((edgeFinEquiv G).symm i) : Sym2 V) ∈ edgeFin G := Subtype.coe_prop _
  rw [he, mem_edgeFin_iff, mem_edgeSet] at hmem
  exact hmem

/-- For `k ≤ edgeCount G`, `processGraph G σ k` has exactly `k` edges. -/
theorem edgeCount_processGraph (G : SimpleGraph V) (σ : Equiv.Perm (edgeFin G))
    {k : ℕ} (hk : k ≤ edgeCount G) :
    edgeCount (processGraph G σ k) = k := by
  classical
  let eG : edgeFin G ≃ Fin (edgeCount G) := edgeFinEquiv G
  let emb : Fin k ↪ Sym2 V :=
    ⟨fun j ↦ (σ (eG.symm ⟨j.1, lt_of_lt_of_le j.2 hk⟩) : Sym2 V), fun j₁ j₂ h ↦ by
      have h1 := Subtype.ext h
      have h2 := Fin.ext_iff.mp (eG.symm.injective (σ.injective h1))
      exact Fin.ext h2⟩
  have hset : edgeFin (processGraph G σ k) = (Finset.univ : Finset (Fin k)).map emb := by
    ext e
    simp only [mem_edgeFin_iff, processGraph_def, edgeSet_fromEdgeSet, Set.mem_sdiff,
      Set.mem_ofPred_eq, Finset.mem_map, Finset.mem_univ, true_and, emb, eG]
    refine ⟨fun ⟨⟨i, hik, he⟩, _⟩ ↦ ⟨⟨i.1, hik⟩, he⟩, fun ⟨j, he⟩ ↦ ?_⟩
    refine ⟨⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, j.2, he⟩, ?_⟩
    rw [← he]
    exact G.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp (Subtype.coe_prop _))
  rw [edgeCount_def, hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Pushing forward `edgeOrderMeasure G` along `σ ↦ processGraph G σ k` yields `subgraphUniform G k`
for every `k ≤ edgeCount G`. -/
theorem map_edgeOrderMeasure_processGraph (G : SimpleGraph V) {k : ℕ} (hk : k ≤ edgeCount G) :
    (edgeOrderMeasure G).map (fun σ ↦ processGraph G σ k) = subgraphUniform G k := by
  classical
  let Ω := Equiv.Perm (edgeFin G)
  let S : Set (SimpleGraph V) := {H : SimpleGraph V | H ≤ G ∧ edgeCount H = k}
  have hS_fin : S.Finite := Set.toFinite S
  have hmaps : ∀ σ ∈ (Set.univ : Set Ω), processGraph G σ k ∈ S := fun σ _ ↦
    ⟨processGraph_le G σ k, edgeCount_processGraph G σ hk⟩
  have hfiber_card : ∀ H ∈ S,
      ({σ : Ω | processGraph G σ k = H}.ncard : ℝ≥0∞) =
        ((k.factorial * (edgeCount G - k).factorial : ℕ) : ℝ≥0∞) := by
    intro H hH
    obtain ⟨hHG, hHcard⟩ := hH
    let eH : edgeFin H ≃ Fin k := (edgeFinEquiv H).trans (finCongr hHcard)
    let rem : Finset (edgeFin G) := Finset.univ.filter fun e : edgeFin G ↦ e.1 ∉ edgeFin H
    have hrem_card : #rem = edgeCount G - k := by
      let embedE : edgeFin H → edgeFin G := fun e ↦ ⟨e.1, edgeFin_mono hHG e.2⟩
      have hsub_map : (edgeFin H).attach.image embedE =
          Finset.univ.filter fun e : edgeFin G ↦ e.1 ∈ edgeFin H := by
        ext x
        simp only [embedE, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_filter, Finset.mem_univ]
        exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x.1, hx, Subtype.ext rfl⟩⟩
      have hcard_in : #(Finset.univ.filter fun e : edgeFin G ↦ e.1 ∈ edgeFin H) = k := by
        rw [← hsub_map]
        rw [Finset.card_image_of_injective (f := embedE) (edgeFin H).attach (fun a b h ↦ by
            rcases a with ⟨⟨e₁, h₁⟩, _⟩
            rcases b with ⟨⟨e₂, h₂⟩, _⟩
            simp only [embedE, Subtype.mk.injEq] at h
            simp only [h]),
          Finset.card_attach, ← edgeCount_def, hHcard]
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (edgeFin G))) (p := fun e : edgeFin G ↦ e.1 ∈ edgeFin H)
      rw [Finset.card_univ, Fintype.card_coe, ← edgeCount_def, hcard_in] at htot
      dsimp only [rem]
      omega
    let eRem : rem ≃ Fin (edgeCount G - k) := Finset.equivFinOfCardEq hrem_card
    let eG : edgeFin G ≃ Fin (edgeCount G) := edgeFinEquiv G
    let splitIdx : Fin (edgeCount G) ≃ Fin k ⊕ Fin (edgeCount G - k) :=
      (finCongr (Nat.add_sub_of_le hk).symm).trans finSumFinEquiv.symm
    let toEdge : Fin k ⊕ Fin (edgeCount G - k) ≃ edgeFin G :=
      { toFun := Sum.elim
          (fun j ↦ ⟨(eH.symm j).1, edgeFin_mono hHG (eH.symm j).2⟩)
          (fun j ↦ (eRem.symm j).1)
        invFun := fun e ↦ if he : e.1 ∈ edgeFin H then
            Sum.inl (eH ⟨e.1, he⟩)
          else
            Sum.inr (eRem ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩)
        left_inv := fun x ↦ by
          cases x with
          | inl j =>
            have hj : (eH.symm j).1 ∈ edgeFin H := (eH.symm j).2
            simp [hj]
          | inr j =>
            have hj : ((eRem.symm j).1 : edgeFin G).1 ∉ edgeFin H :=
              (Finset.mem_filter.mp (eRem.symm j).2).2
            simp [hj]
        right_inv := fun e ↦ by
          by_cases he : e.1 ∈ edgeFin H
          · simp [he]
          · simp [he] }
    have hiff_mem : ∀ σ : Ω, processGraph G σ k = H ↔
        ∀ j : Fin k, (σ (eG.symm ⟨j.1, lt_of_lt_of_le j.2 hk⟩) : Sym2 V) ∈ edgeFin H := by
      intro σ
      refine ⟨fun heq j ↦ ?_, fun hall ↦ ?_⟩
      · rw [← heq]
        simp only [mem_edgeFin_iff, processGraph_def, edgeSet_fromEdgeSet, Set.mem_sdiff,
          Set.mem_ofPred_eq, eG]
        refine ⟨⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, j.2, rfl⟩, ?_⟩
        have hmem_G : (σ ((edgeFinEquiv G).symm ⟨j.1, lt_of_lt_of_le j.2 hk⟩) : Sym2 V) ∈
            edgeFin G := Subtype.coe_prop _
        rw [mem_edgeFin_iff] at hmem_G
        exact G.not_isDiag_of_mem_edgeSet hmem_G
      · ext u v
        have hadj_iff : (processGraph G σ k).Adj u v ↔ s(u, v) ∈ edgeFin (processGraph G σ k) := by
          rw [mem_edgeFin_iff, mem_edgeSet]
        have hadjH_iff : H.Adj u v ↔ s(u, v) ∈ edgeFin H := by
          rw [mem_edgeFin_iff, mem_edgeSet]
        rw [hadj_iff, hadjH_iff]
        have hcard_eq : #(edgeFin (processGraph G σ k)) = #(edgeFin H) := by
          change edgeCount (processGraph G σ k) = edgeCount H
          rw [edgeCount_processGraph G σ hk, hHcard]
        have hsub : edgeFin (processGraph G σ k) ⊆ edgeFin H := by
          intro e he
          rw [mem_edgeFin_iff, processGraph_def, edgeSet_fromEdgeSet, Set.mem_sdiff,
            Set.mem_ofPred_eq] at he
          obtain ⟨⟨i, hik, rfl⟩, _⟩ := he
          exact hall ⟨i.1, hik⟩
        exact ⟨fun h ↦ hsub h, fun h ↦ Finset.eq_of_subset_of_card_le hsub (by omega) ▸ h⟩
    let embedPair : Equiv.Perm (Fin k) × Equiv.Perm (Fin (edgeCount G - k)) → Ω :=
      fun ⟨π₁, π₂⟩ ↦
        (eG.trans (splitIdx.trans ((Equiv.sumCongr π₁ π₂).trans toEdge)))
    have hinj_pair : Function.Injective embedPair := by
      intro ⟨π₁, π₂⟩ ⟨π₁', π₂'⟩ h
      have h1 : ∀ y, Equiv.sumCongr π₁ π₂ y = Equiv.sumCongr π₁' π₂' y := by
        intro y
        have h2 := Equiv.Perm.ext_iff.mp h (eG.symm (splitIdx.symm y))
        simp only [embedPair, Equiv.trans_apply, Equiv.apply_symm_apply] at h2
        exact toEdge.injective h2
      refine Prod.ext (Equiv.ext fun x ↦ ?_) (Equiv.ext fun x ↦ ?_)
      · simpa using h1 (Sum.inl x)
      · simpa using h1 (Sum.inr x)
    have hrange_pair : Set.range embedPair = {σ : Ω | processGraph G σ k = H} := by
      ext σ
      simp only [Set.mem_range, Prod.exists, Set.mem_ofPred_eq, hiff_mem]
      refine ⟨fun ⟨π₁, π₂, hσ⟩ j ↦ ?_, fun hall ↦ ?_⟩
      · subst hσ
        have hsp : splitIdx ⟨j.1, lt_of_lt_of_le j.2 hk⟩ = Sum.inl j := by
          apply splitIdx.symm.injective
          ext
          simp [splitIdx]
        dsimp only [embedPair]
        rw [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.trans_apply, hsp,
          Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
        exact (eH.symm (π₁ j)).2
      · let f₁ : Fin k → Fin k := fun j ↦
          eH ⟨(σ (eG.symm ⟨j.1, lt_of_lt_of_le j.2 hk⟩) : Sym2 V), hall j⟩
        have hf₁_inj : Function.Injective f₁ := by
          intro j₁ j₂ h
          have h1 := Subtype.ext_iff.mp (eH.injective h)
          have h2 : σ (eG.symm ⟨j₁.1, lt_of_lt_of_le j₁.2 hk⟩) =
              σ (eG.symm ⟨j₂.1, lt_of_lt_of_le j₂.2 hk⟩) :=
            Subtype.ext h1
          have h3 := Fin.ext_iff.mp (eG.symm.injective (σ.injective h2))
          exact Fin.ext h3
        let π₁ : Equiv.Perm (Fin k) :=
          Equiv.ofBijective f₁ (Fintype.bijective_iff_injective_and_card f₁ |>.mpr ⟨hf₁_inj, rfl⟩)
        let f₂ : Fin (edgeCount G - k) → Fin (edgeCount G - k) := fun j ↦
          let idx : Fin (edgeCount G) := ⟨k + j.1, by omega⟩
          let e := σ (eG.symm idx)
          have he_not : e.1 ∉ edgeFin H := by
            intro he_in
            have hsurj := (Fintype.bijective_iff_injective_and_card f₁ |>.mpr ⟨hf₁_inj, rfl⟩).2
            obtain ⟨j₀, hj₀⟩ := hsurj (eH ⟨e.1, he_in⟩)
            have h1 := Subtype.ext_iff.mp (eH.injective hj₀)
            have h2 : σ (eG.symm ⟨j₀.1, lt_of_lt_of_le j₀.2 hk⟩) = σ (eG.symm idx) :=
              Subtype.ext h1
            have h3 := Fin.ext_iff.mp (eG.symm.injective (σ.injective h2))
            dsimp only [idx] at h3
            omega
          eRem ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_not⟩⟩
        have hf₂_inj : Function.Injective f₂ := by
          intro j₁ j₂ h
          have h1 := Subtype.ext_iff.mp (eRem.injective h)
          have h2 := Fin.ext_iff.mp (eG.symm.injective (σ.injective h1))
          dsimp only at h2
          exact Fin.ext (by omega)
        let π₂ : Equiv.Perm (Fin (edgeCount G - k)) :=
          Equiv.ofBijective f₂ (Fintype.bijective_iff_injective_and_card f₂ |>.mpr ⟨hf₂_inj, rfl⟩)
        refine ⟨π₁, π₂, ?_⟩
        refine Equiv.ext fun e ↦ Subtype.ext ?_
        dsimp only [embedPair]
        rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply]
        rcases hsp : splitIdx (eG e) with j | j
        · have hj_idx : eG e = ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
            have := congrArg splitIdx.symm hsp
            rw [Equiv.symm_apply_apply] at this
            rw [this]
            ext
            simp [splitIdx]
          have he_eq : e = eG.symm ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
            rw [← hj_idx, Equiv.symm_apply_apply]
          simp only [Equiv.sumCongr_apply, Sum.map_inl, toEdge, Equiv.coe_fn_mk, Sum.elim_inl]
          simp only [π₁, Equiv.ofBijective_apply, f₁, Equiv.symm_apply_apply, he_eq]
        · have hj_idx : eG e = ⟨k + j.1, by omega⟩ := by
            have := congrArg splitIdx.symm hsp
            rw [Equiv.symm_apply_apply] at this
            rw [this]
            ext
            simp [splitIdx]
          have he_eq : e = eG.symm ⟨k + j.1, by omega⟩ := by
            rw [← hj_idx, Equiv.symm_apply_apply]
          simp only [Equiv.sumCongr_apply, Sum.map_inr, toEdge, Equiv.coe_fn_mk, Sum.elim_inr]
          simp only [π₂, Equiv.ofBijective_apply, f₂, he_eq, Equiv.symm_apply_apply]
    rw [← hrange_pair, Set.ncard_range_of_injective hinj_pair, Nat.card_prod,
      Nat.card_perm, Nat.card_perm, Nat.card_fin, Nat.card_fin]
  have hbiUnion_encard : ∀ (F : Finset (SimpleGraph V)), (∀ H ∈ F, H ∈ S) →
      (⋃ H ∈ F, {σ : Ω | processGraph G σ k = H}).encard =
        ((#F * (k.factorial * (edgeCount G - k).factorial) : ℕ) : ℕ∞) := by
    intro F hFS
    let fib : SimpleGraph V → Finset Ω := fun H ↦
      (Set.toFinite {σ : Ω | processGraph G σ k = H}).toFinset
    have hunion_coe : (⋃ H ∈ F, {σ : Ω | processGraph G σ k = H}) =
        ((F.biUnion fib : Finset Ω) : Set Ω) := by
      ext σ
      simp [fib]
    rw [hunion_coe, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_biUnion (fun H₁ _ H₂ _ hne ↦ Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
        simp only [fib, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h1 h2
        exact hne (h1.symm.trans h2))]
    have hterm : ∀ H ∈ F, #(fib H) = k.factorial * (edgeCount G - k).factorial := by
      intro H hH
      have hcoe : {σ : Ω | processGraph G σ k = H} = ((fib H : Finset Ω) : Set Ω) := by
        ext σ; simp [fib]
      have hnc := hfiber_card H (hFS H hH)
      rw [hcoe, Set.ncard_coe_finset] at hnc
      exact Nat.cast_inj.mp hnc
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hΩ_fin : (Set.univ : Set Ω).Finite := Set.toFinite _
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) hA, edgeOrderMeasure_def, subgraphUniform_def,
    uniformOn_apply_finite hΩ_fin MeasurableSet.univ,
    uniformOn_apply_finite hS_fin (Set.toFinite _).measurableSet]
  have hSA_fin : (S ∩ A).Finite := hS_fin.inter_of_left A
  have huniv_inter : (Set.univ : Set Ω) ∩ (fun σ ↦ processGraph G σ k) ⁻¹' A =
      ⋃ H ∈ hSA_fin.toFinset, {σ : Ω | processGraph G σ k = H} := by
    ext σ
    simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_preimage, Set.mem_iUnion,
      exists_prop, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun hA' ↦ ⟨processGraph G σ k, ⟨hmaps σ (Set.mem_univ _), hA'⟩, rfl⟩,
      fun ⟨H, ⟨_, hHA⟩, heq⟩ ↦ heq ▸ hHA⟩
  have huniv_S : (Set.univ : Set Ω) =
      ⋃ H ∈ hS_fin.toFinset, {σ : Ω | processGraph G σ k = H} := by
    ext σ
    simp only [Set.mem_univ, Set.mem_iUnion, exists_prop, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, true_iff]
    exact ⟨processGraph G σ k, hmaps σ (Set.mem_univ _), rfl⟩
  rw [huniv_inter, huniv_S,
    hbiUnion_encard hSA_fin.toFinset (fun H hH ↦ (hSA_fin.mem_toFinset.mp hH).1),
    hbiUnion_encard hS_fin.toFinset (fun H hH ↦ hS_fin.mem_toFinset.mp hH),
    hSA_fin.encard_eq_coe_toFinset_card, hS_fin.encard_eq_coe_toFinset_card]
  simp only [ENat.toENNReal_coe]
  rw [Nat.cast_mul (#hSA_fin.toFinset), Nat.cast_mul (#hS_fin.toFinset)]
  have hfac_ne_zero : ((k.factorial * (edgeCount G - k).factorial : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  have hfac_ne_top : ((k.factorial * (edgeCount G - k).factorial : ℕ) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  exact ENNReal.mul_div_mul_right _ _ hfac_ne_zero hfac_ne_top

/-- **Proposition 2.3 (Monotone coupling of `G_m`)**: For `m₁ ≤ t ≤ m₂ ≤ e(G)`, under
`edgeOrderMeasure G` the random graphs `G_{m₁}, G_t, G_{m₂}` satisfy `G_{m₁} ≤ G_t ≤ G_{m₂}`
everywhere (with probability `1`), and each `G_k` has law `subgraphUniform G k`. -/
theorem uniformSubgraph_monotone_coupling (G : SimpleGraph V)
    {m₁ t m₂ : ℕ} (hm₁ : m₁ ≤ t) (hm₂ : t ≤ m₂) (hm_top : m₂ ≤ edgeCount G) :
    (edgeOrderMeasure G).map (fun σ ↦ processGraph G σ m₁) = subgraphUniform G m₁ ∧
      (edgeOrderMeasure G).map (fun σ ↦ processGraph G σ t) = subgraphUniform G t ∧
      (edgeOrderMeasure G).map (fun σ ↦ processGraph G σ m₂) = subgraphUniform G m₂ ∧
      ∀ σ : Equiv.Perm (edgeFin G),
        processGraph G σ m₁ ≤ processGraph G σ t ∧ processGraph G σ t ≤ processGraph G σ m₂ :=
  ⟨map_edgeOrderMeasure_processGraph G (hm₁.trans (hm₂.trans hm_top)),
    map_edgeOrderMeasure_processGraph G (hm₂.trans hm_top),
    map_edgeOrderMeasure_processGraph G hm_top,
    fun σ ↦ ⟨processGraph_mono G σ hm₁, processGraph_mono G σ hm₂⟩⟩

end MonotoneCoupling

/-! ### 2. Asymptotic Equivalence of `G_p` and `G_m` (Proposition 2.1) -/

section ModelEquivalence

variable {V : Type*} [Fintype V]

/-- Discrete measurable space on permutations of `edgeFin G`. -/
local instance instMeasurableSpacePermEdgeFinEquiv (G : SimpleGraph V) :
    MeasurableSpace (Equiv.Perm (edgeFin G)) := ⊤

/-- Sum of binomial PMF weights equals `1`. -/
theorem binomial_pmf_sum_one (N : ℕ) (p : unitInterval) :
    ∑ k ∈ Finset.Iic N, (N.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (N - k) = 1 := by
  have hbin := add_pow (p : ℝ) (1 - (p : ℝ)) N
  rw [add_sub_cancel, one_pow] at hbin
  rw [← Nat.range_succ_eq_Iic]
  calc
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (N - k)
        = ∑ k ∈ Finset.range (N + 1),
            (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (N - k) * (N.choose k : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 1 := hbin.symm

/-- Lower bound for `subgraphBinomial G p` on spanning subgraphs `F ⊆ {H | H ≤ G}`. -/
theorem subgraphBinomial_real_subset_le (G : SimpleGraph V) (p : unitInterval)
    (F : Finset (SimpleGraph V)) (hFG : ∀ H ∈ F, H ≤ G) :
    ∑ H ∈ F, (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) ≤
      (subgraphBinomial G p).real (F : Set (SimpleGraph V)) := by
  classical
  have : Countable V := inferInstance
  let ber := setBer(G.edgeSet, p)
  let atom : SimpleGraph V → Set (Sym2 V) := fun H ↦ (edgeFin H : Set (Sym2 V))
  have hatom_prob : ∀ H ≤ G,
      ber.real {atom H} = (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) := by
    intro H hHG
    have hsubG : atom H ⊆ G.edgeSet := fun e he ↦
      mem_edgeFin_iff.mp (edgeFin_mono hHG (Finset.mem_coe.mp he))
    rw [setBernoulli_real_singleton p hsubG (Set.toFinite _), Set.ncard_coe_finset]
    have hdiff_eq :
        G.edgeSet \ atom H = ((edgeFin G \ edgeFin H : Finset (Sym2 V)) : Set (Sym2 V)) := by
      ext e
      simp [atom, mem_edgeFin_iff]
    rw [hdiff_eq, Set.ncard_coe_finset, Finset.card_sdiff_of_subset (edgeFin_mono hHG)]
    rfl
  have hatom_inj : Set.InjOn atom (F : Set (SimpleGraph V)) := by
    intro H₁ _ H₂ _ h
    ext u v
    have h1 : s(u, v) ∈ edgeFin H₁ ↔ s(u, v) ∈ edgeFin H₂ := by
      simpa [atom] using Set.ext_iff.mp h s(u, v)
    simpa [mem_edgeFin_iff, mem_edgeSet] using h1
  have hatom_pre : (⋃ H ∈ F, ({atom H} : Set (Set (Sym2 V)))) ⊆
      SimpleGraph.fromEdgeSet ⁻¹' (F : Set (SimpleGraph V)) := by
    intro E hE
    rcases Set.mem_iUnion₂.mp hE with ⟨H, hHF, hEH⟩
    rw [Set.mem_singleton_iff] at hEH
    subst hEH
    have hH_eq : SimpleGraph.fromEdgeSet (atom H) = H := by
      ext u v
      rw [fromEdgeSet_adj]
      refine ⟨fun ⟨he, _⟩ ↦ ?_, fun hadj ↦ ?_⟩
      · have hmem : s(u, v) ∈ edgeFin H := Finset.mem_coe.mp he
        rwa [mem_edgeFin_iff, mem_edgeSet] at hmem
      · exact ⟨Finset.mem_coe.mpr (mem_edgeFin_iff.mpr hadj), H.ne_of_adj hadj⟩
    simp [hH_eq, hHF]
  rw [subgraphBinomial_def, measureReal_def,
    Measure.map_apply measurable_fromEdgeSet (Set.toFinite _).measurableSet, ← measureReal_def]
  calc
    ∑ H ∈ F, (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H)
        = ∑ H ∈ F, ber.real {atom H} :=
          Finset.sum_congr rfl fun H hH ↦ (hatom_prob H (hFG H hH)).symm
    _ = ber.real (⋃ H ∈ F, ({atom H} : Set (Set (Sym2 V)))) := by
          rw [measureReal_biUnion_finset
            (fun H₁ h1 H₂ h2 hne ↦ Set.disjoint_singleton.mpr fun h ↦
              hne (hatom_inj h1 h2 h))
            (fun H _ ↦ (Set.toFinite _).measurableSet)]
    _ ≤ ber.real (SimpleGraph.fromEdgeSet ⁻¹' (F : Set (SimpleGraph V))) :=
          measureReal_mono hatom_pre (measure_ne_top _ _)

private lemma fromEdgeSet_le_and_edgeCount {G : SimpleGraph V} {E : Finset (Sym2 V)}
    (hEG : E ⊆ edgeFin G) :
    SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) ≤ G ∧
      edgeCount (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) = #E ∧
      edgeFin (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) = E := by
  have hdisj : Disjoint (E : Set (Sym2 V)) Sym2.diagSet := by
    rw [Set.disjoint_left]; intro e he
    exact G.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp (hEG he))
  refine ⟨?_, ?_, ?_⟩
  · intro u v hadj; rw [fromEdgeSet_adj] at hadj
    exact mem_edgeFin_iff.mp (hEG hadj.1)
  · rw [edgeCount_eq_ncard, edgeSet_fromEdgeSet, hdisj.sdiff_eq_left, Set.ncard_coe_finset]
  · ext e
    simp only [mem_edgeFin_iff, edgeSet_fromEdgeSet, hdisj.sdiff_eq_left, Finset.mem_coe]

/-- Exact equality for `subgraphBinomial` on subsets of `{H | H ≤ G}`. -/
theorem subgraphBinomial_real_eq_sum (G : SimpleGraph V) (p : unitInterval)
    (F : Finset (SimpleGraph V)) (hFG : ∀ H ∈ F, H ≤ G) :
    (subgraphBinomial G p).real (F : Set (SimpleGraph V)) =
      ∑ H ∈ F, (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) := by
  classical
  have : Countable V := inferInstance
  let allSub : Finset (SimpleGraph V) := Finset.univ.filter fun H ↦ H ≤ G
  have hF_sub : F ⊆ allSub := fun H hH ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ H, hFG H hH⟩
  have hcomp_le := subgraphBinomial_real_subset_le G p (allSub \ F)
    (fun H hH ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hH).1).2)
  have hF_le := subgraphBinomial_real_subset_le G p F hFG
  have htot_one :
      ∑ H ∈ allSub, (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) = 1 := by
    have hbij : ∑ H ∈ allSub, (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) =
        ∑ k ∈ Finset.Iic (edgeCount G),
          ((edgeCount G).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := allSub) (t := Finset.Iic (edgeCount G))
        (g := edgeCount) (fun H hH ↦ Finset.mem_Iic.mpr
          (edgeCount_mono (Finset.mem_filter.mp hH).2))
        (fun H ↦ (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H))
      rw [← hfib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hconst : ∀ H ∈ allSub.filter (fun H ↦ edgeCount H = k),
          (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) =
            (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k) := fun H hH ↦ by
        rw [(Finset.mem_filter.mp hH).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard_fib : #(allSub.filter fun H ↦ edgeCount H = k) = (edgeCount G).choose k := by
        let toE : SimpleGraph V → Finset (Sym2 V) := edgeFin
        have himg : (allSub.filter fun H ↦ edgeCount H = k).image toE =
            (edgeFin G).powersetCard k := by
          ext E
          simp only [Finset.mem_image, Finset.mem_filter, allSub, Finset.mem_univ, true_and,
            Finset.mem_powersetCard, toE]
          refine ⟨fun ⟨H, ⟨hHG, hHk⟩, hHE⟩ ↦ ⟨hHE ▸ edgeFin_mono hHG, hHE ▸ hHk⟩,
            fun ⟨hEG, hEk⟩ ↦ ?_⟩
          obtain ⟨hle, hcnt, hfin⟩ := fromEdgeSet_le_and_edgeCount hEG
          exact ⟨SimpleGraph.fromEdgeSet (E : Set (Sym2 V)), ⟨hle, hcnt.trans hEk⟩, hfin⟩
        rw [← Finset.card_image_of_injOn (f := toE) (s := allSub.filter fun H ↦ edgeCount H = k),
          himg, Finset.card_powersetCard, ← edgeCount_def]
        intro H₁ _ H₂ _ h
        ext u v
        have h1 : s(u, v) ∈ edgeFin H₁ ↔ s(u, v) ∈ edgeFin H₂ := by
          rw [show edgeFin H₁ = edgeFin H₂ from h]
        simpa [mem_edgeFin_iff, mem_edgeSet] using h1
      rw [hcard_fib]; ring
    rw [hbij]
    exact binomial_pmf_sum_one (edgeCount G) p
  have hsum_split :
      (∑ H ∈ allSub \ F, (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H)) +
      (∑ H ∈ F, (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H)) =
      ∑ H ∈ allSub, (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) :=
    Finset.sum_sdiff (s₁ := F) (s₂ := allSub) hF_sub
  have _ : IsProbabilityMeasure (subgraphBinomial G p) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fromEdgeSet.aemeasurable).mpr inferInstance
  have hdisj_meas : (subgraphBinomial G p).real ((F : Set (SimpleGraph V)) ∪
      ((allSub \ F : Finset (SimpleGraph V)) : Set (SimpleGraph V))) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  have hunion_eq : (subgraphBinomial G p).real ((F : Set (SimpleGraph V)) ∪
      ((allSub \ F : Finset (SimpleGraph V)) : Set (SimpleGraph V))) =
      (subgraphBinomial G p).real (F : Set (SimpleGraph V)) +
        (subgraphBinomial G p).real ((allSub \ F : Finset (SimpleGraph V)) : Set (SimpleGraph V)) :=
    measureReal_union (Finset.disjoint_coe.mpr Finset.disjoint_sdiff)
      (Set.toFinite _).measurableSet
  linarith

/-- Uniform `m`-edge probability expressed via subgraph enumeration. -/
theorem subgraphUniform_real_eq_card_div (G : SimpleGraph V) {k : ℕ} (Q : SimpleGraph V → Prop) :
    (subgraphUniform G k).real {H : SimpleGraph V | Q H} =
      (#((by
        classical
        exact (Finset.univ : Finset (SimpleGraph V)).filter
          fun H ↦ H ≤ G ∧ edgeCount H = k ∧ Q H) : Finset (SimpleGraph V)) : ℝ) /
        ((edgeCount G).choose k : ℝ) := by
  classical
  have : Countable V := inferInstance
  let S := {H : SimpleGraph V | H ≤ G ∧ edgeCount H = k}
  have hS_fin : S.Finite := Set.toFinite S
  have hS_card : S.encard = ((edgeCount G).choose k : ℝ≥0∞) := by
    let toE : SimpleGraph V → Finset (Sym2 V) := edgeFin
    have himg : toE '' S = ((edgeFin G).powersetCard k : Set (Finset (Sym2 V))) := by
      ext E
      simp only [Set.mem_image, S, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard, toE]
      refine ⟨fun ⟨H, ⟨hHG, hHk⟩, hHE⟩ ↦ ⟨hHE ▸ edgeFin_mono hHG, hHE ▸ hHk⟩,
        fun ⟨hEG, hEk⟩ ↦ ?_⟩
      obtain ⟨hle, hcnt, hfin⟩ := fromEdgeSet_le_and_edgeCount hEG
      exact ⟨SimpleGraph.fromEdgeSet (E : Set (Sym2 V)), ⟨hle, hcnt.trans hEk⟩, hfin⟩
    have hinj : Set.InjOn toE S := by
      intro H₁ _ H₂ _ h; ext u v
      have h1 : s(u, v) ∈ edgeFin H₁ ↔ s(u, v) ∈ edgeFin H₂ := by
        rw [show edgeFin H₁ = edgeFin H₂ from h]
      simpa [mem_edgeFin_iff, mem_edgeSet] using h1
    rw [← Set.InjOn.encard_image hinj, himg, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_powersetCard, ← edgeCount_def]
    simp
  rw [subgraphUniform_def, measureReal_def,
    uniformOn_apply_finite hS_fin (Set.toFinite _).measurableSet, ENNReal.toReal_div, hS_card]
  have hinter_eq : S ∩ {H : SimpleGraph V | Q H} =
      (((Finset.univ : Finset (SimpleGraph V)).filter fun H ↦
        H ≤ G ∧ edgeCount H = k ∧ Q H) : Set (SimpleGraph V)) := by
    ext H; simp [S, and_assoc]
  rw [hinter_eq, Set.encard_coe_eq_coe_finsetCard]
  simp

theorem isProbabilityMeasure_subgraphUniform {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ edgeCount G) : IsProbabilityMeasure (subgraphUniform G k) := by
  classical
  let S := {H : SimpleGraph V | H ≤ G ∧ edgeCount H = k}
  have hS_fin : S.Finite := Set.toFinite S
  obtain ⟨E, hE⟩ := Finset.powersetCard_nonempty.mpr hk
  rcases Finset.mem_powersetCard.mp hE with ⟨hEG, hEk⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨hle, hcnt, _⟩ := fromEdgeSet_le_and_edgeCount hEG
    exact ⟨SimpleGraph.fromEdgeSet (E : Set (Sym2 V)), hle, hcnt.trans hEk⟩
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn hS_fin hS_ne

theorem isProbabilityMeasure_subgraphBinomial {W : Type*}
    (G : SimpleGraph W) (p : unitInterval) :
    IsProbabilityMeasure (subgraphBinomial G p) :=
  (Measure.isProbabilityMeasure_map_iff measurable_fromEdgeSet.aemeasurable).mpr inferInstance

theorem isProbabilityMeasure_edgeOrderMeasure (G : SimpleGraph V) :
    IsProbabilityMeasure (edgeOrderMeasure G) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty

/-- Finite-sample sandwich: for any monotone increasing graph property `P` and `m ≤ e(G)` with
`p = m / e(G)`, `(1 / 2) * ℙ(G_m ∉ P) ≤ ℙ(G_p ∉ P)`. -/
theorem half_uniform_not_mem_le_binomial_not_mem (G : SimpleGraph V)
    {P : SimpleGraph V → Prop} (hP : Monotone P)
    {m : ℕ} (hm : m ≤ edgeCount G) (hG_pos : 1 ≤ edgeCount G) :
    let p : unitInterval := ⟨(m : ℝ) / (edgeCount G : ℝ), by positivity,
      (div_le_one (Nat.cast_pos.mpr hG_pos)).mpr (Nat.cast_le.mpr hm)⟩
    (1 / 2 : ℝ) * (subgraphUniform G m).real {H : SimpleGraph V | ¬ P H} ≤
      (subgraphBinomial G p).real {H : SimpleGraph V | ¬ P H} := by
  classical
  intro p
  have _ := isProbabilityMeasure_subgraphBinomial G p
  have _ := isProbabilityMeasure_edgeOrderMeasure G
  have hmono_k : ∀ k : ℕ, k ≤ m →
      (subgraphUniform G m).real {H : SimpleGraph V | ¬ P H} ≤
        (subgraphUniform G k).real {H : SimpleGraph V | ¬ P H} := by
    intro k hkm
    rw [← map_edgeOrderMeasure_processGraph G hm,
      ← map_edgeOrderMeasure_processGraph G (hkm.trans hm)]
    rw [measureReal_def, Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
      measureReal_def, Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
      ← measureReal_def, ← measureReal_def]
    refine measureReal_mono (fun σ hσ ↦ ?_) (measure_ne_top _ _)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hσ ⊢
    exact fun hPk ↦ hσ (hP (processGraph_mono G σ hkm) hPk)
  let badLeM : Finset (SimpleGraph V) :=
    (Finset.Iic m).biUnion fun k ↦
      (Finset.univ : Finset (SimpleGraph V)).filter fun H ↦ H ≤ G ∧ edgeCount H = k ∧ ¬ P H
  have hbad_sub_G : ∀ H ∈ badLeM, H ≤ G := by
    intro H hH
    rcases Finset.mem_biUnion.mp hH with ⟨k, _, hHk⟩
    exact (Finset.mem_filter.mp hHk).2.1
  have hbad_sub_notP : (badLeM : Set (SimpleGraph V)) ⊆ {H : SimpleGraph V | ¬ P H} := by
    intro H hH
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hH) with ⟨k, _, hHk⟩
    exact (Finset.mem_filter.mp hHk).2.2.2
  have hsum_Iic_le :
      (subgraphUniform G m).real {H : SimpleGraph V | ¬ P H} *
          Bin(edgeCount G, p).real (Set.Iic m) ≤
        (subgraphBinomial G p).real {H : SimpleGraph V | ¬ P H} := by
    rw [binomial_real_Iic_eq_sum (edgeCount G) m p, Nat.range_succ_eq_Iic, Finset.mul_sum]
    calc
      ∑ k ∈ Finset.Iic m,
          (subgraphUniform G m).real {H : SimpleGraph V | ¬ P H} *
            (((edgeCount G).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k))
          ≤ ∑ k ∈ Finset.Iic m,
              (subgraphUniform G k).real {H : SimpleGraph V | ¬ P H} *
                (((edgeCount G).choose k : ℝ) * (p : ℝ) ^ k *
                  (1 - (p : ℝ)) ^ (edgeCount G - k)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkm := Finset.mem_Iic.mp hk
            have hr := hmono_k k hkm
            have hp_nn : 0 ≤ (p : ℝ) := p.2.1
            have hq_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
            gcongr
      _ = ∑ H ∈ badLeM, (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) := by
            rw [Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦
              Finset.disjoint_left.mpr fun H h1 h2 ↦
                hne ((Finset.mem_filter.mp h1).2.2.1.symm.trans
                  (Finset.mem_filter.mp h2).2.2.1))]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkm := Finset.mem_Iic.mp hk
            have hch_pos : (0 : ℝ) < ((edgeCount G).choose k : ℝ) :=
              Nat.cast_pos.mpr (Nat.choose_pos (hkm.trans hm))
            rw [subgraphUniform_real_eq_card_div G (fun H ↦ ¬ P H)]
            have hconst : ∀ H ∈ (Finset.univ : Finset (SimpleGraph V)).filter
                (fun H ↦ H ≤ G ∧ edgeCount H = k ∧ ¬ P H),
                (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) =
                  (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k) := fun H hH ↦ by
              rw [(Finset.mem_filter.mp hH).2.2.1]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
            field_simp [hch_pos.ne']
            ac_rfl
      _ ≤ (subgraphBinomial G p).real (badLeM : Set (SimpleGraph V)) :=
            subgraphBinomial_real_subset_le G p badLeM hbad_sub_G
      _ ≤ (subgraphBinomial G p).real {H : SimpleGraph V | ¬ P H} :=
            measureReal_mono hbad_sub_notP (measure_ne_top _ _)
  have hhalf_le : (1 / 2 : ℝ) ≤ Bin(edgeCount G, p).real (Set.Iic m) := by
    by_cases hm0 : m = 0
    · subst hm0
      have hp0 : p = 0 := Subtype.ext (by simp [p])
      rw [hp0, binomial_real_Iic_eq_sum (edgeCount G) 0 0]
      simp
      norm_num
    · by_cases hmG : m = edgeCount G
      · subst hmG
        rw [binomial_real_Iic_eq_sum (edgeCount G) (edgeCount G) p, Nat.range_succ_eq_Iic,
          binomial_pmf_sum_one (edgeCount G) p]
        norm_num
      · exact (one_half_lt_binomial_real_Iic_of_eq_div
          (Nat.one_le_iff_ne_zero.mpr hm0) (lt_of_le_of_ne hm hmG) rfl).le
  have hu_nn : 0 ≤ (subgraphUniform G m).real {H : SimpleGraph V | ¬ P H} := measureReal_nonneg
  calc
    (1 / 2 : ℝ) * (subgraphUniform G m).real {H : SimpleGraph V | ¬ P H}
        ≤ Bin(edgeCount G, p).real (Set.Iic m) *
            (subgraphUniform G m).real {H : SimpleGraph V | ¬ P H} := by gcongr
    _ = (subgraphUniform G m).real {H : SimpleGraph V | ¬ P H} *
          Bin(edgeCount G, p).real (Set.Iic m) := by ring
    _ ≤ (subgraphBinomial G p).real {H : SimpleGraph V | ¬ P H} := hsum_Iic_le

/-- Antitone counterpart: for any monotone decreasing graph property `P` and `m ≤ e(G)` with
`p = m / e(G)`, `(1 / 2) * ℙ(G_m ∉ P) ≤ ℙ(G_p ∉ P)`. -/
theorem half_uniform_not_mem_le_binomial_not_mem_antitone (G : SimpleGraph V)
    {P : SimpleGraph V → Prop} (hP : Antitone P)
    {m : ℕ} (hm : m ≤ edgeCount G) (hG_pos : 1 ≤ edgeCount G) :
    let p : unitInterval := ⟨(m : ℝ) / (edgeCount G : ℝ), by positivity,
      (div_le_one (Nat.cast_pos.mpr hG_pos)).mpr (Nat.cast_le.mpr hm)⟩
    (1 / 2 : ℝ) * (subgraphUniform G m).real {H : SimpleGraph V | ¬ P H} ≤
      (subgraphBinomial G p).real {H : SimpleGraph V | ¬ P H} := by
  classical
  intro p
  have _ := isProbabilityMeasure_subgraphBinomial G p
  have hmono_k : ∀ k : ℕ, m ≤ k → k ≤ edgeCount G →
      (subgraphUniform G m).real {H : SimpleGraph V | ¬ P H} ≤
        (subgraphUniform G k).real {H : SimpleGraph V | ¬ P H} := by
    intro k hkm hkG
    have _ := isProbabilityMeasure_edgeOrderMeasure G
    have : Countable V := inferInstance
    rw [← map_edgeOrderMeasure_processGraph G hm,
      ← map_edgeOrderMeasure_processGraph G hkG]
    rw [measureReal_def, Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
      measureReal_def, Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
      ← measureReal_def, ← measureReal_def]
    refine measureReal_mono (fun σ hσ ↦ ?_) (measure_ne_top _ _)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hσ ⊢
    exact fun hPk ↦ hσ (hP (processGraph_mono G σ hkm) hPk)
  let badGeM : Finset (SimpleGraph V) :=
    (Finset.Icc m (edgeCount G)).biUnion fun k ↦
      (Finset.univ : Finset (SimpleGraph V)).filter fun H ↦ H ≤ G ∧ edgeCount H = k ∧ ¬ P H
  have hbad_sub_G : ∀ H ∈ badGeM, H ≤ G := by
    intro H hH
    rcases Finset.mem_biUnion.mp hH with ⟨k, _, hHk⟩
    exact (Finset.mem_filter.mp hHk).2.1
  have hbad_sub_notP : (badGeM : Set (SimpleGraph V)) ⊆ {H : SimpleGraph V | ¬ P H} := by
    intro H hH
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hH) with ⟨k, _, hHk⟩
    exact (Finset.mem_filter.mp hHk).2.2.2
  have hsum_Ici_le :
      (subgraphUniform G m).real {H : SimpleGraph V | ¬ P H} *
          Bin(edgeCount G, p).real (Set.Ici m) ≤
        (subgraphBinomial G p).real {H : SimpleGraph V | ¬ P H} := by
    have hIci_eq : Bin(edgeCount G, p).real (Set.Ici m) =
        ∑ k ∈ Finset.Icc m (edgeCount G),
          ((edgeCount G).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k) := by
      change Bin(edgeCount G, p).real {k | m ≤ k} = _
      rw [TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta p,
        ← TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta p]
    rw [hIci_eq, Finset.mul_sum]
    calc
      ∑ k ∈ Finset.Icc m (edgeCount G),
          (subgraphUniform G m).real {H : SimpleGraph V | ¬ P H} *
            (((edgeCount G).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k))
          ≤ ∑ k ∈ Finset.Icc m (edgeCount G),
              (subgraphUniform G k).real {H : SimpleGraph V | ¬ P H} *
                (((edgeCount G).choose k : ℝ) * (p : ℝ) ^ k *
                  (1 - (p : ℝ)) ^ (edgeCount G - k)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rcases Finset.mem_Icc.mp hk with ⟨hmk, hkG⟩
            have hr := hmono_k k hmk hkG
            have hp_nn : 0 ≤ (p : ℝ) := p.2.1
            have hq_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
            gcongr
      _ = ∑ H ∈ badGeM, (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) := by
            rw [Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦
              Finset.disjoint_left.mpr fun H h1 h2 ↦
                hne ((Finset.mem_filter.mp h1).2.2.1.symm.trans
                  (Finset.mem_filter.mp h2).2.2.1))]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rcases Finset.mem_Icc.mp hk with ⟨_, hkG⟩
            have hch_pos : (0 : ℝ) < ((edgeCount G).choose k : ℝ) :=
              Nat.cast_pos.mpr (Nat.choose_pos hkG)
            rw [subgraphUniform_real_eq_card_div G (fun H ↦ ¬ P H)]
            have hconst : ∀ H ∈ (Finset.univ : Finset (SimpleGraph V)).filter
                (fun H ↦ H ≤ G ∧ edgeCount H = k ∧ ¬ P H),
                (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) =
                  (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k) := fun H hH ↦ by
              rw [(Finset.mem_filter.mp hH).2.2.1]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
            field_simp [hch_pos.ne']
            ac_rfl
      _ ≤ (subgraphBinomial G p).real (badGeM : Set (SimpleGraph V)) :=
            subgraphBinomial_real_subset_le G p badGeM hbad_sub_G
      _ ≤ (subgraphBinomial G p).real {H : SimpleGraph V | ¬ P H} :=
            measureReal_mono hbad_sub_notP (measure_ne_top _ _)
  have hhalf_le : (1 / 2 : ℝ) ≤ Bin(edgeCount G, p).real (Set.Ici m) := by
    by_cases hm0 : m = 0
    · subst hm0
      have hall : (Set.Ici 0 : Set ℕ) = Set.univ := Set.Ici_bot
      rw [hall, probReal_univ]; norm_num
    · by_cases hmG : m = edgeCount G
      · subst hmG
        have hp1 : (p : ℝ) = 1 := by
          dsimp [p]
          exact div_self ((Nat.cast_ne_zero (R := ℝ)).mpr (by omega))
        have htail1 : Bin(edgeCount G, p).real (Set.Ici (edgeCount G)) = 1 := by
          change Bin(edgeCount G, p).real {k | edgeCount G ≤ k} = 1
          rw [TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta p,
            ← TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta p]
          simp [hp1]
        rw [htail1]; norm_num
      · exact (one_half_lt_binomial_real_Ici_of_eq_div
          (Nat.one_le_iff_ne_zero.mpr hm0) (lt_of_le_of_ne hm hmG) rfl).le
  have hu_nn : 0 ≤ (subgraphUniform G m).real {H : SimpleGraph V | ¬ P H} := measureReal_nonneg
  calc
    (1 / 2 : ℝ) * (subgraphUniform G m).real {H : SimpleGraph V | ¬ P H}
        ≤ Bin(edgeCount G, p).real (Set.Ici m) *
            (subgraphUniform G m).real {H : SimpleGraph V | ¬ P H} := by gcongr
    _ = (subgraphUniform G m).real {H : SimpleGraph V | ¬ P H} *
          Bin(edgeCount G, p).real (Set.Ici m) := by ring
    _ ≤ (subgraphBinomial G p).real {H : SimpleGraph V | ¬ P H} := hsum_Ici_le

/-- **Proposition 2.1 (Model equivalence `G_p → G_m`, monotone case)**: If `P` is monotone
increasing and `G_p ∈ P` whp with `p = m / e(G)`, then `G_m ∈ P` whp. -/
theorem whp_uniform_of_whp_binomial {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (P : ∀ n, SimpleGraph (V n) → Prop)
    (hP : ∀ n, Monotone (P n)) (m : ℕ → ℕ)
    (hG_pos : ∀ᶠ n in atTop, 1 ≤ edgeCount (G n))
    (hm : ∀ᶠ n in atTop, m n ≤ edgeCount (G n))
    (hwhp : Whp (fun n ↦ subgraphBinomial (G n)
        ⟨min ((m n : ℝ) / (edgeCount (G n) : ℝ)) 1,
          Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩)
      (fun n ↦ {H : SimpleGraph (V n) | P n H})) :
    Whp (fun n ↦ subgraphUniform (G n) (m n)) (fun n ↦ {H : SimpleGraph (V n) | P n H}) := by
  let p : ∀ n, unitInterval := fun n ↦
    ⟨min ((m n : ℝ) / (edgeCount (G n) : ℝ)) 1,
      Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩
  have hlower : Tendsto
      (fun n ↦ 1 - 2 * (1 - (subgraphBinomial (G n) (p n)).real {H | P n H}))
      atTop (nhds 1) := by
    have h0 : Tendsto (fun n ↦ 1 - (subgraphBinomial (G n) (p n)).real {H | P n H})
        atTop (nhds (1 - 1)) := tendsto_const_nhds.sub hwhp
    rw [sub_self] at h0
    have h1 : Tendsto
        (fun n ↦ (1 : ℝ) - 2 * (1 - (subgraphBinomial (G n) (p n)).real {H | P n H}))
        atTop (nhds ((1 : ℝ) - 2 * 0)) := tendsto_const_nhds.sub (h0.const_mul (2 : ℝ))
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [hG_pos, hm] with n hGn hmn
    have _ := isProbabilityMeasure_subgraphUniform hmn
    have _ := isProbabilityMeasure_subgraphBinomial (G n) (p n)
    have : Countable (V n) := inferInstance
    have hdiv_le : (m n : ℝ) / (edgeCount (G n) : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hGn)).mpr (Nat.cast_le.mpr hmn)
    have hp_eq : p n = ⟨(m n : ℝ) / (edgeCount (G n) : ℝ),
        Set.mem_Icc.mpr ⟨by positivity, hdiv_le⟩⟩ :=
      Subtype.ext (min_eq_left hdiv_le)
    have hsand := half_uniform_not_mem_le_binomial_not_mem (G n) (hP n) hmn hGn
    rw [← hp_eq] at hsand
    have hc_u : (subgraphUniform (G n) (m n)).real {H | ¬ P n H} =
        1 - (subgraphUniform (G n) (m n)).real {H | P n H} := by
      have hcompl : {H : SimpleGraph (V n) | ¬ P n H} = {H : SimpleGraph (V n) | P n H}ᶜ := rfl
      rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    have hc_b : (subgraphBinomial (G n) (p n)).real {H | ¬ P n H} =
        1 - (subgraphBinomial (G n) (p n)).real {H | P n H} := by
      have hcompl : {H : SimpleGraph (V n) | ¬ P n H} = {H : SimpleGraph (V n) | P n H}ᶜ := rfl
      rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    linarith
  · filter_upwards [hm] with n _
    have _ := isProbabilityMeasure_subgraphUniform ‹_›
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

/-- **Proposition 2.1 (Model equivalence `G_p → G_m`, antitone case)**: If `P` is monotone
decreasing and `G_p ∈ P` whp with `p = m / e(G)`, then `G_m ∈ P` whp. -/
theorem whp_uniform_of_whp_binomial_antitone {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (P : ∀ n, SimpleGraph (V n) → Prop)
    (hP : ∀ n, Antitone (P n)) (m : ℕ → ℕ)
    (hG_pos : ∀ᶠ n in atTop, 1 ≤ edgeCount (G n))
    (hm : ∀ᶠ n in atTop, m n ≤ edgeCount (G n))
    (hwhp : Whp (fun n ↦ subgraphBinomial (G n)
        ⟨min ((m n : ℝ) / (edgeCount (G n) : ℝ)) 1,
          Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩)
      (fun n ↦ {H : SimpleGraph (V n) | P n H})) :
    Whp (fun n ↦ subgraphUniform (G n) (m n)) (fun n ↦ {H : SimpleGraph (V n) | P n H}) := by
  let p : ∀ n, unitInterval := fun n ↦
    ⟨min ((m n : ℝ) / (edgeCount (G n) : ℝ)) 1,
      Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩
  have hlower : Tendsto
      (fun n ↦ 1 - 2 * (1 - (subgraphBinomial (G n) (p n)).real {H | P n H}))
      atTop (nhds 1) := by
    have h0 : Tendsto (fun n ↦ 1 - (subgraphBinomial (G n) (p n)).real {H | P n H})
        atTop (nhds (1 - 1)) := tendsto_const_nhds.sub hwhp
    rw [sub_self] at h0
    have h1 : Tendsto
        (fun n ↦ (1 : ℝ) - 2 * (1 - (subgraphBinomial (G n) (p n)).real {H | P n H}))
        atTop (nhds ((1 : ℝ) - 2 * 0)) := tendsto_const_nhds.sub (h0.const_mul (2 : ℝ))
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [hG_pos, hm] with n hGn hmn
    have _ := isProbabilityMeasure_subgraphUniform hmn
    have _ := isProbabilityMeasure_subgraphBinomial (G n) (p n)
    have : Countable (V n) := inferInstance
    have hdiv_le : (m n : ℝ) / (edgeCount (G n) : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hGn)).mpr (Nat.cast_le.mpr hmn)
    have hp_eq : p n = ⟨(m n : ℝ) / (edgeCount (G n) : ℝ),
        Set.mem_Icc.mpr ⟨by positivity, hdiv_le⟩⟩ :=
      Subtype.ext (min_eq_left hdiv_le)
    have hsand := half_uniform_not_mem_le_binomial_not_mem_antitone (G n) (hP n) hmn hGn
    rw [← hp_eq] at hsand
    have hc_u : (subgraphUniform (G n) (m n)).real {H | ¬ P n H} =
        1 - (subgraphUniform (G n) (m n)).real {H | P n H} := by
      have hcompl : {H : SimpleGraph (V n) | ¬ P n H} = {H : SimpleGraph (V n) | P n H}ᶜ := rfl
      rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    have hc_b : (subgraphBinomial (G n) (p n)).real {H | ¬ P n H} =
        1 - (subgraphBinomial (G n) (p n)).real {H | P n H} := by
      have hcompl : {H : SimpleGraph (V n) | ¬ P n H} = {H : SimpleGraph (V n) | P n H}ᶜ := rfl
      rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    linarith
  · filter_upwards [hm] with n _
    have _ := isProbabilityMeasure_subgraphUniform ‹_›
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

/-! ### 3. Monotonicity Transfer to `G_{τ_2}` (Corollary 3.2) -/

/-- **Corollary 3.2 (`cor:monotonicity`, monotone decreasing case)**: If `𝒫` is a monotone
decreasing graph property, `τ_2(G_n) ≤ m^+_n` whp with `m^+_n ≤ e(G_n)` and
`p^+_n = m^+_n / e(G_n)`, and `G_{p^+_n} ∈ 𝒫` whp, then `G_{τ_2} ∈ 𝒫` whp. -/
theorem whp_processGraph_tauTwo_of_antitone {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (pPlus : ℕ → unitInterval) (mPlus : ℕ → ℕ)
    (Q : ∀ n, SimpleGraph (V n) → Prop)
    (hQ : ∀ n, Antitone (Q n))
    (hG_pos : ∀ᶠ n in atTop, 1 ≤ edgeCount (G n))
    (hm_le : ∀ᶠ n in atTop, mPlus n ≤ edgeCount (G n))
    (hp_eq : ∀ᶠ n in atTop, (pPlus n : ℝ) = (mPlus n : ℝ) / (edgeCount (G n) : ℝ))
    (htau_le : Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | tauTwo (G n) σ ≤ mPlus n}))
    (hGp : Whp (fun n ↦ subgraphBinomial (G n) (pPlus n))
      (fun n ↦ {H : SimpleGraph (V n) | Q n H})) :
    Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | Q n (processGraph (G n) σ (tauTwo (G n) σ))}) := by
  have hGp' : Whp (fun n ↦ subgraphBinomial (G n)
      ⟨min ((mPlus n : ℝ) / (edgeCount (G n) : ℝ)) 1,
        Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩)
      (fun n ↦ {H : SimpleGraph (V n) | Q n H}) := by
    refine hGp.congr' ?_
    filter_upwards [hp_eq] with n hpn
    have hmin : pPlus n =
        ⟨min ((mPlus n : ℝ) / (edgeCount (G n) : ℝ)) 1,
          Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩ := by
      apply Subtype.ext
      have hle1 : (mPlus n : ℝ) / (edgeCount (G n) : ℝ) ≤ 1 := hpn ▸ (pPlus n).2.2
      exact hpn.trans (min_eq_left hle1).symm
    rw [hmin]
  have hGm : Whp (fun n ↦ subgraphUniform (G n) (mPlus n))
      (fun n ↦ {H : SimpleGraph (V n) | Q n H}) :=
    whp_uniform_of_whp_binomial_antitone G Q hQ mPlus hG_pos hm_le hGp'
  have hproc_m : Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | Q n (processGraph (G n) σ (mPlus n))}) := by
    refine hGm.congr' ?_
    filter_upwards [hm_le] with n hn
    have : Countable (V n) := inferInstance
    rw [← map_edgeOrderMeasure_processGraph (G n) hn, measureReal_def,
      Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
      ← measureReal_def]
    rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n ↦
      (edgeOrderMeasure (G n)).real {σ | tauTwo (G n) σ ≤ mPlus n} +
      (edgeOrderMeasure (G n)).real {σ | Q n (processGraph (G n) σ (mPlus n))} - 1)
    ?_ tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ by
      have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  · have := (htau_le.add hproc_m).sub_const (1 : ℝ)
    norm_num at this
    exact this
  · refine Eventually.of_forall fun n ↦ ?_
    have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
    let S₁ : Set (Equiv.Perm (edgeFin (G n))) := {σ | tauTwo (G n) σ ≤ mPlus n}
    let S₂ : Set (Equiv.Perm (edgeFin (G n))) := {σ | Q n (processGraph (G n) σ (mPlus n))}
    have hsub : S₁ ∩ S₂ ⊆ {σ | Q n (processGraph (G n) σ (tauTwo (G n) σ))} := by
      intro σ ⟨ht, hQm⟩
      exact hQ n (processGraph_mono (G n) σ ht) hQm
    have hadd := measureReal_inter_add_sdiff (μ := edgeOrderMeasure (G n)) (s := S₁) (t := S₂)
      (Set.toFinite _).measurableSet
    have hdiff_le : (edgeOrderMeasure (G n)).real (S₁ \ S₂) ≤
        (edgeOrderMeasure (G n)).real S₂ᶜ :=
      measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _)
    have hcompl := measureReal_add_measureReal_compl (μ := edgeOrderMeasure (G n)) (s := S₂)
      (Set.toFinite _).measurableSet
    rw [probReal_univ] at hcompl
    have hmono_sub : (edgeOrderMeasure (G n)).real (S₁ ∩ S₂) ≤
        (edgeOrderMeasure (G n)).real {σ | Q n (processGraph (G n) σ (tauTwo (G n) σ))} :=
      measureReal_mono hsub (measure_ne_top _ _)
    dsimp only [S₁, S₂] at hadd hdiff_le hcompl hmono_sub
    linarith

/-- **Corollary 3.2 (`cor:monotonicity`, monotone increasing case)**: If `𝒫` is a monotone
increasing graph property, `m^-_n ≤ τ_2(G_n)` whp with `m^-_n ≤ e(G_n)` and
`p^-_n = m^-_n / e(G_n)`, and `G_{p^-_n} ∈ 𝒫` whp, then `G_{τ_2} ∈ 𝒫` whp. -/
theorem whp_processGraph_tauTwo_of_monotone {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (pMinus : ℕ → unitInterval) (mMinus : ℕ → ℕ)
    (Q : ∀ n, SimpleGraph (V n) → Prop)
    (hQ : ∀ n, Monotone (Q n))
    (hG_pos : ∀ᶠ n in atTop, 1 ≤ edgeCount (G n))
    (hm_le : ∀ᶠ n in atTop, mMinus n ≤ edgeCount (G n))
    (hp_eq : ∀ᶠ n in atTop, (pMinus n : ℝ) = (mMinus n : ℝ) / (edgeCount (G n) : ℝ))
    (htau_ge : Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | mMinus n ≤ tauTwo (G n) σ}))
    (hGp : Whp (fun n ↦ subgraphBinomial (G n) (pMinus n))
      (fun n ↦ {H : SimpleGraph (V n) | Q n H})) :
    Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | Q n (processGraph (G n) σ (tauTwo (G n) σ))}) := by
  have hGp' : Whp (fun n ↦ subgraphBinomial (G n)
      ⟨min ((mMinus n : ℝ) / (edgeCount (G n) : ℝ)) 1,
        Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩)
      (fun n ↦ {H : SimpleGraph (V n) | Q n H}) := by
    refine hGp.congr' ?_
    filter_upwards [hp_eq] with n hpn
    have hmin : pMinus n =
        ⟨min ((mMinus n : ℝ) / (edgeCount (G n) : ℝ)) 1,
          Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩ := by
      apply Subtype.ext
      have hle1 : (mMinus n : ℝ) / (edgeCount (G n) : ℝ) ≤ 1 := hpn ▸ (pMinus n).2.2
      exact hpn.trans (min_eq_left hle1).symm
    rw [hmin]
  have hGm : Whp (fun n ↦ subgraphUniform (G n) (mMinus n))
      (fun n ↦ {H : SimpleGraph (V n) | Q n H}) :=
    whp_uniform_of_whp_binomial G Q hQ mMinus hG_pos hm_le hGp'
  have hproc_m : Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | Q n (processGraph (G n) σ (mMinus n))}) := by
    refine hGm.congr' ?_
    filter_upwards [hm_le] with n hn
    have : Countable (V n) := inferInstance
    rw [← map_edgeOrderMeasure_processGraph (G n) hn, measureReal_def,
      Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
      ← measureReal_def]
    rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n ↦
      (edgeOrderMeasure (G n)).real {σ | mMinus n ≤ tauTwo (G n) σ} +
      (edgeOrderMeasure (G n)).real {σ | Q n (processGraph (G n) σ (mMinus n))} - 1)
    ?_ tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ by
      have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  · have := (htau_ge.add hproc_m).sub_const (1 : ℝ)
    norm_num at this
    exact this
  · refine Eventually.of_forall fun n ↦ ?_
    have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
    let S₁ : Set (Equiv.Perm (edgeFin (G n))) := {σ | mMinus n ≤ tauTwo (G n) σ}
    let S₂ : Set (Equiv.Perm (edgeFin (G n))) := {σ | Q n (processGraph (G n) σ (mMinus n))}
    have hsub : S₁ ∩ S₂ ⊆ {σ | Q n (processGraph (G n) σ (tauTwo (G n) σ))} := by
      intro σ ⟨ht, hQm⟩
      exact hQ n (processGraph_mono (G n) σ ht) hQm
    have hadd := measureReal_inter_add_sdiff (μ := edgeOrderMeasure (G n)) (s := S₁) (t := S₂)
      (Set.toFinite _).measurableSet
    have hdiff_le : (edgeOrderMeasure (G n)).real (S₁ \ S₂) ≤
        (edgeOrderMeasure (G n)).real S₂ᶜ :=
      measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _)
    have hcompl := measureReal_add_measureReal_compl (μ := edgeOrderMeasure (G n)) (s := S₂)
      (Set.toFinite _).measurableSet
    rw [probReal_univ] at hcompl
    have hmono_sub : (edgeOrderMeasure (G n)).real (S₁ ∩ S₂) ≤
        (edgeOrderMeasure (G n)).real {σ | Q n (processGraph (G n) σ (tauTwo (G n) σ))} :=
      measureReal_mono hsub (measure_ne_top _ _)
    dsimp only [S₁, S₂] at hadd hdiff_le hcompl hmono_sub
    linarith

end ModelEquivalence

/-! ### 4. Monotone Coupling for Binomial Random Subgraphs (`G_p`) -/

section MonotoneCouplingGp

private lemma powerset_insert_weighted_sum {α : Type*} [DecidableEq α] {a : α} {F : Finset α}
    (ha : a ∉ F) (u : Finset α → ℝ) (p : ℝ) :
    ∑ B ∈ (insert a F).powerset, u B * p ^ #B * (1 - p) ^ (#(insert a F) - #B) =
      ∑ A ∈ F.powerset, ((1 - p) * u A + p * u (insert a A)) *
        p ^ #A * (1 - p) ^ (#F - #A) := by
  have hdisj : Disjoint F.powerset (F.powerset.image (insert a)) :=
    Finset.disjoint_left.mpr fun B hBF hBimg ↦ by
      rcases Finset.mem_image.mp hBimg with ⟨A, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hBF (Finset.mem_insert_self a A))
  have hinj : Set.InjOn (insert a) (F.powerset : Set (Finset α)) := fun A₁ h1 A₂ h2 heq ↦ by
    have ha₁ : a ∉ A₁ := fun h ↦ ha (Finset.mem_powerset.mp h1 h)
    have ha₂ : a ∉ A₂ := fun h ↦ ha (Finset.mem_powerset.mp h2 h)
    rw [← Finset.erase_insert ha₁, heq, Finset.erase_insert ha₂]
  rw [Finset.powerset_insert F a, Finset.sum_union hdisj, Finset.sum_image hinj,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAF : A ⊆ F := Finset.mem_powerset.mp hA
  have haA : a ∉ A := fun h ↦ ha (hAF h)
  have hcard_F : #(insert a F) = #F + 1 := Finset.card_insert_of_notMem ha
  have hcard_A : #(insert a A) = #A + 1 := Finset.card_insert_of_notMem haA
  have hcard_le : #A ≤ #F := Finset.card_le_card hAF
  have h1 : #(insert a F) - #A = (#F - #A) + 1 := by omega
  have h2 : #(insert a F) - #(insert a A) = #F - #A := by omega
  rw [h1, h2, hcard_A, pow_succ, pow_succ]
  ring

private lemma finset_powerset_sum_mono {α : Type*} (F : Finset α) (u : Finset α → ℝ)
    (hu_nn : ∀ A ⊆ F, 0 ≤ u A) (hu_mono : ∀ A ⊆ F, ∀ B ⊆ F, A ⊆ B → u A ≤ u B)
    {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) (hp : p₂ ≤ p₁) (hp₁ : p₁ ≤ 1) :
    ∑ A ∈ F.powerset, u A * p₂ ^ #A * (1 - p₂) ^ (#F - #A) ≤
      ∑ A ∈ F.powerset, u A * p₁ ^ #A * (1 - p₁) ^ (#F - #A) := by
  classical
  have hq1_nn : 0 ≤ 1 - p₁ := sub_nonneg.mpr hp₁
  have hp1_nn : 0 ≤ p₁ := hp₂.trans hp
  have hq2_nn : 0 ≤ 1 - p₂ := sub_nonneg.mpr (hp.trans hp₁)
  induction F using Finset.induction_on generalizing u with
  | empty => simp
  | @insert a F' ha ih =>
    rw [powerset_insert_weighted_sum ha u p₂, powerset_insert_weighted_sum ha u p₁]
    let v₁ : Finset α → ℝ := fun A ↦ (1 - p₁) * u A + p₁ * u (insert a A)
    have hstep : ∑ A ∈ F'.powerset, ((1 - p₂) * u A + p₂ * u (insert a A)) *
          p₂ ^ #A * (1 - p₂) ^ (#F' - #A) ≤
        ∑ A ∈ F'.powerset, v₁ A * p₂ ^ #A * (1 - p₂) ^ (#F' - #A) := by
      refine Finset.sum_le_sum fun A hA ↦ ?_
      have hAF := Finset.mem_powerset.mp hA
      have hu_le : u A ≤ u (insert a A) := hu_mono A (hAF.trans (Finset.subset_insert a F'))
        (insert a A) (Finset.insert_subset_insert a hAF) (Finset.subset_insert a A)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (by positivity)
      dsimp only [v₁]; nlinarith only [hp, hu_le]
    refine hstep.trans (ih v₁ (fun A hAF ↦ ?_) (fun A hAF B hBF hAB ↦ ?_))
    · have h1 := hu_nn A (hAF.trans (Finset.subset_insert a F'))
      have h2 := hu_nn (insert a A) (Finset.insert_subset_insert a hAF)
      dsimp only [v₁]; positivity
    · have h1 := hu_mono A (hAF.trans (Finset.subset_insert a F'))
        B (hBF.trans (Finset.subset_insert a F')) hAB
      have h2 := hu_mono (insert a A) (Finset.insert_subset_insert a hAF)
        (insert a B) (Finset.insert_subset_insert a hBF) (Finset.insert_subset_insert a hAB)
      dsimp only [v₁]; nlinarith only [hq1_nn, hp1_nn, h1, h2]

private lemma subgraphBinomial_real_eq_powerset_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) (p : unitInterval) (Q : SimpleGraph V → Prop) [DecidablePred Q] :
    (subgraphBinomial G p).real {H : SimpleGraph V | Q H} =
      ∑ E ∈ (edgeFin G).powerset,
        (if Q (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) then (1 : ℝ) else 0) *
          (p : ℝ) ^ #E * (1 - (p : ℝ)) ^ (#(edgeFin G) - #E) := by
  classical
  have : Countable V := inferInstance
  have _ := isProbabilityMeasure_subgraphBinomial G p
  let allSub : Finset (SimpleGraph V) := Finset.univ.filter fun H ↦ H ≤ G
  have hfrom_sub : ∀ E ⊆ edgeFin G, SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) ≤ G ∧
      edgeFin (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) = E := fun E hEG ↦ by
    refine ⟨fun u v h ↦ ?_, ?_⟩
    · rw [SimpleGraph.fromEdgeSet_adj] at h
      exact mem_edgeFin_iff.mp (hEG h.1)
    · ext e
      simp only [mem_edgeFin_iff, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
      exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, G.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp (hEG he))⟩⟩
  have hfrom_self : ∀ H : SimpleGraph V,
      SimpleGraph.fromEdgeSet (edgeFin H : Set (Sym2 V)) = H := fun H ↦ by
    ext u v
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨fun ⟨he, _⟩ ↦ mem_edgeFin_iff.mp (Finset.mem_coe.mp he),
      fun hadj ↦ ⟨Finset.mem_coe.mpr (mem_edgeFin_iff.mpr hadj), H.ne_of_adj hadj⟩⟩
  have hbij_sum : ∀ f : Finset (Sym2 V) → ℝ,
      ∑ H ∈ allSub, f (edgeFin H) = ∑ E ∈ (edgeFin G).powerset, f E := fun f ↦
    Finset.sum_bij (fun H _ ↦ edgeFin H)
      (fun H hH ↦ Finset.mem_powerset.mpr (edgeFin_mono (Finset.mem_filter.mp hH).2))
      (fun H₁ _ H₂ _ h ↦ by rw [← hfrom_self H₁, ← hfrom_self H₂, h])
      (fun E hE ↦ let he := hfrom_sub E (Finset.mem_powerset.mp hE)
        ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.1⟩, he.2⟩)
      (fun _ _ ↦ rfl)
  have htot_one : (subgraphBinomial G p).real (allSub : Set (SimpleGraph V)) = 1 := by
    rw [subgraphBinomial_real_eq_sum G p allSub (fun _ hH ↦ (Finset.mem_filter.mp hH).2)]
    simp_rw [edgeCount_def]
    rw [hbij_sum (fun E ↦ (p : ℝ) ^ #E * (1 - (p : ℝ)) ^ (#(edgeFin G) - #E)),
      ← Finset.sum_fiberwise_of_maps_to (s := (edgeFin G).powerset) (t := Finset.Iic #(edgeFin G))
        (g := Finset.card)
        (fun E hE ↦ Finset.mem_Iic.mpr (Finset.card_le_card (Finset.mem_powerset.mp hE)))
        (fun E ↦ (p : ℝ) ^ #E * (1 - (p : ℝ)) ^ (#(edgeFin G) - #E))]
    have hterm : ∀ k ∈ Finset.Iic #(edgeFin G),
        ∑ E ∈ (edgeFin G).powerset.filter (fun E ↦ #E = k),
          (p : ℝ) ^ #E * (1 - (p : ℝ)) ^ (#(edgeFin G) - #E) =
        ((#(edgeFin G)).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (#(edgeFin G) - k) := by
      intro k _
      have hpc : (edgeFin G).powerset.filter (fun E ↦ #E = k) = (edgeFin G).powersetCard k := by
        ext E; simp [Finset.mem_powersetCard]
      rw [Finset.sum_congr rfl (fun E hE ↦ by rw [(Finset.mem_filter.mp hE).2]),
        Finset.sum_const, nsmul_eq_mul, hpc, Finset.card_powersetCard]
      ring
    rw [Finset.sum_congr rfl hterm]
    exact binomial_pmf_sum_one #(edgeFin G) p
  have hmeas_eq : (subgraphBinomial G p).real {H : SimpleGraph V | Q H} =
      (subgraphBinomial G p).real
        ((allSub.filter fun H ↦ Q H : Finset (SimpleGraph V)) : Set (SimpleGraph V)) := by
    have h1 := measureReal_inter_add_sdiff (μ := subgraphBinomial G p)
      (s := {H : SimpleGraph V | Q H}) (t := (allSub : Set (SimpleGraph V)))
      (Set.toFinite _).measurableSet
    have hcompl0 : (subgraphBinomial G p).real ((allSub : Set (SimpleGraph V))ᶜ) = 0 := by
      rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, htot_one, sub_self]
    have hdiff0 : (subgraphBinomial G p).real
        ({H : SimpleGraph V | Q H} \ (allSub : Set (SimpleGraph V))) = 0 :=
      measureReal_mono_null (fun _ hH ↦ hH.2) hcompl0
    have hinter : ({H : SimpleGraph V | Q H} ∩ (allSub : Set (SimpleGraph V))) =
        ((allSub.filter fun H ↦ Q H : Finset (SimpleGraph V)) : Set (SimpleGraph V)) := by
      ext H; simp [and_comm]
    rw [hinter, hdiff0, add_zero] at h1
    exact h1.symm
  rw [hmeas_eq, subgraphBinomial_real_eq_sum G p (allSub.filter fun H ↦ Q H)
      (fun _ hH ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2),
    Finset.sum_filter]
  have hcongr : ∑ H ∈ allSub, (if Q H then
        (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) else 0) =
      ∑ H ∈ allSub,
        (if Q (SimpleGraph.fromEdgeSet (edgeFin H : Set (Sym2 V))) then (1 : ℝ) else 0) *
          (p : ℝ) ^ #(edgeFin H) * (1 - (p : ℝ)) ^ (#(edgeFin G) - #(edgeFin H)) := by
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    rw [hfrom_self, edgeCount_def, edgeCount_def]
    split_ifs <;> ring
  exact hcongr.trans (hbij_sum fun E ↦
    (if Q (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) then (1 : ℝ) else 0) *
      (p : ℝ) ^ #E * (1 - (p : ℝ)) ^ (#(edgeFin G) - #E))

/-- Stochastic domination of `subgraphBinomial G p` in the edge retention probability `p`:
for any monotone graph property `Q` and `p₂ ≤ p₁`, `ℙ(G_{p₂} ∈ Q) ≤ ℙ(G_{p₁} ∈ Q)`. -/
theorem subgraphBinomial_mono_of_monotone {V : Type*} [Finite V]
    (G : SimpleGraph V) {p₁ p₂ : unitInterval} (hp : (p₂ : ℝ) ≤ (p₁ : ℝ))
    {Q : SimpleGraph V → Prop} (hQ : Monotone Q) :
    (subgraphBinomial G p₂).real {H : SimpleGraph V | Q H} ≤
      (subgraphBinomial G p₁).real {H : SimpleGraph V | Q H} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [subgraphBinomial_real_eq_powerset_sum G p₂ Q, subgraphBinomial_real_eq_powerset_sum G p₁ Q]
  refine finset_powerset_sum_mono (edgeFin G)
    (fun E ↦ if Q (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) then (1 : ℝ) else 0)
    (fun _ _ ↦ by split_ifs <;> norm_num) (fun E₁ _ E₂ _ hE12 ↦ ?_) p₂.2.1 hp p₁.2.2
  split_ifs with h1 h2 h2
  · exact le_rfl
  · refine absurd (hQ (fun u v hadj ↦ ?_) h1) h2
    rw [SimpleGraph.fromEdgeSet_adj] at hadj ⊢
    exact ⟨hE12 hadj.1, hadj.2⟩
  · norm_num
  · exact le_rfl

/-- Anti-monotonicity of `p ↦ (subgraphBinomial G p).real {H | Q H}` for monotone decreasing
graph properties `Q`: for `p₁ ≤ p₂`, `ℙ(G_{p₂} ∈ Q) ≤ ℙ(G_{p₁} ∈ Q)`. -/
theorem subgraphBinomial_anti_of_antitone {V : Type*} [Finite V]
    (G : SimpleGraph V) {p₁ p₂ : unitInterval} (hp : (p₁ : ℝ) ≤ (p₂ : ℝ))
    {Q : SimpleGraph V → Prop} (hQ : Antitone Q) :
    (subgraphBinomial G p₂).real {H : SimpleGraph V | Q H} ≤
      (subgraphBinomial G p₁).real {H : SimpleGraph V | Q H} := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have _ := isProbabilityMeasure_subgraphBinomial G p₁
  have _ := isProbabilityMeasure_subgraphBinomial G p₂
  have hmono : Monotone (fun H : SimpleGraph V ↦ ¬ Q H) := fun _ _ hle hnot hQ2 ↦ hnot (hQ hle hQ2)
  have hle := subgraphBinomial_mono_of_monotone G hp hmono
  have hc1 := measureReal_add_measureReal_compl (μ := subgraphBinomial G p₁)
    (s := {H : SimpleGraph V | Q H}) (Set.toFinite _).measurableSet
  have hc2 := measureReal_add_measureReal_compl (μ := subgraphBinomial G p₂)
    (s := {H : SimpleGraph V | Q H}) (Set.toFinite _).measurableSet
  rw [probReal_univ] at hc1 hc2
  change (subgraphBinomial G p₁).real {H | Q H} +
    (subgraphBinomial G p₁).real {H | ¬ Q H} = 1 at hc1
  change (subgraphBinomial G p₂).real {H | Q H} +
    (subgraphBinomial G p₂).real {H | ¬ Q H} = 1 at hc2
  linarith

end MonotoneCouplingGp

end Papers.arxiv_2606_11992
