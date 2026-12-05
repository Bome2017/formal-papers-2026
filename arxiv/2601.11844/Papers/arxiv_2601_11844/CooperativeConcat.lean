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

public import Papers.arxiv_2601_11844.CooperativeSymm

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Cooperative Code Concatenation and `K!`-Fold Node-Symmetrization

Provides the finite indexed concatenation `concatCoopBlockCode` of `CoopBlockCode`s and the
`K!`-fold permutation-symmetrized concatenation `symmCoopBlockCode`, preserving power constraints
and bounding joint decoding error probability by `K! * code.errorProb` with uniform per-message
alphabet size `symmAlphabetCard L m`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-! ### 1. Finite Indexed Concatenation of `CoopBlockCode`s -/

private def prodFinEquiv {N : ℕ} (L : Fin N → ℕ) :
    (∀ i : Fin N, Fin (L i)) ≃ Fin (∏ i : Fin N, L i) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])

private def prodCoopMsgEquiv {K r N : ℕ} (L : Fin N → CoopMsgIdx K r → ℕ) :
    (∀ m : CoopMsgIdx K r, Fin (∏ i : Fin N, L i m)) ≃
      (∀ i : Fin N, ∀ m : CoopMsgIdx K r, Fin (L i m)) :=
  (Equiv.piCongrRight fun m ↦ (prodFinEquiv (fun i ↦ L i m)).symm).trans
    (Equiv.piComm fun m i ↦ Fin (L i m))

@[simp]
private lemma prodCoopMsgEquiv_apply {K r N : ℕ} (L : Fin N → CoopMsgIdx K r → ℕ)
    (msg : ∀ m : CoopMsgIdx K r, Fin (∏ i : Fin N, L i m)) (i : Fin N) (m : CoopMsgIdx K r) :
    prodCoopMsgEquiv L msg i m = (prodFinEquiv (fun j ↦ L j m)).symm (msg m) i := by
  rfl

private def concatSlotEquiv {N : ℕ} (n : Fin N → ℕ) :
    (Σ i : Fin N, Fin (n i)) ≃ Fin (∑ i : Fin N, n i) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])

private def slotEmb {N : ℕ} (n : Fin N → ℕ) (i : Fin N) :
    Fin (n i) ↪ Fin (∑ j : Fin N, n j) :=
  ⟨fun s ↦ concatSlotEquiv n ⟨i, s⟩,
    fun s₁ s₂ h ↦ by
      have h' := Sigma.ext_iff.mp ((concatSlotEquiv n).injective h)
      exact eq_of_heq h'.2⟩

private lemma slotEmb_ne {N : ℕ} (n : Fin N → ℕ) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (s₁ : Fin (n i₁)) (s₂ : Fin (n i₂)) : slotEmb n i₁ s₁ ≠ slotEmb n i₂ s₂ := by
  intro h
  have h' := Sigma.ext_iff.mp ((concatSlotEquiv n).injective h)
  exact hne h'.1

private lemma concatSlotEquiv_symm_slotEmb {N : ℕ} (n : Fin N → ℕ) (i : Fin N) (s : Fin (n i)) :
    (concatSlotEquiv n).symm (slotEmb n i s) = ⟨i, s⟩ :=
  (concatSlotEquiv n).symm_apply_apply ⟨i, s⟩

private lemma coopMsgMeasure_singleton_symm {K r : ℕ} (L : CoopMsgIdx K r → ℕ) (hL : ∀ m, 1 ≤ L m)
    (msg : ∀ m : CoopMsgIdx K r, Fin (L m)) :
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

private lemma coopMsgMeasure_map_prodCoopMsgEquiv_coord {K r N : ℕ}
    (L : Fin N → CoopMsgIdx K r → ℕ) (hL : ∀ i m, 1 ≤ L i m) (i : Fin N) :
    have hL_prod : ∀ m, 1 ≤ ∏ j : Fin N, L j m :=
      fun m ↦ Finset.prod_pos fun j _ ↦ Nat.succ_le_iff.mp (hL j m)
    (coopMsgMeasure (fun m ↦ ∏ j : Fin N, L j m) hL_prod).map
        (fun msg m ↦ prodCoopMsgEquiv L msg i m) =
      coopMsgMeasure (L i) (hL i) := by
  intro hL_prod
  let _ : IsProbabilityMeasure (coopMsgMeasure (fun m ↦ ∏ j : Fin N, L j m) hL_prod) :=
    isProbabilityMeasure_coopMsgMeasure _ hL_prod
  let _ : ∀ j : Fin N, IsProbabilityMeasure (coopMsgMeasure (L j) (hL j)) :=
    fun j ↦ isProbabilityMeasure_coopMsgMeasure _ (hL j)
  have hpi :
      (coopMsgMeasure (fun m ↦ ∏ j : Fin N, L j m) hL_prod).map (prodCoopMsgEquiv L) =
        Measure.pi fun j : Fin N ↦ coopMsgMeasure (L j) (hL j) := by
    have hsing : ∀ v : (∀ j : Fin N, ∀ m : CoopMsgIdx K r, Fin (L j m)),
        ((coopMsgMeasure (fun m ↦ ∏ j : Fin N, L j m) hL_prod).map (prodCoopMsgEquiv L)) {v} =
          (Measure.pi fun j : Fin N ↦ coopMsgMeasure (L j) (hL j)) {v} := by
      intro v
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton v)]
      have hpre : (prodCoopMsgEquiv L) ⁻¹' ({v} : Set _) = {(prodCoopMsgEquiv L).symm v} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact (prodCoopMsgEquiv L).eq_symm_apply.symm
      rw [hpre, coopMsgMeasure_singleton_symm]
      have hsing_pi : ({v} : Set (∀ j : Fin N, ∀ m : CoopMsgIdx K r, Fin (L j m))) =
          Set.univ.pi fun j ↦ ({v j} : Set (∀ m : CoopMsgIdx K r, Fin (L j m))) := by
        ext x
        simp [Set.mem_pi, funext_iff]
      rw [hsing_pi, Measure.pi_pi]
      have hprod_v :
          (∏ j : Fin N, coopMsgMeasure (L j) (hL j) {v j}) =
            ∏ j : Fin N, ∏ m : CoopMsgIdx K r, (L j m : ℝ≥0∞)⁻¹ :=
        Finset.prod_congr rfl fun j _ ↦ coopMsgMeasure_singleton_symm (L j) (hL j) (v j)
      rw [hprod_v, Finset.prod_comm]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [Nat.cast_prod,
        ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _)]
    ext s _
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
    exact Finset.sum_congr rfl fun v _ ↦ hsing v
  have hcomp :
      (fun (msg : ∀ m : CoopMsgIdx K r, Fin (∏ j : Fin N, L j m)) (m : CoopMsgIdx K r) ↦
          prodCoopMsgEquiv L msg i m) =
        (fun f : (∀ j : Fin N, ∀ m : CoopMsgIdx K r, Fin (L j m)) ↦ f i) ∘
          prodCoopMsgEquiv L := rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hpi]
  exact (measurePreserving_eval (fun j ↦ coopMsgMeasure (L j) (hL j)) i).map_eq

/-- Finite indexed concatenation of `N` cooperative block codes `(code i)` of blocklengths `n i`
and alphabet sizes `L i` into a single `CoopBlockCode` of blocklength `∑ i, n i` and product
alphabet sizes `∏ i, L i m`. -/
def concatCoopBlockCode {K r N : ℕ} {n : Fin N → ℕ} {L : Fin N → CoopMsgIdx K r → ℕ}
    (code : ∀ i : Fin N, CoopBlockCode K r (n i) (L i)) :
    CoopBlockCode K r (∑ i : Fin N, n i) (fun m ↦ ∏ i : Fin N, L i m) where
  enc u loc H t :=
    let p := (concatSlotEquiv n).symm t
    (code p.1).enc u
      (fun m ↦ (prodFinEquiv (fun i ↦ L i m.1)).symm (loc m) p.1)
      (fun s ↦ H (slotEmb n p.1 s)) p.2
  measurable_enc u loc := by
    refine Measurable.of_eval fun t ↦ ?_
    let p := (concatSlotEquiv n).symm t
    exact ((measurable_pi_apply p.2).comp ((code p.1).measurable_enc u _)).comp
      (Measurable.of_eval fun s ↦ measurable_pi_apply (slotEmb n p.1 s))
  dec m loc Y H :=
    prodFinEquiv (fun i ↦ L i m) fun i ↦
      (code i).dec m
        (fun m' ↦ (prodFinEquiv (fun j ↦ L j m'.1)).symm (loc m') i)
        (fun s ↦ Y (slotEmb n i s))
        (fun s ↦ H (slotEmb n i s))
  measurable_dec m loc := by
    refine Measurable.of_discrete.comp ?_
    refine Measurable.of_eval fun i ↦ ?_
    have hmY :
        Measurable (fun q : (Fin (∑ j, n j) → ℂ) × ChannelRealization K (∑ j, n j) ↦
          ((fun s ↦ q.1 (slotEmb n i s)), (fun s ↦ q.2 (slotEmb n i s)))) :=
      (Measurable.of_eval fun s ↦
          (measurable_pi_apply (slotEmb n i s)).comp measurable_fst).prodMk
        (Measurable.of_eval fun s ↦
          (measurable_pi_apply (slotEmb n i s)).comp measurable_snd)
    exact ((code i).measurable_dec m _).comp hmY

lemma concatCoopBlockCode_satisfiesPower_and_errorProb {K r N : ℕ} {n : Fin N → ℕ}
    {L : Fin N → CoopMsgIdx K r → ℕ} (hL : ∀ i m, 1 ≤ L i m)
    (code : ∀ i : Fin N, CoopBlockCode K r (n i) (L i)) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {P : Fin N → ℝ}
    (hPow : ∀ i : Fin N, (code i).SatisfiesPower (hL i) μ (P i)) :
    let hL_prod : ∀ m, 1 ≤ ∏ i : Fin N, L i m :=
      fun m ↦ Finset.prod_pos fun i _ ↦ Nat.succ_le_iff.mp (hL i m)
    (concatCoopBlockCode code).SatisfiesPower hL_prod μ
        (if ∑ i : Fin N, n i = 0 then 0
          else (∑ i : Fin N, (n i : ℝ) * P i) / (∑ i : Fin N, n i : ℝ)) ∧
      (concatCoopBlockCode code).errorProb hL_prod μ ≤
        ∑ i : Fin N, (code i).errorProb (hL i) μ := by
  intro hL_prod
  let nTot : ℕ := ∑ i : Fin N, n i
  let L_prod : CoopMsgIdx K r → ℕ := fun m ↦ ∏ i : Fin N, L i m
  let _ : IsProbabilityMeasure (channelFadingMeasure K nTot μ) :=
    isProbabilityMeasure_channelFadingMeasure K nTot
  let _ : IsProbabilityMeasure (coopSampleMeasure nTot L_prod hL_prod μ) :=
    isProbabilityMeasure_coopSampleMeasure nTot L_prod hL_prod
  let _ : ∀ i : Fin N, IsProbabilityMeasure (channelFadingMeasure K (n i) μ) :=
    fun i ↦ isProbabilityMeasure_channelFadingMeasure K (n i)
  let _ : ∀ i : Fin N, IsProbabilityMeasure (coopSampleMeasure (n i) (L i) (hL i) μ) :=
    fun i ↦ isProbabilityMeasure_coopSampleMeasure (n i) (L i) (hL i)
  let projMsg : ∀ i : Fin N, (∀ m, Fin (L_prod m)) → (∀ m, Fin (L i m)) :=
    fun i msg m ↦ prodCoopMsgEquiv L msg i m
  let projH : ∀ i : Fin N, ChannelRealization K nTot → ChannelRealization K (n i) :=
    fun i H s ↦ H (slotEmb n i s)
  let projZ : ∀ i : Fin N, (Fin nTot → Fin K → ℂ) → (Fin (n i) → Fin K → ℂ) :=
    fun i Z s ↦ Z (slotEmb n i s)
  let mapΦ : ∀ i : Fin N,
      ((∀ m, Fin (L_prod m)) × ChannelRealization K nTot × (Fin nTot → Fin K → ℂ)) →
      ((∀ m, Fin (L i m)) × ChannelRealization K (n i) × (Fin (n i) → Fin K → ℂ)) :=
    fun i ↦ Prod.map (projMsg i) (Prod.map (projH i) (projZ i))
  have hprojH_m : ∀ i, Measurable (projH i) := fun i ↦
    Measurable.of_eval fun s ↦ measurable_pi_apply (slotEmb n i s)
  have hprojZ_m : ∀ i, Measurable (projZ i) := fun i ↦
    Measurable.of_eval fun s ↦ measurable_pi_apply (slotEmb n i s)
  have hmap_m : ∀ i, Measurable (mapΦ i) := fun i ↦
    Measurable.of_discrete.prodMap ((hprojH_m i).prodMap (hprojZ_m i))
  have hmap_eq : ∀ i : Fin N,
      (coopSampleMeasure nTot L_prod hL_prod μ).map (mapΦ i) =
        coopSampleMeasure (n i) (L i) (hL i) μ := fun i ↦ by
    rw [coopSampleMeasure_def, coopSampleMeasure_def,
      ← Measure.map_prod_map _ _ Measurable.of_discrete ((hprojH_m i).prodMap (hprojZ_m i)),
      ← Measure.map_prod_map _ _ (hprojH_m i) (hprojZ_m i),
      coopMsgMeasure_map_prodCoopMsgEquiv_coord L hL i,
      channelFadingMeasure_map_emb (slotEmb n i),
      channelNoiseMeasure_map_emb (slotEmb n i)]
  have htx : ∀ ω (u : Fin K) (i : Fin N) (s : Fin (n i)),
      (concatCoopBlockCode code).txSignal ω u (slotEmb n i s) =
        (code i).txSignal (mapΦ i ω) u s := by
    intro ω u i s
    rw [CoopBlockCode.txSignal_apply, CoopBlockCode.txSignal_apply]
    dsimp only [concatCoopBlockCode, mapΦ, projMsg, projH]
    have hsymm : (concatSlotEquiv n).symm (slotEmb n i s) = ⟨i, s⟩ :=
      concatSlotEquiv_symm_slotEmb n i s
    rw [hsymm]
    rfl
  have hrx : ∀ ω (k : Fin K) (i : Fin N) (s : Fin (n i)),
      (concatCoopBlockCode code).rxSignal ω k (slotEmb n i s) =
        (code i).rxSignal (mapΦ i ω) k s := by
    intro ω k i s
    simp only [CoopBlockCode.rxSignal_apply, channelOutput_apply, htx]
    rfl
  have hPi : ∀ i, (code i).SatisfiesPower (hL i) μ (P i) := hPow
  have hPi' : ∀ i, 0 ≤ P i ∧
      (∀ u t, Integrable (fun ω ↦ ‖(code i).txSignal ω u t‖ ^ 2)
        (coopSampleMeasure (n i) (L i) (hL i) μ)) ∧
      ∀ u, (∑ t, ∫ ω, ‖(code i).txSignal ω u t‖ ^ 2
        ∂coopSampleMeasure (n i) (L i) (hL i) μ) ≤ (n i : ℝ) * P i :=
    fun i ↦ ((code i).satisfiesPower_iff (hL i) μ (P i)).mp (hPi i)
  have hPavg_nn :
      0 ≤ (if ∑ i : Fin N, n i = 0 then 0
        else (∑ i : Fin N, (n i : ℝ) * P i) / (∑ i : Fin N, n i : ℝ)) := by
    split_ifs with hz
    · exact le_rfl
    · refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_)
        (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _)
      exact mul_nonneg (Nat.cast_nonneg _) (hPi' i).1
  constructor
  · rw [CoopBlockCode.satisfiesPower_iff]
    refine ⟨hPavg_nn, fun u t ↦ ?_, fun u ↦ ?_⟩
    · rcases eq_symm_t : (concatSlotEquiv n).symm t with ⟨i, s⟩
      have ht : t = slotEmb n i s := (concatSlotEquiv n).symm_apply_eq.mp eq_symm_t
      rw [ht]
      have hcomp :
          (fun ω ↦ ‖(concatCoopBlockCode code).txSignal ω u (slotEmb n i s)‖ ^ 2) =
            (fun ω' ↦ ‖(code i).txSignal ω' u s‖ ^ 2) ∘ mapΦ i := by
        ext ω
        exact congrArg (fun z ↦ ‖z‖ ^ 2) (htx ω u i s)
      rw [hcomp]
      have hi := (hPi' i).2.1 u s
      rw [← hmap_eq i] at hi
      exact (integrable_map_measure hi.aestronglyMeasurable (hmap_m i).aemeasurable).mp hi
    · have hsum_eq :
          (∑ t : Fin nTot, ∫ ω, ‖(concatCoopBlockCode code).txSignal ω u t‖ ^ 2
              ∂coopSampleMeasure nTot L_prod hL_prod μ) =
            ∑ i : Fin N, ∑ s : Fin (n i),
              ∫ ω', ‖(code i).txSignal ω' u s‖ ^ 2 ∂coopSampleMeasure (n i) (L i) (hL i) μ := by
        calc
          (∑ t : Fin nTot, ∫ ω, ‖(concatCoopBlockCode code).txSignal ω u t‖ ^ 2
              ∂coopSampleMeasure nTot L_prod hL_prod μ)
              = ∑ p : Σ i : Fin N, Fin (n i),
                  ∫ ω, ‖(concatCoopBlockCode code).txSignal ω u (slotEmb n p.1 p.2)‖ ^ 2
                    ∂coopSampleMeasure nTot L_prod hL_prod μ := by
                  rw [← (concatSlotEquiv n).sum_comp]
                  rfl
          _ = ∑ i : Fin N, ∑ s : Fin (n i),
                  ∫ ω, ‖(concatCoopBlockCode code).txSignal ω u (slotEmb n i s)‖ ^ 2
                    ∂coopSampleMeasure nTot L_prod hL_prod μ := Fintype.sum_sigma _
          _ = ∑ i : Fin N, ∑ s : Fin (n i),
                  ∫ ω', ‖(code i).txSignal ω' u s‖ ^ 2
                    ∂coopSampleMeasure (n i) (L i) (hL i) μ := by
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
                  have hi := (hPi' i).2.1 u s
                  rw [← hmap_eq i] at hi ⊢
                  rw [integral_map (hmap_m i).aemeasurable hi.aestronglyMeasurable]
                  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
                  exact congrArg (fun z ↦ ‖z‖ ^ 2) (htx ω u i s)
      rw [hsum_eq]
      have hle_sum :
          (∑ i : Fin N, ∑ s : Fin (n i),
              ∫ ω', ‖(code i).txSignal ω' u s‖ ^ 2 ∂coopSampleMeasure (n i) (L i) (hL i) μ) ≤
            ∑ i : Fin N, (n i : ℝ) * P i :=
        Finset.sum_le_sum fun i _ ↦ (hPi' i).2.2 u
      refine hle_sum.trans_eq ?_
      by_cases hz : nTot = 0
      · have hni : ∀ i : Fin N, n i = 0 := by
          intro i
          have hle := Finset.single_le_sum (f := n) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        simp [hni]
      · have hn_pos : (nTot : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz
        simp only [nTot, hz, ↓reduceIte]
        have hcast : ((∑ i : Fin N, n i : ℕ) : ℝ) = ∑ i : Fin N, (n i : ℝ) := by push_cast; rfl
        rw [hcast] at hn_pos
        rw [hcast, mul_div_cancel₀ _ hn_pos]
  · rw [CoopBlockCode.errorProb_def]
    let Ei : ∀ i : Fin N,
        Set ((∀ m, Fin (L i m)) × ChannelRealization K (n i) × (Fin (n i) → Fin K → ℂ)) :=
      fun i ↦ {ω' | ∃ m : CoopMsgIdx K r,
        (code i).dec m (fun m' ↦ ω'.1 m'.1) ((code i).rxSignal ω' m.1.1) ω'.2.1 ≠ ω'.1 m}
    have hEi_meas : ∀ i : Fin N, MeasurableSet (Ei i) := by
      intro i
      have heq :
          Ei i = ⋃ (msg : ∀ m, Fin (L i m)) (m : CoopMsgIdx K r),
            ({msg} : Set _) ×ˢ
              {p : ChannelRealization K (n i) × (Fin (n i) → Fin K → ℂ) |
                (code i).dec m (fun m' ↦ msg m'.1) ((code i).rxSignal (msg, p) m.1.1) p.1 ≠
                  msg m} := by
        ext ⟨msg0, p0⟩
        simp only [Ei, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
        constructor
        · rintro ⟨m, hm⟩; exact ⟨msg0, m, rfl, hm⟩
        · rintro ⟨msg, m, rfl, hm⟩; exact ⟨m, hm⟩
      rw [heq]
      refine MeasurableSet.iUnion fun msg ↦ MeasurableSet.iUnion fun m ↦ ?_
      refine (measurableSet_singleton msg).prod ?_
      have hrx_m : Measurable (fun p : ChannelRealization K (n i) × (Fin (n i) → Fin K → ℂ) ↦
          (code i).rxSignal (msg, p) m.1.1) := by
        have hsum :
            (fun p : ChannelRealization K (n i) × (Fin (n i) → Fin K → ℂ) ↦
                (code i).rxSignal (msg, p) m.1.1) =
              fun p t ↦
                (∑ k' : {k' : Fin K // k' ≠ m.1.1},
                  p.1 t ⟨(m.1.1, k'.1), k'.2.symm⟩ *
                    (code i).enc k'.1 (fun m' ↦ msg m'.1) p.1 t) + p.2 t m.1.1 := by
          ext p t
          simp [CoopBlockCode.rxSignal_apply, channelOutput_apply, CoopBlockCode.txSignal_apply]
        rw [hsum]
        refine Measurable.add (Measurable.of_eval fun t ↦ Finset.measurable_sum _ fun k' _ ↦
          Measurable.mul ?_ ?_) (by fun_prop)
        · fun_prop
        · exact ((measurable_pi_apply t).comp
            ((code i).measurable_enc k'.1 _)).comp measurable_fst
      exact (((code i).measurable_dec m _).comp (hrx_m.prodMk measurable_fst))
        (measurableSet_singleton (msg m)).compl
    have hsub :
        {ω : (∀ m, Fin (L_prod m)) × ChannelRealization K nTot × (Fin nTot → Fin K → ℂ) |
          ∃ m : CoopMsgIdx K r,
            (concatCoopBlockCode code).dec m (fun m' ↦ ω.1 m'.1)
              ((concatCoopBlockCode code).rxSignal ω m.1.1) ω.2.1 ≠ ω.1 m} ⊆
          ⋃ i : Fin N, (mapΦ i) ⁻¹' (Ei i) := by
      rintro ω ⟨m, hm⟩
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_preimage, not_exists] at hnot
      apply hm
      have hcoord : ∀ i : Fin N,
          (code i).dec m (fun m' ↦ (mapΦ i ω).1 m'.1) ((code i).rxSignal (mapΦ i ω) m.1.1)
            (mapΦ i ω).2.1 = (mapΦ i ω).1 m := by
        intro i
        by_contra hne
        exact hnot i ⟨m, hne⟩
      have hdec_eq :
          (concatCoopBlockCode code).dec m (fun m' ↦ ω.1 m'.1)
              ((concatCoopBlockCode code).rxSignal ω m.1.1) ω.2.1 =
            prodFinEquiv (fun i ↦ L i m) fun i ↦
              (code i).dec m (fun m' ↦ (mapΦ i ω).1 m'.1) ((code i).rxSignal (mapΦ i ω) m.1.1)
                (mapΦ i ω).2.1 := by
        dsimp only [concatCoopBlockCode]
        congr 1
        funext i
        have hrx_i :
            (fun s ↦ (concatCoopBlockCode code).rxSignal ω m.1.1 (slotEmb n i s)) =
              (code i).rxSignal (mapΦ i ω) m.1.1 :=
          funext fun s ↦ hrx ω m.1.1 i s
        have hdec_i := congrArg (fun Y ↦ (code i).dec m
          (fun m' ↦ (prodFinEquiv (fun j ↦ L j m'.1)).symm (ω.1 m'.1) i) Y
          (projH i ω.2.1)) hrx_i
        exact hdec_i
      rw [hdec_eq]
      simp_rw [hcoord]
      change (prodFinEquiv (fun i ↦ L i m))
          (fun i ↦ (prodFinEquiv (fun j ↦ L j m)).symm (ω.1 m) i) = ω.1 m
      exact (prodFinEquiv (fun i ↦ L i m)).apply_symm_apply (ω.1 m)
    have hmeas_union :
        (coopSampleMeasure nTot L_prod hL_prod μ).real (⋃ i : Fin N, (mapΦ i) ⁻¹' (Ei i)) ≤
          ∑ i : Fin N, (coopSampleMeasure nTot L_prod hL_prod μ).real ((mapΦ i) ⁻¹' (Ei i)) :=
      measureReal_iUnion_fintype_le _
    refine (measureReal_mono hsub).trans (hmeas_union.trans_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [CoopBlockCode.errorProb_def, ← hmap_eq i, Measure.real, Measure.real,
      Measure.map_apply (hmap_m i) (hEi_meas i)]

/-! ### 2. `K!`-Fold Permutation Symmetrization -/

private def permEquivFin (K : ℕ) : Fin (Nat.factorial K) ≃ Equiv.Perm (Fin K) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_perm])).symm

private lemma count_perm_orbit_coopMsgIdx {K r : ℕ} (_hrK : r ≤ K) (m₀ : CoopMsgIdx K r) :
    ∀ m : CoopMsgIdx K r,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin K) ↦
        (permCoopMsgIdx σ).symm m = m₀).card * Fintype.card (CoopMsgIdx K r) =
      Nat.factorial K := by
  intro m
  have hex_trans : ∀ a b : CoopMsgIdx K r, ∃ τ : Equiv.Perm (Fin K), permCoopMsgIdx τ a = b := by
    intro a b
    classical
    have hT : a.1.2.card = b.1.2.card :=
      (mem_rSubsets_iff.mp a.2.1).trans (mem_rSubsets_iff.mp b.2.1).symm
    have hR : (Finset.univ \ insert a.1.1 a.1.2).card =
        (Finset.univ \ insert b.1.1 b.1.2).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_insert_of_notMem a.2.2, Finset.card_insert_of_notMem b.2.2,
        mem_rSubsets_iff.mp a.2.1, mem_rSubsets_iff.mp b.2.1]
    let eT : ↥a.1.2 ≃ ↥b.1.2 :=
      Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hT)
    let eR : ↥(Finset.univ \ insert a.1.1 a.1.2) ≃ ↥(Finset.univ \ insert b.1.1 b.1.2) :=
      Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hR)
    let toF : Fin K → Fin K := fun x ↦
      if x = a.1.1 then b.1.1
      else if hx : x ∈ a.1.2 then (eT ⟨x, hx⟩).1
      else if hx' : x ∈ Finset.univ \ insert a.1.1 a.1.2 then (eR ⟨x, hx'⟩).1
      else x
    let invF : Fin K → Fin K := fun y ↦
      if y = b.1.1 then a.1.1
      else if hy : y ∈ b.1.2 then (eT.symm ⟨y, hy⟩).1
      else if hy' : y ∈ Finset.univ \ insert b.1.1 b.1.2 then (eR.symm ⟨y, hy'⟩).1
      else y
    have hleft : Function.LeftInverse invF toF := fun x ↦ by
      dsimp only [toF, invF]
      by_cases h1 : x = a.1.1
      · simp [h1]
      · by_cases h2 : x ∈ a.1.2
        · have hy := (eT ⟨x, h2⟩).2
          have hy1 : (eT ⟨x, h2⟩).1 ≠ b.1.1 := fun h ↦ b.2.2 (h ▸ hy)
          simp [h1, h2, hy1, hy]
        · have h3 : x ∈ Finset.univ \ insert a.1.1 a.1.2 := by
            rw [Finset.mem_sdiff, Finset.mem_insert, not_or]
            exact ⟨Finset.mem_univ _, h1, h2⟩
          have hy := (eR ⟨x, h3⟩).2
          have hnot := (Finset.mem_sdiff.mp hy).2
          rw [Finset.mem_insert, not_or] at hnot
          simp [h1, h2, h3, hnot.1, hnot.2, hy]
    have hright : Function.RightInverse invF toF := fun y ↦ by
      dsimp only [toF, invF]
      by_cases h1 : y = b.1.1
      · simp [h1]
      · by_cases h2 : y ∈ b.1.2
        · have hx := (eT.symm ⟨y, h2⟩).2
          have hx1 : (eT.symm ⟨y, h2⟩).1 ≠ a.1.1 := fun h ↦ a.2.2 (h ▸ hx)
          simp [h1, h2, hx1, hx]
        · have h3 : y ∈ Finset.univ \ insert b.1.1 b.1.2 := by
            rw [Finset.mem_sdiff, Finset.mem_insert, not_or]
            exact ⟨Finset.mem_univ _, h1, h2⟩
          have hx := (eR.symm ⟨y, h3⟩).2
          have hnot := (Finset.mem_sdiff.mp hx).2
          rw [Finset.mem_insert, not_or] at hnot
          simp [h1, h2, h3, hnot.1, hnot.2, hx]
    let τ : Equiv.Perm (Fin K) := ⟨toF, invF, hleft, hright⟩
    refine ⟨τ, Subtype.ext (Prod.ext ?_ ?_)⟩
    · simp [permCoopMsgIdx_fst, τ, toF]
    · ext y
      simp only [permCoopMsgIdx_snd, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hxa : x ≠ a.1.1 := fun h ↦ a.2.2 (h ▸ hx)
        simp only [τ, Equiv.coe_fn_mk, toF, hxa, ↓reduceIte, hx, ↓reduceDIte]
        exact (eT ⟨x, hx⟩).2
      · intro hy
        let x := (eT.symm ⟨y, hy⟩).1
        have hx : x ∈ a.1.2 := (eT.symm ⟨y, hy⟩).2
        have hxa : x ≠ a.1.1 := fun h ↦ a.2.2 (h ▸ hx)
        refine ⟨x, hx, ?_⟩
        simp only [τ, Equiv.coe_fn_mk, toF, hxa, ↓reduceIte, hx, ↓reduceDIte]
        change (eT (eT.symm ⟨y, hy⟩)).1 = y
        rw [Equiv.apply_symm_apply]
  let f : Equiv.Perm (Fin K) → CoopMsgIdx K r := fun σ ↦ (permCoopMsgIdx σ).symm m
  have hfib_eq : ∀ m₁ m₂ : CoopMsgIdx K r,
      (Finset.univ.filter fun σ ↦ f σ = m₁).card =
        (Finset.univ.filter fun σ ↦ f σ = m₂).card := by
    intro m₁ m₂
    obtain ⟨τ, hτ⟩ := hex_trans m₁ m₂
    refine Finset.card_bij (fun σ _ ↦ σ * τ⁻¹) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [f] at hσ ⊢
      rw [permCoopMsgIdx_symm_mul]
      have hinv : permCoopMsgIdx (K := K) (r := r) τ⁻¹ = (permCoopMsgIdx τ).symm := by
        ext x
        · simp [permCoopMsgIdx_fst, permCoopMsgIdx_symm_fst]
        · simp [permCoopMsgIdx_snd, permCoopMsgIdx_symm_snd]
      rw [hinv, Equiv.symm_symm, hσ.2]
      exact hτ
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      refine ⟨ρ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      dsimp only [f] at hρ ⊢
      rw [permCoopMsgIdx_symm_mul, hρ.2, ← hτ]
      exact (permCoopMsgIdx τ).symm_apply_apply m₁
  have htot :
      (∑ m' : CoopMsgIdx K r, (Finset.univ.filter fun σ ↦ f σ = m').card) = Nat.factorial K := by
    calc
      (∑ m' : CoopMsgIdx K r, (Finset.univ.filter fun σ ↦ f σ = m').card)
          = ∑ m' : CoopMsgIdx K r, ∑ σ : Equiv.Perm (Fin K), if f σ = m' then 1 else 0 := by
            refine Finset.sum_congr rfl fun m' _ ↦ ?_
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ σ : Equiv.Perm (Fin K), ∑ m' : CoopMsgIdx K r, if f σ = m' then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ _σ : Equiv.Perm (Fin K), 1 := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            simp
      _ = Nat.factorial K := by simp [Fintype.card_perm]
  have hconst :
      (Finset.univ.filter fun σ ↦ f σ = m₀).card * Fintype.card (CoopMsgIdx K r) =
        ∑ m' : CoopMsgIdx K r, (Finset.univ.filter fun σ ↦ f σ = m').card := by
    calc
      (Finset.univ.filter fun σ ↦ f σ = m₀).card * Fintype.card (CoopMsgIdx K r)
          = ∑ _m' : CoopMsgIdx K r, (Finset.univ.filter fun σ ↦ f σ = m₀).card := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ = ∑ m' : CoopMsgIdx K r, (Finset.univ.filter fun σ ↦ f σ = m').card :=
            Finset.sum_congr rfl fun m' _ ↦ hfib_eq m₀ m'
  rw [hconst, htot]

/-- Total number of cooperative messages $|\mathrm{CoopMsgIdx}\;K\;r| = \binom{K}{r}(K - r)$. -/
theorem card_coopMsgIdx (K r : ℕ) :
    Fintype.card (CoopMsgIdx K r) = Nat.choose K r * (K - r) := by
  let e : CoopMsgIdx K r ≃
      Σ T : {T : Finset (Fin K) // T ∈ rSubsets K r}, {k : Fin K // k ∉ T.1} :=
    { toFun := fun m ↦ ⟨⟨m.1.2, m.2.1⟩, ⟨m.1.1, m.2.2⟩⟩
      invFun := fun p ↦ ⟨(p.2.1, p.1.1), p.1.2, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hterm : ∀ T : {T : Finset (Fin K) // T ∈ rSubsets K r},
      Fintype.card {k : Fin K // k ∉ T.1} = K - r := by
    intro ⟨T, hT⟩
    have hcard : T.card = r := mem_rSubsets_iff.mp hT
    have heq : Fintype.card {k : Fin K // k ∉ T} = (Finset.univ \ T).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun x ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
        fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
      hcard]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_rSubsets,
    smul_eq_mul]

/-- Uniform alphabet size of the `K!`-fold permutation-symmetrized concatenation of a
`CoopBlockCode` with alphabet sizes `L`. -/
def symmAlphabetCard {K r : ℕ} (L : CoopMsgIdx K r → ℕ) (m : CoopMsgIdx K r) : ℕ :=
  ∏ i : Fin (Nat.factorial K), L ((permCoopMsgIdx (permEquivFin K i)).symm m)

lemma one_le_symmAlphabetCard {K r : ℕ} {L : CoopMsgIdx K r → ℕ} (hL : ∀ m, 1 ≤ L m)
    (m : CoopMsgIdx K r) : 1 ≤ symmAlphabetCard L m :=
  Finset.prod_pos fun _ _ ↦ Nat.succ_le_iff.mp (hL _)

lemma symmAlphabetCard_const {K r : ℕ} (hrK : r < K) (L : CoopMsgIdx K r → ℕ) :
    ∃ L_sym : ℕ, (∀ m : CoopMsgIdx K r, symmAlphabetCard L m = L_sym) ∧
      (L_sym : ℝ) ^ (Fintype.card (CoopMsgIdx K r)) =
        (∏ m' : CoopMsgIdx K r, (L m' : ℝ)) ^ (Nat.factorial K) := by
  have hpos_card : 0 < Fintype.card (CoopMsgIdx K r) := by
    rw [card_coopMsgIdx]
    exact Nat.mul_pos (Nat.choose_pos hrK.le) (Nat.sub_pos_of_lt hrK)
  have hne : Nonempty (CoopMsgIdx K r) := Fintype.card_pos_iff.mp hpos_card
  obtain ⟨m₀⟩ := hne
  let L_sym := symmAlphabetCard L m₀
  have hm_eq : ∀ m : CoopMsgIdx K r, symmAlphabetCard L m = L_sym := by
    intro m
    have hcount : ∀ m' m₁ : CoopMsgIdx K r,
        (Finset.univ.filter fun i : Fin (Nat.factorial K) ↦
          (permCoopMsgIdx (permEquivFin K i)).symm m₁ = m').card =
        Nat.factorial K / Fintype.card (CoopMsgIdx K r) := by
      intro m' m₁
      have hbij :
          (Finset.univ.filter fun i : Fin (Nat.factorial K) ↦
            (permCoopMsgIdx (permEquivFin K i)).symm m₁ = m').card =
          (Finset.univ.filter fun σ : Equiv.Perm (Fin K) ↦
            (permCoopMsgIdx σ).symm m₁ = m').card := by
        refine Finset.card_bij (fun i _ ↦ permEquivFin K i) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, hi.2⟩
        · intro i₁ _ i₂ _ h
          exact (permEquivFin K).injective h
        · intro σ hσ
          rw [Finset.mem_filter] at hσ
          refine ⟨(permEquivFin K).symm σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            (permEquivFin K).apply_symm_apply σ⟩
          simpa using hσ.2
      rw [hbij]
      exact (Nat.div_eq_of_eq_mul_left hpos_card
        (count_perm_orbit_coopMsgIdx hrK.le m' m₁).symm).symm
    have hprod_eq : ∀ m₁ : CoopMsgIdx K r,
        symmAlphabetCard L m₁ =
          ∏ m' : CoopMsgIdx K r, (L m') ^ (Nat.factorial K / Fintype.card (CoopMsgIdx K r)) := by
      intro m₁
      dsimp only [symmAlphabetCard]
      classical
      rw [← Finset.prod_fiberwise_of_maps_to
        (g := fun i : Fin (Nat.factorial K) ↦ (permCoopMsgIdx (permEquivFin K i)).symm m₁)
        (s := Finset.univ) (t := (Finset.univ : Finset (CoopMsgIdx K r)))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun m' _ ↦ ?_
      have hconst_in :
          (∏ i ∈ Finset.univ.filter (fun i : Fin (Nat.factorial K) ↦
              (permCoopMsgIdx (permEquivFin K i)).symm m₁ = m'),
            L ((permCoopMsgIdx (permEquivFin K i)).symm m₁)) =
          ∏ _i ∈ Finset.univ.filter (fun i : Fin (Nat.factorial K) ↦
              (permCoopMsgIdx (permEquivFin K i)).symm m₁ = m'), L m' :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [(Finset.mem_filter.mp hi).2]
      rw [hconst_in, Finset.prod_const, hcount m' m₁]
    exact (hprod_eq m).trans (hprod_eq m₀).symm
  refine ⟨L_sym, hm_eq, ?_⟩
  calc
    (L_sym : ℝ) ^ (Fintype.card (CoopMsgIdx K r))
        = ∏ _m : CoopMsgIdx K r, (L_sym : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ]
    _ = ∏ m : CoopMsgIdx K r, (symmAlphabetCard L m : ℝ) := by
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          rw [hm_eq m]
    _ = ∏ m : CoopMsgIdx K r, ∏ i : Fin (Nat.factorial K),
          (L ((permCoopMsgIdx (permEquivFin K i)).symm m) : ℝ) := by
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          dsimp [symmAlphabetCard]
          push_cast
          rfl
    _ = ∏ i : Fin (Nat.factorial K), ∏ m : CoopMsgIdx K r,
          (L ((permCoopMsgIdx (permEquivFin K i)).symm m) : ℝ) := Finset.prod_comm
    _ = ∏ _i : Fin (Nat.factorial K), ∏ m' : CoopMsgIdx K r, (L m' : ℝ) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          exact (permCoopMsgIdx (permEquivFin K i)).symm.prod_comp (fun m' ↦ (L m' : ℝ))
    _ = (∏ m' : CoopMsgIdx K r, (L m' : ℝ)) ^ (Nat.factorial K) := by
          simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `K!`-fold permutation-symmetrized concatenation of a cooperative block code `code`. -/
def symmCoopBlockCode {K r n : ℕ} {L : CoopMsgIdx K r → ℕ}
    (code : CoopBlockCode K r n L) :
    CoopBlockCode K r (Nat.factorial K * n) (symmAlphabetCard L) :=
  let n' : Fin (Nat.factorial K) → ℕ := fun _ ↦ n
  have hsum : (∑ i : Fin (Nat.factorial K), n' i) = Nat.factorial K * n := by
    simp [n']
  let base := concatCoopBlockCode (fun i : Fin (Nat.factorial K) ↦
    permCoopBlockCode code (permEquivFin K i))
  have hL_eq : ∀ m : CoopMsgIdx K r,
      symmAlphabetCard L m =
        ∏ i : Fin (Nat.factorial K), L ((permCoopMsgIdx (permEquivFin K i)).symm m) :=
    fun _ ↦ rfl
  { enc := fun u loc H t ↦
      base.enc u
        (fun m ↦ Fin.cast (hL_eq m.1) (loc m))
        (fun s ↦ H (Fin.cast hsum s)) (Fin.cast hsum.symm t)
    measurable_enc := fun u loc ↦ by
      refine Measurable.of_eval fun t ↦ ?_
      exact ((measurable_pi_apply (Fin.cast hsum.symm t)).comp
        (base.measurable_enc u (fun m ↦ Fin.cast (hL_eq m.1) (loc m)))).comp
        (Measurable.of_eval fun s ↦ measurable_pi_apply (Fin.cast hsum s))
    dec := fun m loc Y H ↦
      Fin.cast (hL_eq m).symm
        (base.dec m (fun m' ↦ Fin.cast (hL_eq m'.1) (loc m'))
          (fun s ↦ Y (Fin.cast hsum s)) (fun s ↦ H (Fin.cast hsum s)))
    measurable_dec := fun m loc ↦ by
      have hmY : Measurable (fun q : (Fin (Nat.factorial K * n) → ℂ) ×
            ChannelRealization K (Nat.factorial K * n) ↦
          ((fun s ↦ q.1 (Fin.cast hsum s)), (fun s ↦ q.2 (Fin.cast hsum s)))) :=
        (Measurable.of_eval fun s ↦
          (measurable_pi_apply (Fin.cast hsum s)).comp measurable_fst).prodMk
          (Measurable.of_eval fun s ↦
            (measurable_pi_apply (Fin.cast hsum s)).comp measurable_snd)
      exact Measurable.of_discrete.comp
        ((base.measurable_dec m (fun m' ↦ Fin.cast (hL_eq m'.1) (loc m'))).comp hmY) }

lemma symmCoopBlockCode_satisfiesPower_and_errorProb {K r n : ℕ} (hn : 1 ≤ n)
    {L : CoopMsgIdx K r → ℕ} (hL : ∀ m, 1 ≤ L m) (code : CoopBlockCode K r n L)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {P : ℝ} (hPow : code.SatisfiesPower hL μ P) :
    let hL_sym : ∀ m, 1 ≤ symmAlphabetCard L m := one_le_symmAlphabetCard hL
    (symmCoopBlockCode code).SatisfiesPower hL_sym μ P ∧
      (symmCoopBlockCode code).errorProb hL_sym μ ≤
        (Nat.factorial K : ℝ) * code.errorProb hL μ := by
  intro hL_sym
  let n' : Fin (Nat.factorial K) → ℕ := fun _ ↦ n
  have hsum : (∑ i : Fin (Nat.factorial K), n' i) = Nat.factorial K * n := by simp [n']
  let L' : Fin (Nat.factorial K) → CoopMsgIdx K r → ℕ :=
    fun i m ↦ L ((permCoopMsgIdx (permEquivFin K i)).symm m)
  have hL' : ∀ i m, 1 ≤ L' i m := fun i m ↦ hL _
  let fam : ∀ i : Fin (Nat.factorial K), CoopBlockCode K r (n' i) (L' i) :=
    fun i ↦ permCoopBlockCode code (permEquivFin K i)
  have hfam : ∀ i : Fin (Nat.factorial K),
      (fam i).SatisfiesPower (hL' i) μ P ∧
        (fam i).errorProb (hL' i) μ = code.errorProb hL μ :=
    fun i ↦ permCoopBlockCode_satisfiesPower_and_errorProb hL code (permEquivFin K i) hPow
  have hcat := concatCoopBlockCode_satisfiesPower_and_errorProb hL' fam (P := fun _ ↦ P)
    (fun i ↦ (hfam i).1)
  have hcatPow := hcat.1
  have hcatErr := hcat.2
  have havg_eq :
      (if ∑ i : Fin (Nat.factorial K), n' i = 0 then 0
        else (∑ i : Fin (Nat.factorial K), (n' i : ℝ) * P) /
          (∑ i : Fin (Nat.factorial K), n' i : ℝ)) = P := by
    have hnz : ∑ i : Fin (Nat.factorial K), n' i ≠ 0 := by
      rw [hsum]
      exact (Nat.mul_pos (Nat.factorial_pos K) hn).ne'
    simp only [hnz, ↓reduceIte, n']
    have hnum : (∑ _i : Fin (Nat.factorial K), (n : ℝ) * P) =
        ((Nat.factorial K : ℝ) * (n : ℝ)) * P := by
      simp [Finset.sum_const, Fintype.card_fin]
      ring
    have hden : (∑ _i : Fin (Nat.factorial K), (n : ℝ)) = (Nat.factorial K : ℝ) * (n : ℝ) := by
      simp [Finset.sum_const, Fintype.card_fin]
    have hcast_eq :
        ((∑ i : Fin (Nat.factorial K), (fun _ ↦ n) i : ℕ) : ℝ) =
          ∑ _i : Fin (Nat.factorial K), (n : ℝ) := by
      push_cast; rfl
    rw [hnum, hden, mul_div_cancel_left₀]
    exact (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos K)) (Nat.cast_pos.mpr hn)).ne'
  rw [havg_eq] at hcatPow
  let eTime : Fin (Nat.factorial K * n) ≃ Fin (∑ i : Fin (Nat.factorial K), n' i) :=
    finCongr hsum.symm
  let _ : IsProbabilityMeasure (channelFadingMeasure K (Nat.factorial K * n) μ) :=
    isProbabilityMeasure_channelFadingMeasure K (Nat.factorial K * n)
  let _ : IsProbabilityMeasure (channelFadingMeasure K (∑ i, n' i) μ) :=
    isProbabilityMeasure_channelFadingMeasure K (∑ i, n' i)
  let _ : IsProbabilityMeasure
      (coopSampleMeasure (Nat.factorial K * n) (symmAlphabetCard L) hL_sym μ) :=
    isProbabilityMeasure_coopSampleMeasure (Nat.factorial K * n) (symmAlphabetCard L) hL_sym
  let hL_prod : ∀ m, 1 ≤ ∏ i : Fin (Nat.factorial K), L' i m :=
    fun m ↦ Finset.prod_pos fun i _ ↦ Nat.succ_le_iff.mp (hL' i m)
  let _ : IsProbabilityMeasure
      (coopSampleMeasure (∑ i, n' i) (fun m ↦ ∏ i : Fin (Nat.factorial K), L' i m) hL_prod μ) :=
    isProbabilityMeasure_coopSampleMeasure (∑ i, n' i) _ hL_prod
  let ι : Fin (∑ i : Fin (Nat.factorial K), n' i) ↪ Fin (Nat.factorial K * n) :=
    eTime.symm.toEmbedding
  have hL_eq : ∀ m : CoopMsgIdx K r,
      symmAlphabetCard L m = ∏ i : Fin (Nat.factorial K), L' i m :=
    fun _ ↦ rfl
  let mapMsg :
      (∀ m, Fin (symmAlphabetCard L m)) →
      (∀ m, Fin (∏ i : Fin (Nat.factorial K), L' i m)) :=
    fun msg m ↦ Fin.cast (hL_eq m) (msg m)
  let eMsg :
      (∀ m, Fin (symmAlphabetCard L m)) ≃
      (∀ m, Fin (∏ i : Fin (Nat.factorial K), L' i m)) :=
    { toFun := mapMsg
      invFun := fun msg m ↦ Fin.cast (hL_eq m).symm (msg m)
      left_inv := fun msg ↦ funext fun m ↦ Fin.ext rfl
      right_inv := fun msg ↦ funext fun m ↦ Fin.ext rfl }
  let mapH : ChannelRealization K (Nat.factorial K * n) →
      ChannelRealization K (∑ i : Fin (Nat.factorial K), n' i) :=
    fun H s ↦ H (ι s)
  let mapZ : (Fin (Nat.factorial K * n) → Fin K → ℂ) →
      (Fin (∑ i : Fin (Nat.factorial K), n' i) → Fin K → ℂ) :=
    fun Z s ↦ Z (ι s)
  let Φ :
      ((∀ m, Fin (symmAlphabetCard L m)) × ChannelRealization K (Nat.factorial K * n) ×
        (Fin (Nat.factorial K * n) → Fin K → ℂ)) →
      ((∀ m, Fin (∏ i : Fin (Nat.factorial K), L' i m)) ×
        ChannelRealization K (∑ i, n' i) × (Fin (∑ i, n' i) → Fin K → ℂ)) :=
    Prod.map mapMsg (Prod.map mapH mapZ)
  have hmapH_m : Measurable mapH := Measurable.of_eval fun s ↦ measurable_pi_apply (ι s)
  have hmapZ_m : Measurable mapZ := Measurable.of_eval fun s ↦ measurable_pi_apply (ι s)
  have hΦ_meas : Measurable Φ := Measurable.of_discrete.prodMap (hmapH_m.prodMap hmapZ_m)
  have hmsg_map :
      (coopMsgMeasure (symmAlphabetCard L) hL_sym).map mapMsg =
        coopMsgMeasure (fun m ↦ ∏ i : Fin (Nat.factorial K), L' i m) hL_prod := by
    have hsing : ∀ msg : (∀ m, Fin (∏ i : Fin (Nat.factorial K), L' i m)),
        ((coopMsgMeasure (symmAlphabetCard L) hL_sym).map mapMsg) {msg} =
          coopMsgMeasure (fun m ↦ ∏ i : Fin (Nat.factorial K), L' i m) hL_prod {msg} := by
      intro msg
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton msg)]
      have hpre : mapMsg ⁻¹' ({msg} : Set _) = {eMsg.symm msg} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        change eMsg x = msg ↔ x = eMsg.symm msg
        exact eMsg.eq_symm_apply.symm
      rw [hpre, coopMsgMeasure_singleton_symm, coopMsgMeasure_singleton_symm]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [hL_eq m]
    ext s _
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
    exact Finset.sum_congr rfl fun x _ ↦ hsing x
  have hΦ_map :
      (coopSampleMeasure (Nat.factorial K * n) (symmAlphabetCard L) hL_sym μ).map Φ =
        coopSampleMeasure (∑ i, n' i) (fun m ↦ ∏ i : Fin (Nat.factorial K), L' i m) hL_prod μ := by
    rw [coopSampleMeasure_def, coopSampleMeasure_def,
      ← Measure.map_prod_map _ _ Measurable.of_discrete (hmapH_m.prodMap hmapZ_m),
      ← Measure.map_prod_map _ _ hmapH_m hmapZ_m, hmsg_map,
      channelFadingMeasure_map_emb ι, channelNoiseMeasure_map_emb ι]
  have htx : ∀ ω u (t : Fin (Nat.factorial K * n)),
      (symmCoopBlockCode code).txSignal ω u t =
        (concatCoopBlockCode fam).txSignal (Φ ω) u (eTime t) := by
    intro ω u t
    rw [CoopBlockCode.txSignal_apply, CoopBlockCode.txSignal_apply]
    rfl
  have hrx : ∀ ω k (s : Fin (∑ i : Fin (Nat.factorial K), n' i)),
      (symmCoopBlockCode code).rxSignal ω k (ι s) =
        (concatCoopBlockCode fam).rxSignal (Φ ω) k s := by
    intro ω k s
    simp only [CoopBlockCode.rxSignal_apply, channelOutput_apply, htx]
    have heq : eTime (ι s) = s := eTime.apply_symm_apply s
    simp only [heq]
    rfl
  have hPowBase := ((concatCoopBlockCode fam).satisfiesPower_iff hL_prod μ P).mp hcatPow
  constructor
  · rw [CoopBlockCode.satisfiesPower_iff]
    refine ⟨hPowBase.1, fun u t ↦ ?_, fun u ↦ ?_⟩
    · have hcomp :
          (fun ω ↦ ‖(symmCoopBlockCode code).txSignal ω u t‖ ^ 2) =
            (fun ω' ↦ ‖(concatCoopBlockCode fam).txSignal ω' u (eTime t)‖ ^ 2) ∘ Φ := by
        ext ω
        exact congrArg (fun z ↦ ‖z‖ ^ 2) (htx ω u t)
      rw [hcomp]
      have hi := hPowBase.2.1 u (eTime t)
      rw [← hΦ_map] at hi
      exact (integrable_map_measure hi.aestronglyMeasurable hΦ_meas.aemeasurable).mp hi
    · calc
        (∑ t : Fin (Nat.factorial K * n),
            ∫ ω, ‖(symmCoopBlockCode code).txSignal ω u t‖ ^ 2
              ∂coopSampleMeasure (Nat.factorial K * n) (symmAlphabetCard L) hL_sym μ)
            = ∑ s : Fin (∑ i : Fin (Nat.factorial K), n' i),
                ∫ ω, ‖(symmCoopBlockCode code).txSignal ω u (ι s)‖ ^ 2
                  ∂coopSampleMeasure (Nat.factorial K * n) (symmAlphabetCard L) hL_sym μ :=
              (eTime.symm.sum_comp _).symm
        _ = ∑ s : Fin (∑ i : Fin (Nat.factorial K), n' i),
                ∫ ω', ‖(concatCoopBlockCode fam).txSignal ω' u s‖ ^ 2
                  ∂coopSampleMeasure (∑ i, n' i)
                    (fun m ↦ ∏ i : Fin (Nat.factorial K), L' i m) hL_prod μ := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              have hi := hPowBase.2.1 u s
              rw [← hΦ_map] at hi ⊢
              rw [integral_map hΦ_meas.aemeasurable hi.aestronglyMeasurable]
              refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
              have heq := congrArg (fun z ↦ ‖z‖ ^ 2) (htx ω u (ι s))
              have hts : eTime (ι s) = s := eTime.apply_symm_apply s
              rw [hts] at heq
              exact heq
        _ ≤ ((∑ i : Fin (Nat.factorial K), n' i : ℕ) : ℝ) * P := hPowBase.2.2 u
        _ = ((Nat.factorial K * n : ℕ) : ℝ) * P := by rw [hsum]
  · have herr_eq :
        (symmCoopBlockCode code).errorProb hL_sym μ =
          (concatCoopBlockCode fam).errorProb hL_prod μ := by
      rw [CoopBlockCode.errorProb_def, CoopBlockCode.errorProb_def, ← hΦ_map]
      let E : Set ((∀ m, Fin (∏ i : Fin (Nat.factorial K), L' i m)) ×
          ChannelRealization K (∑ i, n' i) × (Fin (∑ i, n' i) → Fin K → ℂ)) :=
        {ω' | ∃ m : CoopMsgIdx K r,
          (concatCoopBlockCode fam).dec m (fun m' ↦ ω'.1 m'.1)
            ((concatCoopBlockCode fam).rxSignal ω' m.1.1) ω'.2.1 ≠ ω'.1 m}
      have hE_meas : MeasurableSet E := by
        have heq :
            E = ⋃ (msg : ∀ m, Fin (∏ i : Fin (Nat.factorial K), L' i m))
                (m : CoopMsgIdx K r),
              ({msg} : Set _) ×ˢ
                {p : ChannelRealization K (∑ i, n' i) × (Fin (∑ i, n' i) → Fin K → ℂ) |
                  (concatCoopBlockCode fam).dec m (fun m' ↦ msg m'.1)
                    ((concatCoopBlockCode fam).rxSignal (msg, p) m.1.1) p.1 ≠ msg m} := by
          ext ⟨msg0, p0⟩
          simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
          constructor
          · rintro ⟨m, hm⟩; exact ⟨msg0, m, rfl, hm⟩
          · rintro ⟨msg, m, rfl, hm⟩; exact ⟨m, hm⟩
        rw [heq]
        refine MeasurableSet.iUnion fun msg ↦ MeasurableSet.iUnion fun m ↦ ?_
        refine (measurableSet_singleton msg).prod ?_
        have hrx_m : Measurable (fun p : ChannelRealization K (∑ i, n' i) ×
              (Fin (∑ i, n' i) → Fin K → ℂ) ↦
            (concatCoopBlockCode fam).rxSignal (msg, p) m.1.1) := by
          have hsum :
              (fun p : ChannelRealization K (∑ i, n' i) × (Fin (∑ i, n' i) → Fin K → ℂ) ↦
                  (concatCoopBlockCode fam).rxSignal (msg, p) m.1.1) =
                fun p t ↦
                  (∑ k' : {k' : Fin K // k' ≠ m.1.1},
                    p.1 t ⟨(m.1.1, k'.1), k'.2.symm⟩ *
                      (concatCoopBlockCode fam).enc k'.1 (fun m' ↦ msg m'.1) p.1 t) +
                    p.2 t m.1.1 := by
            ext p t
            simp [CoopBlockCode.rxSignal_apply, channelOutput_apply, CoopBlockCode.txSignal_apply]
          rw [hsum]
          refine Measurable.add (Measurable.of_eval fun t ↦ Finset.measurable_sum _ fun k' _ ↦
            Measurable.mul ?_ ?_) (by fun_prop)
          · fun_prop
          · exact ((measurable_pi_apply t).comp
              ((concatCoopBlockCode fam).measurable_enc k'.1 _)).comp measurable_fst
        exact (((concatCoopBlockCode fam).measurable_dec m _).comp (hrx_m.prodMk measurable_fst))
          (measurableSet_singleton (msg m)).compl
      rw [Measure.real, Measure.real, Measure.map_apply hΦ_meas hE_meas]
      congr 2
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E]
      refine exists_congr fun m ↦ ?_
      have hrx_eq :
          (fun s ↦ (symmCoopBlockCode code).rxSignal ω m.1.1 (ι s)) =
            (concatCoopBlockCode fam).rxSignal (Φ ω) m.1.1 :=
        funext fun s ↦ hrx ω m.1.1 s
      have hdec_eq :
          ((symmCoopBlockCode code).dec m (fun m' ↦ ω.1 m'.1)
              ((symmCoopBlockCode code).rxSignal ω m.1.1) ω.2.1).1 =
            ((concatCoopBlockCode fam).dec m (fun m' ↦ (Φ ω).1 m'.1)
              ((concatCoopBlockCode fam).rxSignal (Φ ω) m.1.1) (Φ ω).2.1).1 := by
        dsimp only [symmCoopBlockCode]
        have hc := congrArg (fun Y ↦ (concatCoopBlockCode fam).dec m
          (fun m' ↦ Fin.cast (hL_eq m'.1) (ω.1 m'.1)) Y (mapH ω.2.1)) hrx_eq
        exact congrArg Fin.val hc
      constructor
      · intro hne heq
        apply hne
        exact Fin.ext (hdec_eq.trans (congrArg Fin.val heq))
      · intro hne heq
        apply hne
        exact Fin.ext (hdec_eq.symm.trans (congrArg Fin.val heq))
    rw [herr_eq]
    refine hcatErr.trans_eq ?_
    simp_rw [fun i ↦ (hfam i).2]
    simp

end Papers.arxiv_2601_11844
