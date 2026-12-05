module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunqiu Fang, Rongxing Xu, "Codegree
   Thresholds for $\lambda$-Choosability of Graphs", arXiv:2608.16740 (v1),
   https://arxiv.org/abs/2608.16740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16740.LocalBlocking

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Existence and Asymptotic Upper Bound for Codegree Thresholds

This module formalizes under standard Lean axioms the deferred-exposure local blocking lemma,
final exposure, finiteness of the codegree threshold $f(\lambda)$, and the asymptotic upper bound
$f(\lambda) \le 2^{(2q + o(1))|\lambda|}$ for general partitions $\lambda = \{k_1, \ldots, k_q\}$.

## Main declarations

- `Papers.arxiv_2608_16740.measureReal_compl_blockingEvent_le`: local blocking probability
  bound $\mathbb{P}(\neg \mathcal{E}(S, I, \mathbf{P}_I)) \le \varepsilon_I(d)$.
- `Papers.arxiv_2608_16740.not_isLambdaChoosable_of_condD1_condD2`,
  `Papers.arxiv_2608_16740.exists_minCodegree_not_isLambdaChoosable`,
  `Papers.arxiv_2608_16740.codegreeThreshold_lt_top`,
  `Papers.arxiv_2608_16740.codegreeThresholdNat`: final exposure and finiteness of $f(\lambda)$.
- `Papers.arxiv_2608_16740.alphaParam_ge_two_zpow`,
  `Papers.arxiv_2608_16740.rhoSetParam_ge_two_zpow`,
  `Papers.arxiv_2608_16740.rhoSetParam_mul_prod_alphaParam_ge`,
  `Papers.arxiv_2608_16740.layerConst_le_explicit`,
  `Papers.arxiv_2608_16740.totalLayerConst_le_explicit`,
  `Papers.arxiv_2608_16740.blockingError_le_explicit`,
  `Papers.arxiv_2608_16740.codegreeThreshold_asymptotic_upper`,
  `Papers.arxiv_2608_16740.thm_existence`: explicit parameter bounds, asymptotic upper bound,
  and combined existence theorem for $f(\lambda)$.

## Source correspondence

- `20260818.tex`:
  - Section 1, `\label{thm:existence}` (lines 190–196):
    `exists_minCodegree_not_isLambdaChoosable`, `codegreeThreshold_lt_top`,
    `codegreeThreshold_asymptotic_upper`, `thm_existence`.
  - Section 3.2, `\label{lem:local-blocking}` (lines 646–905):
    `measureReal_compl_blockingEvent_le`.
  - Section 3.3, `\label{subsec:final-exposure}` (lines 907–1005):
    `not_isLambdaChoosable_of_condD1_condD2`, `exists_minCodegree_not_isLambdaChoosable`,
    `codegreeThreshold_lt_top`, `codegreeThresholdNat`.
  - Section 3.4, `\label{subsec:threshold}` (lines 1007–1175): `alphaParam_ge_two_zpow`,
    `rhoSetParam_ge_two_zpow`, `rhoSetParam_mul_prod_alphaParam_ge`, `layerConst_le_explicit`,
    `totalLayerConst_le_explicit`, `blockingError_le_explicit`,
    `codegreeThreshold_asymptotic_upper`, `thm_existence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16740

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

universe u

/-! ### Section 3.2: The local blocking lemma -/

section LocalBlocking

private theorem measureReal_step3_bad_le {V : Type u} [Fintype V] {q : ℕ} (hq : 1 ≤ q)
    {k : Fin q → ℕ} {d : ℕ} (hd_pos : 1 ≤ d) (hk : ∀ i, 1 ≤ k i)
    (hd1 : totalLayerConst k / Real.sqrt d ≤ 1)
    (G : SimpleGraph V) (st : BlockingState V k)
    (hI : st.I.Nonempty) (hsub : st.I ⊂ Finset.univ)
    (hd_nbr : d ≤ (G.commonNeighborsOf (st.S : Set V)).ncard) :
    (expMeasure V k d hd_pos hk hd1).real
      {ω | ((layerDom G ω.1 st.S st.I).card : ℝ) ≤
            2 * layerUpperConst k st.I *
              ((G.commonNeighborsOf (st.S : Set V)).ncard : ℝ) / Real.sqrt d ∧
          layerConst k st.I * rhoSetParam k st.I *
              ((G.commonNeighborsOf (st.S : Set V)).ncard : ℝ) /
              (4 * Real.sqrt d) ≤ ((candSet G ω.1 ω.2 st).card : ℝ) ∧
          ¬ BlockingEvent G ω.2 ω.1 st} ≤
      Real.exp (-layerUpperConst k st.I * Real.sqrt d * Real.log (∑ i, k i : ℝ)) := by
  classical
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
  let N := G.commonNeighborsFinset st.S
  have hN_card : (G.commonNeighborsOf (st.S : Set V)).ncard = N.card :=
    (card_commonNeighborsFinset_eq_ncard G st.S).symm
  simp_rw [hN_card] at hd_nbr ⊢
  let cHat := layerUpperConst k st.I
  let cI := layerConst k st.I
  let rhoI := rhoSetParam k st.I
  let Bad3 : SampleSpace V k → Prop := fun ω ↦
    ((layerDom G ω.1 st.S st.I).card : ℝ) ≤ 2 * cHat * (N.card : ℝ) / Real.sqrt d ∧
      cI * rhoI * (N.card : ℝ) / (4 * Real.sqrt d) ≤ ((candSet G ω.1 ω.2 st).card : ℝ) ∧
      ¬ BlockingEvent G ω.2 ω.1 st
  rw [expMeasure_real_eq_sum]
  have hfilt3 : Finset.univ.filter (fun ω : SampleSpace V k ↦ ω ∈ {ω | Bad3 ω}) =
      Finset.univ.filter Bad3 := by ext ω; simp [Bad3]
  have huniv_sw : (@Finset.univ (SampleSpace V k) (instFintypeSampleSpace V k)) = Finset.univ :=
    congr_arg (@Finset.univ _) (Subsingleton.elim _ _)
  rw [hfilt3, huniv_sw, Finset.sum_filter, Fintype.sum_prod_type]
  have hfact_sw : ∀ (label : V → Finset (Fin q)) (L_part : ∀ (_ : V) (i : Fin q), PoolList k i),
      sampleWeight k d (label, L_part) = (∏ v : V, labelProb k d (label v)) *
        ∏ _v : V, ∏ i : Fin q, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹ := fun label _ ↦ by
    rw [sampleWeight_apply, Finset.prod_mul_distrib]; simp_rw [← labelProb_apply]
  let targetBound : ℝ := Real.exp (-cHat * Real.sqrt d * Real.log (∑ i, k i : ℝ))
  have hper_label : ∀ label : V → Finset (Fin q),
      (∑ L_part : ∀ (_ : V) (i : Fin q), PoolList k i,
          if Bad3 (label, L_part) then sampleWeight k d (label, L_part) else 0) ≤
        (∏ v : V, labelProb k d (label v)) * targetBound := by
    intro label; simp_rw [hfact_sw]
    rw [show (∑ L_part : ∀ (_ : V) (i : Fin q), PoolList k i, if Bad3 (label, L_part) then
        (∏ v : V, labelProb k d (label v)) * ∏ _v : V, ∏ i : Fin q,
          ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹ else 0) =
      (∏ v : V, labelProb k d (label v)) *
        ∑ L_part ∈ Finset.univ.filter (fun L_part ↦ Bad3 (label, L_part)),
          ∏ _v : V, ∏ i : Fin q, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹ by
      rw [Finset.mul_sum, Finset.sum_filter]]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun v _ ↦ labelProb_nonneg hk hd1 _)
    by_cases hdom : ((layerDom G label st.S st.I).card : ℝ) ≤ 2 * cHat * (N.card : ℝ) / Real.sqrt d
    · let Coord := V × Fin q
      let eCoord : (∀ (_ : V) (i : Fin q), PoolList k i) ≃ (∀ p : Coord, PoolList k p.2) :=
        ⟨fun L p ↦ L p.1 p.2, fun g v i ↦ g (v, i), fun _ ↦ rfl, fun g ↦ by ext ⟨_, _⟩; rfl⟩
      let S_fixed : Finset Coord := Finset.univ.filter
        (fun p : Coord ↦ p.1 ∈ upperLayer label st.I ∨ (label p.1 = st.I ∧ p.2 ∈ st.I))
      let Rem := (Finset.univ \ S_fixed : Finset Coord)
      let liftG₁ : (∀ p : S_fixed, PoolList k p.1.2) → (∀ (_ : V) (i : Fin q), PoolList k i) :=
        fun g₁ v i ↦ if h : (v, i) ∈ S_fixed then g₁ ⟨(v, i), h⟩ else defaultPoolList hk i
      have hcand_lift : ∀ g : ∀ p : Coord, PoolList k p.2, candSet G label (eCoord.symm g) st =
          candSet G label (liftG₁ (splitDepFun (fun p : Coord ↦ PoolList k p.2) S_fixed g).1)
            st := fun g ↦ by
        let g₁ := (splitDepFun (fun p : Coord ↦ PoolList k p.2) S_fixed g).1
        have hH_ag : ∀ v ∈ upperLayer label st.I,
            label v = label v ∧ eCoord.symm g v = liftG₁ g₁ v := fun v hv ↦
          ⟨rfl, funext fun i ↦ by
            have hm : (v, i) ∈ S_fixed := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hv⟩
            dsimp only [eCoord, Equiv.coe_fn_symm_mk, liftG₁]
            rw [dite_eq_left hm]; exact (splitDepFun_fst_apply S_fixed g ⟨(v, i), hm⟩).symm⟩
        ext u; rw [mem_candSet, mem_candSet, isSurroundedAt_congr_of_upperLayer rfl hH_ag u]
        refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
          and_congr_right fun hlu ↦ forall_congr' fun i ↦ ?_
        have hmem : (u, i.1) ∈ S_fixed :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hlu, i.2⟩⟩
        rw [show eCoord.symm g u i.1 = liftG₁ g₁ u i.1 by simp [liftG₁, hmem, g₁, eCoord]]
      let P₁_c : (∀ p : S_fixed, PoolList k p.1.2) → Prop := fun g₁ ↦
        cI * rhoI * (N.card : ℝ) / (4 * Real.sqrt d) ≤ ((candSet G label (liftG₁ g₁) st).card : ℝ)
      let P₂_c : (∀ p : S_fixed, PoolList k p.1.2) → (∀ p : Rem, PoolList k p.1.2) → Prop :=
        fun g₁ g₂ ↦ ¬ BlockingEvent G
          (eCoord.symm ((splitDepFun (fun p : Coord ↦ PoolList k p.2) S_fixed).symm (g₁, g₂)))
          label st
      have hrewrite_sum : (∑ L_part ∈ Finset.univ.filter (fun L_part ↦ Bad3 (label, L_part)),
          ∏ _v : V, ∏ i : Fin q, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹) =
          ∑ g ∈ Finset.univ.filter (fun g : ∀ p : Coord, PoolList k p.2 ↦
              P₁_c (splitDepFun (fun p : Coord ↦ PoolList k p.2) S_fixed g).1 ∧
              P₂_c (splitDepFun (fun p : Coord ↦ PoolList k p.2) S_fixed g).1
                (splitDepFun (fun p : Coord ↦ PoolList k p.2) S_fixed g).2),
            ∏ p : Coord, ((Nat.choose (k p.2 ^ 2) (k p.2) : ℝ))⁻¹ := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Fintype.sum_equiv eCoord _ _ fun L_part ↦ ?_
        have hiff : Bad3 (label, L_part) ↔
            P₁_c (splitDepFun (fun p : Coord ↦ PoolList k p.2) S_fixed (eCoord L_part)).1 ∧
              P₂_c (splitDepFun (fun p : Coord ↦ PoolList k p.2) S_fixed (eCoord L_part)).1
                (splitDepFun (fun p : Coord ↦ PoolList k p.2) S_fixed (eCoord L_part)).2 := by
          dsimp only [Bad3, P₁_c, P₂_c]
          rw [Prod.mk.eta, Equiv.symm_apply_apply, ← hcand_lift (eCoord L_part),
            Equiv.symm_apply_apply]
          exact ⟨fun ⟨_, hc, hb⟩ ↦ ⟨hc, hb⟩, fun ⟨hc, hb⟩ ↦ ⟨hdom, hc, hb⟩⟩
        rw [← Fintype.prod_prod_type (fun p : Coord ↦ ((Nat.choose (k p.2 ^ 2) (k p.2) : ℝ))⁻¹),
          if_congr hiff rfl rfl]
      rw [hrewrite_sum]
      refine sum_prod_filter_le_of_fiber
        (fun p : Coord ↦ fun _ : PoolList k p.2 ↦ ((Nat.choose (k p.2 ^ 2) (k p.2) : ℝ))⁻¹)
        (fun _ _ ↦ by positivity) (fun p ↦ sum_poolList_inv_eq_one k p.2)
        S_fixed P₁_c P₂_c (Real.exp_nonneg _) fun g₁ hg₁ ↦ ?_
      let R : Finset V := candSet G label (liftG₁ g₁) st
      let J_set : Finset (Fin q) := Finset.univ \ st.I
      have hR_in_Rem : ∀ (u : R) (j : J_set), (u.1, j.1) ∈ Rem := fun u j ↦ by
        rcases mem_candSet.mp u.2 with ⟨_, hu_not_up, _, _, _⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
        rcases (Finset.mem_filter.mp hmem).2 with hup | ⟨_, hjI⟩
        · exact hu_not_up hup
        · exact (Finset.mem_sdiff.mp j.2).2 hjI
      let S_R : Finset Rem := Finset.univ.filter (fun r : Rem ↦ r.1.1 ∈ R ∧ r.1.2 ∈ J_set)
      let eSR : (R × J_set) ≃ S_R :=
        ⟨fun ⟨u, j⟩ ↦ ⟨⟨(u.1, j.1), hR_in_Rem u j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2,
            j.2⟩⟩,
          fun r ↦ (⟨r.1.1.1, (Finset.mem_filter.mp r.2).2.1⟩,
            ⟨r.1.1.2, (Finset.mem_filter.mp r.2).2.2⟩),
          fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl⟩
      let eFree : (∀ r : S_R, PoolList k r.1.1.2) ≃ (∀ (_ : R) (j : J_set), PoolList k j.1) :=
        ⟨fun h u j ↦ h (eSR (u, j)), fun F r ↦ F (eSR.symm r).1 (eSR.symm r).2,
          fun _ ↦ funext fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl, fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl⟩
      have himp_bad : ∀ g₂ : ∀ r : Rem, PoolList k r.1.2, P₂_c g₁ g₂ →
          BadPatch G label (liftG₁ g₁) st R
            (eFree (splitDepFun (fun r : Rem ↦ PoolList k r.1.2) S_R g₂).1) := by
        intro g₂ hnot_blk
        let L_full :=
          eCoord.symm ((splitDepFun (fun p : Coord ↦ PoolList k p.2) S_fixed).symm (g₁, g₂))
        have hL_dom : ∀ v ∈ upperLayer label st.I, L_full v = liftG₁ g₁ v := fun v hv ↦
          funext fun i ↦ by
            have hm : (v, i) ∈ S_fixed := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hv⟩
            change (splitDepFun (fun p : Coord ↦ PoolList k p.2) S_fixed).symm (g₁, g₂) (v, i) = _
            rw [splitDepFun_symm_apply_mem (β := fun p : Coord ↦ PoolList k p.2) (g₁, g₂) hm]
            simp [liftG₁, hm]
        dsimp only [P₂_c] at hnot_blk; rw [blockingEvent_def] at hnot_blk; push Not at hnot_blk
        obtain ⟨ϕ_full, havoid_full, hno_u⟩ := hnot_blk
        let ϕ_base : LayerColoring G (liftG₁ g₁) label st.S st.I := ⟨ϕ_full.1, fun v ↦ by
          rw [fullList_def, ← hL_dom v.1 (mem_upperLayer.mpr (mem_layerDom.mp v.2).1),
            ← fullList_def]
          exact ϕ_full.2 v⟩
        rw [badPatch_def]; refine ⟨ϕ_base, (avoidsPools_def st.halfSets ϕ_base).mpr
          ((avoidsPools_def st.halfSets ϕ_full).mp havoid_full), fun u hall ↦ ?_⟩
        rcases mem_candSet.mp u.2 with ⟨huN, _, _, hlu, hpres_lift⟩
        have hpres_full : ∀ i : st.I, (L_full u.1 i.1).1 ⊆ (st.halfSets i).1 := fun i ↦ by
          have hm : (u.1, i.1) ∈ S_fixed :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hlu, i.2⟩⟩
          have heq_i : L_full u.1 i.1 = liftG₁ g₁ u.1 i.1 := by
            change (splitDepFun (fun p : Coord ↦ PoolList k p.2) S_fixed).symm (g₁, g₂)
              (u.1, i.1) = _
            rw [splitDepFun_symm_apply_mem (β := fun p : Coord ↦ PoolList k p.2) (g₁, g₂) hm]
            simp [liftG₁, hm]
          exact heq_i ▸ hpres_lift i
        obtain ⟨j, hj_not, hnot_sub⟩ := hno_u u.1 (mem_layerSet.mpr hlu) huN hpres_full
        apply hnot_sub
        let j_sub : J_set := ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_not⟩⟩
        have hm_not : (u.1, j) ∉ S_fixed := (Finset.mem_sdiff.mp (hR_in_Rem u j_sub)).2
        have h_eq_free : L_full u.1 j =
            eFree (splitDepFun (fun r : Rem ↦ PoolList k r.1.2) S_R g₂).1 u j_sub := by
          change (splitDepFun (fun p : Coord ↦ PoolList k p.2) S_fixed).symm (g₁, g₂) (u.1, j) = _
          rw [splitDepFun_symm_apply_notMem (β := fun p : Coord ↦ PoolList k p.2) (g₁, g₂) hm_not]
          exact (splitDepFun_fst_apply S_R g₂ (eSR (u, j_sub))).symm
        have huse_eq : useColors ϕ_base u.1 j = useColors ϕ_full u.1 j := by
          ext c; simp only [mem_useColors]; exact Iff.rfl
        change (L_full u.1 j).1 ⊆ useColors ϕ_full u.1 j
        rw [h_eq_free, ← huse_eq]; exact hall j_sub
      rw [Finset.filter_congr_decidable Finset.univ _ _]
      let P₁_rem : (∀ r : S_R, PoolList k r.1.1.2) → Prop :=
        fun h ↦ BadPatch G label (liftG₁ g₁) st R (eFree h)
      have hsub_rem : Finset.univ.filter (P₂_c g₁) ⊆ Finset.univ.filter
          (fun g₂ : ∀ r : Rem, PoolList k r.1.2 ↦
            P₁_rem (splitDepFun (fun r : Rem ↦ PoolList k r.1.2) S_R g₂).1) :=
        fun g₂ hg₂ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, himp_bad g₂ (Finset.mem_filter.mp hg₂).2⟩
      calc (∑ g₂ ∈ Finset.univ.filter (P₂_c g₁),
              ∏ r : Rem, ((Nat.choose (k r.1.2 ^ 2) (k r.1.2) : ℝ))⁻¹)
          ≤ ∑ g₂ ∈ Finset.univ.filter (fun g₂ : ∀ r : Rem, PoolList k r.1.2 ↦
                P₁_rem (splitDepFun (fun r : Rem ↦ PoolList k r.1.2) S_R g₂).1),
              ∏ r : Rem, ((Nat.choose (k r.1.2 ^ 2) (k r.1.2) : ℝ))⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_rem
              (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
        _ = ∑ h ∈ Finset.univ.filter P₁_rem,
              ∏ r : S_R, ((Nat.choose (k r.1.1.2 ^ 2) (k r.1.1.2) : ℝ))⁻¹ := by
            rw [Finset.sum_filter]
            refine (Fintype.sum_equiv (splitDepFun (fun r : Rem ↦ PoolList k r.1.2) S_R) _
              (fun p ↦ if P₁_rem p.1 then
                (∏ r : S_R, ((Nat.choose (k r.1.1.2 ^ 2) (k r.1.1.2) : ℝ))⁻¹) *
                ∏ r : (Finset.univ \ S_R : Finset Rem),
                  ((Nat.choose (k r.1.1.2 ^ 2) (k r.1.1.2) : ℝ))⁻¹ else 0)
              fun g₂ ↦ by rw [prod_splitDepFun S_R
                (fun r _ ↦ ((Nat.choose (k r.1.2 ^ 2) (k r.1.2) : ℝ))⁻¹) g₂]).trans ?_
            rw [Fintype.sum_prod_type]
            have hrest_one : (∑ _h₂ : ∀ r : (Finset.univ \ S_R : Finset Rem), PoolList k r.1.1.2,
                ∏ r : (Finset.univ \ S_R : Finset Rem),
                  ((Nat.choose (k r.1.1.2 ^ 2) (k r.1.1.2) : ℝ))⁻¹) = 1 := by
              rw [← Fintype.prod_sum (fun (r : (Finset.univ \ S_R : Finset Rem))
                (_ : PoolList k r.1.1.2) ↦ ((Nat.choose (k r.1.1.2 ^ 2) (k r.1.1.2) : ℝ))⁻¹)]
              exact Finset.prod_eq_one fun r _ ↦ sum_poolList_inv_eq_one k r.1.1.2
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun h _ ↦ ?_
            change (∑ _h₂, if BadPatch G label (liftG₁ g₁) st R (eFree h) then _ * _ else 0) =
              if BadPatch G label (liftG₁ g₁) st R (eFree h) then _ else 0
            by_cases hh : BadPatch G label (liftG₁ g₁) st R (eFree h)
            · simp only [hh, ↓reduceIte, ← Finset.mul_sum, hrest_one, mul_one]
            · simp only [hh, ↓reduceIte, Finset.sum_const_zero]
        _ = ∑ _F ∈ Finset.univ.filter (BadPatch G label (liftG₁ g₁) st R),
              ∏ _u : R, ∏ j : J_set, ((Nat.choose (k j.1 ^ 2) (k j.1) : ℝ))⁻¹ := by
            rw [Finset.sum_filter, Finset.sum_filter]; refine Fintype.sum_equiv eFree _ _ fun h ↦ ?_
            have hprod_eq : (∏ r : S_R, ((Nat.choose (k r.1.1.2 ^ 2) (k r.1.1.2) : ℝ))⁻¹) =
                ∏ _u : R, ∏ j : J_set, ((Nat.choose (k j.1 ^ 2) (k j.1) : ℝ))⁻¹ := by
              rw [← Fintype.prod_equiv eSR
                (fun p : R × J_set ↦ ((Nat.choose (k p.2.1 ^ 2) (k p.2.1) : ℝ))⁻¹)
                (fun r : S_R ↦ ((Nat.choose (k r.1.1.2 ^ 2) (k r.1.1.2) : ℝ))⁻¹)
                (fun _ ↦ rfl), Fintype.prod_prod_type]
            change (if BadPatch G label (liftG₁ g₁) st R (eFree h) then _ else 0) = _
            split_ifs <;> [exact hprod_eq; rfl]
        _ ≤ Real.exp (((layerDom G label st.S st.I).card : ℝ) * Real.log (∑ i, k i : ℝ) -
              (R.card : ℝ) * ∏ j ∈ J_set, alphaParam k j) :=
            sum_freeWeight_badPatch_le hq hk G label (liftG₁ g₁) st R
              (fun u hu ↦ (mem_candSet.mp hu).2.2.1)
        _ ≤ targetBound := by
            apply Real.exp_le_exp.mpr
            have hlog_nn : 0 ≤ Real.log (∑ i, k i : ℝ) := Real.log_nonneg (by
              exact_mod_cast hq.trans (by
                simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hk i))
            have hprod_pos : 0 < rhoI * ∏ j ∈ J_set, alphaParam k j :=
              mul_pos (rhoSetParam_pos hk st.I) (Finset.prod_pos fun j _ ↦ alphaParam_pos hk j)
            have hcI_eq : cI * (rhoI * ∏ j ∈ J_set, alphaParam k j) =
                12 * cHat * Real.log (∑ i, k i : ℝ) := by
              dsimp only [cI, rhoI, cHat, J_set]
              rw [layerConst_of_ssubset hI hsub, div_mul_cancel₀ _ hprod_pos.ne']
            have h1 := mul_le_mul_of_nonneg_right hdom hlog_nn
            have h2 := mul_le_mul_of_nonneg_right hg₁
              (Finset.prod_nonneg (s := J_set) fun j _ ↦ (alphaParam_pos hk j).le)
            have h3 : (cI * rhoI * (N.card : ℝ) / (4 * Real.sqrt d)) *
                (∏ j ∈ J_set, alphaParam k j) =
                (3 * cHat * (N.card : ℝ) / Real.sqrt d) * Real.log (∑ i, k i : ℝ) := by
              rw [show (cI * rhoI * (N.card : ℝ) / (4 * Real.sqrt d)) *
                (∏ j ∈ J_set, alphaParam k j) = ((N.card : ℝ) / (4 * Real.sqrt d)) *
                  (cI * (rhoI * ∏ j ∈ J_set, alphaParam k j)) by ring, hcI_eq]; ring
            have h4 : cHat * Real.sqrt d ≤ cHat * (N.card : ℝ) / Real.sqrt d := by
              have hcHat_nn : 0 ≤ cHat := by
                dsimp only [cHat]; rw [layerUpperConst_def]
                exact Finset.sum_nonneg fun J _ ↦ layerConst_nonneg hk J
              have hd_real : (d : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast hd_nbr
              rw [le_div_iff₀ hsqrt_pos]
              calc cHat * Real.sqrt d * Real.sqrt d = cHat * (d : ℝ) := by
                    rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg d)]
                _ ≤ cHat * (N.card : ℝ) := mul_le_mul_of_nonneg_left hd_real hcHat_nn
            have h5 := mul_le_mul_of_nonneg_right h4 hlog_nn
            have h23 : (3 * cHat * (N.card : ℝ) / Real.sqrt d) * Real.log (∑ i, k i : ℝ) ≤
                (R.card : ℝ) * ∏ j ∈ J_set, alphaParam k j := h3 ▸ h2
            calc ((layerDom G label st.S st.I).card : ℝ) * Real.log (∑ i, k i : ℝ) -
                  (R.card : ℝ) * ∏ j ∈ J_set, alphaParam k j
                ≤ (2 * cHat * (N.card : ℝ) / Real.sqrt d) * Real.log (∑ i, k i : ℝ) -
                    (3 * cHat * (N.card : ℝ) / Real.sqrt d) * Real.log (∑ i, k i : ℝ) := by
                  linarith [h1, h23]
              _ = -((cHat * (N.card : ℝ) / Real.sqrt d) * Real.log (∑ i, k i : ℝ)) := by ring
              _ ≤ -((cHat * Real.sqrt d) * Real.log (∑ i, k i : ℝ)) := neg_le_neg h5
              _ = -cHat * Real.sqrt d * Real.log (∑ i, k i : ℝ) := by ring
    · rw [show Finset.univ.filter (fun L_part ↦ Bad3 (label, L_part)) = ∅ by
        ext L_part; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; exact fun hb ↦ hdom hb.1, Finset.sum_empty]
      exact Real.exp_nonneg _
  have hsum_lbl : (∑ label : V → Finset (Fin q), ∏ v : V, labelProb k d (label v)) = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ ↦ sum_labelProb_eq_one hd_pos
  calc (∑ label : V → Finset (Fin q), ∑ L_part : ∀ (_ : V) (i : Fin q), PoolList k i,
          if Bad3 (label, L_part) then sampleWeight k d (label, L_part) else 0)
      ≤ ∑ label : V → Finset (Fin q), (∏ v : V, labelProb k d (label v)) * targetBound :=
        Finset.sum_le_sum fun label _ ↦ hper_label label
    _ = targetBound := by rw [← Finset.sum_mul, hsum_lbl, one_mul]

/-- Local blocking lemma: if $1 \le d \le \delta_q(G)$ and
$\widetilde{c} / \sqrt{d} \le 1 / 8$, then for every state $(S, I, \mathbf{P}_I)$ with
$I \ne \varnothing$, $\mathbb{P}(\neg \mathcal{E}(S, I, \mathbf{P}_I)) \le \varepsilon_I(d)$. -/
theorem measureReal_compl_blockingEvent_le {V : Type u} [Fintype V] {q : ℕ} (hq : 1 ≤ q)
    {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i) {d : ℕ} (hd_pos : 1 ≤ d)
    (G : SimpleGraph V) (hd_min : d ≤ minCodegree G q)
    (hd8 : totalLayerConst k / Real.sqrt d ≤ 1 / 8)
    (st : BlockingState V k) (hI : st.I.Nonempty) :
    (expMeasure V k d hd_pos hk (by linarith)).real
      {ω | ¬ BlockingEvent G ω.2 ω.1 st} ≤ blockingError k st.I d := by
  classical
  have hd1 : totalLayerConst k / Real.sqrt d ≤ 1 := by linarith
  have hq_lt_V : q < Fintype.card V := lt_card_of_one_le_minCodegree (hd_pos.trans hd_min)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
  induction hrem : q - st.I.card using Nat.strong_induction_on generalizing st with
  | ind n ih =>
    have hS_le_q : st.S.card ≤ q := by rw [st.card_eq]; simpa using Finset.card_le_univ st.I
    have hd_nbr : d ≤ (G.commonNeighborsFinset st.S).card :=
      hd_min.trans (minCodegree_le_card_commonNeighborsFinset_of_card_le hq_lt_V.le hS_le_q)
    let N := G.commonNeighborsFinset st.S
    by_cases htop : st.I = Finset.univ
    · rw [expMeasure_real_eq_sum, sum_sampleWeight_filter_eq]
      have hset_univ : Finset.univ.filter (fun f : V → VertexOutcome k ↦
            (sampleEquiv V k).symm f ∈ {ω : SampleSpace V k | ¬ BlockingEvent G ω.2 ω.1 st}) =
          Finset.univ.filter (fun f : V → VertexOutcome k ↦
            ∀ w ∈ N, ¬ ((f w).1 = st.I ∧ ∀ i : st.I, ((f w).2 i.1).1 ⊆ (st.halfSets i).1)) := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
          sampleEquiv_symm_fst, sampleEquiv_symm_snd, blockingEvent_univ_iff htop, mem_layerSet, N,
          ← G.coe_commonNeighborsFinset st.S, Finset.mem_coe]
        push Not; simp only [htop]; tauto
      rw [hset_univ, prod_weight_forall_mem_eq (vertexWeight k d) (sum_vertexWeight_eq_one k hd_pos)
        N (fun _ x ↦ ¬ (x.1 = st.I ∧ ∀ i : st.I, (x.2 i.1).1 ⊆ (st.halfSets i).1))]
      have hw_hit : (∑ x ∈ Finset.univ.filter
          (fun x : VertexOutcome k ↦ x.1 = st.I ∧ ∀ i : st.I, (x.2 i.1).1 ⊆ (st.halfSets i).1),
          vertexWeight k d x) = rhoSetParam k Finset.univ / Real.sqrt d := by
        rw [sum_vertexWeight_label_eq_and_subset_halfSets k d hI st.halfSets, htop,
          layerConst_univ hq k, one_mul]
      have hw_miss : (∑ x ∈ Finset.univ.filter (fun x : VertexOutcome k ↦
          ¬ (x.1 = st.I ∧ ∀ i : st.I, (x.2 i.1).1 ⊆ (st.halfSets i).1)),
          vertexWeight k d x) = 1 - rhoSetParam k Finset.univ / Real.sqrt d := by
        have hadd := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x : VertexOutcome k ↦ x.1 = st.I ∧ ∀ i : st.I, (x.2 i.1).1 ⊆ (st.halfSets i).1)
          (vertexWeight k d)
        linarith [sum_vertexWeight_eq_one k hd_pos]
      have hrho_div_le1 : rhoSetParam k Finset.univ / Real.sqrt d ≤ 1 := by
        have hc_le : layerConst k Finset.univ ≤ totalLayerConst k :=
          layerConst_le_totalLayerConst hk (htop ▸ hI)
        rw [layerConst_univ hq k] at hc_le
        exact (div_le_div_of_nonneg_right (rhoSetParam_le_one hk Finset.univ) hsqrt_pos.le).trans
          ((div_le_div_of_nonneg_right hc_le hsqrt_pos.le).trans hd1)
      have hrate_ge : rhoSetParam k Finset.univ * Real.sqrt d ≤
          (N.card : ℝ) * (rhoSetParam k Finset.univ / Real.sqrt d) := by
        have hd_real : (d : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast hd_nbr
        rw [mul_div_assoc', le_div_iff₀ hsqrt_pos]
        calc rhoSetParam k Finset.univ * Real.sqrt d * Real.sqrt d
            = rhoSetParam k Finset.univ * (d : ℝ) := by
              rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg d)]
          _ ≤ (N.card : ℝ) * rhoSetParam k Finset.univ := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right hd_real
                (rhoSetParam_pos hk Finset.univ).le
      simp_rw [hw_miss]; rw [Finset.prod_const, htop, blockingError_univ hq k d]
      exact (one_sub_pow_le_exp_neg_mul hrho_div_le1 N.card).trans
        (Real.exp_le_exp.mpr (by linarith))
    · have hsub : st.I ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr htop
      have hd_nbr_ncard : d ≤ (G.commonNeighborsOf (st.S : Set V)).ncard :=
        (card_commonNeighborsFinset_eq_ncard G st.S) ▸ hd_nbr
      let P := expMeasure V k d hd_pos hk hd1
      let cHat := layerUpperConst k st.I
      let cI := layerConst k st.I
      let rhoI := rhoSetParam k st.I
      let E1a : Set (SampleSpace V k) :=
        {ω | 2 * cHat * (N.card : ℝ) / Real.sqrt d < ((layerDom G ω.1 st.S st.I).card : ℝ)}
      let E1b : Set (SampleSpace V k) :=
        {ω | (N.card : ℝ) / 4 < ((failSurrSet G ω.1 ω.2 st).card : ℝ)}
      let E2 : Set (SampleSpace V k) :=
        {ω | ((layerDom G ω.1 st.S st.I).card : ℝ) ≤ 2 * cHat * (N.card : ℝ) / Real.sqrt d ∧
          ((failSurrSet G ω.1 ω.2 st).card : ℝ) ≤ (N.card : ℝ) / 4 ∧
          ((candSet G ω.1 ω.2 st).card : ℝ) < cI * rhoI * (N.card : ℝ) / (4 * Real.sqrt d)}
      let E3 : Set (SampleSpace V k) :=
        {ω | ((layerDom G ω.1 st.S st.I).card : ℝ) ≤ 2 * cHat * (N.card : ℝ) / Real.sqrt d ∧
          cI * rhoI * (N.card : ℝ) / (4 * Real.sqrt d) ≤ ((candSet G ω.1 ω.2 st).card : ℝ) ∧
          ¬ BlockingEvent G ω.2 ω.1 st}
      have hcover_events : {ω : SampleSpace V k | ¬ BlockingEvent G ω.2 ω.1 st} ⊆
          E1a ∪ (E1b ∪ (E2 ∪ E3)) := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_union, E1a, E1b, E2, E3] at hω ⊢
        by_cases h1a : 2 * cHat * (N.card : ℝ) / Real.sqrt d <
            ((layerDom G ω.1 st.S st.I).card : ℝ)
        · exact Or.inl h1a
        · push Not at h1a
          by_cases h1b : (N.card : ℝ) / 4 < ((failSurrSet G ω.1 ω.2 st).card : ℝ)
          · exact Or.inr (Or.inl h1b)
          · push Not at h1b
            by_cases h2 : ((candSet G ω.1 ω.2 st).card : ℝ) <
                cI * rhoI * (N.card : ℝ) / (4 * Real.sqrt d)
            · exact Or.inr (Or.inr (Or.inl ⟨h1a, h1b, h2⟩))
            · push Not at h2; exact Or.inr (Or.inr (Or.inr ⟨h1a, h2, hω⟩))
      have hE1a_le : P.real E1a ≤ Real.exp (-cHat * Real.sqrt d / 3) := by
        have hcHat_nn : 0 ≤ cHat := by
          dsimp only [cHat]; rw [layerUpperConst_def]
          exact Finset.sum_nonneg fun J _ ↦ layerConst_nonneg hk J
        let p_up : unitInterval := ⟨cHat / Real.sqrt d, div_nonneg hcHat_nn hsqrt_pos.le,
          (div_le_div_of_nonneg_right (layerUpperConst_le_totalLayerConst hk st.I)
            hsqrt_pos.le).trans hd1⟩
        change (expMeasure V k d hd_pos hk hd1).real E1a ≤ _
        rw [expMeasure_real_eq_sum, sum_sampleWeight_filter_eq]
        have hE1a_set :
            Finset.univ.filter (fun f : V → VertexOutcome k ↦ (sampleEquiv V k).symm f ∈ E1a) =
            Finset.univ.filter (fun f : V → VertexOutcome k ↦
              2 * ((N.card : ℝ) * (p_up : ℝ)) <
                ((N.filter (fun u ↦ st.I ⊂ (f u).1)).card : ℝ)) := by
          ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, E1a, Set.mem_ofPred_eq,
            sampleEquiv_symm_fst]
          have hdom_card : layerDom G (fun v ↦ (f v).1) st.S st.I =
              N.filter (fun u ↦ st.I ⊂ (f u).1) := by
            ext u
            rw [mem_layerDom, Finset.mem_filter, ← G.coe_commonNeighborsFinset st.S,
              Finset.mem_coe]
            exact and_comm
          rw [hdom_card, show 2 * cHat * (N.card : ℝ) / Real.sqrt d =
            2 * ((N.card : ℝ) * (p_up : ℝ)) by
              change _ = 2 * ((N.card : ℝ) * (cHat / Real.sqrt d)); ring]
        rw [hE1a_set, prod_weight_card_filter_eq_binomial_real (vertexWeight k d)
          (sum_vertexWeight_eq_one k hd_pos) N (fun x ↦ st.I ⊂ x.1) p_up
          (sum_vertexWeight_ssubset_eq k d st.I)
          (fun m : ℕ ↦ 2 * ((N.card : ℝ) * (p_up : ℝ)) < (m : ℝ))]
        have hrate_d : cHat * Real.sqrt d ≤ (N.card : ℝ) * (p_up : ℝ) := by
          change cHat * Real.sqrt d ≤ (N.card : ℝ) * (cHat / Real.sqrt d)
          have hd_real : (d : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast hd_nbr
          rw [mul_div_assoc', le_div_iff₀ hsqrt_pos]
          calc cHat * Real.sqrt d * Real.sqrt d = cHat * (d : ℝ) := by
                rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg d)]
            _ ≤ (N.card : ℝ) * cHat := by
                rw [mul_comm]; exact mul_le_mul_of_nonneg_right hd_real hcHat_nn
        exact (binomial_real_gt_two_mul_le_exp N.card p_up).trans
          (Real.exp_le_exp.mpr (by linarith))
      have hE1b_le : P.real E1b ≤ 4 * ∑ j ∈ Finset.univ \ st.I,
            (Nat.choose (k j ^ 2) ((k j ^ 2 + 1) / 2) : ℝ) * blockingError k (insert j st.I) d := by
        let J_comp : Finset (Fin q) := Finset.univ \ st.I
        let Bad_u : V → SampleSpace V k → Prop := fun u ω ↦ ∃ (huN : u ∈ N) (j : J_comp)
          (Pj : HalfSet k j.1), ¬ BlockingEvent G ω.2 ω.1
            (st.extend (fun h ↦ notMem_commonNeighborsOf_of_mem h
                (G.coe_commonNeighborsFinset st.S ▸ Finset.mem_coe.mpr huN))
              (Finset.mem_sdiff.mp j.2).2 Pj)
        have hN_pos : 0 < (N.card : ℝ) :=
          Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos 0) (hd_pos.trans hd_nbr))
        have hsub_1b : E1b ⊆
            {ω | (N.card : ℝ) / 4 ≤ ((N.filter (fun u ↦ Bad_u u ω)).card : ℝ)} := fun ω hω ↦ by
          simp only [E1b, Set.mem_ofPred_eq] at hω ⊢
          have hfs_sub : failSurrSet G ω.1 ω.2 st ⊆ N.filter (fun u ↦ Bad_u u ω) := fun u hu ↦ by
            rcases mem_failSurrSet.mp hu with ⟨huN_of, hu_not_up, hnot_surr⟩
            have huN : u ∈ N := Finset.mem_coe.mp (G.coe_commonNeighborsFinset st.S ▸ huN_of)
            rw [isSurroundedAt_def] at hnot_surr; push Not at hnot_surr
            obtain ⟨j, hj_not, Pj, _, hnot_blk⟩ := hnot_surr huN_of hu_not_up
            exact Finset.mem_filter.mpr ⟨huN, huN,
              ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_not⟩⟩, Pj, hnot_blk⟩
          have hcard_le : ((failSurrSet G ω.1 ω.2 st).card : ℝ) ≤
              ((N.filter (fun u ↦ Bad_u u ω)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hfs_sub)
          linarith
        have hper_u : ∀ u ∈ N, P.real {ω | Bad_u u ω} ≤ ∑ j ∈ J_comp,
            (Nat.choose (k j ^ 2) ((k j ^ 2 + 1) / 2) : ℝ) *
              blockingError k (insert j st.I) d := fun u huN ↦ by
          have hset_u : {ω : SampleSpace V k | Bad_u u ω} = ⋃ p : Σ j : J_comp, HalfSet k j.1,
              {ω : SampleSpace V k | ¬ BlockingEvent G ω.2 ω.1
                (st.extend (fun h ↦ notMem_commonNeighborsOf_of_mem h
                    (G.coe_commonNeighborsFinset st.S ▸ Finset.mem_coe.mpr huN))
                  (Finset.mem_sdiff.mp p.1.2).2 p.2)} := by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Bad_u]
            exact ⟨fun ⟨_, j, Pj, hb⟩ ↦ ⟨⟨j, Pj⟩, hb⟩, fun ⟨⟨j, Pj⟩, hb⟩ ↦ ⟨huN, j, Pj, hb⟩⟩
          rw [hset_u]; refine (MeasureTheory.measureReal_iUnion_fintype_le _).trans ?_
          rw [Fintype.sum_sigma]
          refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (le_of_eq (Finset.sum_coe_sort J_comp _))
          have hj_not : j.1 ∉ st.I := (Finset.mem_sdiff.mp j.2).2
          have hI_lt : st.I.card < q := by simpa using Finset.card_lt_card hsub
          calc (∑ Pj : HalfSet k j.1, P.real {ω | ¬ BlockingEvent G ω.2 ω.1
                (st.extend (fun h ↦ notMem_commonNeighborsOf_of_mem h
                    (G.coe_commonNeighborsFinset st.S ▸ Finset.mem_coe.mpr huN))
                  hj_not Pj)})
              ≤ ∑ _Pj : HalfSet k j.1, blockingError k (insert j.1 st.I) d :=
                  Finset.sum_le_sum fun Pj _ ↦ by
                    let st' := st.extend (fun h ↦ notMem_commonNeighborsOf_of_mem h
                      (G.coe_commonNeighborsFinset st.S ▸ Finset.mem_coe.mpr huN)) hj_not Pj
                    have hst'_I : st'.I = insert j.1 st.I := extend_I_eq st _ hj_not Pj
                    have hcard' : st'.I.card = st.I.card + 1 :=
                      hst'_I ▸ Finset.card_insert_of_notMem hj_not
                    exact hst'_I ▸ ih (q - st'.I.card) (by omega) st'
                      (hst'_I ▸ Finset.insert_nonempty j.1 st.I) rfl
            _ = (Nat.choose (k j.1 ^ 2) ((k j.1 ^ 2 + 1) / 2) : ℝ) *
                  blockingError k (insert j.1 st.I) d := by
                  rw [Finset.sum_const, Finset.card_univ, card_halfSet, nsmul_eq_mul]
        calc P.real E1b
            ≤ P.real {ω | (N.card : ℝ) / 4 ≤ ((N.filter (fun u ↦ Bad_u u ω)).card : ℝ)} :=
              MeasureTheory.measureReal_mono hsub_1b
          _ ≤ (∑ u ∈ N, P.real {ω | Bad_u u ω}) / ((N.card : ℝ) / 4) :=
              expMeasure_real_card_ge_le_div k d hd_pos hk hd1 N Bad_u (by positivity)
          _ ≤ (∑ _u ∈ N, ∑ j ∈ J_comp, (Nat.choose (k j ^ 2) ((k j ^ 2 + 1) / 2) : ℝ) *
                blockingError k (insert j st.I) d) / ((N.card : ℝ) / 4) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum hper_u) (by positivity)
          _ = 4 * ∑ j ∈ J_comp, (Nat.choose (k j ^ 2) ((k j ^ 2 + 1) / 2) : ℝ) *
                blockingError k (insert j st.I) d := by
              rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hN_pos.ne']
      have hE2_le : P.real E2 ≤ Real.exp (-cI * rhoI * Real.sqrt d / 16) := by
        have h := measureReal_step2_bad_le hd_pos hk hd8 G st hI hd_nbr_ncard
        simp_rw [← card_commonNeighborsFinset_eq_ncard G st.S] at h
        exact h
      have hE3_le : P.real E3 ≤ Real.exp (-cHat * Real.sqrt d * Real.log (∑ i, k i : ℝ)) := by
        have h := measureReal_step3_bad_le hq hd_pos hk hd1 G st hI hsub hd_nbr_ncard
        simp_rw [← card_commonNeighborsFinset_eq_ncard G st.S] at h
        exact h
      have hunion_le : P.real (E1a ∪ (E1b ∪ (E2 ∪ E3))) ≤
          P.real E1a + P.real E1b + P.real E2 + P.real E3 := by
        have hu1 := MeasureTheory.measureReal_union_le E1a (E1b ∪ (E2 ∪ E3)) (μ := P)
        have hu2 := MeasureTheory.measureReal_union_le E1b (E2 ∪ E3) (μ := P)
        have hu3 := MeasureTheory.measureReal_union_le E2 E3 (μ := P)
        linarith
      rw [blockingError_of_ssubset hI hsub d]
      exact (MeasureTheory.measureReal_mono hcover_events).trans (by linarith)

end LocalBlocking

/-! ### Section 3.3: Final exposure and finiteness of $f(\lambda)$ -/

section FinalExposure

private def emptyBlockingState (V : Type u) {q : ℕ} (k : Fin q → ℕ) : BlockingState V k where
  S := ∅
  I := ∅
  card_eq := rfl
  halfSets i := False.elim (Finset.notMem_empty _ i.2)

/-- Final exposure lemma: if $d \ge 1$ satisfies conditions `(D1)` and `(D2)`, then every finite
graph $G$ with $\delta_q(G) \ge d$ fails to be $\lambda$-choosable. -/
theorem not_isLambdaChoosable_of_condD1_condD2 {V : Type u} [Fintype V]
    {q : ℕ} (hq : 1 ≤ q) {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i)
    {d : ℕ} (hd_pos : 1 ≤ d)
    (hD1 : totalLayerConst k / Real.sqrt d +
      ∑ i : Fin q, (Nat.choose (k i ^ 2) ((k i ^ 2 + 1) / 2) : ℝ) * blockingError k {i} d ≤ 1 / 16)
    (hD2 : 16 * totalLayerConst k * Real.log (∑ i, k i : ℝ) / Real.sqrt d ≤
      ∏ i : Fin q, alphaParam k i)
    (G : SimpleGraph V) (hd_min : d ≤ minCodegree G q) :
    ¬ IsLambdaChoosable G (LambdaPartition.ofTuple hq k hk) := by
  classical
  have hsum_err_nn : 0 ≤ ∑ i : Fin q,
      (Nat.choose (k i ^ 2) ((k i ^ 2 + 1) / 2) : ℝ) * blockingError k {i} d :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (blockingError_nonneg k {i} d)
  have hd8 : totalLayerConst k / Real.sqrt d ≤ 1 / 8 := by linarith
  have hd1 : totalLayerConst k / Real.sqrt d ≤ 1 := by linarith
  have hq_lt_V : q < Fintype.card V := lt_card_of_one_le_minCodegree (hd_pos.trans hd_min)
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let P := expMeasure V k d hd_pos hk hd1
  let st₀ : BlockingState V k := emptyBlockingState V k
  have hnot_surr_le : ∀ a : V, P.real {ω | ¬ IsSurroundedAt G ω.2 ω.1 st₀ a} ≤ 1 / 16 := by
    intro a
    have hcov : {ω : SampleSpace V k | ¬ IsSurroundedAt G ω.2 ω.1 st₀ a} ⊆
        {ω | (ω.1 a).Nonempty} ∪ ⋃ (p : Σ i : Fin q, HalfSet k i),
          {ω | ¬ BlockingEvent G ω.2 ω.1
            (st₀.extend (Finset.notMem_empty a) (Finset.notMem_empty p.1) p.2)} := by
      intro ω hnot; rw [Set.mem_ofPred_eq, isSurroundedAt_def] at hnot; push Not at hnot
      rw [Set.mem_union, Set.mem_ofPred_eq]
      by_cases hup : a ∈ upperLayer ω.1 st₀.I
      · left; rwa [mem_upperLayer, show st₀.I = ∅ from rfl, Finset.empty_ssubset] at hup
      · right
        have haN : a ∈ G.commonNeighborsOf (st₀.S : Set V) :=
          SimpleGraph.mem_commonNeighborsOf.mpr fun _ h ↦ False.elim (Finset.notMem_empty _ h)
        obtain ⟨j, _, Pj, _, hblk⟩ := hnot haN hup
        exact Set.mem_iUnion.mpr ⟨⟨j, Pj⟩, hblk⟩
    have hlab : P.real {ω | (ω.1 a).Nonempty} = totalLayerConst k / Real.sqrt d :=
      expMeasure_real_label_nonempty k d hd_pos hk hd1 a
    have huni : P.real (⋃ p : Σ i : Fin q, HalfSet k i, {ω | ¬ BlockingEvent G ω.2 ω.1
          (st₀.extend (Finset.notMem_empty a) (Finset.notMem_empty p.1) p.2)}) ≤
        ∑ i : Fin q, (Nat.choose (k i ^ 2) ((k i ^ 2 + 1) / 2) : ℝ) * blockingError k {i} d := by
      refine (MeasureTheory.measureReal_iUnion_fintype_le _).trans ?_
      rw [Fintype.sum_sigma]; refine Finset.sum_le_sum fun i _ ↦ ?_
      calc (∑ Pj : HalfSet k i, P.real {ω | ¬ BlockingEvent G ω.2 ω.1
            (st₀.extend (Finset.notMem_empty a) (Finset.notMem_empty i) Pj)})
          ≤ ∑ _Pj : HalfSet k i, blockingError k {i} d := Finset.sum_le_sum fun Pj _ ↦ by
              let st' := st₀.extend (Finset.notMem_empty a) (Finset.notMem_empty i) Pj
              have hI_eq : st'.I = {i} := by
                rw [extend_I_eq st₀ (Finset.notMem_empty a) (Finset.notMem_empty i) Pj]; rfl
              simpa only [hI_eq] using measureReal_compl_blockingEvent_le hq hk hd_pos G hd_min
                hd8 st' (hI_eq ▸ Finset.singleton_nonempty i)
        _ = (Nat.choose (k i ^ 2) ((k i ^ 2 + 1) / 2) : ℝ) * blockingError k {i} d := by
            rw [Finset.sum_const, Finset.card_univ, card_halfSet, nsmul_eq_mul]
    exact (MeasureTheory.measureReal_mono hcov).trans
      ((MeasureTheory.measureReal_union_le _ _).trans (by linarith))
  have hc_pos : 0 < totalLayerConst k :=
    lt_of_lt_of_le zero_lt_one (one_le_totalLayerConst hq hk)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
  let badA : Set (SampleSpace V k) :=
    {ω | (n : ℝ) / 2 < ((Finset.univ.filter (fun a : V ↦ ¬ IsSurroundedAt G ω.2 ω.1 st₀ a)).card :
      ℝ)}
  let badB : Set (SampleSpace V k) :=
    {ω | 4 * totalLayerConst k * (n : ℝ) / Real.sqrt d < ((upperLayer ω.1 st₀.I).card : ℝ)}
  have hbadA_le : P.real badA ≤ 1 / 8 := by
    have hsub : badA ⊆ {ω | (n : ℝ) / 2 ≤
        ((Finset.univ.filter (fun a : V ↦ ¬ IsSurroundedAt G ω.2 ω.1 st₀ a)).card : ℝ)} :=
      fun _ h ↦ le_of_lt (by simpa only [badA, Set.mem_ofPred_eq] using h)
    calc P.real badA
        ≤ P.real {ω | (n : ℝ) / 2 ≤ ((Finset.univ.filter
            (fun a : V ↦ ¬ IsSurroundedAt G ω.2 ω.1 st₀ a)).card : ℝ)} :=
          MeasureTheory.measureReal_mono hsub
      _ ≤ (∑ a : V, P.real {ω | ¬ IsSurroundedAt G ω.2 ω.1 st₀ a}) / ((n : ℝ) / 2) :=
          expMeasure_real_card_ge_le_div k d hd_pos hk hd1 Finset.univ
            (fun a ω ↦ ¬ IsSurroundedAt G ω.2 ω.1 st₀ a) (by positivity)
      _ ≤ (∑ _a : V, (1 / 16 : ℝ)) / ((n : ℝ) / 2) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ ↦ hnot_surr_le a) (by positivity)
      _ = 1 / 8 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; change ((n : ℝ) * _) / _ = _
          field_simp [hn_pos.ne']; norm_num
  have hbadB_le : P.real badB ≤ 1 / 4 := by
    have hsub : badB ⊆ {ω | 4 * totalLayerConst k * (n : ℝ) / Real.sqrt d ≤
        ((Finset.univ.filter (fun v : V ↦ (ω.1 v).Nonempty)).card : ℝ)} := fun ω hω ↦ by
      simp only [badB, Set.mem_ofPred_eq] at hω ⊢
      have hup_eq : upperLayer ω.1 st₀.I = Finset.univ.filter (fun v : V ↦ (ω.1 v).Nonempty) := by
        ext v; simp [mem_upperLayer, show st₀.I = ∅ from rfl, Finset.empty_ssubset]
      exact hup_eq ▸ le_of_lt hω
    calc P.real badB
        ≤ P.real {ω | 4 * totalLayerConst k * (n : ℝ) / Real.sqrt d ≤
            ((Finset.univ.filter (fun v : V ↦ (ω.1 v).Nonempty)).card : ℝ)} :=
          MeasureTheory.measureReal_mono hsub
      _ ≤ (∑ v : V, P.real {ω | (ω.1 v).Nonempty}) /
            (4 * totalLayerConst k * (n : ℝ) / Real.sqrt d) :=
          expMeasure_real_card_ge_le_div k d hd_pos hk hd1 Finset.univ
            (fun v ω ↦ (ω.1 v).Nonempty) (by positivity)
      _ = 1 / 4 := by
          have hl : ∀ v : V, P.real {ω | (ω.1 v).Nonempty} = totalLayerConst k / Real.sqrt d :=
            fun v ↦ expMeasure_real_label_nonempty k d hd_pos hk hd1 v
          simp_rw [hl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          change ((n : ℝ) * (totalLayerConst k / Real.sqrt d)) / _ = _
          field_simp [hc_pos.ne', hn_pos.ne', hsqrt_pos.ne']
  have hgood_ex : ∃ ω : SampleSpace V k, ω ∉ badA ∧ ω ∉ badB := by
    by_contra hall; push Not at hall
    have huniv : (Set.univ : Set (SampleSpace V k)) ⊆ badA ∪ badB := fun ω _ ↦
      by_cases (fun h : ω ∈ badA ↦ Or.inl h) (fun h ↦ Or.inr (hall ω h))
    have h1 : (1 : ℝ) ≤ P.real (badA ∪ badB) :=
      MeasureTheory.probReal_univ (μ := P) ▸ MeasureTheory.measureReal_mono huniv
    linarith [MeasureTheory.measureReal_union_le badA badB (μ := P)]
  obtain ⟨⟨label₀, L₀⟩, hnotA, hnotB⟩ := hgood_ex
  simp only [badA, badB, Set.mem_ofPred_eq, not_lt] at hnotA hnotB
  let A : Finset V := Finset.univ.filter (fun a : V ↦ IsSurroundedAt G L₀ label₀ st₀ a)
  have hA_card : (n : ℝ) / 2 ≤ (A.card : ℝ) := by
    have hsplit : A.card + (Finset.univ.filter (fun a : V ↦
        ¬ IsSurroundedAt G L₀ label₀ st₀ a)).card = n := by
      simpa only [Finset.card_univ] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset V)) (p := fun a : V ↦ IsSurroundedAt G L₀ label₀ st₀ a)
    have hreal : (A.card : ℝ) + ((Finset.univ.filter (fun a : V ↦
        ¬ IsSurroundedAt G L₀ label₀ st₀ a)).card : ℝ) = (n : ℝ) := by exact_mod_cast hsplit
    linarith
  have hA_disj : Disjoint A (upperLayer label₀ st₀.I) := Finset.disjoint_left.mpr fun a ha ↦
    ((isSurroundedAt_def G L₀ label₀ st₀ a).mp (Finset.mem_filter.mp ha).2).2.1
  have hA_surr : ∀ u ∈ A, IsSurroundedAt G L₀ label₀ st₀ u := fun u hu ↦
    (Finset.mem_filter.mp hu).2
  have hdom_card : ((layerDom G label₀ st₀.S st₀.I).card : ℝ) ≤
      4 * totalLayerConst k * (n : ℝ) / Real.sqrt d := by
    have hdom_sub : layerDom G label₀ st₀.S st₀.I ⊆ upperLayer label₀ st₀.I := fun v hv ↦
      mem_upperLayer.mpr (mem_layerDom.mp hv).1
    exact (Nat.cast_le.mpr (Finset.card_le_card hdom_sub)).trans hnotB
  have hlog_nn : 0 ≤ Real.log (∑ i, k i : ℝ) := Real.log_nonneg (by
    exact_mod_cast hq.trans (by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hk i))
  have hprod_alpha_pos : 0 < ∏ i : Fin q, alphaParam k i :=
    Finset.prod_pos fun i _ ↦ alphaParam_pos hk i
  have hprod_eq : (∏ j ∈ Finset.univ \ st₀.I, alphaParam k j) = ∏ i : Fin q, alphaParam k i := by
    change (∏ j ∈ Finset.univ \ (∅ : Finset (Fin q)), alphaParam k j) = _
    rw [Finset.sdiff_empty]
  have hexp_neg : ((layerDom G label₀ st₀.S st₀.I).card : ℝ) * Real.log (∑ i, k i : ℝ) -
      (A.card : ℝ) * (∏ j ∈ Finset.univ \ st₀.I, alphaParam k j) < 0 := by
    have h1 := mul_le_mul_of_nonneg_right hdom_card hlog_nn
    have h2 : (4 * totalLayerConst k * (n : ℝ) / Real.sqrt d) * Real.log (∑ i, k i : ℝ) ≤
        ((n : ℝ) / 4) * (∏ i : Fin q, alphaParam k i) := by
      have hmul := mul_le_mul_of_nonneg_right hD2 (by positivity : 0 ≤ (n : ℝ) / 4)
      linarith [show (4 * totalLayerConst k * (n : ℝ) / Real.sqrt d) * Real.log (∑ i, k i : ℝ) =
        (16 * totalLayerConst k * Real.log (∑ i, k i : ℝ) / Real.sqrt d) * ((n : ℝ) / 4) by ring,
        show (∏ i : Fin q, alphaParam k i) * ((n : ℝ) / 4) =
          ((n : ℝ) / 4) * (∏ i : Fin q, alphaParam k i) by ring]
    have h3 : ((n : ℝ) / 2) * (∏ i : Fin q, alphaParam k i) ≤
        (A.card : ℝ) * (∏ j ∈ Finset.univ \ st₀.I, alphaParam k j) :=
      hprod_eq ▸ mul_le_mul_of_nonneg_right hA_card hprod_alpha_pos.le
    linarith [mul_pos (by positivity : 0 < (n : ℝ) / 4) hprod_alpha_pos]
  obtain ⟨L', _, _, hL'_block⟩ :=
    exists_lists_blocking_all_layerColorings hq hk G label₀ L₀ st₀ A hA_disj hA_surr hexp_neg
  intro hchoos; rw [isLambdaChoosable_iff_forall_type] at hchoos
  have hassign : IsLambdaAssignment (fullList L') (LambdaPartition.ofTuple hq k hk) :=
    IsLambdaAssignment.of_disjoint_finset_pools (X := colorPool k) (L_part := fun v i ↦ (L' v i).1)
      (LambdaPartition.parts_ofTuple hq k hk).symm (pairwise_disjoint_colorPool k)
      (fun v i ↦ (L' v i).2.1) (fun v i ↦ (L' v i).2.2) (fun v ↦ fullList_def L' v)
  obtain ⟨C, hC⟩ := hchoos (PoolColor k) (fullList L') hassign
  let ϕ : LayerColoring G L' label₀ st₀.S st₀.I :=
    ⟨SimpleGraph.Coloring.mk (fun v ↦ C v.1) (fun hadj heq ↦ C.valid hadj heq), fun v ↦ hC v.1⟩
  obtain ⟨u, _, hu_blk⟩ :=
    hL'_block ϕ ((avoidsPools_def _ _).mpr fun _ i ↦ False.elim (Finset.notMem_empty _ i.2))
  have huse := hu_blk (C u).1 (Finset.notMem_empty _) (mem_fullList_iff.mp (hC u))
  rw [mem_useColors] at huse; obtain ⟨_, v, hadj, hcol⟩ := huse
  exact C.valid hadj hcol.symm

/-- For every partition $\lambda$, there exists $D \ge 1$ such that every finite graph $G$ with
$\delta_q(G) \ge D$ is not $\lambda$-choosable. -/
theorem exists_minCodegree_not_isLambdaChoosable (lam : LambdaPartition) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      D ≤ minCodegree G lam.numParts → ¬ IsLambdaChoosable G lam := by
  obtain ⟨k, hk, hparts, _⟩ := lam.exists_tuple
  have hlam : LambdaPartition.ofTuple lam.one_le_numParts k hk = lam :=
    LambdaPartition.ext ((LambdaPartition.parts_ofTuple lam.one_le_numParts k hk).trans hparts)
  have hq : 1 ≤ lam.numParts := lam.one_le_numParts
  have hsqrt : Tendsto (fun d : ℕ ↦ Real.sqrt (d : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hc_tend : Tendsto (fun d : ℕ ↦ totalLayerConst k / Real.sqrt (d : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have herr_tend : Tendsto (fun d : ℕ ↦ ∑ i : Fin lam.numParts,
      (Nat.choose (k i ^ 2) ((k i ^ 2 + 1) / 2) : ℝ) * blockingError k {i} d) atTop (nhds 0) := by
    have hterm : ∀ i : Fin lam.numParts, Tendsto (fun d : ℕ ↦
        (Nat.choose (k i ^ 2) ((k i ^ 2 + 1) / 2) : ℝ) * blockingError k {i} d) atTop (nhds 0) :=
      fun i ↦ by simpa using
        (tendsto_blockingError_zero hk (Finset.singleton_nonempty i)).const_mul _
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hterm i
  have hD1_ev : ∀ᶠ d : ℕ in atTop, totalLayerConst k / Real.sqrt (d : ℝ) +
      ∑ i : Fin lam.numParts,
        (Nat.choose (k i ^ 2) ((k i ^ 2 + 1) / 2) : ℝ) * blockingError k {i} d ≤ 1 / 16 :=
    (hc_tend.add herr_tend).eventually (Iic_mem_nhds (by norm_num))
  have hD2_ev : ∀ᶠ d : ℕ in atTop,
      16 * totalLayerConst k * Real.log (∑ i, k i : ℝ) / Real.sqrt (d : ℝ) ≤
        ∏ i : Fin lam.numParts, alphaParam k i :=
    (tendsto_const_nhds.div_atTop hsqrt).eventually
      (Iic_mem_nhds (Finset.prod_pos fun i _ ↦ alphaParam_pos hk i))
  obtain ⟨D, hD⟩ := ((eventually_ge_atTop 1).and (hD1_ev.and hD2_ev)).exists
  refine ⟨D, hD.1, fun G hmin ↦ hlam ▸ not_isLambdaChoosable_of_condD1_condD2 hq hk hD.1
    hD.2.1 hD.2.2 G hmin⟩

/-- Finiteness of the codegree threshold: $f(\lambda) < \infty$ for every partition $\lambda$. -/
theorem codegreeThreshold_lt_top (lam : LambdaPartition) : codegreeThreshold lam < ⊤ := by
  obtain ⟨D, _, hD⟩ := exists_minCodegree_not_isLambdaChoosable.{0} lam
  exact lt_of_le_of_lt (codegreeThreshold_le_coe_iff.mpr fun G _ hmin ↦ hD G hmin)
    (WithTop.coe_lt_top D)

/-- Natural-number value of the finite codegree threshold $f(\lambda)$. -/
noncomputable def codegreeThresholdNat (lam : LambdaPartition) : ℕ :=
  (codegreeThreshold lam).toNat

theorem codegreeThresholdNat_def (lam : LambdaPartition) :
    codegreeThresholdNat lam = (codegreeThreshold lam).toNat := by rw [codegreeThresholdNat]

@[simp] theorem coe_codegreeThresholdNat (lam : LambdaPartition) :
    (codegreeThresholdNat lam : ℕ∞) = codegreeThreshold lam :=
  ENat.natCast_toNat (codegreeThreshold_lt_top lam).ne

theorem one_le_codegreeThresholdNat (lam : LambdaPartition) : 1 ≤ codegreeThresholdNat lam := by
  rw [← Nat.cast_le (α := ℕ∞), coe_codegreeThresholdNat, Nat.cast_one]
  exact one_le_codegreeThreshold lam

theorem codegreeThresholdNat_le_iff {lam : LambdaPartition} {d : ℕ} :
    codegreeThresholdNat lam ≤ d ↔ codegreeThreshold lam ≤ (d : ℕ∞) := by
  rw [← coe_codegreeThresholdNat lam, Nat.cast_le]

theorem le_codegreeThresholdNat_iff {lam : LambdaPartition} {d : ℕ} :
    d ≤ codegreeThresholdNat lam ↔ (d : ℕ∞) ≤ codegreeThreshold lam := by
  rw [← coe_codegreeThresholdNat lam, Nat.cast_le]

theorem not_isLambdaChoosable_of_codegreeThresholdNat_le {V : Type u} [Fintype V]
    {G : SimpleGraph V} {lam : LambdaPartition} (hcard : lam.numParts ≤ Fintype.card V)
    (hd : codegreeThresholdNat lam ≤ minCodegree G lam.numParts) :
    ¬ IsLambdaChoosable G lam :=
  not_isLambdaChoosable_of_codegreeThreshold_le (codegreeThresholdNat_le_iff.mp hd) hcard le_rfl

theorem exists_isLambdaChoosable_of_lt_codegreeThresholdNat (lam : LambdaPartition) {d : ℕ}
    (hd : d < codegreeThresholdNat lam) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      lam.numParts ≤ Fintype.card V ∧ d ≤ minCodegree G lam.numParts ∧ IsLambdaChoosable G lam := by
  by_contra hnone
  have hle : codegreeThresholdNat lam ≤ d := codegreeThresholdNat_le_iff.mpr <|
    codegreeThreshold_le_coe_iff.{0}.mpr fun {V} inst G hcard hmin hchoos ↦
      hnone ⟨V, inst, G, hcard, hmin, hchoos⟩
  omega

end FinalExposure

/-! ### Section 3.4: Asymptotic upper bound and Theorem 1.1 -/

section ThresholdUpperBound

/-- Lower bound $\alpha_i \ge 2^{-(k_i + 1)}$. -/
theorem alphaParam_ge_two_zpow {q : ℕ} {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i) (i : Fin q) :
    (2 : ℝ) ^ (-(k i + 1 : ℤ)) ≤ alphaParam k i := by
  rw [alphaParam_def]
  exact half_binomial_ratio_ge (hk i) (floor_sq_div_two_add_one_ge_ceil (k i))

private lemma two_zpow_sum_eq_prod {α : Type*} (s : Finset α) (f : α → ℕ) :
    (2 : ℝ) ^ (-(s.card : ℤ) - ∑ i ∈ s, (f i : ℤ)) = ∏ i ∈ s, (2 : ℝ) ^ (-(f i + 1 : ℤ)) := by
  classical
  rw [show -(s.card : ℤ) - ∑ i ∈ s, (f i : ℤ) = ∑ i ∈ s, -(f i + 1 : ℤ) by
    simp only [neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const]; ring]
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (by norm_num), ih]

/-- Lower bound $\rho_I \ge 2^{-|I| - \sum_{i \in I} k_i}$. -/
theorem rhoSetParam_ge_two_zpow {q : ℕ} {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i)
    (I : Finset (Fin q)) :
    (2 : ℝ) ^ (-(I.card : ℤ) - ∑ i ∈ I, (k i : ℤ)) ≤ rhoSetParam k I := by
  rw [rhoSetParam_def, two_zpow_sum_eq_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
    half_binomial_ratio_ge (hk i) (ceil_sq_div_two_eq (k i)).le

/-- Combined lower bound $\rho_I \prod_{j \notin I} \alpha_j \ge 2^{-q - |\lambda|}$. -/
theorem rhoSetParam_mul_prod_alphaParam_ge {q : ℕ} {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i)
    (I : Finset (Fin q)) :
    (2 : ℝ) ^ (-(q : ℤ) - ∑ i, (k i : ℤ)) ≤
      rhoSetParam k I * ∏ j ∈ Finset.univ \ I, alphaParam k j := by
  have halpha : (2 : ℝ) ^ (-((Finset.univ \ I).card : ℤ) - ∑ j ∈ Finset.univ \ I, (k j : ℤ)) ≤
      ∏ j ∈ Finset.univ \ I, alphaParam k j := by
    rw [two_zpow_sum_eq_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ alphaParam_ge_two_zpow hk j
  have hmul := mul_le_mul (rhoSetParam_ge_two_zpow hk I) halpha (by positivity)
    (rhoSetParam_pos hk I).le
  have hcard : (I.card : ℤ) + ((Finset.univ \ I).card : ℤ) = (q : ℤ) := by
    have hc := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin q)) I
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hc
    exact_mod_cast (Nat.add_comm _ _ ▸ hc)
  have hsum : (∑ i ∈ I, (k i : ℤ)) + ∑ j ∈ Finset.univ \ I, (k j : ℤ) =
      ∑ i : Fin q, (k i : ℤ) := by rw [add_comm]; exact Finset.sum_sdiff (Finset.subset_univ I)
  have hexp : (-(I.card : ℤ) - ∑ i ∈ I, (k i : ℤ)) +
      (-((Finset.univ \ I).card : ℤ) - ∑ j ∈ Finset.univ \ I, (k j : ℤ)) =
      -(q : ℤ) - ∑ i, (k i : ℤ) := by linarith
  rwa [← zpow_add₀ (by norm_num), hexp] at hmul

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr h.le

/-- Explicit upper bound $c_I \le (12 \cdot 2^{2q + |\lambda|} \ln |\lambda|)^{q - |I|}$ for
nonempty $I \subseteq \mathrm{Fin}\,q$ whenever $|\lambda| \ge 2$. -/
theorem layerConst_le_explicit {q : ℕ} {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i)
    (hsum : 2 ≤ ∑ i, k i) :
    ∀ {I : Finset (Fin q)}, I.Nonempty →
      layerConst k I ≤
        (12 * (2 : ℝ) ^ (2 * q + ∑ i, k i) * Real.log (∑ i, k i : ℝ)) ^ (q - I.card) := by
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (∑ i, k i : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hsum))
  have hbase_ge1 : 1 ≤ 12 * (2 : ℝ) ^ (2 * q + ∑ i, k i) * Real.log (∑ i, k i : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * q + ∑ i, k i) := by exact_mod_cast Nat.one_le_two_pow
    nlinarith
  intro I
  induction hrem : q - I.card using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    intro hI
    by_cases htop : I = Finset.univ
    · have hq : 1 ≤ q := Nat.succ_le_of_lt hI.choose.pos
      rw [htop, layerConst_univ hq, show n = 0 by
        rw [← hrem, htop, Finset.card_univ, Fintype.card_fin, Nat.sub_self], pow_zero]
    · have hsub : I ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr htop
      have hI_lt : I.card < q := by simpa using Finset.card_lt_card hsub
      let B : ℝ := 12 * (2 : ℝ) ^ (2 * q + ∑ i, k i) * Real.log (∑ i, k i : ℝ)
      have hhat : layerUpperConst k I ≤ (2 : ℝ) ^ q * B ^ (q - I.card - 1) := by
        rw [layerUpperConst_def]
        calc (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin q) ↦ I ⊂ J), layerConst k J)
            ≤ ∑ _J ∈ Finset.univ.filter (fun J : Finset (Fin q) ↦ I ⊂ J), B ^ (q - I.card - 1) :=
              Finset.sum_le_sum fun J hJ ↦ by
                have hJss : I ⊂ J := (Finset.mem_filter.mp hJ).2
                have hJ_lt : I.card < J.card := Finset.card_lt_card hJss
                have hJ_le : J.card ≤ q := by simpa using Finset.card_le_univ J
                exact (ih (q - J.card) (by omega) rfl (hI.mono hJss.subset)).trans
                  (pow_le_pow_right₀ hbase_ge1 (by omega))
          _ = ((Finset.univ.filter (fun J : Finset (Fin q) ↦ I ⊂ J)).card : ℝ) *
                B ^ (q - I.card - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ q * B ^ (q - I.card - 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) _)
              exact_mod_cast (Finset.card_filter_le _ _).trans
                (by simp [Fintype.card_finset, Fintype.card_fin])
      have hinv : (rhoSetParam k I * ∏ j ∈ Finset.univ \ I, alphaParam k j)⁻¹ ≤
          (2 : ℝ) ^ (q + ∑ i, k i) := by
        have hpow : ((2 : ℝ) ^ (-(q : ℤ) - ∑ i, (k i : ℤ)))⁻¹ = (2 : ℝ) ^ (q + ∑ i, k i) := by
          rw [← zpow_neg, show -(-(q : ℤ) - ∑ i, (k i : ℤ)) = ((q + ∑ i, k i : ℕ) : ℤ) by
            push_cast; ring, zpow_natCast]
        exact hpow ▸ inv_anti₀ (by positivity) (rhoSetParam_mul_prod_alphaParam_ge hk I)
      rw [layerConst_of_ssubset hI hsub, div_eq_mul_inv]
      have hlog_nn : 0 ≤ Real.log (∑ i, k i : ℝ) := by linarith
      have hden_nn : 0 ≤ (rhoSetParam k I * ∏ j ∈ Finset.univ \ I, alphaParam k j)⁻¹ :=
        inv_nonneg.mpr (mul_nonneg (rhoSetParam_pos hk I).le
          (Finset.prod_nonneg fun j _ ↦ (alphaParam_pos hk j).le))
      have hB_nn : 0 ≤ B := zero_le_one.trans hbase_ge1
      calc 12 * layerUpperConst k I * Real.log (∑ i, k i : ℝ) *
            (rhoSetParam k I * ∏ j ∈ Finset.univ \ I, alphaParam k j)⁻¹
          ≤ 12 * ((2 : ℝ) ^ q * B ^ (q - I.card - 1)) * Real.log (∑ i, k i : ℝ) *
              (2 : ℝ) ^ (q + ∑ i, k i) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hhat (by norm_num)) hlog_nn) hinv hden_nn
              (mul_nonneg (mul_nonneg (by norm_num)
                (mul_nonneg (by positivity) (pow_nonneg hB_nn _))) hlog_nn)
        _ = B * B ^ (q - I.card - 1) := by
            have h2q : (2 : ℝ) ^ q * (2 : ℝ) ^ (q + ∑ i, k i) = (2 : ℝ) ^ (2 * q + ∑ i, k i) := by
              rw [← pow_add]; congr 1; omega
            dsimp only [B]
            linear_combination -B ^ (q - I.card - 1) * 12 * Real.log (∑ i, k i : ℝ) * h2q
        _ = B ^ n := by rw [← pow_succ', show q - I.card - 1 + 1 = q - I.card by omega, hrem]

/-- Explicit upper bound $\widetilde{c} \le 2^q (12 \cdot 2^{2q + |\lambda|} \ln |\lambda|)^{q - 1}$
for every partition $\lambda$ with $q \ge 1$ and $|\lambda| \ge 2$. -/
theorem totalLayerConst_le_explicit {q : ℕ} (hq : 1 ≤ q) {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i)
    (hsum : 2 ≤ ∑ i, k i) :
    totalLayerConst k ≤
      (2 : ℝ) ^ q *
        (12 * (2 : ℝ) ^ (2 * q + ∑ i, k i) * Real.log (∑ i, k i : ℝ)) ^ (q - 1) := by
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (∑ i, k i : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hsum))
  have hbase_ge1 : 1 ≤ 12 * (2 : ℝ) ^ (2 * q + ∑ i, k i) * Real.log (∑ i, k i : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * q + ∑ i, k i) := by exact_mod_cast Nat.one_le_two_pow
    nlinarith
  rw [totalLayerConst_def]
  let B : ℝ := 12 * (2 : ℝ) ^ (2 * q + ∑ i, k i) * Real.log (∑ i, k i : ℝ)
  calc (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin q) ↦ I.Nonempty), layerConst k I)
      ≤ ∑ _I ∈ Finset.univ.filter (fun I : Finset (Fin q) ↦ I.Nonempty), B ^ (q - 1) :=
        Finset.sum_le_sum fun I hI ↦ by
          have hI_ne : I.Nonempty := (Finset.mem_filter.mp hI).2
          have hcard : 1 ≤ I.card := Finset.Nonempty.card_pos hI_ne
          exact (layerConst_le_explicit hk hsum hI_ne).trans
            (pow_le_pow_right₀ hbase_ge1 (by omega))
    _ = ((Finset.univ.filter (fun I : Finset (Fin q) ↦ I.Nonempty)).card : ℝ) * B ^ (q - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ q * B ^ (q - 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) _)
        exact_mod_cast (Finset.card_filter_le _ _).trans
          (by simp [Fintype.card_finset, Fintype.card_fin])

private theorem blockingError_le_aux {q : ℕ} {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i)
    (hsum : 3 ≤ ∑ i, k i) (d : ℕ) :
    ∀ {I : Finset (Fin q)}, I.Nonempty →
      blockingError k I d ≤
        3 * ((q + 1 : ℝ) ^ (q - I.card)) * (∏ j ∈ Finset.univ \ I, (4 * (2 : ℝ) ^ (k j ^ 2))) *
          Real.exp (-(2 : ℝ) ^ (-(q : ℤ) - ∑ i, (k i : ℤ)) * Real.sqrt d / 16) := by
  have hlog1 : 1 ≤ Real.log (∑ i, k i : ℝ) :=
    (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < ∑ i, k i))).mpr
      (Real.exp_one_lt_three.le.trans (by exact_mod_cast hsum))
  have hz_le1 : (2 : ℝ) ^ (-(q : ℤ) - ∑ i, (k i : ℤ)) ≤ 1 := by
    have hs : (0 : ℤ) ≤ ∑ i, (k i : ℤ) := Finset.sum_nonneg fun i _ ↦ Int.natCast_nonneg _
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  let E₀ : ℝ := Real.exp (-(2 : ℝ) ^ (-(q : ℤ) - ∑ i, (k i : ℤ)) * Real.sqrt d / 16)
  intro I
  induction hrem : q - I.card using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    intro hI
    by_cases htop : I = Finset.univ
    · have hq : 1 ≤ q := Nat.succ_le_of_lt hI.choose.pos
      have h0 : n = 0 := by rw [← hrem, htop, Finset.card_univ, Fintype.card_fin, Nat.sub_self]
      rw [htop, blockingError_univ hq k d, Finset.sdiff_self, Finset.prod_empty, h0, pow_zero,
        mul_one, mul_one]
      have hrho : (2 : ℝ) ^ (-(q : ℤ) - ∑ i, (k i : ℤ)) ≤ rhoSetParam k Finset.univ := by
        simpa using rhoSetParam_mul_prod_alphaParam_ge hk (Finset.univ : Finset (Fin q))
      have hexp : Real.exp (-rhoSetParam k Finset.univ * Real.sqrt d) ≤ E₀ := by
        apply Real.exp_le_exp.mpr
        have h1 : (2 : ℝ) ^ (-(q : ℤ) - ∑ i, (k i : ℤ)) * Real.sqrt d / 16 ≤
            rhoSetParam k Finset.univ * Real.sqrt d :=
          (div_le_self (by positivity) (by norm_num)).trans
            (mul_le_mul_of_nonneg_right hrho (Real.sqrt_nonneg d))
        linarith
      linarith [hexp, show (0 : ℝ) ≤ E₀ from Real.exp_nonneg _]
    · have hsub : I ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr htop
      have hI_lt : I.card < q := by simpa using Finset.card_lt_card hsub
      have hhat : 1 ≤ layerUpperConst k I := one_le_layerUpperConst hk hsub
      have hcI_rho : (2 : ℝ) ^ (-(q : ℤ) - ∑ i, (k i : ℤ)) ≤ layerConst k I * rhoSetParam k I := by
        have hden_pos : 0 < rhoSetParam k I * ∏ j ∈ Finset.univ \ I, alphaParam k j :=
          mul_pos (rhoSetParam_pos hk I) (Finset.prod_pos fun j _ ↦ alphaParam_pos hk j)
        have hcI_eq : layerConst k I * (rhoSetParam k I * ∏ j ∈ Finset.univ \ I, alphaParam k j) =
            12 * layerUpperConst k I * Real.log (∑ i, k i : ℝ) := by
          rw [layerConst_of_ssubset hI hsub, div_mul_cancel₀ _ hden_pos.ne']
        have hprod_le1 : (∏ j ∈ Finset.univ \ I, alphaParam k j) ≤ 1 :=
          Finset.prod_le_one₀ (fun j _ ↦ (alphaParam_pos hk j).le) fun j _ ↦ alphaParam_le_one hk j
        have h2 : layerConst k I * (rhoSetParam k I * ∏ j ∈ Finset.univ \ I, alphaParam k j) ≤
            layerConst k I * rhoSetParam k I := by
          rw [← mul_assoc]
          exact mul_le_of_le_one_right
            (mul_nonneg (layerConst_nonneg hk I) (rhoSetParam_pos hk I).le) hprod_le1
        exact hz_le1.trans (by nlinarith)
      have hsqrt_nn : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
      have h1 : Real.exp (-layerUpperConst k I * Real.sqrt d / 3) ≤ E₀ := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right (hz_le1.trans hhat) hsqrt_nn
        have h16 : (2 : ℝ) ^ (-(q : ℤ) - ∑ i, (k i : ℤ)) * Real.sqrt d / 16 ≤
            (2 : ℝ) ^ (-(q : ℤ) - ∑ i, (k i : ℤ)) * Real.sqrt d / 3 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
        linarith
      have h2 : Real.exp (-layerConst k I * rhoSetParam k I * Real.sqrt d / 16) ≤ E₀ :=
        Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hcI_rho hsqrt_nn])
      have h3 : Real.exp (-layerUpperConst k I * Real.sqrt d * Real.log (∑ i, k i : ℝ)) ≤ E₀ := by
        apply Real.exp_le_exp.mpr
        have ha : (2 : ℝ) ^ (-(q : ℤ) - ∑ i, (k i : ℤ)) * Real.sqrt d / 16 ≤ 1 * Real.sqrt d :=
          (div_le_self (by positivity) (by norm_num)).trans
            (by linarith [mul_le_mul_of_nonneg_right hz_le1 hsqrt_nn])
        have hb : 1 * Real.sqrt d ≤
            layerUpperConst k I * Real.log (∑ i, k i : ℝ) * Real.sqrt d :=
          mul_le_mul_of_nonneg_right (by nlinarith) hsqrt_nn
        linarith [show layerUpperConst k I * Real.sqrt d * Real.log (∑ i, k i : ℝ) =
          layerUpperConst k I * Real.log (∑ i, k i : ℝ) * Real.sqrt d by ring]
      have hsum_j : 4 * ∑ j ∈ Finset.univ \ I,
          (Nat.choose (k j ^ 2) ((k j ^ 2 + 1) / 2) : ℝ) * blockingError k (insert j I) d ≤
          (q : ℝ) * (3 * ((q + 1 : ℝ) ^ (q - I.card - 1)) *
            (∏ r ∈ Finset.univ \ I, (4 * (2 : ℝ) ^ (k r ^ 2))) * E₀) := by
        rw [Finset.mul_sum]
        calc (∑ j ∈ Finset.univ \ I, 4 * ((Nat.choose (k j ^ 2) ((k j ^ 2 + 1) / 2) : ℝ) *
                blockingError k (insert j I) d))
            ≤ ∑ _j ∈ Finset.univ \ I, 3 * ((q + 1 : ℝ) ^ (q - I.card - 1)) *
                (∏ r ∈ Finset.univ \ I, (4 * (2 : ℝ) ^ (k r ^ 2))) * E₀ := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_not : j ∉ I := (Finset.mem_sdiff.mp hj).2
              have hcard' : (insert j I).card = I.card + 1 := Finset.card_insert_of_notMem hj_not
              have hih := ih (q - (insert j I).card) (by omega) rfl (Finset.insert_nonempty j I)
              have hprod_eq : (4 * (2 : ℝ) ^ (k j ^ 2)) *
                  (∏ r ∈ Finset.univ \ insert j I, (4 * (2 : ℝ) ^ (k r ^ 2))) =
                  ∏ r ∈ Finset.univ \ I, (4 * (2 : ℝ) ^ (k r ^ 2)) := by
                have hsdiff_eq : Finset.univ \ I = insert j (Finset.univ \ insert j I) := by
                  ext r; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
                  by_cases hr : r = j <;> simp [hr, hj_not]
                conv_rhs => rw [hsdiff_eq, Finset.prod_insert (by simp)]
              have hch : (Nat.choose (k j ^ 2) ((k j ^ 2 + 1) / 2) : ℝ) ≤ (2 : ℝ) ^ (k j ^ 2) := by
                exact_mod_cast Nat.choose_le_two_pow (k j ^ 2) ((k j ^ 2 + 1) / 2)
              calc 4 * ((Nat.choose (k j ^ 2) ((k j ^ 2 + 1) / 2) : ℝ) *
                    blockingError k (insert j I) d)
                  ≤ 4 * ((2 : ℝ) ^ (k j ^ 2) *
                      (3 * ((q + 1 : ℝ) ^ (q - (insert j I).card)) *
                        (∏ r ∈ Finset.univ \ insert j I, (4 * (2 : ℝ) ^ (k r ^ 2))) * E₀)) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul hch hih (blockingError_nonneg k _ d) (by positivity))
                      (by norm_num)
                _ = 3 * ((q + 1 : ℝ) ^ (q - I.card - 1)) *
                      (∏ r ∈ Finset.univ \ I, (4 * (2 : ℝ) ^ (k r ^ 2))) * E₀ := by
                    rw [show q - (insert j I).card = q - I.card - 1 by omega, ← hprod_eq]; ring
          _ = ((Finset.univ \ I).card : ℝ) * (3 * ((q + 1 : ℝ) ^ (q - I.card - 1)) *
                (∏ r ∈ Finset.univ \ I, (4 * (2 : ℝ) ^ (k r ^ 2))) * E₀) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (q : ℝ) * (3 * ((q + 1 : ℝ) ^ (q - I.card - 1)) *
                (∏ r ∈ Finset.univ \ I, (4 * (2 : ℝ) ^ (k r ^ 2))) * E₀) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast (Finset.card_le_univ _).trans (by simp)
      have hge1 : 1 ≤ ((q + 1 : ℝ) ^ (q - I.card - 1)) *
          (∏ r ∈ Finset.univ \ I, (4 * (2 : ℝ) ^ (k r ^ 2))) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (Finset.one_le_prod₀ fun r _ ↦
          by have : (1 : ℝ) ≤ (2 : ℝ) ^ (k r ^ 2) := by exact_mod_cast Nat.one_le_two_pow
             linarith)
      have h3E : 3 * E₀ ≤ 1 * (3 * ((q + 1 : ℝ) ^ (q - I.card - 1)) *
          (∏ r ∈ Finset.univ \ I, (4 * (2 : ℝ) ^ (k r ^ 2))) * E₀) := by
        nlinarith [show (0 : ℝ) ≤ E₀ from Real.exp_nonneg _]
      rw [blockingError_of_ssubset hI hsub d]
      calc Real.exp (-layerUpperConst k I * Real.sqrt d / 3) +
            4 * ∑ j ∈ Finset.univ \ I,
              (Nat.choose (k j ^ 2) ((k j ^ 2 + 1) / 2) : ℝ) * blockingError k (insert j I) d +
            Real.exp (-layerConst k I * rhoSetParam k I * Real.sqrt d / 16) +
            Real.exp (-layerUpperConst k I * Real.sqrt d * Real.log (∑ i, k i : ℝ))
          ≤ 3 * E₀ + (q : ℝ) * (3 * ((q + 1 : ℝ) ^ (q - I.card - 1)) *
              (∏ r ∈ Finset.univ \ I, (4 * (2 : ℝ) ^ (k r ^ 2))) * E₀) := by linarith
        _ ≤ (q + 1 : ℝ) * (3 * ((q + 1 : ℝ) ^ (q - I.card - 1)) *
              (∏ r ∈ Finset.univ \ I, (4 * (2 : ℝ) ^ (k r ^ 2))) * E₀) := by linarith
        _ = 3 * ((q + 1 : ℝ) ^ n) *
              (∏ r ∈ Finset.univ \ I, (4 * (2 : ℝ) ^ (k r ^ 2))) * E₀ := by
            rw [← show q - I.card - 1 + 1 = n by omega, pow_succ]; ring

/-- Explicit upper bound on $\varepsilon_I(d)$ for every nonempty $I \subseteq \mathrm{Fin}\,q$ and
$|\lambda| \ge 3$. -/
theorem blockingError_le_explicit {q : ℕ} {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i)
    (hsum : 3 ≤ ∑ i, k i) (d : ℕ) {I : Finset (Fin q)} (hI : I.Nonempty) :
    blockingError k I d ≤
      3 * ((q + 1 : ℝ) ^ q) * (2 : ℝ) ^ ((∑ i, k i) ^ 2 + 2 * q) *
        Real.exp (-(2 : ℝ) ^ (-(q : ℤ) - ∑ i, (k i : ℤ)) * Real.sqrt d / 16) := by
  have hsub_prod : (∏ j ∈ Finset.univ \ I, (4 * (2 : ℝ) ^ (k j ^ 2))) ≤
      ∏ j : Fin q, (4 * (2 : ℝ) ^ (k j ^ 2)) :=
    Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun _ _ ↦ by positivity) fun j _ _ ↦ by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k j ^ 2) := by exact_mod_cast Nat.one_le_two_pow
      linarith
  have hfull : (∏ j : Fin q, (4 * (2 : ℝ) ^ (k j ^ 2))) = (2 : ℝ) ^ (∑ j, k j ^ 2 + 2 * q) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul,
      Finset.prod_pow_eq_pow_sum Finset.univ (fun j ↦ k j ^ 2) (2 : ℝ), ← pow_add]
    congr 1; ring_nf
  have hprod_le : (∏ j ∈ Finset.univ \ I, (4 * (2 : ℝ) ^ (k j ^ 2))) ≤
      (2 : ℝ) ^ ((∑ i, k i) ^ 2 + 2 * q) := by
    have hsq_le : ∑ j, k j ^ 2 ≤ (∑ i, k i) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.zero_le _
    exact hsub_prod.trans (hfull ▸ pow_le_pow_right₀ (by norm_num) (by omega))
  refine (blockingError_le_aux hk hsum d hI).trans (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.sub_le q I.card))
      (by norm_num)) hprod_le (by positivity) (by positivity)) (Real.exp_nonneg _))

private theorem two_rpow_cube_poly_bound {C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hm : 1 ≤ m) :
    ∃ s₀ : ℕ, 3 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s →
      C * (s : ℝ) ^ m ≤ (2 : ℝ) ^ ((s : ℝ) ^ (2 / 3 : ℝ)) := by
  let k : ℕ := 3 * m; have hk_pos : 0 < k := by omega
  let B : ℝ := (Nat.factorial k : ℝ) * C * (2 / Real.log 2) ^ k + 1
  obtain ⟨t₀, ht₀⟩ := exists_nat_gt B
  refine ⟨max 3 (t₀ ^ 3), le_max_left _ _, fun s hs ↦ ?_⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have : 3 ≤ s := (le_max_left _ _).trans hs; exact_mod_cast (by omega : 0 < s)
  let u : ℝ := (s : ℝ) ^ (1 / 3 : ℝ); have hu_nn : 0 ≤ u := Real.rpow_nonneg hs_pos.le _
  have hu_cubed : u ^ 3 = (s : ℝ) := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
  have h3_u : (t₀ : ℝ) ^ 3 ≤ u ^ 3 := by
    rw [hu_cubed]; exact_mod_cast (le_max_right _ _).trans hs
  have hB_lt_u : B < u := ht₀.trans_le (le_of_pow_le_pow_left₀ (by norm_num) hu_nn h3_u)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu_ge1 : 1 ≤ u := le_of_lt ((by
    dsimp only [B]
    linarith [show (0 : ℝ) ≤ (Nat.factorial k : ℝ) * C * (2 / Real.log 2) ^ k by positivity] :
    (1 : ℝ) ≤ B).trans_lt hB_lt_u)
  have hu2 : (s : ℝ) ^ (2 / 3 : ℝ) = u ^ 2 := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
  let x : ℝ := u ^ 2 * Real.log 2
  have h1 : (Nat.factorial k : ℝ) * C * (2 / Real.log 2) ^ k ≤ u ^ k :=
    (by dsimp only [B]; linarith : (Nat.factorial k : ℝ) * C * (2 / Real.log 2) ^ k ≤ B).trans
      (hB_lt_u.le.trans (by simpa using pow_le_pow_right₀ hu_ge1 hk_pos))
  have hmul : (Nat.factorial k : ℝ) * C ≤ (u * Real.log 2 / 2) ^ k := by
    rw [div_pow, mul_pow]
    calc (Nat.factorial k : ℝ) * C
        = ((Nat.factorial k : ℝ) * C * (2 / Real.log 2) ^ k) / (2 / Real.log 2) ^ k := by
            field_simp
      _ ≤ u ^ k / (2 / Real.log 2) ^ k := div_le_div_of_nonneg_right h1 (by positivity)
      _ = (u ^ k * (Real.log 2) ^ k) / 2 ^ k := by rw [div_pow, div_div_eq_mul_div]
  have hle_x : u ^ k * ((Nat.factorial k : ℝ) * C) ≤ x ^ k :=
    (mul_le_mul_of_nonneg_left hmul (pow_nonneg hu_nn _)).trans <| by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity)
        (by have : u * (u * Real.log 2 / 2) = u ^ 2 * (Real.log 2 / 2) := by ring
            nlinarith [hlog2_pos, sq_nonneg u]) k
  have hC_bound : C * u ^ k ≤ x ^ k / (Nat.factorial k : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
    calc C * u ^ k * (Nat.factorial k : ℝ) = u ^ k * ((Nat.factorial k : ℝ) * C) := by ring
      _ ≤ x ^ k := hle_x
  calc C * (s : ℝ) ^ m = C * u ^ k := by rw [← hu_cubed, ← pow_mul]
    _ ≤ x ^ k / (Nat.factorial k : ℝ) := hC_bound
    _ ≤ Real.exp x := Real.pow_div_factorial_le_exp x (by positivity) k
    _ = (2 : ℝ) ^ ((s : ℝ) ^ (2 / 3 : ℝ)) := by
        rw [hu2, Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]

/-- Asymptotic upper bound of Theorem 1.1: for fixed $q \ge 1$ and every $\varepsilon > 0$,
$f(\lambda) \le 2^{(2q + \varepsilon)|\lambda|}$ for every partition $\lambda$ with $q$ parts and
sufficiently large $|\lambda|$. -/
theorem codegreeThreshold_asymptotic_upper {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ lam : LambdaPartition, lam.numParts = q → M ≤ lam.size →
      (codegreeThresholdNat lam : ℝ) ≤ (2 : ℝ) ^ ((2 * (q : ℝ) + ε) * (lam.size : ℝ)) := by
  let C₁ : ℝ := 16 * (2 : ℝ) ^ (2 * q) * (12 * (2 : ℝ) ^ (2 * q)) ^ (q - 1)
  let C₂ : ℝ := 32 * 3 * (q : ℝ) * ((q + 1 : ℝ) ^ q) * (2 : ℝ) ^ (2 * q)
  obtain ⟨s₁, _, hs₁⟩ := two_rpow_cube_poly_bound (by positivity : 0 ≤ C₁) hq
  obtain ⟨s₂, _, hs₂⟩ := two_rpow_cube_poly_bound (by positivity : 0 ≤ C₂) (by norm_num : 1 ≤ 2)
  obtain ⟨s₃, hs₃⟩ := exists_nat_gt ((3 / ε + 1) ^ 3)
  let s₄ : ℕ := Nat.ceil C₂
  let M := max (max s₁ s₂) (max s₃ (max s₄ 5))
  refine ⟨M, fun lam hparts hM ↦ ?_⟩
  have hs₁_le : s₁ ≤ lam.size := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hM
  have hs₂_le : s₂ ≤ lam.size := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hM
  have hs₃_lt : (3 / ε + 1) ^ 3 < (lam.size : ℝ) :=
    hs₃.trans_le (by exact_mod_cast (le_max_left _ _ |>.trans (le_max_right _ _)).trans hM)
  have hs₄_le : s₄ ≤ lam.size :=
    (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))).trans hM
  have h5_le : 5 ≤ lam.size :=
    (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))).trans hM
  let s : ℕ := lam.size; have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  let w : ℝ := (s : ℝ) ^ (2 / 3 : ℝ); have hw_nn : 0 ≤ w := Real.rpow_nonneg hs_pos.le _
  let t : ℝ := 2 * (q : ℝ) * (s : ℝ) + 2 * w; let D : ℕ := Nat.ceil ((2 : ℝ) ^ t)
  have h2t_ge1 : 1 ≤ (2 : ℝ) ^ t := Real.one_le_rpow (by norm_num) (by positivity)
  have hD_pos : 1 ≤ D := Nat.one_le_cast.mp (h2t_ge1.trans (Nat.le_ceil _))
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD_pos)
  have hsqrt_D : (2 : ℝ) ^ ((q : ℝ) * (s : ℝ) + w) ≤ Real.sqrt (D : ℝ) := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg D)]
    calc ((2 : ℝ) ^ ((q : ℝ) * (s : ℝ) + w)) ^ 2
        = (2 : ℝ) ^ t := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; dsimp only [t]; ring
      _ ≤ (D : ℝ) := Nat.le_ceil _
  obtain ⟨k₀, hk₀, hparts_k₀, hsum_k₀⟩ := lam.exists_tuple
  let k : Fin q → ℕ := fun i ↦ k₀ (i.cast hparts.symm)
  have hk : ∀ i, 1 ≤ k i := fun i ↦ hk₀ _
  have hparts_k : (List.ofFn k : Multiset ℕ) = lam.parts := by
    rw [← hparts_k₀]; congr 1
    exact List.ext_get (by simp [hparts]) fun n hn₁ hn₂ ↦ by simp [k]
  have hsum_k : ∑ i, k i = s := by
    rw [show s = lam.size from rfl, ← hsum_k₀]
    exact Fintype.sum_equiv (Fin.castOrderIso hparts.symm).toEquiv _ _ fun _ ↦ rfl
  have hsum_kr : (∑ i, k i : ℝ) = (s : ℝ) := by exact_mod_cast hsum_k
  have hsum_kz : (∑ i, (k i : ℤ)) = (s : ℤ) := by exact_mod_cast hsum_k
  have hlam_eq : LambdaPartition.ofTuple hq k hk = lam :=
    LambdaPartition.ext ((LambdaPartition.parts_ofTuple hq k hk).trans hparts_k)
  have hsum_ge2 : 2 ≤ ∑ i, k i := by rw [hsum_k]; omega
  have hsum_ge3 : 3 ≤ ∑ i, k i := by rw [hsum_k]; omega
  have hlog_s_le : Real.log (s : ℝ) ≤ (s : ℝ) :=
    (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
  have hc_log_bound : 16 * totalLayerConst k * Real.log (∑ i, k i : ℝ) ≤
      (2 : ℝ) ^ (-(q : ℤ)) * C₁ * (s : ℝ) ^ q * (2 : ℝ) ^ ((q - 1 : ℕ) * s) := by
    have hc0 : totalLayerConst k ≤
        (2 : ℝ) ^ q * (12 * (2 : ℝ) ^ (2 * q + s) * Real.log (s : ℝ)) ^ (q - 1) := by
      have h0 := totalLayerConst_le_explicit hq hk hsum_ge2
      rw [hsum_k] at h0; rwa [← hsum_kr]
    rw [hsum_kr]
    have hsub : 12 * (2 : ℝ) ^ (2 * q + s) * Real.log (s : ℝ) ≤
        12 * (2 : ℝ) ^ (2 * q) * (s : ℝ) * (2 : ℝ) ^ s := by
      rw [pow_add]
      calc 12 * ((2 : ℝ) ^ (2 * q) * (2 : ℝ) ^ s) * Real.log (s : ℝ)
          ≤ 12 * ((2 : ℝ) ^ (2 * q) * (2 : ℝ) ^ s) * (s : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_s_le (by positivity)
        _ = 12 * (2 : ℝ) ^ (2 * q) * (s : ℝ) * (2 : ℝ) ^ s := by ring
    have hpow2 : (12 * (2 : ℝ) ^ (2 * q + s) * Real.log (s : ℝ)) ^ (q - 1) ≤
        (12 * (2 : ℝ) ^ (2 * q)) ^ (q - 1) * (s : ℝ) ^ (q - 1) * (2 : ℝ) ^ ((q - 1) * s) :=
      (pow_le_pow_left₀ (by positivity) hsub (q - 1)).trans_eq
        (by rw [mul_pow, mul_pow, ← pow_mul, mul_comm s (q - 1)])
    have hpow_s : (s : ℝ) ^ (q - 1) * (s : ℝ) = (s : ℝ) ^ q := by
      rw [← pow_succ, show q - 1 + 1 = q by omega]
    have hC1_eq : (2 : ℝ) ^ (-(q : ℤ)) * C₁ =
        16 * (2 : ℝ) ^ q * (12 * (2 : ℝ) ^ (2 * q)) ^ (q - 1) := by
      dsimp only [C₁]
      rw [show (2 : ℝ) ^ (2 * q) = (2 : ℝ) ^ q * (2 : ℝ) ^ q by rw [← pow_add]; congr 1; omega,
        zpow_neg, zpow_natCast]
      field_simp
    calc 16 * totalLayerConst k * Real.log (s : ℝ)
        ≤ 16 * ((2 : ℝ) ^ q * ((12 * (2 : ℝ) ^ (2 * q)) ^ (q - 1) * (s : ℝ) ^ (q - 1) *
            (2 : ℝ) ^ ((q - 1) * s))) * (s : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (hc0.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity))) (by norm_num))
            hlog_s_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ s))) (by positivity)
      _ = (2 : ℝ) ^ (-(q : ℤ)) * C₁ * (s : ℝ) ^ q * (2 : ℝ) ^ ((q - 1) * s) := by
          rw [← hpow_s, hC1_eq]; ring
  have hD2_lhs : 16 * totalLayerConst k * Real.log (∑ i, k i : ℝ) / Real.sqrt (D : ℝ) ≤
      (2 : ℝ) ^ (-(q : ℤ) - (s : ℤ)) := by
    have hnum_le : 16 * totalLayerConst k * Real.log (∑ i, k i : ℝ) ≤
        (2 : ℝ) ^ (-(q : ℝ) + w + ((q : ℝ) - 1) * (s : ℝ)) := by
      have hnum0 : (2 : ℝ) ^ (-(q : ℤ)) * C₁ * (s : ℝ) ^ q ≤
          (2 : ℝ) ^ (-(q : ℤ)) * (2 : ℝ) ^ w := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hs₁ s hs₁_le) (by positivity)
      have h0 := hc_log_bound.trans (mul_le_mul_of_nonneg_right hnum0 (by positivity))
      rwa [show (2 : ℝ) ^ (-(q : ℤ)) * (2 : ℝ) ^ w * (2 : ℝ) ^ ((q - 1 : ℕ) * s) =
          (2 : ℝ) ^ (-(q : ℝ) + w + ((q : ℝ) - 1) * (s : ℝ)) by
        rw [← Real.rpow_intCast (2 : ℝ) (-(q : ℤ)), Int.cast_neg, Int.cast_natCast,
          ← Real.rpow_natCast (2 : ℝ) ((q - 1) * s), Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one,
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]] at h0
    calc 16 * totalLayerConst k * Real.log (∑ i, k i : ℝ) / Real.sqrt (D : ℝ)
        ≤ (2 : ℝ) ^ (-(q : ℝ) + w + ((q : ℝ) - 1) * (s : ℝ)) / (2 : ℝ) ^ ((q : ℝ) * (s : ℝ) + w) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hsqrt_D
      _ = (2 : ℝ) ^ (-(q : ℤ) - (s : ℤ)) := by
          rw [← Real.rpow_sub (by norm_num), ← Real.rpow_intCast (2 : ℝ) (-(q : ℤ) - (s : ℤ))]
          push_cast; congr 1; ring
  have hD2 : 16 * totalLayerConst k * Real.log (∑ i, k i : ℝ) / Real.sqrt D ≤
      ∏ i : Fin q, alphaParam k i := by
    have h0 := rhoSetParam_mul_prod_alphaParam_ge hk (∅ : Finset (Fin q))
    rw [rhoSetParam_def, Finset.prod_empty, one_mul, Finset.sdiff_empty, hsum_kz] at h0
    exact hD2_lhs.trans h0
  have hlog_ge1 : 1 ≤ Real.log (s : ℝ) := (Real.le_log_iff_exp_le hs_pos).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ s)))
  have hc_div_sqrt : totalLayerConst k / Real.sqrt (D : ℝ) ≤ 1 / 32 := by
    have hc_pos : 0 ≤ totalLayerConst k := zero_le_one.trans (one_le_totalLayerConst hq hk)
    have hct_le : totalLayerConst k ≤ 16 * totalLayerConst k * Real.log (∑ i, k i : ℝ) := by
      rw [hsum_kr]
      exact (by linarith : totalLayerConst k ≤ 16 * totalLayerConst k * 1).trans
        (mul_le_mul_of_nonneg_left hlog_ge1 (by linarith))
    have hpow_le : (2 : ℝ) ^ (-(q : ℤ) - (s : ℤ)) ≤ 1 / 32 :=
      (zpow_le_zpow_right₀ (by norm_num) (by omega : -(q : ℤ) - (s : ℤ) ≤ -5)).trans (by norm_num)
    exact ((div_le_div_of_nonneg_right hct_le hsqrt_pos.le).trans hD2_lhs).trans hpow_le
  have hsqrt_le_exp_arg : 2 * (s : ℝ) ^ 2 ≤
      (2 : ℝ) ^ (-(q : ℤ) - (s : ℤ)) * Real.sqrt (D : ℝ) / 16 := by
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hqs : (s : ℝ) ≤ (q : ℝ) * (s : ℝ) := by nlinarith
    have hC2_le : 32 * (2 : ℝ) ^ (q : ℝ) ≤ C₂ := by
      dsimp only [C₂]
      have hq2 : (1 : ℝ) ≤ ((q + 1 : ℝ) ^ q) := one_le_pow₀ (by linarith)
      have hq3 : (2 : ℝ) ^ (q : ℝ) ≤ (2 : ℝ) ^ (2 * q) := by
        rw [← Real.rpow_natCast (2 : ℝ) (2 * q)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by exact_mod_cast (by omega : q ≤ 2 * q))
      have h3q : (1 : ℝ) ≤ 3 * (q : ℝ) := by linarith
      calc 32 * (2 : ℝ) ^ (q : ℝ) = 32 * 1 * 1 * (2 : ℝ) ^ (q : ℝ) := by ring
        _ ≤ 32 * (3 * (q : ℝ)) * ((q + 1 : ℝ) ^ q) * (2 : ℝ) ^ (2 * q) := by gcongr
        _ = C₂ := by dsimp only [C₂]; ring
    have hprod_le : 32 * (2 : ℝ) ^ (q : ℝ) * (s : ℝ) ^ 2 ≤ (2 : ℝ) ^ w :=
      (mul_le_mul_of_nonneg_right hC2_le (by positivity)).trans (hs₂ s hs₂_le)
    have hdiv : 2 * (s : ℝ) ^ 2 ≤ (2 : ℝ) ^ (w - ((q : ℝ) + 4)) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num),
        show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num, le_div_iff₀ (by positivity)]
      linarith [show (2 * (s : ℝ) ^ 2) * ((2 : ℝ) ^ (q : ℝ) * 16) =
        32 * (2 : ℝ) ^ (q : ℝ) * (s : ℝ) ^ 2 by ring]
    calc 2 * (s : ℝ) ^ 2 ≤ (2 : ℝ) ^ (w - ((q : ℝ) + 4)) := hdiv
      _ ≤ (2 : ℝ) ^ (-(q : ℝ) - (s : ℝ) + ((q : ℝ) * (s : ℝ) + w) - 4) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ (-(q : ℝ) - (s : ℝ)) * (2 : ℝ) ^ ((q : ℝ) * (s : ℝ) + w) / 16 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
            ← Real.rpow_add (by norm_num), ← Real.rpow_sub (by norm_num)]
      _ ≤ (2 : ℝ) ^ (-(q : ℤ) - (s : ℤ)) * Real.sqrt (D : ℝ) / 16 := by
          rw [← Real.rpow_intCast (2 : ℝ) (-(q : ℤ) - (s : ℤ))]; push_cast
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_D (by positivity))
            (by norm_num)
  have herr_sum_le : ∑ i : Fin q,
      (Nat.choose (k i ^ 2) ((k i ^ 2 + 1) / 2) : ℝ) * blockingError k {i} D ≤ 1 / 32 := by
    have hterm_le : ∀ i : Fin q,
        (Nat.choose (k i ^ 2) ((k i ^ 2 + 1) / 2) : ℝ) * blockingError k {i} D ≤
          (3 * ((q + 1 : ℝ) ^ q) * (2 : ℝ) ^ (2 * q) * (2 : ℝ) ^ (2 * s ^ 2)) *
            Real.exp (-(2 * (s : ℝ) ^ 2)) := fun i ↦ by
      have hki_le : k i ≤ s :=
        hsum_k ▸ Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j)) (Finset.mem_univ i)
      have hch_le : (Nat.choose (k i ^ 2) ((k i ^ 2 + 1) / 2) : ℝ) ≤ (2 : ℝ) ^ (s ^ 2) := by
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left hki_le 2))
      have hblk_le : blockingError k {i} D ≤
          3 * ((q + 1 : ℝ) ^ q) * (2 : ℝ) ^ (s ^ 2 + 2 * q) * Real.exp (-(2 * (s : ℝ) ^ 2)) := by
        have h0 := blockingError_le_explicit hk hsum_ge3 D (Finset.singleton_nonempty i)
        rw [hsum_k, hsum_kz] at h0
        exact h0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
          (by positivity))
      calc (Nat.choose (k i ^ 2) ((k i ^ 2 + 1) / 2) : ℝ) * blockingError k {i} D
          ≤ (2 : ℝ) ^ (s ^ 2) * (3 * ((q + 1 : ℝ) ^ q) * (2 : ℝ) ^ (s ^ 2 + 2 * q) *
              Real.exp (-(2 * (s : ℝ) ^ 2))) :=
            mul_le_mul hch_le hblk_le (blockingError_nonneg k _ D) (by positivity)
        _ = (3 * ((q + 1 : ℝ) ^ q) * (2 : ℝ) ^ (2 * q) * (2 : ℝ) ^ (2 * s ^ 2)) *
              Real.exp (-(2 * (s : ℝ) ^ 2)) := by
            rw [pow_add (2 : ℝ) (s ^ 2) (2 * q), two_mul (s ^ 2), pow_add]; ring
    have h2_exp : (2 : ℝ) ^ (2 * s ^ 2) * Real.exp (-(2 * (s : ℝ) ^ 2)) ≤
        Real.exp (-((s : ℝ) ^ 2 / 2)) := by
      rw [show (2 : ℝ) ^ (2 * s ^ 2) = Real.exp (2 * (s : ℝ) ^ 2 * Real.log 2) by
        rw [← Real.rpow_natCast (2 : ℝ) (2 * s ^ 2), Real.rpow_def_of_pos (by norm_num)]
        push_cast; ring_nf, ← Real.exp_add]
      exact Real.exp_le_exp.mpr
        (by nlinarith [lt_trans Real.log_two_lt_d9 (by norm_num : (0.6931471808 : ℝ) < 3 / 4),
          sq_nonneg (s : ℝ)])
    have hC2_exp : C₂ * Real.exp (-((s : ℝ) ^ 2 / 2)) ≤ 1 := by
      have hs_le_exp : (s : ℝ) ≤ Real.exp ((s : ℝ) ^ 2 / 2) :=
        (by nlinarith [sq_nonneg ((s : ℝ) - 1)] : (s : ℝ) ≤ 1 + (s : ℝ) ^ 2 / 2).trans
          (by linarith [Real.add_one_le_exp ((s : ℝ) ^ 2 / 2)])
      calc C₂ * Real.exp (-((s : ℝ) ^ 2 / 2))
          ≤ Real.exp ((s : ℝ) ^ 2 / 2) * Real.exp (-((s : ℝ) ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right
              (((Nat.le_ceil C₂).trans (by exact_mod_cast hs₄_le)).trans hs_le_exp)
              (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add]; simp
    calc ∑ i : Fin q, (Nat.choose (k i ^ 2) ((k i ^ 2 + 1) / 2) : ℝ) * blockingError k {i} D
        ≤ ∑ _i : Fin q, (3 * ((q + 1 : ℝ) ^ q) * (2 : ℝ) ^ (2 * q) * (2 : ℝ) ^ (2 * s ^ 2)) *
            Real.exp (-(2 * (s : ℝ) ^ 2)) := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (3 * (q : ℝ) * ((q + 1 : ℝ) ^ q) * (2 : ℝ) ^ (2 * q)) *
            ((2 : ℝ) ^ (2 * s ^ 2) * Real.exp (-(2 * (s : ℝ) ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (3 * (q : ℝ) * ((q + 1 : ℝ) ^ q) * (2 : ℝ) ^ (2 * q)) * Real.exp (-((s : ℝ) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left h2_exp (by positivity)
      _ = C₂ * Real.exp (-((s : ℝ) ^ 2 / 2)) / 32 := by dsimp only [C₂]; ring
      _ ≤ 1 / 32 := by linarith
  have hD1 : totalLayerConst k / Real.sqrt D +
      ∑ i : Fin q, (Nat.choose (k i ^ 2) ((k i ^ 2 + 1) / 2) : ℝ) * blockingError k {i} D ≤
      1 / 16 := by linarith
  have hthr_le_D : (codegreeThresholdNat lam : ℝ) ≤ (D : ℝ) := by
    have hle : codegreeThreshold lam ≤ (D : ℕ∞) :=
      codegreeThreshold_le_coe_iff.{0}.mpr fun {V} _ G _ hmin ↦ by
        rw [← hlam_eq]; rw [hparts] at hmin
        exact not_isLambdaChoosable_of_condD1_condD2 hq hk hD_pos hD1 hD2 G hmin
    exact_mod_cast codegreeThresholdNat_le_iff.mpr hle
  have hD_le_target : (D : ℝ) ≤ (2 : ℝ) ^ ((2 * (q : ℝ) + ε) * (s : ℝ)) := by
    let u : ℝ := (s : ℝ) ^ (1 / 3 : ℝ); have hu_nn : 0 ≤ u := Real.rpow_nonneg hs_pos.le _
    have hu_cubed : u ^ 3 = (s : ℝ) := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
    have hw_eq : w = u ^ 2 := by
      dsimp only [w, u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
    have hu_gt : 3 / ε + 1 < u := lt_of_pow_lt_pow_left₀ 3 hu_nn (hu_cubed.symm ▸ hs₃_lt)
    have h3_lt_eps_u : 3 < ε * u := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp (by linarith)
    have h2 : 3 * u ^ 2 ≤ ε * (s : ℝ) :=
      (mul_le_mul_of_nonneg_right h3_lt_eps_u.le (sq_nonneg u)).trans_eq
        (by rw [← hu_cubed]; ring)
    have hbase : 2 * w + 1 ≤ ε * (s : ℝ) := by
      rw [hw_eq]; nlinarith [show (1 : ℝ) < u by linarith [div_pos (by norm_num : (0 : ℝ) < 3) hε]]
    have hexp_le : t + 1 ≤ (2 * (q : ℝ) + ε) * (s : ℝ) := by dsimp only [t]; linarith
    have h2t_add : (2 : ℝ) ^ t + 1 ≤ (2 : ℝ) ^ (t + 1) := by
      rw [Real.rpow_add (by norm_num) t 1, Real.rpow_one]; linarith [h2t_ge1]
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans
      (h2t_add.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le))
  exact hthr_le_D.trans hD_le_target

/-- Theorem 1.1: for every partition $\lambda$, $f(\lambda) < \infty$,
and for fixed $q \ge 1$ and $\varepsilon > 0$, $f(\lambda) \le 2^{(2q + \varepsilon)|\lambda|}$
for all sufficiently large $|\lambda|$. -/
theorem thm_existence :
    (∀ lam : LambdaPartition, codegreeThreshold lam < ⊤) ∧
    (∀ {q : ℕ}, 1 ≤ q → ∀ {ε : ℝ}, 0 < ε → ∃ M : ℕ,
      ∀ lam : LambdaPartition, lam.numParts = q → M ≤ lam.size →
        (codegreeThresholdNat lam : ℝ) ≤ (2 : ℝ) ^ ((2 * (q : ℝ) + ε) * (lam.size : ℝ))) :=
  ⟨codegreeThreshold_lt_top, fun {_} hq {_} hε ↦ codegreeThreshold_asymptotic_upper hq hε⟩

end ThresholdUpperBound

end Papers.arxiv_2608_16740
