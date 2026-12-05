module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Draisma, Linda Hoyer, Irem Portakal,
   "On the dimensions of correlated equilibrium polytopes of generic games", arXiv:2608.04924,
   https://arxiv.org/abs/2608.04924. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04924.Basic
public import Papers.arxiv_2608_04924.Subgames
public import Papers.arxiv_2608_04924.Genericity
public import Papers.arxiv_2608_04924.Balancing
public import Papers.arxiv_2608_04924.SliceRank
public import Papers.arxiv_2608_04924.NotAllNash
public import Papers.arxiv_2608_04924.FullOrSingleton

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Active-Strategy Reduction and the Main Dimension-Reduction Theorems

Formalizes `thm:MainTheorem2` and `MainTheorem` from Sections 2 and 3 of Jan Draisma, Linda Hoyer,
and Irem Portakal, *"On the dimensions of correlated equilibrium polytopes of generic games"*
(`arXiv:2608.04924`, CC BY 4.0), built on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_04924.activeStrategies`,
  `Papers.arxiv_2608_04924.thm_MainTheorem2_image_eq`,
  `Papers.arxiv_2608_04924.thm_MainTheorem2`:
  reduction of a generic game to the subgame of active strategies $S_c^{(i)}$ (`thm:MainTheorem2`).
- `Papers.arxiv_2608_04924.mainTheorem`:
  every generic game whose correlated equilibrium polytope is not full-dimensional admits a
  proper subgame with affinely isomorphic, full-dimensional correlated equilibrium polytope
  (`MainTheorem`).

## Source correspondence

In `arXiv_version.tex`:
- Section 2 (`\label{MainTheorem}`, lines 267–272): `mainTheorem`.
- Section 3 (`\label{thm:MainTheorem2}`, lines 686–750): `activeStrategies`,
  `thm_MainTheorem2_image_eq`, `thm_MainTheorem2`.

## Formalization Notes

- Minor internal proof typos in `arXiv_version.tex` lines 720, 727, and 749 (`k \in [d_i]` means
  `k ≠ j` for player `i`, and `H^{X^{(i')}}` means `H^{Y^{(i')}}`) are resolved directly in
  the proof of `thm_MainTheorem2_image_eq`.
-/

public section

namespace Papers.arxiv_2608_04924

open scoped BigOperators Matrix

section MainTheorems

private lemma subgame_tensorSlice_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, DecidableEq (S i)] (T : ∀ i, Finset (S i))
    {q : (∀ j, S j) → ℝ} {q_sub : (∀ j, ↥(T j)) → ℝ}
    (hq_ext : extendSubgameWeights T q_sub = q)
    (hq_nz : ∀ i, ∀ k ∈ T i, tensorSlice q i k ≠ 0) (i : ι) (k : ↥(T i)) :
    tensorSlice q_sub i k ≠ 0 := by
  intro h0
  apply hq_nz i k.1 k.2
  ext b
  by_cases hb : ∀ r : {r : ι // r ≠ i}, b r ∈ T r.1
  · rw [tensorSlice_apply, ← hq_ext, extendSubgameWeights_apply_mem T q_sub]
    · have h0b := congr_fun h0 (fun r ↦ ⟨b r, hb r⟩)
      rw [tensorSlice_apply, Pi.zero_apply] at h0b
      convert h0b using 2
      ext r
      by_cases hri : r = i
      · rcases hri with rfl; simp
      · simp [combineAction_ne, hri]
    · intro r
      by_cases hri : r = i
      · rcases hri with rfl; rw [combineAction_self]; exact k.2
      · rw [combineAction_ne _ _ _ hri]; exact hb ⟨r, hri⟩
  · have hnot : ¬ ∀ r : ι, combineAction i k.1 b r ∈ T r := fun hall ↦
      hb fun r ↦ by have := hall r.1; rwa [combineAction_ne _ _ _ r.2] at this
    rw [tensorSlice_apply, Pi.zero_apply, ← hq_ext, extendSubgameWeights_apply_not_mem T _ hnot]

private lemma exists_small_convex_pos {α : Type*} [Finite α] (P : α → Prop)
    (f g : α → ℝ) (hf : ∀ c, P c → 0 < f c) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ), ∀ c, P c → 0 < (1 - ε) * f c + ε * g c := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let S_sum : ℝ := ∑ c : α, if h : P c then |g c| / f c else 0
  have hS_nn : 0 ≤ S_sum := Finset.sum_nonneg fun c _ ↦ by
    split_ifs with h <;> [exact div_nonneg (abs_nonneg _) (hf c h).le; exact le_rfl]
  let B : ℝ := 1 + S_sum
  let ε : ℝ := (2 + 2 * B)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 / 2 := by
    dsimp [ε]
    rw [one_div, inv_lt_inv₀ (by linarith) zero_lt_two]
    linarith
  refine ⟨ε, ⟨hε_pos, hε_lt⟩, fun c hc ↦ ?_⟩
  have hle : |g c| / f c ≤ S_sum := by
    have hs := Finset.single_le_sum (f := fun c : α ↦ if h : P c then |g c| / f c else 0)
      (fun x _ ↦ by
        split_ifs with hx <;> [exact div_nonneg (abs_nonneg _) (hf x hx).le; exact le_rfl])
      (Finset.mem_univ c)
    rwa [dite_eq_left hc] at hs
  have hlt : |g c| / f c < 1 + B := by dsimp [B]; linarith
  have hmul := (div_lt_iff₀ (hf c hc)).mp hlt
  have hεg : ε * |g c| < f c / 2 := by
    dsimp [ε]
    rw [inv_mul_lt_iff₀ (by linarith)]
    linarith
  nlinarith [neg_abs_le (g c), hf c hc]

/-- Set $S_c^{(i)} = \{k \in S_i \mid \exists p \in P_G,\ p_{-i,k} \ne 0\}$ of pure strategies of
player `i` with positive marginal probability in some correlated equilibrium. -/
noncomputable def activeStrategies {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) (i : ι) : Finset (S i) := by
  classical
  exact Finset.univ.filter fun k : S i ↦ ∃ p ∈ correlatedPolytope X, tensorSlice p i k ≠ 0

theorem activeStrategies_def {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) (i : ι) :
    activeStrategies X i = by
      classical
      exact Finset.univ.filter fun k : S i ↦ ∃ p ∈ correlatedPolytope X, tensorSlice p i k ≠ 0 := by
  rfl

@[simp]
theorem mem_activeStrategies_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {X : ι → (∀ j, S j) → ℝ} {i : ι} {k : S i} :
    k ∈ activeStrategies X i ↔ ∃ p ∈ correlatedPolytope X, tensorSlice p i k ≠ 0 := by
  classical
  rw [activeStrategies_def]
  simp

/-- Image equality in `thm:MainTheorem2`: zero-extending correlated equilibria of the active
subgame `activeStrategies X` equals `correlatedPolytope X`. -/
theorem thm_MainTheorem2_image_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {X : ι → (∀ j, S j) → ℝ}
    (hX : IsGeneric X) :
    extendSubgameWeights (activeStrategies X) ''
        correlatedPolytope (subgamePayoff (activeStrategies X) X) =
      correlatedPolytope X := by
  classical
  let T := activeStrategies X
  have hsub :
      correlatedPolytope X ⊆ extendSubgameWeights T '' correlatedPolytope (subgamePayoff T X) :=
    correlatedPolytope_subset_extendSubgameWeights X T fun p hp i k hk ↦ by
      by_contra hnz; exact hk (mem_activeStrategies_iff.mpr ⟨p, hp, hnz⟩)
  refine Set.Subset.antisymm ?_ hsub
  rintro p ⟨p_sub, hp_sub, rfl⟩
  by_cases hS : ∀ i, Nonempty (S i)
  · have hT_ne : ∀ i, (T i).Nonempty := fun i ↦ by
      obtain ⟨p₀, hp₀⟩ := nonempty_correlatedPolytope X
      obtain ⟨k, hk⟩ := exists_nonzero_slice_of_mem_simplexWeights
        (mem_correlatedPolytope_iff.mp hp₀).1 i
      exact ⟨k, mem_activeStrategies_iff.mpr ⟨p₀, hp₀, hk⟩⟩
    have : ∀ i, Nonempty ↥(T i) := fun i ↦ ⟨⟨(hT_ne i).choose, (hT_ne i).choose_spec⟩⟩
    by_cases hsub_T : (correlatedPolytope (subgamePayoff T X)).Subsingleton
    · obtain ⟨p₀, hp₀⟩ := nonempty_correlatedPolytope X
      obtain ⟨q₀, hq₀, hq₀_eq⟩ := hsub hp₀
      rwa [← hsub_T hq₀ hp_sub, hq₀_eq]
    · by_contra hp_not_X
      obtain ⟨hι_ne, _⟩ := nonempty_of_not_subsingleton_correlatedPolytope hsub_T
      have hp_sim : extendSubgameWeights T p_sub ∈ simplexWeights (∀ j, S j) :=
        (extendSubgameWeights_mem_simplexWeights_iff T).mpr (mem_correlatedPolytope_iff.mp hp_sub).1
      obtain ⟨i, m, l', hneg⟩ : ∃ i : ι, ∃ m l' : S i,
          incentiveForm X i m l' (tensorSlice (extendSubgameWeights T p_sub) i m) < 0 := by
        by_contra hall; push Not at hall
        exact hp_not_X (mem_correlatedPolytope_iff.mpr ⟨hp_sim, hall⟩)
      have hm_T : m ∈ T i := by
        by_contra hm_not
        rw [incentiveForm_extendSubgameWeights_not_mem T X p_sub hm_not l'] at hneg; linarith
      have hl'_notT : l' ∉ T i := fun hl'_T ↦ by
        have hge := (mem_correlatedPolytope_iff.mp hp_sub).2 i ⟨m, hm_T⟩ ⟨l', hl'_T⟩
        rw [← incentiveForm_extendSubgameWeights_mem T X p_sub] at hge; linarith
      have hm_nz : tensorSlice (extendSubgameWeights T p_sub) i m ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hneg; linarith
      have hp_nn : ∀ a, 0 ≤ extendSubgameWeights T p_sub a := (mem_simplexWeights_iff.mp hp_sim).1
      have hcm_pos := (sum_tensorSlice_pos_iff hp_nn i m).mpr hm_nz
      let v : OtherStrategies S i → ℝ := sliceCond (extendSubgameWeights T p_sub) i m
      have hv_mem := mem_simplexWeights_iff.mp (sliceCond_mem_simplexWeights hp_nn hm_nz)
      have hv_nn : ∀ a, 0 ≤ v a := hv_mem.1
      have hv_sum : ∑ a, v a = 1 := hv_mem.2
      have hinc_scale (k : S i) :
          incentiveForm X i m k (tensorSlice (extendSubgameWeights T p_sub) i m) =
            (∑ b, tensorSlice (extendSubgameWeights T p_sub) i m b) * incentiveForm X i m k v := by
        conv_lhs => rw [← sum_slice_smul_sliceCond hp_nn i m]
        rw [map_smul, smul_eq_mul]
      have hinc_v : incentiveForm X i m l' v < 0 := by rw [hinc_scale] at hneg; nlinarith
      let payoffFn (k : S i) : ℝ := ∑ a : OtherStrategies S i, X i (combineAction i k a) * v a
      have hinc_payoff (k l : S i) : incentiveForm X i k l v = payoffFn k - payoffFn l := by
        simp only [incentiveForm_apply, payoffFn, sub_mul, Finset.sum_sub_distrib]
      obtain ⟨j, _, hj_max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (S i)) payoffFn Finset.univ_nonempty
      have hj_ge (k : S i) : 0 ≤ incentiveForm X i j k v := by
        rw [hinc_payoff]; linarith [hj_max k (Finset.mem_univ k)]
      have hj_notT : j ∉ T i := fun hj_T ↦ by
        have hge := (mem_correlatedPolytope_iff.mp hp_sub).2 i ⟨m, hm_T⟩ ⟨j, hj_T⟩
        rw [← incentiveForm_extendSubgameWeights_mem T X p_sub, hinc_scale] at hge
        have hv_mj : 0 ≤ incentiveForm X i m j v := by nlinarith
        rw [hinc_payoff] at hv_mj hinc_v; linarith [hj_max l' (Finset.mem_univ l')]
      obtain ⟨ε_gen, hε_gen_pos, hε_gen⟩ :=
        Metric.eventually_nhds_iff.mp (eventually_sameSignPattern_of_isGeneric hX)
      let δ_shift : ℝ := ε_gen / 4
      have hδ_shift_pos : 0 < δ_shift := by positivity
      let X₁ : ι → (∀ r, S r) → ℝ := fun r a ↦
        if r = i ∧ a i = j then X r a + δ_shift else X r a
      have hX₁_dist : dist X₁ X < ε_gen / 2 := by
        rw [dist_pi_lt_iff (by positivity : 0 < ε_gen / 2)]; intro r
        rw [dist_pi_lt_iff (by positivity : 0 < ε_gen / 2)]; intro a
        rw [Real.dist_eq]; dsimp only [X₁]; split_ifs
        · rw [add_sub_cancel_left, abs_of_pos hδ_shift_pos]; dsimp [δ_shift]; linarith
        · simp [hε_gen_pos]
      obtain ⟨hX₁_gen, hXX₁⟩ := hε_gen (by linarith : dist X₁ X < ε_gen)
      obtain ⟨q₁, hq₁_X₁, hq₁_nz⟩ := exists_avg_correlatedPolytope_slices T hT_ne
        fun i' k' hk' ↦ (remarkGenericness_two hXX₁ i' k').mp (mem_activeStrategies_iff.mp hk')
      let η : ℝ := min (ε_gen / 2) (δ_shift / 4)
      have hη_pos : 0 < η := by positivity
      obtain ⟨Y, hY_dist, hq₁_Y, hq₁_bal⟩ := propositionBalancing X₁ hq₁_X₁ hη_pos
      have hXY : SameSignPattern X Y := (hε_gen (lt_of_le_of_lt (dist_triangle Y X₁ X)
        (by linarith [min_le_left (ε_gen / 2) (δ_shift / 4)]))).2
      have hY_gen : IsGeneric Y := (SameSignPattern.isGeneric_iff hXY).mp hX
      have hTY_not_mem_zero (i' : ι) (k' : S i') (hk' : k' ∉ T i')
          (q : (∀ r, S r) → ℝ) (hq : q ∈ correlatedPolytope Y) : tensorSlice q i' k' = 0 := by
        by_contra hnz
        exact hk' (mem_activeStrategies_iff.mpr
          ((remarkGenericness_two hXY i' k').mpr ⟨q, hq, hnz⟩))
      have hinc_Y_j (k : S i) : 0 ≤ incentiveForm Y i j k v := by
        by_cases hkj : k = j
        · subst k; simp
        · have hX₁_inc : incentiveForm X₁ i j k v = incentiveForm X i j k v + δ_shift := by
            have hdiff (a : OtherStrategies S i) :
                X₁ i (combineAction i j a) - X₁ i (combineAction i k a) =
                  (X i (combineAction i j a) - X i (combineAction i k a)) + δ_shift := by
              simp [X₁, hkj]; ring
            simp only [incentiveForm_apply, hdiff, add_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hv_sum, mul_one]
          have hY_η (a : ∀ r, S r) : |Y i a - X₁ i a| < η := by
            simpa [Real.dist_eq] using (dist_pi_lt_iff hη_pos).mp ((dist_pi_lt_iff hη_pos).mp
              hY_dist i) a
          have hdiff_le : incentiveForm X₁ i j k v - incentiveForm Y i j k v ≤ 2 * η := by
            have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
              mul_le_mul_of_nonneg_right (by linarith [(abs_lt.mp (hY_η
                (combineAction i j a))).1, (abs_lt.mp (hY_η (combineAction i k a))).2] :
                (X₁ i (combineAction i j a) - X₁ i (combineAction i k a)) -
                  (Y i (combineAction i j a) - Y i (combineAction i k a)) ≤ 2 * η) (hv_nn a)
            rw [← Finset.mul_sum, hv_sum, mul_one] at hs
            simpa only [incentiveForm_apply, sub_mul, Finset.sum_sub_distrib] using hs
          have hη_le : η ≤ δ_shift / 4 := min_le_right _ _
          linarith [hj_ge k]
      obtain ⟨q₁_sub, hq₁_sub, hq₁_ext⟩ := correlatedPolytope_subset_extendSubgameWeights Y T
        (fun q hq i' k' hk' ↦ hTY_not_mem_zero i' k' hk' q hq) hq₁_Y
      have hq₁_sub_nz := subgame_tensorSlice_ne_zero T hq₁_ext hq₁_nz
      have hTY_not_sub : ¬ (correlatedPolytope (subgamePayoff T Y)).Subsingleton := by
        intro hsub_TY
        have hdim0 : Convex.affineDim (correlatedPolytope (subgamePayoff T X)) = 0 :=
          (remarkGenericness_one ((remarkGenericness_three T).2 X Y hXY)).2.trans
            ((subsingleton_iff_affineDim_eq_zero _).mp hsub_TY)
        exact hsub_T ((subsingleton_iff_affineDim_eq_zero _).mpr hdim0)
      have hTY_full : IsFullDimCorrelatedPolytope (subgamePayoff T Y) :=
        (theoremFullOrSingleton ((remarkGenericness_three T).1 Y hY_gen)
          ⟨q₁_sub, hq₁_sub, hq₁_sub_nz⟩).resolve_right hTY_not_sub
      obtain ⟨t_sub, ht_sub, _, ht_ic⟩ := exists_strict_interior_of_isFullDim_of_isGeneric
        ((remarkGenericness_three T).1 Y hY_gen) hTY_full
      let t' := extendSubgameWeights T t_sub
      have ht'_mem : t' ∈ simplexWeights (∀ r, S r) :=
        (extendSubgameWeights_mem_simplexWeights_iff T).mpr (mem_correlatedPolytope_iff.mp ht_sub).1
      have hq₁_bal_T (i' : ι) (k' l' : S i') (hk' : k' ∈ T i') (hl' : l' ∉ T i') :
          0 < incentiveForm Y i' k' l' (tensorSlice q₁ i' k') := by
        refine (isBalanced_iff_incentive_pos hq₁_Y).mp hq₁_bal i' k' l' (hq₁_nz i' k' hk') ?_
        intro heq
        have hs0 := heq.trans (sliceCond_of_slice_eq_zero (hTY_not_mem_zero i' l' hl' q₁ hq₁_Y))
        have hsm := sum_slice_smul_sliceCond
          (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hq₁_Y).1).1 i' k'
        rw [hs0, smul_zero] at hsm
        exact hq₁_nz i' k' hk' hsm.symm
      obtain ⟨ε, hε_mem, hε_prop⟩ := exists_small_convex_pos
        (fun c : Σ r : ι, S r × S r ↦ c.2.1 ∈ T c.1 ∧ c.2.2 ∉ T c.1)
        (fun c ↦ incentiveForm Y c.1 c.2.1 c.2.2 (tensorSlice q₁ c.1 c.2.1))
        (fun c ↦ incentiveForm Y c.1 c.2.1 c.2.2 (tensorSlice t' c.1 c.2.1))
        fun c hc ↦ hq₁_bal_T c.1 c.2.1 c.2.2 hc.1 hc.2
      let q' : (∀ r, S r) → ℝ := (1 - ε) • q₁ + ε • t'
      have hq'_sim : q' ∈ simplexWeights (∀ r, S r) :=
        (convex_simplexWeights (∀ r, S r)) (mem_correlatedPolytope_iff.mp hq₁_Y).1 ht'_mem
          (by linarith [hε_mem.2]) hε_mem.1.le (by ring)
      have hq'_ic (i' : ι) (k' l' : S i') :
          0 ≤ incentiveForm Y i' k' l' (tensorSlice q' i' k') ∧
            (k' ∈ T i' → k' ≠ l' → 0 < incentiveForm Y i' k' l' (tensorSlice q' i' k')) := by
        have hlin : incentiveForm Y i' k' l' (tensorSlice q' i' k') =
            (1 - ε) * incentiveForm Y i' k' l' (tensorSlice q₁ i' k') +
              ε * incentiveForm Y i' k' l' (tensorSlice t' i' k') := by
          simp only [q', tensorSlice_add, tensorSlice_smul, map_add, map_smul, smul_eq_mul]
        by_cases hkT : k' ∈ T i'
        · by_cases hkl : k' = l'
          · subst l'; simp
          · have hpos : 0 < incentiveForm Y i' k' l' (tensorSlice q' i' k') := by
              rw [hlin]
              by_cases hlT : l' ∈ T i'
              · have h1 := (mem_correlatedPolytope_iff.mp hq₁_Y).2 i' k' l'
                have h2 : 0 < incentiveForm Y i' k' l' (tensorSlice t' i' k') := by
                  dsimp only [t']
                  rw [incentiveForm_extendSubgameWeights_mem T Y t_sub
                    (k := ⟨k', hkT⟩) (l := ⟨l', hlT⟩)]
                  exact ht_ic i' ⟨k', hkT⟩ ⟨l', hlT⟩ (fun h ↦ hkl (congrArg Subtype.val h))
                nlinarith [hε_mem.1, hε_mem.2]
              · exact hε_prop ⟨i', k', l'⟩ ⟨hkT, hlT⟩
            exact ⟨hpos.le, fun _ _ ↦ hpos⟩
        · have hq₁_0 := hTY_not_mem_zero i' k' hkT q₁ hq₁_Y
          have ht'_0 : tensorSlice t' i' k' = 0 := by
            ext b; rw [tensorSlice_apply, Pi.zero_apply]
            exact extendSubgameWeights_apply_not_mem T t_sub fun hall ↦ hkT (by simpa using hall i')
          rw [hlin, hq₁_0, ht'_0, map_zero, mul_zero, mul_zero, add_zero]
          exact ⟨le_rfl, fun h ↦ absurd h hkT⟩
      have hq'_Y : q' ∈ correlatedPolytope Y :=
        mem_correlatedPolytope_iff.mpr ⟨hq'_sim, fun i' k' l' ↦ (hq'_ic i' k' l').1⟩
      let u : (∀ r, S r) → ℝ := fun a ↦ if a i = j then v (fun r ↦ a r.1) else 0
      have hu_nn (a : ∀ r, S r) : 0 ≤ u a := by
        dsimp only [u]; split_ifs <;> [exact hv_nn _; exact le_rfl]
      have hu_ij : tensorSlice u i j = v := by
        ext b
        have ha_eq : (fun r : {r : ι // r ≠ i} ↦ combineAction i j b r.1) = b :=
          funext fun r ↦ combineAction_ne i j b r.2
        simp [tensorSlice_apply, u, combineAction_self, ha_eq]
      have hu_other (k : S i) (hk : k ≠ j) : tensorSlice u i k = 0 := by
        ext b; simp [tensorSlice_apply, u, combineAction_self, hk]
      have hu_sum : ∑ a : ∀ r, S r, u a = 1 := by
        rw [← sum_univ_sum_tensorSlice u i, Finset.sum_eq_single j
          (fun k _ hkj ↦ by rw [hu_other k hkj]; simp) (fun h ↦ absurd (Finset.mem_univ j) h),
          hu_ij, hv_sum]
      have hu_sim : u ∈ simplexWeights (∀ r, S r) := mem_simplexWeights_iff.mpr ⟨hu_nn, hu_sum⟩
      have hu_zero (i' : ι) (k' : S i') (hk' : k' ∉ T i') (hne : ∀ h : i' = i, h ▸ k' ≠ j) :
          tensorSlice u i' k' = 0 := by
        ext b; rw [tensorSlice_apply, Pi.zero_apply]
        by_cases hri : i' = i
        · subst i'; simp [u, combineAction_self, hne rfl]
        · dsimp only [u]; split_ifs with hij
          · have h0 : tensorSlice (extendSubgameWeights T p_sub) i m
                (fun r ↦ combineAction i' k' b r.1) = 0 := by
              rw [tensorSlice_apply]
              refine extendSubgameWeights_apply_not_mem T p_sub fun hall ↦ hk' ?_
              have hmem := hall i'; rwa [combineAction_ne i m _ hri, combineAction_self] at hmem
            dsimp only [v]
            rw [sliceCond_of_slice_ne_zero hp_nn hm_nz, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
          · rfl
      obtain ⟨ε', hε'_mem, hε'_prop⟩ := exists_small_convex_pos
        (fun c : Σ r : ι, S r × S r ↦ c.2.1 ∈ T c.1 ∧ c.2.1 ≠ c.2.2)
        (fun c ↦ incentiveForm Y c.1 c.2.1 c.2.2 (tensorSlice q' c.1 c.2.1))
        (fun c ↦ incentiveForm Y c.1 c.2.1 c.2.2 (tensorSlice u c.1 c.2.1))
        fun c hc ↦ (hq'_ic c.1 c.2.1 c.2.2).2 hc.1 hc.2
      let q'' : (∀ r, S r) → ℝ := (1 - ε') • q' + ε' • u
      have hq''_sim : q'' ∈ simplexWeights (∀ r, S r) :=
        (convex_simplexWeights (∀ r, S r)) hq'_sim hu_sim (by linarith [hε'_mem.2])
          hε'_mem.1.le (by ring)
      have hq''_Y : q'' ∈ correlatedPolytope Y := by
        rw [mem_correlatedPolytope_iff]; refine ⟨hq''_sim, fun i' k' l' ↦ ?_⟩
        have hlin : incentiveForm Y i' k' l' (tensorSlice q'' i' k') =
            (1 - ε') * incentiveForm Y i' k' l' (tensorSlice q' i' k') +
              ε' * incentiveForm Y i' k' l' (tensorSlice u i' k') := by
          simp only [q'', tensorSlice_add, tensorSlice_smul, map_add, map_smul, smul_eq_mul]
        rw [hlin]
        by_cases hkT : k' ∈ T i'
        · by_cases hkl : k' = l'
          · subst l'; simp
          · exact (hε'_prop ⟨i', k', l'⟩ ⟨hkT, hkl⟩).le
        · rw [hTY_not_mem_zero i' k' hkT q' hq'_Y, map_zero, mul_zero, zero_add]
          by_cases hri : i' = i
          · subst i'; by_cases hkj : k' = j
            · subst k'; rw [hu_ij]; exact mul_nonneg hε'_mem.1.le (hinc_Y_j l')
            · rw [hu_zero i k' hkT (fun _ ↦ hkj), map_zero, mul_zero]
          · rw [hu_zero i' k' hkT (fun h ↦ absurd h hri), map_zero, mul_zero]
      have hq''_nz : tensorSlice q'' i j ≠ 0 := fun h0 ↦ by
        have hq'0 := hTY_not_mem_zero i j hj_notT q' hq'_Y
        have hev := congr_arg (Finset.sum Finset.univ) h0
        simp only [q'', tensorSlice_add, tensorSlice_smul, hq'0, smul_zero, zero_add, hu_ij,
          Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv_sum, mul_one, Pi.zero_apply,
          Finset.sum_const_zero] at hev
        linarith [hε'_mem.1]
      exact hj_notT (mem_activeStrategies_iff.mpr
        ((remarkGenericness_two hXY i j).mpr ⟨q'', hq''_Y, hq''_nz⟩))
  · push Not at hS; obtain ⟨i₀, hi₀⟩ := hS
    have hE : IsEmpty (∀ j, ↥(T j)) := ⟨fun a ↦ hi₀.false (a i₀).1⟩
    have h1 := (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hp_sub).1).2
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1
    exact absurd h1 zero_ne_one

/-- **Theorem (`thm:MainTheorem2`)**: for a generic game `X`, letting `T := activeStrategies X`,
`correlatedPolytope X` is affinely isomorphic to `correlatedPolytope (subgamePayoff T X)`, and
`correlatedPolytope (subgamePayoff T X)` is either full-dimensional or a singleton. -/
theorem thm_MainTheorem2 {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {X : ι → (∀ j, S j) → ℝ}
    (hX : IsGeneric X) :
    AreAffinelyIsomorphic (correlatedPolytope X)
        (correlatedPolytope (subgamePayoff (activeStrategies X) X)) ∧
      (IsFullDimCorrelatedPolytope (subgamePayoff (activeStrategies X) X) ∨
        (correlatedPolytope (subgamePayoff (activeStrategies X) X)).Subsingleton) := by
  classical
  let T := activeStrategies X
  have him := thm_MainTheorem2_image_eq hX
  refine ⟨(areAffinelyIsomorphic_of_injective_affineMap (extendSubgameWeights T).toAffineMap
    (extendSubgameWeights_injective T) him).symm, ?_⟩
  by_cases hsub : (correlatedPolytope (subgamePayoff T X)).Subsingleton
  · exact Or.inr hsub
  · obtain ⟨hι_ne, hT_ne_ty⟩ := nonempty_of_not_subsingleton_correlatedPolytope hsub
    have hT_ne : ∀ i, (T i).Nonempty := fun i ↦ ⟨(hT_ne_ty i).some.1, (hT_ne_ty i).some.2⟩
    obtain ⟨q_avg, hq_avg_X, hq_avg_nz⟩ := exists_avg_correlatedPolytope_slices T hT_ne
      fun i k hk ↦ mem_activeStrategies_iff.mp hk
    obtain ⟨q_sub, hq_sub, hq_ext⟩ := him.symm ▸ hq_avg_X
    exact theoremFullOrSingleton ((remarkGenericness_three T).1 X hX)
      ⟨q_sub, hq_sub, subgame_tensorSlice_ne_zero T hq_ext hq_avg_nz⟩

/-- **Theorem (`MainTheorem`)**: if `X` is generic and `correlatedPolytope X` is not
full-dimensional, then there exists a proper subgame `T` of `X` whose correlated equilibrium
polytope `correlatedPolytope (subgamePayoff T X)` is full-dimensional and affinely isomorphic to
`correlatedPolytope X`. -/
theorem mainTheorem {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {X : ι → (∀ j, S j) → ℝ}
    (hX : IsGeneric X) (hnot : ¬ IsFullDimCorrelatedPolytope X) :
    ∃ T : ∀ i, Finset (S i), IsProperSubgame T ∧
      IsFullDimCorrelatedPolytope (subgamePayoff T X) ∧
      AreAffinelyIsomorphic (correlatedPolytope X) (correlatedPolytope (subgamePayoff T X)) := by
  classical
  have hS_ne : ∀ i, Nonempty (S i) := fun i ↦ by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    have hE : IsEmpty (∀ j, S j) := ⟨fun a ↦ hempty.false (a i)⟩
    have h0 : correlatedPolytope X = ∅ := by
      ext p; simp only [mem_correlatedPolytope_iff, mem_simplexWeights_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hp _; have h1 := hp.2; simp at h1
    apply hnot
    rw [isFullDimCorrelatedPolytope_def, h0, Convex.affineDim_empty, Fintype.card_eq_zero]
  have hcard_gt : 1 < Fintype.card (∀ j, S j) := by
    by_contra hle
    have hpos : 0 < Fintype.card (∀ j, S j) := Fintype.card_pos
    have hcard1 : Fintype.card (∀ j, S j) = 1 := by omega
    have hsub_P := subsingleton_correlatedPolytope_of_subsingleton X
      (Fintype.card_le_one_iff_subsingleton.mp hcard1.le)
    apply hnot
    rw [isFullDimCorrelatedPolytope_def, (subsingleton_iff_affineDim_eq_zero _).mp hsub_P, hcard1]
  obtain ⟨i₀, hi₀_card⟩ : ∃ i₀ : ι, 1 < Fintype.card (S i₀) := by
    by_contra hall; push Not at hall
    have hle : Fintype.card (∀ j, S j) ≤ 1 := by
      rw [Fintype.card_pi]; exact Finset.prod_le_one fun j _ ↦ hall j
    omega
  let T₀ := activeStrategies X
  obtain ⟨hiso, hfull_or_sub⟩ := thm_MainTheorem2 hX
  rcases hfull_or_sub with hfull | hsub_T₀
  · refine ⟨T₀, ?_, hfull, hiso⟩
    rw [isProperSubgame_def]; by_contra hall; push Not at hall
    have hcard_eq : Fintype.card (∀ j, ↥(T₀ j)) = Fintype.card (∀ j, S j) := by
      simp only [Fintype.card_pi, Fintype.card_coe]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [hall j, Finset.card_univ]
    apply hnot
    have hfull' : Convex.affineDim (correlatedPolytope (subgamePayoff T₀ X)) =
        Fintype.card (∀ j, ↥(T₀ j)) - 1 :=
      isFullDimCorrelatedPolytope_def (subgamePayoff T₀ X) ▸ hfull
    rw [isFullDimCorrelatedPolytope_def, hiso.affineDim_eq, hfull', hcard_eq]
  · have hsub_X : (correlatedPolytope X).Subsingleton :=
      (subsingleton_iff_affineDim_eq_zero _).mpr
        (hiso.affineDim_eq.trans ((subsingleton_iff_affineDim_eq_zero _).mp hsub_T₀))
    obtain ⟨p₀, hp₀⟩ := nonempty_correlatedPolytope X
    have hp₀_eq : correlatedPolytope X = {p₀} := by
      ext p; exact ⟨fun hp ↦ Set.mem_singleton_iff.mpr (hsub_X hp hp₀),
        fun hp ↦ (Set.mem_singleton_iff.mp hp) ▸ hp₀⟩
    let a₀ : ∀ j, S j := fun j ↦ Classical.arbitrary (S j)
    let T : ∀ i, Finset (S i) := fun i ↦ {a₀ i}
    have huniq : ∀ j, Unique ↥(T j) := fun j ↦
      ⟨⟨⟨a₀ j, Finset.mem_singleton_self _⟩⟩,
        fun ⟨s, hs⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hs)⟩
    have : ∀ j, Nonempty ↥(T j) := fun j ↦ ⟨(huniq j).default⟩
    have hsub_T := subsingleton_correlatedPolytope_of_subsingleton (subgamePayoff T X)
      ⟨fun a b ↦ funext fun j ↦ Subtype.ext ((Finset.mem_singleton.mp (a j).2).trans
        (Finset.mem_singleton.mp (b j).2).symm)⟩
    obtain ⟨q₀, hq₀⟩ := nonempty_correlatedPolytope (subgamePayoff T X)
    have hq₀_eq : correlatedPolytope (subgamePayoff T X) = {q₀} := by
      ext q; exact ⟨fun hq ↦ Set.mem_singleton_iff.mpr (hsub_T hq hq₀),
        fun hq ↦ (Set.mem_singleton_iff.mp hq) ▸ hq₀⟩
    refine ⟨T, ?_, ?_, areAffinelyIsomorphic_of_singletons hp₀_eq hq₀_eq⟩
    · rw [isProperSubgame_def]; refine ⟨i₀, fun heq ↦ ?_⟩
      have hc := congrArg Finset.card heq
      simp only [T, Finset.card_singleton, Finset.card_univ] at hc
      omega
    · rw [isFullDimCorrelatedPolytope_def, (subsingleton_iff_affineDim_eq_zero _).mp hsub_T,
        Fintype.card_unique]

end MainTheorems

end Papers.arxiv_2608_04924

end
