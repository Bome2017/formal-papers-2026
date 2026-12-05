module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shagnik Das, Bruce Reed, Jozef Skokan, "On
   Balance, To What Degree is Burr's Conjecture True?", arXiv:2606.11410,
   https://arxiv.org/abs/2606.11410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11410.UpperBoundMainNoCenter

/-!
# Upper Bound on Ramsey Numbers of Unbalanced Trees: Centered Tree Helpers

Auxiliary structures and branch-embedding lemmas for Case 2 (`lines 468–507`) of Proposition 3.1
(`Proposition \ref{mainlem}`) in Shagnik Das, Bruce Reed, and Jozef Skokan,
*On Balance, To What Degree is Burr's Conjecture True?* (`arXiv:2606.11410`).

## Main declarations

- `nonSingletonRoots`, `nonSingletonRoots_ncard_lt`
- `exists_copy_of_center_of_cross_ge_m`
- `CenterBranchState`, `extend_with_T𝒜_and_finish`

## Source correspondence

- `RamseyUnbalancedTrees.tex`:
  - Proposition `\ref{mainlem}`, Case 2 (`lines 468–507`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2606_11410

open SimpleGraph
/-! ### 3. Case 2: `T` Has a Center `c` (`lines 468–507`) -/

section CaseCenter

private lemma mem_bridgeReachSet_of_mem_adj_ne {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {c y a b : W} (hcy : T.Adj c y) (ha : a ∈ T.bridgeReachSet y c)
    (hab : T.Adj a b) (hbc : b ≠ c) : b ∈ T.bridgeReachSet y c := by
  rw [mem_bridgeReachSet] at ha ⊢
  refine ha.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hab, fun heq ↦ ?_⟩))
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, hbc'⟩ | ⟨hac', _⟩
  · exact hbc hbc'
  · exact (hT.isBridge_of_adj hcy).notMem_bridgeReachSet_swap (hac' ▸ ha)

lemma exists_extend_subtree_copy_from_root_greedy {W V : Type*} [Finite W] [Finite V]
    {T : SimpleGraph W} {G : SimpleGraph V} (hT : T.IsTree) {c : W}
    {S₀ S₁ : Set W} (hcS₀ : c ∈ S₀) (hS₀ : (T.induce S₀).IsTree) (hS₁ : (T.induce S₁).IsTree)
    (hsub : S₀ ⊆ S₁) (φ₀ : (T.induce S₀).Copy G) (target : W → Set V)
    (hdeg : ∀ w ∈ S₁ \ S₀, ∀ p ∈ S₁, T.Adj p w → (p ≠ c → ¬ T.Adj c w) →
      ∀ u : V, (∀ hp : p ∈ S₀, u = φ₀ ⟨p, hp⟩) → (p ∉ S₀ → u ∈ target p) →
        ({x : S₀ | φ₀ x ∈ target w}.ncard +
          {x ∈ (S₁ \ S₀) \ {w} | ¬ Disjoint (target x) (target w)}.ncard) <
          (G.neighborSet u ∩ target w).ncard) :
    ∃ ψ : (T.induce S₁).Copy G,
      (∀ x : S₀, ψ ⟨x.1, hsub x.2⟩ = φ₀ x) ∧ (∀ w : S₁, w.1 ∉ S₀ → ψ w ∈ target w.1) := by
  classical
  obtain ⟨S, hS0_eq, hSm_eq, hSk_tree, hS0_sub, hSk_sub, _, hSk_step⟩ :=
    subtree_growth_chain_props hT hS₀ hS₁ hsub
  have hchain : ∀ k (hk : k ≤ S₁.ncard - S₀.ncard), ∃ ψ : (T.induce (S k)).Copy G,
      (∀ x : S₀, ψ ⟨x.1, hS0_sub k hk x.2⟩ = φ₀ x) ∧
      (∀ w : S k, w.1 ∉ S₀ → ψ w ∈ target w.1) := by
    intro k; induction k with
    | zero =>
      exact fun _ ↦ ⟨copyCastMain hS0_eq.symm φ₀, fun x ↦ by simp [copyCastMain_apply],
        fun w hw ↦ False.elim (hw (hS0_eq ▸ w.2))⟩
    | succ k ih =>
      intro hk; have hklt : k < S₁.ncard - S₀.ncard := by omega
      obtain ⟨φ, hφ₀, hφt⟩ := ih hklt.le
      obtain ⟨_, w, hw_not, hSk1_eq, p, hpS, hpw, hp_uniq⟩ := hSk_step k hklt
      have hwS₁ : w ∈ S₁ := hSk_sub (k + 1) hk (hSk1_eq ▸ Set.mem_insert w (S k))
      have hw_not₀ : w ∉ S₀ := fun h ↦ hw_not (hS0_sub k hklt.le h)
      have hcSk : c ∈ S k := hS0_sub k hklt.le hcS₀
      have h_no_cw : p ≠ c → ¬ T.Adj c w := fun hpc ↦
        not_adj_root_of_notMem_subtree hT (hSk_tree k hklt.le) hcSk hpS hpc hw_not hpw
      have hdeg_w := hdeg w ⟨hwS₁, hw_not₀⟩ p (hSk_sub k hklt.le hpS) hpw h_no_cw
        (φ ⟨p, hpS⟩) (fun hp ↦ hφ₀ ⟨p, hp⟩) (fun hp ↦ hφt ⟨p, hpS⟩ hp)
      have hused_le : (Set.range φ ∩ target w).ncard ≤ {x : S₀ | φ₀ x ∈ target w}.ncard +
          {x ∈ (S₁ \ S₀) \ {w} | ¬ Disjoint (target x) (target w)}.ncard := by
        let A₀ : Set S₀ := {x : S₀ | φ₀ x ∈ target w}
        let A₁ : Set W := {x ∈ (S₁ \ S₀) \ {w} | ¬ Disjoint (target x) (target w)}
        have hsub_rng : Set.range φ ∩ target w ⊆ (fun x : S₀ ↦ φ₀ x) '' A₀ ∪
            ((fun x : ↥(S k \ S₀) ↦ φ ⟨x.1, x.2.1⟩) '' {x : ↥(S k \ S₀) | x.1 ∈ A₁}) := by
          rintro v ⟨⟨y, rfl⟩, hvw⟩
          by_cases hy₀ : y.1 ∈ S₀
          · exact Or.inl ⟨⟨y.1, hy₀⟩,
              by dsimp [A₀]; rw [← hφ₀ ⟨y.1, hy₀⟩]; exact hvw, (hφ₀ ⟨y.1, hy₀⟩).symm⟩
          · exact Or.inr ⟨⟨y.1, y.2, hy₀⟩,
              ⟨⟨⟨hSk_sub k hklt.le y.2, hy₀⟩, fun heq ↦ hw_not (heq ▸ y.2)⟩,
                Set.not_disjoint_iff.mpr ⟨φ y, hφt y hy₀, hvw⟩⟩, rfl⟩
        have hA₁ : ((fun x : ↥(S k \ S₀) ↦ φ ⟨x.1, x.2.1⟩) ''
            {x : ↥(S k \ S₀) | x.1 ∈ A₁}).ncard ≤ A₁.ncard := by
          refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
          rw [← Set.ncard_image_of_injective _ (Subtype.val_injective :
            Function.Injective fun x : ↥(S k \ S₀) ↦ x.1)]
          exact Set.ncard_le_ncard (fun x ⟨y, hy, heq⟩ ↦ heq ▸ hy) (Set.toFinite _)
        exact (Set.ncard_le_ncard hsub_rng (Set.toFinite _)).trans
          ((Set.ncard_union_le _ _).trans (add_le_add (Set.ncard_image_le (Set.toFinite _)) hA₁))
      have hnonempty : ((G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) \ Set.range φ).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]
        have hsplit := Set.ncard_sdiff_add_ncard_of_subset
          (Set.inter_subset_left : (G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) ∩ Set.range φ ⊆
            G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) (Set.toFinite _)
        rw [show (G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) \
          ((G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) ∩ Set.range φ) =
          (G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) \ Set.range φ from by ext; simp] at hsplit
        have := Set.ncard_le_ncard (fun _ ⟨⟨_, ht⟩, hr⟩ ↦ ⟨hr, ht⟩ :
          (G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) ∩ Set.range φ ≤ Set.range φ ∩ target w)
          (Set.toFinite _)
        omega
      obtain ⟨v, ⟨huv, hv_tgt⟩, hv_rng⟩ := hnonempty
      obtain ⟨ψ, hψ_ext, hψ_w⟩ := Copy.exists_extend_insert hw_not hpS hp_uniq φ hv_rng huv
      refine ⟨copyCastMain hSk1_eq.symm ψ,
        fun x ↦ by rw [copyCastMain_apply, hψ_ext ⟨x.1, hS0_sub k hklt.le x.2⟩, hφ₀ x],
        fun x hx ↦ ?_⟩
      rw [copyCastMain_apply]
      rcases Set.mem_insert_iff.mp (show x.1 ∈ insert w (S k) from hSk1_eq ▸ x.2) with hxw | hxS
      · rw [show ∀ h1 : x.1 ∈ insert w (S k), ψ ⟨x.1, h1⟩ = v from fun _ ↦
          (congrArg ψ (Subtype.ext hxw)).trans hψ_w, hxw]; exact hv_tgt
      · rw [show ∀ h1 : x.1 ∈ insert w (S k), ψ ⟨x.1, h1⟩ = φ ⟨x.1, hxS⟩ from fun _ ↦
          hψ_ext ⟨x.1, hxS⟩]; exact hφt ⟨x.1, hxS⟩ hx
  obtain ⟨ψ, hψ₀, hψt⟩ := hchain (S₁.ncard - S₀.ncard) le_rfl
  exact ⟨copyCastMain hSm_eq ψ, fun x ↦ by rw [copyCastMain_apply, hψ₀ x],
    fun w hw ↦ by rw [copyCastMain_apply]; exact hψt ⟨w.1, hSm_eq.symm ▸ w.2⟩ hw⟩

/-- Neighbors `y` of `c` in `T` whose component `T.bridgeReachSet y c` has size at least `2`. -/
def nonSingletonRoots {W : Type*} (T : SimpleGraph W) (c : W) : Set W :=
  {y ∈ T.neighborSet c | 2 ≤ (T.bridgeReachSet y c).ncard}

lemma isLeaf_of_adj_ncard_bridgeReachSet_lt_two {W : Type*} [Finite W]
    {T : SimpleGraph W} (_hT : T.IsTree) {c y : W} (hcy : T.Adj c y)
    (hlt2 : ¬ 2 ≤ (T.bridgeReachSet y c).ncard) : T.IsLeaf y := by
  have hpos : 1 ≤ (T.bridgeReachSet y c).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, T.self_mem_bridgeReachSet y c⟩
  have h1 : (T.bridgeReachSet y c).ncard = 1 := by omega
  refine ⟨c, hcy.symm, fun z hyz ↦ ?_⟩; by_contra hzc
  have hzB : z ∈ T.bridgeReachSet y c := by
    rw [mem_bridgeReachSet]; refine Adj.reachable (deleteEdges_adj.mpr ⟨hyz, fun heq ↦ ?_⟩)
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, h1'⟩ | ⟨_, h2'⟩
    · exact hzc h1'
    · exact hyz.ne h2'.symm
  have hsub : ({y, z} : Set W) ⊆ T.bridgeReachSet y c := fun u hu ↦ by
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with h | h <;> rw [h]
    exacts [T.self_mem_bridgeReachSet y c, hzB]
  have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair hyz.ne, h1] at h2; omega

lemma nonSingletonRoots_ncard_lt {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (_ht₁ : 1 ≤ t₁)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hc₁ : I₁.ncard = t₁)
    {c : W} (hc_I₁ : c ∈ I₁) :
    (nonSingletonRoots T c).ncard < t₁ := by
  classical
  have := Fintype.ofFinite W
  let K : Finset W := (nonSingletonRoots T c).toFinset
  rw [Set.ncard_eq_toFinset_card' (nonSingletonRoots T c)]
  have hpick : ∀ y : W, y ∈ K → ∃ z ∈ I₁ \ {c}, z ∈ T.bridgeReachSet y c := by
    intro y hy
    have hyK : y ∈ nonSingletonRoots T c := Set.mem_toFinset.mp hy
    have hy₂ : y ∈ I₂ := hBip.mem_of_mem_adj hc_I₁ hyK.1
    obtain ⟨w, hwB, hwy⟩ := Set.exists_ne_of_one_lt_ncard hyK.2 y
    let tr := Classical.choice ((hT.isTree.isTree_induce_bridgeReachSet y c).connected
      ⟨y, T.self_mem_bridgeReachSet y c⟩ ⟨w, hwB⟩)
    have htr_nn : ¬ tr.Nil := Walk.not_nil_of_ne fun h ↦ hwy (congrArg Subtype.val h).symm
    let z : W := tr.snd.1
    have hyz : T.Adj y z := tr.adj_snd htr_nn
    have hzB : z ∈ T.bridgeReachSet y c := tr.snd.2
    have hzI₁ : z ∈ I₁ := hBip.symm.mem_of_mem_adj hy₂ hyz
    have hzc : z ≠ c := fun h ↦
      (hT.isTree.isBridge_of_adj hyK.1).notMem_bridgeReachSet_swap (h ▸ hzB)
    exact ⟨z, ⟨hzI₁, hzc⟩, hzB⟩
  let g : W → W := fun y ↦ if hy : y ∈ K then (hpick y hy).choose else y
  have hg_mem : ∀ y ∈ K, g y ∈ I₁ \ {c} := fun y hy ↦ by
    dsimp [g]; rw [dite_eq_left hy]; exact (hpick y hy).choose_spec.1
  have hgB : ∀ y ∈ K, g y ∈ T.bridgeReachSet y c := fun y hy ↦ by
    dsimp [g]; rw [dite_eq_left hy]; exact (hpick y hy).choose_spec.2
  have hinj : Set.InjOn g (K : Set W) := by
    intro y₁ hy₁ y₂ hy₂ heq; by_contra hne
    exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne_root hT.isTree
      (Set.mem_toFinset.mp hy₁).1 (Set.mem_toFinset.mp hy₂).1 hne) (hgB y₁ hy₁) (heq ▸ hgB y₂ hy₂)
  have hle : K.card ≤ (I₁ \ {c}).ncard := by
    rw [← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset, Finset.coe_image]
    exact Set.ncard_le_ncard (by rintro _ ⟨y, hy, rfl⟩; exact hg_mem y hy) (Set.toFinite _)
  have hsdiff := ncard_sdiff_singleton_of_mem hc_I₁
  rw [hc₁] at hsdiff; dsimp only [K] at hle; omega

lemma non_center_leaf_hall_contra {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ : ℕ} (h500 : 500 * t₁ ≤ t₂) {I₂ : Set W} (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    {L_rem L' : Set W} (hL'sub : L' ⊆ L_rem) (hL_rem_sub : L_rem ⊆ treeLeavesInPart₂ T I₂)
    (h_no_c : ∀ ℓ ∈ L', ¬ T.Adj ℓ c)
    {U_ncard P_ncard c_deg : ℕ} (hc_deg : c_deg ≤ 5)
    (hU_ge : t₂ - 2 * t₁ - 1 ≤ U_ncard) (hP_le : P_ncard ≤ c_deg * t₁)
    (hlt : U_ncard < L'.ncard + P_ncard) : False := by
  let L₂ := treeLeavesInPart₂ T I₂
  have hc_sub : T.neighborSet c ∩ L₂ ⊆ L₂ \ L' := fun ℓ hℓ ↦
    ⟨hℓ.2, fun hℓL' ↦ h_no_c ℓ hℓL' hℓ.1.symm⟩
  have h1 := Set.ncard_le_ncard hc_sub (Set.toFinite _)
  have h2 := Set.ncard_sdiff_add_ncard_of_subset (hL'sub.trans hL_rem_sub) (Set.toFinite L₂)
  change (L₂ \ L').ncard + L'.ncard = L₂.ncard at h2
  have h3 : (t₂ : ℝ) / 4 < ((T.neighborSet c ∩ L₂).ncard : ℝ) := isTreeCenter_iff.mp hc_center
  have h4 : L₂.ncard ≤ t₂ := hc₂ ▸ Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite I₂)
  have hsum_nat : (T.neighborSet c ∩ L₂).ncard + L'.ncard ≤ t₂ := by omega
  by_cases ht₁_zero : t₁ = 0
  · have hpos_c : 1 ≤ (T.neighborSet c ∩ L₂).ncard := by
      have h0 : (0 : ℝ) ≤ (t₂ : ℝ) / 4 := by positivity
      exact_mod_cast show (0 : ℝ) < ((T.neighborSet c ∩ L₂).ncard : ℝ) by linarith
    have hP0 : P_ncard = 0 := by rw [ht₁_zero, mul_zero] at hP_le; omega
    omega
  · have ht₁_pos : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht₁_zero
    have h5 : ((T.neighborSet c ∩ L₂).ncard : ℝ) + (L'.ncard : ℝ) ≤ (t₂ : ℝ) := by
      exact_mod_cast hsum_nat
    have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
    have hU_r : (t₂ : ℝ) ≤ (U_ncard : ℝ) + 2 * (t₁ : ℝ) + 1 := by
      exact_mod_cast (show t₂ ≤ U_ncard + 2 * t₁ + 1 by omega)
    have hP_r : (P_ncard : ℝ) ≤ 5 * (t₁ : ℝ) := by
      exact_mod_cast (show P_ncard ≤ 5 * t₁ by nlinarith)
    have hlt_r : (U_ncard : ℝ) < (L'.ncard : ℝ) + (P_ncard : ℝ) := by exact_mod_cast hlt
    linarith

lemma exists_copy_of_center_of_cross_ge_m {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c) (hn_ge : 2 * t₂ + 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmax : ∀ [DecidableRel Gᶜ.Adj], Gᶜ.maxDegree < t₂)
    {X₀ X₁ : Finset (Fin n)} (hdisj : Disjoint X₀ X₁)
    (hX₁_deg : ∀ x ∈ X₁, t₂ - 2 * t₁ ≤ (G.neighborFinset x ∩ X₁).card)
    (hX₀_cross : ∀ u ∈ X₀, (G.neighborFinset u ∩ X₁).card ≤ t₁)
    {v : Fin n} (hvX₀ : v ∈ X₀)
    (hm_le : (nonSingletonRoots T c).ncard ≤ (G.neighborFinset v ∩ X₁).card) :
    T ⊑ G := by
  classical
  have := Fintype.ofFinite W
  have hc_I₁ : c ∈ I₁ := hc_center.mem_part₁ hBip hcov
  let L₂ := treeLeavesInPart₂ T I₂
  let S_full : Set W := (L₂ᶜ : Set W)
  have hS_full_card : S_full.ncard ≤ 2 * t₁ - 1 :=
    ncard_compl_treeLeavesInPart₂_le hT.isTree hBip hcov hc₁ hc₂ ht₁ hT.pos_right
  have hc_not_L : c ∉ L₂ := fun h ↦ Set.disjoint_left.mp hBip.disjoint hc_I₁ h.2
  have hS_full_tree : (T.induce S_full).IsTree :=
    IsTree.induce_compl_of_subset_leafSet hT.isTree (treeLeavesInPart₂_subset_leafSet T I₂)
      ⟨c, hc_not_L⟩
  obtain ⟨M_root, hM_sub, hM_card⟩ := Finset.exists_subset_card_eq hm_le
  let U₁ : Finset (Fin n) := X₁ \ G.neighborFinset v
  have hM_disj_U₁ : Disjoint M_root U₁ := Finset.disjoint_left.mpr fun z hzM hzU ↦
    (Finset.mem_sdiff.mp hzU).2 (Finset.mem_inter.mp (hM_sub hzM)).1
  have hv_not_M : v ∉ M_root := fun h ↦
    G.notMem_neighborFinset_self v (Finset.mem_inter.mp (hM_sub h)).1
  have hv_not_U₁ : v ∉ U₁ := fun h ↦
    Finset.disjoint_left.mp hdisj hvX₀ (Finset.mem_sdiff.mp h).1
  have hU₁_deg : ∀ x ∈ X₁, t₂ - 3 * t₁ ≤ (G.neighborFinset x ∩ U₁).card := by
    intro x hx
    have h1 := hX₁_deg x hx
    have h2 := hX₀_cross v hvX₀
    have hsub : (G.neighborFinset x ∩ X₁) \ (G.neighborFinset v ∩ X₁) ⊆
        G.neighborFinset x ∩ U₁ := fun z hz ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_inter, U₁] at hz ⊢
      exact ⟨hz.1.1, hz.1.2, fun hG ↦ hz.2 ⟨hG, hz.1.2⟩⟩
    have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset x ∩ X₁)
      (G.neighborFinset v ∩ X₁)
    have hinter := Finset.card_le_card
      (Finset.inter_subset_right (s₁ := G.neighborFinset x ∩ X₁) (s₂ := G.neighborFinset v ∩ X₁))
    have hle := Finset.card_le_card hsub; omega
  let φ₀ : (T.induce ({c} : Set W)).Copy G :=
    ⟨⟨fun _ ↦ v, fun {x y} hxy ↦ by
      have hx : x.1 = c := Set.mem_singleton_iff.mp x.2
      have hy : y.1 = c := Set.mem_singleton_iff.mp y.2
      have hxy' : T.Adj x.1 y.1 := hxy
      rw [hx, hy] at hxy'; exact False.elim (T.loopless.irrefl c hxy')⟩,
      fun x y _ ↦ Subtype.ext ((Set.mem_singleton_iff.mp x.2).trans
        (Set.mem_singleton_iff.mp y.2).symm)⟩
  let target : W → Set (Fin n) := fun w ↦
    if T.Adj c w then (M_root : Set (Fin n)) else (U₁ : Set (Fin n))
  obtain ⟨φ, hφ₀, hφt⟩ := exists_extend_subtree_copy_from_root_greedy hT.isTree
    (Set.mem_singleton c)
    (by
      have : Unique ({c} : Set W) := ⟨⟨⟨c, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
      exact ⟨⟨fun x y ↦ Subsingleton.elim x y ▸ Reachable.refl x⟩, hT.isTree.isAcyclic.induce _⟩)
    hS_full_tree (Set.singleton_subset_iff.mpr hc_not_L) φ₀ target
    (fun w ⟨hwS, hwc⟩ p hpS hpw hno_cw u hu₀ hu_not ↦ by
      by_cases hpc : p = c
      · have hu_eq : u = v := hu₀ (hpc ▸ rfl)
        have hcw : T.Adj c w := hpc ▸ hpw
        have h1 : {x : ({c} : Set W) | φ₀ x ∈ target w}.ncard = 0 := by
          have : {x : ({c} : Set W) | φ₀ x ∈ target w} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
              simp only [target, hcw, ↓reduceIte, Finset.mem_coe] at hx; exact hv_not_M hx
          rw [this, Set.ncard_empty]
        have hsub_K : {x ∈ (S_full \ {c}) \ {w} | ¬ Disjoint (target x) (target w)} ⊆
            nonSingletonRoots T c \ {w} := by
          intro x hx
          have hcx : T.Adj c x := by
            by_contra hncx; apply hx.2
            simp only [target, hncx, ↓reduceIte, hcw]
            exact (Finset.disjoint_coe.mpr hM_disj_U₁).symm
          refine ⟨⟨hcx, ?_⟩, hx.1.2⟩; by_contra hlt2
          exact hx.1.1.1 ⟨isLeaf_of_adj_ncard_bridgeReachSet_lt_two hT.isTree hcx hlt2,
            hBip.mem_of_mem_adj hc_I₁ hcx⟩
        have hwK : w ∈ nonSingletonRoots T c := by
          refine ⟨hcw, ?_⟩; by_contra hlt2
          exact hwS ⟨isLeaf_of_adj_ncard_bridgeReachSet_lt_two hT.isTree hcw hlt2,
            hBip.mem_of_mem_adj hc_I₁ hcw⟩
        have h2 : {x ∈ (S_full \ {c}) \ {w} | ¬ Disjoint (target x) (target w)}.ncard <
            (nonSingletonRoots T c).ncard := by
          have hsdiff := ncard_sdiff_singleton_of_mem hwK
          exact lt_of_le_of_lt (Set.ncard_le_ncard hsub_K (Set.toFinite _)) (by omega)
        have hRHS : (nonSingletonRoots T c).ncard ≤ (G.neighborSet u ∩ target w).ncard := by
          have hsub_M : (M_root : Set (Fin n)) ⊆ G.neighborSet u ∩ target w := fun z hz ↦ by
            simp only [Finset.mem_coe] at hz
            refine ⟨hu_eq ▸ (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp (hM_sub hz)).1, ?_⟩
            simpa [target, hcw] using hz
          exact hM_card ▸ (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub_M (Set.toFinite _))
        omega
      · have hncw : ¬ T.Adj c w := hno_cw hpc
        have hu_mem : u ∈ target p := hu_not (by simpa using hpc)
        have huX₁ : u ∈ X₁ := by
          by_cases hcp : T.Adj c p
          · simp only [target, hcp, ↓reduceIte, Finset.mem_coe] at hu_mem
            exact (Finset.mem_inter.mp (hM_sub hu_mem)).2
          · simp only [target, hcp, ↓reduceIte, Finset.mem_coe, U₁] at hu_mem
            exact (Finset.mem_sdiff.mp hu_mem).1
        have hLHS' : {x : ({c} : Set W) | φ₀ x ∈ target w}.ncard +
            {x ∈ (S_full \ {c}) \ {w} | ¬ Disjoint (target x) (target w)}.ncard <
            S_full.ncard := by
          have h0 : {x : ({c} : Set W) | φ₀ x ∈ target w}.ncard = 0 := by
            have : {x : ({c} : Set W) | φ₀ x ∈ target w} = ∅ :=
              Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
                simp only [target, hncw, ↓reduceIte, Finset.mem_coe] at hx; exact hv_not_U₁ hx
            rw [this, Set.ncard_empty]
          have hsub_S : {x ∈ (S_full \ {c}) \ {w} | ¬ Disjoint (target x) (target w)} ⊆
              S_full \ {w} := fun x hx ↦ ⟨hx.1.1.1, hx.1.2⟩
          have hsdiff := ncard_sdiff_singleton_of_mem hwS
          have hle := Set.ncard_le_ncard hsub_S (Set.toFinite _)
          omega
        have hRHS : t₂ - 3 * t₁ ≤ (G.neighborSet u ∩ target w).ncard := by
          have hsub_U : ((G.neighborFinset u ∩ U₁ : Finset (Fin n)) : Set (Fin n)) ⊆
              G.neighborSet u ∩ target w := fun z hz ↦ by
            simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hz
            refine ⟨hz.1, ?_⟩; simpa [target, hncw] using hz.2
          exact (hU₁_deg u huX₁).trans
            (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub_U (Set.toFinite _))
        omega)
  have hall := (exists_extend_tree_copy_of_hall hBip (Set.Subset.refl L₂) φ).mpr
  refine ⟨(hall ?_).choose⟩
  rintro ⟨L', hL'sub, ⟨ℓ₀, hℓ₀⟩, hlt⟩
  let U : Set (Fin n) :=
    {z : Fin n | ∃ p : (L₂ᶜ : Set W), (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ G.Adj (φ p) z}
  change U.ncard < L'.ncard + ((φ : (L₂ᶜ : Set W) → Fin n) ⁻¹' U).ncard at hlt
  have hGc_max : Gᶜ.maxDegree < t₂ := hmax
  have hv_Gdeg : t₂ + 1 ≤ G.degree v := by
    have hsum_deg := degree_add_compl_eq_pred G v
    have hGc_v : Gᶜ.degree v < t₂ := lt_of_le_of_lt (Gᶜ.degree_le_maxDegree v) hGc_max
    omega
  by_cases h_c : ∃ ℓ ∈ L', T.Adj ℓ c
  · have hφc : φ ⟨c, hc_not_L⟩ = v := hφ₀ ⟨c, rfl⟩
    let K_root : Set (L₂ᶜ : Set W) := {x : (L₂ᶜ : Set W) | T.Adj c x.1}
    let K_out : Set (L₂ᶜ : Set W) :=
      {x : (L₂ᶜ : Set W) | x ∈ (φ : (L₂ᶜ : Set W) → Fin n) ⁻¹' U ∧ x.1 ≠ c ∧ ¬ T.Adj c x.1}
    have hK_out_U₁ : ∀ x ∈ K_out, φ x ∈ U₁ := fun x hx ↦ by
      have hxt := hφt x hx.2.1; simpa [target, hx.2.2] using hxt
    have hU_ge : t₂ + 1 + K_out.ncard ≤ U.ncard := by
      have hdisj_U : Disjoint (G.neighborSet v) ((φ : (L₂ᶜ : Set W) → Fin n) '' K_out) :=
        Set.disjoint_left.mpr fun z hz1 ⟨x, hx, hxz⟩ ↦
          (Finset.mem_sdiff.mp (hxz ▸ hK_out_U₁ x hx)).2 ((G.mem_neighborFinset v z).mpr hz1)
      have hunion_U : G.neighborSet v ∪ ((φ : (L₂ᶜ : Set W) → Fin n) '' K_out) ⊆ U := by
        rintro z (hz1 | ⟨x, hx, rfl⟩)
        · obtain ⟨ℓ, hℓL', hℓc⟩ := h_c
          exact ⟨⟨c, hc_not_L⟩, ⟨ℓ, hℓL', hℓc⟩, hφc.symm ▸ hz1⟩
        · exact hx.1
      have hle := Set.ncard_le_ncard hunion_U (Set.toFinite U)
      have hφ_inj : Function.Injective (φ : (L₂ᶜ : Set W) → Fin n) := φ.injective
      rw [Set.ncard_union_eq hdisj_U (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective K_out hφ_inj, G.ncard_neighborSet] at hle
      omega
    have hK_root_le : K_root.ncard ≤ (nonSingletonRoots T c).ncard := by
      rw [← Set.ncard_image_of_injective K_root Subtype.val_injective]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro w ⟨x, hx, rfl⟩
      refine ⟨hx, ?_⟩; by_contra hlt2
      exact x.2 ⟨isLeaf_of_adj_ncard_bridgeReachSet_lt_two hT.isTree hx hlt2,
        hBip.mem_of_mem_adj hc_I₁ hx⟩
    have hpre_le : ((φ : (L₂ᶜ : Set W) → Fin n) ⁻¹' U).ncard ≤
        1 + (nonSingletonRoots T c).ncard + K_out.ncard := by
      have hcov_pre : (φ : (L₂ᶜ : Set W) → Fin n) ⁻¹' U ⊆
          insert ⟨c, hc_not_L⟩ (K_root ∪ K_out) := by
        intro x hx
        by_cases hxc : x.1 = c
        · exact Set.mem_insert_iff.mpr (Or.inl (Subtype.ext hxc))
        · by_cases hcx : T.Adj c x.1
          exacts [Set.mem_insert_of_mem _ (Or.inl hcx),
            Set.mem_insert_of_mem _ (Or.inr ⟨hx, hxc, hcx⟩)]
      have h1 := Set.ncard_le_ncard hcov_pre (Set.toFinite _)
      have h2 := Set.ncard_insert_le ⟨c, hc_not_L⟩ (K_root ∪ K_out)
      have h3 := Set.ncard_union_le K_root K_out
      omega
    have hL'_le : L'.ncard + (nonSingletonRoots T c).ncard ≤ t₂ := by
      have hdisj_L : Disjoint L₂ (nonSingletonRoots T c) :=
        Set.disjoint_left.mpr fun y hyL hyK ↦ by
          obtain ⟨u, _, hu_uniq⟩ := hyL.1
          have h1 := Set.ncard_singleton y ▸ (Set.ncard_le_ncard
            (show T.bridgeReachSet y c ⊆ {y} from fun z hz ↦ by
              by_contra hzy
              let tr := Classical.choice ((hT.isTree.isTree_induce_bridgeReachSet y c).connected
                ⟨y, T.self_mem_bridgeReachSet y c⟩ ⟨z, hz⟩)
              have htr_nn : ¬ tr.Nil :=
                Walk.not_nil_of_ne fun h' ↦ hzy (congrArg Subtype.val h').symm
              have hyz : T.Adj y tr.snd.1 := tr.adj_snd htr_nn
              have hzc : tr.snd.1 ≠ c := fun hc' ↦ by
                have hmem : tr.snd.1 ∈ T.bridgeReachSet y c := tr.snd.2
                rw [hc'] at hmem
                exact (hT.isTree.isBridge_of_adj hyK.1).notMem_bridgeReachSet_swap hmem
              exact hzc ((hu_uniq tr.snd.1 hyz).trans (hu_uniq c hyK.1.symm).symm))
            (Set.toFinite _))
          have h2 := hyK.2; omega
      have hunion_I₂ : L₂ ∪ nonSingletonRoots T c ⊆ I₂ :=
        Set.union_subset Set.inter_subset_right fun y hy ↦ hBip.mem_of_mem_adj hc_I₁ hy.1
      have hle := Set.ncard_le_ncard hunion_I₂ (Set.toFinite I₂)
      rw [Set.ncard_union_eq hdisj_L (Set.toFinite _) (Set.toFinite _), hc₂] at hle
      have hL'L₂ := Set.ncard_le_ncard hL'sub (Set.toFinite L₂)
      omega
    omega
  · push Not at h_c
    have hℓ₀L₂ : ℓ₀ ∈ L₂ := hL'sub hℓ₀
    let p₀ : (L₂ᶜ : Set W) := ⟨leafParent T ℓ₀, fun hpL ↦
      Set.disjoint_left.mp hBip.disjoint (leafParent_mem_part₁ hBip hℓ₀L₂.1 hℓ₀L₂.2) hpL.2⟩
    have hℓ₀p₀ : T.Adj ℓ₀ p₀.1 := adj_leafParent_of_isLeaf hℓ₀L₂.1
    have hp₀c : p₀.1 ≠ c := fun h ↦ h_c ℓ₀ hℓ₀ (h ▸ hℓ₀p₀)
    have hncp₀ : ¬ T.Adj c p₀.1 := fun hadj ↦
      Set.disjoint_left.mp hBip.disjoint (leafParent_mem_part₁ hBip hℓ₀L₂.1 hℓ₀L₂.2)
        (hBip.mem_of_mem_adj hc_I₁ hadj)
    have hp₀_X₁ : φ p₀ ∈ X₁ := by
      have hpt := hφt p₀ hp₀c
      simp only [target, hncp₀, ↓reduceIte, Finset.mem_coe, U₁] at hpt
      exact (Finset.mem_sdiff.mp hpt).1
    have hU_ge : t₂ - 2 * t₁ - 1 ≤ U.ncard := by
      have hsub : ((G.neighborFinset (φ p₀) ∩ X₁ : Finset (Fin n)) : Set (Fin n)) ⊆ U := by
        intro z hz; simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hz
        exact ⟨p₀, ⟨ℓ₀, hℓ₀, hℓ₀p₀⟩, hz.1⟩
      have hdeg := (hX₁_deg (φ p₀) hp₀_X₁).trans
        (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
      omega
    exact non_center_leaf_hall_contra h500 hc₂ hc_center hL'sub (Set.Subset.refl L₂) h_c
      (by omega : 2 ≤ 5) hU_ge
      ((ncard_preimage_le_ncard_set φ U).trans (hS_full_card.trans (Nat.sub_le _ 1))) hlt

lemma exists_copy_of_center_with_non_neighbors {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (hn_lo : 2 * (t₂ : ℝ) +
      max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) ≤ (n : ℝ))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmax : ∀ [DecidableRel Gᶜ.Adj], Gᶜ.maxDegree < t₂)
    {C D : Finset (Fin n)} (hpart : IsApproxExtremalPartition G t₁ C D) (hCD_le : C.card ≤ D.card)
    {v : Fin n} (hvC : v ∈ C)
    {𝒜 ℬ : Set W} (h𝒜 : 𝒜 ⊆ nonSingletonRoots T c) (hℬ : ℬ ⊆ nonSingletonRoots T c)
    {S₀ : Set W} (hS₀_lo : insert c (𝒜 ∪ ℬ) ⊆ S₀)
    (hS₀_hi : S₀ ⊆ insert c (⋃ y ∈ 𝒜 ∪ ℬ, T.bridgeReachSet y c))
    (hℬ_closed : ∀ y ∈ ℬ, T.bridgeReachSet y c ⊆ S₀)
    (hS₀_tree : (T.induce S₀).IsTree) (hS₀_card : S₀.ncard ≤ 3 * t₁)
    (hAnon_card : t₁ - 1 ≤ (S₀ \ insert c (𝒜 ∪ ℬ)).ncard)
    (φ₀ : (T.induce S₀).Copy G)
    (hφ₀_c : φ₀ ⟨c, hS₀_lo (Set.mem_insert c _)⟩ = v)
    (hφ₀_𝒜 : ∀ y (hy : y ∈ 𝒜),
      φ₀ ⟨y, hS₀_lo (Set.mem_insert_of_mem c (Or.inl hy))⟩ ∈ G.neighborFinset v ∩ D)
    (hφ₀_ℬ : ∀ y (hy : y ∈ ℬ),
      φ₀ ⟨y, hS₀_lo (Set.mem_insert_of_mem c (Or.inr hy))⟩ ∈ G.neighborFinset v ∩ C)
    (hφ₀_non : ∀ z : S₀, z.1 ∉ insert c (𝒜 ∪ ℬ) → φ₀ z ∈ D \ G.neighborFinset v) :
    T ⊑ G := by
  classical
  have := Fintype.ofFinite W
  have hc_I₁ : c ∈ I₁ := hc_center.mem_part₁ hBip hcov
  obtain ⟨hCdeg, hDdeg, _⟩ := approx_part_degrees hpart hCD_le hT.pos_right hn_lo
  let L₂ := treeLeavesInPart₂ T I₂
  let S₁ : Set W := S₀ ∪ (L₂ᶜ : Set W)
  let L_rem : Set W := L₂ \ S₀
  have hL_rem_compl : (L_remᶜ : Set W) = S₁ := by
    ext w; simp only [L_rem, S₁, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union]; tauto
  have hc_not_L : c ∉ L₂ := fun h ↦ Set.disjoint_left.mp hBip.disjoint hc_I₁ h.2
  have hS₁_tree : (T.induce S₁).IsTree := by
    rw [← hL_rem_compl]
    exact IsTree.induce_compl_of_subset_leafSet hT.isTree
      (Set.sdiff_subset.trans (treeLeavesInPart₂_subset_leafSet T I₂))
      ⟨c, fun h ↦ hc_not_L h.1⟩
  have hS₁_card : S₁.ncard ≤ 5 * t₁ := by
    have h1 := Set.ncard_union_le S₀ (L₂ᶜ : Set W)
    have h2 := ncard_compl_treeLeavesInPart₂_le hT.isTree hBip hcov hc₁ hc₂ ht₁ hT.pos_right
    dsimp only [S₁, L₂] at h1 ⊢; omega
  let N_C : Finset (Fin n) := G.neighborFinset v ∩ C
  let C_other : Finset (Fin n) := C.erase v
  let D_other : Finset (Fin n) := D \ G.neighborFinset v
  let T_𝒜_br : Set W := ⋃ y ∈ 𝒜, T.bridgeReachSet y c
  let target : W → Set (Fin n) := fun w ↦
    if w ∈ T_𝒜_br then (D_other : Set (Fin n))
    else if T.Adj c w then (N_C : Set (Fin n))
    else (C_other : Set (Fin n))
  obtain ⟨φ, hφ_ext, hφ_t⟩ := exists_extend_subtree_copy_from_root_greedy hT.isTree
    (hS₀_lo (Set.mem_insert c _)) hS₀_tree hS₁_tree Set.subset_union_left φ₀ target
    (fun w ⟨hwS₁, hw₀⟩ p hpS₁ hpw hno_cw u hu₀ hu_not ↦ by
      have hLHS : {x : S₀ | φ₀ x ∈ target w}.ncard +
          {x ∈ (S₁ \ S₀) \ {w} | ¬ Disjoint (target x) (target w)}.ncard ≤ 8 * t₁ := by
        have h1 : {x : S₀ | φ₀ x ∈ target w}.ncard ≤ S₀.ncard := by
          have := Set.ncard_le_ncard (Set.subset_univ {x : S₀ | φ₀ x ∈ target w}) (Set.toFinite _)
          rwa [Set.ncard_univ, Nat.card_coe_set_eq] at this
        have h2 : {x ∈ (S₁ \ S₀) \ {w} | ¬ Disjoint (target x) (target w)}.ncard ≤ S₁.ncard :=
          Set.ncard_le_ncard (fun x hx ↦ hx.1.1.1) (Set.toFinite _)
        omega
      by_cases hw𝒜_br : w ∈ T_𝒜_br
      · obtain ⟨y, hy𝒜, hwy⟩ := Set.mem_iUnion₂.mp hw𝒜_br
        have hpc : p ≠ c := fun hpc ↦ by
          have hcw : T.Adj c w := hpc ▸ hpw
          have hne : y ≠ w := fun hyw ↦
            hw₀ (hS₀_lo (Set.mem_insert_of_mem c (Or.inl (hyw ▸ hy𝒜))))
          exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne_root hT.isTree
            (h𝒜 hy𝒜).1 hcw hne) hwy (T.self_mem_bridgeReachSet w c)
        have hp_br : p ∈ T.bridgeReachSet y c :=
          mem_bridgeReachSet_of_mem_adj_ne hT.isTree (h𝒜 hy𝒜).1 hwy hpw.symm hpc
        have hp𝒜_br : p ∈ T_𝒜_br := Set.mem_iUnion₂.mpr ⟨y, hy𝒜, hp_br⟩
        have huD : u ∈ D := by
          by_cases hp₀ : p ∈ S₀
          · have hu_eq := hu₀ hp₀
            by_cases hp_in : p ∈ insert c (𝒜 ∪ ℬ)
            · rcases Set.mem_insert_iff.mp hp_in with rfl | hp𝒜 | hpℬ
              · exact False.elim (hpc rfl)
              · exact hu_eq ▸ (Finset.mem_inter.mp (hφ₀_𝒜 p hp𝒜)).2
              · exfalso
                by_cases hpy : p = y
                · have hsub_eq : (⟨p, hS₀_lo (Set.mem_insert_of_mem c (Or.inr hpℬ))⟩ : S₀) =
                      ⟨y, hS₀_lo (Set.mem_insert_of_mem c (Or.inl hy𝒜))⟩ := Subtype.ext hpy
                  have hD := (Finset.mem_inter.mp (hφ₀_𝒜 y hy𝒜)).2
                  have hC := (Finset.mem_inter.mp (hφ₀_ℬ p hpℬ)).2
                  rw [hsub_eq] at hC
                  exact Finset.disjoint_left.mp hpart.1 hC hD
                · exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne_root hT.isTree
                    (hℬ hpℬ).1 (h𝒜 hy𝒜).1 hpy) (T.self_mem_bridgeReachSet p c) hp_br
            · exact hu_eq ▸ (Finset.mem_sdiff.mp (hφ₀_non ⟨p, hp₀⟩ hp_in)).1
          · have hu_mem := hu_not hp₀
            simp only [target, hp𝒜_br, ↓reduceIte, Finset.mem_coe, D_other] at hu_mem
            exact (Finset.mem_sdiff.mp hu_mem).1
        have hRHS : t₂ - 3 * t₁ ≤ (G.neighborSet u ∩ target w).ncard := by
          have hsub : ((G.neighborFinset u ∩ D_other : Finset (Fin n)) : Set (Fin n)) ⊆
              G.neighborSet u ∩ target w := fun z hz ↦ by
            simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hz
            refine ⟨hz.1, ?_⟩
            simp only [target, hw𝒜_br, ↓reduceIte, Finset.mem_coe, D_other]
            exact hz.2
          have hsub2 : (G.neighborFinset u ∩ D) \ (G.neighborFinset v ∩ D) ⊆
              G.neighborFinset u ∩ D_other := fun z hz ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_inter, D_other] at hz ⊢
            exact ⟨hz.1.1, hz.1.2, fun hG ↦ hz.2 ⟨hG, hz.1.2⟩⟩
          have h1 := (hDdeg u huD).2.2
          have h2 : (G.neighborFinset v ∩ D).card ≤ t₁ := (hCdeg v hvC).2.1
          have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset u ∩ D)
            (G.neighborFinset v ∩ D)
          have hinter := Finset.card_le_card (Finset.inter_subset_right
            (s₁ := G.neighborFinset u ∩ D) (s₂ := G.neighborFinset v ∩ D))
          have hle := Finset.card_le_card hsub2
          exact (by omega : t₂ - 3 * t₁ ≤ (G.neighborFinset u ∩ D_other).card).trans
            (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
        omega
      · by_cases hpc : p = c
        · have hu_eq : u = v :=
            (hu₀ (hpc ▸ hS₀_lo (Set.mem_insert c _))).trans
              ((congrArg φ₀ (Subtype.ext hpc)).trans hφ₀_c)
          have hcw : T.Adj c w := hpc ▸ hpw
          have hRHS : t₂ - 2 * t₁ ≤ (G.neighborSet u ∩ target w).ncard := by
            have hsub : (N_C : Set (Fin n)) ⊆ G.neighborSet u ∩ target w := fun z hz ↦ by
              simp only [Finset.mem_coe, N_C, Finset.mem_inter, mem_neighborFinset] at hz
              refine ⟨hu_eq ▸ hz.1, ?_⟩
              simp only [target, hw𝒜_br, hcw, ↓reduceIte, Finset.mem_coe, N_C]
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v z).mpr hz.1, hz.2⟩
            exact (hCdeg v hvC).2.2.trans
              (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
          omega
        · have hncw : ¬ T.Adj c w := hno_cw hpc
          have hwc : w ≠ c := fun h ↦ hw₀ (hS₀_lo (by rw [h]; exact Set.mem_insert c _))
          have hp_not_S₀ : p ∉ S₀ := fun hp₀ ↦ by
            rcases Set.mem_insert_iff.mp (hS₀_hi hp₀) with hpc' | hpU
            · exact hpc hpc'
            · obtain ⟨y, hy𝒜ℬ, hpy⟩ := Set.mem_iUnion₂.mp hpU
              rcases hy𝒜ℬ with hy𝒜 | hyℬ
              · exact hw𝒜_br (Set.mem_iUnion₂.mpr ⟨y, hy𝒜,
                  mem_bridgeReachSet_of_mem_adj_ne hT.isTree (h𝒜 hy𝒜).1 hpy hpw hwc⟩)
              · exact hw₀ (hℬ_closed y hyℬ
                  (mem_bridgeReachSet_of_mem_adj_ne hT.isTree (hℬ hyℬ).1 hpy hpw hwc))
          have hp_not_br : p ∉ T_𝒜_br := fun hp_br ↦ by
            obtain ⟨y, hy𝒜, hpy⟩ := Set.mem_iUnion₂.mp hp_br
            exact hw𝒜_br (Set.mem_iUnion₂.mpr ⟨y, hy𝒜,
              mem_bridgeReachSet_of_mem_adj_ne hT.isTree (h𝒜 hy𝒜).1 hpy hpw hwc⟩)
          have huC : u ∈ C := by
            have hu_mem := hu_not hp_not_S₀
            dsimp only [target] at hu_mem
            simp only [hp_not_br, ↓reduceIte] at hu_mem
            by_cases hcp : T.Adj c p
            · simp only [hcp, ↓reduceIte, Finset.mem_coe, N_C] at hu_mem
              exact (Finset.mem_inter.mp hu_mem).2
            · simp only [hcp, ↓reduceIte, Finset.mem_coe, C_other] at hu_mem
              exact (Finset.mem_erase.mp hu_mem).2
          have hRHS : t₂ - 2 * t₁ - 1 ≤ (G.neighborSet u ∩ target w).ncard := by
            have hsub : ((G.neighborFinset u ∩ C).erase v : Finset (Fin n)) ⊆
                (G.neighborSet u ∩ target w).toFinset := by
              intro z hz
              simp only [Finset.mem_erase, Finset.mem_inter, mem_neighborFinset] at hz
              simp only [Set.mem_toFinset, Set.mem_inter_iff, mem_neighborSet, target, hw𝒜_br,
                hncw, ↓reduceIte, Finset.mem_coe, C_other, Finset.mem_erase]
              exact ⟨hz.2.1, hz.1, hz.2.2⟩
            rw [Set.ncard_eq_toFinset_card']
            have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset u ∩ C) (a := v)
            have h2 := (hCdeg u huC).2.2
            have h3 := Finset.card_le_card hsub
            omega
          omega)
  let φ_rem : (T.induce (L_remᶜ : Set W)).Copy G := copyCastMain hL_rem_compl.symm φ
  have hall := (exists_extend_tree_copy_of_hall hBip Set.sdiff_subset φ_rem).mpr
  refine ⟨(hall ?_).choose⟩
  rintro ⟨L', hL'sub, ⟨ℓ₀, hℓ₀⟩, hlt⟩
  let U : Set (Fin n) :=
    {z : Fin n | ∃ p : (L_remᶜ : Set W), (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ G.Adj (φ_rem p) z}
  change U.ncard < L'.ncard + ((φ_rem : (L_remᶜ : Set W) → Fin n) ⁻¹' U).ncard at hlt
  have hGc_max : Gᶜ.maxDegree < t₂ := hmax
  have hv_Gdeg : t₂ + 1 ≤ G.degree v := by
    have hsum_deg := degree_add_compl_eq_pred G v
    have hGc_v : Gᶜ.degree v < t₂ := lt_of_le_of_lt (Gᶜ.degree_le_maxDegree v) hGc_max
    have hn_ge : 2 * t₂ + 1 ≤ n := by
      have hsq : (1 : ℝ) ≤ Real.sqrt (t₁ : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast ht₁)
      have hmax_ge : (1 : ℝ) ≤
          max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) :=
        le_max_of_le_right (by linarith)
      exact_mod_cast (show 2 * (t₂ : ℝ) + 1 ≤ (n : ℝ) by linarith)
    omega
  by_cases h_c : ∃ ℓ ∈ L', T.Adj ℓ c
  · have hφc : φ_rem ⟨c, fun h ↦ hc_not_L h.1⟩ = v := by
      dsimp [φ_rem]; rw [copyCastMain_apply]
      exact (hφ_ext ⟨c, hS₀_lo (Set.mem_insert c _)⟩).trans hφ₀_c
    let A_non : Set (L_remᶜ : Set W) :=
      {x : (L_remᶜ : Set W) | x.1 ∈ S₀ \ insert c (𝒜 ∪ ℬ)}
    have hAnon_eq : Subtype.val '' A_non = S₀ \ insert c (𝒜 ∪ ℬ) := Set.ext fun w ↦
      ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx, fun hw ↦ ⟨⟨w, hL_rem_compl.symm ▸ Set.mem_union_left _ hw.1⟩,
        hw, rfl⟩⟩
    have hAnon_ncard : t₁ - 1 ≤ A_non.ncard := by
      rw [← Set.ncard_image_of_injective A_non Subtype.val_injective, hAnon_eq]
      exact hAnon_card
    have hAnon_not_nbr : ∀ x ∈ A_non, φ_rem x ∉ G.neighborSet v := by
      intro x hx
      dsimp [φ_rem]; rw [copyCastMain_apply, hφ_ext ⟨x.1, hx.1⟩]
      have hmem := hφ₀_non ⟨x.1, hx.1⟩ hx.2
      exact fun hG ↦ (Finset.mem_sdiff.mp hmem).2 ((G.mem_neighborFinset v _).mpr hG)
    let A_in : Set (L_remᶜ : Set W) := A_non ∩ ((φ_rem : (L_remᶜ : Set W) → Fin n) ⁻¹' U)
    let A_out : Set (L_remᶜ : Set W) := A_non \ ((φ_rem : (L_remᶜ : Set W) → Fin n) ⁻¹' U)
    have hA_split : A_in.ncard + A_out.ncard = A_non.ncard := by
      dsimp only [A_in, A_out]; rw [add_comm, ← Set.sdiff_self_inter]
      exact Set.ncard_sdiff_add_ncard_of_subset Set.inter_subset_left (Set.toFinite A_non)
    have hU_ge : t₂ + 1 + A_in.ncard ≤ U.ncard := by
      have hdisj_U : Disjoint (G.neighborSet v)
          ((φ_rem : (L_remᶜ : Set W) → Fin n) '' A_in) :=
        Set.disjoint_left.mpr fun z hz1 ⟨x, hx, hxz⟩ ↦ hAnon_not_nbr x hx.1 (hxz ▸ hz1)
      have hunion_U : G.neighborSet v ∪ ((φ_rem : (L_remᶜ : Set W) → Fin n) '' A_in) ⊆ U := by
        rintro z (hz1 | ⟨x, hx, rfl⟩)
        · obtain ⟨ℓ, hℓL', hℓc⟩ := h_c
          exact ⟨⟨c, fun h ↦ hc_not_L h.1⟩, ⟨ℓ, hℓL', hℓc⟩, hφc.symm ▸ hz1⟩
        · exact hx.2
      have hle := Set.ncard_le_ncard hunion_U (Set.toFinite U)
      have hφ_rem_inj : Function.Injective (φ_rem : (L_remᶜ : Set W) → Fin n) := φ_rem.injective
      rw [Set.ncard_union_eq hdisj_U (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective A_in hφ_rem_inj, G.ncard_neighborSet] at hle
      omega
    have hpre_le : ((φ_rem : (L_remᶜ : Set W) → Fin n) ⁻¹' U).ncard + A_out.ncard ≤
        (L_remᶜ : Set W).ncard := by
      have hdisj_p : Disjoint ((φ_rem : (L_remᶜ : Set W) → Fin n) ⁻¹' U) A_out :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1
      have hle := Set.ncard_le_ncard
        (Set.subset_univ (((φ_rem : (L_remᶜ : Set W) → Fin n) ⁻¹' U) ∪ A_out)) (Set.toFinite _)
      rw [Set.ncard_union_eq hdisj_p (Set.toFinite _) (Set.toFinite _),
        Set.ncard_univ, Nat.card_coe_set_eq] at hle
      exact hle
    have hL'_sum : L'.ncard + (L_remᶜ : Set W).ncard ≤ t₁ + t₂ := by
      have h1 : L'.ncard ≤ L_rem.ncard := Set.ncard_le_ncard hL'sub (Set.toFinite L_rem)
      have h2 := Set.ncard_add_ncard_compl L_rem
      rw [hT.card_eq] at h2; omega
    omega
  · push Not at h_c
    have hℓ₀L₂ : ℓ₀ ∈ L₂ := (hL'sub hℓ₀).1
    let p₀ : (L_remᶜ : Set W) := ⟨leafParent T ℓ₀, fun hp ↦
      Set.disjoint_left.mp hBip.disjoint (leafParent_mem_part₁ hBip hℓ₀L₂.1 hℓ₀L₂.2) hp.1.2⟩
    have hℓ₀p₀ : T.Adj ℓ₀ p₀.1 := adj_leafParent_of_isLeaf hℓ₀L₂.1
    have hp₀c : p₀.1 ≠ c := fun h ↦ h_c ℓ₀ hℓ₀ (h ▸ hℓ₀p₀)
    have hU_ge : t₂ - 2 * t₁ - 1 ≤ U.ncard := by
      have hsub : ((G.neighborFinset (φ_rem p₀)).erase v : Finset (Fin n)) ⊆ U.toFinset := by
        intro z hz; simp only [Finset.mem_erase, mem_neighborFinset] at hz
        exact Set.mem_toFinset.mpr ⟨p₀, ⟨ℓ₀, hℓ₀, hℓ₀p₀⟩, hz.2⟩
      have hdeg_p₀ : t₂ - 2 * t₁ ≤ G.degree (φ_rem p₀) := by
        have h_rem_eq : φ_rem p₀ = φ ⟨p₀.1, hL_rem_compl ▸ p₀.2⟩ := by
          dsimp [φ_rem]; rw [copyCastMain_apply]
        rw [h_rem_eq]
        by_cases hp₀S₀ : p₀.1 ∈ S₀
        · rw [show (⟨p₀.1, hL_rem_compl ▸ p₀.2⟩ : S₁) = ⟨p₀.1, Set.mem_union_left _ hp₀S₀⟩ from rfl,
            hφ_ext ⟨p₀.1, hp₀S₀⟩]
          have hp₀_not_in : p₀.1 ∉ insert c (𝒜 ∪ ℬ) := by
            rintro (heq | hp𝒜 | hpℬ)
            · exact hp₀c heq
            · exact Set.disjoint_left.mp hBip.disjoint
                (leafParent_mem_part₁ hBip hℓ₀L₂.1 hℓ₀L₂.2)
                (hBip.mem_of_mem_adj hc_I₁ (h𝒜 hp𝒜).1)
            · exact Set.disjoint_left.mp hBip.disjoint
                (leafParent_mem_part₁ hBip hℓ₀L₂.1 hℓ₀L₂.2)
                (hBip.mem_of_mem_adj hc_I₁ (hℬ hpℬ).1)
          have huD := (Finset.mem_sdiff.mp (hφ₀_non ⟨p₀.1, hp₀S₀⟩ hp₀_not_in)).1
          have h1 := (hDdeg (φ₀ ⟨p₀.1, hp₀S₀⟩) huD).2.2
          have hle := Finset.card_le_card (Finset.inter_subset_left
            (s₁ := G.neighborFinset (φ₀ ⟨p₀.1, hp₀S₀⟩)) (s₂ := D))
          rw [G.card_neighborFinset_eq_degree] at hle; omega
        · let q₀ : S₁ := ⟨p₀.1, hL_rem_compl ▸ p₀.2⟩
          have hpt := hφ_t q₀ hp₀S₀
          change φ q₀ ∈ target p₀.1 at hpt
          dsimp only [target] at hpt
          by_cases hp𝒜 : p₀.1 ∈ T_𝒜_br
          · simp only [hp𝒜, ↓reduceIte] at hpt
            have huD : φ q₀ ∈ D := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hpt)).1
            have h1 := (hDdeg (φ q₀) huD).2.2
            have hle := Finset.card_le_card (Finset.inter_subset_left
              (s₁ := G.neighborFinset (φ q₀)) (s₂ := D))
            rw [G.card_neighborFinset_eq_degree] at hle
            change t₂ - 2 * t₁ ≤ G.degree (φ q₀); omega
          · simp only [hp𝒜, ↓reduceIte] at hpt
            have huC : φ q₀ ∈ C := by
              by_cases hcp : T.Adj c p₀.1
              · simp only [hcp, ↓reduceIte, Finset.mem_coe, N_C] at hpt
                exact (Finset.mem_inter.mp hpt).2
              · simp only [hcp, ↓reduceIte, Finset.mem_coe, C_other] at hpt
                exact (Finset.mem_erase.mp hpt).2
            have h1 := (hCdeg (φ q₀) huC).2.2
            have hle := Finset.card_le_card (Finset.inter_subset_left
              (s₁ := G.neighborFinset (φ q₀)) (s₂ := C))
            rw [G.card_neighborFinset_eq_degree] at hle
            change t₂ - 2 * t₁ ≤ G.degree (φ q₀); omega
      have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset (φ_rem p₀)) (a := v)
      rw [G.card_neighborFinset_eq_degree] at h1
      rw [Set.ncard_eq_toFinset_card']
      have h2 := Finset.card_le_card hsub
      exact (Nat.sub_le_sub_right hdeg_p₀ 1).trans (h1.trans h2)
    exact non_center_leaf_hall_contra h500 hc₂ hc_center hL'sub Set.sdiff_subset h_c
      (le_refl 5) hU_ge ((ncard_preimage_le_ncard_set φ_rem U).trans (hL_rem_compl ▸ hS₁_card)) hlt

lemma isTree_insert_union_bridgeReachSet {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (c : W) {𝒜 ℬ : Set W}
    (h𝒜 : 𝒜 ⊆ T.neighborSet c) (hℬ : ℬ ⊆ T.neighborSet c) :
    (T.induce (insert c (𝒜 ∪ ⋃ y ∈ ℬ, T.bridgeReachSet y c))).IsTree := by
  refine ⟨⟨fun ⟨x, hx⟩ ⟨z, hz⟩ ↦ ?_⟩, hT.isAcyclic.induce _⟩
  have hrc : ∀ u (hu : u ∈ insert c (𝒜 ∪ ⋃ y ∈ ℬ, T.bridgeReachSet y c)),
      (T.induce _).Reachable ⟨c, Set.mem_insert c _⟩ ⟨u, hu⟩ := by
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu𝒜 | huℬ
    · exact Reachable.refl _
    · exact Adj.reachable (h𝒜 hu𝒜)
    · simp only [Set.mem_iUnion, exists_prop] at huℬ
      obtain ⟨y, hyℬ, huy⟩ := huℬ
      have hsub : T.bridgeReachSet y c ⊆ insert c (𝒜 ∪ ⋃ y' ∈ ℬ, T.bridgeReachSet y' c) :=
        fun w hw ↦ Set.mem_insert_of_mem c (Or.inr (Set.mem_biUnion hyℬ hw))
      have hreach_y := (hT.isTree_induce_bridgeReachSet y c).connected
        ⟨y, T.self_mem_bridgeReachSet y c⟩ ⟨u, huy⟩
      exact ((Adj.reachable (hℬ hyℬ) : (T.induce _).Reachable ⟨c, Set.mem_insert c _⟩
        ⟨y, hsub (T.self_mem_bridgeReachSet y c)⟩)).trans
        (hreach_y.map (⟨fun w ↦ ⟨w.1, hsub w.2⟩, fun h ↦ h⟩ :
          T.induce (T.bridgeReachSet y c) →g T.induce _))
  exact (hrc x hx).symm.trans (hrc z hz)

lemma ncard_sdiff_insert_union_bridgeReachSet {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) (c : W) {𝒜 ℬ : Set W} [Fintype ℬ]
    (h𝒜 : 𝒜 ⊆ T.neighborSet c) (hℬ : ℬ ⊆ T.neighborSet c) (hdisj : Disjoint 𝒜 ℬ) :
    ((insert c (𝒜 ∪ ⋃ y ∈ ℬ, T.bridgeReachSet y c)) \ insert c (𝒜 ∪ ℬ)).ncard =
      ∑ y ∈ ℬ.toFinset, ((T.bridgeReachSet y c).ncard - 1) := by
  classical
  let bFin : W → Finset W := fun y ↦ (Set.toFinite (T.bridgeReachSet y c \ {y})).toFinset
  have hdisj_b : Set.PairwiseDisjoint (ℬ.toFinset : Set W) bFin := by
    intro y₁ hy₁ y₂ hy₂ hne; dsimp only [Function.onFun, bFin]
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rw [Set.Finite.mem_toFinset] at hz1 hz2
    exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne_root hT
      (hℬ (Set.mem_toFinset.mp hy₁)) (hℬ (Set.mem_toFinset.mp hy₂)) hne) hz1.1 hz2.1
  have hunion_b : (ℬ.toFinset.biUnion bFin : Finset W) =
      (Set.toFinite ((insert c (𝒜 ∪ ⋃ y ∈ ℬ, T.bridgeReachSet y c)) \
        insert c (𝒜 ∪ ℬ))).toFinset := by
    ext w
    simp only [Finset.mem_biUnion, Set.mem_toFinset, Set.Finite.mem_toFinset, Set.mem_sdiff,
      Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion, exists_prop, bFin]
    refine ⟨fun ⟨y, hyℬ, hwB, hw_ne⟩ ↦ ⟨Or.inr (Or.inr ⟨y, hyℬ, hwB⟩), ?_⟩, fun ⟨h1, hnot⟩ ↦ ?_⟩
    · rintro (rfl | hw𝒜 | hwℬ)
      · exact (hT.isBridge_of_adj (hℬ hyℬ)).notMem_bridgeReachSet_swap hwB
      · exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne_root hT (hℬ hyℬ) (h𝒜 hw𝒜)
          (fun h ↦ Set.disjoint_left.mp hdisj (h ▸ hw𝒜) hyℬ)) hwB (T.self_mem_bridgeReachSet w c)
      · by_cases hyw : y = w
        · exact hw_ne hyw.symm
        · exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne_root hT (hℬ hyℬ) (hℬ hwℬ) hyw)
            hwB (T.self_mem_bridgeReachSet w c)
    · rcases h1 with rfl | hw𝒜 | ⟨y, hyℬ, hwB⟩
      · exact False.elim (hnot (Or.inl rfl))
      · exact False.elim (hnot (Or.inr (Or.inl hw𝒜)))
      · exact ⟨y, hyℬ, hwB, fun hwy ↦ hnot (Or.inr (Or.inr (hwy ▸ hyℬ)))⟩
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← hunion_b, Finset.card_biUnion hdisj_b]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  dsimp only [bFin]
  rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), bridgeReachSet_sdiff_singleton_ncard]

/-- Partial embedding state for the centered branch-embedding loop, embedding `{c} ∪ 𝒜` together
with full components `T.bridgeReachSet y c` for `y ∈ ℬ`. -/
structure CenterBranchState {W : Type*} (T : SimpleGraph W) (c : W) (𝒜 : Set W)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C D : Finset (Fin n)) (v : Fin n) where
  /-- Currently embedded neighbor roots `ℬ ⊆ nonSingletonRoots T c` disjoint from `𝒜`. -/
  ℬ : Set W
  /-- Embedded vertex subset `{c} ∪ 𝒜 ∪ ⋃ y ∈ ℬ, T.bridgeReachSet y c`. -/
  S_ℬ : Set W
  /-- Graph embedding of `T.induce S_ℬ` into `G`. -/
  φ_ℬ : (T.induce S_ℬ).Copy G
  hℬ_roots : ℬ ⊆ nonSingletonRoots T c
  hdisj𝒜ℬ : Disjoint 𝒜 ℬ
  hSℬ_eq : S_ℬ = insert c (𝒜 ∪ ⋃ y ∈ ℬ, T.bridgeReachSet y c)
  hφ_c : φ_ℬ ⟨c, hSℬ_eq ▸ Set.mem_insert c _⟩ = v
  hφ_𝒜 : ∀ y (hy : y ∈ 𝒜),
    φ_ℬ ⟨y, hSℬ_eq ▸ Set.mem_insert_of_mem c (Or.inl hy)⟩ ∈ G.neighborFinset v ∩ D
  hφ_ℬ : ∀ y (hy : y ∈ ℬ),
    φ_ℬ ⟨y, hSℬ_eq ▸ Set.mem_insert_of_mem c
      (Or.inr (Set.mem_biUnion hy (T.self_mem_bridgeReachSet y c)))⟩ ∈ G.neighborFinset v ∩ C
  hφ_non : ∀ z : S_ℬ, z.1 ∉ insert c (𝒜 ∪ ℬ) →
    φ_ℬ z ∈ D \ (G.neighborFinset v ∩ D)

lemma extend_with_T𝒜_and_finish {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (hn_lo : 2 * (t₂ : ℝ) +
      max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) ≤ (n : ℝ))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmax : ∀ [DecidableRel Gᶜ.Adj], Gᶜ.maxDegree < t₂)
    {C D : Finset (Fin n)} (hpart : IsApproxExtremalPartition G t₁ C D) (hCD_le : C.card ≤ D.card)
    {v : Fin n} (hvC : v ∈ C) {𝒜 : Set W} (h𝒜 : 𝒜 ⊆ nonSingletonRoots T c)
    (st : CenterBranchState T c 𝒜 G C D v)
    {S₀ : Set W} (hSℬ_sub : st.S_ℬ ⊆ S₀)
    (hS₀_hi : S₀ ⊆ st.S_ℬ ∪ (insert c (⋃ y ∈ 𝒜, T.bridgeReachSet y c)))
    (hS₀_tree : (T.induce S₀).IsTree) (hS₀_card : S₀.ncard ≤ 3 * t₁)
    (hAnon_card : t₁ - 1 ≤ (S₀ \ insert c (𝒜 ∪ st.ℬ)).ncard)
    (hUD_minDeg : ∀ u ∈ D,
      t₂ - 3 * t₁ ≤ (G.neighborFinset u ∩ (D \ (G.neighborFinset v ∩ D))).card) :
    T ⊑ G := by
  classical
  have := Fintype.ofFinite W
  let N_D : Finset (Fin n) := G.neighborFinset v ∩ D
  let T_𝒜 : Set W := insert c (⋃ y ∈ 𝒜, T.bridgeReachSet y c)
  have hSℬ_tree : (T.induce st.S_ℬ).IsTree := st.hSℬ_eq ▸ isTree_insert_union_bridgeReachSet
    hT.isTree c (fun y hy ↦ (h𝒜 hy).1) (fun y hy ↦ (st.hℬ_roots hy).1)
  have hmem_Sℬ : ∀ w, w ∈ insert c (𝒜 ∪ ⋃ y ∈ st.ℬ, T.bridgeReachSet y c) → w ∈ st.S_ℬ :=
    fun _ hw ↦ st.hSℬ_eq ▸ hw
  have hS₀_lo : insert c (𝒜 ∪ st.ℬ) ⊆ S₀ := by
    refine Set.Subset.trans ?_ hSℬ_sub
    rintro w hw
    rcases Set.mem_insert_iff.mp hw with hwc | hw𝒜 | hwℬ
    · exact hmem_Sℬ _ (by rw [hwc]; exact Set.mem_insert c _)
    · exact hmem_Sℬ _ (Set.mem_insert_of_mem c (Or.inl hw𝒜))
    · exact hmem_Sℬ _ (Set.mem_insert_of_mem c
        (Or.inr (Set.mem_biUnion hwℬ (T.self_mem_bridgeReachSet w c))))
  obtain ⟨φ₀, hφ₀_ext, hφ₀_t⟩ := exists_extend_forest_copy_greedy hT.isTree
    hSℬ_tree hS₀_tree hSℬ_sub st.φ_ℬ (fun _ ↦ ((D \ N_D : Finset (Fin n)) : Set (Fin n)))
    (fun w ⟨hwS₀, hw_not_Sℬ⟩ p hpS₀ hpw u hu₀ hu_not ↦ by
      have hwT : w ∈ T_𝒜 := (hS₀_hi hwS₀).resolve_left hw_not_Sℬ
      have hpT : p ∈ T_𝒜 := by
        rcases hS₀_hi hpS₀ with hpSℬ | hpT
        · have hpSℬ' : p ∈ insert c (𝒜 ∪ ⋃ y ∈ st.ℬ, T.bridgeReachSet y c) := st.hSℬ_eq ▸ hpSℬ
          rcases Set.mem_insert_iff.mp hpSℬ' with hpc | hp𝒜 | hpℬ
          · exact hpc ▸ Set.mem_insert c _
          · exact Set.mem_insert_of_mem c (Set.mem_biUnion hp𝒜 (T.self_mem_bridgeReachSet p c))
          · simp only [Set.mem_iUnion, exists_prop] at hpℬ
            obtain ⟨y₂, hy₂ℬ, hpy₂⟩ := hpℬ
            rcases Set.mem_insert_iff.mp hwT with hwc | hwU
            · exact False.elim (hw_not_Sℬ (hmem_Sℬ _ (by rw [hwc]; exact Set.mem_insert c _)))
            · simp only [Set.mem_iUnion, exists_prop] at hwU
              obtain ⟨y₁, hy₁𝒜, hwy₁⟩ := hwU
              have hp_in_y₁ : p ∈ T.bridgeReachSet y₁ c := by
                rw [mem_bridgeReachSet] at hwy₁ ⊢
                refine hwy₁.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hpw.symm, fun heq ↦ ?_⟩))
                rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨hwy, _⟩ | ⟨hwc', _⟩
                · exact hw_not_Sℬ (hmem_Sℬ _ (Set.mem_insert_of_mem c (Or.inl (hwy ▸ hy₁𝒜))))
                · exact hw_not_Sℬ (hmem_Sℬ _ (by rw [hwc']; exact Set.mem_insert c _))
              exact False.elim (Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne_root hT.isTree
                (h𝒜 hy₁𝒜).1 (st.hℬ_roots hy₂ℬ).1 fun h ↦
                  Set.disjoint_left.mp st.hdisj𝒜ℬ hy₁𝒜 (h ▸ hy₂ℬ)) hp_in_y₁ hpy₂)
        · exact hpT
      have huD : u ∈ D := by
        by_cases hpSℬ : p ∈ st.S_ℬ
        · have hu_eq := hu₀ hpSℬ
          by_cases hp_in : p ∈ insert c (𝒜 ∪ st.ℬ)
          · rcases Set.mem_insert_iff.mp hp_in with hpc | hp𝒜 | hpℬ
            · rcases Set.mem_insert_iff.mp hwT with hwc | hwU
              · subst hpc; subst hwc; exact False.elim (T.loopless.irrefl _ hpw)
              · simp only [Set.mem_iUnion, exists_prop] at hwU
                obtain ⟨y, hy𝒜, hwy⟩ := hwU
                have hwy_eq : w = y := by
                  by_contra hne
                  exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne_root hT.isTree
                    (hpc ▸ hpw) (h𝒜 hy𝒜).1 hne) (T.self_mem_bridgeReachSet w c) hwy
                exact False.elim (hw_not_Sℬ (hmem_Sℬ _ (Set.mem_insert_of_mem c
                  (Or.inl (hwy_eq ▸ hy𝒜)))))
            · have hND := st.hφ_𝒜 p hp𝒜; rw [hu_eq]
              exact (Finset.mem_inter.mp hND).2
            · exact False.elim (Set.disjoint_left.mp st.hdisj𝒜ℬ (by
                rcases Set.mem_insert_iff.mp hpT with hpc | hpU
                · exact False.elim ((st.hℬ_roots hpℬ).1.ne hpc.symm)
                · simp only [Set.mem_iUnion, exists_prop] at hpU
                  obtain ⟨y, hy𝒜, hpy⟩ := hpU
                  have hpy_eq : p = y := by
                    by_contra hne
                    exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne_root hT.isTree
                      (st.hℬ_roots hpℬ).1 (h𝒜 hy𝒜).1 hne) (T.self_mem_bridgeReachSet p c) hpy
                  exact hpy_eq ▸ hy𝒜) hpℬ)
          · have hmem := st.hφ_non ⟨p, hpSℬ⟩ hp_in; rw [hu_eq]
            exact (Finset.mem_sdiff.mp hmem).1
        · exact (Finset.mem_sdiff.mp (hu_not hpSℬ)).1
      have hLHS := greedy_const_target_lhs_lt hSℬ_sub st.φ_ℬ
        (fun _ ↦ ((D \ N_D : Finset (Fin n)) : Set (Fin n)))
        ((D \ N_D : Finset (Fin n)) : Set (Fin n)) (fun _ _ ↦ rfl)
        (show w ∈ S₀ \ st.S_ℬ from ⟨hwS₀, hw_not_Sℬ⟩)
      have hRHS : t₂ - 3 * t₁ ≤
          (G.neighborSet u ∩ ((D \ N_D : Finset (Fin n)) : Set (Fin n))).ncard := by
        have hsub_u : ((G.neighborFinset u ∩ (D \ N_D) : Finset (Fin n)) : Set (Fin n)) ⊆
            G.neighborSet u ∩ ((D \ N_D : Finset (Fin n)) : Set (Fin n)) := fun z hz ↦ by
          simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hz ⊢; exact hz
        exact (hUD_minDeg u huD).trans
          (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub_u (Set.toFinite _))
      omega)
  have hS₀_hi' : S₀ ⊆ insert c (⋃ y ∈ 𝒜 ∪ st.ℬ, T.bridgeReachSet y c) := by
    intro x hx
    rcases hS₀_hi hx with hxSℬ | hxT
    · rcases Set.mem_insert_iff.mp (st.hSℬ_eq ▸ hxSℬ) with hxc | hx𝒜 | hxℬ
      · rw [hxc]; exact Set.mem_insert c _
      · exact Set.mem_insert_of_mem c
          (Set.mem_biUnion (Or.inl hx𝒜) (T.self_mem_bridgeReachSet x c))
      · obtain ⟨y, hyℬ, hxy⟩ := Set.mem_iUnion₂.mp hxℬ
        exact Set.mem_insert_of_mem c (Set.mem_biUnion (Or.inr hyℬ) hxy)
    · rcases Set.mem_insert_iff.mp hxT with hxc | hxU
      · rw [hxc]; exact Set.mem_insert c _
      · obtain ⟨y, hy𝒜, hxy⟩ := Set.mem_iUnion₂.mp hxU
        exact Set.mem_insert_of_mem c (Set.mem_biUnion (Or.inl hy𝒜) hxy)
  have hℬ_closed' : ∀ y ∈ st.ℬ, T.bridgeReachSet y c ⊆ S₀ := fun y hy w hw ↦
    hSℬ_sub (hmem_Sℬ _ (Set.mem_insert_of_mem c (Or.inr (Set.mem_biUnion hy hw))))
  have hD_sdiff : ∀ u, u ∈ D \ N_D → u ∈ D \ G.neighborFinset v := fun u hu ↦
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1,
      fun hG ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mpr ⟨hG, (Finset.mem_sdiff.mp hu).1⟩)⟩
  refine exists_copy_of_center_with_non_neighbors hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center
    hn_lo G hmax hpart hCD_le hvC h𝒜 st.hℬ_roots hS₀_lo hS₀_hi' hℬ_closed' hS₀_tree hS₀_card
    hAnon_card φ₀
    (by rw [hφ₀_ext ⟨c, st.hSℬ_eq ▸ Set.mem_insert c _⟩]; exact st.hφ_c)
    (fun y hy ↦ by
      rw [hφ₀_ext ⟨y, st.hSℬ_eq ▸ Set.mem_insert_of_mem c (Or.inl hy)⟩]; exact st.hφ_𝒜 y hy)
    (fun y hy ↦ by
      have hyS : y ∈ st.S_ℬ := st.hSℬ_eq ▸ Set.mem_insert_of_mem c
        (Or.inr (Set.mem_biUnion hy (T.self_mem_bridgeReachSet y c)))
      rw [hφ₀_ext ⟨y, hyS⟩]; exact st.hφ_ℬ y hy)
    (fun z hz ↦ by
      by_cases hzSℬ : z.1 ∈ st.S_ℬ
      · rw [hφ₀_ext ⟨z.1, hzSℬ⟩]; exact hD_sdiff _ (st.hφ_non ⟨z.1, hzSℬ⟩ hz)
      · exact hD_sdiff _ (hφ₀_t z hzSℬ))

end CaseCenter

end Papers.arxiv_2606_11410
