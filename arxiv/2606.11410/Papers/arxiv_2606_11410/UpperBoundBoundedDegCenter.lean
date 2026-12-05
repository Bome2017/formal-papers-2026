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

public import Papers.arxiv_2606_11410.UpperBoundBoundedDegAux

/-!
# Upper Bound for Bounded-Degree Unbalanced Trees: Centered Case (Proposition 3.2, Case 1)

Formalization of Case 1 (`lines 538–549`) of `Proposition \ref{mainlem3}` in Shagnik Das,
Bruce Reed, and Jozef Skokan, *On Balance, To What Degree is Burr's Conjecture True?*
(`arXiv:2606.11410`).

## Main declarations

- `exists_monochromatic_copy_of_center_bounded_deg`:
  when `T` has a center `c ∈ I₁`, `Δ(T) ≤ t₂ - t₁`, and `n = 2 * t₂ - 1`, `T ⊑ G ∨ T ⊑ Gᶜ`.

## Source correspondence

- `RamseyUnbalancedTrees.tex`:
  - Proposition `\ref{mainlem3}`, Case 1 (`lines 538–549`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2606_11410

open SimpleGraph


section BoundedDegCenter

private def twoPart2Roots {W : Type*} (T : SimpleGraph W) (I₂ : Set W) (c : W) : Set W :=
  {y ∈ T.neighborSet c | 2 ≤ (T.bridgeReachSet y c ∩ I₂).ncard}

private lemma not_isLeaf_of_mem_isPath_ne {W : Type*} {T : SimpleGraph W}
    {a b z : W} {p : T.Walk a b} (hp : p.IsPath) (hz : z ∈ p.support)
    (hza : z ≠ a) (hzb : z ≠ b) : ¬ T.IsLeaf z := by
  induction p with
  | nil => exact absurd (List.mem_singleton.mp hz) hza
  | @cons a w b haw p' ih =>
    rcases List.mem_cons.mp hz with rfl | hzp'
    · exact absurd rfl hza
    · by_cases hzw : z = w
      · subst hzw
        cases p' with
        | nil => exact absurd rfl hzb
        | @cons _ u₂ _ hzu₂ p'' =>
          intro hleaf
          have hnd : (a :: z :: p''.support).Nodup := hp.support_nodup
          have hau₂ : a ≠ u₂ := fun h ↦
            (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem z (h ▸ p''.start_mem_support))
          exact hau₂ (hleaf.eq_of_adj haw.symm hzu₂)
      · exact ih hp.of_cons hzp' hzw hzb

private def walkInduce {W : Type*} {T : SimpleGraph W} {S : Set W}
    {a b : W} (w : T.Walk a b) (hw : ∀ z ∈ w.support, z ∈ S) :
    (T.induce S).Walk ⟨a, hw a w.start_mem_support⟩ ⟨b, hw b w.end_mem_support⟩ :=
  match a, b, w, hw with
  | _, _, .nil, _ => .nil
  | _, _, .cons (v := u) h w', hw =>
    Walk.cons (show (T.induce S).Adj ⟨_, hw _ (Walk.start_mem_support _)⟩
      ⟨u, hw u (List.mem_cons_of_mem _ w'.start_mem_support)⟩ from h)
      (walkInduce w' fun z hz ↦ hw z (List.mem_cons_of_mem _ hz))

private lemma exists_extend_clique_copy {W V : Type*} [Finite W] [Finite V]
    {T : SimpleGraph W} {G : SimpleGraph V} (hT : T.IsTree)
    {S₀ S₁ : Set W} (hS₀ : (T.induce S₀).IsTree) (hS₁ : (T.induce S₁).IsTree)
    (hsub : S₀ ⊆ S₁) (hS₀ne : S₀.Nonempty) (φ₀ : (T.induce S₀).Copy G)
    {U : Set V} (hφ₀ : ∀ x : S₀, φ₀ x ∈ U)
    (hU : ∀ u ∈ U, S₁.ncard - 1 ≤ (G.neighborSet u ∩ U).ncard) :
    ∃ ψ : (T.induce S₁).Copy G,
      (∀ x : S₀, ψ ⟨x.1, hsub x.2⟩ = φ₀ x) ∧ (∀ w : S₁, ψ w ∈ U) := by
  classical
  obtain ⟨S, hS0_eq, hSm_eq, _, hSk_step⟩ :=
    IsTree.exists_subtree_growth_chain hT hS₀ hS₁ hsub
  have hSk_sub : ∀ k ≤ S₁.ncard - S₀.ncard, S k ⊆ S₁ := fun k hk ↦ by
    induction hn : S₁.ncard - S₀.ncard - k generalizing k with
    | zero => rw [show k = S₁.ncard - S₀.ncard by omega, hSm_eq]
    | succ d ih => exact (hSk_step k (by omega)).1.trans (ih (k + 1) (by omega) (by omega))
  have hS0_sub : ∀ k ≤ S₁.ncard - S₀.ncard, S₀ ⊆ S k := fun k hk ↦ by
    induction k with
    | zero => rw [hS0_eq]
    | succ k ih => exact (ih (by omega)).trans (hSk_step k (by omega)).1
  have hchain : ∀ k (hk : k ≤ S₁.ncard - S₀.ncard), ∃ ψ : (T.induce (S k)).Copy G,
      (∀ x : S₀, ψ ⟨x.1, hS0_sub k hk x.2⟩ = φ₀ x) ∧ (∀ w : S k, ψ w ∈ U) := by
    intro k; induction k with
    | zero =>
      exact fun _ ↦ ⟨copyCastBD hS0_eq.symm φ₀, fun x ↦ by simp [copyCastBD_apply],
        fun w ↦ by rw [copyCastBD_apply]; exact hφ₀ ⟨w.1, hS0_eq ▸ w.2⟩⟩
    | succ k ih =>
      intro hk; have hklt : k < S₁.ncard - S₀.ncard := by omega
      obtain ⟨φ, hφ_ext, hφ_U⟩ := ih hklt.le
      obtain ⟨_, w, hw_not, hSk1_eq, p, ⟨hpS, hpw⟩, hp_uniq⟩ := hSk_step k hklt
      have hwS₁ : w ∈ S₁ := hSk_sub (k + 1) hk (hSk1_eq ▸ Set.mem_insert w (S k))
      let u : V := φ ⟨p, hpS⟩
      have huU : u ∈ U := hφ_U ⟨p, hpS⟩
      have hS₀_pos : 1 ≤ S₀.ncard := (Set.ncard_pos (Set.toFinite S₀)).mpr hS₀ne
      have hSk_le : (S k).ncard ≤ S₁.ncard - 1 := by
        have hsub_w : S k ⊆ S₁ \ {w} := fun z hz ↦
          ⟨hSk_sub k hklt.le hz, fun hzw ↦ hw_not (hzw ▸ hz)⟩
        have hsdiff := bdeg_ncard_sdiff_singleton hwS₁
        exact (Set.ncard_le_ncard hsub_w (Set.toFinite _)).trans (by omega)
      have hrng_card : (Set.range φ).ncard = (S k).ncard := by
        rw [← Set.image_univ, show ((φ : S k → V) '' Set.univ) = (φ.toHom '' Set.univ) from rfl,
          Set.ncard_image_of_injective Set.univ φ.injective, Set.ncard_univ, Nat.card_coe_set_eq]
      have hu_rng : u ∈ Set.range φ := ⟨⟨p, hpS⟩, rfl⟩
      have hinter_le : ((G.neighborSet u ∩ U) ∩ Set.range φ).ncard ≤ (S k).ncard - 1 := by
        have hsub_u : (G.neighborSet u ∩ U) ∩ Set.range φ ⊆ Set.range φ \ {u} :=
          fun z ⟨⟨huz, _⟩, hz⟩ ↦ ⟨hz, fun hzu ↦ G.loopless.irrefl u (hzu ▸ huz)⟩
        have hsdiff := bdeg_ncard_sdiff_singleton hu_rng
        exact (Set.ncard_le_ncard hsub_u (Set.toFinite _)).trans (by omega)
      have hnonempty : ((G.neighborSet u ∩ U) \ Set.range φ).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]
        have hsplit := Set.ncard_sdiff_add_ncard_of_subset
          (Set.inter_subset_left : (G.neighborSet u ∩ U) ∩ Set.range φ ⊆ G.neighborSet u ∩ U)
          (Set.toFinite _)
        rw [show (G.neighborSet u ∩ U) \ ((G.neighborSet u ∩ U) ∩ Set.range φ) =
          (G.neighborSet u ∩ U) \ Set.range φ from by ext; simp] at hsplit
        have hU_u := hU u huU
        omega
      obtain ⟨v, ⟨huv, hvU⟩, hv_rng⟩ := hnonempty
      obtain ⟨ψ, hψ_ext, hψ_w⟩ := Copy.exists_extend_insert hw_not hpS
        (fun q hq hqw ↦ hp_uniq q ⟨hq, hqw⟩) φ hv_rng huv
      refine ⟨copyCastBD hSk1_eq.symm ψ,
        fun x ↦ by rw [copyCastBD_apply, hψ_ext ⟨x.1, hS0_sub k hklt.le x.2⟩, hφ_ext x],
        fun x ↦ ?_⟩
      rw [copyCastBD_apply]
      rcases Set.mem_insert_iff.mp (show x.1 ∈ insert w (S k) from hSk1_eq ▸ x.2) with
        hxw | hxS
      · rw [show ∀ h1 : x.1 ∈ insert w (S k), ψ ⟨x.1, h1⟩ = v from fun _ ↦
          (congrArg ψ (Subtype.ext hxw)).trans hψ_w]
        exact hvU
      · rw [show ∀ h1 : x.1 ∈ insert w (S k), ψ ⟨x.1, h1⟩ = φ ⟨x.1, hxS⟩ from fun _ ↦
          hψ_ext ⟨x.1, hxS⟩]
        exact hφ_U ⟨x.1, hxS⟩
  obtain ⟨ψ, hψ_ext, hψ_U⟩ := hchain (S₁.ncard - S₀.ncard) le_rfl
  exact ⟨copyCastBD hSm_eq ψ, fun x ↦ by rw [copyCastBD_apply, hψ_ext x],
    fun w ↦ by rw [copyCastBD_apply]; exact hψ_U ⟨w.1, hSm_eq.symm ▸ w.2⟩⟩

/-- **Proposition 3.2, Case 1 (`lines 538–549`)**: when `T` is a `(t₁, t₂)`-tree (`1 ≤ t₁`,
`500 * t₁ ≤ t₂`) with a center `c ∈ I₁`, `Δ(T) ≤ t₂ - t₁`, `n = 2 * t₂ - 1`, `Gᶜ.maxDegree < t₂`,
and `(C, D)` is an approximate extremal partition for `G` with `C.card ≤ D.card`,
`T ⊑ G ∨ T ⊑ Gᶜ`. -/
theorem exists_monochromatic_copy_of_center_bounded_deg {W : Type*} [Fintype W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂)
    (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (hn : n = 2 * t₂ - 1)
    (hmaxT : ∀ [DecidableRel T.Adj], T.maxDegree ≤ t₂ - t₁)
    (G : SimpleGraph (Fin n)) (hmax : ∀ [DecidableRel Gᶜ.Adj], Gᶜ.maxDegree < t₂)
    {C D : Finset (Fin n)} (hpart : IsApproxExtremalPartition G t₁ C D) (hCD_le : C.card ≤ D.card) :
    T ⊑ G ∨ T ⊑ Gᶜ := by
  classical
  have hc_I₁ : c ∈ I₁ := hc_center.mem_part₁ hBip hcov
  obtain ⟨hsum, hD_ge, hC_ge, hCdeg, hDdeg⟩ := bdeg_part_degrees hpart hCD_le ht₁ h500 hn
  have hGc_max : Gᶜ.maxDegree < t₂ := hmax
  have hT_max : T.maxDegree ≤ t₂ - t₁ := hmaxT
  obtain ⟨v, hvC, hv_max⟩ := Finset.exists_max_image C
    (fun u ↦ (G.neighborFinset u ∩ D).card) (Finset.card_pos.mp (by omega : 0 < C.card))
  let d : ℕ := (G.neighborFinset v ∩ D).card
  have hd_le_t₁ : d ≤ t₁ := (hCdeg v hvC).2.1
  have hd_ge_one : 1 ≤ d := by
    have hsplit := bdeg_card_compl_inter_add G hpart.1 hvC
    have hGc_le : (Gᶜ.neighborFinset v ∩ D).card ≤ t₂ - 1 := by
      have h1 := Finset.card_le_card (Finset.inter_subset_left
        (s₁ := Gᶜ.neighborFinset v) (s₂ := D))
      rw [Gᶜ.card_neighborFinset_eq_degree] at h1
      have h2 : Gᶜ.degree v < t₂ := lt_of_le_of_lt (Gᶜ.degree_le_maxDegree v) hGc_max
      omega
    omega
  have hGC_minDeg : ∀ u ∈ C, t₂ - 1 - d ≤ (G.neighborFinset u ∩ C).card := by
    intro u hu
    have hG_deg : t₂ - 1 ≤ G.degree u := by
      have h1 := bdeg_degree_add_compl G u
      have h2 : Gᶜ.degree u < t₂ := lt_of_le_of_lt (Gᶜ.degree_le_maxDegree u) hGc_max
      omega
    have hsplit : (G.neighborFinset u ∩ C).card + (G.neighborFinset u ∩ D).card = G.degree u := by
      rw [← Finset.card_union_of_disjoint (hpart.1.mono Finset.inter_subset_right
        Finset.inter_subset_right), ← Finset.inter_union_distrib_left, hpart.2.1,
        Finset.inter_univ, G.card_neighborFinset_eq_degree]
    have hle : (G.neighborFinset u ∩ D).card ≤ d := hv_max u hu
    omega
  let 𝒞₂ : Set W := twoPart2Roots T I₂ c
  let L₂ := treeLeavesInPart₂ T I₂
  have hc_not_L : c ∉ L₂ := fun h ↦ Set.disjoint_left.mp hBip.disjoint hc_I₁ h.2
  by_cases h𝒞₂_le : 𝒞₂.ncard ≤ d
  · refine Or.inl ?_
    have hdeg_c_ge : d ≤ (T.neighborSet c).ncard := by
      have h1 : (t₂ : ℝ) / 4 < ((T.neighborSet c ∩ L₂).ncard : ℝ) := isTreeCenter_iff.mp hc_center
      have h2r : ((T.neighborSet c ∩ L₂).ncard : ℝ) ≤ ((T.neighborSet c).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
      have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
      have hd_r : (d : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast hd_le_t₁
      exact_mod_cast (show (d : ℝ) ≤ ((T.neighborSet c).ncard : ℝ) by linarith)
    have h𝒞₂_sub : 𝒞₂ ⊆ T.neighborSet c := fun _ hy ↦ hy.1
    obtain ⟨𝒜', h𝒜'_sub, h𝒜'_card⟩ := Set.exists_subset_card_eq
      (show d - 𝒞₂.ncard ≤ (T.neighborSet c \ 𝒞₂).ncard by
        have := Set.ncard_sdiff_add_ncard_of_subset h𝒞₂_sub (Set.toFinite (T.neighborSet c))
        omega)
    let 𝒜 : Set W := 𝒞₂ ∪ 𝒜'
    have h𝒜_sub : 𝒜 ⊆ T.neighborSet c := Set.union_subset h𝒞₂_sub (h𝒜'_sub.trans Set.sdiff_subset)
    have h𝒜_card : 𝒜.ncard = d := by
      have hdisj : Disjoint 𝒞₂ 𝒜' := Set.disjoint_left.mpr fun _ h1 h2 ↦ (h𝒜'_sub h2).2 h1
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), h𝒜'_card]; omega
    let ℬ : Set W := T.neighborSet c \ 𝒜
    have hℬ_card : ℬ.ncard + d = (T.neighborSet c).ncard := by
      rw [← h𝒜_card]
      exact Set.ncard_sdiff_add_ncard_of_subset h𝒜_sub (Set.toFinite (T.neighborSet c))
    have hdeg_c_le : (T.neighborSet c).ncard ≤ t₂ - t₁ := by
      have hcoe : (T.neighborFinset c : Set W) = T.neighborSet c := by
        ext x; simp
      rw [← hcoe, Set.ncard_coe_finset, T.card_neighborFinset_eq_degree c]
      exact (T.degree_le_maxDegree c).trans hT_max
    let S_C : Set W := ⋃ y ∈ ℬ, T.bridgeReachSet y c
    let S_D : Set W := ⋃ y ∈ 𝒜, T.bridgeReachSet y c
    have hc_not_SC : c ∉ S_C := fun hc ↦ by
      rcases Set.mem_iUnion₂.mp hc with ⟨y, hyℬ, hcy⟩
      exact (hT.isTree.isBridge_of_adj hyℬ.1).notMem_bridgeReachSet_swap hcy
    have hc_not_SD : c ∉ S_D := fun hc ↦ by
      rcases Set.mem_iUnion₂.mp hc with ⟨y, hy𝒜, hcy⟩
      exact (hT.isTree.isBridge_of_adj (h𝒜_sub hy𝒜)).notMem_bridgeReachSet_swap hcy
    have hdisj_CD : Disjoint S_C S_D := Set.disjoint_left.mpr fun z hzC hzD ↦ by
      rcases Set.mem_iUnion₂.mp hzC with ⟨y₁, hy₁ℬ, hzy₁⟩
      rcases Set.mem_iUnion₂.mp hzD with ⟨y₂, hy₂𝒜, hzy₂⟩
      exact Set.disjoint_left.mp (hT.isTree.pairwise_disjoint_bridgeReachSet_neighborSet c
        (i := ⟨y₁, hy₁ℬ.1⟩) (j := ⟨y₂, h𝒜_sub hy₂𝒜⟩)
        (fun h ↦ hy₁ℬ.2 (Subtype.mk.inj h ▸ hy₂𝒜))) hzy₁ hzy₂
    have hSC_card : S_C.ncard ≤ t₂ - 1 - d := by
      have hSC_I₂ : (S_C ∩ I₂).ncard = ℬ.ncard := by
        have himg : Subtype.val '' (Set.univ : Set ℬ) = S_C ∩ I₂ := by
          ext w; simp only [Set.image_univ, Set.mem_range, Subtype.exists, exists_prop,
            Set.mem_inter_iff, S_C, Set.mem_iUnion]
          refine ⟨fun ⟨y, hyℬ, hwy⟩ ↦ ⟨⟨y, hyℬ, hwy ▸ T.self_mem_bridgeReachSet y c⟩,
            hwy ▸ hBip.mem_of_mem_adj hc_I₁ hyℬ.1⟩, fun ⟨⟨y, hyℬ, hwy⟩, hwI₂⟩ ↦ ⟨y, hyℬ, ?_⟩⟩
          by_contra hne
          have hy_not : ¬ 2 ≤ (T.bridgeReachSet y c ∩ I₂).ncard :=
            fun h2 ↦ hyℬ.2 (Or.inl ⟨hyℬ.1, h2⟩)
          have hsub : ({y, w} : Set W) ⊆ T.bridgeReachSet y c ∩ I₂ := fun u hu ↦ by
            rcases hu with h1 | h1 <;> rw [h1]
            exacts [⟨T.self_mem_bridgeReachSet y c, hBip.mem_of_mem_adj hc_I₁ hyℬ.1⟩, ⟨hwy, hwI₂⟩]
          have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_pair hne] at h2; omega
        rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_univ,
          Nat.card_coe_set_eq]
      have hSC_I₁ : (S_C ∩ I₁).ncard ≤ t₁ - 1 := by
        have hsub : S_C ∩ I₁ ⊆ I₁ \ {c} := fun w ⟨hwSC, hwI₁⟩ ↦
          ⟨hwI₁, fun hwc ↦ hc_not_SC (hwc ▸ hwSC)⟩
        have hsdiff := bdeg_ncard_sdiff_singleton hc_I₁
        rw [hc₁] at hsdiff
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by omega)
      have hSC_split : (S_C ∩ I₁).ncard + (S_C ∩ I₂).ncard = S_C.ncard := by
        have hdisj : Disjoint (S_C ∩ I₁) (S_C ∩ I₂) :=
          hBip.disjoint.mono Set.inter_subset_right Set.inter_subset_right
        have hunion : (S_C ∩ I₁) ∪ (S_C ∩ I₂) = S_C := by
          ext w; simp only [Set.mem_union, Set.mem_inter_iff]
          refine ⟨fun h ↦ h.elim And.left And.left, fun hw ↦ ?_⟩
          rcases Set.eq_univ_iff_forall.mp hcov w with h1 | h2
          exacts [Or.inl ⟨hw, h1⟩, Or.inr ⟨hw, h2⟩]
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]
      omega
    have h𝒜_to_D : 𝒜.ncard ≤ (G.neighborFinset v ∩ D).card := by rw [h𝒜_card]
    have hℬ_to_C : ℬ.ncard ≤ (G.neighborFinset v ∩ C).card := by
      have := hGC_minDeg v hvC; omega
    obtain ⟨M_D, hMD_sub, hMD_card⟩ := Finset.exists_subset_card_eq h𝒜_to_D
    obtain ⟨M_C, hMC_sub, hMC_card⟩ := Finset.exists_subset_card_eq hℬ_to_C
    let e𝒜 : 𝒜 ≃ M_D := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq 𝒜)).trans
      (Fintype.equivFinOfCardEq ((Fintype.card_coe M_D).trans hMD_card)).symm
    let eℬ : ℬ ≃ M_C := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq ℬ)).trans
      (Fintype.equivFinOfCardEq ((Fintype.card_coe M_C).trans hMC_card)).symm
    let S_0_C : Set W := insert c ℬ
    let S_1_C : Set W := insert c S_C
    have hS0C_tree : (T.induce S_0_C).IsTree :=
      IsTree.isTree_induce_insert_subset_neighborSet hT.isTree c fun _ hy ↦ hy.1
    have hS1C_tree : (T.induce S_1_C).IsTree :=
      IsTree.isTree_induce_insert_biUnion_bridgeReachSet hT.isTree c fun _ hy ↦ hy.1
    have hS0C_sub : S_0_C ⊆ S_1_C := Set.insert_subset (Set.mem_insert c _)
      fun y hy ↦ Set.mem_insert_of_mem c (Set.mem_biUnion hy (T.self_mem_bridgeReachSet y c))
    let φ₀C_fun : S_0_C → Fin n := fun x ↦
      if hxc : x.1 = c then v
      else (eℬ ⟨x.1, (Set.mem_insert_iff.mp x.2).resolve_left hxc⟩).1
    have hφ₀C_inj : Function.Injective φ₀C_fun := fun x y heq ↦ by
      by_cases hxc : x.1 = c <;> by_cases hyc : y.1 = c
      · exact Subtype.ext (hxc.trans hyc.symm)
      · simp only [φ₀C_fun, hxc, hyc, ↓reduceDIte] at heq
        exact False.elim (G.notMem_neighborFinset_self v
          (heq ▸ (Finset.mem_inter.mp (hMC_sub (eℬ _).2)).1))
      · simp only [φ₀C_fun, hxc, hyc, ↓reduceDIte] at heq
        exact False.elim (G.notMem_neighborFinset_self v
          (heq.symm ▸ (Finset.mem_inter.mp (hMC_sub (eℬ _).2)).1))
      · simp only [φ₀C_fun, hxc, hyc, ↓reduceDIte] at heq
        exact Subtype.ext (congrArg (Subtype.val : ↥ℬ → W) (eℬ.injective (Subtype.ext heq)))
    have hφ₀C_adj : ∀ {x y : S_0_C}, (T.induce S_0_C).Adj x y →
        G.Adj (φ₀C_fun x) (φ₀C_fun y) := fun {x y} hxy ↦ by
      by_cases hxc : x.1 = c
      · have hyc : y.1 ≠ c := fun h ↦ by
          have h1 : T.Adj x.1 y.1 := hxy
          rw [hxc, h] at h1; exact T.loopless.irrefl c h1
        simp only [φ₀C_fun, hxc, hyc, ↓reduceDIte]
        exact (G.mem_neighborFinset v _).mp (Finset.mem_inter.mp (hMC_sub (eℬ _).2)).1
      · by_cases hyc : y.1 = c
        · simp only [φ₀C_fun, hxc, hyc, ↓reduceDIte]
          exact ((G.mem_neighborFinset v _).mp (Finset.mem_inter.mp (hMC_sub (eℬ _).2)).1).symm
        · have hxB := (Set.mem_insert_iff.mp x.2).resolve_left hxc
          have hyB := (Set.mem_insert_iff.mp y.2).resolve_left hyc
          exact False.elim (Set.disjoint_left.mp hBip.disjoint
            (hBip.symm.mem_of_mem_adj (hBip.mem_of_mem_adj hc_I₁ hyB.1) hxy.symm)
            (hBip.mem_of_mem_adj hc_I₁ hxB.1))
    let φ₀C : (T.induce S_0_C).Copy G := ⟨⟨φ₀C_fun, hφ₀C_adj⟩, hφ₀C_inj⟩
    obtain ⟨φ_C, hφC_ext, hφC_U⟩ := exists_extend_clique_copy hT.isTree hS0C_tree hS1C_tree
      hS0C_sub ⟨c, Set.mem_insert c _⟩ φ₀C (U := (C : Set (Fin n)))
      (fun x ↦ by
        by_cases hxc : x.1 = c
        · change φ₀C_fun x ∈ _; simp [φ₀C_fun, hxc, hvC]
        · change φ₀C_fun x ∈ _; simp only [φ₀C_fun, hxc, ↓reduceDIte]
          exact (Finset.mem_inter.mp (hMC_sub (eℬ _).2)).2)
      (fun u huC ↦ by
        have hS1C_card : S_1_C.ncard - 1 ≤ t₂ - 1 - d := by
          have h1 := Set.ncard_insert_of_notMem hc_not_SC (Set.toFinite S_C)
          dsimp only [S_1_C]; omega
        have hsub_u : ((G.neighborFinset u ∩ C : Finset (Fin n)) : Set (Fin n)) ⊆
            G.neighborSet u ∩ (C : Set (Fin n)) := fun z hz ↦ by
          simpa [mem_neighborFinset] using hz
        exact hS1C_card.trans ((hGC_minDeg u huC).trans
          (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub_u (Set.toFinite _))))
    have hφC_c : φ_C ⟨c, Set.mem_insert c _⟩ = v := by
      have h1 := hφC_ext ⟨c, Set.mem_insert c _⟩
      exact h1.trans (by change φ₀C_fun ⟨c, _⟩ = v; simp [φ₀C_fun])
    let L_rem : Set W := (L₂ ∩ S_D) \ 𝒜
    let S_full : Set W := (L_remᶜ : Set W)
    have hL_rem_sub : L_rem ⊆ L₂ := Set.sdiff_subset.trans Set.inter_subset_left
    have hS_full_tree : (T.induce S_full).IsTree :=
      IsTree.induce_compl_of_subset_leafSet hT.isTree
        (hL_rem_sub.trans (treeLeavesInPart₂_subset_leafSet T I₂)) ⟨c, fun h ↦ hc_not_L h.1.1⟩
    let S_0_D : Set W := insert c 𝒜
    let S_1_D : Set W := insert c (S_D \ L_rem)
    have hc_not_𝒜 : c ∉ 𝒜 := fun h ↦ T.loopless.irrefl c (h𝒜_sub h)
    have hS0D_tree : (T.induce S_0_D).IsTree :=
      IsTree.isTree_induce_insert_subset_neighborSet hT.isTree c h𝒜_sub
    have hS0D_sub : S_0_D ⊆ S_1_D := Set.insert_subset (Set.mem_insert c _)
      fun y hy ↦ Set.mem_insert_of_mem c
        ⟨Set.mem_biUnion hy (T.self_mem_bridgeReachSet y c), fun h ↦ h.2 hy⟩
    have hS1D_eq : S_1_D = insert c ((S_D \ L₂) ∪ 𝒜) := by
      ext w; simp only [S_1_D, L_rem, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_union,
        Set.mem_inter_iff]
      constructor
      · rintro (rfl | ⟨hwSD, hnot⟩)
        · exact Or.inl rfl
        · by_cases hw𝒜 : w ∈ 𝒜
          · exact Or.inr (Or.inr hw𝒜)
          · exact Or.inr (Or.inl ⟨hwSD, fun hwL ↦ hnot ⟨⟨hwL, hwSD⟩, hw𝒜⟩⟩)
      · rintro (rfl | ⟨hwSD, hwL⟩ | hw𝒜)
        · exact Or.inl rfl
        · exact Or.inr ⟨hwSD, fun h ↦ hwL h.1.1⟩
        · exact Or.inr ⟨Set.mem_biUnion hw𝒜 (T.self_mem_bridgeReachSet w c), fun h ↦ h.2 hw𝒜⟩
    have hS1D_tree : (T.induce S_1_D).IsTree := by
      refine ⟨⟨fun ⟨x, hx⟩ ⟨z, hz⟩ ↦ ?_⟩, hT.isTree.isAcyclic.induce _⟩
      have hrc : ∀ u (hu : u ∈ S_1_D),
          (T.induce S_1_D).Reachable ⟨c, Set.mem_insert c _⟩ ⟨u, hu⟩ := by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | ⟨huSD, huL⟩
        · exact Reachable.refl _
        · rcases Set.mem_iUnion₂.mp huSD with ⟨y, hy𝒜, huy⟩
          have hcy : (T.induce S_1_D).Adj ⟨c, Set.mem_insert c _⟩
              ⟨y, hS0D_sub (Set.mem_insert_of_mem c hy𝒜)⟩ := h𝒜_sub hy𝒜
          let qP := (hT.isTree.isTree_induce_bridgeReachSet y c).uniquePath
            ⟨y, T.self_mem_bridgeReachSet y c⟩ ⟨u, huy⟩
          let qT : T.Walk y u := qP.map (Embedding.induce (T.bridgeReachSet y c)).toHom
          have hqT_path : qT.IsPath :=
            ((hT.isTree.isTree_induce_bridgeReachSet y c).uniquePath_isPath
              ⟨y, T.self_mem_bridgeReachSet y c⟩ ⟨u, huy⟩).map Subtype.val_injective
          have hsupp_in : ∀ w ∈ qT.support, w ∈ S_1_D := fun w hw ↦ by
            by_cases hwu : w = u
            · exact hwu ▸ hu
            · by_cases hwy : w = y
              · exact hwy ▸ hS0D_sub (Set.mem_insert_of_mem c hy𝒜)
              · have hw_br : w ∈ T.bridgeReachSet y c := by
                  have hw' : w ∈ qP.support.map Subtype.val := by
                    change w ∈ qP.support.map
                      (Embedding.induce (G := T) (T.bridgeReachSet y c)).toHom
                    rw [← Walk.support_map]; exact hw
                  rcases List.mem_map.mp hw' with ⟨x, _, rfl⟩
                  exact x.2
                have hnl : ¬ T.IsLeaf w := not_isLeaf_of_mem_isPath_ne hqT_path hw hwy hwu
                exact Set.mem_insert_of_mem c ⟨Set.mem_biUnion hy𝒜 hw_br, fun h ↦ hnl h.1.1.1⟩
          exact hcy.reachable.trans (walkInduce qT hsupp_in).reachable
      exact (hrc x hx).symm.trans (hrc z hz)
    let φ₀D_fun : S_0_D → Fin n := fun x ↦
      if hxc : x.1 = c then v
      else (e𝒜 ⟨x.1, (Set.mem_insert_iff.mp x.2).resolve_left hxc⟩).1
    have hφ₀D_inj : Function.Injective φ₀D_fun := fun x y heq ↦ by
      by_cases hxc : x.1 = c <;> by_cases hyc : y.1 = c
      · exact Subtype.ext (hxc.trans hyc.symm)
      · simp only [φ₀D_fun, hxc, hyc, ↓reduceDIte] at heq
        exact False.elim (Finset.disjoint_left.mp hpart.1 hvC
          (heq ▸ (Finset.mem_inter.mp (hMD_sub (e𝒜 _).2)).2))
      · simp only [φ₀D_fun, hxc, hyc, ↓reduceDIte] at heq
        exact False.elim (Finset.disjoint_left.mp hpart.1 hvC
          (heq.symm ▸ (Finset.mem_inter.mp (hMD_sub (e𝒜 _).2)).2))
      · simp only [φ₀D_fun, hxc, hyc, ↓reduceDIte] at heq
        exact Subtype.ext (congrArg (Subtype.val : ↥𝒜 → W) (e𝒜.injective (Subtype.ext heq)))
    have hφ₀D_adj : ∀ {x y : S_0_D}, (T.induce S_0_D).Adj x y →
        G.Adj (φ₀D_fun x) (φ₀D_fun y) := fun {x y} hxy ↦ by
      by_cases hxc : x.1 = c
      · have hyc : y.1 ≠ c := fun h ↦ by
          have h1 : T.Adj x.1 y.1 := hxy
          rw [hxc, h] at h1; exact T.loopless.irrefl c h1
        simp only [φ₀D_fun, hxc, hyc, ↓reduceDIte]
        exact (G.mem_neighborFinset v _).mp (Finset.mem_inter.mp (hMD_sub (e𝒜 _).2)).1
      · by_cases hyc : y.1 = c
        · simp only [φ₀D_fun, hxc, hyc, ↓reduceDIte]
          exact ((G.mem_neighborFinset v _).mp (Finset.mem_inter.mp (hMD_sub (e𝒜 _).2)).1).symm
        · have hxA := (Set.mem_insert_iff.mp x.2).resolve_left hxc
          have hyA := (Set.mem_insert_iff.mp y.2).resolve_left hyc
          exact False.elim (Set.disjoint_left.mp hBip.disjoint
            (hBip.symm.mem_of_mem_adj (hBip.mem_of_mem_adj hc_I₁ (h𝒜_sub hyA)) hxy.symm)
            (hBip.mem_of_mem_adj hc_I₁ (h𝒜_sub hxA)))
    let φ₀D : (T.induce S_0_D).Copy G := ⟨⟨φ₀D_fun, hφ₀D_adj⟩, hφ₀D_inj⟩
    have hS1D_card : S_1_D.ncard ≤ 3 * t₁ := by
      have h1 : S_1_D ⊆ insert c ((L₂ᶜ : Set W) ∪ 𝒜) := by
        rw [hS1D_eq]; rintro z (hzc | ⟨_, hzL⟩ | hzA)
        · exact hzc.symm ▸ Set.mem_insert c _
        · exact Set.mem_insert_of_mem c (Or.inl hzL)
        · exact Set.mem_insert_of_mem c (Or.inr hzA)
      have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
      have h3 := Set.ncard_insert_le c ((L₂ᶜ : Set W) ∪ 𝒜)
      have h4 := Set.ncard_union_le (L₂ᶜ : Set W) 𝒜
      have h5 := ncard_compl_treeLeavesInPart₂_le hT.isTree hBip hcov hc₁ hc₂ ht₁ hT.pos_right
      dsimp only [L₂] at h1 h2 h3 h4 h5; omega
    obtain ⟨φ_D, hφD_ext, hφD_D⟩ := exists_extend_forest_copy_greedy hT.isTree
      hS0D_tree hS1D_tree hS0D_sub φ₀D (fun _ ↦ (D : Set (Fin n)))
      (fun w ⟨hwS₁, hw_not₀⟩ p _ hpw u hu₀ hu_not ↦ by
        have hLHS : {x : S_0_D | φ₀D x ∈ (D : Set (Fin n))}.ncard +
            {x ∈ (S_1_D \ S_0_D) \ {w} | ¬ Disjoint (D : Set (Fin n)) D}.ncard ≤
            2 * S_1_D.ncard := by
          have h1 : {x : S_0_D | φ₀D x ∈ (D : Set (Fin n))}.ncard ≤ S_1_D.ncard := by
            have := Set.ncard_le_ncard (Set.subset_univ {x : S_0_D | φ₀D x ∈ (D : Set (Fin n))})
              (Set.toFinite _)
            rw [Set.ncard_univ, Nat.card_coe_set_eq] at this
            exact this.trans (Set.ncard_le_ncard hS0D_sub (Set.toFinite _))
          have h2 : {x ∈ (S_1_D \ S_0_D) \ {w} | ¬ Disjoint (D : Set (Fin n)) D}.ncard ≤
              S_1_D.ncard := Set.ncard_le_ncard (fun x hx ↦ hx.1.1.1) (Set.toFinite _)
          omega
        have hpc : p ≠ c := by
          intro hpc
          have hcw : T.Adj c w := hpc ▸ hpw
          have hwSD : w ∈ S_D := ((Set.mem_insert_iff.mp hwS₁).resolve_left
            (fun h ↦ hw_not₀ (h ▸ Set.mem_insert c _))).1
          rcases Set.mem_iUnion₂.mp hwSD with ⟨y, hy𝒜, hwy⟩
          have hne_pair : (⟨w, hcw⟩ : T.neighborSet c) ≠ ⟨y, h𝒜_sub hy𝒜⟩ := fun h ↦
            hw_not₀ (Set.mem_insert_of_mem c (Subtype.mk.inj h ▸ hy𝒜))
          exact Set.disjoint_left.mp (hT.isTree.pairwise_disjoint_bridgeReachSet_neighborSet c
            hne_pair) (T.self_mem_bridgeReachSet w c) hwy
        have huD : u ∈ D := by
          by_cases hp₀ : p ∈ S_0_D
          · rw [hu₀ hp₀]
            change φ₀D_fun ⟨p, hp₀⟩ ∈ D
            simp only [φ₀D_fun, hpc, ↓reduceDIte]
            exact (Finset.mem_inter.mp (hMD_sub (e𝒜 _).2)).2
          · exact hu_not hp₀
        have hRHS : t₂ - 2 * t₁ ≤ (G.neighborSet u ∩ (D : Set (Fin n))).ncard := by
          have hsub : ((G.neighborFinset u ∩ D : Finset (Fin n)) : Set (Fin n)) ⊆
              G.neighborSet u ∩ (D : Set (Fin n)) := fun z hz ↦ by
            simpa [mem_neighborFinset] using hz
          exact (hDdeg u huD).2.2.trans
            (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
        omega)
    have hφD_c : φ_D ⟨c, Set.mem_insert c _⟩ = v := by
      have h1 := hφD_ext ⟨c, Set.mem_insert c _⟩
      exact h1.trans (by change φ₀D_fun ⟨c, _⟩ = v; simp [φ₀D_fun])
    have hφD_mem_D : ∀ x : S_1_D, x.1 ≠ c → φ_D x ∈ D := fun x hxc ↦ by
      by_cases hx₀ : x.1 ∈ S_0_D
      · have h1 := hφD_ext ⟨x.1, hx₀⟩
        have h2 : φ_D x = φ₀D ⟨x.1, hx₀⟩ := h1
        rw [h2]; change φ₀D_fun ⟨x.1, hx₀⟩ ∈ D; simp only [φ₀D_fun, hxc, ↓reduceDIte]
        exact (Finset.mem_inter.mp (hMD_sub (e𝒜 _).2)).2
      · exact hφD_D x hx₀
    have hS_full_eq : S_full = S_1_C ∪ S_1_D := by
      ext w; simp only [S_full, L_rem, S_1_C, S_1_D, Set.mem_compl_iff, Set.mem_sdiff,
        Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff]
      constructor
      · intro hnot
        by_cases hwc : w = c
        · exact Or.inl (Or.inl hwc)
        · have hwc' : w ∈ ({c}ᶜ : Set W) := hwc
          rw [← hT.isTree.biUnion_bridgeReachSet_neighborSet c] at hwc'
          rcases Set.mem_iUnion₂.mp hwc' with ⟨y, hcy, hwy⟩
          by_cases hy𝒜 : y ∈ 𝒜
          · exact Or.inr (Or.inr ⟨Set.mem_biUnion hy𝒜 hwy, hnot⟩)
          · exact Or.inl (Or.inr (Set.mem_biUnion ⟨hcy, hy𝒜⟩ hwy))
      · rintro ((rfl | hwC) | (rfl | ⟨_, hw⟩))
        · exact fun h ↦ hc_not_L h.1.1
        · exact fun h ↦ Set.disjoint_left.mp hdisj_CD hwC h.1.2
        · exact fun h ↦ hc_not_L h.1.1
        · exact hw
    let φ_fun : S_full → Fin n := fun x ↦
      if hxC : x.1 ∈ S_1_C then φ_C ⟨x.1, hxC⟩
      else φ_D ⟨x.1, (hS_full_eq.subset x.2).resolve_left hxC⟩
    have hφ_inj : Function.Injective φ_fun := fun x y heq ↦ by
      by_cases hxC : x.1 ∈ S_1_C <;> by_cases hyC : y.1 ∈ S_1_C <;>
        simp only [φ_fun, hxC, hyC, ↓reduceDIte] at heq
      · exact Subtype.ext (congrArg (Subtype.val : S_1_C → W) (φ_C.injective heq))
      · have hyc : y.1 ≠ c := fun h ↦ hyC (Or.inl h)
        exact False.elim (Finset.disjoint_left.mp hpart.1
          (hφC_U ⟨x.1, hxC⟩) (heq ▸ hφD_mem_D _ hyc))
      · have hxc : x.1 ≠ c := fun h ↦ hxC (Or.inl h)
        exact False.elim (Finset.disjoint_left.mp hpart.1
          (hφC_U ⟨y.1, hyC⟩) (heq.symm ▸ hφD_mem_D _ hxc))
      · exact Subtype.ext (congrArg (Subtype.val : S_1_D → W) (φ_D.injective heq))
    have hno_cross : ∀ {x y : W}, x ∈ S_C → y ∈ S_D → ¬ T.Adj x y := fun {x y} hx hy hxy ↦ by
      rcases Set.mem_iUnion₂.mp hx with ⟨y₁, hy₁ℬ, hxy₁⟩
      rcases Set.mem_iUnion₂.mp hy with ⟨y₂, hy₂𝒜, hyy₂⟩
      have hx_ne : x ≠ c := fun h ↦ hc_not_SC (h ▸ hx)
      have hy_ne : y ≠ c := fun h ↦ hc_not_SD (h ▸ hy)
      have hy_br : y ∈ T.bridgeReachSet y₁ c := by
        rw [mem_bridgeReachSet] at hxy₁ ⊢
        refine hxy₁.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hxy, fun heq ↦ ?_⟩))
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, h1'⟩ | ⟨h1', _⟩
        exacts [hy_ne h1', hx_ne h1']
      exact Set.disjoint_left.mp (hT.isTree.pairwise_disjoint_bridgeReachSet_neighborSet c
        (i := ⟨y₁, hy₁ℬ.1⟩) (j := ⟨y₂, h𝒜_sub hy₂𝒜⟩)
        (fun h ↦ hy₁ℬ.2 (Subtype.mk.inj h ▸ hy₂𝒜))) hy_br hyy₂
    have hφ_adj : ∀ {x y : S_full}, (T.induce S_full).Adj x y →
        G.Adj (φ_fun x) (φ_fun y) := fun {x y} hxy ↦ by
      by_cases hxC : x.1 ∈ S_1_C <;> by_cases hyC : y.1 ∈ S_1_C <;>
        simp only [φ_fun, hxC, hyC, ↓reduceDIte]
      · exact φ_C.toHom.map_adj (show (T.induce S_1_C).Adj ⟨x.1, hxC⟩ ⟨y.1, hyC⟩ from hxy)
      · have hx_eq_c : x.1 = c := by
          rcases hxC with hxc | hxSC
          · exact hxc
          · have hyD : y.1 ∈ S_1_D := (hS_full_eq.subset y.2).resolve_left hyC
            have hySD : y.1 ∈ S_D :=
              ((Set.mem_insert_iff.mp hyD).resolve_left (fun h ↦ hyC (Or.inl h))).1
            exact False.elim (hno_cross hxSC hySD hxy)
        have h1 : φ_C ⟨x.1, hxC⟩ = φ_D ⟨c, Set.mem_insert c _⟩ := by
          have hxc_sub : (⟨x.1, hxC⟩ : S_1_C) = ⟨c, Set.mem_insert c _⟩ := Subtype.ext hx_eq_c
          rw [hxc_sub, hφC_c, hφD_c]
        rw [h1]
        exact φ_D.toHom.map_adj
          (show T.Adj c y.1 from hx_eq_c ▸ (show T.Adj x.1 y.1 from hxy))
      · have hy_eq_c : y.1 = c := by
          rcases hyC with hyc | hySC
          · exact hyc
          · have hxD : x.1 ∈ S_1_D := (hS_full_eq.subset x.2).resolve_left hxC
            have hxSD : x.1 ∈ S_D :=
              ((Set.mem_insert_iff.mp hxD).resolve_left (fun h ↦ hxC (Or.inl h))).1
            exact False.elim (hno_cross hySC hxSD hxy.symm)
        have h1 : φ_C ⟨y.1, hyC⟩ = φ_D ⟨c, Set.mem_insert c _⟩ := by
          have hyc_sub : (⟨y.1, hyC⟩ : S_1_C) = ⟨c, Set.mem_insert c _⟩ := Subtype.ext hy_eq_c
          rw [hyc_sub, hφC_c, hφD_c]
        rw [h1]
        exact φ_D.toHom.map_adj
          (show T.Adj x.1 c from hy_eq_c ▸ (show T.Adj x.1 y.1 from hxy))
      · exact φ_D.toHom.map_adj (show (T.induce S_1_D).Adj _ _ from hxy)
    let φ : (T.induce S_full).Copy G := ⟨⟨φ_fun, hφ_adj⟩, hφ_inj⟩
    have hall := (exists_extend_tree_copy_of_hall hBip hL_rem_sub φ).mpr
    refine ⟨(hall ?_).choose⟩
    rintro ⟨L', hL'sub, ⟨ℓ₀, hℓ₀⟩, hlt⟩
    let U : Set (Fin n) :=
      {z : Fin n | ∃ p : S_full, (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ G.Adj (φ p) z}
    change U.ncard < L'.ncard + ((φ : S_full → Fin n) ⁻¹' U).ncard at hlt
    have hℓ₀_rem : ℓ₀ ∈ L_rem := hL'sub hℓ₀
    let p₀ : S_full := ⟨leafParent T ℓ₀, fun hp ↦
      Set.disjoint_left.mp hBip.disjoint (leafParent_mem_part₁ hBip hℓ₀_rem.1.1.1 hℓ₀_rem.1.1.2)
        hp.1.1.2⟩
    have hℓ₀p₀ : T.Adj ℓ₀ p₀.1 := adj_leafParent_of_isLeaf hℓ₀_rem.1.1.1
    have hp₀_ne_c : p₀.1 ≠ c := fun h ↦ by
      have hcy : T.Adj c ℓ₀ := h ▸ hℓ₀p₀.symm
      rcases Set.mem_iUnion₂.mp hℓ₀_rem.1.2 with ⟨y, hy𝒜, hℓy⟩
      have hne_pair : (⟨ℓ₀, hcy⟩ : T.neighborSet c) ≠ ⟨y, h𝒜_sub hy𝒜⟩ := fun h' ↦
        hℓ₀_rem.2 (Subtype.mk.inj h' ▸ hy𝒜)
      exact Set.disjoint_left.mp (hT.isTree.pairwise_disjoint_bridgeReachSet_neighborSet c hne_pair)
        (T.self_mem_bridgeReachSet ℓ₀ c) hℓy
    have hp₀_notC : p₀.1 ∉ S_1_C := fun hpC ↦ by
      rcases hpC with hpc | hpSC
      · exact hp₀_ne_c hpc
      · exact hno_cross hpSC hℓ₀_rem.1.2 hℓ₀p₀.symm
    have hp₀_D : φ p₀ ∈ D := by
      change φ_fun p₀ ∈ D
      simp only [φ_fun, hp₀_notC, ↓reduceDIte]
      exact hφD_mem_D _ hp₀_ne_c
    have hUD_ge : t₂ - 2 * t₁ ≤ (U ∩ (D : Set (Fin n))).ncard := by
      have hsub : ((G.neighborFinset (φ p₀) ∩ D : Finset (Fin n)) : Set (Fin n)) ⊆
          U ∩ (D : Set (Fin n)) := by
        intro z hz; simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hz
        exact ⟨⟨p₀, ⟨ℓ₀, hℓ₀, hℓ₀p₀⟩, hz.1⟩, hz.2⟩
      exact (hDdeg (φ p₀) hp₀_D).2.2.trans
        (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
    have hU_split := bdeg_ncard_inter_add_compl hpart.1 hpart.2.1 U
    have hpre_split : ((φ : S_full → Fin n) ⁻¹' (U ∩ (D : Set (Fin n)))).ncard +
        ((φ : S_full → Fin n) ⁻¹' (U ∩ (C : Set (Fin n)))).ncard =
        ((φ : S_full → Fin n) ⁻¹' U).ncard := by
      have hdisj : Disjoint ((φ : S_full → Fin n) ⁻¹' (U ∩ (D : Set (Fin n))))
          ((φ : S_full → Fin n) ⁻¹' (U ∩ (C : Set (Fin n)))) :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ Finset.disjoint_left.mp hpart.1 h2.2 h1.2
      have hunion : ((φ : S_full → Fin n) ⁻¹' (U ∩ (D : Set (Fin n)))) ∪
          ((φ : S_full → Fin n) ⁻¹' (U ∩ (C : Set (Fin n)))) =
          (φ : S_full → Fin n) ⁻¹' U := by
        ext x; simp only [Set.mem_union, Set.mem_preimage, Set.mem_inter_iff, Finset.mem_coe]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hxU ↦ ?_⟩
        rcases Finset.mem_union.mp (hpart.2.1 ▸ Finset.mem_univ (φ x)) with hxC | hxD
        exacts [Or.inr ⟨hxU, hxC⟩, Or.inl ⟨hxU, hxD⟩]
      rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]
    have hpre_C : ((φ : S_full → Fin n) ⁻¹' (U ∩ (C : Set (Fin n)))).ncard ≤
        (U ∩ (C : Set (Fin n))).ncard := by
      rw [← Set.ncard_image_of_injective _ φ.injective]
      exact Set.ncard_le_ncard (Set.image_preimage_subset _ _) (Set.toFinite _)
    have hpre_D : ((φ : S_full → Fin n) ⁻¹' (U ∩ (D : Set (Fin n)))).ncard ≤ 3 * t₁ - 1 := by
      have himg : Subtype.val '' ((φ : S_full → Fin n) ⁻¹' (U ∩ (D : Set (Fin n)))) ⊆
          (L₂ᶜ : Set W) ∪ 𝒜 := by
        rintro w ⟨x, ⟨_, hxD⟩, rfl⟩
        have hx_notC : x.1 ∉ S_1_C := fun hxC ↦ by
          have hval : φ x = φ_C ⟨x.1, hxC⟩ := by change φ_fun x = _; simp [φ_fun, hxC]
          exact Finset.disjoint_left.mp hpart.1 (hval ▸ hφC_U ⟨x.1, hxC⟩) hxD
        have hxD' := (hS_full_eq.subset x.2).resolve_left hx_notC
        rcases hxD' with hxc | ⟨hxSD, hw⟩
        · exact False.elim (hx_notC (Or.inl hxc))
        · by_cases hwA : x.1 ∈ 𝒜
          · exact Or.inr hwA
          · exact Or.inl fun hL ↦ hw ⟨⟨hL, hxSD⟩, hwA⟩
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      have h1 := Set.ncard_le_ncard himg (Set.toFinite _)
      have h2 := Set.ncard_union_le (L₂ᶜ : Set W) 𝒜
      have h3 := ncard_compl_treeLeavesInPart₂_le hT.isTree hBip hcov hc₁ hc₂ ht₁ hT.pos_right
      dsimp only [L₂] at h1 h2 h3; omega
    have hL'_lt : (L'.ncard : ℝ) < (3 / 4 : ℝ) * (t₂ : ℝ) := by
      have hc_sub : T.neighborSet c ∩ L₂ ⊆ L₂ \ L' := fun ℓ hℓ ↦
        ⟨hℓ.2, fun hℓL' ↦ by
          have hrem := hL'sub hℓL'
          rcases Set.mem_iUnion₂.mp hrem.1.2 with ⟨y, hy𝒜, hℓy⟩
          have hne_pair : (⟨ℓ, hℓ.1⟩ : T.neighborSet c) ≠ ⟨y, h𝒜_sub hy𝒜⟩ := fun h' ↦
            hrem.2 (Subtype.mk.inj h' ▸ hy𝒜)
          exact Set.disjoint_left.mp (hT.isTree.pairwise_disjoint_bridgeReachSet_neighborSet c
            hne_pair) (T.self_mem_bridgeReachSet ℓ c) hℓy⟩
      have h1 := Set.ncard_le_ncard hc_sub (Set.toFinite _)
      have h2 := Set.ncard_sdiff_add_ncard_of_subset
        (hL'sub.trans hL_rem_sub) (Set.toFinite L₂)
      have h3 : (t₂ : ℝ) / 4 < ((T.neighborSet c ∩ L₂).ncard : ℝ) := isTreeCenter_iff.mp hc_center
      have h4 : L₂.ncard ≤ t₂ := hc₂ ▸ Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite I₂)
      dsimp only [L₂] at h1 h2 h3 h4
      have h5_nat : (T.neighborSet c ∩ treeLeavesInPart₂ T I₂).ncard + L'.ncard ≤ t₂ := by omega
      have h5 : ((T.neighborSet c ∩ treeLeavesInPart₂ T I₂).ncard : ℝ) +
          (L'.ncard : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h5_nat
      linarith
    have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
    have hU_real : (t₂ : ℝ) - 2 * (t₁ : ℝ) + ((U ∩ (C : Set (Fin n))).ncard : ℝ) ≤
        (U.ncard : ℝ) := by
      have hU_nat : t₂ + (U ∩ (C : Set (Fin n))).ncard ≤ U.ncard + 2 * t₁ := by omega
      have hU_r : (t₂ : ℝ) + ((U ∩ (C : Set (Fin n))).ncard : ℝ) ≤
          (U.ncard : ℝ) + 2 * (t₁ : ℝ) := by exact_mod_cast hU_nat
      linarith
    have hpre_real : (((φ : S_full → Fin n) ⁻¹' U).ncard : ℝ) ≤
        3 * (t₁ : ℝ) + ((U ∩ (C : Set (Fin n))).ncard : ℝ) := by
      exact_mod_cast (show ((φ : S_full → Fin n) ⁻¹' U).ncard ≤
        3 * t₁ + (U ∩ (C : Set (Fin n))).ncard by omega)
    have hlt_real : (U.ncard : ℝ) <
        (L'.ncard : ℝ) + (((φ : S_full → Fin n) ⁻¹' U).ncard : ℝ) := by
      exact_mod_cast hlt
    linarith
  · push Not at h𝒞₂_le
    refine Or.inr ?_
    obtain ⟨𝒜, h𝒜_sub, h𝒜_card⟩ := Set.exists_subset_card_eq (Nat.le_of_lt h𝒞₂_le)
    let N_D : Finset (Fin n) := G.neighborFinset v ∩ D
    let M_D_all : Finset (Fin n) := Gᶜ.neighborFinset v ∩ D
    have hMD_all_card : d ≤ M_D_all.card := by
      have hsplit := bdeg_card_compl_inter_add G hpart.1 hvC
      dsimp only [M_D_all, d] at hsplit ⊢; omega
    have hMD_all_ge : t₂ - d ≤ M_D_all.card := by
      have hsplit := bdeg_card_compl_inter_add G hpart.1 hvC
      dsimp only [M_D_all, d] at hsplit ⊢; omega
    obtain ⟨M_D, hMD_sub, hMD_card⟩ := Finset.exists_subset_card_eq hMD_all_card
    have hstep2 : ∀ y ∈ 𝒜, ∃ w z : W,
        T.Adj y w ∧ T.Adj w z ∧ w ∈ T.bridgeReachSet y c ∩ I₁ ∧
        z ∈ (T.bridgeReachSet y c ∩ I₂) \ {y} ∧ ¬ T.Adj c z := by
      intro y hy
      have hyK := h𝒜_sub hy
      have hyI₂ : y ∈ I₂ := hBip.mem_of_mem_adj hc_I₁ hyK.1
      obtain ⟨z₀, hz₀, hzy₀⟩ := Set.exists_ne_of_one_lt_ncard hyK.2 y
      let hB_tree := hT.isTree.isTree_induce_bridgeReachSet y c
      let tr := hB_tree.uniquePath ⟨y, T.self_mem_bridgeReachSet y c⟩ ⟨z₀, hz₀.1⟩
      have htr_path : tr.IsPath := hB_tree.uniquePath_isPath _ _
      obtain ⟨w, z, hyw, hwz, hwB, hzB, hzy⟩ : ∃ w z : W,
          T.Adj y w ∧ T.Adj w z ∧ w ∈ T.bridgeReachSet y c ∧
          z ∈ T.bridgeReachSet y c ∧ z ≠ y := by
        match tr, htr_path with
        | .nil, _ => exact False.elim (hzy₀ rfl)
        | .cons hyw_sub .nil, _ =>
          exact False.elim (Set.disjoint_left.mp hBip.disjoint
            (hBip.symm.mem_of_mem_adj hyI₂ (show T.Adj y z₀ from hyw_sub)) hz₀.2)
        | .cons (v := w_sub) hyw_sub (.cons (v := z_sub) hwz_sub tr₂), hpath =>
          have hnodup := hpath.support_nodup
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
          have hne_yz : (⟨y, T.self_mem_bridgeReachSet y c⟩ : T.bridgeReachSet y c) ≠ z_sub :=
            fun h ↦ hnodup.1 (Or.inr (h ▸ tr₂.start_mem_support))
          exact ⟨w_sub.1, z_sub.1, hyw_sub, hwz_sub, w_sub.2, z_sub.2,
            fun h ↦ hne_yz (Subtype.ext h.symm)⟩
      have hwI₁ : w ∈ I₁ := hBip.symm.mem_of_mem_adj hyI₂ hyw
      have hzI₂ : z ∈ I₂ := hBip.mem_of_mem_adj hwI₁ hwz
      have hncz : ¬ T.Adj c z := fun hcz ↦ by
        have hzc_not : c ∉ T.bridgeReachSet y c :=
          (hT.isTree.isBridge_of_adj hyK.1).notMem_bridgeReachSet_swap
        have hwc : w ≠ c := fun h ↦ hzc_not (h ▸ hwB)
        have hzc : z ≠ c := fun h ↦ hzc_not (h ▸ hzB)
        let p₁ : T.Walk y c := .cons hyw (.cons hwz (.cons hcz.symm .nil))
        have hp₁ : p₁.IsPath := by
          refine .cons (.cons (.cons .nil ?_) ?_) ?_
          · simp [hzc]
          · simp [hwz.ne, hwc]
          · simp [hyw.ne, hzy.symm, hyK.1.ne.symm]
        let p₂ : T.Walk y c := .cons hyK.1.symm .nil
        have hp₂ : p₂.IsPath := .cons .nil (by simp [hyK.1.ne.symm])
        have heq : p₁ = p₂ := Subtype.mk.inj
          ((hT.isTree.isAcyclic.subsingleton_path y c).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩)
        have : p₁.length = p₂.length := congrArg Walk.length heq
        simp [p₁, p₂] at this
      exact ⟨w, z, hyw, hwz, ⟨hwB, hwI₁⟩, ⟨⟨hzB, hzI₂⟩, hzy⟩, hncz⟩
    let gw : W → W := fun y ↦ if hy : y ∈ 𝒜 then (hstep2 y hy).choose else y
    let gz : W → W := fun y ↦ if hy : y ∈ 𝒜 then (hstep2 y hy).choose_spec.choose else y
    have hgw_adj : ∀ y ∈ 𝒜, T.Adj y (gw y) := fun y hy ↦ by
      simp only [gw, hy, ↓reduceDIte]; exact (hstep2 y hy).choose_spec.choose_spec.1
    have hgz_adj : ∀ y ∈ 𝒜, T.Adj (gw y) (gz y) := fun y hy ↦ by
      simp only [gw, gz, hy, ↓reduceDIte]; exact (hstep2 y hy).choose_spec.choose_spec.2.1
    have hgw_mem : ∀ y ∈ 𝒜, gw y ∈ T.bridgeReachSet y c ∩ I₁ := fun y hy ↦ by
      simp only [gw, hy, ↓reduceDIte]; exact (hstep2 y hy).choose_spec.choose_spec.2.2.1
    have hgz_mem : ∀ y ∈ 𝒜, gz y ∈ (T.bridgeReachSet y c ∩ I₂) \ {y} := fun y hy ↦ by
      simp only [gz, hy, ↓reduceDIte]; exact (hstep2 y hy).choose_spec.choose_spec.2.2.2.1
    have hgz_nc : ∀ y ∈ 𝒜, ¬ T.Adj c (gz y) := fun y hy ↦ by
      simp only [gz, hy, ↓reduceDIte]; exact (hstep2 y hy).choose_spec.choose_spec.2.2.2.2
    have hdisj_br : ∀ {y₁ y₂ : W}, y₁ ∈ 𝒜 → y₂ ∈ 𝒜 → y₁ ≠ y₂ →
        Disjoint (T.bridgeReachSet y₁ c) (T.bridgeReachSet y₂ c) :=
      fun {y₁ y₂} hy₁ hy₂ hne ↦ hT.isTree.pairwise_disjoint_bridgeReachSet_neighborSet c
        (i := ⟨y₁, (h𝒜_sub hy₁).1⟩) (j := ⟨y₂, (h𝒜_sub hy₂).1⟩)
        (fun h ↦ hne (Subtype.mk.inj h))
    have hgw_inj : Set.InjOn gw 𝒜 := fun y₁ hy₁ y₂ hy₂ heq ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj_br hy₁ hy₂ hne)
        (hgw_mem y₁ hy₁).1 (heq ▸ (hgw_mem y₂ hy₂).1)
    have hgz_inj : Set.InjOn gz 𝒜 := fun y₁ hy₁ y₂ hy₂ heq ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj_br hy₁ hy₂ hne)
        (hgz_mem y₁ hy₁).1.1 (heq ▸ (hgz_mem y₂ hy₂).1.1)
    have hc_not_𝒜 : c ∉ 𝒜 := fun h ↦ T.loopless.irrefl c (h𝒜_sub h).1
    have hgw_ne_c : ∀ y ∈ 𝒜, gw y ≠ c := fun y hy h ↦
      (hT.isTree.isBridge_of_adj (h𝒜_sub hy).1).notMem_bridgeReachSet_swap (h ▸ (hgw_mem y hy).1)
    let e_d : Fin d ≃ 𝒜 := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq 𝒜 |>.trans h𝒜_card)).symm
    let e_MD : Fin d ≃ M_D :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe M_D).trans hMD_card)).symm
    let e_ND : Fin d ≃ N_D := (Fintype.equivFinOfCardEq (Fintype.card_coe N_D)).symm
    have hex_wimg : ∃ w_img : Fin d → Fin n,
        Function.Injective w_img ∧
        ∀ i : Fin d, w_img i ∈
          (Gᶜ.neighborFinset (e_MD i).1 ∩ Gᶜ.neighborFinset (e_ND i).1) ∩ C.erase v := by
      suffices hrec : ∀ (k : ℕ) (hk : k ≤ d), ∃ f : Fin k → Fin n,
          Function.Injective f ∧
          ∀ i : Fin k, f i ∈
            (Gᶜ.neighborFinset (e_MD ⟨i.1, by omega⟩).1 ∩
              Gᶜ.neighborFinset (e_ND ⟨i.1, by omega⟩).1) ∩ C.erase v by
        exact hrec d le_rfl
      intro k; induction k with
      | zero => exact fun _ ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      | succ k ih =>
        intro hk
        obtain ⟨f, hfinj, hfmem⟩ := ih (by omega)
        let idx : Fin d := ⟨k, hk⟩
        let y₁ : Fin n := (e_MD idx).1
        let y₂ : Fin n := (e_ND idx).1
        have hy₁D : y₁ ∈ D := (Finset.mem_inter.mp (hMD_sub (e_MD idx).2)).2
        have hy₂D : y₂ ∈ D := (Finset.mem_inter.mp (e_ND idx).2).2
        let used : Finset (Fin n) := Finset.univ.image f
        let Cand : Finset (Fin n) :=
          ((Gᶜ.neighborFinset y₁ ∩ Gᶜ.neighborFinset y₂) ∩ C.erase v) \ used
        have hCand_pos : 0 < Cand.card := by
          have h1 := (hDdeg y₁ hy₁D).1
          have h2 := (hDdeg y₂ hy₂D).1
          have hC_le : C.card ≤ t₂ - 1 := by omega
          have hsub_miss : C.erase v \ (Gᶜ.neighborFinset y₁ ∩ Gᶜ.neighborFinset y₂) ⊆
              (C \ Gᶜ.neighborFinset y₁) ∪ (C \ Gᶜ.neighborFinset y₂) := fun u hu ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_inter,
              Finset.mem_union] at hu ⊢
            by_cases h1' : u ∈ Gᶜ.neighborFinset y₁
            exacts [Or.inr ⟨hu.1.2, fun h2' ↦ hu.2 ⟨h1', h2'⟩⟩, Or.inl ⟨hu.1.2, h1'⟩]
          have hmiss1 : (C \ Gᶜ.neighborFinset y₁).card ≤ 2 * t₁ := by
            have hs1 := Finset.card_sdiff_add_card_inter C (Gᶜ.neighborFinset y₁)
            rw [Finset.inter_comm C] at hs1; omega
          have hmiss2 : (C \ Gᶜ.neighborFinset y₂).card ≤ 2 * t₁ := by
            have hs2 := Finset.card_sdiff_add_card_inter C (Gᶜ.neighborFinset y₂)
            rw [Finset.inter_comm C] at hs2; omega
          have hsplit1 := Finset.card_sdiff_add_card_inter (C.erase v)
            (Gᶜ.neighborFinset y₁ ∩ Gᶜ.neighborFinset y₂)
          have hsplit2 := Finset.card_sdiff_add_card_inter
            ((Gᶜ.neighborFinset y₁ ∩ Gᶜ.neighborFinset y₂) ∩ C.erase v) used
          have hused_le : used.card ≤ k := Finset.card_image_le.trans (by simp)
          have herase := Finset.pred_card_le_card_erase (s := C) (a := v)
          have hle1 := (Finset.card_le_card hsub_miss).trans (Finset.card_union_le _ _)
          have hle2 := Finset.card_le_card (Finset.inter_subset_right
            (s₁ := (Gᶜ.neighborFinset y₁ ∩ Gᶜ.neighborFinset y₂) ∩ C.erase v) (s₂ := used))
          rw [Finset.inter_comm (C.erase v)] at hsplit1
          dsimp only [Cand]; omega
        obtain ⟨u_new, hu_cand⟩ := Finset.card_pos.mp hCand_pos
        obtain ⟨hu_good, hu_not⟩ := Finset.mem_sdiff.mp hu_cand
        refine ⟨Fin.snoc f u_new, ?_, ?_⟩
        · intro a b hab
          cases a using Fin.lastCases with
          | last =>
            cases b using Fin.lastCases with
            | last => rfl
            | cast b =>
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact False.elim (hu_not (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hab.symm⟩))
          | cast a =>
            cases b using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact False.elim (hu_not (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hab⟩))
            | cast b =>
              simp only [Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (hfinj hab)
        · intro i; cases i using Fin.lastCases with
          | last => simpa [idx] using hu_good
          | cast i => simpa using hfmem i
    obtain ⟨w_img, hw_img_inj, hw_img_mem⟩ := hex_wimg
    let seedPt : Option (Fin 3 × Fin d) → W := fun
      | none => c
      | some (k, i) =>
        if k = 0 then (e_d i).1 else if k = 1 then gw (e_d i).1 else gz (e_d i).1
    let seedImg : Option (Fin 3 × Fin d) → Fin n := fun
      | none => v
      | some (k, i) =>
        if k = 0 then (e_MD i).1 else if k = 1 then w_img i else (e_ND i).1
    have hseedPt_I₁ : ∀ i : Fin d, gw (e_d i).1 ∈ I₁ := fun i ↦ (hgw_mem _ (e_d i).2).2
    have hseedPt_I₂ : ∀ a : Option (Fin 3 × Fin d), a ≠ none →
        (a.getD (0, ⟨0, by omega⟩)).1 ≠ 1 → seedPt a ∈ I₂ := by
      rintro (_ | ⟨k, i⟩) hne hk1
      · exact False.elim (hne rfl)
      · fin_cases k
        · exact hBip.mem_of_mem_adj hc_I₁ (h𝒜_sub (e_d i).2).1
        · exact False.elim (hk1 rfl)
        · exact (hgz_mem _ (e_d i).2).1.2
    have h_fin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    have hsPn : seedPt none = c := rfl
    have hsP0 : ∀ i, seedPt (some (0, i)) = (e_d i).1 := fun _ ↦ rfl
    have hsP1 : ∀ i, seedPt (some (1, i)) = gw (e_d i).1 := fun _ ↦ rfl
    have hsP2 : ∀ i, seedPt (some (2, i)) = gz (e_d i).1 := fun _ ↦ rfl
    have hsIn : seedImg none = v := rfl
    have hsI0 : ∀ i, seedImg (some (0, i)) = (e_MD i).1 := fun _ ↦ rfl
    have hsI1 : ∀ i, seedImg (some (1, i)) = w_img i := fun _ ↦ rfl
    have hsI2 : ∀ i, seedImg (some (2, i)) = (e_ND i).1 := fun _ ↦ rfl
    have hseedPt_inj : Function.Injective seedPt := by
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some q =>
          rcases q with ⟨k, i⟩
          rcases h_fin3 k with rfl | rfl | rfl
          · rw [hsPn, hsP0] at hab
            exact False.elim (Set.disjoint_left.mp hBip.disjoint hc_I₁
              (hab ▸ hseedPt_I₂ (some (0, i)) (by simp) (by simp)))
          · rw [hsPn, hsP1] at hab
            exact False.elim (hgw_ne_c (e_d i).1 (e_d i).2 hab.symm)
          · rw [hsPn, hsP2] at hab
            exact False.elim (Set.disjoint_left.mp hBip.disjoint hc_I₁
              (hab ▸ hseedPt_I₂ (some (2, i)) (by simp) (by simp)))
      | some p =>
        cases b with
        | none =>
          rcases p with ⟨k, i⟩
          rcases h_fin3 k with rfl | rfl | rfl
          · rw [hsP0, hsPn] at hab
            exact False.elim (Set.disjoint_left.mp hBip.disjoint hc_I₁
              (hab.symm ▸ hseedPt_I₂ (some (0, i)) (by simp) (by simp)))
          · rw [hsP1, hsPn] at hab
            exact False.elim (hgw_ne_c (e_d i).1 (e_d i).2 hab)
          · rw [hsP2, hsPn] at hab
            exact False.elim (Set.disjoint_left.mp hBip.disjoint hc_I₁
              (hab.symm ▸ hseedPt_I₂ (some (2, i)) (by simp) (by simp)))
        | some q =>
          rcases p with ⟨k₁, i⟩; rcases q with ⟨k₂, j⟩
          rcases h_fin3 k₁ with rfl | rfl | rfl <;>
            rcases h_fin3 k₂ with rfl | rfl | rfl
          · rw [hsP0, hsP0] at hab
            exact congrArg (fun x ↦ some (0, x)) (e_d.injective (Subtype.ext hab))
          · rw [hsP0, hsP1] at hab
            exact False.elim (Set.disjoint_left.mp hBip.disjoint (hseedPt_I₁ j)
              (hab ▸ hseedPt_I₂ (some (0, i)) (by simp) (by simp)))
          · rw [hsP0, hsP2] at hab
            by_cases hij : i = j
            · subst hij; exact False.elim ((hgz_mem _ (e_d i).2).2 hab.symm)
            · exact False.elim (Set.disjoint_left.mp
                (hdisj_br (e_d i).2 (e_d j).2 (fun h ↦ hij (e_d.injective (Subtype.ext h))))
                (T.self_mem_bridgeReachSet _ c) (hab ▸ (hgz_mem _ (e_d j).2).1.1))
          · rw [hsP1, hsP0] at hab
            exact False.elim (Set.disjoint_left.mp hBip.disjoint (hseedPt_I₁ i)
              (hab.symm ▸ hseedPt_I₂ (some (0, j)) (by simp) (by simp)))
          · rw [hsP1, hsP1] at hab
            exact congrArg (fun x ↦ some (1, x))
              (e_d.injective (Subtype.ext (hgw_inj (e_d i).2 (e_d j).2 hab)))
          · rw [hsP1, hsP2] at hab
            exact False.elim (Set.disjoint_left.mp hBip.disjoint (hseedPt_I₁ i)
              (hab ▸ hseedPt_I₂ (some (2, j)) (by simp) (by simp)))
          · rw [hsP2, hsP0] at hab
            by_cases hij : i = j
            · subst hij; exact False.elim ((hgz_mem _ (e_d i).2).2 hab)
            · exact False.elim (Set.disjoint_left.mp
                (hdisj_br (e_d i).2 (e_d j).2 (fun h ↦ hij (e_d.injective (Subtype.ext h))))
                (hgz_mem _ (e_d i).2).1.1 (hab ▸ T.self_mem_bridgeReachSet _ c))
          · rw [hsP2, hsP1] at hab
            exact False.elim (Set.disjoint_left.mp hBip.disjoint (hseedPt_I₁ j)
              (hab.symm ▸ hseedPt_I₂ (some (2, i)) (by simp) (by simp)))
          · rw [hsP2, hsP2] at hab
            exact congrArg (fun x ↦ some (2, x))
              (e_d.injective (Subtype.ext (hgz_inj (e_d i).2 (e_d j).2 hab)))
    have hseedImg_inj : Function.Injective seedImg := by
      intro a b hab
      have hw_C : ∀ idx : Fin d, w_img idx ∈ C.erase v := fun idx ↦
        (Finset.mem_inter.mp (hw_img_mem idx)).2
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some q =>
          rcases q with ⟨k, i⟩
          rcases h_fin3 k with rfl | rfl | rfl
          · rw [hsIn, hsI0] at hab
            exact False.elim (Finset.disjoint_left.mp hpart.1 hvC
              (hab ▸ (Finset.mem_inter.mp (hMD_sub (e_MD i).2)).2))
          · rw [hsIn, hsI1] at hab
            exact False.elim ((Finset.mem_erase.mp (hw_C i)).1 hab.symm)
          · rw [hsIn, hsI2] at hab
            exact False.elim (Finset.disjoint_left.mp hpart.1 hvC
              (hab ▸ (Finset.mem_inter.mp (e_ND i).2).2))
      | some p =>
        cases b with
        | none =>
          rcases p with ⟨k, i⟩
          rcases h_fin3 k with rfl | rfl | rfl
          · rw [hsI0, hsIn] at hab
            exact False.elim (Finset.disjoint_left.mp hpart.1 hvC
              (hab ▸ (Finset.mem_inter.mp (hMD_sub (e_MD i).2)).2))
          · rw [hsI1, hsIn] at hab
            exact False.elim ((Finset.mem_erase.mp (hw_C i)).1 hab)
          · rw [hsI2, hsIn] at hab
            exact False.elim (Finset.disjoint_left.mp hpart.1 hvC
              (hab ▸ (Finset.mem_inter.mp (e_ND i).2).2))
        | some q =>
          rcases p with ⟨k₁, i⟩; rcases q with ⟨k₂, j⟩
          rcases h_fin3 k₁ with rfl | rfl | rfl <;>
            rcases h_fin3 k₂ with rfl | rfl | rfl
          · rw [hsI0, hsI0] at hab
            exact congrArg (fun x ↦ some (0, x)) (e_MD.injective (Subtype.ext hab))
          · rw [hsI0, hsI1] at hab
            exact False.elim (Finset.disjoint_left.mp hpart.1
              (Finset.mem_erase.mp (hw_C j)).2
              (hab ▸ (Finset.mem_inter.mp (hMD_sub (e_MD i).2)).2))
          · rw [hsI0, hsI2] at hab
            exact False.elim (((Gᶜ.mem_neighborFinset v _).mp
              (Finset.mem_inter.mp (hMD_sub (e_MD i).2)).1).2
              ((G.mem_neighborFinset v _).mp (hab ▸ (Finset.mem_inter.mp (e_ND j).2).1)))
          · rw [hsI1, hsI0] at hab
            exact False.elim (Finset.disjoint_left.mp hpart.1
              (Finset.mem_erase.mp (hw_C i)).2
              (hab.symm ▸ (Finset.mem_inter.mp (hMD_sub (e_MD j).2)).2))
          · rw [hsI1, hsI1] at hab
            exact congrArg (fun x ↦ some (1, x)) (hw_img_inj hab)
          · rw [hsI1, hsI2] at hab
            exact False.elim (Finset.disjoint_left.mp hpart.1
              (Finset.mem_erase.mp (hw_C i)).2
              (hab ▸ (Finset.mem_inter.mp (e_ND j).2).2))
          · rw [hsI2, hsI0] at hab
            exact False.elim (((Gᶜ.mem_neighborFinset v _).mp
              (Finset.mem_inter.mp (hMD_sub (e_MD j).2)).1).2
              ((G.mem_neighborFinset v _).mp (hab ▸ (Finset.mem_inter.mp (e_ND i).2).1)))
          · rw [hsI2, hsI1] at hab
            exact False.elim (Finset.disjoint_left.mp hpart.1
              (Finset.mem_erase.mp (hw_C j)).2
              (hab ▸ (Finset.mem_inter.mp (e_ND i).2).2))
          · rw [hsI2, hsI2] at hab
            exact congrArg (fun x ↦ some (2, x)) (e_ND.injective (Subtype.ext hab))
    let S_seed : Set W := Set.range seedPt
    let e_seed : Option (Fin 3 × Fin d) ≃ S_seed := Equiv.ofInjective seedPt hseedPt_inj
    have hS_seed_tree : (T.induce S_seed).IsTree := by
      refine ⟨⟨fun x z ↦ ?_⟩, hT.isTree.isAcyclic.induce _⟩
      have hrc : ∀ a : Option (Fin 3 × Fin d),
          (T.induce S_seed).Reachable (e_seed none) (e_seed a) := by
        rintro (_ | ⟨k, i⟩)
        · exact Reachable.refl _
        · have h0 : (T.induce S_seed).Adj (e_seed none) (e_seed (some (0, i))) :=
            (h𝒜_sub (e_d i).2).1
          have h1 : (T.induce S_seed).Adj (e_seed (some (0, i))) (e_seed (some (1, i))) :=
            hgw_adj _ (e_d i).2
          have h2 : (T.induce S_seed).Adj (e_seed (some (1, i))) (e_seed (some (2, i))) :=
            hgz_adj _ (e_d i).2
          rcases h_fin3 k with rfl | rfl | rfl
          exacts [h0.reachable, h0.reachable.trans h1.reachable,
            (h0.reachable.trans h1.reachable).trans h2.reachable]
      have hx : e_seed (e_seed.symm x) = x := e_seed.apply_symm_apply x
      have hz : e_seed (e_seed.symm z) = z := e_seed.apply_symm_apply z
      exact hx ▸ hz ▸ (hrc (e_seed.symm x)).symm.trans (hrc (e_seed.symm z))
    let φ₀_fun : S_seed → Fin n := seedImg ∘ e_seed.symm
    have hφ₀_apply : ∀ a, φ₀_fun (e_seed a) = seedImg a := fun a ↦ by
      simp [φ₀_fun]
    have hφ₀_adj : ∀ {x y : S_seed}, (T.induce S_seed).Adj x y →
        Gᶜ.Adj (φ₀_fun x) (φ₀_fun y) := by
      intro x y hxy
      have hx : seedPt (e_seed.symm x) = x.1 := congrArg Subtype.val (e_seed.apply_symm_apply x)
      have hy : seedPt (e_seed.symm y) = y.1 := congrArg Subtype.val (e_seed.apply_symm_apply y)
      have hxy' : T.Adj (seedPt (e_seed.symm x)) (seedPt (e_seed.symm y)) :=
        hx.symm ▸ hy.symm ▸ hxy
      change Gᶜ.Adj (seedImg (e_seed.symm x)) (seedImg (e_seed.symm y))
      generalize e_seed.symm x = a, e_seed.symm y = b at hxy' ⊢
      have hbr_of_adj : ∀ i j : Fin d, i ≠ j → T.Adj (e_d i).1 (gw (e_d j).1) → False := by
        intro i j hij hadj
        have hmem : gw (e_d j).1 ∈ T.bridgeReachSet (e_d i).1 c := by
          rw [mem_bridgeReachSet]; refine Adj.reachable (deleteEdges_adj.mpr ⟨hadj, fun heq ↦ ?_⟩)
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, h1'⟩ | ⟨h1', _⟩
          · exact hgw_ne_c (e_d j).1 (e_d j).2 h1'
          · exact hc_not_𝒜 (h1' ▸ (e_d i).2)
        exact Set.disjoint_left.mp
          (hdisj_br (e_d i).2 (e_d j).2 (fun h ↦ hij (e_d.injective (Subtype.ext h))))
          hmem (hgw_mem _ (e_d j).2).1
      cases a with
      | none =>
        cases b with
        | none => exact False.elim (T.loopless.irrefl c hxy')
        | some q =>
          rcases q with ⟨k, j⟩; rcases h_fin3 k with rfl | rfl | rfl
          · rw [hsP0] at hxy'; rw [hsI0]
            exact (Gᶜ.mem_neighborFinset v _).mp (Finset.mem_inter.mp (hMD_sub (e_MD j).2)).1
          · rw [hsP1] at hxy'
            exact False.elim (Set.disjoint_left.mp hBip.disjoint (hseedPt_I₁ j)
              (hBip.mem_of_mem_adj hc_I₁ hxy'))
          · rw [hsP2] at hxy'
            exact False.elim (hgz_nc _ (e_d j).2 hxy')
      | some p =>
        cases b with
        | none =>
          rcases p with ⟨k, i⟩; rcases h_fin3 k with rfl | rfl | rfl
          · rw [hsP0] at hxy'; rw [hsI0]
            exact ((Gᶜ.mem_neighborFinset v _).mp
              (Finset.mem_inter.mp (hMD_sub (e_MD i).2)).1).symm
          · rw [hsP1] at hxy'
            exact False.elim (Set.disjoint_left.mp hBip.disjoint (hseedPt_I₁ i)
              (hBip.mem_of_mem_adj hc_I₁ hxy'.symm))
          · rw [hsP2] at hxy'
            exact False.elim (hgz_nc _ (e_d i).2 hxy'.symm)
        | some q =>
          rcases p with ⟨k₁, i⟩; rcases q with ⟨k₂, j⟩
          rcases h_fin3 k₁ with rfl | rfl | rfl <;> rcases h_fin3 k₂ with rfl | rfl | rfl
          · rw [hsP0, hsP0] at hxy'
            exact False.elim (Set.disjoint_left.mp hBip.disjoint
              (hBip.symm.mem_of_mem_adj (hBip.mem_of_mem_adj hc_I₁ (h𝒜_sub (e_d i).2).1) hxy')
              (hBip.mem_of_mem_adj hc_I₁ (h𝒜_sub (e_d j).2).1))
          · rw [hsP0, hsP1] at hxy'; rw [hsI0, hsI1]
            by_cases hij : i = j
            · subst hij; exact (Gᶜ.mem_neighborFinset _ _).mp
                (Finset.mem_inter.mp (Finset.mem_inter.mp (hw_img_mem i)).1).1
            · exact False.elim (hbr_of_adj i j hij hxy')
          · rw [hsP0, hsP2] at hxy'
            exact False.elim (Set.disjoint_left.mp hBip.disjoint
              (hBip.symm.mem_of_mem_adj (hBip.mem_of_mem_adj hc_I₁ (h𝒜_sub (e_d i).2).1) hxy')
              (hgz_mem _ (e_d j).2).1.2)
          · rw [hsP1, hsP0] at hxy'; rw [hsI1, hsI0]
            by_cases hij : i = j
            · subst hij; exact ((Gᶜ.mem_neighborFinset _ _).mp
                (Finset.mem_inter.mp (Finset.mem_inter.mp (hw_img_mem i)).1).1).symm
            · exact False.elim (hbr_of_adj j i (Ne.symm hij) hxy'.symm)
          · rw [hsP1, hsP1] at hxy'
            exact False.elim (Set.disjoint_left.mp hBip.disjoint (hseedPt_I₁ i)
              (hBip.mem_of_mem_adj (hseedPt_I₁ j) hxy'.symm))
          · rw [hsP1, hsP2] at hxy'; rw [hsI1, hsI2]
            by_cases hij : i = j
            · subst hij; exact ((Gᶜ.mem_neighborFinset _ _).mp
                (Finset.mem_inter.mp (Finset.mem_inter.mp (hw_img_mem i)).1).2).symm
            · have hmem : gw (e_d i).1 ∈ T.bridgeReachSet (e_d j).1 c := by
                rw [mem_bridgeReachSet]
                refine (mem_bridgeReachSet.mp (hgz_mem _ (e_d j).2).1.1).trans
                  (Adj.reachable (deleteEdges_adj.mpr ⟨hxy'.symm, fun heq ↦ ?_⟩))
                rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨h1', _⟩ | ⟨h1', _⟩
                · exact (hgz_mem _ (e_d j).2).2 h1'
                · exact Set.disjoint_left.mp hBip.disjoint hc_I₁
                    (h1' ▸ (hgz_mem _ (e_d j).2).1.2)
              exact False.elim (Set.disjoint_left.mp
                (hdisj_br (e_d i).2 (e_d j).2 (fun h ↦ hij (e_d.injective (Subtype.ext h))))
                (hgw_mem _ (e_d i).2).1 hmem)
          · rw [hsP2, hsP0] at hxy'
            exact False.elim (Set.disjoint_left.mp hBip.disjoint
              (hBip.symm.mem_of_mem_adj (hgz_mem _ (e_d i).2).1.2 hxy')
              (hBip.mem_of_mem_adj hc_I₁ (h𝒜_sub (e_d j).2).1))
          · rw [hsP2, hsP1] at hxy'; rw [hsI2, hsI1]
            by_cases hij : i = j
            · subst hij; exact (Gᶜ.mem_neighborFinset _ _).mp
                (Finset.mem_inter.mp (Finset.mem_inter.mp (hw_img_mem i)).1).2
            · have hmem : gw (e_d j).1 ∈ T.bridgeReachSet (e_d i).1 c := by
                rw [mem_bridgeReachSet]
                refine (mem_bridgeReachSet.mp (hgz_mem _ (e_d i).2).1.1).trans
                  (Adj.reachable (deleteEdges_adj.mpr ⟨hxy', fun heq ↦ ?_⟩))
                rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨h1', _⟩ | ⟨h1', _⟩
                · exact (hgz_mem _ (e_d i).2).2 h1'
                · exact Set.disjoint_left.mp hBip.disjoint hc_I₁
                    (h1' ▸ (hgz_mem _ (e_d i).2).1.2)
              exact False.elim (Set.disjoint_left.mp
                (hdisj_br (e_d j).2 (e_d i).2 (fun h ↦ hij (e_d.injective (Subtype.ext h.symm))))
                (hgw_mem _ (e_d j).2).1 hmem)
          · rw [hsP2, hsP2] at hxy'
            exact False.elim (Set.disjoint_left.mp hBip.disjoint
              (hBip.symm.mem_of_mem_adj (hgz_mem _ (e_d i).2).1.2 hxy')
              (hgz_mem _ (e_d j).2).1.2)
    let φ₀ : (T.induce S_seed).Copy Gᶜ :=
      ⟨⟨φ₀_fun, hφ₀_adj⟩, hseedImg_inj.comp e_seed.symm.injective⟩
    let Z_set : Set W := Set.range fun i : Fin d ↦ gz (e_d i).1
    let L_rem : Set W := L₂ \ Z_set
    let S_full : Set W := (L_remᶜ : Set W)
    have hZ_sub_I₂ : Z_set ⊆ I₂ := by rintro _ ⟨i, rfl⟩; exact (hgz_mem _ (e_d i).2).1.2
    have hZ_ncard : Z_set.ncard = d := by
      have hinj : Function.Injective fun i : Fin d ↦ gz (e_d i).1 := fun i j h ↦
        e_d.injective (Subtype.ext (hgz_inj (e_d i).2 (e_d j).2 h))
      rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
    have hS_full_tree : (T.induce S_full).IsTree :=
      IsTree.induce_compl_of_subset_leafSet hT.isTree
        (Set.sdiff_subset.trans (treeLeavesInPart₂_subset_leafSet T I₂))
        ⟨c, fun h ↦ hc_not_L h.1⟩
    have hS_full_card : S_full.ncard ≤ 3 * t₁ := by
      have hsub : S_full ⊆ (L₂ᶜ : Set W) ∪ Z_set := fun w hw ↦ by
        simp only [S_full, L_rem, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union] at hw ⊢; tauto
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h2 := Set.ncard_union_le (L₂ᶜ : Set W) Z_set
      have h3 := ncard_compl_treeLeavesInPart₂_le hT.isTree hBip hcov hc₁ hc₂ ht₁ hT.pos_right
      dsimp only [L₂] at h1 h2 h3; omega
    have hS_seed_sub : S_seed ⊆ S_full := by
      rintro _ ⟨a, rfl⟩ hL
      cases a with
      | none => exact hc_not_L hL.1
      | some p =>
        rcases p with ⟨k, i⟩; rcases h_fin3 k with rfl | rfl | rfl
        · rw [hsP0] at hL
          exact hgw_ne_c (e_d i).1 (e_d i).2
            (hL.1.1.eq_of_adj (h𝒜_sub (e_d i).2).1.symm (hgw_adj _ (e_d i).2)).symm
        · rw [hsP1] at hL
          exact Set.disjoint_left.mp hBip.disjoint (hseedPt_I₁ i) hL.1.2
        · rw [hsP2] at hL
          exact hL.2 ⟨i, rfl⟩
    let target : W → Set (Fin n) := fun w ↦
      if w ∈ I₁ then (C : Set (Fin n)) else (D : Set (Fin n))
    have hφ₀_side : ∀ x : S_seed, φ₀ x ∈ target x.1 := by
      intro x
      have hx : x = e_seed (e_seed.symm x) := (e_seed.apply_symm_apply x).symm
      rw [hx]; change φ₀_fun (e_seed _) ∈ target (seedPt _); rw [hφ₀_apply]
      generalize e_seed.symm x = a
      cases a with
      | none =>
        change v ∈ target c
        simp only [target, hc_I₁, ↓reduceIte, Finset.mem_coe, hvC]
      | some p =>
        rcases p with ⟨k, i⟩; rcases h_fin3 k with rfl | rfl | rfl
        · rw [hsP0, hsI0]
          have hxI₂ := hBip.mem_of_mem_adj hc_I₁ (h𝒜_sub (e_d i).2).1
          have hx1 : (e_d i).1 ∉ I₁ := fun h ↦ Set.disjoint_left.mp hBip.disjoint h hxI₂
          simp only [target, hx1, ↓reduceIte, Finset.mem_coe,
            (Finset.mem_inter.mp (hMD_sub (e_MD i).2)).2]
        · rw [hsP1, hsI1]
          simp only [target, hseedPt_I₁ i, ↓reduceIte, Finset.mem_coe,
            (Finset.mem_erase.mp (Finset.mem_inter.mp (hw_img_mem i)).2).2]
        · rw [hsP2, hsI2]
          have hxI₂ := (hgz_mem _ (e_d i).2).1.2
          have hx1 : gz (e_d i).1 ∉ I₁ := fun h ↦ Set.disjoint_left.mp hBip.disjoint h hxI₂
          simp only [target, hx1, ↓reduceIte, Finset.mem_coe,
            (Finset.mem_inter.mp (e_ND i).2).2]
    obtain ⟨φ, hφ_ext, hφ_t⟩ := exists_extend_forest_copy_greedy hT.isTree
      hS_seed_tree hS_full_tree hS_seed_sub φ₀ target
      (fun w ⟨hwS, hw_not_seed⟩ p hpS hpw u hu₀ hu_not ↦ by
        have hLHS : {x : S_seed | φ₀ x ∈ target w}.ncard +
            {x ∈ (S_full \ S_seed) \ {w} | ¬ Disjoint (target x) (target w)}.ncard ≤
            2 * S_full.ncard := by
          have h1 : {x : S_seed | φ₀ x ∈ target w}.ncard ≤ S_full.ncard := by
            have := Set.ncard_le_ncard (Set.subset_univ {x : S_seed | φ₀ x ∈ target w})
              (Set.toFinite _)
            rw [Set.ncard_univ, Nat.card_coe_set_eq] at this
            exact this.trans (Set.ncard_le_ncard hS_seed_sub (Set.toFinite _))
          have h2 : {x ∈ (S_full \ S_seed) \ {w} | ¬ Disjoint (target x) (target w)}.ncard ≤
              S_full.ncard := Set.ncard_le_ncard (fun x hx ↦ hx.1.1.1) (Set.toFinite _)
          omega
        have hu_prev : u ∈ target p := by
          by_cases hp_seed : p ∈ S_seed
          · have h1 := hu₀ hp_seed; change u = φ₀ ⟨p, hp_seed⟩ at h1
            rw [h1]; exact hφ₀_side ⟨p, hp_seed⟩
          · exact hu_not hp_seed
        by_cases hwI₁ : w ∈ I₁
        · have hpI₂ : p ∈ I₂ := hBip.mem_of_mem_adj hwI₁ hpw.symm
          have hp_not1 : p ∉ I₁ := fun h ↦ Set.disjoint_left.mp hBip.disjoint h hpI₂
          have huD : u ∈ D := by simpa [target, hp_not1] using hu_prev
          have hRHS : t₂ - 2 * t₁ ≤ (Gᶜ.neighborSet u ∩ target w).ncard := by
            have hsub_u : ((Gᶜ.neighborFinset u ∩ C : Finset (Fin n)) : Set (Fin n)) ⊆
                Gᶜ.neighborSet u ∩ target w := fun z hz ↦ by
              simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hz
              refine ⟨hz.1, ?_⟩; simpa [target, hwI₁] using hz.2
            exact (hDdeg u huD).1.trans
              (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub_u (Set.toFinite _))
          omega
        · have hwI₂ : w ∈ I₂ := (Set.eq_univ_iff_forall.mp hcov w).resolve_left hwI₁
          have hpI₁ : p ∈ I₁ := hBip.symm.mem_of_mem_adj hwI₂ hpw.symm
          have huC : u ∈ C := by simpa [target, hpI₁] using hu_prev
          have hRHS : t₂ - 2 * t₁ ≤ (Gᶜ.neighborSet u ∩ target w).ncard := by
            have hsub_u : ((Gᶜ.neighborFinset u ∩ D : Finset (Fin n)) : Set (Fin n)) ⊆
                Gᶜ.neighborSet u ∩ target w := fun z hz ↦ by
              simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hz
              refine ⟨hz.1, ?_⟩; simpa [target, hwI₁] using hz.2
            exact (hCdeg u huC).1.trans
              (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub_u (Set.toFinite _))
          omega)
    have hφ_side : ∀ x : S_full, φ x ∈ target x.1 := fun x ↦ by
      by_cases hx_seed : x.1 ∈ S_seed
      · have h1 := hφ_ext ⟨x.1, hx_seed⟩
        have h2 : φ x = φ₀ ⟨x.1, hx_seed⟩ := h1
        rw [h2]; exact hφ₀_side ⟨x.1, hx_seed⟩
      · exact hφ_t x hx_seed
    have hall := (exists_extend_tree_copy_of_hall hBip Set.sdiff_subset φ).mpr
    refine ⟨(hall ?_).choose⟩
    rintro ⟨L', hL'sub, ⟨ℓ₀, hℓ₀⟩, hlt⟩
    let U : Set (Fin n) :=
      {z : Fin n | ∃ p : S_full, (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ Gᶜ.Adj (φ p) z}
    let P_U : Set S_full := Set.preimage φ U
    change U.ncard < L'.ncard + P_U.ncard at hlt
    by_cases h_c : ∃ ℓ ∈ L', T.Adj ℓ c
    · have hφc : φ ⟨c, hS_seed_sub ⟨none, rfl⟩⟩ = v := by
        have h1 := hφ_ext (e_seed none)
        have h2 : φ ⟨c, hS_seed_sub ⟨none, rfl⟩⟩ = φ₀ (e_seed none) := h1
        rw [h2]; change φ₀_fun (e_seed none) = v; rw [hφ₀_apply]
      let A : Set (Fin n) := (M_D_all : Set (Fin n))
      let S_I₂ : Set S_full := {x : S_full | x.1 ∈ I₂}
      let S_I₁ : Set S_full := {x : S_full | x.1 ∈ I₁}
      let B : Set (Fin n) := (U ∩ (D : Set (Fin n))) ∩ ((φ : S_full → Fin n) '' S_I₂)
      have hA_sub : A ⊆ U ∩ (D : Set (Fin n)) := by
        intro z hz
        simp only [A, Finset.mem_coe, M_D_all, Finset.mem_inter, mem_neighborFinset] at hz
        obtain ⟨ℓ, hℓL', hℓc⟩ := h_c
        exact ⟨⟨⟨c, hS_seed_sub ⟨none, rfl⟩⟩, ⟨ℓ, hℓL', hℓc⟩, hφc.symm ▸ hz.1⟩, hz.2⟩
      have hB_sub : B ⊆ U ∩ (D : Set (Fin n)) := Set.inter_subset_left
      have hA_ncard : t₂ - d ≤ A.ncard := by
        dsimp only [A]; rw [Set.ncard_coe_finset]; exact hMD_all_ge
      have hZ_sub_SI₂ : Subtype.val '' S_I₂ = I₂ \ L_rem := by
        ext w; exact ⟨fun ⟨x, hx₂, hxw⟩ ↦ ⟨hxw ▸ hx₂, hxw ▸ x.2⟩,
          fun ⟨hw₂, hwS⟩ ↦ ⟨⟨w, hwS⟩, hw₂, rfl⟩⟩
      have hSI₂_ncard : (S_I₂).ncard = (I₂ \ L_rem).ncard := by
        rw [← Set.ncard_image_of_injective S_I₂ Subtype.val_injective, hZ_sub_SI₂]
      have hZ_sub_Sfull : Z_set ⊆ S_full := fun z hz hL ↦ hL.2 hz
      let Z_sub : Set S_full := {x : S_full | x.1 ∈ Z_set}
      have hZsub_sub : Z_sub ⊆ S_I₂ := fun x hx ↦ hZ_sub_I₂ hx
      have hZsub_ncard : Z_sub.ncard = d := by
        have himg : Subtype.val '' Z_sub = Z_set := Set.ext fun w ↦
          ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx, fun hw ↦ ⟨⟨w, hZ_sub_Sfull hw⟩, hw, rfl⟩⟩
        rw [← Set.ncard_image_of_injective Z_sub Subtype.val_injective, himg, hZ_ncard]
      have hAB_inter : (A ∩ B).ncard ≤ S_I₂.ncard - d := by
        have hsub_img : A ∩ B ⊆ (φ : S_full → Fin n) '' (S_I₂ \ Z_sub) := by
          rintro u ⟨huA, _, ⟨x, hxI₂, rfl⟩⟩
          refine ⟨x, ⟨hxI₂, fun hxZ ↦ ?_⟩, rfl⟩
          obtain ⟨i, hi_eq⟩ := hxZ
          have hx_eq : x = ⟨(e_seed (some (2, i))).1,
              hS_seed_sub (e_seed (some (2, i))).2⟩ := Subtype.ext hi_eq.symm
          have hval : φ x = (e_ND i).1 := by
            have h1 := hφ_ext (e_seed (some (2, i)))
            have h2 : φ x = φ₀ (e_seed (some (2, i))) := hx_eq ▸ h1
            rw [h2]; change φ₀_fun (e_seed (some (2, i))) = (e_ND i).1
            rw [hφ₀_apply]; exact hsI2 i
          have huA' : φ x ∈ M_D_all := by simpa [A] using huA
          exact ((Gᶜ.mem_neighborFinset v _).mp (Finset.mem_inter.mp (hval ▸ huA')).1).2
            ((G.mem_neighborFinset v _).mp (Finset.mem_inter.mp (e_ND i).2).1)
        have hsdiff := Set.ncard_sdiff_add_ncard_of_subset hZsub_sub (Set.toFinite S_I₂)
        have himg_card : ((φ : S_full → Fin n) '' (S_I₂ \ Z_sub)).ncard =
            (S_I₂ \ Z_sub).ncard := Set.ncard_image_of_injective (S_I₂ \ Z_sub) φ.injective
        have hle := Set.ncard_le_ncard hsub_img (Set.toFinite _)
        omega
      have hUD_ge : L'.ncard + B.ncard ≤ (U ∩ (D : Set (Fin n))).ncard := by
        have h1 := Set.ncard_le_ncard (Set.union_subset hA_sub hB_sub) (Set.toFinite _)
        have h2 := Set.ncard_union_add_ncard_inter A B (Set.toFinite A) (Set.toFinite B)
        have h3 : L_rem.ncard + (I₂ \ L_rem).ncard = t₂ := by
          rw [add_comm]
          exact (Set.ncard_sdiff_add_ncard_of_subset
            (Set.sdiff_subset.trans Set.inter_subset_right) (Set.toFinite I₂)).trans hc₂
        have hL'L : L'.ncard ≤ L_rem.ncard := Set.ncard_le_ncard hL'sub (Set.toFinite L_rem)
        have hS_I₂_ge : d ≤ S_I₂.ncard :=
          hZsub_ncard ▸ Set.ncard_le_ncard hZsub_sub (Set.toFinite S_I₂)
        omega
      have hpre_le : P_U.ncard ≤ (U ∩ (C : Set (Fin n))).ncard + B.ncard := by
        have hsplit_P : (P_U ∩ S_I₁).ncard + (P_U ∩ S_I₂).ncard = P_U.ncard := by
          have hdisj : Disjoint (P_U ∩ S_I₁) (P_U ∩ S_I₂) := Set.disjoint_left.mpr fun x h1 h2 ↦
            Set.disjoint_left.mp hBip.disjoint h1.2 h2.2
          have hunion : (P_U ∩ S_I₁) ∪ (P_U ∩ S_I₂) = P_U := by
            ext x; simp only [Set.mem_union, Set.mem_inter_iff, S_I₁, S_I₂, Set.mem_ofPred_eq]
            refine ⟨fun h ↦ h.elim And.left And.left, fun hxP ↦ ?_⟩
            rcases Set.eq_univ_iff_forall.mp hcov x.1 with h1 | h2
            exacts [Or.inl ⟨hxP, h1⟩, Or.inr ⟨hxP, h2⟩]
          rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]
        have hP1 : (P_U ∩ S_I₁).ncard ≤ (U ∩ (C : Set (Fin n))).ncard := by
          rw [← Set.ncard_image_of_injective (P_U ∩ S_I₁) φ.injective]
          refine Set.ncard_le_ncard ?_ (Set.toFinite _)
          rintro _ ⟨x, ⟨hxU, hxI₁⟩, rfl⟩
          refine ⟨hxU, ?_⟩
          have hxs : φ x ∈ if x.1 ∈ I₁ then (C : Set (Fin n)) else (D : Set (Fin n)) :=
            hφ_side x
          rwa [ite_eq_left_iff.mpr fun h ↦ absurd (show x.1 ∈ I₁ from hxI₁) h] at hxs
        have hP2 : (P_U ∩ S_I₂).ncard ≤ B.ncard := by
          rw [← Set.ncard_image_of_injective (P_U ∩ S_I₂) φ.injective]
          refine Set.ncard_le_ncard ?_ (Set.toFinite _)
          rintro _ ⟨x, ⟨hxU, hxI₂⟩, rfl⟩
          refine ⟨⟨hxU, ?_⟩, ⟨x, hxI₂, rfl⟩⟩
          have hx1 : x.1 ∉ I₁ := fun h ↦ Set.disjoint_left.mp hBip.disjoint h hxI₂
          have hxs : φ x ∈ if x.1 ∈ I₁ then (C : Set (Fin n)) else (D : Set (Fin n)) :=
            hφ_side x
          rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hx1] at hxs
        omega
      have hU_split := bdeg_ncard_inter_add_compl hpart.1 hpart.2.1 U
      omega
    · push Not at h_c
      have hℓ₀L₂ : ℓ₀ ∈ L₂ := (hL'sub hℓ₀).1
      let p₀ : S_full := ⟨leafParent T ℓ₀, fun hp ↦
        Set.disjoint_left.mp hBip.disjoint (leafParent_mem_part₁ hBip hℓ₀L₂.1 hℓ₀L₂.2) hp.1.2⟩
      have hℓ₀p₀ : T.Adj ℓ₀ p₀.1 := adj_leafParent_of_isLeaf hℓ₀L₂.1
      have hp₀C : φ p₀ ∈ C := by
        have hxs : φ p₀ ∈ if p₀.1 ∈ I₁ then (C : Set (Fin n)) else (D : Set (Fin n)) :=
          hφ_side p₀
        rwa [ite_eq_left_iff.mpr fun h ↦
          absurd (leafParent_mem_part₁ hBip hℓ₀L₂.1 hℓ₀L₂.2) h] at hxs
      have hU_ge : t₂ - 2 * t₁ ≤ U.ncard := by
        have hsub : ((Gᶜ.neighborFinset (φ p₀) ∩ D : Finset (Fin n)) : Set (Fin n)) ⊆ U := by
          intro z hz; simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hz
          exact ⟨p₀, ⟨ℓ₀, hℓ₀, hℓ₀p₀⟩, hz.1⟩
        exact (hCdeg (φ p₀) hp₀C).1.trans
          (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
      have hL'_lt : (L'.ncard : ℝ) < (3 / 4 : ℝ) * (t₂ : ℝ) := by
        have hc_sub : T.neighborSet c ∩ L₂ ⊆ L₂ \ L' := fun ℓ hℓ ↦
          ⟨hℓ.2, fun hℓL' ↦ h_c ℓ hℓL' hℓ.1.symm⟩
        have h1 := Set.ncard_le_ncard hc_sub (Set.toFinite _)
        have h2 := Set.ncard_sdiff_add_ncard_of_subset
          (hL'sub.trans Set.sdiff_subset) (Set.toFinite L₂)
        have h3 : (t₂ : ℝ) / 4 < ((T.neighborSet c ∩ L₂).ncard : ℝ) := isTreeCenter_iff.mp hc_center
        have h4 : L₂.ncard ≤ t₂ := hc₂ ▸ Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite I₂)
        dsimp only [L₂] at h1 h2 h3 h4
        have h5_nat : (T.neighborSet c ∩ treeLeavesInPart₂ T I₂).ncard + L'.ncard ≤ t₂ := by omega
        have h5 : ((T.neighborSet c ∩ treeLeavesInPart₂ T I₂).ncard : ℝ) +
            (L'.ncard : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h5_nat
        linarith
      have hpre_le : P_U.ncard ≤ 3 * t₁ :=
        (bdeg_ncard_preimage_le φ U).trans hS_full_card
      have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
      have hU_nat : t₂ ≤ U.ncard + 2 * t₁ := by omega
      have hU_real : (t₂ : ℝ) ≤ (U.ncard : ℝ) + 2 * (t₁ : ℝ) := by exact_mod_cast hU_nat
      have hpre_real : (P_U.ncard : ℝ) ≤ 3 * (t₁ : ℝ) := by exact_mod_cast hpre_le
      have hlt_real : (U.ncard : ℝ) < (L'.ncard : ℝ) + (P_U.ncard : ℝ) := by exact_mod_cast hlt
      linarith

end BoundedDegCenter

end Papers.arxiv_2606_11410
