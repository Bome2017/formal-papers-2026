module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Zhou, Hua Sun, "On the Computation
   Rate of All-Reduce", arXiv:2602.22482 (v1), https://arxiv.org/abs/2602.22482. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22482.Model
public import Papers.arxiv_2602_22482.TreesAndLP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pipelined Reduce-and-Broadcast Achievability and LP Lower Bound

Streamlined pipelined All-Reduce protocol on any rooted MAC-BC network achieving rate
$L / (2(K - 1) + L - 1) \to 1$, parallel family composition of protocols, rational floor
approximation of feasible linear program weights, and Theorem 2 ($\underline{R} \le R^*$).

## Main declarations

- `Papers.arxiv_2602_22482.pipelinedMACBCProtocol`: causal zero-error pipelined
  Reduce-and-Broadcast protocol on any `RootedMACBC` network over `K ≥ 2` nodes computing `L` sum
  instances in `2 * (K - 1) + L - 1` network uses.
- `Papers.arxiv_2602_22482.rootedMACBC_rate_achievable`,
  `Papers.arxiv_2602_22482.one_le_maxComputationRate_rootedMACBC`: achievability of rate
  $L / (2(K - 1) + L - 1)$ and $R^* \ge 1$ on every rooted MAC-BC network.
- `Papers.arxiv_2602_22482.AllReduceProtocol.replicate`,
  `Papers.arxiv_2602_22482.AllReduceProtocol.sumFamily`: parallel replication and finite-family
  superposition of All-Reduce protocols.
- `Papers.arxiv_2602_22482.lpObjective_le_maxComputationRate`,
  `Papers.arxiv_2602_22482.lpLowerBound_le_maxComputationRate`: Theorem 2 (`main.tex:355`),
  establishing $\underline{R} \le R^*$ for every network with $K \ge 2$ nodes.

## Source correspondence

Corresponds to Section 3.2 (streamlined pipelined Reduce-and-Broadcast construction and
Theorem 2, `main.tex:355–366`) of `arXiv:2602.22482v1`.

## Formalization Notes

None.
-/

public section

open Finset BigOperators

namespace Papers.arxiv_2602_22482

/-! ### 1. Subtree Partition and Subtree-Sum Identity on Rooted MAC Trees -/

section SubtreeSum

private lemma mac_depth_iterate_le {V : Type*} (T : RootedMACTree V) (u : V) (m : ℕ) :
    T.depth (T.parent^[m] u) ≤ T.depth u := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    by_cases hv : T.parent^[m] u = T.root
    · have h1 : T.depth (T.parent (T.parent^[m] u)) = T.depth (T.parent^[m] u) := by
        rw [hv, T.parent_root]
      omega
    · have hstep := T.depth_parent_add_one hv
      omega

private noncomputable def macSubtree {V : Type*} [Fintype V]
    (T : RootedMACTree V) (i : V) : Finset V := by
  classical exact Finset.univ.filter fun u ↦ ∃ m : ℕ, T.parent^[m] u = i

private noncomputable def macChildren {V : Type*} [Fintype V]
    (T : RootedMACTree V) (i : V) : Finset V := by
  classical exact Finset.univ.filter fun c ↦ c ≠ T.root ∧ T.parent c = i

private lemma mem_macSubtree {V : Type*} [Fintype V] {T : RootedMACTree V} {u i : V} :
    u ∈ macSubtree T i ↔ ∃ m : ℕ, T.parent^[m] u = i := by
  classical
  simp [macSubtree]

private lemma mem_macChildren {V : Type*} [Fintype V] {T : RootedMACTree V} {c i : V} :
    c ∈ macChildren T i ↔ c ≠ T.root ∧ T.parent c = i := by
  classical
  simp [macChildren]

private lemma self_mem_macSubtree {V : Type*} [Fintype V] (T : RootedMACTree V) (i : V) :
    i ∈ macSubtree T i :=
  mem_macSubtree.mpr ⟨0, rfl⟩

private lemma macSubtree_root {V : Type*} [Fintype V] (T : RootedMACTree V) :
    macSubtree T T.root = Finset.univ := by
  ext u
  simp [mem_macSubtree, T.reaches_root u]

private lemma macSubtree_disjoint_aux {V : Type*} [Fintype V] (T : RootedMACTree V) {i c₁ c₂ : V}
    (hc₁ : c₁ ∈ macChildren T i) (hc₂ : c₂ ∈ macChildren T i) (hne : c₁ ≠ c₂)
    {u : V} (hu₁ : u ∈ macSubtree T c₁) (hu₂ : u ∈ macSubtree T c₂) : False := by
  obtain ⟨m₁, hm₁⟩ := mem_macSubtree.mp hu₁
  obtain ⟨m₂, hm₂⟩ := mem_macSubtree.mp hu₂
  obtain ⟨hc₁_ne, hc₁_p⟩ := mem_macChildren.mp hc₁
  obtain ⟨hc₂_ne, hc₂_p⟩ := mem_macChildren.mp hc₂
  rcases le_total m₁ m₂ with h12 | h21
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
    cases d with
    | zero => exact hne (hm₁.symm.trans hm₂)
    | succ d' =>
      rw [Nat.add_comm m₁ (d' + 1), Function.iterate_add_apply, hm₁,
        Function.iterate_succ_apply, hc₁_p] at hm₂
      have hle := mac_depth_iterate_le T i d'
      rw [hm₂] at hle
      have hstep := T.depth_parent_add_one hc₂_ne
      rw [hc₂_p] at hstep
      omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h21
    cases d with
    | zero => exact hne (hm₁.symm.trans hm₂)
    | succ d' =>
      rw [Nat.add_comm m₂ (d' + 1), Function.iterate_add_apply, hm₂,
        Function.iterate_succ_apply, hc₂_p] at hm₁
      have hle := mac_depth_iterate_le T i d'
      rw [hm₁] at hle
      have hstep := T.depth_parent_add_one hc₁_ne
      rw [hc₁_p] at hstep
      omega

private lemma macSubtree_disjoint {V : Type*} [Fintype V] (T : RootedMACTree V) (i : V) :
    (macChildren T i : Set V).PairwiseDisjoint (macSubtree T) := by
  intro c₁ hc₁ c₂ hc₂ hne
  change Disjoint (macSubtree T c₁) (macSubtree T c₂)
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  exact macSubtree_disjoint_aux T hc₁ hc₂ hne hu₁ hu₂

private lemma macSubtree_erase_eq_biUnion {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedMACTree V) (i : V) :
    (macSubtree T i).erase i = (macChildren T i).biUnion (macSubtree T) := by
  ext u
  simp only [Finset.mem_erase, Finset.mem_biUnion, mem_macSubtree, mem_macChildren]
  constructor
  · rintro ⟨hui, m, hm⟩
    have hex : ∃ k : ℕ, T.parent^[k] u = i := ⟨m, hm⟩
    let m₀ := Nat.find hex
    have hm₀ : T.parent^[m₀] u = i := Nat.find_spec hex
    have hm₀_ne : m₀ ≠ 0 := by
      intro h0
      rw [h0, Function.iterate_zero_apply] at hm₀
      exact hui hm₀
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_ne
    refine ⟨T.parent^[m'] u, ⟨?_, ?_⟩, m', rfl⟩
    · intro hroot
      have hir : i = T.root := by
        rw [← hm₀, hm', Function.iterate_succ_apply', hroot, T.parent_root]
      have hle : m₀ ≤ m' := Nat.find_le (hroot.trans hir.symm)
      omega
    · rw [← Function.iterate_succ_apply' T.parent m' u, ← hm']
      exact hm₀
  · rintro ⟨c, ⟨hc_ne, hc_p⟩, m, hm⟩
    refine ⟨?_, m + 1, ?_⟩
    · rintro rfl
      have hle := mac_depth_iterate_le T u m
      rw [hm] at hle
      have hstep := T.depth_parent_add_one hc_ne
      rw [hc_p] at hstep
      omega
    · rw [Function.iterate_succ_apply', hm, hc_p]

private noncomputable def macSubtreeSum {V : Type*} [Fintype V] (T : RootedMACTree V)
    {F : Type*} [AddCommMonoid F] {L : ℕ} (W : V → Fin L → F) (i : V) (ℓ : Fin L) : F :=
  ∑ u ∈ macSubtree T i, W u ℓ

private lemma macSubtreeSum_eq {V : Type*} [Fintype V] (T : RootedMACTree V)
    {F : Type*} [AddCommMonoid F] {L : ℕ} (W : V → Fin L → F) (i : V) (ℓ : Fin L) :
    macSubtreeSum T W i ℓ = W i ℓ + ∑ c ∈ macChildren T i, macSubtreeSum T W c ℓ := by
  classical
  rw [macSubtreeSum, ← Finset.add_sum_erase _ _ (self_mem_macSubtree T i),
    macSubtree_erase_eq_biUnion, Finset.sum_biUnion (macSubtree_disjoint T i)]
  rfl

private lemma macSubtreeSum_root {V : Type*} [Fintype V] (T : RootedMACTree V)
    {F : Type*} [AddCommMonoid F] {L : ℕ} (W : V → Fin L → F) (ℓ : Fin L) :
    macSubtreeSum T W T.root ℓ = ∑ u : V, W u ℓ := by
  rw [macSubtreeSum, macSubtree_root]

end SubtreeSum

/-! ### 2. Pipelined Reduce-and-Broadcast Protocol on Rooted MAC-BC Networks -/

section PipelinedProtocol

private def macChan {V : Type*} [DecidableEq V] (T : RootedMACBC V) {u v : V}
    (h : 0 < T.macTree.toNetwork.bw u v) : Fin (T.toNetwork.bw u v) :=
  Fin.castAdd (T.bcTree.toNetwork.bw u v) ⟨0, h⟩

private def bcChan {V : Type*} [DecidableEq V] (T : RootedMACBC V) {u v : V}
    (h : 0 < T.bcTree.toNetwork.bw u v) : Fin (T.toNetwork.bw u v) :=
  Fin.natAdd (T.macTree.toNetwork.bw u v) ⟨0, h⟩

private lemma macChan_eq {V : Type*} [DecidableEq V] (T : RootedMACBC V) {u v : V}
    (h : 0 < T.macTree.toNetwork.bw u v) :
    macChan T h = Fin.castAdd (T.bcTree.toNetwork.bw u v) ⟨0, h⟩ :=
  rfl

private lemma bcChan_eq {V : Type*} [DecidableEq V] (T : RootedMACBC V) {u v : V}
    (h : 0 < T.bcTree.toNetwork.bw u v) :
    bcChan T h = Fin.natAdd (T.macTree.toNetwork.bw u v) ⟨0, h⟩ :=
  rfl

private noncomputable def macSend {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedMACBC V) (F : Type*) [AddCommGroup F] (L : ℕ)
    (t : Fin (2 * (Fintype.card V - 1) + L - 1)) (i : V)
    (wi : Fin L → F)
    (hist : Fin t.val → ∀ k : V, Fin (T.toNetwork.bw k i) → F)
    (j : V) : Fin (T.macTree.toNetwork.bw i j) → F := fun _ ↦
  if hi : i = T.macTree.root then 0
  else if hj : j = T.macTree.parent i then
    let d := T.macTree.depth i
    if hle : Fintype.card V - 1 - d ≤ t.val then
      if hlt : t.val - (Fintype.card V - 1 - d) < L then
        let ℓ : Fin L := ⟨t.val - (Fintype.card V - 1 - d), hlt⟩
        wi ℓ + ∑ c ∈ (macChildren T.macTree i).attach,
          have hc := mem_macChildren.mp c.2
          have hs : ℓ.val + (Fintype.card V - 1 - T.macTree.depth c.1) < t.val := by
            have h1 := T.macTree.depth_parent_add_one hc.1
            have h2 := T.macTree.depth_lt_card c.1
            rw [hc.2] at h1
            dsimp only [ℓ, d]
            omega
          have hbw : 0 < T.macTree.toNetwork.bw c.1 i :=
            ((T.macTree.toNetwork_bw_eq_one_iff c.1 i).mpr ⟨hc.1, hc.2.symm⟩) ▸ Nat.one_pos
          hist ⟨ℓ.val + (Fintype.card V - 1 - T.macTree.depth c.1), hs⟩ c.1 (macChan T hbw)
      else 0
    else 0
  else 0

private noncomputable def bcSend {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedMACBC V) (hK : 2 ≤ Fintype.card V)
    (F : Type*) [AddCommGroup F] (L : ℕ)
    (t : Fin (2 * (Fintype.card V - 1) + L - 1)) (i : V)
    (wi : Fin L → F)
    (hist : Fin t.val → ∀ k : V, Fin (T.toNetwork.bw k i) → F)
    (_j : V) : Fin (T.bcTree.toNetwork.bw i _j) → F := fun _ ↦
  if hi : i = T.bcTree.root then
    if hle : Fintype.card V - 1 ≤ t.val then
      if hlt : t.val - (Fintype.card V - 1) < L then
        let ℓ : Fin L := ⟨t.val - (Fintype.card V - 1), hlt⟩
        wi ℓ + ∑ c ∈ (macChildren T.macTree T.macTree.root).attach,
          have hc := mem_macChildren.mp c.2
          have hs : ℓ.val + (Fintype.card V - 1 - T.macTree.depth c.1) < t.val := by
            have h1 := T.macTree.depth_parent_add_one hc.1
            rw [hc.2, T.macTree.depth_root] at h1
            dsimp only [ℓ]
            omega
          have hbw : 0 < T.macTree.toNetwork.bw c.1 i :=
            ((T.macTree.toNetwork_bw_eq_one_iff c.1 i).mpr
              ⟨hc.1, by rw [hc.2, hi, T.same_root]⟩) ▸ Nat.one_pos
          hist ⟨ℓ.val + (Fintype.card V - 1 - T.macTree.depth c.1), hs⟩ c.1 (macChan T hbw)
      else 0
    else 0
  else
    if ht : 0 < t.val then
      have hbw : 0 < T.bcTree.toNetwork.bw (T.bcTree.parent i) i := by
        rw [T.bcTree.toNetwork_bw_parent hi]
        exact Nat.one_pos
      hist ⟨t.val - 1, Nat.sub_lt ht Nat.one_pos⟩ (T.bcTree.parent i) (bcChan T hbw)
    else 0

private noncomputable def pipelinedDecode {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedMACBC V) (hK : 2 ≤ Fintype.card V)
    (F : Type*) [AddCommGroup F] (L : ℕ)
    (i : V) (wi : Fin L → F)
    (hist : Fin (2 * (Fintype.card V - 1) + L - 1) → ∀ k : V, Fin (T.toNetwork.bw k i) → F)
    (ℓ : Fin L) : F :=
  if hi : i = T.bcTree.root then
    wi ℓ + ∑ c ∈ (macChildren T.macTree T.macTree.root).attach,
      have hc := mem_macChildren.mp c.2
      have hs : ℓ.val + (Fintype.card V - 1 - T.macTree.depth c.1) <
          2 * (Fintype.card V - 1) + L - 1 := by
        have h1 := T.macTree.depth_parent_add_one hc.1
        rw [hc.2, T.macTree.depth_root] at h1
        have hℓ := ℓ.isLt
        omega
      have hbw : 0 < T.macTree.toNetwork.bw c.1 i :=
        ((T.macTree.toNetwork_bw_eq_one_iff c.1 i).mpr
          ⟨hc.1, by rw [hc.2, hi, T.same_root]⟩) ▸ Nat.one_pos
      hist ⟨ℓ.val + (Fintype.card V - 1 - T.macTree.depth c.1), hs⟩ c.1 (macChan T hbw)
  else
    have hs : ℓ.val + (Fintype.card V - 2) + T.bcTree.depth i <
        2 * (Fintype.card V - 1) + L - 1 := by
      have h1 := T.bcTree.depth_lt_card i
      have hℓ := ℓ.isLt
      omega
    have hbw : 0 < T.bcTree.toNetwork.bw (T.bcTree.parent i) i := by
      rw [T.bcTree.toNetwork_bw_parent hi]
      exact Nat.one_pos
    hist ⟨ℓ.val + (Fintype.card V - 2) + T.bcTree.depth i, hs⟩ (T.bcTree.parent i) (bcChan T hbw)

/-- Causal zero-error pipelined Reduce-and-Broadcast All-Reduce protocol on any rooted MAC-BC
network `T` over `K ≥ 2` nodes computing `L ≥ 1` sum instances in `2 * (K - 1) + L - 1`
network uses. -/
noncomputable def pipelinedMACBCProtocol {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedMACBC V) (hK : 2 ≤ Fintype.card V)
    (F : Type*) [AddCommGroup F] (L : ℕ) (_hL : 0 < L) :
    AllReduceProtocol T.toNetwork F L (2 * (Fintype.card V - 1) + L - 1) where
  encode t i wi hist j :=
    Fin.addCases (macSend T F L t i wi hist j) (bcSend T hK F L t i wi hist j)
  decode := pipelinedDecode T hK F L
  correct W i := by
    let enc : ∀ (t : Fin (2 * (Fintype.card V - 1) + L - 1)) (i : V),
        (Fin L → F) →
        (Fin t.val → ∀ k : V, Fin (T.toNetwork.bw k i) → F) →
        ∀ j : V, Fin (T.toNetwork.bw i j) → F :=
      fun t i wi hist j ↦
        Fin.addCases (macSend T F L t i wi hist j) (bcSend T hK F L t i wi hist j)
    have hmac : ∀ (t : ℕ) (ht : t < 2 * (Fintype.card V - 1) + L - 1)
        (u v : V) (hu : u ≠ T.macTree.root) (hv : v = T.macTree.parent u)
        (ℓ : Fin L),
        t = ℓ.val + (Fintype.card V - 1 - T.macTree.depth u) →
        ∀ hbw : 0 < T.macTree.toNetwork.bw u v,
        tx T.toNetwork enc W t ht u v (macChan T hbw) =
        macSubtreeSum T.macTree W u ℓ := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht u v hu hv ℓ ht_eq hbw
        rw [tx_eq T.toNetwork enc W t ht u v]
        dsimp only [enc]
        rw [macChan_eq, Fin.addCases_left]
        dsimp only [macSend]
        have hd := T.macTree.depth_lt_card u
        have hle : Fintype.card V - 1 - T.macTree.depth u ≤ t := by omega
        have hlt : t - (Fintype.card V - 1 - T.macTree.depth u) < L := by omega
        split_ifs with h1
        · exact absurd h1 hu
        · have hℓ : (⟨t - (Fintype.card V - 1 - T.macTree.depth u), hlt⟩ : Fin L) = ℓ :=
            Fin.ext (by dsimp only; omega)
          trans W u ℓ +
            ∑ c ∈ (macChildren T.macTree u).attach, macSubtreeSum T.macTree W c.1 ℓ
          · congr 1
            · exact congrArg (W u) hℓ
            · refine Finset.sum_congr rfl fun c _ ↦ ?_
              have hc := mem_macChildren.mp c.2
              have h1' := T.macTree.depth_parent_add_one hc.1
              have h2' := T.macTree.depth_lt_card c.1
              rw [hc.2] at h1'
              have hs :
                  ↑(⟨t - (Fintype.card V - 1 - T.macTree.depth u), hlt⟩ : Fin L) +
                    (Fintype.card V - 1 - T.macTree.depth c.1) < t := by
                dsimp only; omega
              exact ih _ hs (hs.trans ht) c.1 u hc.1 hc.2.symm ℓ (by dsimp only; omega) _
          · rw [Finset.sum_attach (macChildren T.macTree u)
              (fun c ↦ macSubtreeSum T.macTree W c ℓ), ← macSubtreeSum_eq]
    have hbc : ∀ (t : ℕ) (ht : t < 2 * (Fintype.card V - 1) + L - 1)
        (u v : V) (hv : v ≠ T.bcTree.root) (hu : u = T.bcTree.parent v)
        (ℓ : Fin L),
        t = ℓ.val + (Fintype.card V - 2) + T.bcTree.depth v →
        ∀ hbw : 0 < T.bcTree.toNetwork.bw u v,
        tx T.toNetwork enc W t ht u v (bcChan T hbw) =
        ∑ k : V, W k ℓ := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht u v hv hu ℓ ht_eq hbw
        rw [tx_eq T.toNetwork enc W t ht u v]
        dsimp only [enc]
        rw [bcChan_eq, Fin.addCases_right]
        dsimp only [bcSend]
        split_ifs with hu_root hle hlt htpos
        · have hdv : T.bcTree.depth v = 1 := by
            have h1 := T.bcTree.depth_parent_add_one hv
            rw [← hu, hu_root, T.bcTree.depth_root] at h1
            omega
          have hℓ : (⟨t - (Fintype.card V - 1), hlt⟩ : Fin L) = ℓ :=
            Fin.ext (by dsimp only; omega)
          trans W u ℓ +
            ∑ c ∈ (macChildren T.macTree T.macTree.root).attach,
              macSubtreeSum T.macTree W c.1 ℓ
          · congr 1
            · exact congrArg (W u) hℓ
            · refine Finset.sum_congr rfl fun c _ ↦ ?_
              have hc := mem_macChildren.mp c.2
              have h1 := T.macTree.depth_parent_add_one hc.1
              rw [hc.2, T.macTree.depth_root] at h1
              have hs :
                  ↑(⟨t - (Fintype.card V - 1), hlt⟩ : Fin L) +
                    (Fintype.card V - 1 - T.macTree.depth c.1) < t := by
                dsimp only; omega
              exact hmac _ (hs.trans ht) c.1 u hc.1
                (by rw [hc.2, hu_root, T.same_root]) ℓ (by dsimp only; omega) _
          · rw [Finset.sum_attach (macChildren T.macTree T.macTree.root)
              (fun c ↦ macSubtreeSum T.macTree W c ℓ),
              hu_root, ← T.same_root, ← macSubtreeSum_eq, macSubtreeSum_root]
        · have hdv : T.bcTree.depth v = 1 := by
            have h1 := T.bcTree.depth_parent_add_one hv
            rw [← hu, hu_root, T.bcTree.depth_root] at h1
            omega
          omega
        · have hdv : T.bcTree.depth v = 1 := by
            have h1 := T.bcTree.depth_parent_add_one hv
            rw [← hu, hu_root, T.bcTree.depth_root] at h1
            omega
          omega
        · have hdu : 1 ≤ T.bcTree.depth u := by
            have h1 := T.bcTree.depth_parent_add_one hu_root
            omega
          have hdv : T.bcTree.depth u + 1 = T.bcTree.depth v := by
            have h1 := T.bcTree.depth_parent_add_one hv
            rw [← hu] at h1
            exact h1
          exact ih (t - 1) (Nat.sub_lt htpos Nat.one_pos)
            ((Nat.sub_lt htpos Nat.one_pos).trans ht)
            (T.bcTree.parent u) u hu_root rfl ℓ (by omega) _
        · have hdu : 1 ≤ T.bcTree.depth u := by
            have h1 := T.bcTree.depth_parent_add_one hu_root
            omega
          have hdv : T.bcTree.depth u + 1 = T.bcTree.depth v := by
            have h1 := T.bcTree.depth_parent_add_one hv
            rw [← hu] at h1
            exact h1
          omega
    ext ℓ
    change pipelinedDecode T hK F L i (W i)
      (fun t k ↦ tx T.toNetwork enc W t.val t.isLt k i) ℓ = ∑ k : V, W k ℓ
    dsimp only [pipelinedDecode]
    split_ifs with hi
    · trans W i ℓ +
        ∑ c ∈ (macChildren T.macTree T.macTree.root).attach,
          macSubtreeSum T.macTree W c.1 ℓ
      · congr 1
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hc := mem_macChildren.mp c.2
        exact hmac _ _ c.1 i hc.1 (by rw [hc.2, hi, T.same_root]) ℓ rfl _
      · rw [Finset.sum_attach (macChildren T.macTree T.macTree.root)
          (fun c ↦ macSubtreeSum T.macTree W c ℓ),
          hi, ← T.same_root, ← macSubtreeSum_eq, macSubtreeSum_root]
    · exact hbc _ _ (T.bcTree.parent i) i hi rfl ℓ rfl _

/-- For any rooted MAC-BC network `T` on `K ≥ 2` nodes and any `L ≥ 1`, the rate
`L / (2 * (K - 1) + L - 1)` is achievable. -/
theorem rootedMACBC_rate_achievable {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedMACBC V) (hK : 2 ≤ Fintype.card V)
    (F : Type*) [Field F] (L : ℕ) (hL : 0 < L) :
    (L : ℝ) / ((2 * (Fintype.card V - 1) + L - 1 : ℕ) : ℝ) ∈
      achievableRates T.toNetwork F :=
  ⟨L, 2 * (Fintype.card V - 1) + L - 1, by omega,
    ⟨pipelinedMACBCProtocol T hK F L hL⟩, rfl⟩

private lemma exists_ne_of_two_le_card {V : Type*} [Fintype V] (hK : 2 ≤ Fintype.card V) :
    ∃ i₀ j₀ : V, j₀ ≠ i₀ := by
  classical
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hcard : 0 < (Finset.univ.erase i₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
    omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hcard
  exact ⟨i₀, j₀, (Finset.mem_erase.mp hj₀).1⟩

private lemma achievableRates_bddAbove {V : Type*} [Fintype V]
    (N : Network V) (hK : 2 ≤ Fintype.card V) (F : Type*) [Field F] [Finite F] :
    BddAbove (achievableRates N F) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨i₀, j₀, hne⟩ := exists_ne_of_two_le_card hK
  refine ⟨(N.totalBw : ℝ), ?_⟩
  rintro r ⟨L, n, hn, ⟨P⟩, rfl⟩
  have hφ : Function.Injective (fun (v : Fin L → F) (t : Fin n) (k : V) ↦
      tx N P.encode (fun k ℓ ↦ if k = j₀ then v ℓ else 0) t.val t.isLt k i₀) := by
    intro v₁ v₂ hv
    let W₁ : V → Fin L → F := fun k ℓ ↦ if k = j₀ then v₁ ℓ else 0
    let W₂ : V → Fin L → F := fun k ℓ ↦ if k = j₀ then v₂ ℓ else 0
    have hWi : W₁ i₀ = W₂ i₀ := by
      ext ℓ
      simp [W₁, W₂, hne.symm]
    have hv' :
        (fun (t : Fin n) (k : V) ↦ tx N P.encode W₁ t.val t.isLt k i₀) =
        (fun (t : Fin n) (k : V) ↦ tx N P.encode W₂ t.val t.isLt k i₀) := hv
    have hdec :
        P.decode i₀ (W₁ i₀) (fun (t : Fin n) (k : V) ↦ tx N P.encode W₁ t.val t.isLt k i₀) =
        P.decode i₀ (W₂ i₀) (fun (t : Fin n) (k : V) ↦ tx N P.encode W₂ t.val t.isLt k i₀) := by
      rw [hWi, hv']
    rw [P.correct W₁ i₀, P.correct W₂ i₀] at hdec
    ext ℓ
    have hℓ := congrFun hdec ℓ
    simpa [W₁, W₂] using hℓ
  have hcard := Fintype.card_le_of_injective _ hφ
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi,
    Finset.prod_pow_eq_pow_sum, ← pow_mul] at hcard
  have hpow : L ≤ (∑ k : V, N.bw k i₀) * n :=
    (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hcard
  have hbw_le : (∑ k : V, N.bw k i₀) ≤ N.totalBw := by
    rw [Network.totalBw_def]
    exact Finset.sum_le_sum fun k _ ↦
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  have hL_le : L ≤ N.totalBw * n := hpow.trans (Nat.mul_le_mul_right n hbw_le)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn_pos]
  exact_mod_cast hL_le

/-- Every rooted MAC-BC network on `K ≥ 2` nodes has maximum computation rate at least `1`
(obtained by letting the pipeline block length `L → ∞`). -/
theorem one_le_maxComputationRate_rootedMACBC {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedMACBC V) (hK : 2 ≤ Fintype.card V)
    (F : Type*) [Field F] [Finite F] :
    1 ≤ maxComputationRate T.toNetwork F := by
  by_contra hlt
  push Not at hlt
  set r := maxComputationRate T.toNetwork F
  have hr_nonneg : 0 ≤ r := maxComputationRate_nonneg T.toNetwork F
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (r * (2 * (Fintype.card V : ℝ) - 3) / (1 - r))
  set L := max 1 L₀
  have hL : 0 < L := lt_of_lt_of_le Nat.one_pos (le_max_left 1 L₀)
  have hL_real : r * (2 * (Fintype.card V : ℝ) - 3) / (1 - r) < (L : ℝ) :=
    hL₀.trans_le (Nat.cast_le.mpr (le_max_right 1 L₀))
  have h1r : 0 < 1 - r := sub_pos.mpr hlt
  have hmul : r * (2 * (Fintype.card V : ℝ) - 3) < (1 - r) * (L : ℝ) :=
    (div_lt_iff₀' h1r).mp hL_real
  set n := 2 * (Fintype.card V - 1) + L - 1
  have hn_pos : 0 < n := by omega
  have hn_cast : (n : ℝ) = (L : ℝ) + (2 * (Fintype.card V : ℝ) - 3) := by
    have hnat : n + 3 = L + 2 * Fintype.card V := by omega
    have hcast : ((n + 3 : ℕ) : ℝ) = ((L + 2 * Fintype.card V : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    push_cast at hcast
    linarith
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hr_lt : r < (L : ℝ) / (n : ℝ) := by
    rw [lt_div_iff₀ hn_real_pos, hn_cast]
    linarith
  have hr_le : (L : ℝ) / (n : ℝ) ≤ r :=
    le_csSup (achievableRates_bddAbove T.toNetwork hK F)
      (rootedMACBC_rate_achievable T hK F L hL)
  exact lt_irrefl r (hr_lt.trans_le hr_le)

end PipelinedProtocol

/-! ### 3. Parallel Family Composition and Theorem 2 -/

section LinearProgramAchievability

instance Network.instAddCommMonoid (V : Type*) : AddCommMonoid (Network V) where
  zero := 0
  add := (· + ·)
  add_assoc N₁ N₂ N₃ := by ext i j; exact Nat.add_assoc _ _ _
  zero_add N := by ext i j; exact Nat.zero_add _
  add_zero N := by ext i j; exact Nat.add_zero _
  add_comm N₁ N₂ := by ext i j; exact Nat.add_comm _ _
  nsmul n N := n • N
  nsmul_zero N := by ext i j; exact Nat.zero_mul _
  nsmul_succ n N := by ext i j; simp [Nat.succ_mul]

private lemma network_nsmul_bw {V : Type*} (c : ℕ) (N : Network V) (i j : V) :
    (c • N).bw i j = c * N.bw i j := rfl

private lemma network_sum_bw {V ι : Type*} (s : Finset ι) (M : ι → Network V) (i j : V) :
    (∑ z ∈ s, M z).bw i j = ∑ z ∈ s, (M z).bw i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert z s hz ih => simp [hz, ih]

private def allReduceZero {V : Type*} [Fintype V] (N : Network V)
    (F : Type*) [AddCommMonoid F] (n : ℕ) : AllReduceProtocol N F 0 n where
  encode _ _ _ _ _ _ := 0
  decode _ _ _ ℓ := Fin.elim0 ℓ
  correct _ _ := funext fun ℓ ↦ Fin.elim0 ℓ

private def allReduceCastL {V : Type*} [Fintype V] {N : Network V}
    {F : Type*} [AddCommMonoid F] {L₁ L₂ n : ℕ} (h : L₁ = L₂)
    (P : AllReduceProtocol N F L₁ n) : AllReduceProtocol N F L₂ n :=
  h ▸ P

/-- Parallel replication of an `n`-slot protocol `P` on `N` `k` times yields an `n`-slot
protocol on `k • N` computing `k * L` sum instances. -/
def AllReduceProtocol.replicate {V : Type*} [Fintype V] {N : Network V}
    {F : Type*} [AddCommMonoid F] {L n : ℕ} (k : ℕ)
    (P : AllReduceProtocol N F L n) : AllReduceProtocol (k • N) F (k * L) n :=
  match k with
  | 0 => allReduceCastL (zero_mul L).symm (allReduceZero (0 • N) F n)
  | k + 1 =>
    allReduceCastL (Nat.succ_mul k L).symm
      (((AllReduceProtocol.replicate k P).parallel P).mono fun i j ↦ by
        simp [Nat.succ_mul])

private def allReduceSumFin {V : Type*} [Fintype V]
    {F : Type*} [AddCommMonoid F] (n : ℕ) :
    ∀ (m : ℕ) (M : Fin m → Network V) (L : Fin m → ℕ),
      (∀ z : Fin m, AllReduceProtocol (M z) F (L z) n) →
      AllReduceProtocol (∑ z : Fin m, M z) F (∑ z : Fin m, L z) n
  | 0, _, _, _ =>
    allReduceCastL Finset.sum_empty.symm
      ((allReduceZero 0 F n).mono fun i j ↦ by simp)
  | m + 1, M, L, P =>
    have ih := allReduceSumFin n m (fun z ↦ M z.castSucc) (fun z ↦ L z.castSucc)
      fun z ↦ P z.castSucc
    have hpar := ih.parallel (P (Fin.last m))
    have hnet : (∑ z : Fin m, M z.castSucc) + M (Fin.last m) ≤ ∑ z : Fin (m + 1), M z :=
      fun i j ↦ by rw [Fin.sum_univ_castSucc]
    allReduceCastL (Fin.sum_univ_castSucc L).symm (hpar.mono hnet)

/-- Parallel family composition: combining protocols `P z` on networks `M z` across a finite
index type `ι` via `AllReduceProtocol.parallel` and `AllReduceProtocol.mono` yields a protocol on
`∑ z, M z` computing `∑ z, L z` sum instances in the same number of slots `n`. -/
noncomputable def AllReduceProtocol.sumFamily {V ι : Type*} [Fintype V] [Fintype ι]
    (M : ι → Network V) {F : Type*} [AddCommMonoid F] (L : ι → ℕ) (n : ℕ)
    (P : ∀ z : ι, AllReduceProtocol (M z) F (L z) n) :
    AllReduceProtocol (∑ z : ι, M z) F (∑ z : ι, L z) n :=
  let e := Fintype.equivFin ι
  have hL : (∑ z : Fin (Fintype.card ι), L (e.symm z)) = ∑ z : ι, L z :=
    e.symm.sum_comp L
  have hM : (∑ z : Fin (Fintype.card ι), M (e.symm z)) ≤ ∑ z : ι, M z := fun i j ↦ by
    rw [e.symm.sum_comp M]
  allReduceCastL hL
    ((allReduceSumFin n (Fintype.card ι) (fun z ↦ M (e.symm z)) (fun z ↦ L (e.symm z))
      fun z ↦ P (e.symm z)).mono hM)

private lemma floor_family_le_smul {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} {lam : RootedMACBC V → ℝ} (hlam : IsLPFeasible N lam) (D : ℕ) :
    (∑ z : RootedMACBC V, Nat.floor ((D : ℝ) * lam z) • z.toNetwork) ≤ D • N := by
  intro i j
  rw [network_sum_bw]
  simp_rw [network_nsmul_bw]
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  calc
    (∑ z : RootedMACBC V, (Nat.floor ((D : ℝ) * lam z) : ℝ) * (z.toNetwork.bw i j : ℝ))
      ≤ ∑ z : RootedMACBC V, ((D : ℝ) * lam z) * (z.toNetwork.bw i j : ℝ) := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (Nat.floor_le (mul_nonneg (Nat.cast_nonneg D) (hlam.1 z)))
            (Nat.cast_nonneg _)
    _ = (D : ℝ) * ∑ z : RootedMACBC V, lam z * (z.toNetwork.bw i j : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          ring
    _ ≤ (D : ℝ) * (N.bw i j : ℝ) :=
          mul_le_mul_of_nonneg_left (hlam.2 i j) (Nat.cast_nonneg D)

private noncomputable def floorFamilyProtocol {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hK : 2 ≤ Fintype.card V) (F : Type*) [AddCommGroup F]
    {lam : RootedMACBC V → ℝ} (hlam : IsLPFeasible N lam)
    {D L : ℕ} (hD : 0 < D) (hL : 0 < L) :
    AllReduceProtocol N F (L * ∑ z : RootedMACBC V, Nat.floor ((D : ℝ) * lam z))
      (D * (2 * (Fintype.card V - 1) + L - 1)) :=
  let a : RootedMACBC V → ℕ := fun z ↦ Nat.floor ((D : ℝ) * lam z)
  let n := 2 * (Fintype.card V - 1) + L - 1
  let Pfam := AllReduceProtocol.sumFamily (fun z ↦ a z • z.toNetwork) (fun z ↦ a z * L) n
    fun z ↦ (pipelinedMACBCProtocol z hK F L hL).replicate (a z)
  have hL_eq : (∑ z : RootedMACBC V, a z * L) = L * ∑ z : RootedMACBC V, a z := by
    rw [← Finset.sum_mul, mul_comm]
  ((allReduceCastL hL_eq Pfam).mono (floor_family_le_smul hlam D)).timeExpand D hD

private lemma floor_family_rate_achievable {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hK : 2 ≤ Fintype.card V) (F : Type*) [Field F]
    {lam : RootedMACBC V → ℝ} (hlam : IsLPFeasible N lam)
    {D L : ℕ} (hD : 0 < D) (hL : 0 < L) :
    ((L * ∑ z : RootedMACBC V, Nat.floor ((D : ℝ) * lam z) : ℕ) : ℝ) /
      ((D * (2 * (Fintype.card V - 1) + L - 1) : ℕ) : ℝ) ∈
      achievableRates N F := by
  have hn : 0 < 2 * (Fintype.card V - 1) + L - 1 := by omega
  exact ⟨L * ∑ z : RootedMACBC V, Nat.floor ((D : ℝ) * lam z),
    D * (2 * (Fintype.card V - 1) + L - 1), Nat.mul_pos hD hn,
    ⟨floorFamilyProtocol hK F hlam hD hL⟩, rfl⟩

/-- Every LP-feasible weight assignment `lam` on a network `N` with `K ≥ 2` nodes achieves
objective value `lpObjective lam ≤ maxComputationRate N F`. -/
theorem lpObjective_le_maxComputationRate {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hK : 2 ≤ Fintype.card V) (F : Type*) [Field F]
    (hbdd : BddAbove (achievableRates N F)) {lam : RootedMACBC V → ℝ}
    (hlam : IsLPFeasible N lam) :
    lpObjective lam ≤ maxComputationRate N F := by
  rcases le_or_gt (lpObjective lam) 0 with hle | _
  · exact hle.trans (maxComputationRate_nonneg N F)
  by_contra hlt
  push Not at hlt
  set R := maxComputationRate N F
  set S := lpObjective lam
  have hR_nonneg : 0 ≤ R := maxComputationRate_nonneg N F
  set Z := Fintype.card (RootedMACBC V)
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (2 * (Z : ℝ) / (S - R))
  set D := max 1 D₀
  have hD : 0 < D := lt_of_lt_of_le Nat.one_pos (le_max_left 1 D₀)
  have hD_real_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hD_gt : 2 * (Z : ℝ) / (S - R) < (D : ℝ) :=
    hD₀.trans_le (Nat.cast_le.mpr (le_max_right 1 D₀))
  have hZD : (Z : ℝ) / (D : ℝ) < (S - R) / 2 := by
    have hSR : 0 < S - R := sub_pos.mpr hlt
    have hmul : 2 * (Z : ℝ) < (D : ℝ) * (S - R) := (div_lt_iff₀ hSR).mp hD_gt
    rw [div_lt_div_iff₀ hD_real_pos two_pos]
    linarith
  set S₁ := S - (Z : ℝ) / (D : ℝ)
  have hRS₁ : R < S₁ := by
    dsimp only [S₁]
    linarith
  have hS₁R : 0 < S₁ - R := sub_pos.mpr hRS₁
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (R * (2 * (Fintype.card V : ℝ) - 3) / (S₁ - R))
  set L := max 1 L₀
  have hL : 0 < L := lt_of_lt_of_le Nat.one_pos (le_max_left 1 L₀)
  have hL_gt : R * (2 * (Fintype.card V : ℝ) - 3) / (S₁ - R) < (L : ℝ) :=
    hL₀.trans_le (Nat.cast_le.mpr (le_max_right 1 L₀))
  have hL_mul : R * (2 * (Fintype.card V : ℝ) - 3) < (S₁ - R) * (L : ℝ) :=
    (div_lt_iff₀' hS₁R).mp hL_gt
  set n := 2 * (Fintype.card V - 1) + L - 1
  have hn : 0 < n := by omega
  have hn_cast : (n : ℝ) = (L : ℝ) + (2 * (Fintype.card V : ℝ) - 3) := by
    have hnat : n + 3 = L + 2 * Fintype.card V := by omega
    have hcast : ((n + 3 : ℕ) : ℝ) = ((L + 2 * Fintype.card V : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    push_cast at hcast
    linarith
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hR_lt_prod : R < S₁ * ((L : ℝ) / (n : ℝ)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hn_real_pos, hn_cast]
    linarith
  let a : RootedMACBC V → ℕ := fun z ↦ Nat.floor ((D : ℝ) * lam z)
  have hfloor_sum : S * (D : ℝ) - (Z : ℝ) ≤ ∑ z : RootedMACBC V, (a z : ℝ) := by
    have hterm : ∀ z : RootedMACBC V, (D : ℝ) * lam z - 1 ≤ (a z : ℝ) := fun z ↦ by
      linarith [Nat.lt_floor_add_one ((D : ℝ) * lam z)]
    have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦ hterm z
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at hsum
    rw [mul_comm S (D : ℝ)]
    exact hsum
  have hS₁_le : S₁ ≤ (∑ z : RootedMACBC V, (a z : ℝ)) / (D : ℝ) := by
    rw [le_div_iff₀ hD_real_pos]
    dsimp only [S₁]
    rw [sub_mul, div_mul_cancel₀ _ hD_real_pos.ne']
    exact hfloor_sum
  have hLn_nonneg : 0 ≤ (L : ℝ) / (n : ℝ) :=
    div_nonneg (Nat.cast_nonneg L) (Nat.cast_nonneg n)
  have hprod_le :
      S₁ * ((L : ℝ) / (n : ℝ)) ≤
      ((L * ∑ z : RootedMACBC V, a z : ℕ) : ℝ) / ((D * n : ℕ) : ℝ) := by
    have heq :
        ((∑ z : RootedMACBC V, (a z : ℝ)) / (D : ℝ)) * ((L : ℝ) / (n : ℝ)) =
        ((L * ∑ z : RootedMACBC V, a z : ℕ) : ℝ) / ((D * n : ℕ) : ℝ) := by
      push_cast
      ring
    rw [← heq]
    exact mul_le_mul_of_nonneg_right hS₁_le hLn_nonneg
  have hach_le :
      ((L * ∑ z : RootedMACBC V, a z : ℕ) : ℝ) / ((D * n : ℕ) : ℝ) ≤ R :=
    le_csSup hbdd (floor_family_rate_achievable hK F hlam hD hL)
  exact lt_irrefl R (hR_lt_prod.trans_le (hprod_le.trans hach_le))

/-- **Theorem 2**: For any communication network `N` on `K ≥ 2` nodes and any
finite field `F`, the linear programming lower bound `lpLowerBound N` satisfies
`lpLowerBound N ≤ maxComputationRate N F`. -/
theorem lpLowerBound_le_maxComputationRate {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (hK : 2 ≤ Fintype.card V) (F : Type*) [Field F] [Finite F] :
    lpLowerBound N ≤ maxComputationRate N F := by
  rw [lpLowerBound_def]
  refine csSup_le ⟨0, 0, zero_isLPFeasible N, by rw [lpObjective_def]; simp⟩ ?_
  rintro r ⟨lam, hlam, rfl⟩
  exact lpObjective_le_maxComputationRate hK F (achievableRates_bddAbove N hK F) hlam

end LinearProgramAchievability

end Papers.arxiv_2602_22482
