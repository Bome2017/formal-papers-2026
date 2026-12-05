module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, Louxin Zhang, "A Short
   Combinatorial Proof of the Pons-Batle Identity for Counting Tree-Child Networks",
   arXiv:2609.04979, https://arxiv.org/abs/2609.04979v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04979.EdgeInsertionSplit
public import Papers.arxiv_2609_04979.NetworkIso

/-!
# Isomorphism Rigidity and Lemma `lem:trace`

Proves isomorphism rigidity `mergeInsertNet_eq_of_iso` and `mergeInsertNet_eq_of_toTCNetwork_eq`
for the cross-edge insertion construction, along with the exact `TCNetwork` image count
`card_image_mergeInsertNet` (Section 3, `\label{lem:trace}` of Yu and Zhang, `arXiv:2609.04979`).
Re-exports `EdgeInsertionChoices`, `EdgeInsertionDigraph`, `EdgeInsertionNet`, and
`EdgeInsertionSplit`.
-/

public section

namespace Papers.arxiv_2609_04979

open Digraph Finset Function Relation
open BinaryPhylogeneticNetwork (isReticEdge_iff isTreeEdge_iff relabel_digraph relabel_leafOf)

section RigidityAndCount

private lemma suppressChain_map {W₁ W₂ : Type*} {D₁ : Digraph W₁} {D₂ : Digraph W₂}
    {s₁ : W₁ → Prop} {s₂ : W₂ → Prop} (ψ : D₁.Iso D₂) (hs : ∀ w, s₂ (ψ w) ↔ s₁ w) {u b : W₁}
    (h : suppressChain D₁ s₁ u b) : suppressChain D₂ s₂ (ψ u) (ψ b) := by
  rw [suppressChain_iff] at h ⊢; induction h with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (suppressStep_iff.mpr
      ⟨(hs _).mpr (suppressStep_iff.mp s).1, ψ.map_rel_iff.mpr (suppressStep_iff.mp s).2⟩)

private lemma suppressChain_iso_iff {W₁ W₂ : Type*} {D₁ : Digraph W₁} {D₂ : Digraph W₂}
    {s₁ : W₁ → Prop} {s₂ : W₂ → Prop} (ψ : D₁.Iso D₂) (hs : ∀ w, s₂ (ψ w) ↔ s₁ w) {u b : W₁} :
    suppressChain D₂ s₂ (ψ u) (ψ b) ↔ suppressChain D₁ s₁ u b :=
  ⟨fun h ↦ by
    have h' := suppressChain_map (ψ.symm : D₂.Iso D₁) (s₁ := s₂) (s₂ := s₁)
      (fun w ↦ (hs (ψ.symm w)).symm.trans (by rw [ψ.apply_symm_apply])) h
    rwa [ψ.symm_apply_apply, ψ.symm_apply_apply] at h',
   suppressChain_map ψ hs⟩

private lemma planted_suppress_fix {V₁' V₂' V₀ L_m L₀ L₁' L₂' : Type*}
    [Fintype V₁'] [Fintype V₂'] [Fintype V₀] [Fintype L_m] [Fintype L₀] [Fintype L₁']
    [Fintype L₂'] {N₁ : BinaryPhylogeneticNetwork V₁' L_m}
    {N₂ : BinaryPhylogeneticNetwork V₂' L_m} (φ : N₁.Iso N₂)
    {A : BinaryPhylogeneticNetwork V₀ L₀} (hTC : A.IsTreeChild) {S₁ : Set V₁'} {S₂ : Set V₂'}
    (hS : ∀ x, φ x ∈ S₂ ↔ x ∈ S₁) {r₁ : V₁'} {r₂ : V₂'} (hr : φ r₁ = r₂)
    {D₁ : Digraph (Option {x // x ∈ S₁})} {D₂ : Digraph (Option {x // x ∈ S₂})}
    {s₁ : Option {x // x ∈ S₁} → Prop} {s₂ : Option {x // x ∈ S₂} → Prop}
    [Fintype {z // ¬ s₁ z}] [Fintype {z // ¬ s₂ z}]
    {M₁ : BinaryPhylogeneticNetwork {z // ¬ s₁ z} L₁'}
    {M₂ : BinaryPhylogeneticNetwork {z // ¬ s₂ z} L₂'}
    (hD₁ : ∀ a b, D₁.Adj a b ↔ match a, b with
      | none, some y => y.1 = r₁ | some x, some y => N₁.digraph.Adj x.1 y.1 | _, none => False)
    (hD₂ : ∀ a b, D₂.Adj a b ↔ match a, b with
      | none, some y => y.1 = r₂ | some x, some y => N₂.digraph.Adj x.1 y.1 | _, none => False)
    (hd₁ : M₁.digraph = suppressDigraph D₁ s₁) (hd₂ : M₂.digraph = suppressDigraph D₂ s₂)
    (hs : ∀ w, s₂ (Option.map (fun x ↦ ⟨φ x.1, (hS x.1).mpr x.2⟩) w) ↔ s₁ w)
    {eL₁ : L₀ ≃ L₁'} {eL₂ : L₀ ≃ L₂'} (iso₁ : M₁.Iso (A.relabel eL₁))
    (iso₂ : M₂.Iso (A.relabel eL₂))
    (hleaf : ∀ a₀, Option.map (fun x : {x // x ∈ S₁} ↦ (⟨φ x.1, (hS x.1).mpr x.2⟩ :
      {x // x ∈ S₂})) (M₁.leafOf (eL₁ a₀)).1 = (M₂.leafOf (eL₂ a₀)).1)
    (x₁ : {z // ¬ s₁ z}) :
    iso₂.toDigraphIso ⟨Option.map (fun x ↦ ⟨φ x.1, (hS x.1).mpr x.2⟩) x₁.1,
      (hs x₁.1).not.mpr x₁.2⟩ = iso₁.toDigraphIso x₁ := by
  let e : {x // x ∈ S₁} ≃ {x // x ∈ S₂} :=
    { toFun := fun x ↦ ⟨φ x.1, (hS x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨φ.toDigraphIso.symm y.1,
        (hS _).mp (by simp [← φ.coe_toDigraphIso, y.2])⟩
      left_inv := fun x ↦ Subtype.ext (φ.toDigraphIso.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.toDigraphIso.apply_symm_apply y.1) }
  let ψ : D₁.Iso D₂ :=
    { toFun := Option.map e, invFun := Option.map e.symm
      left_inv := fun z ↦ by cases z <;> simp, right_inv := fun z ↦ by cases z <;> simp
      map_rel_iff' := fun {a b} ↦ by
        cases a <;> cases b <;> dsimp [Option.map] <;> rw [hD₁, hD₂]
        exacts [by rw [← hr]; exact φ.toDigraphIso.injective.eq_iff, φ.map_adj_iff _ _] }
  let φM : M₁.digraph.Iso M₂.digraph :=
    { toFun := fun w ↦ ⟨ψ w.1, (hs w.1).not.mpr w.2⟩
      invFun := fun w ↦ ⟨ψ.symm w.1, fun h ↦ w.2 (by
        have h' := (hs (ψ.symm w.1)).mpr h
        change s₂ (ψ (ψ.symm w.1)) at h'; rwa [ψ.apply_symm_apply] at h')⟩
      left_inv := fun w ↦ Subtype.ext (ψ.symm_apply_apply w.1)
      right_inv := fun w ↦ Subtype.ext (ψ.apply_symm_apply w.1)
      map_rel_iff' := fun {a b} ↦ by
        rw [hd₁, hd₂, suppressDigraph_adj_iff, suppressDigraph_adj_iff]
        refine ⟨fun ⟨u₂, ha₂, hu₂⟩ ↦ ?_, fun ⟨u₁, ha₁, hu₁⟩ ↦
          ⟨ψ u₁, ψ.map_rel_iff.mpr ha₁, (suppressChain_iso_iff ψ hs).mpr hu₁⟩⟩
        obtain ⟨u₁, rfl⟩ := ψ.surjective u₂
        exact ⟨u₁, ψ.map_rel_iff.mp ha₂, (suppressChain_iso_iff ψ hs).mp hu₂⟩ }
  let aut : A.Iso A :=
    { toDigraphIso :=
        { toFun := fun x ↦ iso₂.toDigraphIso (φM (iso₁.toDigraphIso.symm x))
          invFun := fun x ↦ iso₁.toDigraphIso (φM.symm (iso₂.toDigraphIso.symm x))
          left_inv := fun x ↦ by
            dsimp only
            rw [iso₂.toDigraphIso.symm_apply_apply, φM.symm_apply_apply,
              iso₁.toDigraphIso.apply_symm_apply]
          right_inv := fun x ↦ by
            dsimp only
            rw [iso₁.toDigraphIso.symm_apply_apply, φM.apply_symm_apply,
              iso₂.toDigraphIso.apply_symm_apply]
          map_rel_iff' := fun {a b} ↦ by
            change A.digraph.Adj (iso₂.toDigraphIso (φM (iso₁.toDigraphIso.symm a)))
              (iso₂.toDigraphIso (φM (iso₁.toDigraphIso.symm b))) ↔ A.digraph.Adj a b
            conv_lhs => rw [← relabel_digraph A eL₂]
            rw [iso₂.toDigraphIso.map_rel_iff, φM.map_rel_iff,
              iso₁.toDigraphIso.symm.map_rel_iff, relabel_digraph] }
      map_leafOf := fun a₀ ↦ by
        have h1 : iso₁.toDigraphIso.symm (A.leafOf a₀) = M₁.leafOf (eL₁ a₀) :=
          iso₁.toDigraphIso.symm_apply_eq.mpr
            (by rw [iso₁.map_leafOf, relabel_leafOf, Equiv.symm_apply_apply])
        change iso₂.toDigraphIso (φM (iso₁.toDigraphIso.symm (A.leafOf a₀))) = A.leafOf a₀
        rw [h1, show φM (M₁.leafOf (eL₁ a₀)) = M₂.leafOf (eL₂ a₀) from Subtype.ext (hleaf a₀),
          iso₂.map_leafOf, relabel_leafOf, Equiv.symm_apply_apply] }
  have hfix := BinaryPhylogeneticNetwork.Iso.eq_self_of_aut hTC aut (iso₁.toDigraphIso x₁)
  change iso₂.toDigraphIso (φM (iso₁.toDigraphIso.symm (iso₁.toDigraphIso x₁))) =
    iso₁.toDigraphIso x₁ at hfix
  rwa [iso₁.toDigraphIso.symm_apply_apply] at hfix

section BucketHelpers
variable {V₁ L₁ V₂ L₂ : Type*} [Fintype V₁] [Fintype L₁] [Fintype V₂] [Fintype L₂]
  [DecidableEq V₁] [DecidableEq V₂]

private lemma not_adj_subSrc_head {A_src : BinaryPhylogeneticNetwork V₁ L₁}
    {A_tgt : BinaryPhylogeneticNetwork V₂ L₂} {c : ℕ} {b : BucketPartition (TreeEdges A_src) c}
    {tc : TargetChoice (FreeTreeNodes A_tgt) c} {e : TreeEdges A_src} {x y : Fin c}
    {s : List (Fin c)} (hb : b.buckets e = x :: s) :
    ¬ (mergeInsertDigraph A_src A_tgt b tc).Adj (.subSrc y) (.subSrc x) := fun hadj ↦ by
  obtain ⟨e', l₁, l₂, hbk⟩ := (mergeInsertDigraph_adj_subSrc_subSrc A_src A_tgt b tc y x).mp hadj
  obtain rfl := b.eq_of_mem (r := x) (by rw [hbk]; simp) (by rw [hb]; simp); rw [hb] at hbk
  cases l₁ <;> simp only [List.nil_append, List.cons_append, List.cons.injEq] at hbk <;>
    exact (List.nodup_cons.mp (hb ▸ b.nodup _)).1 (by rw [hbk.2]; simp)

private lemma eq_of_subSrc_adj_subSrc {A_src : BinaryPhylogeneticNetwork V₁ L₁}
    {A_tgt : BinaryPhylogeneticNetwork V₂ L₂} {c : ℕ} (b : BucketPartition (TreeEdges A_src) c)
    (tc : TargetChoice (FreeTreeNodes A_tgt) c) {y₁ y₂ x : Fin c}
    (h₁ : (mergeInsertDigraph A_src A_tgt b tc).Adj (.subSrc y₁) (.subSrc x))
    (h₂ : (mergeInsertDigraph A_src A_tgt b tc).Adj (.subSrc y₂) (.subSrc x)) : y₁ = y₂ := by
  classical
  have hind := mergeInsertDigraph_inDegree_subSrc A_src A_tgt b tc x
  rw [Digraph.inDegree_eq_card_filter, Finset.card_eq_one] at hind; obtain ⟨z, hz⟩ := hind
  have hm : ∀ y, (mergeInsertDigraph A_src A_tgt b tc).Adj (.subSrc y) (.subSrc x) →
      MergeVert.subSrc y = z :=
    fun y hy ↦ Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  exact MergeVert.subSrc.inj ((hm y₁ h₁).trans (hm y₂ h₂).symm)

private lemma bucket_prefix_eq_of_adj_iff {A_src : BinaryPhylogeneticNetwork V₁ L₁}
    {A_tgt : BinaryPhylogeneticNetwork V₂ L₂} {c : ℕ}
    {b₁ b₂ : BucketPartition (TreeEdges A_src) c} {tc : TargetChoice (FreeTreeNodes A_tgt) c}
    (hadj : ∀ x y, (mergeInsertDigraph A_src A_tgt b₁ tc).Adj x y ↔
      (mergeInsertDigraph A_src A_tgt b₂ tc).Adj x y) {e : TreeEdges A_src} {x : Fin c} :
    ∀ (n : ℕ) (p₁ s₁ p₂ s₂ : List (Fin c)), p₁.length = n →
      b₁.buckets e = p₁ ++ x :: s₁ → b₂.buckets e = p₂ ++ x :: s₂ → p₁ = p₂ := by
  intro n; induction n generalizing x with
  | zero =>
    rintro (_ | ⟨_, _⟩) s₁ p₂ s₂ hlen h1 h2
    · cases p₂ using List.reverseRecOn with
      | nil => rfl
      | append_singleton p₂' y => exact (not_adj_subSrc_head h1 ((hadj _ _).mpr
          ((mergeInsertDigraph_adj_subSrc_subSrc A_src A_tgt b₂ tc y x).mpr
            ⟨e, p₂', s₂, by simpa [List.append_assoc] using h2⟩))).elim
    · simp at hlen
  | succ k ih =>
    intro p₁ s₁ p₂ s₂ hlen h1 h2; cases p₁ using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton p₁' y₁ => cases p₂ using List.reverseRecOn with
      | nil => exact (not_adj_subSrc_head h2 ((hadj _ _).mp
          ((mergeInsertDigraph_adj_subSrc_subSrc A_src A_tgt b₁ tc y₁ x).mpr
            ⟨e, p₁', s₁, by simpa [List.append_assoc] using h1⟩))).elim
      | append_singleton p₂' y₂ =>
        have ha1 := (mergeInsertDigraph_adj_subSrc_subSrc A_src A_tgt b₁ tc y₁ x).mpr
          ⟨e, p₁', s₁, by simpa [List.append_assoc] using h1⟩
        have ha2 := (mergeInsertDigraph_adj_subSrc_subSrc A_src A_tgt b₂ tc y₂ x).mpr
          ⟨e, p₂', s₂, by simpa [List.append_assoc] using h2⟩
        obtain rfl := eq_of_subSrc_adj_subSrc b₁ tc ha1 ((hadj _ _).mpr ha2)
        rw [ih p₁' (x :: s₁) p₂' (x :: s₂) (by simpa using hlen)
          (by simpa [List.append_assoc] using h1) (by simpa [List.append_assoc] using h2)]
end BucketHelpers

section MergeRigidity
variable {V₁ L₁ V₂ L₂ L : Type*} [Fintype V₁] [Fintype L₁] [Fintype V₂] [Fintype L₂] [Fintype L]
  [DecidableEq V₁] [DecidableEq V₂]

private lemma mergeInsertNet_eq_tgt_src_of_iso {A_src : BinaryPhylogeneticNetwork V₁ L₁}
    {A_tgt : BinaryPhylogeneticNetwork V₂ L₂} (hTC₁ : A_src.IsTreeChild)
    (hTC₂ : A_tgt.IsTreeChild) {eL : L₁ ⊕ L₂ ≃ L} {c : ℕ}
    {b₁ b₂ : BucketPartition (TreeEdges A_src) c} {tc₁ tc₂ : TargetChoice (FreeTreeNodes A_tgt) c}
    (φ : (mergeInsertNet A_src A_tgt eL b₁ tc₁).Iso (mergeInsertNet A_src A_tgt eL b₂ tc₂))
    (htgt : φ (mergeRootSplit A_src A_tgt eL b₁ tc₁).target =
      (mergeRootSplit A_src A_tgt eL b₂ tc₂).target)
    (hsrc : φ (mergeRootSplit A_src A_tgt eL b₁ tc₁).source =
      (mergeRootSplit A_src A_tgt eL b₂ tc₂).source) :
    (∀ v : {x : V₂ // x ≠ A_tgt.root}, φ (.tgt v) = .tgt v) ∧
      (∀ u : {x : V₁ // x ≠ A_src.root}, φ (.src u) = .src u) := by
  let N₁ := mergeInsertNet A_src A_tgt eL b₁ tc₁; let N₂ := mergeInsertNet A_src A_tgt eL b₂ tc₂
  let rs₁ := mergeRootSplit A_src A_tgt eL b₁ tc₁; let rs₂ := mergeRootSplit A_src A_tgt eL b₂ tc₂
  have hrs : rs₁.map φ = rs₂ := RootSplit.ext
    (by rw [RootSplit.map_target]; exact htgt) (by rw [RootSplit.map_source]; exact hsrc)
  have hTgtMem : ∀ x, φ x ∈ rs₂.tgtSet ↔ x ∈ rs₁.tgtSet := fun x ↦ hrs ▸ rs₁.mem_map_tgtSet_iff φ x
  have hSrcMem : ∀ x, φ x ∈ rs₂.srcSet ↔ x ∈ rs₁.srcSet := fun x ↦ hrs ▸ rs₁.mem_map_srcSet_iff φ x
  have hTC_N₁ := mergeInsertNet_isTreeChild A_src A_tgt eL b₁ tc₁ hTC₁ hTC₂
  have hTC_N₂ := mergeInsertNet_isTreeChild A_src A_tgt eL b₂ tc₂ hTC₁ hTC₂
  have hn := mergeInsertNet_two_le_card_taxa A_src A_tgt eL
  refine ⟨fun v ↦ ?_, fun u ↦ ?_⟩
  · have hsuppT : ∀ w, rs₂.tgtSupp (Option.map (fun x ↦ ⟨φ x.1, (hTgtMem _).mpr x.2⟩) w) ↔
        rs₁.tgtSupp w := fun
      | none => by simp [RootSplit.tgtSupp_none]
      | some a => by
        change rs₂.tgtSupp (some ⟨φ a.1, _⟩) ↔ rs₁.tgtSupp (some a)
        rw [RootSplit.tgtSupp_some, RootSplit.tgtSupp_some, φ.map_isReticNode_iff]; dsimp only
        exact and_congr_right fun _ ↦ ⟨fun ⟨u, hu⟩ ↦ let ⟨u', h'⟩ := φ.toDigraphIso.surjective u
          ⟨u', (rs₁.mem_map_crossEdge_iff φ u' a.1).mp (hrs ▸ h' ▸ hu)⟩,
          fun ⟨u, hu⟩ ↦ ⟨φ u, hrs ▸ (rs₁.mem_map_crossEdge_iff φ u a.1).mpr hu⟩⟩
    have hv₁ := (mergeRootSplit_tgtSet_iff A_src A_tgt eL b₁ tc₁ (.tgt v)).mpr (.inl ⟨v, rfl⟩)
    have hns₁ := not_tgtSupp_tgt A_src A_tgt eL b₁ tc₁ v hv₁
    let iso₁ := mergeRootSplit_tgtNetworkIso A_src A_tgt eL b₁ tc₁ hTC₁ hTC₂
    let iso₂ := mergeRootSplit_tgtNetworkIso A_src A_tgt eL b₂ tc₂ hTC₁ hTC₂
    have hfix := planted_suppress_fix φ hTC₂ hTgtMem htgt
      (fun a b ↦ by cases a <;> cases b <;> simp [rs₁])
      (fun a b ↦ by cases a <;> cases b <;> simp [rs₂])
      (RootSplit.tgtNetwork_digraph hTC_N₁ hn rs₁) (RootSplit.tgtNetwork_digraph hTC_N₂ hn rs₂)
      hsuppT iso₁ iso₂ (fun a₂ ↦ by
        rw [RootSplit.tgtNetwork_leafOf, RootSplit.tgtNetwork_leafOf]
        exact congrArg some (Subtype.ext (by
          change φ (N₁.leafOf ((mergeTgtTaxaEquiv A_src A_tgt eL b₁ tc₁).symm a₂)) =
            N₂.leafOf ((mergeTgtTaxaEquiv A_src A_tgt eL b₂ tc₂).symm a₂)
          rw [← φ.coe_toDigraphIso, φ.map_leafOf]; simp only [mergeTgtTaxaEquiv_symm_val]; rfl)))
      ⟨some ⟨.tgt v, hv₁⟩, hns₁⟩
    have hmem₂ : φ (.tgt v) ∈ rs₂.tgtSet := (hTgtMem _).mpr hv₁
    rcases (mergeRootSplit_tgtSet_iff A_src A_tgt eL b₂ tc₂ (φ (.tgt v))).mp hmem₂ with
      ⟨w, hw⟩ | ⟨r, hr⟩
    · have hwns := not_tgtSupp_tgt A_src A_tgt eL b₂ tc₂ w (hw ▸ hmem₂)
      have heq : (⟨some ⟨φ (.tgt v), hmem₂⟩, (hsuppT _).not.mpr hns₁⟩ :
          {z : Option {x // x ∈ rs₂.tgtSet} // ¬ rs₂.tgtSupp z}) =
          ⟨some ⟨.tgt w, hw ▸ hmem₂⟩, hwns⟩ := Subtype.ext (congrArg some (Subtype.ext hw))
      dsimp only [Option.map] at hfix
      rw [heq, iso₂.coe_toDigraphIso, iso₁.coe_toDigraphIso,
        mergeRootSplit_tgtNetworkIso_tgt, mergeRootSplit_tgtNetworkIso_tgt] at hfix
      exact hw.trans (congrArg MergeVert.tgt (Subtype.ext hfix))
    · exact (((hsuppT _).not.mpr hns₁) ((congrArg (fun x ↦ rs₂.tgtSupp (some x))
        (Subtype.ext hr) : _).mpr (tgtSupp_subTgt A_src A_tgt eL b₂ tc₂ r (hr ▸ hmem₂)))).elim
  · have hsuppS : ∀ w, rs₂.srcSupp (Option.map (fun x ↦ ⟨φ x.1, (hSrcMem _).mpr x.2⟩) w) ↔
        rs₁.srcSupp w := fun
      | none => by simp [RootSplit.srcSupp_none]
      | some a => by
        change rs₂.srcSupp (some ⟨φ a.1, _⟩) ↔ rs₁.srcSupp (some a)
        rw [RootSplit.srcSupp_some, RootSplit.srcSupp_some, φ.map_isTreeNode_iff]; dsimp only
        exact and_congr_right fun _ ↦ ⟨fun ⟨v, hv⟩ ↦ let ⟨v', h'⟩ := φ.toDigraphIso.surjective v
          ⟨v', (rs₁.mem_map_crossEdge_iff φ a.1 v').mp (hrs ▸ h' ▸ hv)⟩,
          fun ⟨v, hv⟩ ↦ ⟨φ v, hrs ▸ (rs₁.mem_map_crossEdge_iff φ a.1 v).mpr hv⟩⟩
    have hu₁ := (mergeRootSplit_srcSet_iff A_src A_tgt eL b₁ tc₁ (.src u)).mpr (.inl ⟨_, rfl⟩)
    have hns₁ := not_srcSupp_src A_src A_tgt eL b₁ tc₁ u hu₁
    let iso₁ := mergeRootSplit_srcNetworkIso A_src A_tgt eL b₁ tc₁ hTC₁ hTC₂
    let iso₂ := mergeRootSplit_srcNetworkIso A_src A_tgt eL b₂ tc₂ hTC₁ hTC₂
    have hfix := planted_suppress_fix φ hTC₁ hSrcMem hsrc
      (fun a b ↦ by cases a <;> cases b <;> simp [rs₁])
      (fun a b ↦ by cases a <;> cases b <;> simp [rs₂])
      (RootSplit.srcNetwork_digraph hTC_N₁ hn rs₁) (RootSplit.srcNetwork_digraph hTC_N₂ hn rs₂)
      hsuppS iso₁ iso₂ (fun a₁ ↦ by
        rw [RootSplit.srcNetwork_leafOf, RootSplit.srcNetwork_leafOf]
        exact congrArg some (Subtype.ext (by
          change φ (N₁.leafOf ((mergeSrcTaxaEquiv A_src A_tgt eL b₁ tc₁).symm a₁)) =
            N₂.leafOf ((mergeSrcTaxaEquiv A_src A_tgt eL b₂ tc₂).symm a₁)
          rw [← φ.coe_toDigraphIso, φ.map_leafOf]; simp only [mergeSrcTaxaEquiv_symm_val]; rfl)))
      ⟨some ⟨.src u, hu₁⟩, hns₁⟩
    have hmem₂ : φ (.src u) ∈ rs₂.srcSet := (hSrcMem _).mpr hu₁
    rcases (mergeRootSplit_srcSet_iff A_src A_tgt eL b₂ tc₂ (φ (.src u))).mp hmem₂ with
      ⟨w, hw⟩ | ⟨r, hr⟩
    · have hwns := not_srcSupp_src A_src A_tgt eL b₂ tc₂ w (hw ▸ hmem₂)
      have heq : (⟨some ⟨φ (.src u), hmem₂⟩, (hsuppS _).not.mpr hns₁⟩ :
          {z : Option {x // x ∈ rs₂.srcSet} // ¬ rs₂.srcSupp z}) =
          ⟨some ⟨.src w, hw ▸ hmem₂⟩, hwns⟩ := Subtype.ext (congrArg some (Subtype.ext hw))
      dsimp only [Option.map] at hfix
      rw [heq, iso₂.coe_toDigraphIso, iso₁.coe_toDigraphIso,
        mergeRootSplit_srcNetworkIso_src, mergeRootSplit_srcNetworkIso_src] at hfix
      exact hw.trans (congrArg MergeVert.src (Subtype.ext hfix))
    · exact (((hsuppS _).not.mpr hns₁) ((congrArg (fun x ↦ rs₂.srcSupp (some x))
        (Subtype.ext hr) : _).mpr (srcSupp_subSrc A_src A_tgt eL b₂ tc₂ r (hr ▸ hmem₂)))).elim

/-- Rigidity for `mergeInsertNet`: any root-split-preserving isomorphism between two merged
networks forces `c₁ = c₂`, `tc₁ = tc₂`, and `b₁ = b₂`. -/
theorem mergeInsertNet_eq_of_iso {A_src : BinaryPhylogeneticNetwork V₁ L₁}
    {A_tgt : BinaryPhylogeneticNetwork V₂ L₂}
    (hTC₁ : A_src.IsTreeChild) (hTC₂ : A_tgt.IsTreeChild)
    {eL : L₁ ⊕ L₂ ≃ L} {c₁ c₂ : ℕ} {b₁ : BucketPartition (TreeEdges A_src) c₁}
    {tc₁ : TargetChoice (FreeTreeNodes A_tgt) c₁} {b₂ : BucketPartition (TreeEdges A_src) c₂}
    {tc₂ : TargetChoice (FreeTreeNodes A_tgt) c₂}
    (φ : (mergeInsertNet A_src A_tgt eL b₁ tc₁).Iso (mergeInsertNet A_src A_tgt eL b₂ tc₂))
    (htgt : φ (mergeRootSplit A_src A_tgt eL b₁ tc₁).target =
      (mergeRootSplit A_src A_tgt eL b₂ tc₂).target)
    (hsrc : φ (mergeRootSplit A_src A_tgt eL b₁ tc₁).source =
      (mergeRootSplit A_src A_tgt eL b₂ tc₂).source) :
    c₁ = c₂ ∧ HEq tc₁ tc₂ ∧ HEq b₁ b₂ := by
  have hc : c₁ = c₂ := by
    have hret := φ.reticCount_eq
    rw [mergeInsertNet_reticCount, mergeInsertNet_reticCount] at hret; omega
  subst hc
  let N₁ := mergeInsertNet A_src A_tgt eL b₁ tc₁; let N₂ := mergeInsertNet A_src A_tgt eL b₂ tc₂
  let rs₁ := mergeRootSplit A_src A_tgt eL b₁ tc₁; let rs₂ := mergeRootSplit A_src A_tgt eL b₂ tc₂
  have hrs : rs₁.map φ = rs₂ := RootSplit.ext
    (by rw [RootSplit.map_target]; exact htgt) (by rw [RootSplit.map_source]; exact hsrc)
  obtain ⟨hTgt_fix, hSrc_fix⟩ := mergeInsertNet_eq_tgt_src_of_iso hTC₁ hTC₂ φ htgt hsrc
  have hw_fix : φ .w = .w := by
    conv_lhs => rw [← mergeInsertNet_rootChild A_src A_tgt eL b₁ tc₁]
    rw [φ.map_rootChild, mergeInsertNet_rootChild]
  have htoTgt : ∀ v : V₂, φ (toMergeTgt A_src A_tgt c₁ v) = toMergeTgt A_src A_tgt c₁ v :=
    fun v ↦ by by_cases hv : v = A_tgt.root <;> simp [toMergeTgt_def, hv, hw_fix, hTgt_fix]
  have hsubTgt : ∀ r₁ : Fin c₁, ∃ r₂ : Fin c₁, φ (.subTgt r₁) = .subTgt r₂ := fun r₁ ↦ by
    have hm : φ (.subTgt r₁) ∈ rs₂.tgtSet := (hrs ▸ rs₁.mem_map_tgtSet_iff φ _).mpr
      ((mergeRootSplit_tgtSet_iff A_src A_tgt eL b₁ tc₁ _).mpr (.inr ⟨r₁, rfl⟩))
    rcases (mergeRootSplit_tgtSet_iff A_src A_tgt eL b₂ tc₂ _).mp hm with ⟨w, hw⟩ | ⟨r₂, hr₂⟩
    · cases φ.toDigraphIso.injective (hw.trans (hTgt_fix w).symm)
    · exact ⟨r₂, hr₂⟩
  have hsubSrc : ∀ r₁ : Fin c₁, ∃ r₂ : Fin c₁, φ (.subSrc r₁) = .subSrc r₂ := fun r₁ ↦ by
    have hm : φ (.subSrc r₁) ∈ rs₂.srcSet := (hrs ▸ rs₁.mem_map_srcSet_iff φ _).mpr
      ((mergeRootSplit_srcSet_iff A_src A_tgt eL b₁ tc₁ _).mpr (.inr ⟨r₁, rfl⟩))
    rcases (mergeRootSplit_srcSet_iff A_src A_tgt eL b₂ tc₂ _).mp hm with ⟨w, hw⟩ | ⟨r₂, hr₂⟩
    · cases φ.toDigraphIso.injective (hw.trans (hSrc_fix w).symm)
    · exact ⟨r₂, hr₂⟩
  have hedge : ∀ r₁ : Fin c₁, ∃ r₂ : Fin c₁,
      φ (.subTgt r₁) = .subTgt r₂ ∧ tcTargetEdge A_tgt tc₁ r₁ = tcTargetEdge A_tgt tc₂ r₂ := by
    intro r₁; obtain ⟨r₂, hr₂⟩ := hsubTgt r₁
    have h1 : N₂.digraph.Adj (toMergeTgt A_src A_tgt c₁ (tcTargetEdge A_tgt tc₁ r₁).1)
        (.subTgt r₂) := by
      rw [← htoTgt, ← hr₂, φ.map_adj_iff, mergeInsertNet_digraph,
        mergeInsertDigraph_adj_toMergeTgt_subTgt]
    have h2 : N₂.digraph.Adj (.subTgt r₂)
        (toMergeTgt A_src A_tgt c₁ (tcTargetEdge A_tgt tc₁ r₁).2) := by
      rw [← htoTgt, ← hr₂, φ.map_adj_iff, mergeInsertNet_digraph,
        mergeInsertDigraph_adj_subTgt_toMergeTgt]
    rw [mergeInsertNet_digraph, mergeInsertDigraph_adj_toMergeTgt_subTgt] at h1
    rw [mergeInsertNet_digraph, mergeInsertDigraph_adj_subTgt_toMergeTgt] at h2
    exact ⟨r₂, hr₂, Prod.ext h1.symm h2.symm⟩
  have htc : tc₁ = tc₂ := by
    refine tc_eq_of_nodes_and_child_eq (Finset.ext fun u ↦ ?_) fun u hu ↦ ?_
    · rw [mem_tcNodes_iff_exists_tcTargetEdge, mem_tcNodes_iff_exists_tcTargetEdge]; constructor
      · rintro ⟨r₁, rfl⟩; obtain ⟨r₂, _, he⟩ := hedge r₁; exact ⟨r₂, (congrArg Prod.fst he).symm⟩
      · rintro ⟨r₂, hu⟩
        have hadj : N₁.digraph.Adj (toMergeTgt A_src A_tgt c₁ u)
            (φ.toDigraphIso.symm (.subTgt r₂)) := by
          rw [← φ.toDigraphIso.map_rel_iff, φ.coe_toDigraphIso, htoTgt,
            φ.toDigraphIso.apply_symm_apply, mergeInsertNet_digraph,
            mergeInsertDigraph_adj_toMergeTgt_subTgt]; exact hu
        have hm : φ.toDigraphIso.symm (.subTgt r₂) ∈ rs₁.tgtSet :=
          (rs₁.mem_map_tgtSet_iff φ _).mp (hrs ▸ by
            rw [← φ.coe_toDigraphIso, φ.toDigraphIso.apply_symm_apply, mergeRootSplit_tgtSet_iff]
            exact .inr ⟨r₂, rfl⟩)
        rcases (mergeRootSplit_tgtSet_iff A_src A_tgt eL b₁ tc₁ _).mp hm with ⟨w, hw⟩ | ⟨r₁, hr₁⟩
        · have heq := φ.toDigraphIso.symm_apply_eq.mp hw
          rw [φ.coe_toDigraphIso, hTgt_fix w] at heq; cases heq
        · rw [hr₁, mergeInsertNet_digraph, mergeInsertDigraph_adj_toMergeTgt_subTgt] at hadj
          exact ⟨r₁, hadj⟩
    · obtain ⟨r₁, hr₁⟩ := (mem_tcNodes_iff_exists_tcTargetEdge A_tgt tc₁ u).mp hu
      obtain ⟨r₂, _, he⟩ := hedge r₁
      rw [← hr₁, ← tcTargetEdge_snd_eq, he, tcTargetEdge_snd_eq,
        (congrArg Prod.fst he).symm.trans hr₁]
  subst htc
  have hsubTgt_fix : ∀ r : Fin c₁, φ (.subTgt r) = .subTgt r := fun r ↦
    let ⟨r₂, hr₂, he⟩ := hedge r; tcTargetEdge_fst_inj A_tgt tc₁ (congrArg Prod.fst he) ▸ hr₂
  have hsubSrc_fix : ∀ r : Fin c₁, φ (.subSrc r) = .subSrc r := fun r ↦ by
    obtain ⟨r₂, hr₂⟩ := hsubSrc r
    have hadj : N₂.digraph.Adj (.subSrc r₂) (.subTgt r) := by
      rw [← hr₂, ← hsubTgt_fix r, φ.map_adj_iff, mergeInsertNet_digraph,
        mergeInsertDigraph_adj_subSrc_subTgt]
    rw [mergeInsertNet_digraph, mergeInsertDigraph_adj_subSrc_subTgt] at hadj
    exact hr₂.trans (congrArg MergeVert.subSrc hadj)
  have hφ_all : ∀ x, φ x = x := fun
    | .root => by simpa [mergeInsertNet_root] using φ.map_root
    | .w => hw_fix | .src u => hSrc_fix u
    | .tgt v => hTgt_fix v | .subSrc r => hsubSrc_fix r | .subTgt r => hsubTgt_fix r
  have hadj_iff : ∀ x y, (mergeInsertDigraph A_src A_tgt b₁ tc₁).Adj x y ↔
      (mergeInsertDigraph A_src A_tgt b₂ tc₁).Adj x y := fun x y ↦ by
    rw [← mergeInsertNet_digraph (eL := eL) (b := b₁) (tc := tc₁),
      ← mergeInsertNet_digraph (eL := eL) (b := b₂) (tc := tc₁),
      ← φ.map_adj_iff x y, hφ_all x, hφ_all y]
  have hb : b₁ = b₂ := BucketPartition.ext fun e ↦ by
    have hlast : (b₁.buckets e).getLast? = (b₂.buckets e).getLast? := by
      have hne := ne_root_of_adj_src A_src (isTreeEdge_iff.mp e.2).1
      have hnr := (isTreeEdge_iff.mp e.2).2
      have heq_r : ∀ r : Fin c₁, (b₁.buckets e).getLast? = some r ↔
          (b₂.buckets e).getLast? = some r := fun r ↦ by
        have h1 := hadj_iff (.subSrc r) (.src ⟨e.1.2, hne⟩)
        simp only [mergeInsertDigraph_adj_subSrc_src] at h1
        have hs : ∀ (b : BucketPartition (TreeEdges A_src) c₁),
            (∃ e', e'.1.2 = e.1.2 ∧ (b.buckets e').getLast? = some r) ↔
              (b.buckets e).getLast? = some r := fun b ↦
          ⟨fun ⟨e', he', hgl⟩ ↦ (Subtype.ext (Prod.ext (A_src.eq_of_adj_of_not_isRetic
              (he' ▸ (isTreeEdge_iff.mp e'.2).1) (isTreeEdge_iff.mp e.2).1 hnr) he') :
            e' = e) ▸ hgl, fun hgl ↦ ⟨e, rfl, hgl⟩⟩
        rwa [hs b₁, hs b₂] at h1
      cases hg₁ : (b₁.buckets e).getLast? with
      | none => cases hg₂ : (b₂.buckets e).getLast? with
        | none => rfl | some r => exact hg₁.symm.trans ((heq_r r).mpr hg₂)
      | some r => exact ((heq_r r).mp hg₁).symm
    cases h₁ : b₁.buckets e using List.reverseRecOn with
    | nil => exact (List.getLast?_eq_none_iff.mp (hlast.symm.trans (by simp [h₁]))).symm
    | append_singleton p₁ x => cases h₂ : b₂.buckets e using List.reverseRecOn with
      | nil => simp [h₁, h₂] at hlast
      | append_singleton p₂ y =>
        obtain rfl : x = y := by simpa [h₁, h₂] using hlast
        rw [bucket_prefix_eq_of_adj_iff hadj_iff p₁.length p₁ [] p₂ [] rfl h₁ h₂]
  exact ⟨rfl, heq_of_eq rfl, heq_of_eq hb⟩

/-- Isomorphism rigidity in `TCNetwork`: equality of canonical classes forces
`(tc₁, b₁) = (tc₂, b₂)`. -/
theorem mergeInsertNet_eq_of_toTCNetwork_eq {A_src : BinaryPhylogeneticNetwork V₁ L₁}
    {A_tgt : BinaryPhylogeneticNetwork V₂ L₂}
    (hTC₁ : A_src.IsTreeChild) (hTC₂ : A_tgt.IsTreeChild)
    {eL : L₁ ⊕ L₂ ≃ L} {c : ℕ} {b₁ b₂ : BucketPartition (TreeEdges A_src) c}
    {tc₁ tc₂ : TargetChoice (FreeTreeNodes A_tgt) c}
    (heq :
      toTCNetwork (mergeInsertNet A_src A_tgt eL b₁ tc₁)
        (mergeInsertNet_isTreeChild A_src A_tgt eL b₁ tc₁ hTC₁ hTC₂)
        (mergeInsertNet_reticCount A_src A_tgt eL b₁ tc₁) =
      toTCNetwork (mergeInsertNet A_src A_tgt eL b₂ tc₂)
        (mergeInsertNet_isTreeChild A_src A_tgt eL b₂ tc₂ hTC₁ hTC₂)
        (mergeInsertNet_reticCount A_src A_tgt eL b₂ tc₂)) :
    tc₁ = tc₂ ∧ b₁ = b₂ := by
  obtain ⟨φ⟩ := (toTCNetwork_eq_iff _ _ _ _).mp heq
  let N₁ := mergeInsertNet A_src A_tgt eL b₁ tc₁; let N₂ := mergeInsertNet A_src A_tgt eL b₂ tc₂
  let rs₁ := mergeRootSplit A_src A_tgt eL b₁ tc₁; let rs₂ := mergeRootSplit A_src A_tgt eL b₂ tc₂
  have hn := mergeInsertNet_two_le_card_taxa A_src A_tgt eL
  have hsrc : φ rs₁.source = rs₂.source := by
    have hadj : N₂.digraph.Adj (rootChild N₂) (φ rs₁.source) := by
      rw [← φ.map_rootChild, φ.map_adj_iff]; exact rs₁.adj_source
    rcases rs₂.child_rootChild_eq_target_or_source hn hadj with h_tgt | h_src
    · obtain ⟨a₁⟩ := Fintype.card_pos_iff.mp A_src.card_taxa_pos
      have hmem1 : N₁.leafOf (eL (.inl a₁)) ∈ rs₁.srcSet := by
        rw [mergeInsertNet_leafOf_inl, mergeRootSplit_srcSet_iff]; exact .inl ⟨_, rfl⟩
      have hreach2 : ReflTransGen N₂.digraph.Adj rs₂.target (N₂.leafOf (eL (.inl a₁))) := by
        rw [← h_tgt, ← φ.map_leafOf]
        exact (RootSplit.mem_srcSet_iff.mp hmem1).1.rec .refl
          fun _ h ih ↦ ih.tail ((φ.map_adj_iff _ _).mpr h)
      have hmem2 := RootSplit.mem_tgtSet_iff.mpr hreach2
      rw [mergeInsertNet_leafOf_inl, mergeRootSplit_tgtSet_iff] at hmem2
      rcases hmem2 with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · exact h_src
  have htgt : φ rs₁.target = rs₂.target := by
    have hadj : N₂.digraph.Adj (rootChild N₂) (φ rs₁.target) := by
      rw [← φ.map_rootChild, φ.map_adj_iff]; exact rs₁.adj_target
    rcases rs₂.child_rootChild_eq_target_or_source hn hadj with h_tgt | h_src
    · exact h_tgt
    · exact (rs₁.target_ne_source (φ.toDigraphIso.injective (h_src.trans hsrc.symm))).elim
  obtain ⟨_, htc, hb⟩ := mergeInsertNet_eq_of_iso hTC₁ hTC₂ φ htgt hsrc
  exact ⟨eq_of_heq htc, eq_of_heq hb⟩
end MergeRigidity

noncomputable instance instFintypeBucketPartition (E₀ : Type*) [Fintype E₀] [DecidableEq E₀]
    (c : ℕ) : Fintype (BucketPartition E₀ c) :=
  Fintype.ofEquiv (SeqInsertionChoice E₀ c) (seqInsertionEquivBucketPartition E₀ c)

theorem card_bucketPartition (E₀ : Type*) [Fintype E₀] [DecidableEq E₀] (c : ℕ) :
    Fintype.card (BucketPartition E₀ c) = (Fintype.card E₀).ascFactorial c := by
  rw [Fintype.card_congr (seqInsertionEquivBucketPartition E₀ c).symm, card_seqInsertionChoice]

/-- Lemma `lem:trace`: the image of `TargetChoice × BucketPartition` under `mergeInsertNet` in
`TCNetwork L (i + j + c)` has cardinality `Q₀(p, j, c) * (2m + i - 1)^{\overline{c}}`. -/
theorem card_image_mergeInsertNet {V₁ L₁ V₂ L₂ L : Type*}
    [Fintype V₁] [Fintype L₁] [Fintype V₂] [Fintype L₂] [Fintype L]
    [DecidableEq V₁] [DecidableEq V₂]
    (A_src : BinaryPhylogeneticNetwork V₁ L₁) (A_tgt : BinaryPhylogeneticNetwork V₂ L₂)
    (hTC₁ : A_src.IsTreeChild) (hTC₂ : A_tgt.IsTreeChild) (eL : L₁ ⊕ L₂ ≃ L) (c : ℕ)
    [DecidableEq (TCNetwork L (A_src.reticCount + A_tgt.reticCount + c))] :
    ((Finset.univ : Finset (TargetChoice (FreeTreeNodes A_tgt) c ×
        BucketPartition (TreeEdges A_src) c)).image
      (fun p ↦ toTCNetwork (mergeInsertNet A_src A_tgt eL p.2 p.1)
        (mergeInsertNet_isTreeChild A_src A_tgt eL p.2 p.1 hTC₁ hTC₂)
        (mergeInsertNet_reticCount A_src A_tgt eL p.2 p.1))).card =
      kernelQ0 (Fintype.card L₂) A_tgt.reticCount c *
        (2 * Fintype.card L₁ + A_src.reticCount - 1).ascFactorial c := by
  have hinj : Function.Injective (fun p : TargetChoice (FreeTreeNodes A_tgt) c ×
      BucketPartition (TreeEdges A_src) c ↦
      toTCNetwork (mergeInsertNet A_src A_tgt eL p.2 p.1)
        (mergeInsertNet_isTreeChild A_src A_tgt eL p.2 p.1 hTC₁ hTC₂)
        (mergeInsertNet_reticCount A_src A_tgt eL p.2 p.1)) := fun ⟨tc₁, b₁⟩ ⟨tc₂, b₂⟩ h ↦
    let ⟨htc, hb⟩ := mergeInsertNet_eq_of_toTCNetwork_eq hTC₁ hTC₂ h; Prod.ext htc hb
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    card_targetChoice, card_freeTreeNodes_eq hTC₂, card_bucketPartition, card_treeEdges_eq]
  have hlt := A_tgt.reticCount_lt_taxa hTC₂
  rw [show Fintype.card L₂ - A_tgt.reticCount - 1 + 1 = Fintype.card L₂ - A_tgt.reticCount by omega]
  simp [kernelQ0_def, targetEdgeCountT_def, targetEdgeCountR_def]

end RigidityAndCount

end Papers.arxiv_2609_04979
