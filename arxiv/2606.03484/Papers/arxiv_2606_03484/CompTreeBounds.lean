module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Omar Y. A. A. Taher,
   "Optimizing Proof-Search via Linearization for Gödel-Löb Logic with Tree-Hypersequents",
   arXiv:2606.03484, https://arxiv.org/abs/2606.03484, DOI:
   https://doi.org/10.4204/EPTCS.454.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03484.CompTree
import Mathlib.Data.Finset.Max

/-!
# Diagonal-Formula Depth, Sequent-Size, and Branch-Length Bounds

This module establishes the diagonal-formula structural bounds on every tree sequent and branch
generated inside the canonical computation tree $\mathcal{T}(x : \varphi)$ of the linearized
Gödel–Löb proof-search algorithm `prove` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_03484.card_rel_le_of_mem_computationTree`: relational edge bound
  $|\mathcal{T}| \le |\mathsf{sufo}(\varphi)|$ enforced by the diagonal formula $y : \Box \psi$
  introduced by $\Box_{\mathsf{DB}}$.
- `Papers.arxiv_2606_03484.size_le_of_mem_computationTree`: quadratic sequent-size bound
  $\mathsf{s}(S) \le 2 N^2 + 3 N$ for $N = |\mathsf{sufo}(\varphi)|$.
- `Papers.arxiv_2606_03484.branch_steps_le_of_computationTree`: quadratic branch-length bound
  `p.length - 1 ≤ 2 N^2 + 3 N - 1` along every root-to-node path in $\mathcal{T}(x : \varphi)$.

## Source correspondence

- `sec-proof-search.tex`:
  `card_rel_le_of_mem_computationTree`, `size_le_of_mem_computationTree`,
  `branch_steps_le_of_computationTree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03484

universe u v

section DiagonalFormulaBounds

open TreeSequent CompTreeNode

private lemma step_seqSubformulas_eq {Atm : Type u} {Lab : Type v}
    {t c : CompTreeNode Atm Lab} (ht : t.IsValid) (hc : c ∈ t.children) :
    c.seq.seqSubformulas = t.seq.seqSubformulas := by
  classical
  cases t with
  | node S r b cs =>
      rw [isValid_node_iff] at ht
      obtain ⟨hm, -, -⟩ := ht
      have hc_mem : c.seq ∈ cs.map seq := List.mem_map_of_mem hc
      cases r with
      | haltInit => simp at hm; simp [hm.2] at hc_mem
      | haltStable => simp at hm; simp [hm.2] at hc_mem
      | impL x φ ψ =>
          obtain ⟨-, -, hmem, -, -, hcs⟩ := hm
          rw [hcs] at hc_mem
          rcases List.mem_cons.mp hc_mem with heq | heq
          · change c.seq.seqSubformulas = S.seqSubformulas
            rw [heq]
            exact S.seqSubformulas_insertAnt_eq (S.mem_labels_of_mem_ant hmem)
              (mem_seqSubformulas_iff.mpr
                ⟨x, φ.imp ψ, Or.inl hmem, Formula.right_mem_subformulas_imp _ _⟩)
          · change c.seq.seqSubformulas = S.seqSubformulas
            rw [List.mem_singleton.mp heq]
            exact S.seqSubformulas_insertCon_eq (S.mem_labels_of_mem_ant hmem)
              (mem_seqSubformulas_iff.mpr
                ⟨x, φ.imp ψ, Or.inl hmem, Formula.left_mem_subformulas_imp _ _⟩)
      | impR x φ ψ =>
          obtain ⟨-, -, hmem, -, hcs⟩ := hm
          rw [hcs, List.mem_singleton] at hc_mem
          let hx := S.mem_labels_of_mem_con hmem
          let S₁ := S.insertAnt x hx φ
          have hx₁ : x ∈ S₁.labels := by rw [TreeSequent.labels_insertAnt]; exact hx
          have h₁ : S₁.seqSubformulas = S.seqSubformulas :=
            S.seqSubformulas_insertAnt_eq hx (mem_seqSubformulas_iff.mpr
              ⟨x, φ.imp ψ, Or.inr hmem, Formula.left_mem_subformulas_imp _ _⟩)
          change c.seq.seqSubformulas = S.seqSubformulas
          rw [hc_mem]
          exact (S₁.seqSubformulas_insertCon_eq hx₁ (h₁.symm ▸ mem_seqSubformulas_iff.mpr
            ⟨x, φ.imp ψ, Or.inr hmem, Formula.right_mem_subformulas_imp _ _⟩)).trans h₁
      | box4L x y φ =>
          obtain ⟨-, -, hant, hrel, -, hcs⟩ := hm
          rw [hcs, List.mem_singleton] at hc_mem
          let hy := S.snd_mem_labels_of_mem_rel hrel
          let S₁ := S.insertAnt y hy φ.box
          have hy₁ : y ∈ S₁.labels := by rw [TreeSequent.labels_insertAnt]; exact hy
          have h₁ : S₁.seqSubformulas = S.seqSubformulas :=
            S.seqSubformulas_insertAnt_eq hy (S.mem_seqSubformulas_of_mem_ant hant)
          change c.seq.seqSubformulas = S.seqSubformulas
          rw [hc_mem]
          exact (S₁.seqSubformulas_insertAnt_eq hy₁ (h₁.symm ▸ mem_seqSubformulas_iff.mpr
            ⟨x, φ.box, Or.inl hant, Formula.mem_subformulas_box_self _⟩)).trans h₁
      | boxDB targets =>
          obtain ⟨-, -, -, -, ht_prop, -, heq, hidx⟩ := hm
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
          have hi_cs : i < cs.length := hi
          have hi' : i < targets.length := by rw [← heq, List.length_map]; exact hi_cs
          obtain ⟨hx, hy, hci⟩ := hidx i hi'
          have hseq_eq : (cs[i]'hi_cs).seq = (cs.map seq)[i]'(by simpa using hi_cs) := by simp
          change (cs[i]'hi_cs).seq.seqSubformulas = S.seqSubformulas
          rw [hseq_eq, hci]
          exact S.seqSubformulas_extendBoxDB_eq hx hy
            (ht_prop (targets[i]'hi') (List.getElem_mem hi')).2.1

private lemma pathFrom_seqSubformulas_eq {Atm : Type u} {Lab : Type v}
    {t u : CompTreeNode Atm Lab} {p : List (CompTreeNode Atm Lab)}
    (ht : t.IsValid) (hp : PathFrom t u p) :
    u.seq.seqSubformulas = t.seq.seqSubformulas := by
  induction hp with
  | nil => rfl
  | step hc hp' ih =>
      have hsub := step_seqSubformulas_eq ht hc
      exact (ih (ht.subtree (.child hc (.refl _)))).trans hsub

private lemma depth_extendBoxDB_eq {Atm : Type u} {Lab : Type v} {S : TreeSequent Atm Lab}
    {x y : Lab} (hx : x ∈ S.labels) (hy : y ∉ S.labels) (φ : Formula Atm) {z : Lab}
    (hz : z ∈ (S.extendBoxDB x y hx hy φ).labels) :
    (S.extendBoxDB x y hx hy φ).depth z =
      by classical exact if z = y then S.depth x + 1 else S.depth z := by
  classical
  set S' := S.extendBoxDB x y hx hy φ
  have hsub : S.rel ⊆ S'.rel := subset_insertEdge x y S.rel
  have hxy : (x, y) ∈ S'.rel := mem_insertEdge_iff.mpr (Or.inl rfl)
  rcases (S.mem_labels_extendBoxDB_iff x y hx hy φ).mp hz with hzy_eq | hzS
  · rw [hzy_eq, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      S'.depth_eq_add_one_of_mem_rel hxy]
    obtain ⟨px, hpx, _⟩ := S.existsUnique_walk_from_root hx
    have hroot : S'.root = S.root := S.root_extendBoxDB x y hx hy φ
    have hpx' : IsRelWalk S'.rel S'.root x px := by rw [hroot]; exact hpx.mono hsub
    rw [S'.depth_eq_walk_length_sub_one hpx', S.depth_eq_walk_length_sub_one hpx]
  · have hzy : z ≠ y := fun h ↦ hy (h ▸ hzS)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hzy h))]
    obtain ⟨pz, hpz, _⟩ := S.existsUnique_walk_from_root hzS
    have hroot : S'.root = S.root := S.root_extendBoxDB x y hx hy φ
    have hpz' : IsRelWalk S'.rel S'.root z pz := by rw [hroot]; exact hpz.mono hsub
    rw [S'.depth_eq_walk_length_sub_one hpz', S.depth_eq_walk_length_sub_one hpz]

private lemma reflTransGen_mono_rel {Lab : Type v} {T₁ T₂ : Finset (Lab × Lab)} (hsub : T₁ ⊆ T₂)
    {u v : Lab} (h : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T₁) u v) :
    Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T₂) u v := by
  induction h with | refl => exact .refl | tail _ e ih => exact ih.tail (hsub e)

private lemma activeLeafBoxes_mono_step {Atm : Type u} {Lab : Type v}
    {S S' : TreeSequent Atm Lab} (hseq : S'.seqSubformulas = S.seqSubformulas)
    (hrel : S.rel ⊆ S'.rel) (hlab : S.labels ⊆ S'.labels) (hant : S.ant ⊆ S'.ant) (z : Lab) :
    S.activeLeafBoxes z ⊆ S'.activeLeafBoxes z := fun χ hχ ↦ by
  obtain ⟨h₁, hbox, u, hu, hwalk, huant⟩ := mem_activeLeafBoxes_iff.mp hχ
  exact mem_activeLeafBoxes_iff.mpr
    ⟨hseq ▸ h₁, hbox, u, hlab hu, reflTransGen_mono_rel hrel hwalk, hant huant⟩

private lemma depth_le_card_activeLeafBoxes_of_valid {Atm : Type u} {Lab : Type v}
    {t : CompTreeNode Atm Lab} (ht : t.IsValid)
    (hinv : ∀ z ∈ t.seq.labels, t.seq.depth z ≤ (t.seq.activeLeafBoxes z).card)
    {u : CompTreeNode Atm Lab} {p : List (CompTreeNode Atm Lab)} (hp : PathFrom t u p) :
    ∀ z ∈ u.seq.labels, u.seq.depth z ≤ (u.seq.activeLeafBoxes z).card := by
  induction hp with
  | nil => exact hinv
  | @step S r b cs c u p' hc hp' ih =>
      have ht' : (node S r b cs).IsValid := ht
      rw [isValid_node_iff] at ht
      obtain ⟨hm, -, hcs_v⟩ := ht
      refine ih (hcs_v c hc) fun z hz ↦ ?_
      have hc_mem : c.seq ∈ cs.map seq := List.mem_map_of_mem hc
      have hsubeq : c.seq.seqSubformulas = S.seqSubformulas := step_seqSubformulas_eq ht' hc
      cases r with
      | haltInit => simp at hm; simp [hm.2] at hc_mem
      | haltStable => simp at hm; simp [hm.2] at hc_mem
      | impL x φ ψ =>
          obtain ⟨-, -, hmem, -, -, hcs⟩ := hm
          rw [hcs] at hc_mem
          rcases List.mem_cons.mp hc_mem with heq | heq
          · have hrel : c.seq.rel = S.rel := by rw [heq, rel_insertAnt]
            have hlab : c.seq.labels = S.labels := by rw [heq, labels_insertAnt]
            have hant : S.ant ⊆ c.seq.ant := by rw [heq]; exact subset_insertForm _ _ _
            have hsub := activeLeafBoxes_mono_step hsubeq hrel.symm.subset hlab.symm.subset hant z
            have hd : c.seq.depth z = S.depth z := by rw [heq]; rfl
            rw [hd]; exact (hinv z (hlab ▸ hz)).trans (Finset.card_le_card hsub)
          · have heq' : c.seq = S.insertCon x (S.mem_labels_of_mem_ant hmem) φ :=
              List.mem_singleton.mp heq
            have hrel : c.seq.rel = S.rel := by rw [heq', rel_insertCon]
            have hlab : c.seq.labels = S.labels := by rw [heq', labels_insertCon]
            have hant : S.ant ⊆ c.seq.ant := by rw [heq', ant_insertCon]
            have hsub := activeLeafBoxes_mono_step hsubeq hrel.symm.subset hlab.symm.subset hant z
            have hd : c.seq.depth z = S.depth z := by rw [heq']; rfl
            rw [hd]; exact (hinv z (hlab ▸ hz)).trans (Finset.card_le_card hsub)
      | impR x φ ψ =>
          obtain ⟨-, -, hmem, -, hcs⟩ := hm
          rw [hcs, List.mem_singleton] at hc_mem
          have hrel : c.seq.rel = S.rel := by
            rw [hc_mem, TreeSequent.rel_insertCon, TreeSequent.rel_insertAnt]
          have hlab : c.seq.labels = S.labels := by
            rw [hc_mem, TreeSequent.labels_insertCon, TreeSequent.labels_insertAnt]
          have hant : S.ant ⊆ c.seq.ant := by
            rw [hc_mem, TreeSequent.ant_insertCon, TreeSequent.ant_insertAnt]
            exact subset_insertForm _ _ _
          have hsub := activeLeafBoxes_mono_step hsubeq hrel.symm.subset hlab.symm.subset hant z
          have hd : c.seq.depth z = S.depth z := by rw [hc_mem]; rfl
          rw [hd]; exact (hinv z (hlab ▸ hz)).trans (Finset.card_le_card hsub)
      | box4L x y φ =>
          obtain ⟨-, -, hant, hrel, -, hcs⟩ := hm
          rw [hcs, List.mem_singleton] at hc_mem
          have hrel' : c.seq.rel = S.rel := by
            rw [hc_mem, TreeSequent.rel_insertAnt, TreeSequent.rel_insertAnt]
          have hlab : c.seq.labels = S.labels := by
            rw [hc_mem, TreeSequent.labels_insertAnt, TreeSequent.labels_insertAnt]
          have hant' : S.ant ⊆ c.seq.ant := by
            rw [hc_mem, TreeSequent.ant_insertAnt, TreeSequent.ant_insertAnt]
            exact (subset_insertForm _ _ _).trans (subset_insertForm _ _ _)
          have hsub := activeLeafBoxes_mono_step hsubeq hrel'.symm.subset hlab.symm.subset hant' z
          have hd : c.seq.depth z = S.depth z := by rw [hc_mem]; rfl
          rw [hd]; exact (hinv z (hlab ▸ hz)).trans (Finset.card_le_card hsub)
      | boxDB targets =>
          obtain ⟨hSat, -, -, -, ht_prop, -, heq, hidx⟩ := hm
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
          have hi' : i < targets.length := by rw [← heq, List.length_map]; exact hi
          obtain ⟨hx, hy, hci⟩ := hidx i hi'
          have hseq_eq : (cs[i]'hi).seq = (cs.map seq)[i]'(by simpa using hi) := by simp
          have hceq : (cs[i]'hi).seq =
              S.extendBoxDB (targets[i]'hi').1 (targets[i]'hi').2.2 hx hy (targets[i]'hi').2.1 :=
            hseq_eq.trans hci
          have htmem := ht_prop (targets[i]'hi') (List.getElem_mem hi')
          have hz' := hz; rw [hceq] at hz'
          rw [hceq, depth_extendBoxDB_eq hx hy (targets[i]'hi').2.1 hz']
          classical
          split_ifs with hzy
          · have hle := hinv (targets[i]'hi').1 hx
            have hcard := card_activeLeafBoxes_extendBoxDB_gt hSat htmem.1 htmem.2.1 hy
            rw [hzy]
            exact Nat.le_trans (Nat.succ_le_succ hle) hcard
          · rcases (S.mem_labels_extendBoxDB_iff _ _ hx hy _).mp hz' with rfl | hzS
            · exact False.elim (hzy rfl)
            · have hsub := activeLeafBoxes_mono_step (by rw [← hceq]; exact hsubeq)
                (subset_insertEdge _ _ _)
                (fun w hw ↦ (S.mem_labels_extendBoxDB_iff _ _ hx hy _).mpr (Or.inr hw))
                (subset_insertForm _ _ _) z
              exact (hinv z hzS).trans (Finset.card_le_card hsub)

private lemma walk_no_out_unique {Atm : Type u} {Lab : Type v} {S : TreeSequent Atm Lab}
    (hout : ∀ x ∈ S.labels, ∀ y₁ y₂ : Lab, (x, y₁) ∈ S.rel → (x, y₂) ∈ S.rel → y₁ = y₂)
    {x l₁ l₂ : Lab} {p₁ p₂ : List Lab} (hp₁ : IsRelWalk S.rel x l₁ p₁)
    (hp₂ : IsRelWalk S.rel x l₂ p₂) (hl₁ : ∀ z, (l₁, z) ∉ S.rel)
    (hl₂ : ∀ z, (l₂, z) ∉ S.rel) : p₁ = p₂ := by
  induction hp₁ generalizing p₂ with
  | nil => cases hp₂ with | nil => rfl | cons he _ => exact False.elim (hl₁ _ he)
  | @cons a b₁ _ _ he₁ _ ih => cases hp₂ with
    | nil => exact False.elim (hl₂ _ he₁)
    | @cons _ b₂ _ _ he₂ hr₂ =>
        have hb := hout a (mem_labels_iff.mpr (Or.inl (fst_mem_relLabels he₁))) b₁ b₂ he₁ he₂
        subst hb; exact congrArg (a :: ·) (ih hr₂ hl₁)

private lemma mem_lineEdges_tail_append {Lab : Type v} {a b : Lab} (pre tail : List Lab) :
    (a, b) ∈ lineEdges (pre ++ a :: b :: tail) := by
  induction pre with
  | nil => exact mem_lineEdges_cons_cons.mpr (Or.inl rfl)
  | cons hd tl ih =>
      cases tl with
      | nil =>
          exact mem_lineEdges_cons_cons.mpr (Or.inr (mem_lineEdges_cons_cons.mpr (Or.inl rfl)))
      | cons _ _ => exact mem_lineEdges_cons_cons.mpr (Or.inr ih)

private lemma depth_uniqueLeaf_eq_card_rel {Atm : Type u} {Lab : Type v}
    {S : TreeSequent Atm Lab} (hL : S.IsLine) :
    S.depth (S.uniqueLeaf hL) = S.rel.card := by
  classical
  have hle_rel : S.depth (S.uniqueLeaf hL) ≤ S.rel.card := by
    obtain ⟨p, hp, _⟩ := S.existsUnique_walk_from_root (S.uniqueLeaf_isLeaf hL).1
    rw [S.depth_eq_walk_length_sub_one hp]
    have hnd := S.isRelTree_rel.nodup_of_walk hp
    have hsub := hp.lineEdges_subset
    have hcard_le : ∀ {q : List Lab}, q.Nodup → q.length - 1 ≤ (lineEdges q).card := by
      intro q hq
      induction q with
      | nil => simp
      | cons a tl ih =>
          cases tl with
          | nil => simp
          | cons b rest =>
              obtain ⟨hab, hnd'⟩ := List.nodup_cons.mp hq
              have hnot : (a, b) ∉ lineEdges (b :: rest) := fun hm ↦
                hab (fst_mem_of_mem_lineEdges hm)
              have hcard : (lineEdges (a :: b :: rest)).card =
                  (lineEdges (b :: rest)).card + 1 := by
                change (insert (a, b) (lineEdges (b :: rest))).card = _
                exact Finset.card_insert_of_notMem hnot
              have := ih hnd'
              simp only [List.length_cons] at *; omega
    exact (hcard_le hnd).trans (Finset.card_le_card hsub)
  have hle_depth : S.rel.card ≤ S.depth (S.uniqueLeaf hL) := by
    obtain ⟨p, hp, _⟩ := S.existsUnique_walk_from_root (S.uniqueLeaf_isLeaf hL).1
    have hout := isLine_iff_outDegree_le_one.mp hL
    have hl_out := (S.uniqueLeaf_isLeaf hL).2
    have hrel_sub : S.rel ⊆ lineEdges p := by
      intro ⟨a, b⟩ hab
      have hb : b ∈ S.labels := mem_labels_iff.mpr (Or.inl (snd_mem_relLabels hab))
      let Rb : Finset Lab := S.labels.filter fun z ↦ ∃ q, IsRelWalk S.rel b z q
      obtain ⟨z, hz_Rb, hz_max⟩ := Finset.exists_max_image Rb S.depth
        ⟨b, Finset.mem_filter.mpr ⟨hb, ⟨[b], .nil b⟩⟩⟩
      obtain ⟨_, q, hq⟩ := Finset.mem_filter.mp hz_Rb
      have hz_out : ∀ w, (z, w) ∉ S.rel := fun w hzw ↦ by
        have := hz_max w (Finset.mem_filter.mpr
          ⟨mem_labels_iff.mpr (Or.inl (snd_mem_relLabels hzw)), ⟨q ++ [w], hq.snoc hzw⟩⟩)
        have := S.depth_eq_add_one_of_mem_rel hzw; omega
      have ha : a ∈ S.labels := mem_labels_iff.mpr (Or.inl (fst_mem_relLabels hab))
      obtain ⟨pa, hpa, _⟩ := S.existsUnique_walk_from_root ha
      have hpeq := walk_no_out_unique hout hp ((hpa.snoc hab).append hq) hl_out hz_out
      obtain ⟨pre, hpre⟩ := hpa.exists_eq_append_singleton
      have hpeq2 : p = pre ++ a :: b :: q.tail := by simpa [hpre, List.append_assoc] using hpeq
      rw [hpeq2]
      exact mem_lineEdges_tail_append pre q.tail
    have hcard_le : ∀ {q : List Lab}, (lineEdges q).card ≤ q.length - 1 := by
      intro q
      induction q with
      | nil => simp
      | cons a tl ih =>
          cases tl with
          | nil => simp
          | cons b rest =>
              have hle : (lineEdges (a :: b :: rest)).card ≤ (lineEdges (b :: rest)).card + 1 := by
                change (insert (a, b) (lineEdges (b :: rest))).card ≤ _
                exact Finset.card_insert_le _ _
              simp only [List.length_cons] at *; omega
    rw [S.depth_eq_walk_length_sub_one hp]
    exact (Finset.card_le_card hrel_sub).trans hcard_le
  exact Nat.le_antisymm hle_rel hle_depth

/-- Diagonal-formula edge bound: every tree sequent $S = \mathcal{T}, \Gamma \vdash \Delta$
generated in the computation tree $\mathcal{T}(x : \varphi)$ satisfies
$|\mathcal{T}| \le |\mathsf{sufo}(\varphi)|$. -/
theorem card_rel_le_of_mem_computationTree {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) {S : TreeSequent Atm Lab}
    (hS : S ∈ (computationTree x φ).vertices) :
    S.rel.card ≤ φ.subformulas.card := by
  obtain ⟨u, hu, rfl⟩ := ComputationTree.mem_vertices_iff.mp hS
  obtain ⟨p, hp⟩ := PathFrom.exists_of_subtree hu
  have hL := computationTree_isLineLike x φ u hu
  have hinv : ∀ z ∈ (computationTree x φ).tree.seq.labels,
      (computationTree x φ).tree.seq.depth z ≤
        ((computationTree x φ).tree.seq.activeLeafBoxes z).card := by
    intro z hz
    rw [seq_computationTree, labels_initSequent, Finset.mem_singleton] at hz
    have h0 : (TreeSequent.initSequent x φ).depth x = 0 := by
      have hr : (TreeSequent.initSequent x φ).root = x := TreeSequent.root_initSequent x φ
      calc (TreeSequent.initSequent x φ).depth x
          = (TreeSequent.initSequent x φ).depth (TreeSequent.initSequent x φ).root := by rw [hr]
        _ = 0 := TreeSequent.depth_root _
    rw [seq_computationTree, hz, h0]
    exact Nat.zero_le _
  have hdepth := depth_le_card_activeLeafBoxes_of_valid (computationTree x φ).valid hinv hp
    (u.seq.uniqueLeaf hL) (u.seq.uniqueLeaf_isLeaf hL).1
  have hrel_eq := depth_uniqueLeaf_eq_card_rel hL
  have hbox_le := u.seq.card_activeLeafBoxes_le (u.seq.uniqueLeaf hL)
  have hsub_eq := pathFrom_seqSubformulas_eq (computationTree x φ).valid hp
  rw [seq_computationTree, seqSubformulas_initSequent] at hsub_eq
  rw [← hrel_eq]
  exact hdepth.trans (hbox_le.trans (le_of_eq (congrArg Finset.card hsub_eq)))

/-- Quadratic sequent-size bound: every tree sequent $S$ generated in $\mathcal{T}(x : \varphi)$
has $\mathsf{s}(S) \le 2 N^2 + 3 N$, where $N = |\mathsf{sufo}(\varphi)|$. -/
theorem size_le_of_mem_computationTree {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) {S : TreeSequent Atm Lab}
    (hS : S ∈ (computationTree x φ).vertices) :
    S.size ≤ 2 * φ.subformulas.card ^ 2 + 3 * φ.subformulas.card := by
  obtain ⟨u, hu, rfl⟩ := ComputationTree.mem_vertices_iff.mp hS
  obtain ⟨p, hp⟩ := PathFrom.exists_of_subtree hu
  have hsub_eq := pathFrom_seqSubformulas_eq (computationTree x φ).valid hp
  rw [seq_computationTree, seqSubformulas_initSequent] at hsub_eq
  have hrel := card_rel_le_of_mem_computationTree x φ hS
  have hlab : u.seq.labels.card ≤ φ.subformulas.card + 1 := by
    rw [u.seq.card_labels]; omega
  have hant := u.seq.card_ant_le_labels_mul_seqSubformulas
  have hcon := u.seq.card_con_le_labels_mul_seqSubformulas
  rw [hsub_eq] at hant hcon
  have hmul : u.seq.labels.card * φ.subformulas.card ≤
      (φ.subformulas.card + 1) * φ.subformulas.card := Nat.mul_le_mul_right _ hlab
  rw [TreeSequent.size_def]
  have hring : (φ.subformulas.card + 1) * φ.subformulas.card =
      φ.subformulas.card ^ 2 + φ.subformulas.card := by
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_two]
  omega

/-- Quadratic branch-length bound: along any path `p` from the root of $\mathcal{T}(x : \varphi)$
to any node `u`, the number of rule applications `p.length - 1` is at most $2N^2 + 3N - 1$, where
$N = |\mathsf{sufo}(\varphi)|$. -/
theorem branch_steps_le_of_computationTree {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) {u : CompTreeNode Atm Lab} {p : List (CompTreeNode Atm Lab)}
    (hp : PathFrom (computationTree x φ).tree u p) :
    p.length - 1 ≤ 2 * φ.subformulas.card ^ 2 + 3 * φ.subformulas.card - 1 := by
  have hstrict : ∀ {t w : CompTreeNode Atm Lab} {q : List (CompTreeNode Atm Lab)},
      t.IsValid → PathFrom t w q → t.seq.size + (q.length - 1) ≤ w.seq.size := by
    intro t w q ht hq
    induction hq with
    | nil => simp
    | @step S r b cs c w q' hc hq' ih =>
        have hlt := ht.size_lt_of_step hc
        have ih' := ih (ht.subtree (.child hc (.refl _)))
        have hne : 1 ≤ q'.length := List.length_pos_iff.mpr hq'.ne_nil
        simp only [List.length_cons] at *; omega
  have hstep := hstrict (computationTree x φ).valid hp
  rw [seq_computationTree, size_initSequent] at hstep
  have hu_mem : u.seq ∈ (computationTree x φ).vertices :=
    ComputationTree.mem_vertices_iff.mpr ⟨u, hp.subtree, rfl⟩
  have hsize := size_le_of_mem_computationTree x φ hu_mem
  omega

end DiagonalFormulaBounds

end Papers.arxiv_2606_03484
