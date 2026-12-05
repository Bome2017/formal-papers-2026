module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui
   Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, Ruilin Zheng, "An asymptotically tight bound on
   oriented diameter", arXiv:2610.09648, https://arxiv.org/abs/2610.09648v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09648.RootedGraph

/-!
# Rooted Shortest-Path Tree and Branch Labels (`arXiv:2610.09648`)

This module formalizes the main-arm-preferring shortest-path tree
(`rootedParent`, `rootedTreeWalk`)
and root-neighbour branch labels (`branchRoot`) of Lemma 3.3 (`\label{lem:rooted-orientations}`,
Case 3) in Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented
diameter"* (`arXiv:2610.09648`), under standard Lean axioms.

## Source correspondence

* `new.tex`, Section 3 (`\label{lem:rooted-orientations}`,
  lines 211–213).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648
open Set
open scoped Graph Sym2 ArmedRootedGraph

section WalkHelpers
/-- The `n`-th vertex along a multigraph walk `p : G.Walk x y`. -/
@[expose] def walkGetVert {γ δ : Type*} {G : Graph γ δ} : ∀ {x y : γ}, G.Walk x y → ℕ → γ
  | x, _, .nil, _ => x
  | x, _, .cons _ _ _, 0 => x
  | _, _, .cons _ _ q, n + 1 => walkGetVert q n

@[simp] lemma walkGetVert_nil {γ δ : Type*} {G : Graph γ δ} (x : γ) (n : ℕ) :
    walkGetVert (.nil : G.Walk x x) n = x := rfl
@[simp] lemma walkGetVert_cons_zero {γ δ : Type*} {G : Graph γ δ} {x y z : γ} {e : δ}
    (h : G.IsLink e x y) (q : G.Walk y z) : walkGetVert (.cons e h q) 0 = x := rfl
@[simp] lemma walkGetVert_cons_succ {γ δ : Type*} {G : Graph γ δ} {x y z : γ} {e : δ}
    (h : G.IsLink e x y) (q : G.Walk y z) (n : ℕ) :
    walkGetVert (.cons e h q) (n + 1) = walkGetVert q n := rfl
@[simp] lemma walkGetVert_zero {γ δ : Type*} {G : Graph γ δ} {x y : γ} (p : G.Walk x y) :
    walkGetVert p 0 = x := by cases p <;> rfl
lemma walkGetVert_of_length_le {γ δ : Type*} {G : Graph γ δ} {x y : γ} :
    ∀ (p : G.Walk x y) {n : ℕ}, p.length ≤ n → walkGetVert p n = y
  | .nil, _, _ => rfl
  | .cons _ _ _, 0, hn => by simp [Graph.Walk.length_cons] at hn
  | .cons _ _ q, n + 1, hn =>
    walkGetVert_of_length_le q (by rw [Graph.Walk.length_cons] at hn; omega)
lemma walkGetVert_one_append {γ δ : Type*} {G : Graph γ δ} {x y z : γ}
    {p : G.Walk x y} (hp : 0 < p.length) (q : G.Walk y z) :
    walkGetVert (p.append q) 1 = walkGetVert p 1 := by
  cases p with
  | nil => simp [Graph.Walk.length_nil] at hp
  | cons _ _ _ => simp [Graph.Walk.cons_append]

/-- Decomposition of a positive walk at its last edge. -/
structure WalkLastSplit {γ δ : Type*} {G : Graph γ δ} (a b : γ) where
  /-- Penultimate vertex. -/
  penult : γ
  /-- Final edge. -/
  edge : δ
  /-- Link for the final edge. -/
  link : G.IsLink edge penult b
  /-- Prefix walk up to `penult`. -/
  pref : G.Walk a penult

/-- Split a positive-length walk at its last edge. -/
def walkSplitLast {γ δ : Type*} {G : Graph γ δ} :
    ∀ {a b : γ} (w : G.Walk a b), 0 < w.length →
      { s : WalkLastSplit (G := G) a b // w = s.pref.append s.link.toWalk }
  | _, _, .nil, hw => by simp [Graph.Walk.length_nil] at hw
  | a, _, .cons e h .nil, _ =>
    ⟨⟨a, e, h, .nil⟩, by rw [Graph.Walk.nil_append, Graph.IsLink.toWalk_eq_cons]⟩
  | _, _, .cons e h (.cons e' h' q'), _ =>
    let r := walkSplitLast (.cons e' h' q') (by simp [Graph.Walk.length_cons])
    ⟨⟨r.1.penult, r.1.edge, r.1.link, .cons e h r.1.pref⟩, by
      rw [Graph.Walk.cons_append]; exact congrArg (Graph.Walk.cons e h) r.2⟩

private lemma isPath_of_length_eq_dist {γ δ : Type*} {G : Graph γ δ} {a b : γ}
    (ha : a ∈ V(G)) {p : G.Walk a b} (hp : p.length = G.dist a b) : p.IsPath := by
  classical
  have hlt : ∀ {x y : γ} (w : G.Walk x y), ¬ w.IsPath → w.bypass.length < w.length := by
    intro x y w; induction w with
    | nil => exact fun hn ↦ (hn (by simp)).elim
    | @cons u v z e h q ih =>
      intro hn; rw [Graph.Walk.bypass_cons]; split_ifs with hx
      · rw [Graph.Walk.length_cons]
        exact Nat.lt_succ_of_le
          ((q.bypass.length_dropUntil_le_length hx).trans q.length_bypass_le_length)
      · rw [Graph.Walk.length_cons, Graph.Walk.length_cons]
        exact Nat.add_lt_add_right (ih fun hq ↦ hn ((Graph.Walk.isPath_cons e h q).mpr
          ⟨hq, fun hxm ↦ hx (by rwa [hq.bypass_eq_self])⟩)) 1
  by_contra hnp
  exact Nat.lt_irrefl _ <| (Graph.Walk.dist_le p.bypass ha).trans_lt ((hlt p hnp).trans_eq hp)

lemma isPath_append_of_disjoint {γ δ : Type*} {G : Graph γ δ} {a b c : γ}
    {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ w ∈ p.support, w ∈ q.support → w = b) : (p.append q).IsPath := by
  rw [Graph.Walk.isPath_def, Graph.Walk.support_append, List.nodup_append]
  have hqnd := hq.support_nodup; rw [← q.cons_tail_support, List.nodup_cons] at hqnd
  refine ⟨hp.support_nodup, hqnd.2, fun u hu v hv huv ↦ ?_⟩
  subst huv; have hub := hdisj u hu (List.mem_of_mem_tail hv); subst hub; exact hqnd.1 hv

private lemma takeUntil_congr {γ δ : Type*} {G : Graph γ δ} [DecidableEq γ] {a b v : γ}
    {p₁ p₂ : G.Walk a b} (h : p₁ = p₂) (hv : v ∈ p₁.support) :
    p₁.takeUntil v hv = p₂.takeUntil v (h ▸ hv) := by subst h; rfl

lemma takeUntil_append_left {γ δ : Type*} {G : Graph γ δ} {a b c : γ} [DecidableEq γ]
    {q : G.Walk a b} {r : G.Walk b c} (hp : (q.append r).IsPath) :
    (q.append r).takeUntil b
      (by rw [Graph.Walk.support_append, List.mem_append]
          exact Or.inl q.end_mem_support) = q := by
  induction q with
  | nil => simp
  | @cons x y b' e h q' ih =>
    have hpc := (Graph.Walk.isPath_cons e h (q'.append r)).mp
      (by simpa [Graph.Walk.cons_append] using hp)
    have hxb : x ≠ b' := fun hxb ↦ by
      subst hxb; exact hpc.2 (by rw [Graph.Walk.support_append]; simp [q'.end_mem_support])
    simpa [Graph.Walk.cons_append] using
      (Graph.Walk.takeUntil_cons_of_ne e h (q'.append r) hxb _).trans
        (congrArg (Graph.Walk.cons e h) (ih hpc.1))

private lemma takeUntil_append_of_mem_left {γ δ : Type*} {G : Graph γ δ} {a b c v : γ}
    [DecidableEq γ] {p : G.Walk a b} {q : G.Walk b c} (hpq : (p.append q).IsPath)
    (hv : v ∈ p.support) :
    (p.append q).takeUntil v (by
        rw [Graph.Walk.support_append, List.mem_append]; exact Or.inl hv) =
      p.takeUntil v hv := by
  have hsplit : p.append q = (p.takeUntil v hv).append ((p.dropUntil v hv).append q) := by
    rw [Graph.Walk.append_assoc, p.takeUntil_append_dropUntil hv]
  exact (takeUntil_congr hsplit _).trans (takeUntil_append_left (hsplit ▸ hpq))

private lemma walk_append_cons_unique {γ δ : Type*} {G : Graph γ δ} {a u b v₁ v₂ : γ}
    {e₁ e₂ : δ} {hl₁ : G.IsLink e₁ v₁ u} {hl₂ : G.IsLink e₂ v₂ u}
    {p₁ : G.Walk a v₁} {p₂ : G.Walk a v₂} {q₁ q₂ : G.Walk u b} {w : G.Walk a b}
    (hw : w.IsPath) (h₁ : w = p₁.append (.cons e₁ hl₁ q₁))
    (h₂ : w = p₂.append (.cons e₂ hl₂ q₂)) : v₁ = v₂ ∧ e₁ = e₂ := by
  classical
  have hu : u ∈ w.support := by
    rw [h₁, Graph.Walk.support_append, List.mem_append]; exact Or.inr (by simp)
  have hw₁ : w = (p₁.append hl₁.toWalk).append q₁ := by
    rw [h₁, ← Graph.Walk.append_assoc, Graph.IsLink.toWalk_eq_cons, Graph.Walk.cons_append,
      Graph.Walk.nil_append]
  have hw₂ : w = (p₂.append hl₂.toWalk).append q₂ := by
    rw [h₂, ← Graph.Walk.append_assoc, Graph.IsLink.toWalk_eq_cons, Graph.Walk.cons_append,
      Graph.Walk.nil_append]
  have htu : ∀ {p : G.Walk a u} {q : G.Walk u b} (h : w = p.append q),
      p.edges = (w.takeUntil u hu).edges := fun {p q} h ↦ by
    have ht := takeUntil_append_left (h ▸ hw); rw [← ht, takeUntil_congr h hu]
  have hed : p₁.edges ++ [e₁] = p₂.edges ++ [e₂] := by
    have h1 := htu hw₁; have h2 := htu hw₂
    simpa [Graph.Walk.edges_append, Graph.IsLink.edges_toWalk] using h1.trans h2.symm
  have he : e₁ = e₂ := by simpa using List.append_inj_right' hed rfl
  subst he; exact ⟨hl₁.symm.right_unique hl₂.symm, rfl⟩

lemma notMem_dropUntil_start {γ δ : Type*} {G : Graph γ δ} {a b c : γ}
    [DecidableEq γ] {p : G.Walk a c} (hp : p.IsPath) (hb : b ∈ p.support) (hba : b ≠ a) :
    a ∉ (p.dropUntil b hb).support := fun ha ↦ by
  have hap : a ∈ (p.dropUntil b hb).support.tail := by
    rw [← (p.dropUntil b hb).cons_tail_support, List.mem_cons] at ha
    exact ha.resolve_left hba.symm
  have hnd := hp.support_nodup
  rw [← p.takeUntil_append_dropUntil hb, Graph.Walk.support_append, List.nodup_append] at hnd
  exact hnd.2.2 a (p.takeUntil b hb).start_mem_support a hap rfl

lemma mem_ordVerts_iff {α β : Type*} (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} :
    u ∈ J.ordVerts ↔ u ∈ V(J.graph) ∧ u ≠ J.root ∧ u ∉ J.armInteriors := by
  rw [J.ordVerts_def, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, not_or]
lemma mem_armInteriors_iff {α β : Type*} (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} :
    u ∈ J.armInteriors ↔ ∃ s, ∃ hs : s ∈ J.armTargets,
      (u ∈ (J.mainArm s hs).support ∨ u ∈ (J.secArm s hs).support) ∧ u ≠ J.root ∧ u ≠ s := by
  rw [J.armInteriors_def]; rfl
lemma mem_ordEdges_iff {α β : Type*} (J : ArmedRootedGraph α β) {e : β ⊕ ℕ} :
    e ∈ J.ordEdges ↔ e ∈ E(J.graph) ∧ e ∉ J.armEdges := by rw [J.ordEdges_def, Set.mem_sdiff]
lemma mem_armEdges_iff {α β : Type*} (J : ArmedRootedGraph α β) {e : β ⊕ ℕ} :
    e ∈ J.armEdges ↔ ∃ s, ∃ hs : s ∈ J.armTargets,
      e ∈ (J.mainArm s hs).edges ∨ e ∈ (J.secArm s hs).edges := by rw [J.armEdges_def]; rfl

private lemma dist_le_add_one_of_isLink {α β : Type*} (J : ArmedRootedGraph α β)
    {u v : α ⊕ ℕ} {e : β ⊕ ℕ} (hl : J.graph.IsLink e u v) :
    J.graph.dist J.root v ≤ J.graph.dist J.root u + 1 := by
  have h1 := (J.connected.reachable J.root_mem hl.left_mem).dist_triangle_left v
  have h2 := (Graph.Walk.dist_le hl.toWalk hl.left_mem).trans_eq
    (Graph.IsLink.length_toWalk _)
  omega

private lemma arm_takeUntil_length_eq_dist {α β : Type*} (J : ArmedRootedGraph α β)
    [DecidableEq (α ⊕ ℕ)] {s : α ⊕ ℕ} (hs : s ∈ J.armTargets) {arm : J.graph.Walk J.root s}
    (harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs) {u : α ⊕ ℕ} (hu : u ∈ arm.support) :
    (arm.takeUntil u hu).length = J.graph.dist J.root u ∧
      J.graph.dist J.root u + J.graph.dist u s = J.graph.dist J.root s := by
  have hlen : arm.length = J.graph.dist J.root s :=
    harm.elim (· ▸ J.mainArm_length s hs) (· ▸ J.secArm_length s hs)
  have huV := arm.support_subset_vertexSet J.root_mem u hu
  have h1 := Graph.Walk.dist_le (arm.takeUntil u hu) J.root_mem
  have h2 := Graph.Walk.dist_le (arm.dropUntil u hu) huV
  have hsum :
      (arm.takeUntil u hu).length + (arm.dropUntil u hu).length = J.graph.dist J.root s := by
    rw [← Graph.Walk.length_append, arm.takeUntil_append_dropUntil hu, hlen]
  have htri := (J.connected.reachable J.root_mem huV).dist_triangle_left s
  omega

private lemma armInteriors_unique_arm {α β : Type*} (J : ArmedRootedGraph α β)
    {s₁ s₂ : α ⊕ ℕ} (hs₁ : s₁ ∈ J.armTargets) (hs₂ : s₂ ∈ J.armTargets)
    {arm₁ : J.graph.Walk J.root s₁} {arm₂ : J.graph.Walk J.root s₂}
    (h1 : arm₁ = J.mainArm s₁ hs₁ ∨ arm₁ = J.secArm s₁ hs₁)
    (h2 : arm₂ = J.mainArm s₂ hs₂ ∨ arm₂ = J.secArm s₂ hs₂)
    {u : α ⊕ ℕ} (hu₁ : u ∈ arm₁.support) (hu₂ : u ∈ arm₂.support)
    (hnr : u ≠ J.root) (hns₁ : u ≠ s₁) :
    s₁ = s₂ ∧ ((arm₁ = J.mainArm s₁ hs₁ ∧ arm₂ = J.mainArm s₂ hs₂) ∨
      (arm₁ = J.secArm s₁ hs₁ ∧ arm₂ = J.secArm s₂ hs₂)) := by
  have hs_eq : s₁ = s₂ := by_contra fun hne ↦ hnr (J.arms_ne_disjoint_support s₁ hs₁ s₂ hs₂ hne u
    (List.mem_append.mpr (h1.elim (fun h ↦ Or.inl (h ▸ hu₁)) (fun h ↦ Or.inr (h ▸ hu₁))))
    (List.mem_append.mpr (h2.elim (fun h ↦ Or.inl (h ▸ hu₂)) (fun h ↦ Or.inr (h ▸ hu₂)))))
  subst hs_eq; refine ⟨rfl, ?_⟩
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · rcases Graph.Walk.internallyDisjoint_def.mp (J.arms_internallyDisjoint s₁ hs₁) u hu₁ hu₂ with
      rfl | rfl <;> [exact (hnr rfl).elim; exact (hns₁ rfl).elim]
  · rcases Graph.Walk.internallyDisjoint_def.mp (J.arms_internallyDisjoint s₁ hs₁) u hu₂ hu₁ with
      rfl | rfl <;> [exact (hnr rfl).elim; exact (hns₁ rfl).elim]
  · exact Or.inr ⟨rfl, rfl⟩

lemma armInterior_isLink_mem {α β : Type*} (J : ArmedRootedGraph α β)
    {s : α ⊕ ℕ} (hs : s ∈ J.armTargets) {arm : J.graph.Walk J.root s}
    (harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs) {u w : α ⊕ ℕ} {e : β ⊕ ℕ}
    (hu : u ∈ arm.support) (hnr : u ≠ J.root) (hns : u ≠ s) (hl : J.graph.IsLink e u w) :
    e ∈ arm.edges ∧ w ∈ arm.support := by
  have hed : e ∈ arm.edges := harm.elim
    (fun h ↦ h ▸ (J.mainArm_interior s hs u (h ▸ hu) hnr hns).2 e w hl)
    (fun h ↦ h ▸ (J.secArm_interior s hs u (h ▸ hu) hnr hns).2 e w hl)
  exact ⟨hed, arm.mem_support_of_isLink_of_mem_edges hl.symm hed⟩

private lemma arm_walk_enter_of_start_notMem {α β : Type*} (J : ArmedRootedGraph α β)
    {s₀ a b : α ⊕ ℕ} (hs₀ : s₀ ∈ J.armTargets) {arm : J.graph.Walk J.root s₀}
    (harm : arm = J.mainArm s₀ hs₀ ∨ arm = J.secArm s₀ hs₀) {p : J.graph.Walk a b}
    (ha : a ∉ arm.support) (hb : b ∈ arm.support) (hroot : J.root ∉ p.support) :
    s₀ ∈ p.support := by
  induction p with
  | nil => exact (ha hb).elim
  | @cons x y z e h q ih =>
    have hroot_q : J.root ∉ q.support := fun hm ↦ hroot (by simp [hm])
    by_cases hy : y ∈ arm.support
    · have hynr : y ≠ J.root := fun hyr ↦ hroot_q (hyr ▸ q.start_mem_support)
      by_cases hys : y = s₀
      · subst hys; simp [Graph.Walk.start_mem_support]
      · exact (ha (armInterior_isLink_mem J hs₀ harm hy hynr hys h.symm).2).elim
    · rw [Graph.Walk.support_cons]; exact List.mem_cons_of_mem x (ih hy hb hroot_q)

lemma arm_len_ge_two_of_interior {α β : Type*} {J : ArmedRootedGraph α β}
    {s : α ⊕ ℕ} {arm : J.graph.Walk J.root s} {u : α ⊕ ℕ}
    (hu : u ∈ arm.support) (hnr : u ≠ J.root) (hns : u ≠ s) : 2 ≤ arm.length := by
  cases arm with
  | nil => simp only [Graph.Walk.support_nil, List.mem_singleton] at hu; exact (hnr hu).elim
  | cons _ _ q => cases q with
    | nil =>
      simp only [Graph.Walk.support_cons, Graph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hu; exact (hu.elim hnr hns).elim
    | cons _ _ _ => simp [Graph.Walk.length_cons]

lemma arm_firstVert_mem_armInteriors {α β : Type*} (J : ArmedRootedGraph α β)
    {s : α ⊕ ℕ} (hs : s ∈ J.armTargets) {arm : J.graph.Walk J.root s}
    (harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs) (h2 : 2 ≤ arm.length) :
    walkGetVert arm 1 ∈ arm.support ∧ walkGetVert arm 1 ≠ J.root ∧ walkGetVert arm 1 ≠ s ∧
      walkGetVert arm 1 ∈ J.armInteriors := by
  have hp : arm.IsPath := harm.elim (· ▸ J.mainArm_isPath s hs) (· ▸ J.secArm_isPath s hs)
  cases arm with
  | nil => simp [Graph.Walk.length_nil] at h2
  | @cons _ w _ e h q => cases q with
    | nil => simp [Graph.Walk.length_cons, Graph.Walk.length_nil] at h2
    | @cons _ w₂ _ e₂ h₂ q' =>
      have hpc := (Graph.Walk.isPath_cons e h (.cons e₂ h₂ q')).mp hp
      have hnd := hpc.1.support_nodup; rw [Graph.Walk.support_cons, List.nodup_cons] at hnd
      have hmem : w ∈ (Graph.Walk.cons e h (.cons e₂ h₂ q')).support := by simp
      have hnr : w ≠ J.root := fun heq ↦ hpc.2 (heq ▸ by simp)
      have hns : w ≠ s := fun heq ↦ hnd.1 (heq ▸ q'.end_mem_support)
      have hint : w ∈ J.armInteriors := (mem_armInteriors_iff J).mpr
        ⟨s, hs, harm.elim (fun ha ↦ Or.inl (ha ▸ hmem)) (fun ha ↦ Or.inr (ha ▸ hmem)), hnr, hns⟩
      simpa using (⟨hmem, hnr, hns, hint⟩ : w ∈ _ ∧ w ≠ J.root ∧ w ≠ s ∧ w ∈ J.armInteriors)

lemma arm_penult_is_interior {α β : Type*} (J : ArmedRootedGraph α β)
    {s : α ⊕ ℕ} (hs : s ∈ J.armTargets) {arm : J.graph.Walk J.root s}
    (harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs) (h2 : 2 ≤ arm.length) :
    let sp := (walkSplitLast arm (by omega)).1
    sp.penult ∈ arm.support ∧ sp.penult ≠ J.root ∧ sp.penult ≠ s := by
  have hp : arm.IsPath := harm.elim (· ▸ J.mainArm_isPath s hs) (· ▸ J.secArm_isPath s hs)
  rcases walkSplitLast arm (by omega) with ⟨⟨penult, _, link, pref⟩, hsp⟩; dsimp only
  refine ⟨by
      rw [hsp, Graph.Walk.support_append, List.mem_append]; exact Or.inl pref.end_mem_support,
    fun h0 ↦ ?_, link.ne⟩
  have hlen := congrArg Graph.Walk.length hsp
  rw [Graph.Walk.length_append, Graph.IsLink.length_toWalk] at hlen
  have hp_arm : (pref.append link.toWalk).IsPath := hsp ▸ hp
  rw [Graph.Walk.isPath_def, Graph.Walk.support_append, List.nodup_append] at hp_arm
  cases pref with
  | nil => simp [Graph.Walk.length_nil] at hlen; omega
  | cons _ _ q => exact ((Graph.Walk.isPath_cons ..).mp
      ((Graph.Walk.isPath_def _).mpr hp_arm.1)).2 (h0 ▸ q.end_mem_support)

end WalkHelpers

section RootNeighborsAndHasPosGeodesic
variable {α β : Type*}

/-- Neighbours of `J.root` in `J.graph`. -/
def rootNeighbors (J : ArmedRootedGraph α β) : Set (α ⊕ ℕ) :=
  {v | ∃ e, J.graph.IsLink e J.root v}
lemma rootNeighbors_def (J : ArmedRootedGraph α β) :
    rootNeighbors J = {v | ∃ e, J.graph.IsLink e J.root v} := by rfl
@[simp] lemma mem_rootNeighbors_iff (J : ArmedRootedGraph α β) (v : α ⊕ ℕ) :
    v ∈ rootNeighbors J ↔ ∃ e, J.graph.IsLink e J.root v := Iff.rfl
lemma root_notMem_rootNeighbors (J : ArmedRootedGraph α β) : J.root ∉ rootNeighbors J :=
  fun ⟨_, h⟩ ↦ J.loopless.not_isLoopAt _ _ h
lemma rootNeighbors_subset (J : ArmedRootedGraph α β) :
    rootNeighbors J ⊆ V(J.graph) \ {J.root} := fun _ ⟨_, h⟩ ↦
  ⟨h.right_mem, fun hvr ↦ J.loopless.not_isLoopAt _ J.root (hvr ▸ h)⟩
lemma finite_rootNeighbors (J : ArmedRootedGraph α β) : (rootNeighbors J).Finite :=
  (Set.toFinite V(J.graph)).subset ((rootNeighbors_subset J).trans Set.sdiff_subset)
lemma dist_eq_one_of_mem_rootNeighbors (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) : J.graph.dist J.root v = 1 := by
  obtain ⟨e, h⟩ := hv; simp [Graph.dist_def, Graph.edist_eq_one_iff_adj.mpr ⟨e, h⟩]
lemma mem_rootNeighbors_of_dist_eq_one (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hd : J.graph.dist J.root v = 1) : v ∈ rootNeighbors J := by
  have hvV : v ∈ V(J.graph) := by_contra fun hnv ↦ by
    have htop := Graph.edist_eq_top_of_not_reachable (G := J.graph) (x := J.root) (y := v)
      fun hr ↦ hnv hr.right_mem
    simp [Graph.dist_def, htop] at hd
  exact Graph.edist_eq_one_iff_adj.mp
    (by rw [← (J.connected.reachable J.root_mem hvV).coe_dist_eq_edist, hd]; rfl)

/-- `u` has a root geodesic beginning with a complete prescribed arm. -/
def HasPosGeodesic (J : ArmedRootedGraph α β) (u : α ⊕ ℕ) : Prop :=
  ∃ s, ∃ hs : s ∈ J.armTargets, ∃ p : J.graph.Walk s u,
    (J.mainArm s hs).length + p.length = J.graph.dist J.root u
lemma hasPosGeodesic_def (J : ArmedRootedGraph α β) (u : α ⊕ ℕ) :
    HasPosGeodesic J u ↔ ∃ s, ∃ hs : s ∈ J.armTargets, ∃ p : J.graph.Walk s u,
      (J.mainArm s hs).length + p.length = J.graph.dist J.root u := Iff.rfl
@[simp] lemma hasPosGeodesic_iff (J : ArmedRootedGraph α β) (u : α ⊕ ℕ) :
    HasPosGeodesic J u ↔ ∃ s, ∃ hs : s ∈ J.armTargets, ∃ p : J.graph.Walk s u,
      (J.mainArm s hs).length + p.length = J.graph.dist J.root u := Iff.rfl
lemma hasPosGeodesic_of_mem_armTargets (J : ArmedRootedGraph α β) {s : α ⊕ ℕ}
    (hs : s ∈ J.armTargets) : HasPosGeodesic J s :=
  ⟨s, hs, .nil, by simp [Graph.Walk.length_nil, J.mainArm_length s hs]⟩

private lemma arm_enter_dist_contra (J : ArmedRootedGraph α β) {s s₀ u : α ⊕ ℕ}
    (hs : s ∈ J.armTargets) (hs₀ : s₀ ∈ J.armTargets) (hne : s ≠ s₀)
    {arm : J.graph.Walk J.root s₀} (harm : arm = J.mainArm s₀ hs₀ ∨ arm = J.secArm s₀ hs₀)
    {p : J.graph.Walk s u} (hp : (J.mainArm s hs).length + p.length = J.graph.dist J.root u)
    (hum : u ∈ arm.support) (huns₀ : u ≠ s₀) (hroot_p : J.root ∉ p.support) : False := by
  classical
  have hs_not : s ∉ arm.support := fun hsm ↦ (J.armTargets_subset hs).2 <|
    J.arms_ne_disjoint_support s hs s₀ hs₀ hne _ (by simp [(J.mainArm s hs).end_mem_support])
      (List.mem_append.mpr (harm.elim (fun h ↦ Or.inl (h ▸ hsm)) (fun h ↦ Or.inr (h ▸ hsm))))
  obtain ⟨p₁, p₂, hp_eq⟩ := Graph.Walk.mem_support_iff_exists_append.mp
    (arm_walk_enter_of_start_notMem J hs₀ harm hs_not hum hroot_p)
  have hd₁ : J.graph.dist J.root s₀ ≤ (J.mainArm s hs).length + p₁.length := by
    rw [J.mainArm_length s hs]
    exact (J.connected.reachable J.root_mem (J.armTargets_subset hs).1).dist_triangle_left _
      |>.trans (Nat.add_le_add_left (Graph.Walk.dist_le p₁ (J.armTargets_subset hs).1) _)
  have htri := arm_takeUntil_length_eq_dist J hs₀ harm hum
  have hd₂ : J.graph.dist u s₀ ≤ p₂.length := by
    rw [J.graph.dist_comm]; exact Graph.Walk.dist_le p₂ (J.armTargets_subset hs₀).1
  have hpos₂ := (J.connected.reachable (arm.support_subset_vertexSet J.root_mem u hum)
    (J.armTargets_subset hs₀).1).pos_dist_of_ne huns₀
  have hplen : p.length = p₁.length + p₂.length := by
    simpa [Graph.Walk.length_append] using congrArg Graph.Walk.length hp_eq
  omega

lemma HasPosGeodesic.mem_ordVerts (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : HasPosGeodesic J u) : u ∈ J.ordVerts := by
  classical
  obtain ⟨s, hs, p, hp⟩ := hu; let q := (J.mainArm s hs).append p
  have hqp : q.IsPath :=
    isPath_of_length_eq_dist J.root_mem (by simpa [q, Graph.Walk.length_append] using hp)
  have huV := q.end_mem_vertexSet J.root_mem
  have hpos : 0 < J.graph.dist J.root u := by have := J.mainArm_length_pos hs; omega
  have hunr : u ≠ J.root := fun h ↦ by simp [h] at hpos
  refine (mem_ordVerts_iff J).mpr ⟨huV, hunr, fun hm ↦ ?_⟩
  obtain ⟨s₀, hs₀, hu_arm, _, huns₀⟩ := (mem_armInteriors_iff J).mp hm
  have hroot_p : J.root ∉ p.support := fun hr ↦ by
    cases p with
    | nil => simp at hr; exact (J.armTargets_subset hs).2 hr.symm
    | @cons _ _ _ e h p' =>
      have hnd := hqp.support_nodup; rw [Graph.Walk.support_append, List.nodup_append] at hnd
      rw [Graph.Walk.support_cons, List.mem_cons] at hr
      exact hnd.2.2 J.root (J.mainArm s hs).start_mem_support J.root
        (by rw [Graph.Walk.support_cons, List.tail_cons]
            exact hr.resolve_left (Ne.symm (J.armTargets_subset hs).2)) rfl
  rcases hu_arm with hum | hus
  · by_cases hss : s = s₀
    · subst hss; cases p with
      | nil => exact huns₀ rfl
      | cons _ _ _ =>
        have hnd := hqp.support_nodup; rw [Graph.Walk.support_append, List.nodup_append] at hnd
        exact hnd.2.2 u hum u (by simp [Graph.Walk.support_cons]) rfl
    · exact arm_enter_dist_contra J hs hs₀ hss (Or.inl rfl) hp hum huns₀ hroot_p
  · by_cases hss : s = s₀
    · subst hss; have htri := arm_takeUntil_length_eq_dist J hs₀ (Or.inr rfl) hus
      have hpos₂ := (J.connected.reachable huV (J.armTargets_subset hs₀).1).pos_dist_of_ne huns₀
      rw [J.mainArm_length s hs] at hp; omega
    · exact arm_enter_dist_contra J hs hs₀ hss (Or.inr rfl) hp hus huns₀ hroot_p

theorem hasPosGeodesic_iff_exists_isPath (J : ArmedRootedGraph α β) (u : α ⊕ ℕ) :
    HasPosGeodesic J u ↔
      ∃ s, ∃ hs : s ∈ J.armTargets, ∃ p : J.graph.Walk J.root u,
        p.IsPath ∧ p.length = J.graph.dist J.root u ∧
        ∃ r : J.graph.Walk s u,
          (p = (J.mainArm s hs).append r ∨ p = (J.secArm s hs).append r) :=
  ⟨fun ⟨s, hs, r, hr⟩ ↦ ⟨s, hs, (J.mainArm s hs).append r,
      isPath_of_length_eq_dist J.root_mem (by simpa [Graph.Walk.length_append] using hr),
      by simpa [Graph.Walk.length_append] using hr, r, Or.inl rfl⟩,
    fun ⟨s, hs, p, _, hlen, r, hp⟩ ↦ hp.elim
      (fun h ↦ ⟨s, hs, r, by simpa [h, Graph.Walk.length_append] using hlen⟩)
      (fun h ↦ ⟨s, hs, r, by
        have hml := J.mainArm_length s hs; have hsl := J.secArm_length s hs
        simpa [h, Graph.Walk.length_append, hml, hsl] using hlen⟩)⟩

private lemma exists_posGeodesic_parent (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (_hu : u ∈ J.ordVerts) (hntar : u ∉ J.armTargets) (hpos : HasPosGeodesic J u) :
    ∃ v e, J.graph.IsLink e v u ∧ v ∈ J.ordVerts ∧ HasPosGeodesic J v ∧
      J.graph.dist J.root v + 1 = J.graph.dist J.root u := by
  obtain ⟨s, hs, p, hp⟩ := hpos
  let sp := walkSplitLast p (Nat.pos_of_ne_zero fun h0 ↦
    hntar ((Graph.Walk.eq_of_length_eq_zero h0).symm ▸ hs))
  have hplen : p.length = sp.1.pref.length + 1 := by
    have := congrArg Graph.Walk.length sp.2; simpa [Graph.Walk.length_append] using this
  have hd_le : J.graph.dist J.root sp.1.penult ≤ (J.mainArm s hs).length + sp.1.pref.length :=
    (Graph.Walk.dist_le ((J.mainArm s hs).append sp.1.pref) J.root_mem).trans_eq
      (by simp [Graph.Walk.length_append])
  have htri := dist_le_add_one_of_isLink J sp.1.link
  have hpos_v : HasPosGeodesic J sp.1.penult := ⟨s, hs, sp.1.pref, by omega⟩
  exact ⟨sp.1.penult, sp.1.edge, sp.1.link, hpos_v.mem_ordVerts J, hpos_v, by omega⟩

private lemma exists_ord_geodesic_parent (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ J.ordVerts) (hntar : u ∉ J.armTargets) (hnpos : ¬ HasPosGeodesic J u) :
    ∃ v e, J.graph.IsLink e v u ∧
      ((v = J.root ∧ e ∈ J.ordEdges) ∨
        (v ∈ J.ordVerts \ J.armTargets ∧ ¬ HasPosGeodesic J v ∧ e ∈ J.ordEdges)) ∧
      J.graph.dist J.root v + 1 = J.graph.dist J.root u := by
  classical
  obtain ⟨huV, hunr, hu_nint⟩ := (mem_ordVerts_iff J).mp hu
  obtain ⟨p, -, hplen⟩ := (J.connected.reachable J.root_mem huV).exists_path_of_dist
  let sp := walkSplitLast p
    (hplen.symm ▸ (J.connected.reachable J.root_mem huV).pos_dist_of_ne hunr.symm)
  have hplen' : p.length = sp.1.pref.length + 1 := by
    have := congrArg Graph.Walk.length sp.2; simpa [Graph.Walk.length_append] using this
  have hd_le := Graph.Walk.dist_le sp.1.pref J.root_mem
  have htri := dist_le_add_one_of_isLink J sp.1.link
  have hdist : J.graph.dist J.root sp.1.penult + 1 = J.graph.dist J.root u := by omega
  have hv_nint : sp.1.penult ∉ J.armInteriors := fun hm ↦ by
    obtain ⟨s, hs, hum, hnr, hns⟩ := (mem_armInteriors_iff J).mp hm
    have hw_arm := hum.elim
      (fun h ↦ Or.inl (armInterior_isLink_mem J hs (Or.inl rfl) h hnr hns sp.1.link).2)
      (fun h ↦ Or.inr (armInterior_isLink_mem J hs (Or.inr rfl) h hnr hns sp.1.link).2)
    exact if hus : u = s then hntar (hus ▸ hs) else
      hu_nint ((mem_armInteriors_iff J).mpr ⟨s, hs, hw_arm, hunr, hus⟩)
  have he_ord : sp.1.edge ∈ J.ordEdges :=
    (mem_ordEdges_iff J).mpr ⟨sp.1.link.edge_mem, fun hm ↦ by
    obtain ⟨s, hs, hm'⟩ := (mem_armEdges_iff J).mp hm
    have hu_arm := hm'.elim
      (fun he ↦ Or.inl ((J.mainArm s hs).mem_support_of_isLink_of_mem_edges sp.1.link.symm he))
      (fun he ↦ Or.inr ((J.secArm s hs).mem_support_of_isLink_of_mem_edges sp.1.link.symm he))
    exact if hus : u = s then hntar (hus ▸ hs) else
      hu_nint ((mem_armInteriors_iff J).mpr ⟨s, hs, hu_arm, hunr, hus⟩)⟩
  by_cases hvr : sp.1.penult = J.root
  · exact ⟨sp.1.penult, sp.1.edge, sp.1.link, Or.inl ⟨hvr, he_ord⟩, hdist⟩
  · have hv_ord := (mem_ordVerts_iff J).mpr ⟨sp.1.link.left_mem, hvr, hv_nint⟩
    have hv_ntar : sp.1.penult ∉ J.armTargets := fun htar ↦ hnpos
      ⟨sp.1.penult, htar, sp.1.link.toWalk,
        by rw [J.mainArm_length _ htar, Graph.IsLink.length_toWalk, hdist]⟩
    have hv_npos : ¬ HasPosGeodesic J sp.1.penult := fun ⟨s, hs, r, hr⟩ ↦ hnpos
      ⟨s, hs, r.append sp.1.link.toWalk,
        by rw [Graph.Walk.length_append, Graph.IsLink.length_toWalk]; omega⟩
    exact ⟨sp.1.penult, sp.1.edge, sp.1.link, Or.inr ⟨⟨hv_ord, hv_ntar⟩, hv_npos, he_ord⟩, hdist⟩

private structure ArmIntWitness (J : ArmedRootedGraph α β) (u : α ⊕ ℕ) where
  target : α ⊕ ℕ
  htarget : target ∈ J.armTargets
  arm : J.graph.Walk J.root target
  harm : arm = J.mainArm target htarget ∨ arm = J.secArm target htarget
  hmem : u ∈ arm.support
  hnr : u ≠ J.root
  hnt : u ≠ target

private noncomputable def armInteriorData (J : ArmedRootedGraph α β) (u : α ⊕ ℕ)
    (hint : u ∈ J.armInteriors) : ArmIntWitness J u := by
  classical
  have hex := (mem_armInteriors_iff J).mp hint
  let s := Classical.choose hex; let hs := (Classical.choose_spec hex).1
  have hsp := (Classical.choose_spec hex).2
  exact ⟨s, hs, if u ∈ (J.mainArm s hs).support then J.mainArm s hs else J.secArm s hs,
    by split_ifs <;> simp, by split_ifs with h <;> [exact h; exact hsp.1.resolve_left h],
    hsp.2.1, hsp.2.2⟩

private noncomputable def armInteriorParent (J : ArmedRootedGraph α β) (u : α ⊕ ℕ)
    (hne : u ≠ J.root) (hint : u ∈ J.armInteriors) : (α ⊕ ℕ) × (β ⊕ ℕ) := by
  classical
  let d := armInteriorData J u hint
  let sp := walkSplitLast (d.arm.takeUntil u d.hmem)
    (Nat.pos_of_ne_zero fun h0 ↦ hne (Graph.Walk.eq_of_length_eq_zero h0).symm)
  exact (sp.1.penult, sp.1.edge)

private noncomputable def rootedParentPair (J : ArmedRootedGraph α β) (u : α ⊕ ℕ) :
    (α ⊕ ℕ) × (β ⊕ ℕ) := by
  classical
  exact if hu : u ∈ V(J.graph) then
    if hne : u = J.root then (J.root, Sum.inr 0)
    else if hint : u ∈ J.armInteriors then armInteriorParent J u hne hint
    else if htar : u ∈ J.armTargets then
      let sp := walkSplitLast (J.mainArm u htar) (J.mainArm_length_pos htar)
      (sp.1.penult, sp.1.edge)
    else
      have hu_ord : u ∈ J.ordVerts := (mem_ordVerts_iff J).mpr ⟨hu, hne, hint⟩
      if hpos : HasPosGeodesic J u then
        let hex := exists_posGeodesic_parent J hu_ord htar hpos
        (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
      else
        let hex := exists_ord_geodesic_parent J hu_ord htar hpos
        (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
  else (J.root, Sum.inr 0)

/-- Parent of `u` in the main-arm-preferring shortest-path tree rooted at `J.root`. -/
noncomputable def rootedParent (J : ArmedRootedGraph α β) (u : α ⊕ ℕ) : α ⊕ ℕ :=
  (rootedParentPair J u).1
/-- Parent edge connecting `rootedParent J u` to `u` in the shortest-path tree. -/
noncomputable def rootedParentEdge (J : ArmedRootedGraph α β) (u : α ⊕ ℕ) : β ⊕ ℕ :=
  (rootedParentPair J u).2
lemma rootedParent_self (J : ArmedRootedGraph α β) : rootedParent J J.root = J.root := by
  classical simp [rootedParent, rootedParentPair, J.root_mem]

theorem rootedParent_link (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} (hu : u ∈ V(J.graph))
    (hne : u ≠ J.root) :
    J.graph.IsLink (rootedParentEdge J u) (rootedParent J u) u ∧
      J.graph.dist J.root (rootedParent J u) + 1 = J.graph.dist J.root u := by
  classical
  simp only [rootedParent, rootedParentEdge, rootedParentPair, hu, hne, ↓reduceDIte]
  split_ifs with hint htar hpos
  · dsimp only [armInteriorParent]
    set d := armInteriorData J u hint
    set sp := walkSplitLast (d.arm.takeUntil u d.hmem)
      (Nat.pos_of_ne_zero fun h0 ↦ hne (Graph.Walk.eq_of_length_eq_zero h0).symm)
    have hlen : sp.1.pref.length + 1 = (d.arm.takeUntil u d.hmem).length := by
      have := congrArg Graph.Walk.length sp.2; simpa [Graph.Walk.length_append] using this.symm
    have htd := (arm_takeUntil_length_eq_dist J d.htarget d.harm d.hmem).1
    have hd1 := Graph.Walk.dist_le sp.1.pref J.root_mem
    have htri := dist_le_add_one_of_isLink J sp.1.link
    exact ⟨sp.1.link, by omega⟩
  · set sp := walkSplitLast (J.mainArm u htar) (J.mainArm_length_pos htar)
    have hlen : sp.1.pref.length + 1 = (J.mainArm u htar).length := by
      have := congrArg Graph.Walk.length sp.2; simpa [Graph.Walk.length_append] using this.symm
    have hml := J.mainArm_length u htar
    have hd1 := Graph.Walk.dist_le sp.1.pref J.root_mem
    have htri := dist_le_add_one_of_isLink J sp.1.link
    dsimp only; exact ⟨sp.1.link, by omega⟩
  · have hs := Classical.choose_spec (Classical.choose_spec
      (exists_posGeodesic_parent J ((mem_ordVerts_iff J).mpr ⟨hu, hne, hint⟩) htar hpos))
    exact ⟨hs.1, hs.2.2.2⟩
  · have hs := Classical.choose_spec (Classical.choose_spec
      (exists_ord_geodesic_parent J ((mem_ordVerts_iff J).mpr ⟨hu, hne, hint⟩) htar hpos))
    exact ⟨hs.1, hs.2.2⟩

private lemma rootedParent_armInterior_spec (J : ArmedRootedGraph α β) {s u : α ⊕ ℕ}
    (hs : s ∈ J.armTargets) {arm : J.graph.Walk J.root s}
    (harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs) {v : α ⊕ ℕ} {e : β ⊕ ℕ}
    (hl : J.graph.IsLink e v u) (pref : J.graph.Walk J.root v) (suf : J.graph.Walk u s)
    (hnr : u ≠ J.root) (hns : u ≠ s) (heq : arm = pref.append (.cons e hl suf)) :
    rootedParent J u = v ∧ rootedParentEdge J u = e := by
  classical
  have hu' : u ∈ arm.support := by
    rw [heq, Graph.Walk.support_append, List.mem_append]; exact Or.inr (by simp)
  have hint : u ∈ J.armInteriors := (mem_armInteriors_iff J).mpr
    ⟨s, hs, harm.elim (fun h ↦ Or.inl (h ▸ hu')) (fun h ↦ Or.inr (h ▸ hu')), hnr, hns⟩
  simp only [rootedParent, rootedParentEdge, rootedParentPair, hl.right_mem, hnr, hint,
    ↓reduceDIte,
    armInteriorParent]
  have haux : ∀ (t : α ⊕ ℕ) (ht : t ∈ J.armTargets) (arm' : J.graph.Walk J.root t)
      (harm' : arm' = J.mainArm t ht ∨ arm' = J.secArm t ht) (hmem' : u ∈ arm'.support)
      (hnt' : u ≠ t) (hpos : 0 < (arm'.takeUntil u hmem').length),
      let sp := walkSplitLast (arm'.takeUntil u hmem') hpos
      sp.1.penult = v ∧ sp.1.edge = e := by
    intro t ht arm' harm' hmem' hnt' hpos
    let sp := walkSplitLast (arm'.takeUntil u hmem') hpos
    obtain ⟨hs_eq, hm_or⟩ := armInteriors_unique_arm J ht hs harm' harm hmem' hu' hnr hnt'
    subst hs_eq
    have heq_arm : arm' = arm :=
      hm_or.elim (fun h ↦ h.1.trans h.2.symm) (fun h ↦ h.1.trans h.2.symm)
    have hsplit1 :
        arm' = sp.1.pref.append (.cons sp.1.edge sp.1.link (arm'.dropUntil u hmem')) := by
      have hta := arm'.takeUntil_append_dropUntil hmem'
      rw [sp.2, ← Graph.Walk.append_assoc, Graph.IsLink.toWalk_eq_cons, Graph.Walk.cons_append,
        Graph.Walk.nil_append] at hta; exact hta.symm
    exact walk_append_cons_unique
      (harm'.elim (· ▸ J.mainArm_isPath t ht) (· ▸ J.secArm_isPath t ht))
      hsplit1 (heq_arm.trans heq)
  let d := armInteriorData J u hint
  exact haux d.target d.htarget d.arm d.harm d.hmem d.hnt _

private lemma rootedParent_armTarget_spec (J : ArmedRootedGraph α β) {s : α ⊕ ℕ}
    (hs : s ∈ J.armTargets) {v : α ⊕ ℕ} {e : β ⊕ ℕ} (hl : J.graph.IsLink e v s)
    (pref : J.graph.Walk J.root v) (heq : J.mainArm s hs = pref.append hl.toWalk) :
    rootedParent J s = v ∧ rootedParentEdge J s = e := by
  classical
  have hs_ord := (mem_ordVerts_iff J).mp (J.armTargets_subset_ordVerts hs)
  simp only [rootedParent, rootedParentEdge, rootedParentPair, hs_ord.1, hs_ord.2.1, hs_ord.2.2,
    hs, ↓reduceDIte]
  let sp := walkSplitLast (J.mainArm s hs) (J.mainArm_length_pos hs)
  exact walk_append_cons_unique (J.mainArm_isPath s hs)
    (by rw [← Graph.IsLink.toWalk_eq_cons]; exact sp.2)
    (by rw [← Graph.IsLink.toWalk_eq_cons]; exact heq)

private lemma rootedParent_posGeodesic_props (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ J.ordVerts \ J.armTargets) (hpos : HasPosGeodesic J u) :
    rootedParent J u ∈ J.ordVerts ∧ HasPosGeodesic J (rootedParent J u) := by
  classical
  have hu' := (mem_ordVerts_iff J).mp hu.1
  simp only [rootedParent, rootedParentPair, hu'.1, hu'.2.1, hu'.2.2, hu.2, hpos, ↓reduceDIte]
  have hs :=
    Classical.choose_spec (Classical.choose_spec (exists_posGeodesic_parent J hu.1 hu.2 hpos))
  exact ⟨hs.2.1, hs.2.2.1⟩

lemma rootedParent_not_posGeodesic_props (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ J.ordVerts \ J.armTargets) (hnpos : ¬ HasPosGeodesic J u) :
    (rootedParent J u = J.root ∨
      (rootedParent J u ∈ J.ordVerts \ J.armTargets ∧ ¬ HasPosGeodesic J (rootedParent J u))) ∧
      rootedParentEdge J u ∈ J.ordEdges := by
  classical
  have hu' := (mem_ordVerts_iff J).mp hu.1
  simp only [rootedParent, rootedParentEdge, rootedParentPair, hu'.1, hu'.2.1, hu'.2.2, hu.2,
    hnpos, ↓reduceDIte]
  have hs := Classical.choose_spec
    (Classical.choose_spec (exists_ord_geodesic_parent J hu.1 hu.2 hnpos))
  rcases hs.2.1 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
    [exact ⟨Or.inl h1, h2⟩; exact ⟨Or.inr ⟨h1, h2⟩, h3⟩]

private noncomputable def rootedTreeWalkAux (J : ArmedRootedGraph α β) :
    ∀ (d : ℕ) (u : α ⊕ ℕ), u ∈ V(J.graph) → J.graph.dist J.root u = d → J.graph.Walk J.root u
  | 0, u, hu, hd => ((J.connected.reachable J.root_mem hu).dist_eq_zero_iff.mp hd).symm ▸ .nil
  | d + 1, u, hu, hd =>
    have hne : u ≠ J.root := fun h ↦ by simp [h] at hd
    have hlink := rootedParent_link J hu hne
    (rootedTreeWalkAux J d (rootedParent J u) hlink.1.left_mem (by omega)).append hlink.1.toWalk

/-- Main-arm-preferring shortest-path tree walk from `J.root` to `u ∈ V(J.graph)`. -/
noncomputable def rootedTreeWalk (J : ArmedRootedGraph α β) (u : α ⊕ ℕ)
    (hu : u ∈ V(J.graph)) : J.graph.Walk J.root u :=
  rootedTreeWalkAux J (J.graph.dist J.root u) u hu rfl

@[simp] lemma rootedTreeWalk_root (J : ArmedRootedGraph α β) :
    rootedTreeWalk J J.root J.root_mem = .nil := by simp [rootedTreeWalk, rootedTreeWalkAux]

lemma rootedTreeWalk_congr_right (J : ArmedRootedGraph α β) {u v : α ⊕ ℕ}
    (hu : u ∈ V(J.graph)) (hv : v ∈ V(J.graph)) (huv : u = v) :
    rootedTreeWalk J u hu = (rootedTreeWalk J v hv).copy rfl huv.symm := by
  subst huv; simp [Graph.Walk.copy_rfl_rfl]

theorem rootedTreeWalk_parent (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} (hu : u ∈ V(J.graph))
    (hne : u ≠ J.root) :
    rootedTreeWalk J u hu =
      (rootedTreeWalk J (rootedParent J u) (rootedParent_link J hu hne).1.left_mem).append
        (rootedParent_link J hu hne).1.toWalk := by
  have hlink := rootedParent_link J hu hne
  have haux : ∀ (k : ℕ) (hk : J.graph.dist J.root u = k),
      rootedTreeWalkAux J k u hu hk =
        (rootedTreeWalkAux J (J.graph.dist J.root (rootedParent J u)) (rootedParent J u)
          hlink.1.left_mem rfl).append hlink.1.toWalk := fun k hk ↦ by
    cases k with
    | zero => exact (hne ((J.connected.reachable J.root_mem hu).dist_eq_zero_iff.mp hk).symm).elim
    | succ m =>
      have hm : m = J.graph.dist J.root (rootedParent J u) := by omega
      subst hm; rfl
  exact haux (J.graph.dist J.root u) rfl

theorem rootedTreeWalk_length (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} (hu : u ∈ V(J.graph)) :
    (rootedTreeWalk J u hu).length = J.graph.dist J.root u := by
  generalize hd : J.graph.dist J.root u = d; induction d generalizing u with
  | zero =>
    have h0 := ((J.connected.reachable J.root_mem hu).dist_eq_zero_iff.mp hd).symm
    subst h0; simp [Graph.Walk.length_nil]
  | succ m ih =>
    have hne : u ≠ J.root := fun h ↦ by simp [h] at hd
    have hlink := rootedParent_link J hu hne
    rw [rootedTreeWalk_parent J hu hne, Graph.Walk.length_append, Graph.IsLink.length_toWalk,
      ih hlink.1.left_mem (by omega)]

theorem rootedTreeWalk_isPath (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} (hu : u ∈ V(J.graph)) :
    (rootedTreeWalk J u hu).IsPath :=
  isPath_of_length_eq_dist J.root_mem (rootedTreeWalk_length J hu)

lemma rootedTreeWalk_takeUntil (J : ArmedRootedGraph α β) [DecidableEq (α ⊕ ℕ)]
    {u v : α ⊕ ℕ} (hu : u ∈ V(J.graph)) (hv : v ∈ (rootedTreeWalk J u hu).support) :
    (rootedTreeWalk J u hu).takeUntil v hv =
      rootedTreeWalk J v ((rootedTreeWalk J u hu).support_subset_vertexSet J.root_mem v hv) := by
  generalize hd : J.graph.dist J.root u = d; induction d generalizing u with
  | zero =>
    have h0 := ((J.connected.reachable J.root_mem hu).dist_eq_zero_iff.mp hd).symm
    subst h0; simp only [rootedTreeWalk_root, Graph.Walk.support_nil, List.mem_singleton] at hv
    subst hv; simp [Graph.Walk.takeUntil_first]
  | succ m ih =>
    have hne : u ≠ J.root := fun h ↦ by simp [h] at hd
    by_cases hvu : v = u
    · subst hvu
      simpa using takeUntil_append_left (r := .nil) (by simpa using rootedTreeWalk_isPath J hu)
    · have hlink := rootedParent_link J hu hne; have htw := rootedTreeWalk_parent J hu hne
      have hv_p : v ∈ (rootedTreeWalk J (rootedParent J u) hlink.1.left_mem).support := by
        have hv' := hv
        rw [htw, Graph.Walk.support_append, Graph.IsLink.support_toWalk, List.tail_cons,
          List.mem_append, List.mem_singleton] at hv'
        exact hv'.resolve_right hvu
      exact (takeUntil_congr htw hv).trans
        ((takeUntil_append_of_mem_left (htw ▸ rootedTreeWalk_isPath J hu) hv_p).trans
          (ih hlink.1.left_mem hv_p (by omega)))

lemma rootedTreeWalk_armInterior (J : ArmedRootedGraph α β) [DecidableEq (α ⊕ ℕ)]
    {s : α ⊕ ℕ} (hs : s ∈ J.armTargets) {arm : J.graph.Walk J.root s}
    (harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs) {u : α ⊕ ℕ}
    (hum : u ∈ arm.support) (hns : u ≠ s) (hu : u ∈ V(J.graph)) :
    rootedTreeWalk J u hu = arm.takeUntil u hum := by
  have harm_p : arm.IsPath := harm.elim (· ▸ J.mainArm_isPath s hs) (· ▸ J.secArm_isPath s hs)
  generalize hd : J.graph.dist J.root u = d; induction d generalizing u with
  | zero =>
    have h0 := ((J.connected.reachable J.root_mem hu).dist_eq_zero_iff.mp hd).symm
    subst h0; simp [Graph.Walk.takeUntil_first]
  | succ m ih =>
    have hnr : u ≠ J.root := fun h ↦ by simp [h] at hd
    let sp := walkSplitLast (arm.takeUntil u hum)
      (Nat.pos_of_ne_zero fun h0 ↦ hnr (Graph.Walk.eq_of_length_eq_zero h0).symm)
    let spv := sp.1; have hsp : arm.takeUntil u hum = spv.pref.append spv.link.toWalk := sp.2
    have hsplit : arm = spv.pref.append (.cons spv.edge spv.link (arm.dropUntil u hum)) := by
      have hta := arm.takeUntil_append_dropUntil hum
      rw [hsp, ← Graph.Walk.append_assoc, Graph.IsLink.toWalk_eq_cons, Graph.Walk.cons_append,
        Graph.Walk.nil_append] at hta; exact hta.symm
    obtain ⟨hp_eq, he_eq⟩ :=
      rootedParent_armInterior_spec J hs harm spv.link spv.pref (arm.dropUntil u hum)
        hnr hns hsplit
    have hlink := rootedParent_link J hu hnr
    have hp_arm : spv.penult ∈ arm.support := arm.support_takeUntil_subset_support hum (hsp ▸ by
      rw [Graph.Walk.support_append, List.mem_append]; exact Or.inl spv.pref.end_mem_support)
    have hp_ns : spv.penult ≠ s := fun hps ↦ by
      have hnd := harm_p.support_nodup
      rw [hsplit, Graph.Walk.support_append, List.nodup_append] at hnd
      exact hnd.2.2 s (hps ▸ spv.pref.end_mem_support) s (by
        rw [Graph.Walk.support_cons, List.tail_cons]
        exact (arm.dropUntil u hum).end_mem_support) rfl
    have htake : arm.takeUntil spv.penult hp_arm = spv.pref := by
      have hsplit' : arm = spv.pref.append (spv.link.toWalk.append (arm.dropUntil u hum)) := by
        rw [Graph.IsLink.toWalk_eq_cons, Graph.Walk.cons_append, Graph.Walk.nil_append]
        exact hsplit
      convert takeUntil_append_left (hsplit' ▸ harm_p)
    have hih := ih hp_arm hp_ns (hp_eq ▸ hlink.1.left_mem) (by rw [← hp_eq]; omega)
    rw [rootedTreeWalk_parent J hu hnr,
      rootedTreeWalk_congr_right J hlink.1.left_mem (hp_eq ▸ hlink.1.left_mem) hp_eq, hih, htake]
    apply Graph.Walk.ext_edges
    rw [Graph.Walk.edges_append, Graph.Walk.edges_copy, Graph.IsLink.edges_toWalk, he_eq, hsp,
      Graph.Walk.edges_append, Graph.IsLink.edges_toWalk]

theorem rootedTreeWalk_armTarget (J : ArmedRootedGraph α β) {s : α ⊕ ℕ}
    (hs : s ∈ J.armTargets) : rootedTreeWalk J s (J.armTargets_subset hs).1 = J.mainArm s hs := by
  classical
  have hsV := (J.armTargets_subset hs).1; have hnr : s ≠ J.root := (J.armTargets_subset hs).2
  let sp := walkSplitLast (J.mainArm s hs) (J.mainArm_length_pos hs); let spv := sp.1
  have hsp : J.mainArm s hs = spv.pref.append spv.link.toWalk := sp.2
  obtain ⟨hp_eq, he_eq⟩ := rootedParent_armTarget_spec J hs spv.link spv.pref hsp
  have hlink := rootedParent_link J hsV hnr
  have hp_arm : spv.penult ∈ (J.mainArm s hs).support := by
    rw [hsp, Graph.Walk.support_append, List.mem_append]; exact Or.inl spv.pref.end_mem_support
  have htake : (J.mainArm s hs).takeUntil spv.penult hp_arm = spv.pref := by
    convert takeUntil_append_left (hsp ▸ J.mainArm_isPath s hs)
  have hw := rootedTreeWalk_armInterior J hs (Or.inl rfl) hp_arm spv.link.ne
    (hp_eq ▸ hlink.1.left_mem)
  rw [rootedTreeWalk_parent J hsV hnr,
    rootedTreeWalk_congr_right J hlink.1.left_mem (hp_eq ▸ hlink.1.left_mem) hp_eq, hw, htake]
  apply Graph.Walk.ext_edges
  rw [Graph.Walk.edges_append, Graph.Walk.edges_copy, Graph.IsLink.edges_toWalk, he_eq, hsp,
    Graph.Walk.edges_append, Graph.IsLink.edges_toWalk]

theorem rootedTreeWalk_of_hasPosGeodesic (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ V(J.graph)) (hpos : HasPosGeodesic J u) :
    ∃ s, ∃ hs : s ∈ J.armTargets, ∃ r : J.graph.Walk s u,
      rootedTreeWalk J u hu = (J.mainArm s hs).append r ∧ ∀ w ∈ r.support, w ∈ J.ordVerts := by
  generalize hd : J.graph.dist J.root u = d; induction d generalizing u with
  | zero =>
    have h0 := ((J.connected.reachable J.root_mem hu).dist_eq_zero_iff.mp hd).symm
    exact (J.root_notMem_ordVerts (h0 ▸ hpos.mem_ordVerts J)).elim
  | succ m ih =>
    by_cases htar : u ∈ J.armTargets
    · exact ⟨u, htar, .nil, by simp [rootedTreeWalk_armTarget J htar], fun w hw ↦ by
        simp only [Graph.Walk.support_nil, List.mem_singleton] at hw
        exact hw ▸ J.armTargets_subset_ordVerts htar⟩
    · have hne : u ≠ J.root := fun h ↦ J.root_notMem_ordVerts (h ▸ hpos.mem_ordVerts J)
      have hvp := rootedParent_posGeodesic_props J ⟨hpos.mem_ordVerts J, htar⟩ hpos
      have hlink := rootedParent_link J hu hne
      obtain ⟨s, hs, r', hr', hr'_ord⟩ := ih hlink.1.left_mem hvp.2 (by omega)
      refine ⟨s, hs, r'.append hlink.1.toWalk, ?_, fun w hw ↦ ?_⟩
      · rw [rootedTreeWalk_parent J hu hne, hr', Graph.Walk.append_assoc]
      · rw [Graph.Walk.support_append, Graph.IsLink.support_toWalk, List.tail_cons,
          List.mem_append, List.mem_singleton] at hw
        exact hw.elim (hr'_ord w) (· ▸ hpos.mem_ordVerts J)

lemma rootedTreeWalk_of_not_hasPosGeodesic (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu_ord : u ∈ J.ordVerts) (hnpos : ¬ HasPosGeodesic J u) :
    (∀ w ∈ (rootedTreeWalk J u (J.ordVerts_subset hu_ord)).support,
      w = J.root ∨ (w ∈ J.ordVerts \ J.armTargets ∧ ¬ HasPosGeodesic J w)) ∧
      (∀ e ∈ (rootedTreeWalk J u (J.ordVerts_subset hu_ord)).edges, e ∈ J.ordEdges) := by
  generalize hd : J.graph.dist J.root u = d; induction d generalizing u with
  | zero =>
    have h0 := ((J.connected.reachable J.root_mem
      (J.ordVerts_subset hu_ord)).dist_eq_zero_iff.mp hd).symm
    exact (J.root_notMem_ordVerts (h0 ▸ hu_ord)).elim
  | succ m ih =>
    have hne : u ≠ J.root := fun h ↦ J.root_notMem_ordVerts (h ▸ hu_ord)
    have hntar : u ∉ J.armTargets := fun htar ↦ hnpos (hasPosGeodesic_of_mem_armTargets J htar)
    have hlink := rootedParent_link J (J.ordVerts_subset hu_ord) hne
    rw [rootedTreeWalk_parent J (J.ordVerts_subset hu_ord) hne]
    obtain ⟨hpr_or, he_ord⟩ := rootedParent_not_posGeodesic_props J ⟨hu_ord, hntar⟩ hnpos
    rcases hpr_or with hpr | ⟨hp_ord, hp_npos⟩
    · have htr := rootedTreeWalk_congr_right J hlink.1.left_mem J.root_mem hpr
      rw [rootedTreeWalk_root] at htr
      refine ⟨fun w hw ↦ ?_, fun e he ↦ ?_⟩
      · rw [htr, Graph.Walk.support_append, Graph.Walk.support_copy, Graph.Walk.support_nil,
          Graph.IsLink.support_toWalk, List.tail_cons, List.mem_append, List.mem_singleton,
          List.mem_singleton] at hw
        exact hw.elim Or.inl fun hwu ↦ Or.inr ⟨⟨hwu ▸ hu_ord, hwu ▸ hntar⟩, hwu ▸ hnpos⟩
      · rw [htr, Graph.Walk.edges_append, Graph.Walk.edges_copy, Graph.Walk.edges_nil,
          Graph.IsLink.edges_toWalk, List.nil_append, List.mem_singleton] at he
        exact he ▸ he_ord
    · obtain ⟨ih_w, ih_e⟩ := ih hp_ord.1 hp_npos (by omega)
      refine ⟨fun w hw ↦ ?_, fun e he ↦ ?_⟩
      · rw [Graph.Walk.support_append, Graph.IsLink.support_toWalk, List.tail_cons,
          List.mem_append, List.mem_singleton] at hw
        exact hw.elim (ih_w w) fun hwu ↦ Or.inr ⟨⟨hwu ▸ hu_ord, hwu ▸ hntar⟩, hwu ▸ hnpos⟩
      · rw [Graph.Walk.edges_append, Graph.IsLink.edges_toWalk,
          List.mem_append, List.mem_singleton] at he
        exact he.elim (ih_e e) (· ▸ he_ord)

/-- First vertex after `J.root` on `rootedTreeWalk J u` (the tree branch label of `u`). -/
noncomputable def branchRoot (J : ArmedRootedGraph α β) (u : α ⊕ ℕ) : α ⊕ ℕ := by
  classical
  exact if hu : u ∈ V(J.graph) then
    if u = J.root then J.root else walkGetVert (rootedTreeWalk J u hu) 1
  else u

@[simp] lemma branchRoot_root (J : ArmedRootedGraph α β) : branchRoot J J.root = J.root := by
  classical simp [branchRoot, J.root_mem]

lemma branchRoot_apply (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} (hu : u ∈ V(J.graph))
    (hne : u ≠ J.root) : branchRoot J u = walkGetVert (rootedTreeWalk J u hu) 1 := by
  classical simp [branchRoot, hu, hne]

lemma branchRoot_mem_rootNeighbors (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ V(J.graph)) (hne : u ≠ J.root) : branchRoot J u ∈ rootNeighbors J := by
  classical
  have hlen : 0 < (rootedTreeWalk J u hu).length := by
    rw [rootedTreeWalk_length J hu]
    exact (J.connected.reachable J.root_mem hu).pos_dist_of_ne hne.symm
  have hbr : branchRoot J u = walkGetVert (rootedTreeWalk J u hu) 1 := by
    simp [branchRoot, hu, hne]
  rw [hbr]; cases hwalk : rootedTreeWalk J u hu with
  | nil => simp [hwalk, Graph.Walk.length_nil] at hlen
  | cons e h _ => rw [walkGetVert_cons_succ, walkGetVert_zero]; exact ⟨e, h⟩

lemma branchRoot_mem_vertexSet (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} (hu : u ∈ V(J.graph))
    (hne : u ≠ J.root) : branchRoot J u ∈ V(J.graph) \ {J.root} :=
  rootNeighbors_subset J (branchRoot_mem_rootNeighbors J hu hne)

lemma branchRoot_mem_rootedTreeWalk (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ V(J.graph)) (hne : u ≠ J.root) :
    branchRoot J u ∈ (rootedTreeWalk J u hu).support := by
  classical
  have hlen : 0 < (rootedTreeWalk J u hu).length := by
    rw [rootedTreeWalk_length J hu]
    exact (J.connected.reachable J.root_mem hu).pos_dist_of_ne hne.symm
  have hbr : branchRoot J u = walkGetVert (rootedTreeWalk J u hu) 1 := by
    simp [branchRoot, hu, hne]
  rw [hbr]; cases hw : rootedTreeWalk J u hu with
  | nil => simp [hw, Graph.Walk.length_nil] at hlen
  | cons _ _ q => simp [Graph.Walk.support_cons, q.start_mem_support]

lemma branchRoot_of_rootNeighbors (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) : branchRoot J v = v := by
  classical
  have hvV := (rootNeighbors_subset J hv).1
  have hvnr : v ≠ J.root := (rootNeighbors_subset J hv).2
  have hbr : branchRoot J v = walkGetVert (rootedTreeWalk J v hvV) 1 := by
    simp [branchRoot, hvV, hvnr]
  exact hbr ▸ walkGetVert_of_length_le _
    (by rw [rootedTreeWalk_length J hvV, dist_eq_one_of_mem_rootNeighbors J hv])

lemma branchRoot_idempotent (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ V(J.graph)) (hne : u ≠ J.root) : branchRoot J (branchRoot J u) = branchRoot J u :=
  branchRoot_of_rootNeighbors J (branchRoot_mem_rootNeighbors J hu hne)

lemma branchRoot_eq_of_mem_rootedTreeWalk (J : ArmedRootedGraph α β) {u v : α ⊕ ℕ}
    (hu : u ∈ V(J.graph)) (hv : v ∈ (rootedTreeWalk J u hu).support) (hvnr : v ≠ J.root) :
    branchRoot J v = branchRoot J u := by
  classical
  have hvV := (rootedTreeWalk J u hu).support_subset_vertexSet J.root_mem v hv
  have hunr : u ≠ J.root := fun h0 ↦ by
    subst h0; simp only [rootedTreeWalk_root, Graph.Walk.support_nil, List.mem_singleton] at hv
    exact hvnr hv
  have hlen : 0 < (rootedTreeWalk J v hvV).length := by
    rw [rootedTreeWalk_length J hvV]
    exact (J.connected.reachable J.root_mem hvV).pos_dist_of_ne hvnr.symm
  have hu_eq : rootedTreeWalk J u hu =
      (rootedTreeWalk J v hvV).append ((rootedTreeWalk J u hu).dropUntil v hv) := by
    rw [← rootedTreeWalk_takeUntil J hu hv, (rootedTreeWalk J u hu).takeUntil_append_dropUntil hv]
  simp only [branchRoot, hvV, hvnr, hu, hunr, ↓reduceDIte, ↓reduceIte]
  rw [hu_eq, walkGetVert_one_append hlen]

lemma branchRoot_parent (J : ArmedRootedGraph α β) {u : α ⊕ ℕ} (hu : u ∈ V(J.graph))
    (hne : u ≠ J.root) (hp_ne : rootedParent J u ≠ J.root) :
    branchRoot J (rootedParent J u) = branchRoot J u :=
  branchRoot_eq_of_mem_rootedTreeWalk J hu (by
    rw [rootedTreeWalk_parent J hu hne, Graph.Walk.support_append, List.mem_append]
    exact Or.inl (rootedTreeWalk J (rootedParent J u) _).end_mem_support) hp_ne

lemma branchRoot_armTarget (J : ArmedRootedGraph α β) {s : α ⊕ ℕ} (hs : s ∈ J.armTargets) :
    branchRoot J s = walkGetVert (J.mainArm s hs) 1 := by
  classical
  have hsnr : s ≠ J.root := (J.armTargets_subset hs).2
  simp only [branchRoot, (J.armTargets_subset hs).1, hsnr, ↓reduceDIte, ↓reduceIte,
    rootedTreeWalk_armTarget J hs]

lemma branchRoot_mainArm_mem (J : ArmedRootedGraph α β) {s : α ⊕ ℕ} (hs : s ∈ J.armTargets)
    {u : α ⊕ ℕ} (hu : u ∈ (J.mainArm s hs).support) (hnr : u ≠ J.root) :
    branchRoot J u = walkGetVert (J.mainArm s hs) 1 := by
  classical
  exact if hus : u = s then hus ▸ branchRoot_armTarget J hs else
    (branchRoot_eq_of_mem_rootedTreeWalk J (J.armTargets_subset hs).1
      (by rwa [rootedTreeWalk_armTarget J hs]) hnr).trans (branchRoot_armTarget J hs)

lemma branchRoot_secArm_interior (J : ArmedRootedGraph α β) {s : α ⊕ ℕ} (hs : s ∈ J.armTargets)
    {u : α ⊕ ℕ} (hu : u ∈ (J.secArm s hs).support) (hnr : u ≠ J.root) (hns : u ≠ s) :
    branchRoot J u = walkGetVert (J.secArm s hs) 1 := by
  classical
  have huV := (J.secArm s hs).support_subset_vertexSet J.root_mem u hu
  have htw := rootedTreeWalk_armInterior J hs (Or.inr rfl) hu hns huV
  have hsplit := (J.secArm s hs).takeUntil_append_dropUntil hu
  have hpos' : 0 < ((J.secArm s hs).takeUntil u hu).length :=
    Nat.pos_of_ne_zero fun h0 ↦ hnr (Graph.Walk.eq_of_length_eq_zero h0).symm
  simp only [branchRoot, huV, hnr, ↓reduceDIte, ↓reduceIte]; rw [htw]
  have heq := congrArg (fun w ↦ walkGetVert w 1) hsplit; rwa [walkGetVert_one_append hpos'] at heq

lemma branchRoot_eq_of_isLink_arm (J : ArmedRootedGraph α β) {s : α ⊕ ℕ} (hs : s ∈ J.armTargets)
    {arm : J.graph.Walk J.root s} (harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs)
    {u w : α ⊕ ℕ} {e : β ⊕ ℕ} (hu : u ∈ arm.support) (hnr : u ≠ J.root) (hns : u ≠ s)
    (hl : J.graph.IsLink e u w) (hwnr : w ≠ J.root)
    (hcond : arm = J.mainArm s hs ∨ w ≠ s) : branchRoot J w = branchRoot J u := by
  have hw := (armInterior_isLink_mem J hs harm hu hnr hns hl).2
  rcases harm with rfl | rfl
  · exact (branchRoot_mainArm_mem J hs hw hwnr).trans (branchRoot_mainArm_mem J hs hu hnr).symm
  · have hws : w ≠ s := hcond.resolve_left fun h ↦
      J.arms_disjoint_edges s hs (h ▸ (J.secArm_interior s hs u hu hnr hns).2 e w hl)
        ((J.secArm_interior s hs u hu hnr hns).2 e w hl)
    exact (branchRoot_secArm_interior J hs hw hwnr hws).trans
      (branchRoot_secArm_interior J hs hu hnr hns).symm

lemma rootedTreeWalk_disjoint_of_branchRoot_ne (J : ArmedRootedGraph α β) {x y : α ⊕ ℕ}
    (hx : x ∈ V(J.graph)) (hy : y ∈ V(J.graph)) (hne : branchRoot J x ≠ branchRoot J y)
    {w : α ⊕ ℕ} (hwx : w ∈ (rootedTreeWalk J x hx).support)
    (hwy : w ∈ (rootedTreeWalk J y hy).support) : w = J.root :=
  by_contra fun hwnr ↦ hne ((branchRoot_eq_of_mem_rootedTreeWalk J hx hwx hwnr).symm.trans
    (branchRoot_eq_of_mem_rootedTreeWalk J hy hwy hwnr))

lemma rootedTreeWalk_rootNeighbor (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) :
    ∃ h : J.graph.IsLink (rootedParentEdge J v) J.root v,
      rootedTreeWalk J v (rootNeighbors_subset J hv).1 = h.toWalk := by
  have hvV := (rootNeighbors_subset J hv).1
  have hvnr : v ≠ J.root := (rootNeighbors_subset J hv).2
  have hlink := rootedParent_link J hvV hvnr
  have hp0 : rootedParent J v = J.root := by
    have hd := hlink.2; rw [dist_eq_one_of_mem_rootNeighbors J hv] at hd
    exact ((J.connected.reachable J.root_mem hlink.1.left_mem).dist_eq_zero_iff.mp
      (by omega)).symm
  refine ⟨hp0 ▸ hlink.1, ?_⟩
  have htr := rootedTreeWalk_congr_right J hlink.1.left_mem J.root_mem hp0
  rw [rootedTreeWalk_root] at htr; rw [rootedTreeWalk_parent J hvV hvnr, htr]
  apply Graph.Walk.ext_edges
  simp [Graph.Walk.edges_append, Graph.Walk.edges_copy, Graph.IsLink.edges_toWalk]

end RootNeighborsAndHasPosGeodesic

end Papers.arxiv_2610_09648
