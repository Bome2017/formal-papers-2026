module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Helber, Oliver Bachtler, Tom
   Wüllner, "Optimal Refinement in Dynamic Discretisation Discovery for Continuous-Time Service
   Network Design", arXiv:2609.39269, https://arxiv.org/abs/2609.39269. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39269.Defs
public import Papers.arxiv_2609_39269.MinimalTooLong
import Papers.arxiv_2609_39269.BasicCharacterisations
import Mathlib.Data.Finset.Prod

/-!
# Time-Expanded Too-Long Path Graph

This module formalizes Section 4.3 of the paper (`sections/refinement.tex`), constructing the
time-expanded too-long path graph $D_{\mathcal{W}'}$ (for any family $\mathcal{W}'$ of minimal
too-long paths) and $D_{\mathcal{W}}$ (for the full family $\mathcal{W}$), establishing the
path-walk correspondence $P_W$ / $W_P$, the boundary and start characterisations, the relaxed
arrival time propagation $\pi_w$, and the graph-based refinement criterion (`criterion:tetlpg`).

## Main declarations

- `allMinimalTLPs`, `teVerticesOf`, `teGraphOf`, `teStartsOf`, `teBoundariesOf` and full-set
  versions `teVertices`, `teGraph`, `teStarts`, `teBoundaries`: the graph $D_\mathcal{W}$.
- `teGraphOf_adj_spec`, `teGraphOf_isAcyclic`: arc specification and acyclicity of
  $D_{\mathcal{W}'}$.
- `liftWalkToTE`, `projTEWalk`: lifting walks $W \mapsto P_W$ and projecting paths $P \mapsto W_P$.
- `inNeighborSet_teGraphOf_eq_empty_iff`, `mem_teStartsOf_iff_slackConsumption_eq_zero`,
  `outNeighborSet_teGraphOf_eq_empty_iff`, `mem_teBoundariesOf_iff_lateness_pos`:
  Observation `SW-BW-characterisation`.
- `isTooLong_projTEWalk_of_start_boundary`, `mem_teBoundariesOf_of_isTooLong_projTEWalk`:
  Corollary `tlp-properties-in-tetlp`.
- `teRelaxedTimeOf`, `teRelaxedTime`: relaxed arrival times $\pi_w$ in $D_{\mathcal{W}'}$ and
  $D_\mathcal{W}$.
- `teRelaxedTimeOf_le_walkRelaxedTime`, `all_mem_relaxedTooLong_of_teRelaxedTimeOf_gt_ldt`,
  `exists_path_realising_teRelaxedTimeOf`, `edt_le_teRelaxedTime`,
  `all_minimalTooLong_relaxedTooLong_iff_teRelaxedTime_gt_ldt`: Claims 1–3, the subset remark,
  and Theorem `criterion:tetlpg`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2609_39269

open TauCeti

universe u v

variable {V : Type u} {K : Type v} [Fintype V] [Fintype K] [Nonempty K]

/-! ### Private Walk-Splitting Helpers -/

section PrivateWalkHelpers

private def walkCast {α : Type*} {D : Digraph α} {a b a' b' : α}
    (ha : a = a') (hb : b = b') (P : ArrowWalk D.AdjHom a b) : ArrowWalk D.AdjHom a' b' :=
  ha ▸ hb ▸ P

private lemma walkCast_length {α : Type*} {D : Digraph α} {a b a' b' : α}
    (ha : a = a') (hb : b = b') (P : ArrowWalk D.AdjHom a b) :
    (walkCast ha hb P).length = P.length := by
  subst ha; subst hb; rfl

private lemma walkCast_walkVertex {α : Type*} {D : Digraph α} {a b a' b' : α}
    (ha : a = a') (hb : b = b') (P : ArrowWalk D.AdjHom a b) (i : ℕ)
    (hi : i ≤ (walkCast ha hb P).length) :
    walkVertex (walkCast ha hb P) i hi =
      walkVertex P i (by simpa [walkCast_length] using hi) := by
  subst ha; subst hb; rfl

private lemma walkSplit_heq_of_eq {α : Type*} {D : Digraph α} {u v : α}
    {W : ArrowWalk D.AdjHom u v} {i : ℕ} {s₁ s₂ : WalkSplit W i} (h : s₁ = s₂) :
    s₁.mid = s₂.mid ∧ HEq s₁.pref s₂.pref ∧ HEq s₁.suff s₂.suff := by
  subst h; exact ⟨rfl, HEq.rfl, HEq.rfl⟩

private lemma walkVertex_cons_of_le {α : Type*} {D : Digraph α} {u t x : α}
    (W : ArrowWalk D.AdjHom u t) (e : D.AdjHom t x) {i : ℕ}
    (hi : i ≤ W.length) (hi' : i ≤ (W.cons e).length) :
    walkVertex (W.cons e) i hi' = walkVertex W i hi := by
  rw [walkVertex_def, walkSplit_cons_of_le W e hi hi', walkVertex_def]

private lemma length_eq_zero_of_outNeighborSet_empty {α : Type*} {D : Digraph α} {a b : α}
    (P : ArrowWalk D.AdjHom a b) (hemp : D.outNeighborSet a = ∅) :
    P.length = 0 := by
  by_contra hne
  have hpos : 0 < P.length := Nat.pos_of_ne_zero hne
  have hadj := walkVertex_adj P 0 hpos
  rw [walkVertex_zero] at hadj
  have hmem : walkVertex P 1 hpos ∈ D.outNeighborSet a := by
    rw [Digraph.outNeighborSet_def]; exact hadj
  rw [hemp] at hmem
  exact hmem

private lemma comp_split_of_eq_comp {α : Type*} {D : Digraph α} {a b₁ b₂ c : α}
    (p₁ : ArrowWalk D.AdjHom a b₁) (q₁ : ArrowWalk D.AdjHom b₁ c)
    (p₂ : ArrowWalk D.AdjHom a b₂) (q₂ : ArrowWalk D.AdjHom b₂ c)
    (heq : p₁.comp q₁ = p₂.comp q₂) (hle : p₁.length ≤ p₂.length) :
    ∃ r : ArrowWalk D.AdjHom b₁ b₂,
      p₁.comp r = p₂ ∧ r.comp q₂ = q₁ ∧ r.length = p₂.length - p₁.length := by
  set s := walkSplit p₂ p₁.length hle
  have hlen : p₁.length ≤ (p₁.comp q₁).length := by rw [arrowWalk_length_comp]; omega
  have hcomp : s.pref.comp (s.suff.comp q₂) = p₁.comp q₁ := by
    rw [← arrowWalk_comp_assoc, s.comp_eq, ← heq]
  have hs1 : walkSplit (p₁.comp q₁) p₁.length hlen = ⟨b₁, p₁, q₁, rfl, rfl⟩ :=
    walkSplit_of_comp p₁ q₁ rfl hlen
  have hs2 : walkSplit (p₁.comp q₁) p₁.length hlen =
      ⟨s.mid, s.pref, s.suff.comp q₂, s.pref_length, hcomp⟩ :=
    walkSplit_unique ⟨s.mid, s.pref, s.suff.comp q₂, s.pref_length, hcomp⟩ hlen
  obtain ⟨hmid, hpref, hsuff⟩ := walkSplit_heq_of_eq (hs2.symm.trans hs1)
  have hgoal : ∀ (m : α) (hm : m = b₁) (sp : ArrowWalk D.AdjHom a m)
      (ss : ArrowWalk D.AdjHom m b₂),
      sp.comp ss = p₂ → HEq sp p₁ → HEq (ss.comp q₂) q₁ → ss.length = p₂.length - p₁.length →
      ∃ r : ArrowWalk D.AdjHom b₁ b₂,
        p₁.comp r = p₂ ∧ r.comp q₂ = q₁ ∧ r.length = p₂.length - p₁.length := by
    rintro m rfl sp ss hsp hpeq hseq hslen
    cases eq_of_heq hpeq
    exact ⟨ss, hsp, eq_of_heq hseq, hslen⟩
  exact hgoal s.mid hmid s.pref s.suff s.comp_eq hpref hsuff
    (walkSplit_suff_length p₂ p₁.length hle)

private lemma walkVertex_mem_vertices {α : Type*} {D : Digraph α} {a b : α}
    (W : ArrowWalk D.AdjHom a b) (i : ℕ) (hi : i ≤ W.length) :
    walkVertex W i hi ∈ W.vertices := by
  rw [walkVertex_def]
  have hmem : (walkSplit W i hi).mid ∈
      ((walkSplit W i hi).pref.comp (walkSplit W i hi).suff).vertices := by
    rw [ArrowWalk.vertices_comp, List.mem_append]
    refine Or.inr ?_
    rw [ArrowWalk.vertices_eq_cons_map_target_arrows]
    exact List.mem_cons_self
  rwa [(walkSplit W i hi).comp_eq] at hmem

end PrivateWalkHelpers

/-! ### 1. Time-Expanded Too-Long Path Graph -/

section TimeExpandedDefs

/-- The set $\mathcal{W}$ of all positive-length minimal too-long paths in $D_S$. -/
def allMinimalTLPs {I : SNDInstance V K} (S : SNDSolution I) :
    Set (SNDInstance.PosWalk S.dispatchGraph) :=
  {p | S.IsMinimalTooLong p.walk}

lemma allMinimalTLPs_def {I : SNDInstance V K} (S : SNDSolution I) :
    allMinimalTLPs S = {p | S.IsMinimalTooLong p.walk} := by rfl

@[simp]
lemma mem_allMinimalTLPs_iff {I : SNDInstance V K} (S : SNDSolution I)
    (p : SNDInstance.PosWalk S.dispatchGraph) :
    p ∈ allMinimalTLPs S ↔ S.IsMinimalTooLong p.walk := by rfl

/-- Vertex set $V(D_{\mathcal{W}'}) = \{(u_i, t_W(i)) : W \in \mathcal{W}',\, i \le |W|\}$. -/
def teVerticesOf {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph)) : Set ((V × K) × ℕ) :=
  {w | ∃ p ∈ WSet, ∃ (i : ℕ) (hi : i ≤ p.walk.length), w = I.walkTimedNode p.walk i hi}

@[simp]
lemma mem_teVerticesOf_iff {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph)) (w : (V × K) × ℕ) :
    w ∈ teVerticesOf S WSet ↔
      ∃ p ∈ WSet, ∃ (i : ℕ) (hi : i ≤ p.walk.length), w = I.walkTimedNode p.walk i hi := by rfl

/-- The time-expanded too-long path graph $D_{\mathcal{W}'}$ on `(V × K) × ℕ`. -/
def teGraphOf {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph)) : Digraph ((V × K) × ℕ) where
  Adj w w' :=
    ∃ p ∈ WSet, ∃ (i : ℕ) (hi : i < p.walk.length),
      w = I.walkTimedNode p.walk i hi.le ∧ w' = I.walkTimedNode p.walk (i + 1) hi

@[simp]
lemma teGraphOf_adj_iff {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph)) (w w' : (V × K) × ℕ) :
    (teGraphOf S WSet).Adj w w' ↔
      ∃ p ∈ WSet, ∃ (i : ℕ) (hi : i < p.walk.length),
        w = I.walkTimedNode p.walk i hi.le ∧ w' = I.walkTimedNode p.walk (i + 1) hi := by rfl

/-- Initial timed nodes $\mathcal{S}_{\mathcal{W}'} = \{(u_0, t_W(0)) : W \in \mathcal{W}'\}$. -/
def teStartsOf {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph)) : Set ((V × K) × ℕ) :=
  {w | ∃ p ∈ WSet, w = (p.src, I.edt p.src.2 p.src.1)}

@[simp]
lemma mem_teStartsOf_iff {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph)) (w : (V × K) × ℕ) :
    w ∈ teStartsOf S WSet ↔ ∃ p ∈ WSet, w = (p.src, I.edt p.src.2 p.src.1) := by rfl

/-- Final timed nodes $\mathcal{B}_{\mathcal{W}'} = \{(u_n, t_W(n)) : W \in \mathcal{W}'\}$. -/
def teBoundariesOf {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph)) : Set ((V × K) × ℕ) :=
  {w | ∃ p ∈ WSet, w = (p.dst, I.realArrivalTime p.walk)}

@[simp]
lemma mem_teBoundariesOf_iff {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph)) (w : (V × K) × ℕ) :
    w ∈ teBoundariesOf S WSet ↔ ∃ p ∈ WSet, w = (p.dst, I.realArrivalTime p.walk) := by rfl

/-- Vertex set $V(D_\mathcal{W})$ for the full set of minimal too-long paths. -/
abbrev teVertices {I : SNDInstance V K} (S : SNDSolution I) : Set ((V × K) × ℕ) :=
  teVerticesOf S (allMinimalTLPs S)

lemma mem_teVertices_iff {I : SNDInstance V K} (S : SNDSolution I) (w : (V × K) × ℕ) :
    w ∈ teVertices S ↔
      ∃ p : SNDInstance.PosWalk S.dispatchGraph, S.IsMinimalTooLong p.walk ∧
        ∃ (i : ℕ) (hi : i ≤ p.walk.length), w = I.walkTimedNode p.walk i hi := by rfl

/-- The full time-expanded too-long path graph $D_\mathcal{W}$. -/
abbrev teGraph {I : SNDInstance V K} (S : SNDSolution I) : Digraph ((V × K) × ℕ) :=
  teGraphOf S (allMinimalTLPs S)

lemma teGraph_adj_iff {I : SNDInstance V K} (S : SNDSolution I) (w w' : (V × K) × ℕ) :
    (teGraph S).Adj w w' ↔
      ∃ p : SNDInstance.PosWalk S.dispatchGraph, S.IsMinimalTooLong p.walk ∧
        ∃ (i : ℕ) (hi : i < p.walk.length),
          w = I.walkTimedNode p.walk i hi.le ∧ w' = I.walkTimedNode p.walk (i + 1) hi := by rfl

/-- Initial timed nodes $\mathcal{S}_\mathcal{W}$ of the full time-expanded graph. -/
abbrev teStarts {I : SNDInstance V K} (S : SNDSolution I) : Set ((V × K) × ℕ) :=
  teStartsOf S (allMinimalTLPs S)

lemma mem_teStarts_iff {I : SNDInstance V K} (S : SNDSolution I) (w : (V × K) × ℕ) :
    w ∈ teStarts S ↔
      ∃ p : SNDInstance.PosWalk S.dispatchGraph, S.IsMinimalTooLong p.walk ∧
        w = (p.src, I.edt p.src.2 p.src.1) := by rfl

/-- Boundary timed nodes $\mathcal{B}_\mathcal{W}$ of the full time-expanded graph. -/
abbrev teBoundaries {I : SNDInstance V K} (S : SNDSolution I) : Set ((V × K) × ℕ) :=
  teBoundariesOf S (allMinimalTLPs S)

lemma mem_teBoundaries_iff {I : SNDInstance V K} (S : SNDSolution I) (w : (V × K) × ℕ) :
    w ∈ teBoundaries S ↔
      ∃ p : SNDInstance.PosWalk S.dispatchGraph, S.IsMinimalTooLong p.walk ∧
        w = (p.dst, I.realArrivalTime p.walk) := by rfl

/-- Structural specification of every arc `(w, w')` in `teGraphOf S WSet`. -/
theorem teGraphOf_adj_spec {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)} {w w' : (V × K) × ℕ}
    (h : (teGraphOf S WSet).Adj w w') :
    S.dispatchGraph.Adj w.1 w'.1 ∧
    w'.2 = w.2 + I.travelTime w.1.1 w'.1.1 ∧
    w.2 < w'.2 ∧
    w ∈ teVerticesOf S WSet ∧
    w' ∈ teVerticesOf S WSet := by
  rcases (teGraphOf_adj_iff S WSet w w').mp h with ⟨p, hp, i, hi, hw, hw'⟩
  have hadj : S.dispatchGraph.Adj w.1 w'.1 := by
    rw [hw, hw', SNDInstance.walkTimedNode_def, SNDInstance.walkTimedNode_def]
    exact walkVertex_adj p.walk i hi
  have htime : w'.2 = w.2 + I.travelTime w.1.1 w'.1.1 := by
    rw [hw, hw', SNDInstance.walkTimedNode_def, SNDInstance.walkTimedNode_def]
    exact I.walkRealTime_succ p.walk i hi
  have hpos : 0 < I.travelTime w.1.1 w'.1.1 :=
    I.travelTime_pos _ _ (S.dispatchGraph_adj_network hadj)
  refine ⟨hadj, htime, by omega, ?_, ?_⟩
  · exact (mem_teVerticesOf_iff S WSet w).mpr ⟨p, hp, i, hi.le, hw⟩
  · exact (mem_teVerticesOf_iff S WSet w').mpr ⟨p, hp, i + 1, hi, hw'⟩

/-- Structural specification of every arc `(w, w')` in `teGraph S`. -/
theorem teGraph_adj_spec {I : SNDInstance V K} {S : SNDSolution I} {w w' : (V × K) × ℕ}
    (h : (teGraph S).Adj w w') :
    S.dispatchGraph.Adj w.1 w'.1 ∧
    w'.2 = w.2 + I.travelTime w.1.1 w'.1.1 ∧
    w.2 < w'.2 ∧
    w ∈ teVertices S ∧
    w' ∈ teVertices S :=
  teGraphOf_adj_spec h

/-- Along any walk in `teGraphOf S WSet`, the time component increases by at least the length. -/
theorem teGraphOf_walk_time_le {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)} {w₀ w₁ : (V × K) × ℕ}
    (P : ArrowWalk (teGraphOf S WSet).AdjHom w₀ w₁) :
    w₀.2 + P.length ≤ w₁.2 := by
  let : Quiver ((V × K) × ℕ) := ⟨(teGraphOf S WSet).AdjHom⟩
  induction P with
  | nil => simp
  | cons Q e ih =>
    have hlt := (teGraphOf_adj_spec e.down).2.2.1
    change w₀.2 + (ArrowWalk.length (Q := (teGraphOf S WSet).AdjHom) Q + 1) ≤ _
    omega

/-- The time-expanded graph $D_{\mathcal{W}'}$ is acyclic because time strictly increases along
every arc. -/
theorem teGraphOf_isAcyclic {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph)) :
    (teGraphOf S WSet).IsAcyclic := by
  rw [Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero]
  intro w P
  have hle := teGraphOf_walk_time_le P
  omega

/-- The full time-expanded too-long path graph $D_\mathcal{W}$ is acyclic. -/
theorem teGraph_isAcyclic {I : SNDInstance V K} (S : SNDSolution I) :
    (teGraph S).IsAcyclic :=
  teGraphOf_isAcyclic S (allMinimalTLPs S)

theorem teStartsOf_subset_teVerticesOf {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph)) :
    teStartsOf S WSet ⊆ teVerticesOf S WSet := by
  intro w hw
  rcases (mem_teStartsOf_iff S WSet w).mp hw with ⟨p, hp, rfl⟩
  exact (mem_teVerticesOf_iff S WSet _).mpr
    ⟨p, hp, 0, Nat.zero_le _, (I.walkTimedNode_zero p.walk (Nat.zero_le _)).symm⟩

theorem teBoundariesOf_subset_teVerticesOf {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph)) :
    teBoundariesOf S WSet ⊆ teVerticesOf S WSet := by
  intro w hw
  rcases (mem_teBoundariesOf_iff S WSet w).mp hw with ⟨p, hp, rfl⟩
  exact (mem_teVerticesOf_iff S WSet _).mpr
    ⟨p, hp, p.walk.length, le_rfl, (I.walkTimedNode_length p.walk le_rfl).symm⟩

theorem teStarts_subset_teVertices {I : SNDInstance V K} (S : SNDSolution I) :
    teStarts S ⊆ teVertices S :=
  teStartsOf_subset_teVerticesOf S (allMinimalTLPs S)

theorem teBoundaries_subset_teVertices {I : SNDInstance V K} (S : SNDSolution I) :
    teBoundaries S ⊆ teVertices S :=
  teBoundariesOf_subset_teVerticesOf S (allMinimalTLPs S)

lemma mem_teVerticesOf_end_of_walk {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)} {w₀ w₁ : (V × K) × ℕ}
    (P : ArrowWalk (teGraphOf S WSet).AdjHom w₀ w₁) (hw₀ : w₀ ∈ teVerticesOf S WSet) :
    w₁ ∈ teVerticesOf S WSet := by
  cases P with
  | nil => exact hw₀
  | cons _ e => exact (teGraphOf_adj_spec e.down).2.2.2.2

lemma fst_mem_dispatchVertices_of_mem_teVerticesOf {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)}
    (hW : ∀ p ∈ WSet, S.IsMinimalTooLong p.walk) {w : (V × K) × ℕ}
    (hw : w ∈ teVerticesOf S WSet) : w.1 ∈ S.dispatchVertices := by
  rcases (mem_teVerticesOf_iff S WSet w).mp hw with ⟨p, hp, i, hi, rfl⟩
  have hmin := hW p hp
  rw [SNDSolution.isMinimalTooLong_def] at hmin
  rw [SNDInstance.walkTimedNode_def]
  exact S.mem_dispatchVertices_of_mem_vertices hmin.1 (walkVertex_mem_vertices p.walk i hi)

lemma fst_mem_dispatchVertices_of_mem_teVertices {I : SNDInstance V K} {S : SNDSolution I}
    {w : (V × K) × ℕ} (hw : w ∈ teVertices S) : w.1 ∈ S.dispatchVertices :=
  fst_mem_dispatchVertices_of_mem_teVerticesOf (fun _ hp => hp) hw

end TimeExpandedDefs

/-! ### 2. Path-Walk Correspondence $P_W$ and $W_P$ -/

section PathWalkCorrespondence

private noncomputable def liftWalkPrefixToTE {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph))
    (p : SNDInstance.PosWalk S.dispatchGraph) (hp : p ∈ WSet) :
    ∀ (k : ℕ) (hk : k ≤ p.walk.length),
      ArrowWalk (teGraphOf S WSet).AdjHom
        (I.walkTimedNode p.walk 0 (Nat.zero_le _))
        (I.walkTimedNode p.walk k hk)
  | 0, _ => ArrowWalk.nil _
  | k + 1, hk =>
      (liftWalkPrefixToTE S WSet p hp k (Nat.le_of_succ_le hk)).cons
        ⟨(teGraphOf_adj_iff S WSet _ _).mpr ⟨p, hp, k, hk, rfl, rfl⟩⟩

private lemma liftWalkPrefixToTE_length {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph))
    (p : SNDInstance.PosWalk S.dispatchGraph) (hp : p ∈ WSet) :
    ∀ (k : ℕ) (hk : k ≤ p.walk.length),
      (liftWalkPrefixToTE S WSet p hp k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
      change (liftWalkPrefixToTE S WSet p hp k (Nat.le_of_succ_le hk)).length + 1 = k + 1
      rw [liftWalkPrefixToTE_length S WSet p hp k (Nat.le_of_succ_le hk)]

private lemma liftWalkPrefixToTE_walkVertex {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph))
    (p : SNDInstance.PosWalk S.dispatchGraph) (hp : p ∈ WSet) :
    ∀ (k : ℕ) (hk : k ≤ p.walk.length) (i : ℕ)
      (hi : i ≤ (liftWalkPrefixToTE S WSet p hp k hk).length),
      walkVertex (liftWalkPrefixToTE S WSet p hp k hk) i hi =
        I.walkTimedNode p.walk i ((liftWalkPrefixToTE_length S WSet p hp k hk ▸ hi).trans hk)
  | 0, hk, i, hi => by
      have hi0 : i = 0 := Nat.le_zero.mp hi
      subst hi0
      exact walkVertex_zero _ _
  | k + 1, hk, i, hi => by
      have hik : i ≤ k + 1 := by rwa [liftWalkPrefixToTE_length] at hi
      by_cases hle : i ≤ k
      · have hle' : i ≤ (liftWalkPrefixToTE S WSet p hp k (Nat.le_of_succ_le hk)).length := by
          rw [liftWalkPrefixToTE_length]; exact hle
        change walkVertex
          ((liftWalkPrefixToTE S WSet p hp k (Nat.le_of_succ_le hk)).cons _) i hi = _
        rw [walkVertex_cons_of_le _ _ hle' hi]
        exact liftWalkPrefixToTE_walkVertex S WSet p hp k (Nat.le_of_succ_le hk) i hle'
      · have heq : i = k + 1 := by omega
        subst heq
        have hlen : (liftWalkPrefixToTE S WSet p hp (k + 1) hk).length = k + 1 :=
          liftWalkPrefixToTE_length S WSet p hp (k + 1) hk
        rw [walkVertex_eq_of_eq _ hi le_rfl hlen.symm, walkVertex_length]

/-- Lift a walk `p ∈ WSet` to the corresponding timed path $P_W$ in $D_{\mathcal{W}'}$. -/
noncomputable def liftWalkToTE {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph))
    (p : SNDInstance.PosWalk S.dispatchGraph) (hp : p ∈ WSet) :
    ArrowWalk (teGraphOf S WSet).AdjHom
      (p.src, I.edt p.src.2 p.src.1) (p.dst, I.realArrivalTime p.walk) :=
  walkCast (I.walkTimedNode_zero p.walk (Nat.zero_le _)) (I.walkTimedNode_length p.walk le_rfl)
    (liftWalkPrefixToTE S WSet p hp p.walk.length le_rfl)

@[simp]
theorem liftWalkToTE_length {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph))
    (p : SNDInstance.PosWalk S.dispatchGraph) (hp : p ∈ WSet) :
    (liftWalkToTE S WSet p hp).length = p.walk.length :=
  (walkCast_length _ _ _).trans (liftWalkPrefixToTE_length S WSet p hp p.walk.length le_rfl)

theorem liftWalkToTE_walkVertex {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph))
    (p : SNDInstance.PosWalk S.dispatchGraph) (hp : p ∈ WSet)
    (i : ℕ) (hi : i ≤ (liftWalkToTE S WSet p hp).length) :
    walkVertex (liftWalkToTE S WSet p hp) i hi =
      I.walkTimedNode p.walk i (by simpa [liftWalkToTE_length] using hi) :=
  (walkCast_walkVertex _ _ _ i hi).trans
    (liftWalkPrefixToTE_walkVertex S WSet p hp p.walk.length le_rfl i _)

theorem liftWalkToTE_isPath {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph))
    (p : SNDInstance.PosWalk S.dispatchGraph) (hp : p ∈ WSet) :
    (liftWalkToTE S WSet p hp).IsPath :=
  (teGraphOf_isAcyclic S WSet).isPath_arrowWalk _

/-- Project a walk $P$ in $D_{\mathcal{W}'}$ to its underlying walk $W_P$ in $D_S$. -/
def projTEWalk {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)} :
    ∀ {w₀ w₁ : (V × K) × ℕ},
      ArrowWalk (teGraphOf S WSet).AdjHom w₀ w₁ → ArrowWalk S.dispatchGraph.AdjHom w₀.1 w₁.1
  | _, _, @Quiver.Path.nil _ .(_) _ => ArrowWalk.nil _
  | _, _, @Quiver.Path.cons _ .(_) _ _ _ P e =>
      (projTEWalk P).cons ⟨(teGraphOf_adj_spec e.down).1⟩

@[simp]
lemma projTEWalk_nil {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)} (w : (V × K) × ℕ) :
    projTEWalk (ArrowWalk.nil (Q := (teGraphOf S WSet).AdjHom) w) =
      ArrowWalk.nil (Q := S.dispatchGraph.AdjHom) w.1 := by
  simp [projTEWalk]

@[simp]
lemma projTEWalk_cons {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)} {w₀ w₁ w₂ : (V × K) × ℕ}
    (P : ArrowWalk (teGraphOf S WSet).AdjHom w₀ w₁) (e : (teGraphOf S WSet).AdjHom w₁ w₂) :
    projTEWalk (P.cons e) = (projTEWalk P).cons ⟨(teGraphOf_adj_spec e.down).1⟩ := by
  simp [projTEWalk]

lemma projTEWalk_comp {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)} {w₀ w₁ w₂ : (V × K) × ℕ}
    (P : ArrowWalk (teGraphOf S WSet).AdjHom w₀ w₁)
    (Q : ArrowWalk (teGraphOf S WSet).AdjHom w₁ w₂) :
    projTEWalk (P.comp Q) = (projTEWalk P).comp (projTEWalk Q) := by
  let : Quiver ((V × K) × ℕ) := ⟨(teGraphOf S WSet).AdjHom⟩
  induction Q with
  | nil => simp
  | cons Q e ih =>
    change projTEWalk ((P.comp Q).cons e) = (projTEWalk P).comp (projTEWalk (ArrowWalk.cons Q e))
    rw [projTEWalk_cons, projTEWalk_cons, ih]
    rfl

@[simp]
theorem projTEWalk_length {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)} {w₀ w₁ : (V × K) × ℕ}
    (P : ArrowWalk (teGraphOf S WSet).AdjHom w₀ w₁) :
    (projTEWalk P).length = P.length := by
  let : Quiver ((V × K) × ℕ) := ⟨(teGraphOf S WSet).AdjHom⟩
  induction P with
  | nil => simp
  | cons P e ih =>
    change (projTEWalk (ArrowWalk.cons P e)).length =
      ArrowWalk.length (Q := (teGraphOf S WSet).AdjHom) P + 1
    rw [projTEWalk_cons]
    change (projTEWalk P).length + 1 = _
    rw [ih]

private lemma walkSplit_projTEWalk {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)} {w₀ w₁ : (V × K) × ℕ}
    (P : ArrowWalk (teGraphOf S WSet).AdjHom w₀ w₁) (i : ℕ) (hi : i ≤ P.length) :
    walkSplit (projTEWalk P) i (by rw [projTEWalk_length]; exact hi) =
      ⟨(walkSplit P i hi).mid.1,
        projTEWalk (walkSplit P i hi).pref,
        projTEWalk (walkSplit P i hi).suff,
        by rw [projTEWalk_length, (walkSplit P i hi).pref_length],
        by rw [← projTEWalk_comp, (walkSplit P i hi).comp_eq]⟩ :=
  walkSplit_unique _ _

theorem projTEWalk_walkVertex {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)} {w₀ w₁ : (V × K) × ℕ}
    (P : ArrowWalk (teGraphOf S WSet).AdjHom w₀ w₁) (i : ℕ)
    (hi : i ≤ (projTEWalk P).length) :
    walkVertex (projTEWalk P) i hi =
      (walkVertex P i (by simpa [projTEWalk_length] using hi)).1 := by
  rw [walkVertex_def, walkSplit_projTEWalk P i (by simpa [projTEWalk_length] using hi),
    walkVertex_def]

private lemma projTEWalk_walkRealTime_cons_of_le {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)} {w₀ w₁ w₂ : (V × K) × ℕ}
    (P : ArrowWalk (teGraphOf S WSet).AdjHom w₀ w₁) (e : (teGraphOf S WSet).AdjHom w₁ w₂)
    {i : ℕ} (hi : i ≤ P.length) (hi' : i ≤ (P.cons e).length) :
    I.walkRealTime (projTEWalk (P.cons e)) i (by rw [projTEWalk_length]; exact hi') =
      I.walkRealTime (projTEWalk P) i (by rw [projTEWalk_length]; exact hi) := by
  rw [SNDInstance.walkRealTime_def, SNDInstance.walkRealTime_def,
    walkSplit_projTEWalk (P.cons e) i hi', walkSplit_projTEWalk P i hi,
    walkSplit_cons_of_le P e hi hi']

private lemma projTEWalk_walkRelaxedTime_cons_of_le {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)} (T : TimeDiscretisation I)
    {w₀ w₁ w₂ : (V × K) × ℕ}
    (P : ArrowWalk (teGraphOf S WSet).AdjHom w₀ w₁) (e : (teGraphOf S WSet).AdjHom w₁ w₂)
    {i : ℕ} (hi : i ≤ P.length) (hi' : i ≤ (P.cons e).length) :
    I.walkRelaxedTime T (projTEWalk (P.cons e)) i (by rw [projTEWalk_length]; exact hi') =
      I.walkRelaxedTime T (projTEWalk P) i (by rw [projTEWalk_length]; exact hi) := by
  rw [SNDInstance.walkRelaxedTime_def, SNDInstance.walkRelaxedTime_def,
    walkSplit_projTEWalk (P.cons e) i hi', walkSplit_projTEWalk P i hi,
    walkSplit_cons_of_le P e hi hi']

theorem projTEWalk_time_eq {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)} {w₀ w₁ : (V × K) × ℕ}
    (P : ArrowWalk (teGraphOf S WSet).AdjHom w₀ w₁) :
    w₁.2 = w₀.2 + I.walkDuration (projTEWalk P) := by
  let : Quiver ((V × K) × ℕ) := ⟨(teGraphOf S WSet).AdjHom⟩
  induction P with
  | nil => simp
  | cons Q e ih =>
    have hstep := (teGraphOf_adj_spec e.down).2.1
    change _ = w₀.2 + I.walkDuration (projTEWalk (ArrowWalk.cons Q e))
    rw [projTEWalk_cons, SNDInstance.walkDuration_cons, ← Nat.add_assoc, ← ih]
    exact hstep

lemma isDispatchWalk_projTEWalk {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)}
    (hW : ∀ p ∈ WSet, S.IsMinimalTooLong p.walk) {w₀ w₁ : (V × K) × ℕ}
    (P : ArrowWalk (teGraphOf S WSet).AdjHom w₀ w₁) (hw₀ : w₀ ∈ teVerticesOf S WSet) :
    S.IsDispatchWalk (projTEWalk P) :=
  (S.isDispatchWalk_iff _).mpr (fst_mem_dispatchVertices_of_mem_teVerticesOf hW hw₀)

private lemma projTEWalk_walkCast_heq {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)} {w₀ w₁ w₀' w₁' : (V × K) × ℕ}
    (h₀ : w₀ = w₀') (h₁ : w₁ = w₁') (P : ArrowWalk (teGraphOf S WSet).AdjHom w₀ w₁) :
    HEq (projTEWalk (walkCast h₀ h₁ P)) (projTEWalk P) := by
  subst h₀; subst h₁; exact HEq.rfl

private lemma projTEWalk_liftWalkPrefixToTE_heq {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph))
    (p : SNDInstance.PosWalk S.dispatchGraph) (hp : p ∈ WSet) :
    ∀ (k : ℕ) (hk : k ≤ p.walk.length),
      HEq (projTEWalk (liftWalkPrefixToTE S WSet p hp k hk)) (walkSplit p.walk k hk).pref
  | 0, hk => by
      have h0 : walkSplit p.walk 0 hk =
          ⟨p.src, ArrowWalk.nil p.src, p.walk, rfl, arrowWalk_nil_comp p.walk⟩ :=
        walkSplit_zero_eq p.walk hk
      have hv0 : (I.walkTimedNode p.walk 0 (Nat.zero_le _)).1 = p.src := by
        rw [SNDInstance.walkTimedNode_zero]
      have hnil : ∀ (x : V × K) (hx : x = p.src),
          HEq (ArrowWalk.nil (Q := S.dispatchGraph.AdjHom) x)
            (ArrowWalk.nil (Q := S.dispatchGraph.AdjHom) p.src) := by
        rintro x rfl; exact HEq.rfl
      rw [liftWalkPrefixToTE, projTEWalk_nil, h0]
      exact hnil _ hv0
  | k + 1, hk => by
      have ih := projTEWalk_liftWalkPrefixToTE_heq S WSet p hp k (Nat.le_of_succ_le hk)
      rw [liftWalkPrefixToTE, projTEWalk_cons, walkSplit_pref_succ p.walk k hk]
      have hcons : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : V × K}
          (q₁ : ArrowWalk S.dispatchGraph.AdjHom a₁ b₁)
          (q₂ : ArrowWalk S.dispatchGraph.AdjHom a₂ b₂)
          (e₁ : S.dispatchGraph.AdjHom b₁ c₁) (e₂ : S.dispatchGraph.AdjHom b₂ c₂),
          a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → HEq q₁ q₂ → HEq (q₁.cons e₁) (q₂.cons e₂) := by
        rintro a₁ _ b₁ _ c₁ _ q₁ q₂ e₁ e₂ rfl rfl rfl hq
        cases eq_of_heq hq
        cases e₁; cases e₂; exact HEq.rfl
      have ha : (I.walkTimedNode p.walk 0 (Nat.zero_le _)).1 = p.src := by
        rw [SNDInstance.walkTimedNode_zero]
      have hb : (I.walkTimedNode p.walk k (Nat.le_of_succ_le hk)).1 =
          (walkSplit p.walk k (Nat.le_of_succ_le hk)).mid := by
        rw [SNDInstance.walkTimedNode_def, walkVertex_def]
      have hc : (I.walkTimedNode p.walk (k + 1) hk).1 = (walkSplit p.walk (k + 1) hk).mid := by
        rw [SNDInstance.walkTimedNode_def, walkVertex_def]
      exact hcons _ _ _ _ ha hb hc ih

theorem projTEWalk_liftWalkToTE {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph))
    (p : SNDInstance.PosWalk S.dispatchGraph) (hp : p ∈ WSet) :
    projTEWalk (liftWalkToTE S WSet p hp) = p.walk :=
  eq_of_heq <| (projTEWalk_walkCast_heq _ _ _).trans <|
    (projTEWalk_liftWalkPrefixToTE_heq S WSet p hp p.walk.length le_rfl).trans
      (walkSplit_length_pref p.walk le_rfl)

private lemma exists_te_comp_of_projTEWalk_comp {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)} {w₀ w₁ : (V × K) × ℕ} {m : V × K}
    (P : ArrowWalk (teGraphOf S WSet).AdjHom w₀ w₁)
    (q₁ : ArrowWalk S.dispatchGraph.AdjHom w₀.1 m)
    (q₂ : ArrowWalk S.dispatchGraph.AdjHom m w₁.1)
    (h : projTEWalk P = q₁.comp q₂) :
    ∃ (wm : (V × K) × ℕ) (P₁ : ArrowWalk (teGraphOf S WSet).AdjHom w₀ wm)
      (P₂ : ArrowWalk (teGraphOf S WSet).AdjHom wm w₁),
      wm.1 = m ∧ P = P₁.comp P₂ ∧ HEq (projTEWalk P₁) q₁ ∧ HEq (projTEWalk P₂) q₂ := by
  have hlen : q₁.length ≤ P.length := by
    rw [← projTEWalk_length, h, arrowWalk_length_comp]; omega
  set s := walkSplit P q₁.length hlen
  have h1 := walkSplit_projTEWalk P q₁.length hlen
  have h2 := walkSplit_of_comp q₁ q₂ h.symm (by rw [projTEWalk_length]; exact hlen)
  obtain ⟨hmid, hpref, hsuff⟩ := walkSplit_heq_of_eq (h1.symm.trans h2)
  exact ⟨s.mid, s.pref, s.suff, hmid, s.comp_eq.symm, hpref, hsuff⟩

end PathWalkCorrespondence

/-! ### 3. Observation `SW-BW-characterisation` -/

section StartBoundaryCharacterisation

theorem slackConsumption_nonneg_of_mem_teVerticesOf {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)}
    (hW : ∀ p ∈ WSet, S.IsMinimalTooLong p.walk) {w : (V × K) × ℕ}
    (hw : w ∈ teVerticesOf S WSet) :
    0 ≤ I.slackConsumption w := by
  rcases (mem_teVerticesOf_iff S WSet w).mp hw with ⟨p, hp, i, hi, rfl⟩
  by_cases hi0 : i = 0
  · subst hi0
    rw [slackConsumption_zero_eq_zero]
  · have hprops := isMinimalTooLong_lateness_and_slackConsumption (hW p hp)
    have hlat := hprops.1
    have hsc := hprops.2.2.2 i (Nat.pos_of_ne_zero hi0) hi
    omega

theorem slackConsumption_nonneg_of_mem_teVertices {I : SNDInstance V K} {S : SNDSolution I}
    {w : (V × K) × ℕ} (hw : w ∈ teVertices S) :
    0 ≤ I.slackConsumption w :=
  slackConsumption_nonneg_of_mem_teVerticesOf (fun _ hp => hp) hw

/-- Observation `SW-BW-characterisation` (Part 1b): $w \in \mathcal{S}_{\mathcal{W}'}$ iff
$\Delta_S(w) = 0$. -/
theorem mem_teStartsOf_iff_slackConsumption_eq_zero {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)}
    (hW : ∀ p ∈ WSet, S.IsMinimalTooLong p.walk) {w : (V × K) × ℕ}
    (hw : w ∈ teVerticesOf S WSet) :
    w ∈ teStartsOf S WSet ↔ I.slackConsumption w = 0 := by
  constructor
  · intro hs
    rcases (mem_teStartsOf_iff S WSet w).mp hs with ⟨p, _, rfl⟩
    simp
  · intro hsc
    rcases (mem_teVerticesOf_iff S WSet w).mp hw with ⟨p, hp, i, hi, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0
      exact (mem_teStartsOf_iff S WSet _).mpr ⟨p, hp, I.walkTimedNode_zero p.walk hi⟩
    · have hprops := isMinimalTooLong_lateness_and_slackConsumption (hW p hp)
      have hlat := hprops.1
      have hle := hprops.2.2.2 i (Nat.pos_of_ne_zero hi0) hi
      omega

/-- Observation `SW-BW-characterisation` (Part 1a): $N^-(w) = \emptyset$ iff
$w \in \mathcal{S}_{\mathcal{W}'}$. -/
theorem inNeighborSet_teGraphOf_eq_empty_iff {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)}
    (hW : ∀ p ∈ WSet, S.IsMinimalTooLong p.walk) {w : (V × K) × ℕ}
    (hw : w ∈ teVerticesOf S WSet) :
    (teGraphOf S WSet).inNeighborSet w = ∅ ↔ w ∈ teStartsOf S WSet := by
  constructor
  · intro hemp
    rcases (mem_teVerticesOf_iff S WSet w).mp hw with ⟨p, hp, i, hi, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0
      exact (mem_teStartsOf_iff S WSet _).mpr ⟨p, hp, I.walkTimedNode_zero p.walk hi⟩
    · have hi' : i - 1 < p.walk.length := by omega
      have hsucc : i - 1 + 1 = i := by omega
      have hadj : (teGraphOf S WSet).Adj (I.walkTimedNode p.walk (i - 1) hi'.le)
          (I.walkTimedNode p.walk i hi) := by
        rw [teGraphOf_adj_iff]
        refine ⟨p, hp, i - 1, hi', rfl, ?_⟩
        simp only [SNDInstance.walkTimedNode_def, walkVertex_eq_of_eq p.walk hi hi' hsucc.symm,
          I.walkRealTime_eq_of_eq p.walk hi hi' hsucc.symm]
      have hmem : I.walkTimedNode p.walk (i - 1) hi'.le ∈
          (teGraphOf S WSet).inNeighborSet (I.walkTimedNode p.walk i hi) := by
        rw [Digraph.inNeighborSet_def]; exact hadj
      rw [hemp] at hmem
      exact False.elim hmem
  · intro hs
    have hsc := (mem_teStartsOf_iff_slackConsumption_eq_zero hW hw).mp hs
    ext w'
    simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hadj
    rcases (teGraphOf_adj_iff S WSet w' w).mp hadj with ⟨p, hp, i, hi, -, rfl⟩
    have hprops := isMinimalTooLong_lateness_and_slackConsumption (hW p hp)
    have hlat := hprops.1
    have hle := hprops.2.2.2 (i + 1) (Nat.succ_pos i) hi
    omega

/-- Observation `SW-BW-characterisation` (Part 2b): $w \in \mathcal{B}_{\mathcal{W}'}$ iff
$\Delta_L(w) > 0$. -/
theorem mem_teBoundariesOf_iff_lateness_pos {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)}
    (hW : ∀ p ∈ WSet, S.IsMinimalTooLong p.walk) {w : (V × K) × ℕ}
    (hw : w ∈ teVerticesOf S WSet) :
    w ∈ teBoundariesOf S WSet ↔ 0 < I.lateness w := by
  constructor
  · intro hb
    rcases (mem_teBoundariesOf_iff S WSet w).mp hb with ⟨p, hp, rfl⟩
    have hlat := lateness_end_pos_of_isMinimalTooLong (hW p hp)
    rwa [SNDInstance.walkTimedNode_length] at hlat
  · intro hlat
    rcases (mem_teVerticesOf_iff S WSet w).mp hw with ⟨p, hp, i, hi, rfl⟩
    by_cases hilt : i < p.walk.length
    · have hnp := lateness_prefix_nonpos_of_isMinimalTooLong (hW p hp) i hilt
      omega
    · have hieq : i = p.walk.length := by omega
      subst hieq
      exact (mem_teBoundariesOf_iff S WSet _).mpr ⟨p, hp, I.walkTimedNode_length p.walk hi⟩

/-- Observation `SW-BW-characterisation` (Part 2a): $N^+(w) = \emptyset$ iff
$w \in \mathcal{B}_{\mathcal{W}'}$. -/
theorem outNeighborSet_teGraphOf_eq_empty_iff {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)}
    (hW : ∀ p ∈ WSet, S.IsMinimalTooLong p.walk) {w : (V × K) × ℕ}
    (hw : w ∈ teVerticesOf S WSet) :
    (teGraphOf S WSet).outNeighborSet w = ∅ ↔ w ∈ teBoundariesOf S WSet := by
  constructor
  · intro hemp
    rcases (mem_teVerticesOf_iff S WSet w).mp hw with ⟨p, hp, i, hi, rfl⟩
    by_cases hilt : i < p.walk.length
    · have hadj : (teGraphOf S WSet).Adj (I.walkTimedNode p.walk i hi)
          (I.walkTimedNode p.walk (i + 1) hilt) :=
        (teGraphOf_adj_iff S WSet _ _).mpr ⟨p, hp, i, hilt, rfl, rfl⟩
      have hmem : I.walkTimedNode p.walk (i + 1) hilt ∈
          (teGraphOf S WSet).outNeighborSet (I.walkTimedNode p.walk i hi) := by
        rw [Digraph.outNeighborSet_def]; exact hadj
      rw [hemp] at hmem
      exact False.elim hmem
    · have hieq : i = p.walk.length := by omega
      subst hieq
      exact (mem_teBoundariesOf_iff S WSet _).mpr ⟨p, hp, I.walkTimedNode_length p.walk hi⟩
  · intro hb
    have hlat := (mem_teBoundariesOf_iff_lateness_pos hW hw).mp hb
    ext w'
    simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hadj
    rcases (teGraphOf_adj_iff S WSet w w').mp hadj with ⟨p, hp, i, hi, rfl, -⟩
    have hnp := lateness_prefix_nonpos_of_isMinimalTooLong (hW p hp) i hi
    omega

/-- Specialization of Observation `SW-BW-characterisation` to $D_\mathcal{W}$. -/
theorem mem_teStarts_iff_slackConsumption_eq_zero {I : SNDInstance V K} {S : SNDSolution I}
    {w : (V × K) × ℕ} (hw : w ∈ teVertices S) :
    w ∈ teStarts S ↔ I.slackConsumption w = 0 :=
  mem_teStartsOf_iff_slackConsumption_eq_zero (fun _ hp => hp) hw

theorem inNeighborSet_teGraph_eq_empty_iff {I : SNDInstance V K} {S : SNDSolution I}
    {w : (V × K) × ℕ} (hw : w ∈ teVertices S) :
    (teGraph S).inNeighborSet w = ∅ ↔ w ∈ teStarts S :=
  inNeighborSet_teGraphOf_eq_empty_iff (fun _ hp => hp) hw

theorem mem_teBoundaries_iff_lateness_pos {I : SNDInstance V K} {S : SNDSolution I}
    {w : (V × K) × ℕ} (hw : w ∈ teVertices S) :
    w ∈ teBoundaries S ↔ 0 < I.lateness w :=
  mem_teBoundariesOf_iff_lateness_pos (fun _ hp => hp) hw

theorem outNeighborSet_teGraph_eq_empty_iff {I : SNDInstance V K} {S : SNDSolution I}
    {w : (V × K) × ℕ} (hw : w ∈ teVertices S) :
    (teGraph S).outNeighborSet w = ∅ ↔ w ∈ teBoundaries S :=
  outNeighborSet_teGraphOf_eq_empty_iff (fun _ hp => hp) hw

end StartBoundaryCharacterisation

/-! ### 4. Corollary `tlp-properties-in-tetlp` -/

section TLPPropertiesInTE

/-- Corollary `tlp-properties-in-tetlp` (Part 1): any
$\mathcal{S}_{\mathcal{W}'}$–$\mathcal{B}_{\mathcal{W}'}$ path in $D_{\mathcal{W}'}$ projects to
a too-long walk in $D_S$. -/
theorem isTooLong_projTEWalk_of_start_boundary {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)}
    (hW : ∀ p ∈ WSet, S.IsMinimalTooLong p.walk) {w₀ w₁ : (V × K) × ℕ}
    (P : ArrowWalk (teGraphOf S WSet).AdjHom w₀ w₁)
    (hw₀ : w₀ ∈ teStartsOf S WSet) (hw₁ : w₁ ∈ teBoundariesOf S WSet) :
    I.IsTooLong (projTEWalk P) := by
  have hsc := (mem_teStartsOf_iff_slackConsumption_eq_zero hW
    (teStartsOf_subset_teVerticesOf S WSet hw₀)).mp hw₀
  have hlat := (mem_teBoundariesOf_iff_lateness_pos hW
    (teBoundariesOf_subset_teVerticesOf S WSet hw₁)).mp hw₁
  have htime := projTEWalk_time_eq P
  rw [SNDInstance.slackConsumption_def] at hsc
  rw [SNDInstance.lateness_def] at hlat
  rw [SNDInstance.isTooLong_iff, I.realArrivalTime_eq_edt_add_walkDuration]
  omega

/-- Corollary `tlp-properties-in-tetlp` (Part 2): any path in $D_{\mathcal{W}'}$ starting in
$V(D_{\mathcal{W}'})$ whose projection is too-long ends in $\mathcal{B}_{\mathcal{W}'}$. -/
theorem mem_teBoundariesOf_of_isTooLong_projTEWalk {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)}
    (hW : ∀ p ∈ WSet, S.IsMinimalTooLong p.walk) {w₀ w₁ : (V × K) × ℕ}
    (P : ArrowWalk (teGraphOf S WSet).AdjHom w₀ w₁)
    (hw₀ : w₀ ∈ teVerticesOf S WSet) (htl : I.IsTooLong (projTEWalk P)) :
    w₁ ∈ teBoundariesOf S WSet := by
  have hw₁ : w₁ ∈ teVerticesOf S WSet := mem_teVerticesOf_end_of_walk P hw₀
  rw [mem_teBoundariesOf_iff_lateness_pos hW hw₁, SNDInstance.lateness_def]
  have hsc := slackConsumption_nonneg_of_mem_teVerticesOf hW hw₀
  rw [SNDInstance.slackConsumption_def] at hsc
  have htime := projTEWalk_time_eq P
  rw [SNDInstance.isTooLong_iff, I.realArrivalTime_eq_edt_add_walkDuration] at htl
  omega

theorem isTooLong_projTEWalk_teGraph_of_start_boundary {I : SNDInstance V K} {S : SNDSolution I}
    {w₀ w₁ : (V × K) × ℕ} (P : ArrowWalk (teGraph S).AdjHom w₀ w₁)
    (hw₀ : w₀ ∈ teStarts S) (hw₁ : w₁ ∈ teBoundaries S) :
    I.IsTooLong (projTEWalk P) :=
  isTooLong_projTEWalk_of_start_boundary (fun _ hp => hp) P hw₀ hw₁

theorem mem_teBoundaries_of_isTooLong_projTEWalk {I : SNDInstance V K} {S : SNDSolution I}
    {w₀ w₁ : (V × K) × ℕ} (P : ArrowWalk (teGraph S).AdjHom w₀ w₁)
    (hw₀ : w₀ ∈ teVertices S) (htl : I.IsTooLong (projTEWalk P)) :
    w₁ ∈ teBoundaries S :=
  mem_teBoundariesOf_of_isTooLong_projTEWalk (fun _ hp => hp) P hw₀ htl

end TLPPropertiesInTE

/-! ### 5. Relaxed Arrival Times $\pi_w$ in $D_{\mathcal{W}'}$ -/

section RelaxedArrivalTimes

private noncomputable def tePreds {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph)) (w : (V × K) × ℕ) :
    Finset ((V × K) × ℕ) :=
  let _ : DecidablePred (fun w' => (teGraphOf S WSet).Adj w' w) := Classical.decPred _
  ((Finset.univ : Finset (V × K)) ×ˢ Finset.range w.2).filter
    (fun w' => (teGraphOf S WSet).Adj w' w)

private lemma mem_tePreds_iff {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph)) (w w' : (V × K) × ℕ) :
    w' ∈ tePreds S WSet w ↔ (teGraphOf S WSet).Adj w' w := by
  simp only [tePreds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨(teGraphOf_adj_spec h).2.2.1, h⟩⟩

/-- Relaxed arrival time $\pi_w$ at a timed node `w` in $D_{\mathcal{W}'}$, defined by
well-founded recursion on `w.2` (since every incoming arc strictly decreases time). -/
noncomputable def teRelaxedTimeOf {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph)) (T : TimeDiscretisation I)
    (w : (V × K) × ℕ) : ℕ :=
  if hne : (tePreds S WSet w).Nonempty then
    ((tePreds S WSet w).attach.image fun ⟨w', _hw'⟩ =>
      T.roundDown w'.1.1 w.1.1 (teRelaxedTimeOf S WSet T w') +
        I.travelTime w'.1.1 w.1.1).min' (hne.attach.image _)
  else
    I.edt w.1.2 w.1.1
termination_by w.2
decreasing_by
  exact (teGraphOf_adj_spec ((mem_tePreds_iff S WSet w _).mp ‹_›)).2.2.1

/-- When `w` has no in-neighbors in $D_{\mathcal{W}'}$, $\pi_w = \underline{t}(w)$. -/
theorem teRelaxedTimeOf_of_inNeighborSet_empty {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph)) (T : TimeDiscretisation I)
    {w : (V × K) × ℕ} (hemp : (teGraphOf S WSet).inNeighborSet w = ∅) :
    teRelaxedTimeOf S WSet T w = I.edt w.1.2 w.1.1 := by
  rw [teRelaxedTimeOf]
  have hnot : ¬ (tePreds S WSet w).Nonempty := by
    rintro ⟨w', hw'⟩
    have hadj : (teGraphOf S WSet).Adj w' w := (mem_tePreds_iff S WSet w w').mp hw'
    have hmem : w' ∈ (teGraphOf S WSet).inNeighborSet w := by
      rw [Digraph.inNeighborSet_def]; exact hadj
    rw [hemp] at hmem
    exact hmem
  exact dite_eq_right hnot

/-- Upper bound: $\pi_w \le \lfloor \pi_{w'} \rfloor_{\mathcal{T}_{w'w}} + \tau(w'w)$ for every
in-neighbor `w'` of `w` in $D_{\mathcal{W}'}$. -/
theorem teRelaxedTimeOf_le_of_adj {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph)) (T : TimeDiscretisation I)
    {w' w : (V × K) × ℕ} (hadj : (teGraphOf S WSet).Adj w' w) :
    teRelaxedTimeOf S WSet T w ≤
      T.roundDown w'.1.1 w.1.1 (teRelaxedTimeOf S WSet T w') + I.travelTime w'.1.1 w.1.1 := by
  have hw' : w' ∈ tePreds S WSet w := (mem_tePreds_iff S WSet w w').mpr hadj
  have hne : (tePreds S WSet w).Nonempty := ⟨w', hw'⟩
  let f : {x // x ∈ tePreds S WSet w} → ℕ := fun ⟨x, _⟩ =>
    T.roundDown x.1.1 w.1.1 (teRelaxedTimeOf S WSet T x) + I.travelTime x.1.1 w.1.1
  have hval : teRelaxedTimeOf S WSet T w =
      ((tePreds S WSet w).attach.image f).min' (hne.attach.image f) := by
    conv_lhs => rw [teRelaxedTimeOf]
    exact dite_eq_left hne
  rw [hval]
  exact Finset.min'_le ((tePreds S WSet w).attach.image f) (f ⟨w', hw'⟩)
    (Finset.mem_image_of_mem f (Finset.mem_attach (tePreds S WSet w) ⟨w', hw'⟩))

/-- Attainment: whenever `w` has an in-neighbor in $D_{\mathcal{W}'}$, some in-neighbor `w'`
achieves $\pi_w = \lfloor \pi_{w'} \rfloor_{\mathcal{T}_{w'w}} + \tau(w'w)$. -/
theorem exists_pred_teRelaxedTimeOf_eq {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph)) (T : TimeDiscretisation I)
    {w : (V × K) × ℕ} (hne : ((teGraphOf S WSet).inNeighborSet w).Nonempty) :
    ∃ w' : (V × K) × ℕ, (teGraphOf S WSet).Adj w' w ∧
      teRelaxedTimeOf S WSet T w =
        T.roundDown w'.1.1 w.1.1 (teRelaxedTimeOf S WSet T w') + I.travelTime w'.1.1 w.1.1 := by
  obtain ⟨w₀, hw₀⟩ := hne
  rw [Digraph.inNeighborSet_def] at hw₀
  have hne' : (tePreds S WSet w).Nonempty := ⟨w₀, (mem_tePreds_iff S WSet w w₀).mpr hw₀⟩
  let f : {x // x ∈ tePreds S WSet w} → ℕ := fun ⟨w', _⟩ =>
    T.roundDown w'.1.1 w.1.1 (teRelaxedTimeOf S WSet T w') + I.travelTime w'.1.1 w.1.1
  have hval : teRelaxedTimeOf S WSet T w =
      ((tePreds S WSet w).attach.image f).min' (hne'.attach.image f) := by
    conv_lhs => rw [teRelaxedTimeOf]
    exact dite_eq_left hne'
  rcases Finset.mem_image.mp (Finset.min'_mem _ (hne'.attach.image f)) with ⟨⟨w', hw'⟩, -, heq⟩
  exact ⟨w', (mem_tePreds_iff S WSet w w').mp hw', hval.trans heq.symm⟩

/-- Exact minimum characterization of $\pi_w$ when $N^-(w) \neq \emptyset$. -/
theorem teRelaxedTimeOf_of_inNeighborSet_nonempty {I : SNDInstance V K} (S : SNDSolution I)
    (WSet : Set (SNDInstance.PosWalk S.dispatchGraph)) (T : TimeDiscretisation I)
    {w : (V × K) × ℕ} (hne : ((teGraphOf S WSet).inNeighborSet w).Nonempty) :
    (∀ w' : (V × K) × ℕ, (teGraphOf S WSet).Adj w' w →
      teRelaxedTimeOf S WSet T w ≤
        T.roundDown w'.1.1 w.1.1 (teRelaxedTimeOf S WSet T w') + I.travelTime w'.1.1 w.1.1) ∧
    (∃ w' : (V × K) × ℕ, (teGraphOf S WSet).Adj w' w ∧
      teRelaxedTimeOf S WSet T w =
        T.roundDown w'.1.1 w.1.1 (teRelaxedTimeOf S WSet T w') + I.travelTime w'.1.1 w.1.1) :=
  ⟨fun _ hadj => teRelaxedTimeOf_le_of_adj S WSet T hadj,
    exists_pred_teRelaxedTimeOf_eq S WSet T hne⟩

/-- Relaxed arrival time $\pi_w$ in the full time-expanded too-long path graph $D_\mathcal{W}$. -/
noncomputable abbrev teRelaxedTime {I : SNDInstance V K} (S : SNDSolution I)
    (T : TimeDiscretisation I) (w : (V × K) × ℕ) : ℕ :=
  teRelaxedTimeOf S (allMinimalTLPs S) T w

theorem teRelaxedTime_of_inNeighborSet_empty {I : SNDInstance V K} (S : SNDSolution I)
    (T : TimeDiscretisation I) {w : (V × K) × ℕ} (hemp : (teGraph S).inNeighborSet w = ∅) :
    teRelaxedTime S T w = I.edt w.1.2 w.1.1 :=
  teRelaxedTimeOf_of_inNeighborSet_empty S (allMinimalTLPs S) T hemp

theorem teRelaxedTime_le_of_adj {I : SNDInstance V K} (S : SNDSolution I)
    (T : TimeDiscretisation I) {w' w : (V × K) × ℕ} (hadj : (teGraph S).Adj w' w) :
    teRelaxedTime S T w ≤
      T.roundDown w'.1.1 w.1.1 (teRelaxedTime S T w') + I.travelTime w'.1.1 w.1.1 :=
  teRelaxedTimeOf_le_of_adj S (allMinimalTLPs S) T hadj

theorem exists_pred_teRelaxedTime_eq {I : SNDInstance V K} (S : SNDSolution I)
    (T : TimeDiscretisation I) {w : (V × K) × ℕ}
    (hne : ((teGraph S).inNeighborSet w).Nonempty) :
    ∃ w' : (V × K) × ℕ, (teGraph S).Adj w' w ∧
      teRelaxedTime S T w =
        T.roundDown w'.1.1 w.1.1 (teRelaxedTime S T w') + I.travelTime w'.1.1 w.1.1 :=
  exists_pred_teRelaxedTimeOf_eq S (allMinimalTLPs S) T hne

theorem teRelaxedTime_of_inNeighborSet_nonempty {I : SNDInstance V K} (S : SNDSolution I)
    (T : TimeDiscretisation I) {w : (V × K) × ℕ}
    (hne : ((teGraph S).inNeighborSet w).Nonempty) :
    (∀ w' : (V × K) × ℕ, (teGraph S).Adj w' w →
      teRelaxedTime S T w ≤
        T.roundDown w'.1.1 w.1.1 (teRelaxedTime S T w') + I.travelTime w'.1.1 w.1.1) ∧
    (∃ w' : (V × K) × ℕ, (teGraph S).Adj w' w ∧
      teRelaxedTime S T w =
        T.roundDown w'.1.1 w.1.1 (teRelaxedTime S T w') + I.travelTime w'.1.1 w.1.1) :=
  teRelaxedTimeOf_of_inNeighborSet_nonempty S (allMinimalTLPs S) T hne

end RelaxedArrivalTimes

/-! ### 6. Claims 1–3, Subset Remark, and Theorem `criterion:tetlpg` -/

section GraphBasedCriterion

/-- Claim 1 of Theorem `criterion:tetlpg`: along every walk `p ∈ WSet`, the graph-propagated
relaxed arrival time is at most the walk's relaxed arrival time at every position `i`. -/
theorem teRelaxedTimeOf_le_walkRelaxedTime {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)} (T : TimeDiscretisation I)
    (hW : ∀ p ∈ WSet, S.IsMinimalTooLong p.walk)
    {p : SNDInstance.PosWalk S.dispatchGraph} (hp : p ∈ WSet) :
    ∀ (i : ℕ) (hi : i ≤ p.walk.length),
      teRelaxedTimeOf S WSet T (I.walkTimedNode p.walk i hi) ≤
        I.walkRelaxedTime T p.walk i hi := by
  intro i
  induction i with
  | zero =>
    intro hi
    have hmem : I.walkTimedNode p.walk 0 hi ∈ teStartsOf S WSet :=
      (mem_teStartsOf_iff S WSet _).mpr ⟨p, hp, I.walkTimedNode_zero p.walk hi⟩
    have hemp := (inNeighborSet_teGraphOf_eq_empty_iff hW
      (teStartsOf_subset_teVerticesOf S WSet hmem)).mpr hmem
    rw [teRelaxedTimeOf_of_inNeighborSet_empty S WSet T hemp, I.walkTimedNode_zero,
      I.walkRelaxedTime_zero]
  | succ i ih =>
    intro hi
    have hilt : i < p.walk.length := hi
    have hadj : (teGraphOf S WSet).Adj
        (I.walkTimedNode p.walk i hilt.le) (I.walkTimedNode p.walk (i + 1) hilt) :=
      (teGraphOf_adj_iff S WSet _ _).mpr ⟨p, hp, i, hilt, rfl, rfl⟩
    have hle := teRelaxedTimeOf_le_of_adj S WSet T hadj
    have h1 : (I.walkTimedNode p.walk i hilt.le).1 = walkVertex p.walk i hilt.le := by
      rw [SNDInstance.walkTimedNode_def]
    have h2 : (I.walkTimedNode p.walk (i + 1) hilt).1 = walkVertex p.walk (i + 1) hilt := by
      rw [SNDInstance.walkTimedNode_def]
    rw [h1, h2] at hle
    have hmono := T.roundDown_mono (walkVertex p.walk i hilt.le).1
      (walkVertex p.walk (i + 1) hilt).1 (ih hilt.le)
    rw [I.walkRelaxedTime_succ T p.walk i hilt]
    omega

/-- Subset Remark (`sections/refinement.tex:422-425`): for any subset `WSet` of minimal too-long
paths, if $\pi_w > \overline{t}(w)$ for all $w \in \mathcal{B}_{\mathcal{W}'}$, then every
walk in `WSet` is $\mathcal{T}$-relaxed too-long. -/
theorem all_mem_relaxedTooLong_of_teRelaxedTimeOf_gt_ldt {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)} (T : TimeDiscretisation I)
    (hW : ∀ p ∈ WSet, S.IsMinimalTooLong p.walk)
    (hbound : ∀ w ∈ teBoundariesOf S WSet,
      I.ldt w.1.2 w.1.1 < (teRelaxedTimeOf S WSet T w : ℤ)) :
    ∀ p ∈ WSet, I.IsRelaxedTooLong T p.walk := by
  intro p hp
  have hb : (p.dst, I.realArrivalTime p.walk) ∈ teBoundariesOf S WSet :=
    (mem_teBoundariesOf_iff S WSet _).mpr ⟨p, hp, rfl⟩
  have hgt := hbound _ hb
  have hle := teRelaxedTimeOf_le_walkRelaxedTime T hW hp p.walk.length le_rfl
  rw [I.walkTimedNode_length, I.walkRelaxedTime_length] at hle
  rw [I.isRelaxedTooLong_iff]
  dsimp only at hgt
  omega

/-- Claim 2 (`path-realising-ratw`): every node `w ∈ V(D_{W'})` is reached from some start node
`w₀ ∈ S_{W'}` by a path `P` whose projection realizes both the time labels and the relaxed arrival
times at every vertex along `P`. -/
theorem exists_path_realising_teRelaxedTimeOf {I : SNDInstance V K} {S : SNDSolution I}
    {WSet : Set (SNDInstance.PosWalk S.dispatchGraph)} (T : TimeDiscretisation I)
    (hW : ∀ p ∈ WSet, S.IsMinimalTooLong p.walk) {w : (V × K) × ℕ}
    (hw : w ∈ teVerticesOf S WSet) :
    ∃ (w₀ : (V × K) × ℕ) (P : ArrowWalk (teGraphOf S WSet).AdjHom w₀ w),
      w₀ ∈ teStartsOf S WSet ∧
      (∀ (i : ℕ) (hi : i ≤ P.length),
        I.walkRealTime (projTEWalk P) i (by rw [projTEWalk_length]; exact hi) =
          (walkVertex P i hi).2) ∧
      (∀ (i : ℕ) (hi : i ≤ P.length),
        I.walkRelaxedTime T (projTEWalk P) i (by rw [projTEWalk_length]; exact hi) =
          teRelaxedTimeOf S WSet T (walkVertex P i hi)) := by
  suffices ∀ (n : ℕ) (w : (V × K) × ℕ), w.2 = n → w ∈ teVerticesOf S WSet →
      ∃ (w₀ : (V × K) × ℕ) (P : ArrowWalk (teGraphOf S WSet).AdjHom w₀ w),
        w₀ ∈ teStartsOf S WSet ∧
        (∀ (i : ℕ) (hi : i ≤ P.length),
          I.walkRealTime (projTEWalk P) i (by rw [projTEWalk_length]; exact hi) =
            (walkVertex P i hi).2) ∧
        (∀ (i : ℕ) (hi : i ≤ P.length),
          I.walkRelaxedTime T (projTEWalk P) i (by rw [projTEWalk_length]; exact hi) =
            teRelaxedTimeOf S WSet T (walkVertex P i hi)) from
    this w.2 w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn hw
    by_cases hemp : (teGraphOf S WSet).inNeighborSet w = ∅
    · have hs : w ∈ teStartsOf S WSet := (inNeighborSet_teGraphOf_eq_empty_iff hW hw).mp hemp
      have hsc := (mem_teStartsOf_iff_slackConsumption_eq_zero hW hw).mp hs
      rw [SNDInstance.slackConsumption_def] at hsc
      refine ⟨w, ArrowWalk.nil w, hs, ?_, ?_⟩
      · intro i hi
        have hi0 : i = 0 := Nat.le_zero.mp hi
        subst hi0
        rw [I.walkRealTime_zero, walkVertex_zero]
        omega
      · intro i hi
        have hi0 : i = 0 := Nat.le_zero.mp hi
        subst hi0
        rw [I.walkRelaxedTime_zero, walkVertex_zero,
          teRelaxedTimeOf_of_inNeighborSet_empty S WSet T hemp]
    · obtain ⟨w', hadj, hpi⟩ :=
        exists_pred_teRelaxedTimeOf_eq S WSet T (Set.nonempty_iff_ne_empty.mpr hemp)
      obtain ⟨-, htime, hlt, hw', -⟩ := teGraphOf_adj_spec hadj
      obtain ⟨w₀, P', hw₀, hreal', hrel'⟩ := ih w'.2 (hn ▸ hlt) w' rfl hw'
      refine ⟨w₀, P'.cons ⟨hadj⟩, hw₀, ?_, ?_⟩
      · intro i hi
        have hi' : i ≤ P'.length + 1 := hi
        by_cases hle : i ≤ P'.length
        · rw [walkVertex_cons_of_le P' ⟨hadj⟩ hle hi,
            projTEWalk_walkRealTime_cons_of_le P' ⟨hadj⟩ hle hi]
          exact hreal' i hle
        · have hieq : i = P'.length + 1 := by omega
          subst hieq
          have hlenP : (P'.cons ⟨hadj⟩).length = P'.length + 1 := rfl
          rw [walkVertex_eq_of_eq _ hi le_rfl hlenP.symm, walkVertex_length]
          have hlenProj : (projTEWalk (P'.cons ⟨hadj⟩)).length = P'.length + 1 :=
            projTEWalk_length _
          rw [I.walkRealTime_eq_of_eq _ _ le_rfl hlenProj.symm, I.walkRealTime_length,
            projTEWalk_cons, I.realArrivalTime_cons]
          have hlast := hreal' P'.length le_rfl
          rw [walkVertex_length] at hlast
          have hlast' : I.realArrivalTime (projTEWalk P') = w'.2 := by
            rw [← I.walkRealTime_length (projTEWalk P') le_rfl]
            exact (I.walkRealTime_eq_of_eq _ le_rfl _ (projTEWalk_length P')).trans hlast
          rw [hlast']
          exact htime.symm
      · intro i hi
        have hi' : i ≤ P'.length + 1 := hi
        by_cases hle : i ≤ P'.length
        · rw [walkVertex_cons_of_le P' ⟨hadj⟩ hle hi,
            projTEWalk_walkRelaxedTime_cons_of_le T P' ⟨hadj⟩ hle hi]
          exact hrel' i hle
        · have hieq : i = P'.length + 1 := by omega
          subst hieq
          have hlenP : (P'.cons ⟨hadj⟩).length = P'.length + 1 := rfl
          rw [walkVertex_eq_of_eq _ hi le_rfl hlenP.symm, walkVertex_length]
          have hlenProj : (projTEWalk (P'.cons ⟨hadj⟩)).length = P'.length + 1 :=
            projTEWalk_length _
          rw [I.walkRelaxedTime_eq_of_eq T _ _ le_rfl hlenProj.symm, I.walkRelaxedTime_length,
            projTEWalk_cons, I.relaxedArrivalTime_cons]
          have hlast := hrel' P'.length le_rfl
          rw [walkVertex_length] at hlast
          have hlast' : I.relaxedArrivalTime T (projTEWalk P') = teRelaxedTimeOf S WSet T w' := by
            rw [← I.walkRelaxedTime_length T (projTEWalk P') le_rfl]
            exact (I.walkRelaxedTime_eq_of_eq T _ le_rfl _ (projTEWalk_length P')).trans hlast
          rw [hlast']
          exact hpi.symm

/-- Specialization of Claim 2 to the full time-expanded graph $D_\mathcal{W}$. -/
theorem exists_path_realising_teRelaxedTime {I : SNDInstance V K} {S : SNDSolution I}
    (T : TimeDiscretisation I) {w : (V × K) × ℕ} (hw : w ∈ teVertices S) :
    ∃ (w₀ : (V × K) × ℕ) (P : ArrowWalk (teGraph S).AdjHom w₀ w),
      w₀ ∈ teStarts S ∧
      (∀ (i : ℕ) (hi : i ≤ P.length),
        I.walkRealTime (projTEWalk P) i (by rw [projTEWalk_length]; exact hi) =
          (walkVertex P i hi).2) ∧
      (∀ (i : ℕ) (hi : i ≤ P.length),
        I.walkRelaxedTime T (projTEWalk P) i (by rw [projTEWalk_length]; exact hi) =
          teRelaxedTime S T (walkVertex P i hi)) :=
  exists_path_realising_teRelaxedTimeOf T (fun _ hp => hp) hw

/-- Claim 3 (`ratw-at-least-edt`): if every minimal too-long path in $D_S$ is
$\mathcal{T}$-relaxed too-long, then $\underline{t}(w) \le \pi_w$ for all $w \in V(D_\mathcal{W})$,
with strict inequality for $w \notin \mathcal{S}_\mathcal{W}$. -/
theorem edt_le_teRelaxedTime {I : SNDInstance V K} {S : SNDSolution I}
    (T : TimeDiscretisation I)
    (hall : ∀ (u v : V × K) (W : ArrowWalk S.dispatchGraph.AdjHom u v),
      S.IsMinimalTooLong W → I.IsRelaxedTooLong T W)
    {w : (V × K) × ℕ} (hw : w ∈ teVertices S) :
    I.edt w.1.2 w.1.1 ≤ teRelaxedTime S T w := by
  suffices ∀ (n : ℕ) (w : (V × K) × ℕ), w.2 = n → w ∈ teVertices S →
      I.edt w.1.2 w.1.1 ≤ teRelaxedTime S T w from
    this w.2 w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn hw
    by_cases hs : w ∈ teStarts S
    · have hemp := (inNeighborSet_teGraph_eq_empty_iff hw).mpr hs
      rw [teRelaxedTime_of_inNeighborSet_empty S T hemp]
    · rcases (mem_teVertices_iff S w).mp hw with ⟨p, hpmin, k, hk, hw_eq⟩
      have hk0 : 0 < k := by
        by_contra hle
        have hkzero : k = 0 := by omega
        subst hkzero
        rw [I.walkTimedNode_zero] at hw_eq
        exact hs ((mem_teStarts_iff S w).mpr ⟨p, hpmin, hw_eq⟩)
      have hp : p ∈ allMinimalTLPs S := hpmin
      let Pp := liftWalkToTE S (allMinimalTLPs S) p hp
      have hkp : k ≤ Pp.length := by rw [liftWalkToTE_length]; exact hk
      set sp := walkSplit Pp k hkp
      have hmid : sp.mid = w := by
        rw [← walkVertex_def Pp k hkp, liftWalkToTE_walkVertex S (allMinimalTLPs S) p hp k hkp,
          hw_eq]
      let Psuff : ArrowWalk (teGraph S).AdjHom w (p.dst, I.realArrivalTime p.walk) :=
        walkCast hmid rfl sp.suff
      have hPsuff_len : Psuff.length = p.walk.length - k := by
        dsimp only [Psuff]
        rw [walkCast_length, walkSplit_suff_length Pp k hkp, liftWalkToTE_length]
      have hPp_decomp : p.walk =
          (projTEWalk (walkCast rfl hmid sp.pref)).comp (projTEWalk Psuff) := by
        have hcomp : (walkCast rfl hmid sp.pref).comp Psuff = Pp := by
          dsimp only [Psuff, walkCast]
          subst hmid
          exact sp.comp_eq
        rw [← projTEWalk_comp, hcomp]
        exact (projTEWalk_liftWalkToTE S (allMinimalTLPs S) p hp).symm
      obtain ⟨w₀, P', hw₀, -, hrel'⟩ := exists_path_realising_teRelaxedTime T hw
      let P'' : ArrowWalk (teGraph S).AdjHom w₀ (p.dst, I.realArrivalTime p.walk) :=
        P'.comp Psuff
      have hwend : (p.dst, I.realArrivalTime p.walk) ∈ teBoundaries S :=
        (mem_teBoundaries_iff S _).mpr ⟨p, hpmin, rfl⟩
      have htl'' : I.IsTooLong (projTEWalk P'') :=
        isTooLong_projTEWalk_teGraph_of_start_boundary P'' hw₀ hwend
      have hdisp'' : S.IsDispatchWalk (projTEWalk P'') :=
        isDispatchWalk_projTEWalk (fun _ h => h) P'' (teStarts_subset_teVertices S hw₀)
      obtain ⟨x, y, q₁, Wstar, q₂, hW''eq, hWstar_min⟩ :=
        SNDSolution.exists_minimalTooLong_subwalk hdisp'' htl''
      obtain ⟨wj, P₁₂, P₂, hj, hP''1, hP₁₂_heq, -⟩ :=
        exists_te_comp_of_projTEWalk_comp P'' (q₁.comp Wstar) q₂ hW''eq
      subst hj
      have hP₁₂_eq : projTEWalk P₁₂ = q₁.comp Wstar := eq_of_heq hP₁₂_heq
      obtain ⟨wi, P₁, Pstar, hi, hP₁₂_comp, -, hPstar_heq⟩ :=
        exists_te_comp_of_projTEWalk_comp P₁₂ q₁ Wstar hP₁₂_eq
      subst hi
      have hPstar_eq : projTEWalk Pstar = Wstar := eq_of_heq hPstar_heq
      have hwi_vert : wi ∈ teVertices S :=
        mem_teVerticesOf_end_of_walk P₁ (teStarts_subset_teVertices S hw₀)
      have hWstar_tl : I.IsTooLong Wstar := by
        rw [SNDSolution.isMinimalTooLong_def] at hWstar_min
        exact hWstar_min.2.1
      have hwj_bound : wj ∈ teBoundaries S := by
        apply mem_teBoundaries_of_isTooLong_projTEWalk Pstar hwi_vert
        rwa [hPstar_eq]
      have hP₂_len : P₂.length = 0 :=
        length_eq_zero_of_outNeighborSet_empty P₂
          ((outNeighborSet_teGraph_eq_empty_iff (teBoundaries_subset_teVertices S hwj_bound)).mpr
            hwj_bound)
      cases P₂ with
      | cons _ _ => simp at hP₂_len
      | nil =>
        have hP''_eq : P'.comp Psuff = P₁.comp Pstar := by
          change P'' = P₁₂ at hP''1
          exact hP''1.trans hP₁₂_comp
        have hlt_len : P₁.length < P'.length := by
          by_contra hge
          push Not at hge
          obtain ⟨R, -, hRcomp, -⟩ := comp_split_of_eq_comp P' Psuff P₁ Pstar hP''_eq hge
          have hdecomp_p :
              p.walk =
                (((projTEWalk (walkCast rfl hmid sp.pref)).comp (projTEWalk R)).comp
                  (projTEWalk Pstar)).comp (ArrowWalk.nil p.dst) := by
            calc p.walk
                = (projTEWalk (walkCast rfl hmid sp.pref)).comp (projTEWalk Psuff) := hPp_decomp
              _ = (projTEWalk (walkCast rfl hmid sp.pref)).comp
                    (projTEWalk (R.comp Pstar)) := by rw [← hRcomp]
              _ = ((projTEWalk (walkCast rfl hmid sp.pref)).comp (projTEWalk R)).comp
                    (projTEWalk Pstar) := by rw [projTEWalk_comp, arrowWalk_comp_assoc]
              _ = (((projTEWalk (walkCast rfl hmid sp.pref)).comp (projTEWalk R)).comp
                    (projTEWalk Pstar)).comp (ArrowWalk.nil p.dst) := rfl
          have hstar_lt : (projTEWalk Pstar).length < p.walk.length := by
            have hlenR : R.length + Pstar.length = Psuff.length := by
              rw [← arrowWalk_length_comp, hRcomp]
            rw [projTEWalk_length]
            omega
          have hpmin_unfold := hpmin
          rw [SNDSolution.isMinimalTooLong_def] at hpmin_unfold
          have hnot := hpmin_unfold.2.2
            ((projTEWalk (walkCast rfl hmid sp.pref)).comp (projTEWalk R))
            (projTEWalk Pstar) (ArrowWalk.nil p.dst) hdecomp_p hstar_lt
          rw [hPstar_eq] at hnot
          exact hnot hWstar_tl
        obtain ⟨R, hP₁R, hRsuff, hRlen⟩ :=
          comp_split_of_eq_comp P₁ Pstar P' Psuff hP''_eq.symm hlt_len.le
        have hRpos : 0 < R.length := by omega
        have hwi_lt : wi.2 < w.2 := by
          have hle := teGraphOf_walk_time_le R
          omega
        have hedt_wi : I.edt wi.1.2 wi.1.1 ≤ teRelaxedTime S T wi :=
          ih wi.2 (hn ▸ hwi_lt) wi rfl hwi_vert
        have hP₁_rel : I.relaxedArrivalTime T (projTEWalk P₁) = teRelaxedTime S T wi := by
          have hi_le : P₁.length ≤ P'.length := hlt_len.le
          have h1 := hrel' P₁.length hi_le
          have hmid_i : walkVertex P' P₁.length hi_le = wi := walkVertex_of_comp P₁ R hP₁R hi_le
          have h2 : I.walkRelaxedTime T (projTEWalk P') P₁.length
              (by rw [projTEWalk_length]; exact hi_le) =
              I.relaxedArrivalTime T (projTEWalk P₁) := by
            have hp_eq : (projTEWalk P₁).comp (projTEWalk R) = projTEWalk P' := by
              rw [← projTEWalk_comp, hP₁R]
            have hlen_p : (projTEWalk P₁).length = P₁.length := projTEWalk_length P₁
            rw [I.walkRelaxedTime_eq_of_eq T (projTEWalk P') _
              (by rw [hlen_p, projTEWalk_length]; exact hi_le) hlen_p.symm]
            exact I.walkRelaxedTime_of_comp T (projTEWalk P₁) (projTEWalk R) hp_eq _
          rw [h2, hmid_i] at h1
          exact h1
        have hP'_rel : I.relaxedArrivalTime T (projTEWalk P') = teRelaxedTime S T w := by
          have h1 := hrel' P'.length le_rfl
          rw [walkVertex_length] at h1
          rw [← I.walkRelaxedTime_length T (projTEWalk P') le_rfl]
          exact (I.walkRelaxedTime_eq_of_eq T _ le_rfl _ (projTEWalk_length P')).trans h1
        have hR_le : I.relaxedArrivalTime T (projTEWalk R) ≤ teRelaxedTime S T w := by
          rw [← hP'_rel, ← hP₁R, projTEWalk_comp]
          exact I.relaxedArrivalTime_le_comp_of_edt_le T (hP₁_rel.symm ▸ hedt_wi) (projTEWalk R)
        have hR_gt : I.edt w.1.2 w.1.1 < I.relaxedArrivalTime T (projTEWalk R) := by
          have hWstar_rtl : I.IsRelaxedTooLong T (projTEWalk Pstar) := by
            rw [hPstar_eq]; exact hall _ _ Wstar hWstar_min
          have hWstar_min' : S.IsMinimalTooLong (projTEWalk Pstar) := by
            rw [hPstar_eq]; exact hWstar_min
          have hRle_star : (projTEWalk R).length ≤ (projTEWalk Pstar).length := by
            rw [← hRsuff, projTEWalk_comp, arrowWalk_length_comp]; omega
          have hgt := edt_lt_walkRelaxedTime_of_isMinimalTooLong hWstar_min' hWstar_rtl
            (projTEWalk R).length (by rw [projTEWalk_length]; exact hRpos) hRle_star
          have hv : walkVertex (projTEWalk Pstar) (projTEWalk R).length hRle_star = w.1 :=
            walkVertex_of_comp (projTEWalk R) (projTEWalk Psuff)
              (by rw [← projTEWalk_comp, hRsuff]) hRle_star
          have hr : I.walkRelaxedTime T (projTEWalk Pstar) (projTEWalk R).length hRle_star =
              I.relaxedArrivalTime T (projTEWalk R) :=
            I.walkRelaxedTime_of_comp T (projTEWalk R) (projTEWalk Psuff)
              (by rw [← projTEWalk_comp, hRsuff]) hRle_star
          rw [hv, hr] at hgt
          exact hgt
        omega

/-- Theorem `criterion:tetlpg` (`sections/refinement.tex:346-420`): assuming no single-node
too-long paths, all minimal too-long paths in $D_S$ are $\mathcal{T}$-relaxed too-long if and
only if $\pi_w > \overline{t}(w)$ for every boundary node $w \in \mathcal{B}_\mathcal{W}$. -/
theorem all_minimalTooLong_relaxedTooLong_iff_teRelaxedTime_gt_ldt {I : SNDInstance V K}
    {S : SNDSolution I} (hns : S.NoSingleNodeTooLong) (T : TimeDiscretisation I) :
    (∀ (u v : V × K) (W : ArrowWalk S.dispatchGraph.AdjHom u v),
      S.IsMinimalTooLong W → I.IsRelaxedTooLong T W) ↔
    (∀ w ∈ teBoundaries S, I.ldt w.1.2 w.1.1 < (teRelaxedTime S T w : ℤ)) := by
  constructor
  · intro hall w hw
    have hw_vert : w ∈ teVertices S := teBoundaries_subset_teVertices S hw
    obtain ⟨w₀, P, hw₀, -, hrel⟩ := exists_path_realising_teRelaxedTime T hw_vert
    have htl : I.IsTooLong (projTEWalk P) :=
      isTooLong_projTEWalk_teGraph_of_start_boundary P hw₀ hw
    have hdisp : S.IsDispatchWalk (projTEWalk P) :=
      isDispatchWalk_projTEWalk (fun _ h => h) P (teStarts_subset_teVertices S hw₀)
    obtain ⟨x, y, q₁, Wstar, q₂, hPeq, hWstar_min⟩ :=
      SNDSolution.exists_minimalTooLong_subwalk hdisp htl
    obtain ⟨wj, P₁₂, P₂, hj, hP1, hP₁₂_heq, -⟩ :=
      exists_te_comp_of_projTEWalk_comp P (q₁.comp Wstar) q₂ hPeq
    subst hj
    have hP₁₂_eq : projTEWalk P₁₂ = q₁.comp Wstar := eq_of_heq hP₁₂_heq
    obtain ⟨wi, P₁, Pstar, hi, hP₁₂_comp, -, hPstar_heq⟩ :=
      exists_te_comp_of_projTEWalk_comp P₁₂ q₁ Wstar hP₁₂_eq
    subst hi
    have hPstar_eq : projTEWalk Pstar = Wstar := eq_of_heq hPstar_heq
    have hwi_vert : wi ∈ teVertices S :=
      mem_teVerticesOf_end_of_walk P₁ (teStarts_subset_teVertices S hw₀)
    have hWstar_tl : I.IsTooLong Wstar := by
      rw [SNDSolution.isMinimalTooLong_def] at hWstar_min
      exact hWstar_min.2.1
    have hwj_bound : wj ∈ teBoundaries S := by
      apply mem_teBoundaries_of_isTooLong_projTEWalk Pstar hwi_vert
      rwa [hPstar_eq]
    have hP₂_len : P₂.length = 0 :=
      length_eq_zero_of_outNeighborSet_empty P₂
        ((outNeighborSet_teGraph_eq_empty_iff (teBoundaries_subset_teVertices S hwj_bound)).mpr
          hwj_bound)
    cases P₂ with
    | cons _ _ => simp at hP₂_len
    | nil =>
      have hP_comp : P₁.comp Pstar = P := by
        change P = P₁₂ at hP1
        exact (hP1.trans hP₁₂_comp).symm
      have hWstar_rtl : I.IsRelaxedTooLong T (projTEWalk Pstar) := by
        rw [hPstar_eq]; exact hall _ _ Wstar hWstar_min
      have hedt_wi : I.edt wi.1.2 wi.1.1 ≤ teRelaxedTime S T wi :=
        edt_le_teRelaxedTime T hall hwi_vert
      have hi_le : P₁.length ≤ P.length := by
        rw [← hP_comp, arrowWalk_length_comp]; omega
      have hP₁_rel : I.relaxedArrivalTime T (projTEWalk P₁) = teRelaxedTime S T wi := by
        have h1 := hrel P₁.length hi_le
        have hmid_i : walkVertex P P₁.length hi_le = wi :=
          walkVertex_of_comp P₁ Pstar hP_comp hi_le
        have h2 : I.walkRelaxedTime T (projTEWalk P) P₁.length
            (by rw [projTEWalk_length]; exact hi_le) =
            I.relaxedArrivalTime T (projTEWalk P₁) := by
          have hp_eq : (projTEWalk P₁).comp (projTEWalk Pstar) = projTEWalk P := by
            rw [← projTEWalk_comp, hP_comp]
          have hlen_p : (projTEWalk P₁).length = P₁.length := projTEWalk_length P₁
          rw [I.walkRelaxedTime_eq_of_eq T (projTEWalk P) _
            (by rw [hlen_p, projTEWalk_length]; exact hi_le) hlen_p.symm]
          exact I.walkRelaxedTime_of_comp T (projTEWalk P₁) (projTEWalk Pstar) hp_eq _
        rw [h2, hmid_i] at h1
        exact h1
      have hP_rel : I.relaxedArrivalTime T (projTEWalk P) = teRelaxedTime S T w := by
        have h1 := hrel P.length le_rfl
        rw [walkVertex_length] at h1
        rw [← I.walkRelaxedTime_length T (projTEWalk P) le_rfl]
        exact (I.walkRelaxedTime_eq_of_eq T _ le_rfl _ (projTEWalk_length P)).trans h1
      have hle : I.relaxedArrivalTime T (projTEWalk Pstar) ≤ teRelaxedTime S T w := by
        rw [← hP_rel, ← hP_comp, projTEWalk_comp]
        exact I.relaxedArrivalTime_le_comp_of_edt_le T (hP₁_rel.symm ▸ hedt_wi) (projTEWalk Pstar)
      have hgt : I.ldt w.1.2 w.1.1 < (I.relaxedArrivalTime T (projTEWalk Pstar) : ℤ) :=
        (I.isRelaxedTooLong_iff T _).mp hWstar_rtl
      omega
  · intro hbound u v W hmin
    let p : SNDInstance.PosWalk S.dispatchGraph :=
      ⟨u, v, W, hmin.length_pos_of_noSingleNodeTooLong hns⟩
    exact all_mem_relaxedTooLong_of_teRelaxedTimeOf_gt_ldt T (fun _ h => h) hbound p hmin

end GraphBasedCriterion

end Papers.arxiv_2609_39269
