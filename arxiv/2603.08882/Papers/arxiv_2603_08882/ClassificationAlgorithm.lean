module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinni Lin, Fernando Antoneli, Yangyang
   Wang, "Automated Classification of Homeostasis Structure in Input-Output Networks",
   arXiv:2603.08882 (v1), https://arxiv.org/abs/2603.08882v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Homeostasis.BlockFactorization
public import PaperLib.Dynamics.Homeostasis.VectorDeterminant
public import Papers.arxiv_2603_08882.AugmentedMISO
public import Papers.arxiv_2603_08882.InputEqOutput

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases

/-!
# Classification Algorithm, SISO Soundness, and Multi-Input Reductions

Formalizes Subsection 2.1.2,
Remark `\label{rmk:input=output}`, Subsection 2.3 (reduction to the single input node case), and
Section 3 of Xinni Lin, Fernando
Antoneli, and Yangyang Wang, *Automated Classification of Homeostasis Structure in Input-Output
Networks* (`arXiv:2603.08882v1`), under standard Lean axioms:

1. **Computable finite classification algorithm on `Fin n`**:
   bounded reachability closure (`isDownstreamBool`, `isUpstreamBool`, `isCoreVertexBool`,
   `isCoreSISOBool`, `coreVerticesFin`), `ιo`-simple path enumeration (`enumIOPathsFin`),
   computable node classifiers (`isSimpleBool`, `isSuperSimpleBool`, `isAppendageBool`,
   `simpleNodesFin`, `superSimpleNodesFin`, `appendageNodesFin`, `orderedSuperSimpleNodesFin`),
   equivalence proofs on any decidable `Digraph (Fin n)`, and sanity checks on both the
   computable 4-node WHAG network (`whagFourNodeComputable_decide_sanity`) and
   `Dynamics.whagFourNodeDigraph` (`whagFourNodeDigraph_classification_sanity`).
2. **End-to-end SISO classification soundness, factorization, and irreducibility**:
   `thm_siso_algorithm_distinct` for `ι ≠ o`, and `thm_siso_algorithm_unified` covering both
   `ι ≠ o` and `ι = o` (realizing `\label{rmk:input=output}`).
3. **Reduction of multiple-input networks to single-input-node SISO classification**:
   `thm_multiInputNode_algorithm_reduction` and `thm_miso_algorithm_reduction`.
-/

public section

namespace Papers.arxiv_2603_08882

open Dynamics Filter Finset Function Matrix Relation
open scoped Topology

/-! ### Section 1: Computable Finite Classification Algorithm on `Fin n` -/

section ComputableFinAlgorithm

/-- Bounded breadth-first reachability closure in at most `k` steps on `Digraph (Fin n)`. -/
@[expose] def reachClosureAux {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] :
    ℕ → List (Fin n) → List (Fin n)
  | 0, vis => vis
  | k + 1, vis =>
    let add := (List.finRange n).filter fun v ↦
      !vis.contains v && vis.any fun u ↦ decide (D.Adj u v)
    if add.isEmpty then vis else reachClosureAux D k (vis ++ add)

/-- Computable Boolean downstream reachability on a decidable `Digraph (Fin n)`. -/
@[expose] def isDownstreamBool {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (u v : Fin n) : Bool :=
  (reachClosureAux D n [u]).contains v

/-- Definitional unfolding of `isDownstreamBool`. -/
lemma isDownstreamBool_def {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] (u v : Fin n) :
    isDownstreamBool D u v = (reachClosureAux D n [u]).contains v := rfl

/-- Computable Boolean upstream reachability (`v` reaches `u`) on a decidable `Digraph (Fin n)`. -/
@[expose] def isUpstreamBool {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (u v : Fin n) : Bool :=
  isDownstreamBool D v u

/-- Definitional unfolding of `isUpstreamBool`. -/
lemma isUpstreamBool_def {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] (u v : Fin n) :
    isUpstreamBool D u v = isDownstreamBool D v u := rfl

/-- Computable core-membership test (`IsDownstream D ι v ∧ IsUpstream D o v`) on `Fin n`. -/
@[expose] def isCoreVertexBool {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o v : Fin n) : Bool :=
  isDownstreamBool D ι v && isUpstreamBool D o v

/-- Definitional unfolding of `isCoreVertexBool`. -/
lemma isCoreVertexBool_def {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] (ι o v : Fin n) :
    isCoreVertexBool D ι o v = (isDownstreamBool D ι v && isUpstreamBool D o v) := rfl

/-- Computable SISO core predicate on a decidable `Digraph (Fin n)`. -/
@[expose] def isCoreSISOBool {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o : Fin n) : Bool :=
  (List.finRange n).all (isCoreVertexBool D ι o)

/-- Definitional unfolding of `isCoreSISOBool`. -/
lemma isCoreSISOBool_def {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] (ι o : Fin n) :
    isCoreSISOBool D ι o = (List.finRange n).all (isCoreVertexBool D ι o) := rfl

/-- Computable list of core vertices of `(D, ι, o)` on `Fin n`. -/
@[expose] def coreVerticesFin {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o : Fin n) : List (Fin n) :=
  (List.finRange n).filter (isCoreVertexBool D ι o)

/-- Definitional unfolding of `coreVerticesFin`. -/
lemma coreVerticesFin_def {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] (ι o : Fin n) :
    coreVerticesFin D ι o = (List.finRange n).filter (isCoreVertexBool D ι o) := rfl

private lemma reachClosureAux_sound {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (u : Fin n) : ∀ (k : ℕ) (vis : List (Fin n)), (∀ x ∈ vis, IsDownstream D u x) →
      ∀ x ∈ reachClosureAux D k vis, IsDownstream D u x
  | 0, _, hvis, x, hx => hvis x hx
  | k + 1, vis, hvis, x, hx => by
    dsimp only [reachClosureAux] at hx; split_ifs at hx
    · exact hvis x hx
    · refine reachClosureAux_sound D u k _ (fun z hz ↦ ?_) x hx
      rcases List.mem_append.mp hz with hz | hz
      · exact hvis z hz
      · simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
          List.any_eq_true, decide_eq_true_eq] at hz
        obtain ⟨y, hy, hyz⟩ := hz.2; exact (hvis y hy).trans (isDownstream_of_adj hyz)

private lemma subset_reachClosureAux {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] :
    ∀ (k : ℕ) (vis : List (Fin n)) {x : Fin n}, x ∈ vis → x ∈ reachClosureAux D k vis
  | 0, _, _, hx => hx
  | k + 1, vis, _, hx => by
    dsimp only [reachClosureAux]; split_ifs
    · exact hx
    · exact subset_reachClosureAux D k _ (List.mem_append_left _ hx)

private lemma reachClosureAux_closed {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] :
    ∀ (k : ℕ) (vis : List (Fin n)), vis.Nodup → n ≤ vis.length + k →
      ∀ a ∈ reachClosureAux D k vis, ∀ b : Fin n, D.Adj a b → b ∈ reachClosureAux D k vis
  | 0, vis, hnd, hlen, _, _, b, _ => by
    have hc : vis.toFinset.card = Fintype.card (Fin n) :=
      le_antisymm (Finset.card_le_univ _)
        (by rw [List.toFinset_card_of_nodup hnd, Fintype.card_fin]; omega)
    exact List.mem_toFinset.mp ((Finset.eq_univ_of_card vis.toFinset hc) ▸ Finset.mem_univ b)
  | k + 1, vis, hnd, hlen, a, ha, b, hab => by
    dsimp only [reachClosureAux] at ha ⊢
    set add := (List.finRange n).filter fun v ↦
      !vis.contains v && vis.any fun u ↦ decide (D.Adj u v)
    split_ifs at ha ⊢ with hEmpty
    · by_contra hb
      have hb_add : b ∈ add := by
        simp only [add, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
          Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.any_eq_true,
          decide_eq_true_eq]
        exact ⟨hb, a, ha, hab⟩
      rw [List.isEmpty_iff.mp hEmpty] at hb_add; cases hb_add
    · have hnd' : (vis ++ add).Nodup := List.nodup_append.mpr
        ⟨hnd, (List.nodup_finRange n).filter _, fun z hz _ hy heq ↦ by
          simp only [add, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
            Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hy
          exact hy.1 (heq ▸ hz)⟩
      have hpos : 0 < add.length := List.length_pos_iff.mpr fun h ↦ hEmpty (List.isEmpty_iff.mpr h)
      exact reachClosureAux_closed D k (vis ++ add) hnd' (by rw [List.length_append]; omega)
        a ha b hab

/-- Soundness and completeness of `isDownstreamBool` relative to `Dynamics.IsDownstream`. -/
theorem isDownstreamBool_eq_true_iff {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (u v : Fin n) : isDownstreamBool D u v = true ↔ IsDownstream D u v := by
  simp only [isDownstreamBool, List.contains_eq_mem, decide_eq_true_eq]
  refine ⟨reachClosureAux_sound D u n [u] (fun x hx ↦
    List.mem_singleton.mp hx ▸ isDownstream_refl D u) v, fun huv ↦ ?_⟩
  rw [isDownstream_iff] at huv; induction huv with
  | refl => exact subset_reachClosureAux D n [u] List.mem_cons_self
  | @tail a b _ hab ih =>
    exact reachClosureAux_closed D n [u] (List.nodup_singleton u) (by simp) a ih b hab

/-- Soundness and completeness of `isUpstreamBool` relative to `Dynamics.IsUpstream`. -/
theorem isUpstreamBool_eq_true_iff {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (u v : Fin n) : isUpstreamBool D u v = true ↔ IsUpstream D u v :=
  isDownstreamBool_eq_true_iff D v u

/-- Soundness and completeness of `isCoreVertexBool` relative to `Dynamics.coreVertexSet`. -/
theorem isCoreVertexBool_eq_true_iff {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o v : Fin n) : isCoreVertexBool D ι o v = true ↔ v ∈ coreVertexSet D ι o := by
  rw [isCoreVertexBool_def, Bool.and_eq_true, isDownstreamBool_eq_true_iff,
    isUpstreamBool_eq_true_iff, mem_coreVertexSet]

/-- Soundness and completeness of `isCoreSISOBool` relative to `Dynamics.IsCoreSISO`. -/
theorem isCoreSISOBool_eq_true_iff {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o : Fin n) : isCoreSISOBool D ι o = true ↔ IsCoreSISO D ι o := by
  simp only [isCoreSISOBool_def, List.all_eq_true, List.mem_finRange, true_implies,
    isCoreVertexBool_eq_true_iff, mem_coreVertexSet, isCoreSISO_iff]

/-- Membership in `coreVerticesFin` coincides with membership in `Dynamics.coreVertexSet`. -/
theorem mem_coreVerticesFin_iff {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o v : Fin n) : v ∈ coreVerticesFin D ι o ↔ v ∈ coreVertexSet D ι o := by
  simp [coreVerticesFin, isCoreVertexBool_eq_true_iff]

/-- Depth-bounded simple-path enumeration helper on `Digraph (Fin n)`. -/
@[expose] def enumIOPathsAuxFin {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (o : Fin n) : ℕ → Fin n → List (Fin n) → List (List (Fin n))
  | 0, u, _ => if u == o then [[o]] else []
  | k + 1, u, vis =>
    if u == o then [[o]]
    else (List.finRange n).flatMap fun w ↦
      if decide (D.Adj u w) && !vis.contains w && w != u then
        (enumIOPathsAuxFin D o k w (u :: vis)).map (u :: ·)
      else []

/-- Computable enumerator of all `ιo`-simple paths in a decidable `Digraph (Fin n)`. -/
@[expose] def enumIOPathsFin {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o : Fin n) : List (List (Fin n)) :=
  if ι == o then [] else enumIOPathsAuxFin D o n ι []

/-- Definitional unfolding of `enumIOPathsFin`. -/
lemma enumIOPathsFin_def {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] (ι o : Fin n) :
    enumIOPathsFin D ι o = if ι == o then [] else enumIOPathsAuxFin D o n ι [] := rfl

private lemma enumIOPathsAuxFin_sound {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (o : Fin n) : ∀ k u vis {P}, u ∉ vis →
      P ∈ enumIOPathsAuxFin D o k u vis → D.IsDirectedPathFromTo P u o ∧ ∀ x ∈ P, x ∉ vis
  | k, u, vis, _, hu, hm => by
    have hbase : ∀ {P}, P = [o] → u = o →
        D.IsDirectedPathFromTo P u o ∧ ∀ x ∈ P, x ∉ vis := fun h1 h2 ↦
      h1 ▸ h2 ▸ ⟨⟨Digraph.isDirectedPath_singleton D u, rfl, rfl⟩, by simp [hu]⟩
    cases k with
    | zero =>
      simp only [enumIOPathsAuxFin, beq_iff_eq] at hm; split_ifs at hm with huo
      · exact hbase (List.mem_singleton.mp hm) huo
      · simp at hm
    | succ k =>
      simp only [enumIOPathsAuxFin, beq_iff_eq] at hm; split_ifs at hm with huo
      · exact hbase (List.mem_singleton.mp hm) huo
      · rw [List.mem_flatMap] at hm; obtain ⟨w, _, hw⟩ := hm; split_ifs at hw with hc
        · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not, bne_iff_ne, decide_eq_true_eq] at hc
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hw
          obtain ⟨hQp, hQd⟩ :=
            enumIOPathsAuxFin_sound D o k w (u :: vis) (by simp [hc.1.2, hc.2]) hQ
          rcases Q with _ | ⟨y, _⟩
          · exact absurd rfl hQp.1.1
          · obtain rfl : y = w := Option.some.inj hQp.2.1
            exact ⟨⟨⟨by simp,
              List.nodup_cons.mpr ⟨fun h ↦ hQd u h List.mem_cons_self, hQp.1.2.1⟩,
              List.isChain_cons_cons.mpr ⟨hc.1.1, hQp.1.2.2⟩⟩, rfl, hQp.2.2⟩,
              fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hu)
                fun hxQ ↦ hQd x hxQ ∘ List.mem_cons_of_mem u⟩
        · simp at hw

private lemma enumIOPathsAuxFin_complete {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (o : Fin n) : ∀ k u vis {P},
      D.IsDirectedPathFromTo P u o → (∀ x ∈ P, x ∉ vis) → P.length ≤ k + 1 →
      P ∈ enumIOPathsAuxFin D o k u vis
  | k, u, vis, P, hP, hdisj, hlen => by
    rcases P with _ | ⟨x, tail⟩
    · exact absurd rfl hP.1.1
    · obtain rfl : x = u := Option.some.inj hP.2.1; by_cases huo : x = o
      · subst o; rcases tail with _ | ⟨w, rest⟩
        · cases k <;> simp [enumIOPathsAuxFin]
        · have hl : (x :: w :: rest).getLast (by simp) = x :=
            Option.some.inj ((List.getLast?_eq_some_getLast (by simp)).symm.trans hP.2.2)
          exact absurd (hl.symm ▸ List.getLast_cons (l := w :: rest) (a := x) (by simp) ▸
            List.getLast_mem (by simp)) (List.nodup_cons.mp hP.1.2.1).1
      · rcases tail with _ | ⟨w, rest⟩
        · exact absurd (Option.some.inj hP.2.2) huo
        · rcases k with _ | k
          · simp at hlen
          · simp only [enumIOPathsAuxFin, beq_iff_eq]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h huo, List.mem_flatMap]
            have hnd := List.nodup_cons.mp hP.1.2.1
            have hch := List.isChain_cons_cons.mp hP.1.2.2
            have hc : (decide (D.Adj x w) && !vis.contains w && w != x) = true := by
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
                decide_eq_false_iff_not, bne_iff_ne, decide_eq_true_eq]
              exact ⟨⟨hch.1, hdisj w (List.mem_cons_of_mem x List.mem_cons_self)⟩,
                fun hwx ↦ hnd.1 (hwx ▸ List.mem_cons_self)⟩
            refine ⟨w, List.mem_finRange w, ?_⟩; rw [hc]; simp only [↓reduceIte, List.mem_map]
            exact ⟨w :: rest, enumIOPathsAuxFin_complete D o k w (x :: vis)
              ⟨⟨by simp, hnd.2, hch.2⟩, rfl, hP.2.2⟩
              (fun z hz ↦ List.not_mem_cons_of_ne_of_not_mem (fun hzx ↦ hnd.1 (hzx ▸ hz))
                (hdisj z (List.mem_cons_of_mem x hz))) (by simpa using hlen), rfl⟩

/-- `P ∈ enumIOPathsFin D ι o ↔ IsIOPath D ι o P` for every decidable `Digraph (Fin n)`
(returning `[]` when `ι = o`). -/
theorem mem_enumIOPathsFin_iff {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o : Fin n) (P : List (Fin n)) :
    P ∈ enumIOPathsFin D ι o ↔ IsIOPath D ι o P := by
  by_cases hne : ι = o
  · subst hne; exact ⟨fun h ↦ by simp [enumIOPathsFin_def] at h, fun h ↦ absurd h not_isIOPath_self⟩
  · simp only [enumIOPathsFin_def, beq_iff_eq, hne, ↓reduceIte]
    refine ⟨fun hm ↦ ?_, fun h ↦ enumIOPathsAuxFin_complete D o n ι [] h.1 (by simp)
      (h.1.1.2.1.length_le_card.trans (by simp))⟩
    have hP := (enumIOPathsAuxFin_sound D o n ι [] (by simp) hm).1; refine ⟨hP, ?_⟩
    rcases P with _ | ⟨_, _ | ⟨_, _⟩⟩
    · exact absurd rfl hP.1.1
    · exact absurd ((Option.some.inj hP.2.1).symm.trans (Option.some.inj hP.2.2)) hne
    · simp

/-- Computable Boolean classifier for simple nodes of `(D, ι, o)` on `Fin n`. -/
@[expose] def isSimpleBool {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o v : Fin n) : Bool :=
  (enumIOPathsFin D ι o).any (fun P ↦ P.contains v)

/-- Definitional unfolding of `isSimpleBool`. -/
lemma isSimpleBool_def {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] (ι o v : Fin n) :
    isSimpleBool D ι o v = (enumIOPathsFin D ι o).any (fun P ↦ P.contains v) := rfl

/-- Computable Boolean classifier for super-simple nodes of `(D, ι, o)` on `Fin n`. -/
@[expose] def isSuperSimpleBool {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o v : Fin n) : Bool :=
  !(enumIOPathsFin D ι o).isEmpty && (enumIOPathsFin D ι o).all (fun P ↦ P.contains v)

/-- Definitional unfolding of `isSuperSimpleBool`. -/
lemma isSuperSimpleBool_def {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] (ι o v : Fin n) :
    isSuperSimpleBool D ι o v =
      (!(enumIOPathsFin D ι o).isEmpty && (enumIOPathsFin D ι o).all (·.contains v)) := rfl

/-- Computable Boolean classifier for appendage nodes of `(D, ι, o)` on `Fin n`. -/
@[expose] def isAppendageBool {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o v : Fin n) : Bool :=
  !isSimpleBool D ι o v

/-- Definitional unfolding of `isAppendageBool`. -/
lemma isAppendageBool_def {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] (ι o v : Fin n) :
    isAppendageBool D ι o v = !isSimpleBool D ι o v := rfl

/-- Computable list of simple nodes of `(D, ι, o)` on `Fin n`. -/
@[expose] def simpleNodesFin {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o : Fin n) : List (Fin n) :=
  (List.finRange n).filter (isSimpleBool D ι o)

/-- Definitional unfolding of `simpleNodesFin`. -/
lemma simpleNodesFin_def {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] (ι o : Fin n) :
    simpleNodesFin D ι o = (List.finRange n).filter (isSimpleBool D ι o) := rfl

/-- Computable list of super-simple nodes of `(D, ι, o)` on `Fin n`. -/
@[expose] def superSimpleNodesFin {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o : Fin n) : List (Fin n) :=
  (List.finRange n).filter (isSuperSimpleBool D ι o)

/-- Definitional unfolding of `superSimpleNodesFin`. -/
lemma superSimpleNodesFin_def {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] (ι o : Fin n) :
    superSimpleNodesFin D ι o = (List.finRange n).filter (isSuperSimpleBool D ι o) := rfl

/-- Computable list of appendage nodes of `(D, ι, o)` on `Fin n`. -/
@[expose] def appendageNodesFin {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o : Fin n) : List (Fin n) :=
  (List.finRange n).filter (isAppendageBool D ι o)

/-- Definitional unfolding of `appendageNodesFin`. -/
lemma appendageNodesFin_def {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] (ι o : Fin n) :
    appendageNodesFin D ι o = (List.finRange n).filter (isAppendageBool D ι o) := rfl

/-- Computable downstream-ordered list of super-simple nodes of `(D, ι, o)` on `Fin n`. -/
@[expose] def orderedSuperSimpleNodesFin {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o : Fin n) : List (Fin n) :=
  match enumIOPathsFin D ι o with
  | [] => []
  | P :: _ => P.filter (isSuperSimpleBool D ι o)

/-- Soundness and completeness of `isSimpleBool` relative to `Dynamics.IsSimpleNode`. -/
theorem isSimpleBool_eq_true_iff {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o v : Fin n) : isSimpleBool D ι o v = true ↔ IsSimpleNode D ι o v := by
  simp only [isSimpleBool_def, List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    mem_enumIOPathsFin_iff, isSimpleNode_iff]

/-- Soundness and completeness of `isSuperSimpleBool` relative to `Dynamics.IsSuperSimpleNode`. -/
theorem isSuperSimpleBool_eq_true_iff {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o v : Fin n) : isSuperSimpleBool D ι o v = true ↔ IsSuperSimpleNode D ι o v := by
  simp only [isSuperSimpleBool_def, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    mem_enumIOPathsFin_iff, isSuperSimpleNode_iff, isSimpleNode_iff]
  refine ⟨fun ⟨hne, hall⟩ ↦ ?_, fun ⟨⟨P, hP, _⟩, hall⟩ ↦ ?_⟩
  · obtain ⟨P, hP⟩ := List.exists_mem_of_ne_nil _ hne
    have hIO := (mem_enumIOPathsFin_iff D ι o P).mp hP
    exact ⟨⟨P, hIO, hall P hIO⟩, hall⟩
  · exact ⟨List.ne_nil_of_mem ((mem_enumIOPathsFin_iff D ι o P).mpr hP), hall⟩

/-- Soundness and completeness of `isAppendageBool` relative to `Dynamics.IsAppendageNode`. -/
theorem isAppendageBool_eq_true_iff {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o v : Fin n) : isAppendageBool D ι o v = true ↔ IsAppendageNode D ι o v := by
  rw [isAppendageBool_def, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    isSimpleBool_eq_true_iff, isAppendageNode_iff]

/-- Membership characterizations for `simpleNodesFin`, `superSimpleNodesFin`, and
`appendageNodesFin`. -/
theorem mem_nodeClassifierLists_iff {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ι o v : Fin n) :
    (v ∈ simpleNodesFin D ι o ↔ IsSimpleNode D ι o v) ∧
    (v ∈ superSimpleNodesFin D ι o ↔ IsSuperSimpleNode D ι o v) ∧
    (v ∈ appendageNodesFin D ι o ↔ IsAppendageNode D ι o v) := by
  simp [simpleNodesFin, superSimpleNodesFin, appendageNodesFin, isSimpleBool_eq_true_iff,
    isSuperSimpleBool_eq_true_iff, isAppendageBool_eq_true_iff]

private lemma exists_append_of_filter_getElem {α : Type*} (p : α → Bool) :
    ∀ {P : List α} {i j : ℕ} (hi : i < (P.filter p).length) (hj : j < (P.filter p).length),
      i < j → ∃ L M R : List α, P = L ++ (P.filter p)[i] :: M ++ (P.filter p)[j] :: R
  | [], _, _, hi, _, _ => by simp at hi
  | x :: xs, i, j, hi, hj, hij => by
    by_cases hx : p x = true
    · have hi' : i < (x :: xs.filter p).length := by simpa [List.filter_cons_of_pos hx] using hi
      have hj' : j < (x :: xs.filter p).length := by simpa [List.filter_cons_of_pos hx] using hj
      rcases i with _ | i <;> rcases j with _ | j
      · omega
      · have hmem : (x :: xs.filter p)[j + 1]'(hj') ∈ xs.filter p :=
          List.getElem_mem (Nat.succ_lt_succ_iff.mp hj')
        obtain ⟨A, B, hAB⟩ := List.mem_iff_append.mp (List.mem_filter.mp hmem).1
        refine ⟨[], A, B, ?_⟩
        simp only [List.filter_cons_of_pos hx, List.nil_append, List.getElem_cons_zero,
          List.getElem_cons_succ]
        exact congrArg (x :: ·) hAB
      · omega
      · obtain ⟨L, M, R, hEq⟩ := exists_append_of_filter_getElem p
          (Nat.succ_lt_succ_iff.mp hi') (Nat.succ_lt_succ_iff.mp hj')
          (Nat.succ_lt_succ_iff.mp hij)
        refine ⟨x :: L, M, R, ?_⟩
        simp only [List.filter_cons_of_pos hx, List.getElem_cons_succ, List.cons_append]
        exact congrArg (x :: ·) hEq
    · have hi' : i < (xs.filter p).length := by simpa [List.filter_cons_of_neg hx] using hi
      have hj' : j < (xs.filter p).length := by simpa [List.filter_cons_of_neg hx] using hj
      obtain ⟨L, M, R, hEq⟩ := exists_append_of_filter_getElem p hi' hj' hij
      refine ⟨x :: L, M, R, ?_⟩
      simp only [List.filter_cons_of_neg hx, List.cons_append]
      exact congrArg (x :: ·) hEq

/-- `orderedSuperSimpleNodesFin` contains exactly the super-simple nodes in strict downstream
order (`ι` to `o`). -/
theorem orderedSuperSimpleNodesFin_spec {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    {ι o : Fin n} (hne : ι ≠ o) (hdown : IsDownstream D ι o) :
    (orderedSuperSimpleNodesFin D ι o).Nodup ∧
    (∀ v : Fin n, v ∈ orderedSuperSimpleNodesFin D ι o ↔ IsSuperSimpleNode D ι o v) ∧
    (∀ i j : ℕ, (hi : i < (orderedSuperSimpleNodesFin D ι o).length) →
      (hj : j < (orderedSuperSimpleNodesFin D ι o).length) → i < j →
      superSimplePrecedes D ι o
        ((orderedSuperSimpleNodesFin D ι o)[i]) ((orderedSuperSimpleNodesFin D ι o)[j])) := by
  obtain ⟨P₀, hP₀⟩ := exists_isIOPath_of_isDownstream hne hdown
  have hmem₀ : P₀ ∈ enumIOPathsFin D ι o := (mem_enumIOPathsFin_iff D ι o P₀).mpr hP₀
  rcases hEq : enumIOPathsFin D ι o with _ | ⟨P, _⟩
  · rw [hEq] at hmem₀; simp at hmem₀
  · have hP : IsIOPath D ι o P := (mem_enumIOPathsFin_iff D ι o P).mp (hEq ▸ List.mem_cons_self)
    have hL : orderedSuperSimpleNodesFin D ι o = P.filter (isSuperSimpleBool D ι o) := by
      simp [orderedSuperSimpleNodesFin, hEq]
    refine ⟨hL ▸ hP.1.1.nodup.filter _, fun v ↦ ?_, fun i j hi hj hij ↦ ?_⟩
    · rw [hL, List.mem_filter, isSuperSimpleBool_eq_true_iff]
      exact ⟨fun h ↦ h.2, fun hv ↦ ⟨hv.2 P hP, hv⟩⟩
    · have hi' : i < (P.filter (isSuperSimpleBool D ι o)).length := hL ▸ hi
      have hj' : j < (P.filter (isSuperSimpleBool D ι o)).length := hL ▸ hj
      have hss_i : IsSuperSimpleNode D ι o (P.filter (isSuperSimpleBool D ι o))[i] := by
        have hm := List.getElem_mem hi'; rw [List.mem_filter, isSuperSimpleBool_eq_true_iff] at hm
        exact hm.2
      have hss_j : IsSuperSimpleNode D ι o (P.filter (isSuperSimpleBool D ι o))[j] := by
        have hm := List.getElem_mem hj'; rw [List.mem_filter, isSuperSimpleBool_eq_true_iff] at hm
        exact hm.2
      obtain ⟨L, M, R, hSplit⟩ :=
        exists_append_of_filter_getElem (isSuperSimpleBool D ι o) hi' hj' hij
      have hIdx : ∀ {k : ℕ} (hk : k < (orderedSuperSimpleNodesFin D ι o).length)
          (hk' : k < (P.filter (isSuperSimpleBool D ι o)).length),
          (orderedSuperSimpleNodesFin D ι o)[k] = (P.filter (isSuperSimpleBool D ι o))[k] := by
        intro k hk hk'; simp only [hL]
      rw [hIdx hi hi', hIdx hj hj']
      exact superSimplePrecedes_iff.mpr ⟨hss_i, hss_j, P, hP, L, M, R, hSplit⟩

/-- Computable Boolean adjacency predicate for the 4-node WHAG network on `Fin 4`. -/
abbrev whagFourNodeAdj (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 3) || (u == 1 && v == 2) || (u == 2 && v == 1)

/-- Computable 4-node WHAG digraph `0 → 1 → 3`, `1 ↔ 2` with decidable adjacency. -/
abbrev whagFourNodeComputable : Digraph (Fin 4) where
  Adj u v := whagFourNodeAdj u v = true

/-- **Computable sanity theorem (`by decide`) on the 4-node WHAG digraph**: verifies core
reachability, unique path `[0, 1, 3]`, super-simple backbone `[0, 1, 3]`, and appendage `{2}`
computably and lifts them to the graph-theoretic predicates. -/
theorem whagFourNodeComputable_decide_sanity :
    isCoreSISOBool whagFourNodeComputable 0 3 = true ∧
    coreVerticesFin whagFourNodeComputable 0 3 = [0, 1, 2, 3] ∧
    enumIOPathsFin whagFourNodeComputable 0 3 = [[0, 1, 3]] ∧
    orderedSuperSimpleNodesFin whagFourNodeComputable 0 3 = [0, 1, 3] ∧
    simpleNodesFin whagFourNodeComputable 0 3 = [0, 1, 3] ∧
    appendageNodesFin whagFourNodeComputable 0 3 = [2] ∧
    IsCoreSISO whagFourNodeComputable 0 3 ∧
    (∀ P, IsIOPath whagFourNodeComputable 0 3 P ↔ P = [0, 1, 3]) ∧
    (∀ v : Fin 4, IsSuperSimpleNode whagFourNodeComputable 0 3 v ↔
      v ∈ ({0, 1, 3} : Finset (Fin 4))) ∧
    (∀ v : Fin 4, IsAppendageNode whagFourNodeComputable 0 3 v ↔
      v ∈ ({2} : Finset (Fin 4))) := by
  have hc1 : isCoreSISOBool whagFourNodeComputable 0 3 = true := by decide
  have hc2 : coreVerticesFin whagFourNodeComputable 0 3 = [0, 1, 2, 3] := by decide
  have hc3 : enumIOPathsFin whagFourNodeComputable 0 3 = [[0, 1, 3]] := by decide
  have hc4 : orderedSuperSimpleNodesFin whagFourNodeComputable 0 3 = [0, 1, 3] := by decide
  have hc5 : simpleNodesFin whagFourNodeComputable 0 3 = [0, 1, 3] := by decide
  have hc6 : appendageNodesFin whagFourNodeComputable 0 3 = [2] := by decide
  refine ⟨hc1, hc2, hc3, hc4, hc5, hc6, (isCoreSISOBool_eq_true_iff _ 0 3).mp hc1, ?_, ?_, ?_⟩
  · intro P; rw [← mem_enumIOPathsFin_iff, hc3, List.mem_singleton]
  · intro v
    rw [← (mem_nodeClassifierLists_iff whagFourNodeComputable 0 3 v).2.1,
      show superSimpleNodesFin whagFourNodeComputable 0 3 = [0, 1, 3] by decide]
    fin_cases v <;> decide
  · intro v; rw [← (mem_nodeClassifierLists_iff whagFourNodeComputable 0 3 v).2.2, hc6]
    fin_cases v <;> decide

/-- **Sanity theorem directly on `Dynamics.whagFourNodeDigraph`**: certifies core status, unique
`ιo`-simple path `[0, 1, 3]`, simple/super-simple nodes `{0, 1, 3}`, and appendage node `{2}`. -/
theorem whagFourNodeDigraph_classification_sanity :
    IsCoreSISO whagFourNodeDigraph 0 3 ∧
    (∀ P, IsIOPath whagFourNodeDigraph 0 3 P ↔ P = [0, 1, 3]) ∧
    (∀ v : Fin 4, IsSimpleNode whagFourNodeDigraph 0 3 v ↔
      v ∈ ({0, 1, 3} : Finset (Fin 4))) ∧
    (∀ v : Fin 4, IsSuperSimpleNode whagFourNodeDigraph 0 3 v ↔
      v ∈ ({0, 1, 3} : Finset (Fin 4))) ∧
    (∀ v : Fin 4, IsAppendageNode whagFourNodeDigraph 0 3 v ↔
      v ∈ ({2} : Finset (Fin 4))) := by
  classical
  have hWitness := whagFourNode_witness
  have hCore : IsCoreSISO whagFourNodeDigraph 0 3 := hWitness.1
  have hq : superSimpleOrderCount whagFourNodeDigraph 0 3 = 2 := hWitness.2.1
  obtain ⟨K₀, hK₀_set, _⟩ := hWitness.2.2.2.1
  have h2_app : IsAppendageNode whagFourNodeDigraph 0 3 2 :=
    K₀.vertexSet_subset (hK₀_set ▸ Set.mem_singleton (2 : Fin 4))
  have h0_ss : IsSuperSimpleNode whagFourNodeDigraph 0 3 0 :=
    isSuperSimpleNode_input (by decide) (hCore 3).1
  let S_ss : Finset (Fin 4) :=
    Finset.univ.filter fun v ↦ IsSuperSimpleNode whagFourNodeDigraph 0 3 v
  have hS_sub : S_ss ⊆ ({0, 1, 3} : Finset (Fin 4)) := fun v hv ↦ by
    have hv_ss := (Finset.mem_filter.mp hv).2
    fin_cases v <;> first | decide | exact absurd hv_ss.1 (isAppendageNode_iff.mp h2_app)
  have hCard3 : S_ss.card = 3 := by
    rw [superSimpleOrderCount_def, Nat.card_eq_fintype_card] at hq
    have hpos : 0 < Fintype.card {v : Fin 4 // IsSuperSimpleNode whagFourNodeDigraph 0 3 v} :=
      Fintype.card_pos_iff.mpr ⟨⟨0, h0_ss⟩⟩
    have hE : Fintype.card {v : Fin 4 // v ∈ S_ss} =
        Fintype.card {v : Fin 4 // IsSuperSimpleNode whagFourNodeDigraph 0 3 v} :=
      Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe]; change Fintype.card {v : Fin 4 // v ∈ S_ss} = 3; omega
  have hSS_iff : ∀ v : Fin 4, IsSuperSimpleNode whagFourNodeDigraph 0 3 v ↔
      v ∈ ({0, 1, 3} : Finset (Fin 4)) := fun v ↦ by
    rw [← Finset.eq_of_subset_of_card_le hS_sub (by rw [hCard3]; decide), Finset.mem_filter]
    exact ⟨fun hv ↦ ⟨Finset.mem_univ v, hv⟩, fun hv ↦ hv.2⟩
  have hSimp_iff : ∀ v : Fin 4, IsSimpleNode whagFourNodeDigraph 0 3 v ↔
      v ∈ ({0, 1, 3} : Finset (Fin 4)) := fun v ↦ ⟨fun hv ↦ by
    fin_cases v <;> first | decide | exact absurd hv (isAppendageNode_iff.mp h2_app),
    fun hv ↦ ((hSS_iff v).mpr hv).1⟩
  have hApp_iff : ∀ v : Fin 4, IsAppendageNode whagFourNodeDigraph 0 3 v ↔
      v ∈ ({2} : Finset (Fin 4)) := fun v ↦ by
    rw [isAppendageNode_iff, hSimp_iff]; fin_cases v <;> decide
  have hOnly : ∀ P, IsIOPath whagFourNodeDigraph 0 3 P → P = [0, 1, 3] := fun P hP ↦ by
    have h2n : (2 : Fin 4) ∉ P := fun h ↦ isAppendageNode_iff.mp h2_app ⟨P, hP, h⟩
    have h1P : (1 : Fin 4) ∈ P := ((hSS_iff 1).mpr (by decide)).2 P hP
    have hsub : P.toFinset ⊆ ({0, 1, 3} : Finset (Fin 4)) := fun v hv ↦ by
      fin_cases v <;> first | decide | exact absurd (List.mem_toFinset.mp hv) h2n
    have hlen : P.length ≤ 3 :=
      (List.toFinset_card_of_nodup hP.1.1.nodup ▸ Finset.card_le_card hsub).trans (by decide)
    rcases P with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | rest⟩⟩⟩
    · exact absurd rfl hP.1.1.ne_nil
    · exact absurd ((Option.some.inj hP.1.2.1).symm.trans (Option.some.inj hP.1.2.2)) (by decide)
    · obtain rfl : a = 0 := Option.some.inj hP.1.2.1
      obtain rfl : b = 3 := Option.some.inj (by simpa using hP.1.2.2); simp at h1P
    · obtain rfl : a = 0 := Option.some.inj hP.1.2.1
      obtain rfl : c = 3 := Option.some.inj (by simpa using hP.1.2.2)
      simp only [List.mem_cons] at h1P
      rcases h1P with h1 | h1 | h1
      · exact absurd h1 (by decide)
      · exact congrArg (fun x ↦ [0, x, 3]) h1.symm
      · exact absurd h1 (by decide)
    · simp at hlen; omega
  obtain ⟨P₀, hP₀⟩ := exists_isIOPath_of_isDownstream (by decide) (hCore 3).1
  exact ⟨hCore, fun P ↦ ⟨hOnly P, fun hEq ↦ hEq ▸ hOnly P₀ hP₀ ▸ hP₀⟩,
    hSimp_iff, hSS_iff, hApp_iff⟩

end ComputableFinAlgorithm

/-! ### Section 2: End-to-End SISO Classification Soundness, Factorization, and Irreducibility -/

section SISOClassificationAlgorithm

private lemma isMatrixCompatible_coreSubnetwork {V R : Type*} [Zero R] {G : Digraph V} {ι o : V}
    {J : Matrix V V R} (hComp : IsMatrixCompatible G J) :
    IsMatrixCompatible (coreSubnetworkSISO G ι o) (J.submatrix Subtype.val Subtype.val) :=
  fun u v huv hnadj ↦
    hComp u.1 v.1 (Subtype.val_injective.ne huv) fun hadj ↦ hnadj (coreSubnetworkSISO_adj.mpr hadj)

/-- Block factorization of `det(H(J))` up to sign `±1` into the product of no-cycle appendage
block determinants and super-simple structural block determinants. -/
abbrev MatrixBlockFactorization {W R : Type*} [CommRing R] [Fintype W] [DecidableEq W]
    (G : Digraph W) (J : Matrix W W R) (ι o : W)
    [Fintype {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K}]
    [∀ K : AppendageComponent G ι o, Fintype K.vertexSet]
    [∀ j : Fin (superSimpleOrderCount G ι o),
      Fintype (superSimpleStructuralVertexSet G ι o j)] : Prop :=
  ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    (sisoHomeostasisMatrix J ι o).det =
      ε * (∏ K : {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K},
        (appendageBlockMatrix J G ι o K.1).det) *
        (∏ j : Fin (superSimpleOrderCount G ι o),
          (structuralBlockMatrix G J ι o j).det)

/-- Formal block factorization of `det(H(formalJacobian G))` up to `±1` together with
irreducibility of every appendage block determinant and every super-simple structural block
determinant. -/
abbrev FormalIrreducibleBlockFactorization {W : Type*} [Fintype W] [DecidableEq W]
    (G : Digraph W) (ι o : W)
    [Fintype {K : AppendageComponent G ι o // SatisfiesNoCycleCondition G ι o K}]
    [∀ K : AppendageComponent G ι o, Fintype K.vertexSet]
    [∀ j : Fin (superSimpleOrderCount G ι o),
      Fintype (superSimpleStructuralVertexSet G ι o j)] : Prop :=
  MatrixBlockFactorization G (formalJacobian G) ι o ∧
    (∀ K : AppendageComponent G ι o,
      Irreducible (appendageBlockMatrix (formalJacobian G) G ι o K).det) ∧
    (∀ j : Fin (superSimpleOrderCount G ι o),
      Irreducible (structuralBlockMatrix G (formalJacobian G) ι o j).det)

/-- **End-to-End SISO Classification Soundness, Factorization, and Irreducibility**:
for any finite digraph `(G, ι, o)` with `ι ≠ o` and `IsDownstream G ι o`, let `Gc` be the core
subnetwork `coreSubnetworkSISO G ι o` with input `ιc` and output `oc`:
1. `(Gc, ιc, oc)` is a core SISO network with `1 ≤ superSimpleOrderCount Gc ιc oc`;
2. `det(H(formalJacobian Gc))` factors up to `±1` into the `s` no-cycle appendage block
   determinants and `q = superSimpleOrderCount Gc ιc oc` structural block
   determinants, and EVERY factor is `Irreducible`;
3. for every `G`-compatible matrix `J`, `det(H(J_c))` factors up to `±1` over the same blocks;
4. at any linearly stable SISO-admissible equilibrium `(X₀, I₀)` with
   `inputSensitivity F X₀ I₀ ι ≠ 0` and differentiable equilibrium branch `X`,
   `ExhibitsInfinitesimalHomeostasis (fun I ↦ X I o) I₀` holds iff SOME no-cycle appendage block
   or SOME super-simple structural block of `Gc` vanishes. -/
theorem thm_siso_algorithm_distinct {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (ι o : V) (hne : ι ≠ o) (hdown : IsDownstream G ι o)
    [Fintype (coreVertexSet G ι o)]
    [Fintype {K : AppendageComponent (coreSubnetworkSISO G ι o)
        ⟨ι, isDownstream_refl G ι, hdown⟩ ⟨o, hdown, isUpstream_refl G o⟩ //
      SatisfiesNoCycleCondition (coreSubnetworkSISO G ι o)
        ⟨ι, isDownstream_refl G ι, hdown⟩ ⟨o, hdown, isUpstream_refl G o⟩ K}]
    [∀ K : AppendageComponent (coreSubnetworkSISO G ι o)
        ⟨ι, isDownstream_refl G ι, hdown⟩ ⟨o, hdown, isUpstream_refl G o⟩,
      Fintype K.vertexSet]
    [∀ j : Fin (superSimpleOrderCount (coreSubnetworkSISO G ι o)
        ⟨ι, isDownstream_refl G ι, hdown⟩ ⟨o, hdown, isUpstream_refl G o⟩),
      Fintype (superSimpleStructuralVertexSet (coreSubnetworkSISO G ι o)
        ⟨ι, isDownstream_refl G ι, hdown⟩ ⟨o, hdown, isUpstream_refl G o⟩ j)] :
    let Gc := coreSubnetworkSISO G ι o
    let ιc : coreVertexSet G ι o := ⟨ι, isDownstream_refl G ι, hdown⟩
    let oc : coreVertexSet G ι o := ⟨o, hdown, isUpstream_refl G o⟩
    IsCoreSISO Gc ιc oc ∧ 1 ≤ superSimpleOrderCount Gc ιc oc ∧
    FormalIrreducibleBlockFactorization Gc ιc oc ∧
    (∀ {R : Type*} [CommRing R] (J : Matrix V V R), IsMatrixCompatible G J →
      let Jc := J.submatrix (Subtype.val : coreVertexSet G ι o → V) Subtype.val
      MatrixBlockFactorization Gc Jc ιc oc) ∧
    (∀ {F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V} {X₀ : EuclideanSpace ℝ V} {I₀ : ℝ}
       {X : ℝ → EuclideanSpace ℝ V},
      IsAdmissibleSISO G ι F X₀ I₀ → IsLinearlyStableMatrix (spatialJacobian F X₀ I₀) →
      X I₀ = X₀ → (∀ᶠ I in 𝓝 I₀, F (X I, I) = 0) → DifferentiableAt ℝ X I₀ →
      inputSensitivity F X₀ I₀ ι ≠ 0 →
      let Jc := (spatialJacobian F X₀ I₀).submatrix
        (Subtype.val : coreVertexSet G ι o → V) Subtype.val
      ExhibitsInfinitesimalHomeostasis (fun I ↦ X I o) I₀ ↔
        (∃ K : {K : AppendageComponent Gc ιc oc // SatisfiesNoCycleCondition Gc ιc oc K},
          (appendageBlockMatrix Jc Gc ιc oc K.1).det = 0) ∨
        (∃ j : Fin (superSimpleOrderCount Gc ιc oc),
          (structuralBlockMatrix Gc Jc ιc oc j).det = 0)) := by
  intro Gc ιc oc
  have hCore : IsCoreSISO Gc ιc oc := isCoreSISO_coreSubnetworkSISO hdown
  have hne_c : ιc ≠ oc := fun h ↦ hne (congrArg Subtype.val h)
  have hdown_c : IsDownstream Gc ιc oc := (hCore oc).1
  obtain ⟨_, hFormalFac, hIrrApp, hIrrSt⟩ :=
    whag_irreducible_factorization_formalHomeostasisMatrix hCore hne_c
  refine ⟨hCore, one_le_superSimpleOrderCount hne_c hdown_c, ⟨hFormalFac, hIrrApp, hIrrSt⟩,
    fun J hComp ↦ det_sisoHomeostasisMatrix_eq_pm_prod_blocks Gc _ ιc oc hne_c hdown_c
      (isMatrixCompatible_coreSubnetwork hComp), ?_⟩
  intro F X₀ I₀ X hAdm hStab hX₀ hFX hDiff hSens Jc
  rw [exhibitsInfinitesimalHomeostasis_iff_core_det_siso hAdm hStab hX₀ hFX hDiff hSens hdown]
  obtain ⟨ε, hε, hProd⟩ := det_sisoHomeostasisMatrix_eq_pm_prod_blocks Gc Jc ιc oc hne_c hdown_c
    (isMatrixCompatible_coreSubnetwork ((isAdmissibleSISO_iff G ι F X₀ I₀).mp hAdm).2.2.1)
  have hε0 : (ε : ℝ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  change (sisoHomeostasisMatrix Jc ιc oc).det = 0 ↔ _
  rw [hProd, mul_eq_zero, mul_eq_zero, or_iff_right hε0, Finset.prod_eq_zero_iff,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]

private lemma irreducible_regulatorySCC_det {V : Type*} [DecidableEq V]
    (G : Digraph V) (ι : V) (C : Digraph.SCC (regulatorySubnetwork G ι))
    [Fintype C.carrier] :
    Irreducible (((formalJacobian G).submatrix
      (fun x : C.carrier ↦ (x : {v : V // v ≠ ι}).1)
      (fun x : C.carrier ↦ (x : {v : V // v ≠ ι}).1)).det) := by
  classical
  let S : Set V := {v : V | ∃ hv : v ≠ ι, (⟨v, hv⟩ : {w : V // w ≠ ι}) ∈ C.carrier}
  let e : C.carrier ≃ S :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hFin : Finite S := Finite.of_equiv C.carrier e
  let _ : Fintype S := Fintype.ofFinite S
  have hNonempty : Nonempty S := let ⟨x, hx⟩ := C.carrier_nonempty; ⟨⟨x.1, x.2, hx⟩⟩
  have hSC : (G.induce S).IsStronglyConnected := fun a b ↦ by
    have hmap : ∀ {x y : C.carrier},
        ReflTransGen ((regulatorySubnetwork G ι).induce C.carrier).Adj x y →
        ReflTransGen (G.induce S).Adj (e x) (e y) := fun hxy ↦ by
      induction hxy with
      | refl => exact .refl
      | tail _ hadj ih =>
        exact ih.tail (Digraph.induce_adj.mpr (regulatorySubnetwork_adj.mp
          (Digraph.induce_adj.mp hadj)))
    simpa [e] using hmap (Digraph.isStronglyConnected_induce_scc C (e.symm a) (e.symm b))
  have hIrr := irreducible_det_formalJacobian_induce_of_stronglyConnected G hSC
  have hDet :
      (((formalJacobian G).submatrix (fun x : C.carrier ↦ (x : {v : V // v ≠ ι}).1)
        (fun x : C.carrier ↦ (x : {v : V // v ≠ ι}).1)).det) =
      (((formalJacobian G).submatrix (Subtype.val : S → V) Subtype.val).det) := by
    rw [← Matrix.det_submatrix_equiv_self e.symm]; congr 1
  exact hDet ▸ hIrr

/-- **Unified SISO Classification Theorem**:
covers BOTH distinct input/output (`ι ≠ o`, via `thm_siso_algorithm_distinct`) and input = output
(`ι = o`, via `thm_appendage_net_repaired` and regulatory SCC irreducibility). -/
theorem thm_siso_algorithm_unified {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (ι o : V) (hdown : IsDownstream G ι o) :
    let Gc := coreSubnetworkSISO G ι o
    let ιc : coreVertexSet G ι o := ⟨ι, isDownstream_refl G ι, hdown⟩
    let oc : coreVertexSet G ι o := ⟨o, hdown, isUpstream_refl G o⟩
    (ι ≠ o → ∀ [Fintype (coreVertexSet G ι o)]
       [Fintype {K : AppendageComponent Gc ιc oc // SatisfiesNoCycleCondition Gc ιc oc K}]
       [∀ K : AppendageComponent Gc ιc oc, Fintype K.vertexSet]
       [∀ j : Fin (superSimpleOrderCount Gc ιc oc),
         Fintype (superSimpleStructuralVertexSet Gc ιc oc j)],
      FormalIrreducibleBlockFactorization Gc ιc oc ∧
      (∀ {F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V} {X₀ : EuclideanSpace ℝ V} {I₀ : ℝ}
         {X : ℝ → EuclideanSpace ℝ V},
        IsAdmissibleSISO G ι F X₀ I₀ → IsLinearlyStableMatrix (spatialJacobian F X₀ I₀) →
        X I₀ = X₀ → (∀ᶠ I in 𝓝 I₀, F (X I, I) = 0) → DifferentiableAt ℝ X I₀ →
        inputSensitivity F X₀ I₀ ι ≠ 0 →
        let Jc := (spatialJacobian F X₀ I₀).submatrix
          (Subtype.val : coreVertexSet G ι o → V) Subtype.val
        ExhibitsInfinitesimalHomeostasis (fun I ↦ X I o) I₀ ↔
          (∃ K : {K : AppendageComponent Gc ιc oc // SatisfiesNoCycleCondition Gc ιc oc K},
            (appendageBlockMatrix Jc Gc ιc oc K.1).det = 0) ∨
          (∃ j : Fin (superSimpleOrderCount Gc ιc oc),
            (structuralBlockMatrix Gc Jc ιc oc j).det = 0))) ∧
    (ι = o → ∀ [Fintype (coreVertexSet G ι o)]
       [Fintype (Digraph.SCC (regulatorySubnetwork G ι))]
       [∀ C : Digraph.SCC (regulatorySubnetwork G ι), Fintype C.carrier]
       [Fintype (Digraph.SCC (regulatorySubnetwork Gc ιc))]
       [∀ C : Digraph.SCC (regulatorySubnetwork Gc ιc), Fintype C.carrier],
      superSimpleOrderCount G ι ι = 0 ∧
      (∀ {R : Type*} [CommRing R] (J : Matrix V V R), IsMatrixCompatible G J →
        (sisoHomeostasisMatrix J ι ι).det =
          ∏ C : Digraph.SCC (regulatorySubnetwork G ι),
            (J.submatrix (fun x : C.carrier ↦ (x : {v // v ≠ ι}).1)
              (fun x : C.carrier ↦ (x : {v // v ≠ ι}).1)).det) ∧
      (∀ C : Digraph.SCC (regulatorySubnetwork G ι),
        Irreducible (((formalJacobian G).submatrix (fun x : C.carrier ↦ (x : {v // v ≠ ι}).1)
          (fun x : C.carrier ↦ (x : {v // v ≠ ι}).1)).det)) ∧
      (∀ C : Digraph.SCC (regulatorySubnetwork Gc ιc),
        Irreducible (((formalJacobian Gc).submatrix (fun x : C.carrier ↦ (x : {v // v ≠ ιc}).1)
          (fun x : C.carrier ↦ (x : {v // v ≠ ιc}).1)).det)) ∧
      (∀ {F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V} {X₀ : EuclideanSpace ℝ V} {I₀ : ℝ}
         {X : ℝ → EuclideanSpace ℝ V},
        IsAdmissibleSISO G ι F X₀ I₀ → IsLinearlyStableMatrix (spatialJacobian F X₀ I₀) →
        X I₀ = X₀ → (∀ᶠ I in 𝓝 I₀, F (X I, I) = 0) → DifferentiableAt ℝ X I₀ →
        inputSensitivity F X₀ I₀ ι ≠ 0 →
        (ExhibitsInfinitesimalHomeostasis (fun I ↦ X I o) I₀ ↔
          ∃ C : Digraph.SCC (regulatorySubnetwork Gc ιc),
            ((spatialJacobian F X₀ I₀).submatrix
              (fun x : C.carrier ↦ (x : {v : coreVertexSet G ι o // v ≠ ιc}).1.1)
              (fun x : C.carrier ↦ (x : {v : coreVertexSet G ι o // v ≠ ιc}).1.1)).det = 0))) := by
  intro Gc ιc oc
  refine ⟨fun hne _ _ _ _ ↦ ?_, fun heq _ _ _ _ _ ↦ ?_⟩
  · obtain ⟨_, _, hFormal, _, h4⟩ := thm_siso_algorithm_distinct.{_, 0} G ι o hne hdown
    exact ⟨hFormal, h4⟩
  · subst heq
    obtain ⟨_, hProd, _, hEqv, _⟩ := thm_appendage_net_repaired G ι
    exact ⟨superSimpleOrderCount_input_eq_output_eq_zero G ι, hProd,
      fun C ↦ irreducible_regulatorySCC_det G ι C,
      fun C ↦ irreducible_regulatorySCC_det Gc ιc C, @hEqv⟩

end SISOClassificationAlgorithm

/-! ### Section 3: Section 2.3 and Remark `\label{rem:multi-input}` Reductions -/

section MultiInputReductions

/-- If `v` is downstream from some designated input `ι m` in `G`, then `some v` is downstream
from `none` in `augmentedDigraph G ι`. -/
theorem isDownstream_augmentedDigraph_of_mem {V InIdx : Type*}
    {G : Digraph V} {ι : InIdx → V} (m : InIdx) {v : V} (h : IsDownstream G (ι m) v) :
    IsDownstream (augmentedDigraph G ι) none (some v) :=
  (isDownstream_of_adj ((augmentedDigraph_adj_none_some G ι (ι m)).mpr ⟨m, rfl⟩)).trans
    (h.lift some fun _ _ hadj ↦ (augmentedDigraph_adj_some_some G ι _ _).mpr hadj)

/-- Nonemptiness of `misoCoreVertexSet G ι S o` yields `IsDownstream` from `none` to `some o` in
the `S`-specialized augmented digraph. -/
theorem isDownstream_misoAug_of_nonempty {V InIdx : Type*}
    {G : Digraph V} {ι : InIdx → V} {S : Set InIdx} {o : V}
    (h : (misoCoreVertexSet G ι S o).Nonempty) :
    IsDownstream (augmentedDigraph G (fun m : S ↦ ι m.1)) none (some o) :=
  let ⟨_, ⟨m, hm, hmv⟩, hvo⟩ := h
  isDownstream_augmentedDigraph_of_mem ⟨m, hm⟩ (hmv.trans hvo)

private lemma isDownstream_augmentedDigraph_some_mp {V InIdx : Type*}
    {G : Digraph V} {ι : InIdx → V} {u : V} {y : Option V}
    (h : IsDownstream (augmentedDigraph G ι) (some u) y) :
    ∃ v : V, y = some v ∧ IsDownstream G u v := by
  have haux : ∀ {x y : Option V}, ReflTransGen (augmentedDigraph G ι).Adj x y →
      ∀ u : V, x = some u → ∃ v : V, y = some v ∧ IsDownstream G u v := by
    intro x y hxy; induction hxy with
    | refl => intro u hu; exact ⟨u, hu, isDownstream_refl G u⟩
    | @tail b c _ hbc ih =>
      intro u hu; obtain ⟨w, rfl, huw⟩ := ih u hu
      rcases c with _ | v
      · exact False.elim ((augmentedDigraph_adj_some_none G ι w).mp hbc)
      · exact ⟨v, rfl, huw.trans (isDownstream_of_adj
          ((augmentedDigraph_adj_some_some G ι w v).mp hbc))⟩
  exact haux (isDownstream_iff.mp h) u rfl

private lemma isDownstream_augmentedDigraph_none_mp {V InIdx : Type*}
    {G : Digraph V} {ι : InIdx → V} {v : V}
    (h : IsDownstream (augmentedDigraph G ι) none (some v)) :
    ∃ m : InIdx, IsDownstream G (ι m) v := by
  have haux : ∀ {x y : Option V}, ReflTransGen (augmentedDigraph G ι).Adj x y →
      x = none → y = none ∨ ∃ v : V, y = some v ∧ ∃ m : InIdx, IsDownstream G (ι m) v := by
    intro x y hxy; induction hxy with
    | refl => intro hx; exact .inl hx
    | @tail b c _ hbc ih =>
      intro hx; rcases ih hx with rfl | ⟨w, rfl, m, hmw⟩
      · rcases c with _ | w
        · exact .inl rfl
        · obtain ⟨m, rfl⟩ := (augmentedDigraph_adj_none_some G ι w).mp hbc
          exact .inr ⟨ι m, rfl, m, isDownstream_refl G (ι m)⟩
      · rcases c with _ | z
        · exact False.elim ((augmentedDigraph_adj_some_none G ι w).mp hbc)
        · exact .inr ⟨z, rfl, m, hmw.trans (isDownstream_of_adj
            ((augmentedDigraph_adj_some_some G ι w z).mp hbc))⟩
  rcases haux (isDownstream_iff.mp h) rfl with h0 | ⟨_, hw, m, hm⟩
  · cases h0
  · obtain rfl := Option.some.inj hw; exact ⟨m, hm⟩

private lemma differentiableAt_augState_comp {V : Type*} [Finite V]
    {X : ℝ → EuclideanSpace ℝ V} {I₀ : ℝ} (hDiff : DifferentiableAt ℝ X I₀) :
    DifferentiableAt ℝ (fun I ↦ augState I (X I)) I₀ := by
  let _ : Fintype V := Fintype.ofFinite V
  let L : ℝ × EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ (Option V) :=
    ({ toFun := fun p ↦ augState p.1 p.2
       map_add' := fun p q ↦ by ext r; cases r <;> rfl
       map_smul' := fun c p ↦ by ext r; cases r <;> rfl } :
      ℝ × EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ (Option V)).toContinuousLinearMap
  exact L.differentiableAt.comp I₀ (differentiableAt_id.prodMk hDiff)

/-- **Section 2.3 & Remark `\label{rem:multi-input}` Reduction of Multi-Input-Node SISO Networks
to the Single-Input-Node Classification Algorithm**:
reduces `(G, ι : InIdx → V, o)` via `G^◇ := augmentedDigraph G ι` (`none ≠ some o`) to
`thm_siso_algorithm_distinct` on `coreSubnetworkSISO (augmentedDigraph G ι) none (some o)`. -/
theorem thm_multiInputNode_algorithm_reduction {V InIdx : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (o : V) (hdown : ∃ m : InIdx, IsDownstream G (ι m) o) :
    let Gaug := augmentedDigraph G ι
    let hDownAug : IsDownstream Gaug none (some o) :=
      isDownstream_augmentedDigraph_of_mem hdown.choose hdown.choose_spec
    let Gc := coreSubnetworkSISO Gaug none (some o)
    let ιc : coreVertexSet Gaug none (some o) := ⟨none, isDownstream_refl Gaug none, hDownAug⟩
    let oc : coreVertexSet Gaug none (some o) := ⟨some o, hDownAug, isUpstream_refl Gaug (some o)⟩
    ∃ (_ : Fintype (coreVertexSet Gaug none (some o)))
      (_ : Fintype {K : AppendageComponent Gc ιc oc // SatisfiesNoCycleCondition Gc ιc oc K})
      (_ : ∀ K : AppendageComponent Gc ιc oc, Fintype K.vertexSet)
      (_ : ∀ j : Fin (superSimpleOrderCount Gc ιc oc),
        Fintype (superSimpleStructuralVertexSet Gc ιc oc j)),
    (none : Option V) ≠ some o ∧ IsDownstream Gaug none (some o) ∧ IsCoreSISO Gc ιc oc ∧
    1 ≤ superSimpleOrderCount Gc ιc oc ∧
    FormalIrreducibleBlockFactorization Gc ιc oc ∧
    (∀ {F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V} {X₀ : EuclideanSpace ℝ V} {I₀ : ℝ},
      IsAdmissibleMultiInputSISO G ι F X₀ I₀ →
      IsLinearlyStableMatrix (spatialJacobian F X₀ I₀) →
      let Faug := augmentedField F
      let X₀_aug := augState I₀ X₀
      let Jaug := spatialJacobian Faug X₀_aug I₀
      let Jaug_c := Jaug.submatrix (Subtype.val : coreVertexSet Gaug none (some o) → Option V)
        Subtype.val
      IsAdmissibleSISO Gaug none Faug X₀_aug I₀ ∧
      IsLinearlyStableMatrix Jaug ∧
      inputSensitivity Faug X₀_aug I₀ none = 1 ∧
      (sisoHomeostasisMatrix Jaug none (some o)).det =
        - (generalizedHomeostasisMatrix (spatialJacobian F X₀ I₀)
            (inputSensitivity F X₀ I₀) o).det ∧
      (∃ X : ℝ → EuclideanSpace ℝ V, X I₀ = X₀ ∧ (∀ᶠ I in 𝓝 I₀, F (X I, I) = 0) ∧
        DifferentiableAt ℝ X I₀) ∧
      (∀ X : ℝ → EuclideanSpace ℝ V, X I₀ = X₀ → (∀ᶠ I in 𝓝 I₀, F (X I, I) = 0) →
        DifferentiableAt ℝ X I₀ →
        (ExhibitsInfinitesimalHomeostasis (fun I ↦ X I o) I₀ ↔
          (∃ K : {K : AppendageComponent Gc ιc oc // SatisfiesNoCycleCondition Gc ιc oc K},
            (appendageBlockMatrix Jaug_c Gc ιc oc K.1).det = 0) ∨
          (∃ j : Fin (superSimpleOrderCount Gc ιc oc),
            (structuralBlockMatrix Gc Jaug_c ιc oc j).det = 0)))) := by
  intro Gaug hDownAug Gc ιc oc
  let instCore : Fintype (coreVertexSet Gaug none (some o)) := Fintype.ofFinite _
  let instSat : Fintype {K : AppendageComponent Gc ιc oc // SatisfiesNoCycleCondition Gc ιc oc K} :=
    Fintype.ofFinite _
  let instK : ∀ K : AppendageComponent Gc ιc oc, Fintype K.vertexSet := fun _ ↦ Fintype.ofFinite _
  let instS : ∀ j : Fin (superSimpleOrderCount Gc ιc oc),
      Fintype (superSimpleStructuralVertexSet Gc ιc oc j) := fun _ ↦ Fintype.ofFinite _
  obtain ⟨hCore, hq, hFormal, _, hDyn⟩ :=
    @thm_siso_algorithm_distinct.{_, 0} (Option V) _ _ Gaug none (some o)
      (augmentedDigraph_input_ne_output o) hDownAug instCore instSat instK instS
  refine ⟨instCore, instSat, instK, instS, augmentedDigraph_input_ne_output o, hDownAug, hCore, hq,
    hFormal, ?_⟩
  intro F X₀ I₀ hAdm hStab Faug X₀_aug Jaug Jaug_c
  obtain ⟨_, hAdmAug, hStabIff, _, hSens1, hDetEq, _⟩ := thm_genH_augmented_siso_equivalence o hAdm
  have hStabAug : IsLinearlyStableMatrix Jaug := hStabIff.mpr hStab
  obtain ⟨X, hX₀, hFX, ⟨_, hStrict⟩, _⟩ := exists_equilibrium_and_cramer_multiInputSISO o hAdm hStab
  refine ⟨hAdmAug, hStabAug, hSens1, hDetEq, ⟨X, hX₀, hFX, hStrict.differentiableAt⟩, ?_⟩
  intro X' hX'₀ hFX' hDiff'
  let Xaug : ℝ → EuclideanSpace ℝ (Option V) := fun I ↦ augState I (X' I)
  have hXaug₀ : Xaug I₀ = X₀_aug := congrArg (augState I₀) hX'₀
  have hFXaug : ∀ᶠ I in 𝓝 I₀, Faug (Xaug I, I) = 0 :=
    hFX'.mono fun I hI ↦ (augmentedField_eq_zero_iff F I (X' I) I).mpr ⟨rfl, hI⟩
  have hDiffAug : DifferentiableAt ℝ Xaug I₀ := differentiableAt_augState_comp hDiff'
  have hSensNe : inputSensitivity Faug X₀_aug I₀ none ≠ 0 := by rw [hSens1]; exact one_ne_zero
  have hOutEq : (fun I ↦ Xaug I (some o)) = fun I ↦ X' I o :=
    funext fun I ↦ augState_apply_some I (X' I) o
  rw [← hOutEq]; exact hDyn hAdmAug hStabAug hXaug₀ hFXaug hDiffAug hSensNe

/-- Formal entry map transporting `FormalEntryVar` of the `M`-specialized augmented core network
to `MvPolynomial (FormalMISOEntryVar G ι S) ℤ`. -/
@[expose] noncomputable def misoAugCoreEntryVal {V InIdx ParamIdx : Type*} [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V) (M : ParamIdx) :
    FormalEntryVar (coreSubnetworkSISO (augmentedDigraph G (fun m : S M ↦ ι m.1))
      none (some o)) → MvPolynomial (FormalMISOEntryVar G ι S) ℤ
  | ⟨(⟨some i, _⟩, ⟨some j, _⟩), _⟩ => formalMISOJacobian G ι S i j
  | ⟨(⟨some i, _⟩, ⟨none, _⟩), _⟩ => formalMISOInputSensitivity G ι S M i
  | ⟨(⟨none, _⟩, _), _⟩ => 0

/-- Definitional unfolding of `misoAugCoreEntryVal`. -/
lemma misoAugCoreEntryVal_def {V InIdx ParamIdx : Type*} [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V) (M : ParamIdx) :
    misoAugCoreEntryVal G ι S o M = fun e ↦ match e with
      | ⟨(⟨some i, _⟩, ⟨some j, _⟩), _⟩ => formalMISOJacobian G ι S i j
      | ⟨(⟨some i, _⟩, ⟨none, _⟩), _⟩ => formalMISOInputSensitivity G ι S M i
      | ⟨(⟨none, _⟩, _), _⟩ => 0 := rfl

/-- Evaluation of `misoAugCoreEntryVal` on original-node spatial pairs `(some i, some j)`. -/
@[simp, grind =] theorem misoAugCoreEntryVal_some_some {V InIdx ParamIdx : Type*} [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V) (M : ParamIdx)
    {i j : V} (hi : some i ∈ coreVertexSet (augmentedDigraph G (fun m : S M ↦ ι m.1)) none (some o))
    (hj : some j ∈ coreVertexSet (augmentedDigraph G (fun m : S M ↦ ι m.1)) none (some o))
    (h : (⟨some i, hi⟩ : coreVertexSet _ none (some o)) = ⟨some j, hj⟩ ∨
      (coreSubnetworkSISO (augmentedDigraph G (fun m : S M ↦ ι m.1)) none (some o)).Adj
        ⟨some j, hj⟩ ⟨some i, hi⟩) :
    misoAugCoreEntryVal G ι S o M ⟨(⟨some i, hi⟩, ⟨some j, hj⟩), h⟩ =
      formalMISOJacobian G ι S i j := rfl

/-- Evaluation of `misoAugCoreEntryVal` on input-sensitivity arcs `(some i, none)`. -/
@[simp, grind =] theorem misoAugCoreEntryVal_some_none {V InIdx ParamIdx : Type*} [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V) (M : ParamIdx)
    {i : V} (hi : some i ∈ coreVertexSet (augmentedDigraph G (fun m : S M ↦ ι m.1)) none (some o))
    (h0 : none ∈ coreVertexSet (augmentedDigraph G (fun m : S M ↦ ι m.1)) none (some o))
    (h : (⟨some i, hi⟩ : coreVertexSet _ none (some o)) = ⟨none, h0⟩ ∨
      (coreSubnetworkSISO (augmentedDigraph G (fun m : S M ↦ ι m.1)) none (some o)).Adj
        ⟨none, h0⟩ ⟨some i, hi⟩) :
    misoAugCoreEntryVal G ι S o M ⟨(⟨some i, hi⟩, ⟨none, h0⟩), h⟩ =
      formalMISOInputSensitivity G ι S M i := rfl

/-- Canonical ring homomorphism embedding polynomials on the `M`-specialized augmented core network
into `MvPolynomial (FormalMISOEntryVar G ι S) ℤ`. -/
@[expose] noncomputable def misoAugCorePolyHom {V InIdx ParamIdx : Type*} [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V) (M : ParamIdx) :
    MvPolynomial (FormalEntryVar (coreSubnetworkSISO
      (augmentedDigraph G (fun m : S M ↦ ι m.1)) none (some o))) ℤ →+*
      MvPolynomial (FormalMISOEntryVar G ι S) ℤ :=
  (MvPolynomial.aeval (misoAugCoreEntryVal G ι S o M)).toRingHom

/-- Definitional unfolding of `misoAugCorePolyHom`. -/
lemma misoAugCorePolyHom_def {V InIdx ParamIdx : Type*} [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V) (M : ParamIdx) :
    misoAugCorePolyHom G ι S o M = (MvPolynomial.aeval (misoAugCoreEntryVal G ι S o M)).toRingHom :=
  rfl

private lemma misoCore_mem_augCore_iff {V InIdx : Type*} {G : Digraph V} {ι : InIdx → V}
    {S : Set InIdx} {o v : V} :
    some v ∈ coreVertexSet (augmentedDigraph G (fun m : S ↦ ι m.1)) none (some o) ↔
      v ∈ misoCoreVertexSet G ι S o := by
  refine ⟨fun ⟨hd, hu⟩ ↦ ?_, fun ⟨⟨m, hm, hmv⟩, hvo⟩ ↦ ?_⟩
  · obtain ⟨⟨m, hm⟩, hmv⟩ := isDownstream_augmentedDigraph_none_mp hd
    obtain ⟨w, hw, hvw⟩ := isDownstream_augmentedDigraph_some_mp hu
    obtain rfl := Option.some.inj hw; exact ⟨⟨m, hm, hmv⟩, hvw⟩
  · exact ⟨isDownstream_augmentedDigraph_of_mem ⟨m, hm⟩ hmv,
      hvo.lift some fun _ _ hadj ↦ (augmentedDigraph_adj_some_some _ _ _ _).mpr hadj⟩

private lemma misoAugCorePolyHom_det_eq_neg_misoVectorDet {V InIdx ParamIdx : Type*}
    [Fintype V] [DecidableEq V] (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx)
    (o : V) (M : ParamIdx) (hM : (specializedCoreVertexSet G ι S o M).Nonempty)
    [Fintype (coreVertexSet (augmentedDigraph G (fun m : S M ↦ ι m.1)) none (some o))] :
    let Gaug := augmentedDigraph G (fun m : S M ↦ ι m.1)
    let hDown : IsDownstream Gaug none (some o) := isDownstream_misoAug_of_nonempty hM
    let ιc : coreVertexSet Gaug none (some o) := ⟨none, isDownstream_refl Gaug none, hDown⟩
    let oc : coreVertexSet Gaug none (some o) := ⟨some o, hDown, isUpstream_refl Gaug (some o)⟩
    misoAugCorePolyHom G ι S o M
        (sisoHomeostasisMatrix (formalJacobian (coreSubnetworkSISO Gaug none (some o))) ιc oc).det =
      - misoVectorDet G ι S o M := by
  intro Gaug hDown ιc oc
  let Gc := coreSubnetworkSISO Gaug none (some o)
  let Vc := misoCoreVertexSet G ι (S M) o
  let _ : Fintype Vc := Fintype.ofFinite Vc
  let Jc : Matrix Vc Vc (MvPolynomial (FormalMISOEntryVar G ι S) ℤ) :=
    (formalMISOJacobian G ι S).submatrix Subtype.val Subtype.val
  let bc : Vc → MvPolynomial (FormalMISOEntryVar G ι S) ℤ :=
    formalMISOInputSensitivity G ι S M ∘ Subtype.val
  let oc' : Vc := ⟨o, mem_misoCoreVertexSet_output_of_nonempty hM⟩
  let eAugC : Option Vc ≃ coreVertexSet Gaug none (some o) :=
    { toFun := fun r ↦ match r with
        | none => ιc | some v => ⟨some v.1, misoCore_mem_augCore_iff.mpr v.2⟩
      invFun := fun w ↦ match w with
        | ⟨none, _⟩ => none | ⟨some v, hw⟩ => some ⟨v, misoCore_mem_augCore_iff.mp hw⟩
      left_inv := fun w ↦ by rcases w with _ | ⟨v, hv⟩ <;> rfl
      right_inv := fun w ↦ by rcases w with ⟨_ | v, hw⟩ <;> rfl }
  let φ := misoAugCorePolyHom G ι S o M
  have hMap :
      (φ.mapMatrix (sisoHomeostasisMatrix (formalJacobian Gc) ιc oc)) =
        sisoHomeostasisMatrix
          ((augmentedJacobian Jc (0 : MvPolynomial (FormalMISOEntryVar G ι S) ℤ) bc).submatrix
            eAugC.symm eAugC.symm) ιc oc := by
    refine Matrix.ext fun ⟨⟨r, hr⟩, hrne⟩ ⟨⟨c, hc⟩, hcne⟩ ↦ ?_
    rcases r with _ | i; · exact False.elim (hrne rfl)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sisoHomeostasisMatrix_apply,
      Matrix.submatrix_apply, φ, misoAugCorePolyHom_def]
    generalize hsw : Equiv.swap ιc oc ⟨c, hc⟩ = col
    rcases col with ⟨_ | j, hj⟩
    · have hsw1 : eAugC.symm ⟨none, hj⟩ = none := rfl
      have hr1 : eAugC.symm ⟨some i, hr⟩ = some ⟨i, misoCore_mem_augCore_iff.mp hr⟩ := rfl
      rw [hsw1, hr1, augmentedJacobian_apply_some_none]
      by_cases hi : i ∈ ι '' S M
      · obtain ⟨m, hm, rfl⟩ := hi
        have hadj : Gc.Adj ⟨none, hj⟩ ⟨some (ι m), hr⟩ :=
          coreSubnetworkSISO_adj.mpr ((augmentedDigraph_adj_none_some _ _ _).mpr ⟨⟨m, hm⟩, rfl⟩)
        rw [formalJacobian_apply_pos Gc (.inr hadj)]
        change MvPolynomial.aeval (misoAugCoreEntryVal G ι S o M) _ = _
        rw [MvPolynomial.aeval_X, misoAugCoreEntryVal_some_none]; simp [bc]
      · have hnot : ¬ (⟨some i, hr⟩ = (⟨none, hj⟩ : coreVertexSet Gaug none (some o)) ∨
            Gc.Adj ⟨none, hj⟩ ⟨some i, hr⟩) := by
          rintro (h | h)
          · cases h
          · obtain ⟨m, rfl⟩ := (augmentedDigraph_adj_none_some _ _ i).mp
              (coreSubnetworkSISO_adj.mp h)
            exact hi ⟨m.1, m.2, rfl⟩
        rw [formalJacobian_apply_neg Gc hnot, map_zero]
        exact (formalMISOInputSensitivity_apply_neg G ι S M hi).symm
    · have hsw1 : eAugC.symm ⟨some j, hj⟩ = some ⟨j, misoCore_mem_augCore_iff.mp hj⟩ := rfl
      have hr1 : eAugC.symm ⟨some i, hr⟩ = some ⟨i, misoCore_mem_augCore_iff.mp hr⟩ := rfl
      rw [hsw1, hr1, augmentedJacobian_apply_some_some]
      by_cases hij : i = j ∨ G.Adj j i
      · have hadj : (⟨some i, hr⟩ : coreVertexSet Gaug none (some o)) = ⟨some j, hj⟩ ∨
            Gc.Adj ⟨some j, hj⟩ ⟨some i, hr⟩ := hij.imp (Subtype.ext ∘ congrArg some)
          (fun h ↦ coreSubnetworkSISO_adj.mpr ((augmentedDigraph_adj_some_some _ _ _ _).mpr h))
        rw [formalJacobian_apply_pos Gc hadj]
        change MvPolynomial.aeval (misoAugCoreEntryVal G ι S o M) _ = _
        rw [MvPolynomial.aeval_X, misoAugCoreEntryVal_some_some]; simp [Jc]
      · have hnot : ¬ (⟨some i, hr⟩ = (⟨some j, hj⟩ : coreVertexSet Gaug none (some o)) ∨
            Gc.Adj ⟨some j, hj⟩ ⟨some i, hr⟩) := by
          rintro (h | h)
          · exact hij (.inl (Option.some.inj (congrArg Subtype.val h)))
          · exact hij (.inr ((augmentedDigraph_adj_some_some _ _ _ _).mp
              (coreSubnetworkSISO_adj.mp h)))
        rw [formalJacobian_apply_neg Gc hnot, map_zero]
        exact (formalMISOJacobian_apply_neg G ι S hij).symm
  rw [show φ (sisoHomeostasisMatrix (formalJacobian Gc) ιc oc).det =
      (φ.mapMatrix (sisoHomeostasisMatrix (formalJacobian Gc) ιc oc)).det from
      RingHom.map_det φ _, hMap]
  let eSub : {w : coreVertexSet Gaug none (some o) // w ≠ ιc} ≃ {w : Option Vc // w ≠ none} :=
    Equiv.subtypeEquiv eAugC.symm fun w ↦
      ⟨fun h heq ↦ h (eAugC.symm.injective (heq.trans rfl)), fun h heq ↦ h (heq ▸ rfl)⟩
  have hDet1 :
      (sisoHomeostasisMatrix
        ((augmentedJacobian Jc (0 : MvPolynomial (FormalMISOEntryVar G ι S) ℤ) bc).submatrix
          eAugC.symm eAugC.symm) ιc oc).det =
      (sisoHomeostasisMatrix
        (augmentedJacobian Jc (0 : MvPolynomial (FormalMISOEntryVar G ι S) ℤ) bc)
        none (some oc')).det := by
    rw [← Matrix.det_submatrix_equiv_self eSub.symm]
    refine congrArg Matrix.det (Matrix.ext fun r c ↦ ?_)
    simp only [Matrix.submatrix_apply, sisoHomeostasisMatrix_apply, Equiv.subtypeEquiv_symm,
      Equiv.subtypeEquiv_apply, Equiv.symm_symm, eSub]
    rw [eAugC.symm_apply_apply r.1]; refine congrArg (augmentedJacobian Jc 0 bc r.1) ?_
    rcases eq_or_ne c.1 (none : Option Vc) with hc0 | hc0
    · exact False.elim (c.2 hc0)
    · rcases eq_or_ne c.1 (some oc') with hco | hco
      · rw [hco, Equiv.swap_apply_right, show eAugC (some oc') = oc from rfl,
          Equiv.swap_apply_right]; rfl
      · have hne1 : eAugC c.1 ≠ ιc := fun h ↦ hc0 (eAugC.injective h)
        have hne2 : eAugC c.1 ≠ oc := fun h ↦ hco (eAugC.injective h)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2,
          Equiv.swap_apply_of_ne_of_ne hc0 hco, eAugC.symm_apply_apply]
  rw [hDet1, det_sisoHomeostasisMatrix_augmentedJacobian, misoVectorDet_def, dite_eq_left hM]
  refine congrArg Neg.neg ?_
  have hDetInst : ∀ (f₁ f₂ : Fintype Vc) (d₁ d₂ : DecidableEq Vc),
      @Matrix.det Vc d₁ f₁ _ _ (@generalizedHomeostasisMatrix Vc _ d₁ _ Jc bc oc') =
        @Matrix.det Vc d₂ f₂ _ _ (@generalizedHomeostasisMatrix Vc _ d₂ _ Jc bc oc') := by
    intro f₁ f₂ d₁ d₂; cases Subsingleton.elim f₁ f₂; cases Subsingleton.elim d₁ d₂; rfl
  exact hDetInst _ _ _ _

private lemma irreducible_misoAugCore_block_of_fullyIndecomposable {V InIdx ParamIdx Idx : Type*}
    [DecidableEq V] [Fintype Idx] [DecidableEq Idx]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V) (M : ParamIdx)
    {f g : Idx → coreVertexSet (augmentedDigraph G (fun m : S M ↦ ι m.1)) none (some o)}
    (hf : Injective f) (hg : Injective g) (hf_ne : ∀ r : Idx, (f r).1 ≠ none)
    (hFI : IsFullyIndecomposable (fun r c : Idx ↦ f r = g c ∨
      (coreSubnetworkSISO (augmentedDigraph G (fun m : S M ↦ ι m.1)) none (some o)).Adj
        (g c) (f r))) :
    Irreducible (misoAugCorePolyHom G ι S o M
      (((formalJacobian (coreSubnetworkSISO (augmentedDigraph G (fun m : S M ↦ ι m.1))
        none (some o))).submatrix f g).det)) := by
  let Gaug := augmentedDigraph G (fun m : S M ↦ ι m.1)
  let Gc := coreSubnetworkSISO Gaug none (some o)
  let P : Idx → Idx → Prop := fun r c ↦ f r = g c ∨ Gc.Adj (g c) (f r)
  let φ := misoAugCorePolyHom G ι S o M
  rw [RingHom.map_det φ _]
  let fi : Idx → V := fun r ↦ Option.get (f r).1 (Option.isSome_iff_ne_none.mpr (hf_ne r))
  have hfi : ∀ r, (f r).1 = some (fi r) := fun r ↦ (Option.some_get _).symm
  let v : PatternEntryVar P → FormalMISOEntryVar G ι S := fun e ↦
    if hc : (g e.1.2).1 = none then
      Sum.inr ⟨(M, fi e.1.1), by
        rcases e.2 with hEq | hadj
        · exact absurd (by rw [← hEq, hfi] at hc; cases hc) id
        · have hadj' : Gaug.Adj none (some (fi e.1.1)) := by
            have := coreSubnetworkSISO_adj.mp hadj; rwa [hfi, hc] at this
          obtain ⟨m, hm⟩ := (augmentedDigraph_adj_none_some G (fun m : S M ↦ ι m.1) _).mp hadj'
          exact ⟨m.1, m.2, hm⟩⟩
    else
      let gj := Option.get (g e.1.2).1 (Option.isSome_iff_ne_none.mpr hc)
      Sum.inl ⟨(fi e.1.1, gj), by
        have hgj : (g e.1.2).1 = some gj := (Option.some_get _).symm
        rcases e.2 with hEq | hadj
        · exact .inl (Option.some.inj (by rw [← hfi, ← hgj, hEq]))
        · have hadj' : Gaug.Adj (some gj) (some (fi e.1.1)) := by
            have := coreSubnetworkSISO_adj.mp hadj; rwa [hfi, hgj] at this
          exact .inr ((augmentedDigraph_adj_some_some G (fun m : S M ↦ ι m.1) _ _).mp hadj')⟩
  have hv : Injective v := fun ⟨⟨r₁, c₁⟩, h₁⟩ ⟨⟨r₂, c₂⟩, h₂⟩ hvEq ↦ by
    dsimp only [v] at hvEq
    by_cases hc₁ : (g c₁).1 = none <;> by_cases hc₂ : (g c₂).1 = none
    · rw [dite_eq_left hc₁, dite_eq_left hc₂] at hvEq
      obtain ⟨_, hfiEq⟩ := Prod.mk.inj (Subtype.ext_iff.mp (Sum.inr.inj hvEq))
      exact Subtype.ext (Prod.ext
        (hf (Subtype.ext ((hfi r₁).trans ((congrArg some hfiEq).trans (hfi r₂).symm))))
        (hg (Subtype.ext (hc₁.trans hc₂.symm))))
    · rw [dite_eq_left hc₁, dite_eq_right hc₂] at hvEq; cases hvEq
    · rw [dite_eq_right hc₁, dite_eq_left hc₂] at hvEq; cases hvEq
    · rw [dite_eq_right hc₁, dite_eq_right hc₂] at hvEq
      obtain ⟨hfiEq, hgjEq⟩ := Prod.mk.inj (Subtype.ext_iff.mp (Sum.inl.inj hvEq))
      exact Subtype.ext (Prod.ext
        (hf (Subtype.ext ((hfi r₁).trans ((congrArg some hfiEq).trans (hfi r₂).symm))))
        (hg (Subtype.ext ((Option.some_get _).symm.trans
          ((congrArg some hgjEq).trans (Option.some_get _))))))
  refine irreducible_det_of_isFullyIndecomposable hFI hv (fun r c hrc ↦ ?_) (fun r c hrc ↦ ?_)
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, φ,
      misoAugCorePolyHom_def]
    rw [formalJacobian_apply_pos Gc hrc]
    change MvPolynomial.aeval (misoAugCoreEntryVal G ι S o M) _ = _
    rw [MvPolynomial.aeval_X]
    have hfr_mem : some (fi r) ∈ coreVertexSet Gaug none (some o) := by
      rw [← hfi r]; exact (f r).2
    have hfr : f r = ⟨some (fi r), hfr_mem⟩ := Subtype.ext (hfi r)
    rcases hgc : (g c).1 with _ | j
    · have hgc_mem : none ∈ coreVertexSet Gaug none (some o) := by
        have h := (g c).2; rwa [hgc] at h
      have hgc' : g c = ⟨none, hgc_mem⟩ := Subtype.ext hgc
      have hrc' : (⟨some (fi r), hfr_mem⟩ : coreVertexSet Gaug none (some o)) = ⟨none, hgc_mem⟩ ∨
          Gc.Adj ⟨none, hgc_mem⟩ ⟨some (fi r), hfr_mem⟩ := by rwa [← hfr, ← hgc']
      have hev : (⟨(f r, g c), hrc⟩ : FormalEntryVar Gc) =
          ⟨(⟨some (fi r), hfr_mem⟩, ⟨none, hgc_mem⟩), hrc'⟩ :=
        Subtype.ext (Prod.ext hfr hgc')
      simp only [v, dite_eq_left hgc]
      rw [hev, misoAugCoreEntryVal_some_none, formalMISOInputSensitivity_apply_pos]
    · have hcn : (g c).1 ≠ none := by rw [hgc]; exact Option.some_ne_none j
      have hgj : Option.get (g c).1 (Option.isSome_iff_ne_none.mpr hcn) = j := by simp [hgc]
      have hgc_mem : some j ∈ coreVertexSet Gaug none (some o) := by
        rw [← hgc]; exact (g c).2
      have hgc' : g c = ⟨some j, hgc_mem⟩ := Subtype.ext hgc
      have hrc' : (⟨some (fi r), hfr_mem⟩ : coreVertexSet Gaug none (some o)) = ⟨some j, hgc_mem⟩ ∨
          Gc.Adj ⟨some j, hgc_mem⟩ ⟨some (fi r), hfr_mem⟩ := by rwa [← hfr, ← hgc']
      have hev : (⟨(f r, g c), hrc⟩ : FormalEntryVar Gc) =
          ⟨(⟨some (fi r), hfr_mem⟩, ⟨some j, hgc_mem⟩), hrc'⟩ :=
        Subtype.ext (Prod.ext hfr hgc')
      simp only [v, dite_eq_right hcn, hgj]
      rw [hev, misoAugCoreEntryVal_some_some, formalMISOJacobian_apply_pos]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, φ,
      misoAugCorePolyHom_def]
    rw [formalJacobian_apply_neg Gc hrc, map_zero]

private lemma misoAugCore_factorization_and_irreducibility {V InIdx ParamIdx : Type*}
    [Fintype V] [DecidableEq V] (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx)
    (o : V) (M : ParamIdx) (hM : (specializedCoreVertexSet G ι S o M).Nonempty)
    [Fintype {K : AppendageComponent (coreSubnetworkSISO (augmentedDigraph G (fun m : S M ↦ ι m.1))
        none (some o)) ⟨none, isDownstream_refl _ _, isDownstream_misoAug_of_nonempty hM⟩
        ⟨some o, isDownstream_misoAug_of_nonempty hM, isUpstream_refl _ _⟩ //
      SatisfiesNoCycleCondition _ _ _ K}]
    [∀ K : AppendageComponent (coreSubnetworkSISO (augmentedDigraph G (fun m : S M ↦ ι m.1))
        none (some o)) ⟨none, isDownstream_refl _ _, isDownstream_misoAug_of_nonempty hM⟩
        ⟨some o, isDownstream_misoAug_of_nonempty hM, isUpstream_refl _ _⟩,
      Fintype K.vertexSet]
    [∀ j : Fin (superSimpleOrderCount (coreSubnetworkSISO (augmentedDigraph G (fun m : S M ↦ ι m.1))
        none (some o)) ⟨none, isDownstream_refl _ _, isDownstream_misoAug_of_nonempty hM⟩
        ⟨some o, isDownstream_misoAug_of_nonempty hM, isUpstream_refl _ _⟩),
      Fintype (superSimpleStructuralVertexSet _ _ _ j)] :
    let GaugM := augmentedDigraph G (fun m : S M ↦ ι m.1)
    let hDownM : IsDownstream GaugM none (some o) := isDownstream_misoAug_of_nonempty hM
    let GcM := coreSubnetworkSISO GaugM none (some o)
    let ιcM : coreVertexSet GaugM none (some o) := ⟨none, isDownstream_refl GaugM none, hDownM⟩
    let ocM : coreVertexSet GaugM none (some o) := ⟨some o, hDownM, isUpstream_refl GaugM (some o)⟩
    let φM := misoAugCorePolyHom G ι S o M
    IsCoreSISO GcM ιcM ocM ∧
    (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      misoVectorDet G ι S o M =
        ε * (∏ K : {K : AppendageComponent GcM ιcM ocM // SatisfiesNoCycleCondition GcM ιcM ocM K},
          φM (appendageBlockMatrix (formalJacobian GcM) GcM ιcM ocM K.1).det) *
          (∏ j : Fin (superSimpleOrderCount GcM ιcM ocM),
            φM (structuralBlockMatrix GcM (formalJacobian GcM) ιcM ocM j).det)) ∧
    (∀ K : AppendageComponent GcM ιcM ocM,
      Irreducible (φM (appendageBlockMatrix (formalJacobian GcM) GcM ιcM ocM K).det)) ∧
    (∀ j : Fin (superSimpleOrderCount GcM ιcM ocM),
      Irreducible (φM (structuralBlockMatrix GcM (formalJacobian GcM) ιcM ocM j).det)) := by
  intro GaugM hDownM GcM ιcM ocM φM
  let _ : Fintype (coreVertexSet GaugM none (some o)) := Fintype.ofFinite _
  have hCoreM : IsCoreSISO GcM ιcM ocM := isCoreSISO_coreSubnetworkSISO hDownM
  have hDownGc : IsDownstream GcM ιcM ocM := (hCoreM ocM).1
  have hneM : ιcM ≠ ocM := fun h ↦ (Option.some_ne_none o).symm (congrArg Subtype.val h)
  obtain ⟨ε, hε, hFormalFac⟩ :=
    det_formalHomeostasisMatrix_eq_pm_prod_blocks GcM ιcM ocM hneM hDownGc
  have hNegDet := misoAugCorePolyHom_det_eq_neg_misoVectorDet G ι S o M hM
  refine ⟨hCoreM, ⟨-ε, hε.elim (fun h ↦ .inr (by simp [h])) (fun h ↦ .inl (by simp [h])), ?_⟩,
    ?_, ?_⟩
  · have hφ := congrArg φM hFormalFac
    dsimp only [φM] at hφ
    rw [hNegDet, map_mul, map_mul, map_intCast, map_prod, map_prod] at hφ
    simpa only [neg_neg, Int.cast_neg, neg_mul] using congrArg Neg.neg hφ
  · intro K
    refine irreducible_misoAugCore_block_of_fullyIndecomposable G ι S o M
      Subtype.val_injective Subtype.val_injective (fun r hr ↦ ?_)
      (isFullyIndecomposable_appendageBlock K)
    exact (isAppendageNode_iff.mp (K.vertexSet_subset r.2))
      ((congrArg (IsSimpleNode GcM ιcM ocM) (Subtype.ext hr)).mpr
        (isSuperSimpleNode_input hneM hDownGc).1)
  · intro j
    refine irreducible_misoAugCore_block_of_fullyIndecomposable G ι S o M
      (Subtype.val_injective.comp Subtype.val_injective)
      (Subtype.val_injective.comp
        ((Equiv.swap (superSimpleStructuralInput GcM ιcM ocM j)
          (superSimpleStructuralOutput GcM ιcM ocM j)).injective.comp Subtype.val_injective))
      (fun r hr ↦ ?_) (isFullyIndecomposable_structuralBlock hneM hDownGc j)
    have hr_ιc : r.1.1 = ιcM := Subtype.ext hr
    have hr_ss : IsSuperSimpleNode GcM ιcM ocM r.1.1 := by
      rw [hr_ιc]; exact isSuperSimpleNode_input hneM hDownGc
    rcases r.1.2 with h1 | h2 | h3 | ⟨K, _, hrK⟩
    · exact r.2 (Subtype.ext h1)
    · have hseq := superSimpleSeq_injective hneM hDownGc
        ((superSimpleSeq_zero hneM hDownGc).trans (hr_ιc.symm.trans h2))
      exact Fin.succ_ne_zero j (Fin.ext (congrArg Fin.val hseq).symm)
    · exact not_isSuperSimpleNode_of_mem_simpleInterval h3 hr_ss
    · exact (isAppendageNode_iff.mp (K.vertexSet_subset hrK)) hr_ss.1

/-- **Section 2.3 & Remark `\label{rem:multi-input}` MISO Algorithm Reduction**:
reduces any MISO network `(G, ι, S, o)` with `(specializedCoreVertexSet G ι S o M).Nonempty` for
every parameter `M : ParamIdx` to per-parameter augmented SISO core factorization and
irreducibility, global UFD pleiotropic/coincidental decomposition, and
vanishing of the per-parameter augmented SISO appendage or structural blocks. -/
theorem thm_miso_algorithm_reduction {V InIdx ParamIdx : Type*}
    [Fintype V] [DecidableEq V] [Fintype ParamIdx] [Nonempty ParamIdx]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V)
    (hNonempty : ∀ M : ParamIdx, (specializedCoreVertexSet G ι S o M).Nonempty) :
    ∃ (_ : ∀ M : ParamIdx,
        Fintype (coreVertexSet (augmentedDigraph G (fun m : S M ↦ ι m.1)) none (some o)))
      (_ : ∀ M : ParamIdx,
        Fintype {K : AppendageComponent (coreSubnetworkSISO
            (augmentedDigraph G (fun m : S M ↦ ι m.1)) none (some o))
            ⟨none, isDownstream_refl _ _, isDownstream_misoAug_of_nonempty (hNonempty M)⟩
            ⟨some o, isDownstream_misoAug_of_nonempty (hNonempty M), isUpstream_refl _ _⟩ //
          SatisfiesNoCycleCondition _ _ _ K})
      (_ : ∀ M : ParamIdx,
        ∀ K : AppendageComponent (coreSubnetworkSISO
            (augmentedDigraph G (fun m : S M ↦ ι m.1)) none (some o))
            ⟨none, isDownstream_refl _ _, isDownstream_misoAug_of_nonempty (hNonempty M)⟩
            ⟨some o, isDownstream_misoAug_of_nonempty (hNonempty M), isUpstream_refl _ _⟩,
          Fintype K.vertexSet)
      (_ : ∀ M : ParamIdx,
        ∀ j : Fin (superSimpleOrderCount (coreSubnetworkSISO
            (augmentedDigraph G (fun m : S M ↦ ι m.1)) none (some o))
            ⟨none, isDownstream_refl _ _, isDownstream_misoAug_of_nonempty (hNonempty M)⟩
            ⟨some o, isDownstream_misoAug_of_nonempty (hNonempty M), isUpstream_refl _ _⟩),
          Fintype (superSimpleStructuralVertexSet _ _ _ j)),
    (∀ M : ParamIdx,
      let GaugM := augmentedDigraph G (fun m : S M ↦ ι m.1)
      let hDownM : IsDownstream GaugM none (some o) :=
        isDownstream_misoAug_of_nonempty (hNonempty M)
      let GcM := coreSubnetworkSISO GaugM none (some o)
      let ιcM : coreVertexSet GaugM none (some o) := ⟨none, isDownstream_refl GaugM none, hDownM⟩
      let ocM : coreVertexSet GaugM none (some o) :=
        ⟨some o, hDownM, isUpstream_refl GaugM (some o)⟩
      let φM := misoAugCorePolyHom G ι S o M
      IsCoreSISO GcM ιcM ocM ∧
      (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        misoVectorDet G ι S o M =
          ε * (∏ K : {K : AppendageComponent GcM ιcM ocM //
              SatisfiesNoCycleCondition GcM ιcM ocM K},
            φM (appendageBlockMatrix (formalJacobian GcM) GcM ιcM ocM K.1).det) *
            (∏ j : Fin (superSimpleOrderCount GcM ιcM ocM),
              φM (structuralBlockMatrix GcM (formalJacobian GcM) ιcM ocM j).det)) ∧
      (∀ K : AppendageComponent GcM ιcM ocM,
        Irreducible (φM (appendageBlockMatrix (formalJacobian GcM) GcM ιcM ocM K).det)) ∧
      (∀ j : Fin (superSimpleOrderCount GcM ιcM ocM),
        Irreducible (φM (structuralBlockMatrix GcM (formalJacobian GcM) ιcM ocM j).det))) ∧
    (∃ (pleiotropicFactors : Multiset (MvPolynomial (FormalMISOEntryVar G ι S) ℤ))
       (coincidentalFactors : ParamIdx → Multiset (MvPolynomial (FormalMISOEntryVar G ι S) ℤ)),
      (∀ p ∈ pleiotropicFactors, Irreducible p) ∧
      (∀ M : ParamIdx, ∀ q ∈ coincidentalFactors M, Irreducible q) ∧
      (∀ M : ParamIdx, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        misoVectorDet G ι S o M = ε * pleiotropicFactors.prod * (coincidentalFactors M).prod)) ∧
    (∀ {F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V}
       {X₀ : EuclideanSpace ℝ V} {I₀ : EuclideanSpace ℝ ParamIdx}
       {X : EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V},
      IsAdmissibleMISO G ι F X₀ I₀ → IsLinearlyStableMatrix (misoSpatialJacobian F X₀ I₀) →
      (∀ M : ParamIdx, ∀ j : V, j ∉ ι '' S M → misoInputSensitivity F X₀ I₀ M j = 0) →
      X I₀ = X₀ → (∀ᶠ I in 𝓝 I₀, F (X I, I) = 0) → DifferentiableAt ℝ X I₀ →
      (ExhibitsMISOInfinitesimalHomeostasis (fun I ↦ X I o) I₀ ↔
        ExhibitsPleiotropicHomeostasis G ι S o F X₀ I₀ ∨
          ExhibitsCoincidentalHomeostasis G ι S o F X₀ I₀) ∧
      (ExhibitsMISOInfinitesimalHomeostasis (fun I ↦ X I o) I₀ ↔
        ∀ M : ParamIdx,
          let GaugM := augmentedDigraph G (fun m : S M ↦ ι m.1)
          let hDownM : IsDownstream GaugM none (some o) :=
            isDownstream_misoAug_of_nonempty (hNonempty M)
          let GcM := coreSubnetworkSISO GaugM none (some o)
          let ιcM : coreVertexSet GaugM none (some o) :=
            ⟨none, isDownstream_refl GaugM none, hDownM⟩
          let ocM : coreVertexSet GaugM none (some o) :=
            ⟨some o, hDownM, isUpstream_refl GaugM (some o)⟩
          let JaugM_c : Matrix (coreVertexSet GaugM none (some o))
              (coreVertexSet GaugM none (some o)) ℝ :=
            (augmentedJacobian (misoSpatialJacobian F X₀ I₀) (-1)
              (misoInputSensitivity F X₀ I₀ M)).submatrix Subtype.val Subtype.val
          (∃ K : {K : AppendageComponent GcM ιcM ocM // SatisfiesNoCycleCondition GcM ιcM ocM K},
            (appendageBlockMatrix JaugM_c GcM ιcM ocM K.1).det = 0) ∨
          (∃ j : Fin (superSimpleOrderCount GcM ιcM ocM),
            (structuralBlockMatrix GcM JaugM_c ιcM ocM j).det = 0))) := by
  let inst1 : ∀ M : ParamIdx,
      Fintype (coreVertexSet (augmentedDigraph G (fun m : S M ↦ ι m.1)) none (some o)) :=
    fun _ ↦ Fintype.ofFinite _
  let inst2 : ∀ M : ParamIdx, Fintype {K : AppendageComponent (coreSubnetworkSISO
        (augmentedDigraph G (fun m : S M ↦ ι m.1)) none (some o))
        ⟨none, isDownstream_refl _ _, isDownstream_misoAug_of_nonempty (hNonempty M)⟩
        ⟨some o, isDownstream_misoAug_of_nonempty (hNonempty M), isUpstream_refl _ _⟩ //
      SatisfiesNoCycleCondition _ _ _ K} := fun _ ↦ Fintype.ofFinite _
  let inst3 : ∀ M : ParamIdx, ∀ K : AppendageComponent (coreSubnetworkSISO
        (augmentedDigraph G (fun m : S M ↦ ι m.1)) none (some o))
        ⟨none, isDownstream_refl _ _, isDownstream_misoAug_of_nonempty (hNonempty M)⟩
        ⟨some o, isDownstream_misoAug_of_nonempty (hNonempty M), isUpstream_refl _ _⟩,
      Fintype K.vertexSet := fun _ _ ↦ Fintype.ofFinite _
  let inst4 : ∀ M : ParamIdx, ∀ j : Fin (superSimpleOrderCount (coreSubnetworkSISO
        (augmentedDigraph G (fun m : S M ↦ ι m.1)) none (some o))
        ⟨none, isDownstream_refl _ _, isDownstream_misoAug_of_nonempty (hNonempty M)⟩
        ⟨some o, isDownstream_misoAug_of_nonempty (hNonempty M), isUpstream_refl _ _⟩),
      Fintype (superSimpleStructuralVertexSet _ _ _ j) := fun _ _ ↦ Fintype.ofFinite _
  obtain ⟨pleio, coinc, hP_irr, hC_irr, _, _, _, hGlobal⟩ :=
    exists_pleiotropic_coincidental_factors_misoVectorDet G ι S o hNonempty
  refine ⟨inst1, inst2, inst3, inst4, fun M ↦ ?_, ⟨pleio, coinc, hP_irr, hC_irr, hGlobal⟩,
    fun {F X₀ I₀ X} hAdm hStab hSupp hX₀ hFX hDiff ↦ ?_⟩
  · exact @misoAugCore_factorization_and_irreducibility _ _ _ _ _ G ι S o M (hNonempty M)
      (inst2 M) (inst3 M) (inst4 M)
  · let instNot : ∀ M : ParamIdx, Fintype {v : V | v ∉ specializedCoreVertexSet G ι S o M} :=
      fun _ ↦ Fintype.ofFinite _
    obtain ⟨_, _, hDich⟩ := @thm_zero_set_and_pleiotropic_dichotomy _ _ _ _ _ _ _
      G ι S o F X₀ I₀ X hAdm hStab hSupp hNonempty hX₀ hFX hDiff instNot
    refine ⟨hDich, ?_⟩
    have hDiffOut : DifferentiableAt ℝ (fun I ↦ X I o) I₀ :=
      (PiLp.proj 2 (fun _ : V ↦ ℝ) o : EuclideanSpace ℝ V →L[ℝ] ℝ).differentiableAt.comp I₀ hDiff
    rw [exhibitsMISOInfinitesimalHomeostasis_of_differentiableAt hDiffOut,
      fderiv_output_eq_zero_iff_forall_det_generalizedHomeostasisMatrix o hAdm hStab hX₀ hFX hDiff]
    refine forall_congr' fun M ↦ ?_
    let GaugM := augmentedDigraph G (fun m : S M ↦ ι m.1)
    have hDownM : IsDownstream GaugM none (some o) := isDownstream_misoAug_of_nonempty (hNonempty M)
    let GcM := coreSubnetworkSISO GaugM none (some o)
    let ιcM : coreVertexSet GaugM none (some o) := ⟨none, isDownstream_refl GaugM none, hDownM⟩
    let ocM : coreVertexSet GaugM none (some o) := ⟨some o, hDownM, isUpstream_refl GaugM (some o)⟩
    let J := misoSpatialJacobian F X₀ I₀
    let b := misoInputSensitivity F X₀ I₀ M
    let JaugM : Matrix (Option V) (Option V) ℝ := augmentedJacobian J (-1) b
    let JaugM_c : Matrix (coreVertexSet GaugM none (some o))
        (coreVertexSet GaugM none (some o)) ℝ := JaugM.submatrix Subtype.val Subtype.val
    have hComp : IsMatrixCompatible G J := ((isAdmissibleMISO_iff ..).mp hAdm).2.2.1
    have hCompAug : IsMatrixCompatible GaugM JaugM := fun r c hne hnadj ↦ by
      dsimp only [JaugM]
      rcases r with _ | i <;> rcases c with _ | j
      · exact absurd rfl hne
      · exact augmentedJacobian_apply_none_some J (-1) b j
      · rw [augmentedJacobian_apply_some_none]
        exact hSupp M i fun ⟨m, hm, hmi⟩ ↦
          hnadj ((augmentedDigraph_adj_none_some G (fun x : S M ↦ ι x.1) i).mpr ⟨⟨m, hm⟩, hmi⟩)
      · rw [augmentedJacobian_apply_some_some]
        exact hComp i j (fun h ↦ hne (congrArg some h))
          (fun h ↦ hnadj ((augmentedDigraph_adj_some_some G (fun x : S M ↦ ι x.1) j i).mpr h))
    have hStabAug : IsLinearlyStableMatrix JaugM :=
      (isLinearlyStableMatrix_augmentedJacobian_iff J b).mpr hStab
    have hGenDet : (generalizedHomeostasisMatrix J b o).det = 0 ↔
        (sisoHomeostasisMatrix JaugM none (some o)).det = 0 := by
      rw [det_sisoHomeostasisMatrix_augmentedJacobian, neg_eq_zero]
    rw [hGenDet, @det_sisoHomeostasisMatrix_eq_zero_iff_core_of_stable _ _ _ GaugM none (some o)
      JaugM hCompAug hStabAug hDownM (inst1 M)]
    have hneM : ιcM ≠ ocM := fun h ↦ (Option.some_ne_none o).symm (congrArg Subtype.val h)
    have hCoreM := isCoreSISO_coreSubnetworkSISO hDownM
    obtain ⟨ε, hε, hProd⟩ := @det_sisoHomeostasisMatrix_eq_pm_prod_blocks _ _ _ (inst1 M) _ GcM
      JaugM_c ιcM ocM hneM (hCoreM ocM).1 (isMatrixCompatible_coreSubnetwork hCompAug)
      (inst2 M) (inst3 M) (inst4 M)
    have hε0 : (ε : ℝ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    change (sisoHomeostasisMatrix JaugM_c ιcM ocM).det = 0 ↔ _
    rw [hProd, mul_eq_zero, mul_eq_zero, or_iff_right hε0, Finset.prod_eq_zero_iff,
      Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and]; rfl

end MultiInputReductions

end Papers.arxiv_2603_08882
