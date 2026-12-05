module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Battini, Marko Milenković, "ETH
   Flippers Approach to Parallel Reconfiguration of Triangulations: SAT formulation and
   Heuristics", arXiv:2603.22456, https://arxiv.org/abs/2603.22456. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22456.NonXorPruning
public import CslibFrontier.Logics.Propositional.CNF
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4: Complete Repaired Non-XOR SAT Formulation (`main.tex:217-357`)

Formalizes the complete pure-CNF (non-XOR) SAT formulation of Section 4 (`main.tex:225-336`) using
shared center variables (`main.tex:231`), non-crossing clauses, persistence, present-to-flip,
convex-quad transitions, non-convex-quad flip bans, repaired empty-triangle conflict clauses
(Clause (5)), and `minDistFromCenter` reverse-reachability pruning.

## Main definitions

* `Papers.arxiv_2603_22456.NonXorVar`, `Papers.arxiv_2603_22456.pVar`.
* `Papers.arxiv_2603_22456.nonXorCNF`.

## Main results

* `Papers.arxiv_2603_22456.nonXorCNF_satisfiable_iff`.
* `Papers.arxiv_2603_22456.nonXorCNF_length_le`.
* `Papers.arxiv_2603_22456.nonXorCNF_hex_witness`.
-/

public section

namespace Papers.arxiv_2603_22456

open Finset Set Cslib.Logic.PL

/-! ### Complete repaired Non-XOR SAT formulation (`main.tex:225-336`) -/

/-- Variables of the Section 4 Non-XOR SAT formulation (`main.tex:227-228`):
* `edge i s e`: presence `_s p_e^i` of edge `e` at step `s ∈ [0, d i]` for triangulation `T i`;
* `flip i s e`: flip indicator `_s f_e^i` for edge `e` at step `s ∈ [0, d i - 1]` for `T i`. -/
inductive NonXorVar (P : Finset Point2D) {m : ℕ} (d : Fin m → ℕ) where
  | edge (i : Fin m) (s : Fin (d i + 1)) (e : Sym2 P)
  | flip (i : Fin m) (s : Fin (d i)) (e : Sym2 P)

/-- Shared-center edge variable (`main.tex:231`): at the final step `s = d i`, all input
triangulations reuse the common center variable `edge i₀ ⟨d i₀, _⟩ e`. -/
def pVar {P : Finset Point2D} {m : ℕ} {d : Fin m → ℕ}
    (i₀ i : Fin m) (s : Fin (d i + 1)) (e : Sym2 P) : NonXorVar P d :=
  if s.1 = d i then NonXorVar.edge i₀ ⟨d i₀, Nat.lt_succ_self _⟩ e
  else NonXorVar.edge i s e

/-- All non-diagonal unordered pairs of points in `P`. -/
noncomputable def nonDiagEdges (P : Finset Point2D) : Finset (Sym2 P) :=
  let _ := Classical.decPred (fun e : Sym2 P ↦ ¬ e.IsDiag)
  Finset.univ.filter fun e ↦ ¬ e.IsDiag

theorem card_nonDiagEdges (P : Finset Point2D) :
    (nonDiagEdges P).card = P.card.choose 2 := by
  classical
  have hbij : (nonDiagEdges P).card = (Finset.univ.powersetCard 2 : Finset (Finset P)).card := by
    refine Finset.card_bij (fun e _ ↦ Finset.univ.filter (fun v : P ↦ v ∈ e)) ?_ ?_ ?_
    · intro e he
      simp only [nonDiagEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := by simpa using he
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hset : Finset.univ.filter (fun v : P ↦ v ∈ s(a, b)) = {a, b} := by
        ext v; simp [Sym2.mem_iff]
      rw [hset, Finset.card_pair hab]
    · intro e₁ h1 e₂ h2 heq
      induction e₁ using Sym2.ind with | _ a b =>
      induction e₂ using Sym2.ind with | _ c d =>
      have ha : a ∈ s(c, d) := Sym2.mem_iff.mpr (by
        have := Finset.ext_iff.mp heq a; simpa using this)
      have hb : b ∈ s(c, d) := Sym2.mem_iff.mpr (by
        have := Finset.ext_iff.mp heq b; simpa using this)
      simp only [nonDiagEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
        at h1 h2
      rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
      · exact absurd rfl h1
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl h1
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht.2
      refine ⟨s(a, b), by simp [nonDiagEdges, hab], ?_⟩
      ext v; simp [Sym2.mem_iff]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]

/-- The 4-subset + internal-diagonal specifications of all empty non-convex quadrilaterals in `P`
(`main.tex:326`). Each specification `(s, e)` uniquely determines the 4 boundary edges connecting
the two endpoints of `e` to the two vertices in `s \ e`. -/
noncomputable def nonConvexSpecs (P : Finset Point2D) : Finset (Finset P × Sym2 P) :=
  let _ := Classical.decEq (Finset P)
  let _ := Classical.decEq (Sym2 P)
  let _ := Classical.decPred (fun p : Finset P × Sym2 P ↦
    ∃ q : NonConvexEmptyQuad P, ({q.a, q.b, q.c, q.d} : Finset P) = p.1 ∧ q.internalDiag = p.2)
  ((Finset.univ.powersetCard 4 : Finset (Finset P)) ×ˢ nonDiagEdges P).filter fun p ↦
    ∃ q : NonConvexEmptyQuad P, ({q.a, q.b, q.c, q.d} : Finset P) = p.1 ∧ q.internalDiag = p.2

/-- The four boundary edges of a non-convex quad specification `(s, e)`: all edges connecting an
endpoint of `e` to a vertex of `s` outside `e`. -/
noncomputable def specBoundaryEdges {P : Finset Point2D} (s : Finset P) (e : Sym2 P) :
    Finset (Sym2 P) :=
  let _ := Classical.decPred (fun eb : Sym2 P ↦
    ∃ u ∈ s, ∃ v ∈ s, u ∈ e ∧ v ∉ e ∧ eb = s(u, v))
  Finset.univ.filter fun eb ↦ ∃ u ∈ s, ∃ v ∈ s, u ∈ e ∧ v ∉ e ∧ eb = s(u, v)

private theorem specBoundaryEdges_eq_nonConvex {P : Finset Point2D} (q : NonConvexEmptyQuad P) :
    specBoundaryEdges ({q.a, q.b, q.c, q.d} : Finset P) q.internalDiag = q.boundaryEdges := by
  classical
  have hab : q.a ≠ q.b := fun h ↦ by have := q.orient_abc; rw [h] at this; simp at this
  have hac : q.a ≠ q.c := fun h ↦ by have := q.orient_abc; rw [h] at this; simp at this
  have hbc : q.b ≠ q.c := fun h ↦ by have := q.orient_abc; rw [h] at this; simp at this
  have hcd : q.c ≠ q.d := fun h ↦ by have := q.orient_cda; rw [h] at this; simp at this
  have hda : q.d ≠ q.a := fun h ↦ by have := q.orient_cda; rw [h] at this; simp at this
  ext eb
  rw [q.mem_boundaryEdges]
  simp only [specBoundaryEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    NonConvexEmptyQuad.internalDiag_eq, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨u, -, v, hv, hu, hnv, rfl⟩
    push Not at hnv
    rcases hv with rfl | rfl | rfl | rfl
    · exact absurd rfl hnv.1
    · rcases hu with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact absurd rfl hnv.2
    · rcases hu with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inl rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨q.a, by simp, q.b, by simp, Or.inl rfl, by simp [hab.symm, hbc], rfl⟩
    · exact ⟨q.c, by simp, q.b, by simp, Or.inr rfl, by simp [hab.symm, hbc], Sym2.eq_swap⟩
    · exact ⟨q.c, by simp, q.d, by simp, Or.inr rfl, by simp [hda, hcd.symm], rfl⟩
    · exact ⟨q.a, by simp, q.d, by simp, Or.inl rfl, by simp [hda, hcd.symm], Sym2.eq_swap⟩

/-- Empty-triangle 3-subsets of `P` for repaired Clause (5) (`main.tex:332`). -/
noncomputable def emptyTriangles (P : Finset Point2D) : Finset (Finset P) :=
  let _ := Classical.decPred (fun t : Finset P ↦ IsEmptyTriangle P t)
  (Finset.univ.powersetCard 3).filter fun t ↦ IsEmptyTriangle P t

/-- The 3 distinct edges of a 3-vertex triangle `t`. -/
noncomputable def triangleEdges {P : Finset Point2D} (t : Finset P) : Finset (Sym2 P) :=
  let _ := Classical.decPred (fun e : Sym2 P ↦ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ t)
  Finset.univ.filter fun e ↦ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ t

private theorem card_triangleEdges {P : Finset Point2D} {t : Finset P} (ht : t.card = 3) :
    (triangleEdges t).card = 3 := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht
  have hset : triangleEdges ({x, y, z} : Finset P) = {s(x, y), s(x, z), s(y, z)} := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [triangleEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff,
      Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨huv, hmem⟩
      have hu : u = x ∨ u = y ∨ u = z := by simpa using hmem u (by simp)
      have hv : v = x ∨ v = y ∨ v = z := by simpa using hmem v (by simp)
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> tauto
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
      · exact ⟨hxy, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
      · exact ⟨hxy.symm, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
      · exact ⟨hxz, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
      · exact ⟨hxz.symm, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
      · exact ⟨hyz, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
      · exact ⟨hyz.symm, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
  rw [hset]
  have h1 : s(x, y) ∉ ({s(x, z), s(y, z)} : Finset (Sym2 P)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    rintro ((⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))
    · exact hyz h
    · exact hxz h
    · exact hxy h
    · exact hxz h
  have h2 : s(x, z) ∉ ({s(y, z)} : Finset (Sym2 P)) := by
    simp only [Finset.mem_singleton, Sym2.eq_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hxy h
    · exact hxz h
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]

/-- For a 3-vertex triangle `t` and a chosen "closing" side `e₃ ∈ triangleEdges t`, the Clause (5)
conflict clause `¬p_{e₃} ∨ ¬f_{e₁} ∨ ¬f_{e₂}` forbidding both other sides `e₁, e₂` from flipping
simultaneously (`main.tex:332`, repaired to empty triangles). -/
noncomputable def emptyTriConflictClauses {P : Finset Point2D} {m : ℕ} {d : Fin m → ℕ}
    (i₀ i : Fin m) (s : Fin (d i)) (t : Finset P) : CNF (NonXorVar P d) :=
  let _ := Classical.decEq (Sym2 P)
  (triangleEdges t).toList.flatMap fun e₃ ↦
    ((triangleEdges t).erase e₃).toList.flatMap fun e₁ ↦
      (((triangleEdges t).erase e₃).erase e₁).toList.map fun e₂ ↦
        [(pVar i₀ i s.castSucc e₃, false),
         (NonXorVar.flip i s e₁, false),
         (NonXorVar.flip i s e₂, false)]

/-- **Complete repaired Section 4 Non-XOR CNF formulation** (`main.tex:286-336`):
encodes existence of a common central triangulation `C` at parallel flip distances `≤ d i` from
each input triangulation `T i` (`i : Fin m`, `0 < m`), using shared center variables at step `d i`
(`main.tex:231`), non-crossing clauses, step-0 initialization, persistence + hull-edge bans,
present-to-flip clauses, convex-quad transition clauses, non-convex-quad flip bans, repaired
empty-triangle Clause (5), and `minDistFromCenter` pruning clauses. -/
noncomputable def nonXorCNF {P : Finset Point2D} {m : ℕ}
    (T : Fin m → Triangulation P) (d : Fin m → ℕ) (hm : 0 < m) :
    CNF (NonXorVar P d) :=
  let _ := Classical.decEq (Sym2 P)
  let _ := Classical.decPred (fun e : Sym2 P ↦ e ∈ (T ⟨0, hm⟩).edgeFinset)
  let _ := Classical.decPred (fun e : Sym2 P ↦ e.IsDiag)
  let _ := Classical.decPred (fun e : Sym2 P ↦ IsConvexHullEdge P e)
  let i₀ : Fin m := ⟨0, hm⟩
  -- (A) Initial triangulation at step 0 (`main.tex:293-307`) and diagonal-edge bans at every step.
  let initClauses : CNF (NonXorVar P d) :=
    (List.finRange m).flatMap fun i ↦
      let _ := Classical.decPred (fun e : Sym2 P ↦ e ∈ (T i).edgeFinset)
      (Finset.univ : Finset (Sym2 P)).toList.map fun e ↦
        [(pVar i₀ i ⟨0, Nat.zero_lt_succ _⟩ e, decide (e ∈ (T i).edgeFinset))]
  let diagBanClauses : CNF (NonXorVar P d) :=
    (List.finRange m).flatMap fun i ↦
      (List.finRange (d i + 1)).flatMap fun s ↦
        ((Finset.univ : Finset (Sym2 P)).filter fun e ↦ e.IsDiag).toList.map fun e ↦
          [(pVar i₀ i s e, false)]
  -- (0) Non-crossing clauses (`main.tex:287-291`).
  let nonCrossingClauses : CNF (NonXorVar P d) :=
    let _ := Classical.decRel (fun e₁ e₂ : Sym2 P ↦ PEdgeCross e₁ e₂)
    (List.finRange m).flatMap fun i ↦
      (List.finRange (d i + 1)).flatMap fun s ↦
        (nonDiagEdges P).toList.flatMap fun e₀ ↦
          ((nonDiagEdges P).filter fun e₁ ↦ PEdgeCross e₀ e₁).toList.map fun e₁ ↦
            [(pVar i₀ i s e₀, false), (pVar i₀ i s e₁, false)]
  -- (1) Persistence & hull-edge unflipability (`main.tex:310`).
  let persistClauses : CNF (NonXorVar P d) :=
    (List.finRange m).flatMap fun i ↦
      (List.finRange (d i)).flatMap fun s ↦
        (nonDiagEdges P).toList.map fun e ↦
          [(pVar i₀ i s.castSucc e, false), (NonXorVar.flip i s e, true),
           (pVar i₀ i s.succ e, true)]
  let hullBanClauses : CNF (NonXorVar P d) :=
    (List.finRange m).flatMap fun i ↦
      (List.finRange (d i)).flatMap fun s ↦
        ((nonDiagEdges P).filter fun e ↦ IsConvexHullEdge P e).toList.map fun e ↦
          [(NonXorVar.flip i s e, false)]
  -- (2) Present-to-flip clauses (`main.tex:313`).
  let presentToFlipClauses : CNF (NonXorVar P d) :=
    (List.finRange m).flatMap fun i ↦
      (List.finRange (d i)).flatMap fun s ↦
        (nonDiagEdges P).toList.map fun e ↦
          [(pVar i₀ i s.castSucc e, true), (NonXorVar.flip i s e, false)]
  -- (3) Convex empty quadrilateral transition clauses (`main.tex:316-323`).
  let convexQuadClauses : CNF (NonXorVar P d) :=
    (List.finRange m).flatMap fun i ↦
      (List.finRange (d i)).flatMap fun s ↦
        (Finset.univ : Finset (ConvexEmptyQuad P)).toList.flatMap fun q ↦
          q.diagFinset.toList.map fun e ↦
            Clause.imp
              (q.boundaryEdges.toList.map (pVar i₀ i s.castSucc) ++
                [pVar i₀ i s.castSucc e, NonXorVar.flip i s e])
              (pVar i₀ i s.succ (q.otherDiag e))
  -- (4) Non-convex empty quadrilateral flip-ban clauses (`main.tex:326-331`).
  let nonConvexQuadClauses : CNF (NonXorVar P d) :=
    (List.finRange m).flatMap fun i ↦
      (List.finRange (d i)).flatMap fun s ↦
        (nonConvexSpecs P).toList.map fun p ↦
          ((specBoundaryEdges p.1 p.2).toList.map fun b ↦ (pVar i₀ i s.castSucc b, false)) ++
            [(NonXorVar.flip i s p.2, false)]
  -- (5, repaired) Empty-triangle conflict clauses (`main.tex:332`).
  let emptyTriClauses : CNF (NonXorVar P d) :=
    (List.finRange m).flatMap fun i ↦
      (List.finRange (d i)).flatMap fun s ↦
        (emptyTriangles P).toList.flatMap fun t ↦
          emptyTriConflictClauses i₀ i s t
  -- (6) Reverse-reachability pruning clauses (`main.tex:334`).
  let pruneClauses : CNF (NonXorVar P d) :=
    (List.finRange m).flatMap fun i ↦
      (List.finRange (d i + 1)).flatMap fun s ↦
        let _ := Classical.decPred
          (fun e : Sym2 P ↦ ((d i - s.1 : ℕ) : ℕ∞) < minDistFromCenter T d e)
        ((nonDiagEdges P).filter fun e ↦
            ((d i - s.1 : ℕ) : ℕ∞) < minDistFromCenter T d e).toList.map fun e ↦
          [(pVar i₀ i s e, false)]
  initClauses ++ diagBanClauses ++ nonCrossingClauses ++ persistClauses ++ hullBanClauses ++
    presentToFlipClauses ++ convexQuadClauses ++ nonConvexQuadClauses ++ emptyTriClauses ++
    pruneClauses

/-- Helper: two conflicting flippable quadrilaterals `q₁, q₂` in `T` share an empty facial
triangle `t` whose three edges lie in `T.edgeFinset` and include both `q₁.presentDiag T` and
`q₂.presentDiag T`. -/
private theorem exists_shared_emptyTriangle_of_conflict {P : Finset Point2D}
    (hP : InGeneralPosition P) {T : Triangulation P} {q₁ q₂ : ConvexEmptyQuad P}
    (hq₁ : IsFlippableIn T q₁) (hq₂ : IsFlippableIn T q₂) (hc : QuadsConflictIn T q₁ q₂) :
    ∃ t ∈ emptyTriangles P,
      q₁.presentDiag T ∈ triangleEdges t ∧ q₂.presentDiag T ∈ triangleEdges t ∧
      q₁.presentDiag T ≠ q₂.presentDiag T ∧
      ∃ e₃ ∈ triangleEdges t, e₃ ≠ q₁.presentDiag T ∧ e₃ ≠ q₂.presentDiag T ∧
        e₃ ∈ T.edgeFinset := by
  classical
  have hne : q₁ ≠ q₂ := (quadsConflictIn_iff.mp hc).1
  have hcard : 3 ≤ (q₁.verts ∩ q₂.verts).card :=
    (quadsConflictIn_iff_card_inter_ge_three hP hq₁ hq₂ hne).mp hc
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard
  have ht_sub1 : t ⊆ q₁.verts := ht_sub.trans Finset.inter_subset_left
  have ht_sub2 : t ⊆ q₂.verts := ht_sub.trans Finset.inter_subset_right
  have ht_emp : IsEmptyTriangle P t := by
    rw [isEmptyTriangle_iff]
    let pts : Finset Point2D := t.map ⟨Subtype.val, Subtype.val_injective⟩
    have hpts_sub_q1 : pts ⊆ q₁.points := by
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨x, hx, rfl⟩
      rw [q₁.points_eq]; exact Finset.mem_map.mpr ⟨x, ht_sub1 hx, rfl⟩
    have hpts_sub_P : pts ⊆ P := fun p hp ↦ by
      rcases Finset.mem_map.mp hp with ⟨x, -, rfl⟩; exact x.2
    have hpts_card : pts.card = 3 := by simp [pts, ht_card]
    have hpts_conv : EuclideanGeometry.IsInConvexPosition pts :=
      (q₁.points_eq.symm ▸ q₁.isFourHole.isInConvexPosition).subset hpts_sub_q1
    have hpts_isl : EuclideanGeometry.IsIslandIn P pts := by
      rw [EuclideanGeometry.isIslandIn_iff]
      refine ⟨hpts_sub_P, Set.Subset.antisymm ?_
        (Set.subset_inter (subset_convexHull ℝ _) (Finset.coe_subset.mpr hpts_sub_P))⟩
      rintro p ⟨hpmem, hpP⟩
      rw [Finset.mem_coe] at hpP ⊢
      have hp_q1 : p ∈ q₁.points :=
        (q₁.points_eq.symm ▸ q₁.isFourHole.isIslandIn).mem_of_mem_convexHull hpP
          (convexHull_mono (Finset.coe_subset.mpr hpts_sub_q1) hpmem)
      by_contra hnot
      have hsub_diff : (pts : Set Point2D) ⊆ (q₁.points : Set Point2D) \ {p} := fun x hx ↦
        ⟨hpts_sub_q1 (Finset.mem_coe.mp hx), fun hxp ↦ hnot (hxp ▸ Finset.mem_coe.mp hx)⟩
      exact (EuclideanGeometry.isInConvexPosition_iff.mp
        (q₁.points_eq.symm ▸ q₁.isFourHole.isInConvexPosition) p hp_q1)
        (convexHull_mono hsub_diff hpmem)
    exact EuclideanGeometry.isKHoleIn_iff.mpr ⟨hpts_sub_P, hpts_card, hpts_conv, hpts_isl⟩
  -- Every non-diagonal edge inside `t` is in `T` (otherwise it would be absentDiag of both).
  have htri_in_T : ∀ e ∈ triangleEdges t, e ∈ T.edgeFinset := by
    intro e he
    simp only [triangleEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    by_contra hnot
    have h1 : e = q₁.absentDiag T := by
      have hd1 : q₁.IsDiag e := by
        by_contra hnd1
        have hb1 : e ∈ q₁.boundaryEdges := by
          rw [q₁.mem_boundaryEdges, q₁.isBoundaryEdge_iff]
          exact ⟨he.1, fun v hv ↦ ht_sub1 (he.2 v hv), hnd1⟩
        exact hnot (isFlippableIn_iff.mp hq₁ hb1)
      have hne1 : e ≠ q₁.presentDiag T := fun h ↦ hnot (h ▸ (hq₁.presentDiag_spec hP).2)
      exact (q₁.otherDiag_eq_of_mem_ne hP (hq₁.presentDiag_spec hP).1 hd1 hne1).symm.trans
        (q₁.otherDiag_eq_of_mem_ne hP (hq₁.presentDiag_spec hP).1
          (hq₁.absentDiag_spec hP).1 (hq₁.absentDiag_spec hP).2.2.1)
    have h2 : e = q₂.absentDiag T := by
      have hd2 : q₂.IsDiag e := by
        by_contra hnd2
        have hb2 : e ∈ q₂.boundaryEdges := by
          rw [q₂.mem_boundaryEdges, q₂.isBoundaryEdge_iff]
          exact ⟨he.1, fun v hv ↦ ht_sub2 (he.2 v hv), hnd2⟩
        exact hnot (isFlippableIn_iff.mp hq₂ hb2)
      have hne2 : e ≠ q₂.presentDiag T := fun h ↦ hnot (h ▸ (hq₂.presentDiag_spec hP).2)
      exact (q₂.otherDiag_eq_of_mem_ne hP (hq₂.presentDiag_spec hP).1 hd2 hne2).symm.trans
        (q₂.otherDiag_eq_of_mem_ne hP (hq₂.presentDiag_spec hP).1
          (hq₂.absentDiag_spec hP).1 (hq₂.absentDiag_spec hP).2.2.1)
    exact hne (hq₁.eq_of_absentDiag_eq hP hq₂ (h1.symm.trans h2))
  -- Both `q₁.presentDiag T` and `q₂.presentDiag T` have all endpoints in `t`!
  have hp_in_t : ∀ q : ConvexEmptyQuad P, IsFlippableIn T q → t ⊆ q.verts →
      q.presentDiag T ∈ triangleEdges t := by
    intro q hq hsub
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht_card
    obtain ⟨a, b, c, d, hv, o1, o2, o3, o4⟩ := q.exists_ccw_cycle hP
    obtain ⟨hdf, -⟩ := q.diagFinset_and_boundaryEdges_of_ccw hv o1 o2 o3 o4
    have hmem_or : (a ∈ ({x, y, z} : Finset P) ∧ c ∈ ({x, y, z} : Finset P)) ∨
        (b ∈ ({x, y, z} : Finset P) ∧ d ∈ ({x, y, z} : Finset P)) := by
      by_contra h; push Not at h
      have hsub2 : ({x, y, z} : Finset P) ⊆
          (if a ∈ ({x, y, z} : Finset P) then {a} else {c}) ∪
          (if b ∈ ({x, y, z} : Finset P) then {b} else {d}) := by
        intro p hp
        have hp4 : p = a ∨ p = b ∨ p = c ∨ p = d := by
          have := hv ▸ hsub hp; simpa using this
        rcases hp4 with rfl | rfl | rfl | rfl
        · simp [hp]
        · simp [hp]
        · by_cases ha : a ∈ ({x, y, z} : Finset P)
          · exact absurd hp (h.1 ha)
          · simp [ha]
        · by_cases hb : b ∈ ({x, y, z} : Finset P)
          · exact absurd hp (h.2 hb)
          · simp [hb]
      have hle : ({x, y, z} : Finset P).card ≤ 2 := by
        calc ({x, y, z} : Finset P).card
            ≤ ((if a ∈ ({x, y, z} : Finset P) then ({a} : Finset P) else {c}) ∪
               (if b ∈ ({x, y, z} : Finset P) then ({b} : Finset P) else {d})).card :=
              Finset.card_le_card hsub2
          _ ≤ (if a ∈ ({x, y, z} : Finset P) then ({a} : Finset P) else {c}).card +
              (if b ∈ ({x, y, z} : Finset P) then ({b} : Finset P) else {d}).card :=
            Finset.card_union_le _ _
          _ ≤ 1 + 1 := by split_ifs <;> simp
      have h3 : ({x, y, z} : Finset P).card = 3 := by
        simp [Finset.card_insert_of_notMem, hxy, hxz, hyz]
      omega
    rcases hmem_or with ⟨ha, hc⟩ | ⟨hb, hd⟩
    · have hac_tri : s(a, c) ∈ triangleEdges {x, y, z} := by
        simp only [triangleEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
        exact ⟨fun h ↦ by subst h; simp at o1, fun v hv' ↦ by
          rcases Sym2.mem_iff.mp hv' with rfl | rfl <;> assumption⟩
      have heq := hq.presentDiag_eq hP (by rw [← q.mem_diagFinset, hdf]; simp) (htri_in_T _ hac_tri)
      rwa [heq]
    · have hbd_tri : s(b, d) ∈ triangleEdges {x, y, z} := by
        simp only [triangleEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
        exact ⟨fun h ↦ by subst h; simp at o2, fun v hv' ↦ by
          rcases Sym2.mem_iff.mp hv' with rfl | rfl <;> assumption⟩
      have heq := hq.presentDiag_eq hP (by rw [← q.mem_diagFinset, hdf]; simp) (htri_in_T _ hbd_tri)
      rwa [heq]
  have hp1_t := hp_in_t q₁ hq₁ ht_sub1
  have hp2_t := hp_in_t q₂ hq₂ ht_sub2
  have hp_ne : q₁.presentDiag T ≠ q₂.presentDiag T := fun h ↦
    hne (hq₁.eq_of_presentDiag_eq hP hq₂ h)
  have hcard_tri : (triangleEdges t).card = 3 := card_triangleEdges ht_card
  have hex3 :
      ((triangleEdges t).erase (q₁.presentDiag T) |>.erase (q₂.presentDiag T)).Nonempty := by
    rw [← Finset.card_pos]
    have h1 : ((triangleEdges t).erase (q₁.presentDiag T)).card = 2 := by
      rw [Finset.card_erase_of_mem hp1_t, hcard_tri]
    have h2 : q₂.presentDiag T ∈ (triangleEdges t).erase (q₁.presentDiag T) :=
      Finset.mem_erase.mpr ⟨hp_ne.symm, hp2_t⟩
    rw [Finset.card_erase_of_mem h2, h1]; omega
  obtain ⟨e₃, he₃⟩ := hex3
  rcases Finset.mem_erase.mp he₃ with ⟨hne2, he₃'⟩
  rcases Finset.mem_erase.mp he₃' with ⟨hne1, he₃t⟩
  have ht_mem : t ∈ emptyTriangles P := by
    unfold emptyTriangles
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, ht_card⟩, ht_emp⟩
  exact ⟨t, ht_mem, hp1_t, hp2_t, hp_ne, e₃, he₃t, hne1, hne2, htri_in_T e₃ he₃t⟩

/-- Helper: conversely, if an empty triangle `t` has all three sides in `T.edgeFinset`, and two
flippable quads `q₁, q₂` have distinct present diagonals in `triangleEdges t`, then `q₁` and `q₂`
conflict in `T` (so they cannot both belong to a valid parallel flip). -/
private theorem conflict_of_emptyTriangle_diags {P : Finset Point2D} (hP : InGeneralPosition P)
    {T : Triangulation P} {t : Finset P} (ht : t ∈ emptyTriangles P)
    {q₁ q₂ : ConvexEmptyQuad P} (hq₁ : IsFlippableIn T q₁) (hq₂ : IsFlippableIn T q₂)
    (h1 : q₁.presentDiag T ∈ triangleEdges t) (h2 : q₂.presentDiag T ∈ triangleEdges t)
    (hne_e : q₁.presentDiag T ≠ q₂.presentDiag T)
    (hallT : ∀ e ∈ triangleEdges t, e ∈ T.edgeFinset) :
    QuadsConflictIn T q₁ q₂ := by
  classical
  simp only [emptyTriangles, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and] at ht
  obtain ⟨ht_card, ht_emp⟩ := ht
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht_card
  have hsub_q : ∀ q : ConvexEmptyQuad P, IsFlippableIn T q →
      q.presentDiag T ∈ triangleEdges {x, y, z} → ({x, y, z} : Finset P) ⊆ q.verts := by
    intro q hq hpt
    -- Let `q.presentDiag T = s(u, v)` and let `w` be the 3rd vertex of `{x, y, z}`.
    obtain ⟨u, v, w, huv, huw, hvw, hset, hdiag⟩ :
        ∃ u v w : P, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
          ({x, y, z} : Finset P) = {u, v, w} ∧ q.presentDiag T = s(u, v) := by
      simp only [triangleEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hpt
      generalize hd : q.presentDiag T = e at hpt
      induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := by simpa using hpt.1
      have ha : a ∈ ({x, y, z} : Finset P) := hpt.2 a (by simp)
      have hb : b ∈ ({x, y, z} : Finset P) := hpt.2 b (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
      · exact absurd (ha.trans hb.symm) hab
      · exact ⟨x, y, z, hxy, hxz, hyz, rfl, by rw [ha, hb]⟩
      · exact ⟨x, z, y, hxz, hxy, hyz.symm, by ext p; simp; tauto, by rw [ha, hb]⟩
      · exact ⟨y, x, z, hxy.symm, hyz, hxz, by ext p; simp; tauto, by rw [ha, hb]⟩
      · exact absurd (ha.trans hb.symm) hab
      · exact ⟨y, z, x, hyz, hxy.symm, hxz.symm, by ext p; simp; tauto, by rw [ha, hb]⟩
      · exact ⟨z, x, y, hxz.symm, hyz.symm, hxy, by ext p; simp; tauto, by rw [ha, hb]⟩
      · exact ⟨z, y, x, hyz.symm, hxz.symm, hxy.symm, by ext p; simp; tauto, by rw [ha, hb]⟩
      · exact absurd (ha.trans hb.symm) hab
    rw [hset] at hallT ht_emp ⊢
    obtain ⟨a, b, c, d, hv, o1, o2, o3, o4⟩ := q.exists_ccw_cycle hP
    obtain ⟨hdf, hbe⟩ := q.diagFinset_and_boundaryEdges_of_ccw hv o1 o2 o3 o4
    -- Align `q` so `s(a, c) = s(u, v)` with `a = u, c = v`.
    have halign : ∃ b' d' : P, q.verts = {u, b', v, d'} ∧
        0 < orient2d u.1 b'.1 v.1 ∧ 0 < orient2d b'.1 v.1 d'.1 ∧
        0 < orient2d v.1 d'.1 u.1 ∧ 0 < orient2d d'.1 u.1 b'.1 := by
      have hm : q.presentDiag T = s(a, c) ∨ q.presentDiag T = s(b, d) := by
        have := q.mem_diagFinset.mpr (hq.presentDiag_spec hP).1; rw [hdf] at this; simpa using this
      have hrot : ∃ a₁ b₁ c₁ d₁ : P, q.verts = {a₁, b₁, c₁, d₁} ∧ s(a₁, c₁) = s(u, v) ∧
          0 < orient2d a₁.1 b₁.1 c₁.1 ∧ 0 < orient2d b₁.1 c₁.1 d₁.1 ∧
          0 < orient2d c₁.1 d₁.1 a₁.1 ∧ 0 < orient2d d₁.1 a₁.1 b₁.1 := by
        rcases hm with h | h
        · exact ⟨a, b, c, d, hv, h.symm.trans hdiag, o1, o2, o3, o4⟩
        · refine ⟨b, c, d, a, ?_, h.symm.trans hdiag, o2, o3, o4, o1⟩
          rw [hv]; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      obtain ⟨a₁, b₁, c₁, d₁, hv1, hs1, p1, p2, p3, p4⟩ := hrot
      rcases Sym2.eq_iff.mp hs1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨b₁, d₁, hv1, p1, p2, p3, p4⟩
      · refine ⟨d₁, b₁, ?_, p3, p4, p1, p2⟩
        rw [hv1]; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    obtain ⟨b', d', hv', p1, p2, p3, p4⟩ := halign
    obtain ⟨-, hbe'⟩ := q.diagFinset_and_boundaryEdges_of_ccw hv' p1 p2 p3 p4
    have huwT : s(u, w) ∈ T.edgeFinset := hallT s(u, w) (by
      simp only [triangleEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
      exact ⟨huw, fun r hr ↦ by rcases Sym2.mem_iff.mp hr with rfl | rfl <;> simp⟩)
    have hvwT : s(w, v) ∈ T.edgeFinset := hallT s(w, v) (by
      simp only [triangleEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
      exact ⟨hvw.symm, fun r hr ↦ by rcases Sym2.mem_iff.mp hr with rfl | rfl <;> simp⟩)
    have hisl_q : EuclideanGeometry.IsIslandIn P q.points :=
      q.points_eq.symm ▸ q.isFourHole.isIslandIn
    have hisl_t := (isEmptyTriangle_iff.mp ht_emp).isIslandIn
    have hpts_q : q.points = {u.1, b'.1, v.1, d'.1} := by simp [ConvexEmptyQuad.points_eq, hv']
    have hor := inGeneralPosition_iff_orient2d.mp hP u.1 u.2 v.1 v.2 w.1 w.2
      (fun h ↦ huv (Subtype.ext h)) (fun h ↦ huw (Subtype.ext h)) (fun h ↦ hvw (Subtype.ext h))
    have hw_mem : w ∈ q.verts := by
      rcases lt_or_gt_of_ne hor with hneg | hpos
      · -- `w` is on the `b'`-side (`0 < orient2d u w v`), so `w = b'`.
        have hwb : w = b' := by
          by_cases hm1 : b'.1 ∈ convexHull ℝ ({u.1, w.1, v.1} : Set Point2D)
          · have hsub_t : ({u.1, w.1, v.1} : Set Point2D) ⊆
                (({u, v, w} : Finset P).map ⟨Subtype.val, Subtype.val_injective⟩ : Set Point2D) :=
            by
              intro r hr; simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe,
                Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk] at hr ⊢
              rcases hr with rfl | rfl | rfl
              · exact ⟨u, Or.inl rfl, rfl⟩
              · exact ⟨w, Or.inr (Or.inr rfl), rfl⟩
              · exact ⟨v, Or.inr (Or.inl rfl), rfl⟩
            have hm := hisl_t.mem_of_mem_convexHull b'.2 (convexHull_mono hsub_t hm1)
            simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
              Function.Embedding.coeFn_mk] at hm
            rcases hm with ⟨r, rfl | rfl | rfl, heq⟩
            · rw [← heq] at p1; simp at p1
            · rw [← heq] at p1; simp at p1
            · exact Subtype.ext heq
          · by_cases hm2 : w.1 ∈ convexHull ℝ ({u.1, b'.1, v.1} : Set Point2D)
            · have hsub_q : ({u.1, b'.1, v.1} : Set Point2D) ⊆ (q.points : Set Point2D) := by
                intro r hr; simp only [hpts_q, Finset.coe_insert, Finset.coe_singleton,
                  Set.mem_insert_iff, Set.mem_singleton_iff] at hr ⊢
                rcases hr with rfl | rfl | rfl <;> simp
              have hm := hisl_q.mem_of_mem_convexHull w.2 (convexHull_mono hsub_q hm2)
              simp only [hpts_q, Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h | h | h
              · exact absurd (Subtype.ext h) huw.symm
              · exact Subtype.ext h
              · exact absurd (Subtype.ext h) hvw.symm
              · have : 0 < orient2d u.1 v.1 d'.1 := by rw [orient2d_cyclic]; exact p3
                rw [h] at hneg; linarith
            · exact unique_emptyTriangle_on_side hP hneg (by rw [orient2d_swap_right]; linarith)
                huwT hvwT (isFlippableIn_iff.mp hq (by simp [hbe']))
                (isFlippableIn_iff.mp hq (by simp [hbe'])) hm1 hm2
        rw [hwb, hv']; simp
      · -- `w` is on the `d'`-side (`0 < orient2d v w u`), so `w = d'`.
        have hwd : w = d' := by
          by_cases hm1 : d'.1 ∈ convexHull ℝ ({v.1, w.1, u.1} : Set Point2D)
          · have hsub_t : ({v.1, w.1, u.1} : Set Point2D) ⊆
                (({u, v, w} : Finset P).map ⟨Subtype.val, Subtype.val_injective⟩ : Set Point2D) :=
            by
              intro r hr; simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe,
                Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk] at hr ⊢
              rcases hr with rfl | rfl | rfl
              · exact ⟨v, Or.inr (Or.inl rfl), rfl⟩
              · exact ⟨w, Or.inr (Or.inr rfl), rfl⟩
              · exact ⟨u, Or.inl rfl, rfl⟩
            have hm := hisl_t.mem_of_mem_convexHull d'.2 (convexHull_mono hsub_t hm1)
            simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
              Function.Embedding.coeFn_mk] at hm
            rcases hm with ⟨r, rfl | rfl | rfl, heq⟩
            · rw [← heq] at p3; simp at p3
            · rw [← heq] at p3; simp at p3
            · exact Subtype.ext heq
          · by_cases hm2 : w.1 ∈ convexHull ℝ ({v.1, d'.1, u.1} : Set Point2D)
            · have hsub_q : ({v.1, d'.1, u.1} : Set Point2D) ⊆ (q.points : Set Point2D) := by
                intro r hr; simp only [hpts_q, Finset.coe_insert, Finset.coe_singleton,
                  Set.mem_insert_iff, Set.mem_singleton_iff] at hr ⊢
                rcases hr with rfl | rfl | rfl <;> simp
              have hm := hisl_q.mem_of_mem_convexHull w.2 (convexHull_mono hsub_q hm2)
              simp only [hpts_q, Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h | h | h
              · exact absurd (Subtype.ext h) huw.symm
              · have : orient2d u.1 v.1 b'.1 < 0 := by rw [orient2d_swap_right]; linarith
                rw [h] at hpos; linarith
              · exact absurd (Subtype.ext h) hvw.symm
              · exact Subtype.ext h
            · exact unique_emptyTriangle_on_side hP (by rw [orient2d_swap_left]; linarith)
                (by rw [orient2d_swap_right]; linarith)
                (by simpa [Sym2.eq_swap] using hvwT) (by simpa [Sym2.eq_swap] using huwT)
                (isFlippableIn_iff.mp hq (by simp [hbe']))
                (isFlippableIn_iff.mp hq (by simp [hbe'])) hm1 hm2
        rw [hwd, hv']; simp
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · rw [hv']; simp
    · rw [hv']; simp
    · exact hw_mem
  have hsub1 := hsub_q q₁ hq₁ h1
  have hsub2 := hsub_q q₂ hq₂ h2
  have hne : q₁ ≠ q₂ := fun h ↦ hne_e (h ▸ rfl)
  rw [quadsConflictIn_iff_card_inter_ge_three hP hq₁ hq₂ hne]
  have hsub_inter : ({x, y, z} : Finset P) ⊆ q₁.verts ∩ q₂.verts :=
    Finset.subset_inter hsub1 hsub2
  have hcard3 : ({x, y, z} : Finset P).card = 3 := by
    simp [Finset.card_insert_of_notMem, hxy, hxz, hyz]
  exact hcard3 ▸ Finset.card_le_card hsub_inter

/-- **Soundness and completeness of the Section 4 Non-XOR SAT formulation (`main.tex:217-350`)**:
`nonXorCNF T d hm` is satisfiable iff there exists a common central triangulation `C` reachable
from every input triangulation `T i` in at most `d i` parallel flip rounds. -/
theorem nonXorCNF_satisfiable_iff {P : Finset Point2D} (hP : InGeneralPosition P)
    {m : ℕ} (T : Fin m → Triangulation P) (d : Fin m → ℕ) (hm : 0 < m) :
    (nonXorCNF T d hm).Satisfiable ↔
      ∃ C : Triangulation P, ∀ i : Fin m, ParallelFlipReach hP (d i) (T i) C := by
  classical
  let i₀ : Fin m := ⟨0, hm⟩
  constructor
  · -- Soundness: reconstruct step-by-step triangulations `Ts` along every trajectory `i`.
    rintro ⟨σ, hσ⟩
    simp only [nonXorCNF, CNF.eval_append, Bool.and_eq_true] at hσ
    rcases hσ with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hinit, hdiag⟩, hncr⟩, hpers⟩, hhull⟩, hp2f⟩, hcvx⟩, hncvx⟩, hetri⟩, _⟩
    simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
      Finset.mem_toList, Finset.mem_univ, true_implies, Clause.eval_eq_true_iff, List.mem_cons,
      List.not_mem_nil, or_false, exists_eq_left] at hinit
    simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
      Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, true_implies,
      Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left] at hdiag
    simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
      Finset.mem_toList, Finset.mem_filter, true_implies, Clause.eval_eq_true_iff, List.mem_cons,
      List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at hncr
    simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
      Finset.mem_toList, true_implies, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left] at hpers hp2f
    simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
      Finset.mem_toList, Finset.mem_filter, true_implies, Clause.eval_eq_true_iff, List.mem_cons,
      List.not_mem_nil, or_false, exists_eq_left] at hhull
    simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
      Finset.mem_toList, Finset.mem_univ, true_implies, Clause.eval_imp, List.mem_append,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hcvx
    simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
      Finset.mem_toList, true_implies, Clause.eval_eq_true_iff, List.mem_append, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false] at hncvx
    simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
      Finset.mem_toList, true_implies, emptyTriConflictClauses, Clause.eval_eq_true_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at hetri
    -- Induct on step `s ≤ d i` for each triangulation `i`.
    have hstep_ind : ∀ (i : Fin m) (s : ℕ) (hs : s ≤ d i),
        ∃ Ts : Triangulation P,
          ParallelFlipReach hP s (T i) Ts ∧
          ∀ e : Sym2 P, σ (pVar i₀ i ⟨s, Nat.lt_succ_of_le hs⟩ e) = decide (e ∈ Ts.edgeFinset) := by
      intro i s
      induction s with
      | zero =>
        intro _
        refine ⟨T i, ParallelFlipReach.refl (T i), fun e ↦ ?_⟩
        convert hinit i e
      | succ s ih =>
        intro hs
        obtain ⟨Ts, hTs_r, hTs_e⟩ := ih (Nat.le_of_succ_le hs)
        let st : Fin (d i) := ⟨s, hs⟩
        have hTs_iff : ∀ e : Sym2 P,
            σ (pVar i₀ i st.castSucc e) = true ↔ e ∈ Ts.edgeFinset := by
          intro e
          have heq := hTs_e e
          change σ (pVar i₀ i st.castSucc e) = decide (e ∈ Ts.edgeFinset) at heq
          rw [heq]; simp
        -- Collect all flippable quads of `Ts` whose present diagonal has `flip = true`.
        let F : Finset (ConvexEmptyQuad P) :=
          (flippableQuads Ts).filter fun q ↦ σ (NonXorVar.flip i st (q.presentDiag Ts)) = true
        -- Every flipped edge in `Ts` is the present diagonal of some `q ∈ F`!
        have hflip_in_F : ∀ e ∈ Ts.edgeFinset, σ (NonXorVar.flip i st e) = true →
            ∃ q ∈ F, q.presentDiag Ts = e := by
          intro e heT hfl
          have hnd : e ∈ nonDiagEdges P := by
            simp [nonDiagEdges, Ts.not_isDiag_of_mem heT]
          have hnot_hull : ¬ IsConvexHullEdge P e := by
            intro hch
            have hfalse := hhull i st e ⟨hnd, hch⟩
            exact Bool.noConfusion (hfl.symm.trans hfalse)
          rcases interior_edge_flippable_or_nonConvex hP Ts heT hnot_hull with
            ⟨q, hqfl, hqp⟩ | ⟨q, hqb, hqd⟩
          · exact ⟨q, Finset.mem_filter.mpr ⟨mem_flippableQuads.mpr hqfl, hqp.symm ▸ hfl⟩, hqp⟩
          · exfalso
            have hq_spec : (({q.a, q.b, q.c, q.d} : Finset P), q.internalDiag) ∈
                nonConvexSpecs P := by
              have hab : q.a ≠ q.b := fun h ↦ by have := q.orient_abc; rw [h] at this; simp at this
              have hac : q.a ≠ q.c := fun h ↦ by have := q.orient_abc; rw [h] at this; simp at this
              have hbc : q.b ≠ q.c := fun h ↦ by have := q.orient_abc; rw [h] at this; simp at this
              have hcd : q.c ≠ q.d := fun h ↦ by have := q.orient_cda; rw [h] at this; simp at this
              have hda : q.d ≠ q.a := fun h ↦ by have := q.orient_cda; rw [h] at this; simp at this
              have hbd : q.b ≠ q.d := fun h ↦ by
                have h1 := q.orient_abc; have h2 := q.orient_cda
                rw [h, orient2d_eq_det] at h1; rw [orient2d_eq_det] at h2; linarith
              unfold nonConvexSpecs
              refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, q, rfl, rfl⟩
              · refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
                simp [Finset.card_insert_of_notMem, hab, hac, hda.symm, hbc, hbd, hcd]
              · simp only [nonDiagEdges, Finset.mem_filter, Finset.mem_univ, true_and,
                  NonConvexEmptyQuad.internalDiag_eq, Sym2.mk_isDiag_iff]
                exact hac
            rcases hncvx i st _ hq_spec with ⟨l, hl, hlv⟩
            rcases hl with ⟨b, hb, rfl⟩ | rfl
            · rw [specBoundaryEdges_eq_nonConvex] at hb
              have hbt : σ (pVar i₀ i st.castSucc b) = true := (hTs_iff b).mpr (hqb hb)
              exact Bool.noConfusion (hbt.symm.trans hlv)
            · rw [hqd] at hlv
              exact Bool.noConfusion (hfl.symm.trans hlv)
        have hF_valid : IsValidParallelFlip Ts F := by
          rw [isValidParallelFlip_iff]
          refine ⟨fun q hq ↦ mem_flippableQuads.mp (Finset.mem_filter.mp hq).1,
            fun q₁ hq₁ q₂ hq₂ hc ↦ ?_⟩
          have hfl1 := mem_flippableQuads.mp (Finset.mem_filter.mp hq₁).1
          have hfl2 := mem_flippableQuads.mp (Finset.mem_filter.mp hq₂).1
          have hσ1 : σ (NonXorVar.flip i st (q₁.presentDiag Ts)) = true :=
            (Finset.mem_filter.mp hq₁).2
          have hσ2 : σ (NonXorVar.flip i st (q₂.presentDiag Ts)) = true :=
            (Finset.mem_filter.mp hq₂).2
          obtain ⟨t, ht_emp, hp1t, hp2t, hp_ne, e₃, he3t, hne1, hne2, he3T⟩ :=
            exists_shared_emptyTriangle_of_conflict hP hfl1 hfl2 hc
          let _ : DecidableEq (Sym2 P) := Classical.decEq (Sym2 P)
          have hcl := hetri i st t ht_emp e₃ he3t (q₁.presentDiag Ts)
            (Finset.mem_erase.mpr ⟨hne1.symm, hp1t⟩) (q₂.presentDiag Ts)
            (Finset.mem_erase.mpr ⟨hp_ne.symm, Finset.mem_erase.mpr ⟨hne2.symm, hp2t⟩⟩)
          rcases hcl with h1 | h2 | h3
          · exact Bool.noConfusion (((hTs_iff e₃).mpr he3T).symm.trans h1)
          · exact Bool.noConfusion (hσ1.symm.trans h2)
          · exact Bool.noConfusion (hσ2.symm.trans h3)
        let Ts' := applyParallelFlip hP Ts F hF_valid
        -- Show every edge of `Ts'` is assigned `true` at step `s + 1`.
        have hsub_next : ∀ e ∈ Ts'.edgeFinset, σ (pVar i₀ i st.succ e) = true := by
          intro e he
          rw [applyParallelFlip_edgeFinset] at he
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image] at he
          rcases he with ⟨heT, hnot_fl⟩ | ⟨q, hqF, rfl⟩
          · have hnd : e ∈ nonDiagEdges P := by simp [nonDiagEdges, Ts.not_isDiag_of_mem heT]
            rcases hpers i st e hnd with h1 | h2 | h3
            · exact absurd ((hTs_iff e).mpr heT) (by simp [i₀, h1])
            · obtain ⟨q, hqF, hqp⟩ := hflip_in_F e heT h2
              exact absurd ⟨q, hqF, hqp⟩ hnot_fl
            · exact h3
          · have hqfl := hF_valid.flippable hqF
            have hσq : σ (NonXorVar.flip i st (q.presentDiag Ts)) = true :=
              (Finset.mem_filter.mp hqF).2
            have hpres := hqfl.presentDiag_spec hP
            have hstep := hcvx i st q (q.presentDiag Ts) (q.mem_diagFinset.mpr hpres.1)
            have habs_eq : q.absentDiag Ts = q.otherDiag (q.presentDiag Ts) :=
              (q.otherDiag_eq_of_mem_ne hP hpres.1 (hqfl.absentDiag_spec hP).1
                (hqfl.absentDiag_spec hP).2.2.1).symm
            rw [habs_eq]
            exact hstep fun v hv ↦ by
              rcases hv with ⟨b, hb, rfl⟩ | rfl | rfl
              · exact (hTs_iff b).mpr (isFlippableIn_iff.mp hqfl hb)
              · exact (hTs_iff _).mpr hpres.2
              · exact hσq
        -- Build the crossing-free graph `G` of all edges assigned `true` at step `s + 1`, and use
        -- maximality of `Ts'` to deduce exact equality `G = Ts'.graph`!
        let G : SimpleGraph P :=
          { Adj := fun a b ↦ a ≠ b ∧ σ (pVar i₀ i st.succ s(a, b)) = true
            symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
            loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
        have hle : Ts'.graph ≤ G := fun a b hab ↦
          ⟨Ts'.graph.ne_of_adj hab, hsub_next s(a, b) (Ts'.mem_edgeFinset.mpr hab)⟩
        have hGCF : IsCrossingFree P G := by
          rw [isCrossingFree_iff_not_edgeCross hP]
          intro e₁ he₁ e₂ he₂ hcr
          induction e₁ using Sym2.ind with | _ a b =>
          induction e₂ using Sym2.ind with | _ c d =>
          have hnd1 : s(a, b) ∈ nonDiagEdges P := by simp [nonDiagEdges, he₁.1]
          have hnd2 : s(c, d) ∈ nonDiagEdges P := by simp [nonDiagEdges, he₂.1]
          rcases hncr i st.succ s(a, b) hnd1 s(c, d) ⟨hnd2, hcr⟩ with h1 | h2
          · exact Bool.noConfusion (he₁.2.symm.trans h1)
          · exact Bool.noConfusion (he₂.2.symm.trans h2)
        have hGeq : G = Ts'.graph := Ts'.maximal G hle hGCF
        refine ⟨Ts', hTs_r.trans (parallelFlipReach_one_iff.mpr
          (parallelFlipStep_iff.mpr ⟨F, hF_valid, rfl⟩)), fun e ↦ ?_⟩
        change σ (pVar i₀ i st.succ e) = decide (e ∈ Ts'.edgeFinset)
        by_cases hde : e.IsDiag
        · have hfalse := hdiag i st.succ e hde
          have hnot : e ∉ Ts'.edgeFinset := fun h ↦ Ts'.not_isDiag_of_mem h hde
          simp [i₀, hfalse, hnot]
        · induction e using Sym2.ind with | _ a b =>
          have hab : a ≠ b := by simpa using hde
          have hiff : σ (pVar i₀ i st.succ s(a, b)) = true ↔ s(a, b) ∈ Ts'.edgeFinset := by
            rw [Ts'.mem_edgeFinset, ← hGeq]
            exact ⟨fun h ↦ ⟨hab, h⟩, fun h ↦ h.2⟩
          cases hval : σ (pVar i₀ i st.succ s(a, b))
          · have hnot : s(a, b) ∉ Ts'.edgeFinset := fun h ↦ by
              have := hiff.mpr h; rw [hval] at this; exact Bool.noConfusion this
            simp [hnot]
          · simp [hiff.mp hval]
    -- All trajectories terminate at the SAME center triangulation `C = C i₀` (shared `pVar`)!
    obtain ⟨C, hC0_r, hC0_e⟩ := hstep_ind i₀ (d i₀) le_rfl
    refine ⟨C, fun i ↦ ?_⟩
    obtain ⟨Ci, hCi_r, hCi_e⟩ := hstep_ind i (d i) le_rfl
    have hCi_eq : Ci = C := by
      apply Triangulation.edgeFinset_ext
      ext e
      have h1 := hCi_e e
      have h2 := hC0_e e
      simp only [pVar, ↓reduceIte] at h1 h2
      have hdec : decide (e ∈ Ci.edgeFinset) = decide (e ∈ C.edgeFinset) := h1.symm.trans h2
      simpa using hdec
    rwa [← hCi_eq]
  · -- Completeness: given a common center `C`, extract trajectories and build `σ`.
    rintro ⟨C, hC⟩
    have hex_seq : ∀ i : Fin m,
        ∃ (seq : Fin (d i + 1) → Triangulation P)
          (flips : Fin (d i) → Finset (ConvexEmptyQuad P))
          (hvalid : ∀ s : Fin (d i), IsValidParallelFlip (seq s.castSucc) (flips s)),
          seq ⟨0, Nat.zero_lt_succ _⟩ = T i ∧
          seq ⟨d i, Nat.lt_succ_self _⟩ = C ∧
          ∀ s : Fin (d i),
            applyParallelFlip hP (seq s.castSucc) (flips s) (hvalid s) = seq s.succ := by
      intro i
      have hgen : ∀ (k : ℕ) (T₁ T₂ : Triangulation P), ParallelFlipReach hP k T₁ T₂ →
          ∃ (seq : Fin (k + 1) → Triangulation P)
            (flips : Fin k → Finset (ConvexEmptyQuad P))
            (hvalid : ∀ s : Fin k, IsValidParallelFlip (seq s.castSucc) (flips s)),
            seq ⟨0, Nat.zero_lt_succ _⟩ = T₁ ∧
            seq ⟨k, Nat.lt_succ_self _⟩ = T₂ ∧
            ∀ s : Fin k,
              applyParallelFlip hP (seq s.castSucc) (flips s) (hvalid s) = seq s.succ := by
        intro k
        induction k with
        | zero =>
          intro T₁ T₂ h
          cases h with
          | refl =>
            exact ⟨fun _ ↦ T₁, fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s, rfl, rfl,
              fun s ↦ Fin.elim0 s⟩
        | succ k ih =>
          intro T₁ T₂ h
          cases h with
          | step hstep hrest =>
            obtain ⟨F₀, hF₀, rfl⟩ := parallelFlipStep_iff.mp hstep
            obtain ⟨seq', flips', hvalid', h0', hk', hstep'⟩ := ih _ _ hrest
            let seq : Fin (k + 2) → Triangulation P := Fin.cons T₁ seq'
            let flips : Fin (k + 1) → Finset (ConvexEmptyQuad P) := Fin.cons F₀ flips'
            have hvalid : ∀ s : Fin (k + 1), IsValidParallelFlip (seq s.castSucc) (flips s) := by
              intro s
              refine Fin.cases ?_ (fun j ↦ ?_) s
              · simpa [seq, flips] using hF₀
              · simpa [seq, flips] using hvalid' j
            have hk_eq : seq ⟨k + 1, Nat.lt_succ_self _⟩ = T₂ := by
              change Fin.cons (α := fun _ ↦ Triangulation P) T₁ seq'
                (Fin.succ ⟨k, Nat.lt_succ_self k⟩) = T₂
              rw [Fin.cons_succ]; exact hk'
            refine ⟨seq, flips, hvalid, rfl, hk_eq, fun s ↦ ?_⟩
            refine Fin.cases ?_ (fun j ↦ ?_) s
            · simpa [seq, flips] using h0'.symm
            · simpa [seq, flips] using hstep' j
      exact hgen (d i) (T i) C (hC i)
    let seq : ∀ i : Fin m, Fin (d i + 1) → Triangulation P := fun i ↦ (hex_seq i).choose
    let flips : ∀ i : Fin m, Fin (d i) → Finset (ConvexEmptyQuad P) :=
      fun i ↦ (hex_seq i).choose_spec.choose
    have hvalid : ∀ (i : Fin m) (s : Fin (d i)),
        IsValidParallelFlip (seq i s.castSucc) (flips i s) :=
      fun i ↦ (hex_seq i).choose_spec.choose_spec.choose
    have hseq0 : ∀ i, seq i ⟨0, Nat.zero_lt_succ _⟩ = T i :=
      fun i ↦ (hex_seq i).choose_spec.choose_spec.choose_spec.1
    have hseqC : ∀ i, seq i ⟨d i, Nat.lt_succ_self _⟩ = C :=
      fun i ↦ (hex_seq i).choose_spec.choose_spec.choose_spec.2.1
    have hseq_step : ∀ (i : Fin m) (s : Fin (d i)),
        applyParallelFlip hP (seq i s.castSucc) (flips i s) (hvalid i s) = seq i s.succ :=
      fun i ↦ (hex_seq i).choose_spec.choose_spec.choose_spec.2.2
    -- Note `seq i s` reaches `C` in `d i - s` steps!
    have hseq_rem : ∀ (i : Fin m) (s : Fin (d i + 1)),
        ParallelFlipReach hP (d i - s.1) (seq i s) C := by
      intro i s
      have hgen : ∀ (r : ℕ) (s : Fin (d i + 1)), d i - s.1 = r →
          ParallelFlipReach hP r (seq i s) C := by
        intro r
        induction r with
        | zero =>
          intro s hs
          have hlt := s.2
          have hsd : s = ⟨d i, Nat.lt_succ_self _⟩ := Fin.ext (show s.1 = d i by omega)
          rw [hsd, hseqC i]
          exact ParallelFlipReach.refl C
        | succ r ih =>
          intro s hs
          let st : Fin (d i) := ⟨s.1, by omega⟩
          have hst_cast : st.castSucc = s := Fin.ext rfl
          have hstep : ParallelFlipStep hP (seq i s) (seq i st.succ) := by
            rw [← hst_cast]
            exact parallelFlipStep_iff.mpr ⟨flips i st, hvalid i st, hseq_step i st⟩
          exact ParallelFlipReach.step hstep (ih st.succ (by simp [st]; omega))
      exact hgen (d i - s.1) s rfl
    let σ : NonXorVar P d → Bool
      | NonXorVar.edge i s e => decide (e ∈ (seq i s).edgeFinset)
      | NonXorVar.flip i s e => decide (∃ q ∈ flips i s, q.presentDiag (seq i s.castSucc) = e)
    have hσ_pVar : ∀ (i : Fin m) (s : Fin (d i + 1)) (e : Sym2 P),
        σ (pVar i₀ i s e) = decide (e ∈ (seq i s).edgeFinset) := by
      intro i s e
      unfold pVar
      split_ifs with h
      · have hs : s = ⟨d i, Nat.lt_succ_self _⟩ := Fin.ext h
        rw [hs, hseqC i]; simp [σ, hseqC i₀]
      · rfl
    refine ⟨σ, ?_⟩
    simp only [nonXorCNF, CNF.eval_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · -- (A1) initClauses
      simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
        Finset.mem_toList, Finset.mem_univ, true_implies, Clause.eval_eq_true_iff, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_left]
      intro i e
      rw [hσ_pVar, hseq0 i]
      exact decide_eq_decide.mpr Iff.rfl
    · -- (A2) diagBanClauses
      simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
        Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, true_implies,
        Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
      intro i s e hde
      rw [hσ_pVar]
      have hnot : e ∉ (seq i s).edgeFinset := fun h ↦ (seq i s).not_isDiag_of_mem h hde
      simp [hnot]
    · -- (0) nonCrossingClauses
      simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
        Finset.mem_toList, Finset.mem_filter, true_implies, Clause.eval_eq_true_iff, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      intro i s e₀ _ e₁ ⟨_, hcr⟩
      rw [hσ_pVar, hσ_pVar]
      by_cases h0 : e₀ ∈ (seq i s).edgeFinset
      · right
        have h1 : e₁ ∉ (seq i s).edgeFinset := fun h1 ↦
          (isCrossingFree_iff_not_edgeCross hP).mp (seq i s).crossingFree
            e₀ ((seq i s).mem_edgeFinset.mp h0) e₁ ((seq i s).mem_edgeFinset.mp h1) hcr
        simp [h1]
      · left; simp [h0]
    · -- (1a) persistClauses
      simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
        Finset.mem_toList, true_implies, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil,
        or_false, exists_eq_or_imp, exists_eq_left]
      intro i s e _
      rw [hσ_pVar, hσ_pVar]
      by_cases he : e ∈ (seq i s.castSucc).edgeFinset
      · by_cases hfl : ∃ q ∈ flips i s, q.presentDiag (seq i s.castSucc) = e
        · right; left; simp [σ, hfl]
        · right; right
          have hmem : e ∈ (seq i s.succ).edgeFinset := by
            rw [← hseq_step i s, applyParallelFlip_edgeFinset, Finset.mem_union, Finset.mem_sdiff]
            exact Or.inl ⟨he, by simpa [Finset.mem_image] using hfl⟩
          simp [hmem]
      · left; simp [he]
    · -- (1b) hullBanClauses
      simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
        Finset.mem_toList, Finset.mem_filter, true_implies, Clause.eval_eq_true_iff, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_left]
      intro i s e ⟨_, hch⟩
      simp only [σ, decide_eq_false_iff_not, not_exists, not_and]
      intro q hqF hqp
      exact hch.not_isDiag q (hqp ▸ ((hvalid i s).flippable hqF).presentDiag_spec hP).1
    · -- (2) presentToFlipClauses
      simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
        Finset.mem_toList, true_implies, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil,
        or_false, exists_eq_or_imp, exists_eq_left]
      intro i s e _
      rw [hσ_pVar]
      by_cases he : e ∈ (seq i s.castSucc).edgeFinset
      · left; simp [he]
      · right
        simp only [σ, decide_eq_false_iff_not, not_exists, not_and]
        intro q hqF hqp
        exact he (hqp ▸ ((hvalid i s).flippable hqF).presentDiag_spec hP).2
    · -- (3) convexQuadClauses
      simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
        Finset.mem_toList, Finset.mem_univ, true_implies, Clause.eval_imp, List.mem_append,
        List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      intro i s q e heD hhyps
      have hqb : IsFlippableIn (seq i s.castSucc) q := isFlippableIn_iff.mpr fun b hb ↦ by
        have hσb := hhyps (pVar i₀ i s.castSucc b) (Or.inl ⟨b, hb, rfl⟩)
        rw [hσ_pVar] at hσb; exact of_decide_eq_true hσb
      have heT : e ∈ (seq i s.castSucc).edgeFinset := by
        have hσe := hhyps (pVar i₀ i s.castSucc e) (Or.inr (Or.inl rfl))
        rw [hσ_pVar] at hσe; exact of_decide_eq_true hσe
      have hfl : ∃ q' ∈ flips i s, q'.presentDiag (seq i s.castSucc) = e := by
        have hσf := hhyps (NonXorVar.flip i s e) (Or.inr (Or.inr rfl))
        exact of_decide_eq_true hσf
      obtain ⟨q', hq'F, hq'p⟩ := hfl
      have hqp : q.presentDiag (seq i s.castSucc) = e :=
        hqb.presentDiag_eq hP (q.mem_diagFinset.mp heD) heT
      have hqq' : q' = q := ((hvalid i s).flippable hq'F).eq_of_presentDiag_eq hP hqb
        (hq'p.trans hqp.symm)
      rw [hσ_pVar]
      have hmem : q.otherDiag e ∈ (seq i s.succ).edgeFinset := by
        rw [← hseq_step i s, applyParallelFlip_edgeFinset]
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hqq' ▸ hq'F, ?_⟩)
        rw [← hqp]
        exact (q.otherDiag_eq_of_mem_ne hP (hqb.presentDiag_spec hP).1
          (hqb.absentDiag_spec hP).1 (hqb.absentDiag_spec hP).2.2.1).symm
      simp [hmem]
    · -- (4) nonConvexQuadClauses
      simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
        Finset.mem_toList, true_implies, Clause.eval_eq_true_iff, List.mem_append, List.mem_map,
        List.mem_cons, List.not_mem_nil, or_false]
      intro i s p hp
      simp only [nonConvexSpecs, Finset.mem_filter] at hp
      obtain ⟨q, hqs, hqd⟩ := hp.2
      by_cases hqb : q.boundaryEdges ⊆ (seq i s.castSucc).edgeFinset
      · refine ⟨(NonXorVar.flip i s p.2, false), Or.inr rfl, ?_⟩
        simp only [σ, decide_eq_false_iff_not, not_exists, not_and]
        intro c hcF hcp
        have hcfl := (hvalid i s).flippable hcF
        have hdiagT : q.internalDiag ∈ (seq i s.castSucc).edgeFinset :=
          hqd ▸ hcp ▸ (hcfl.presentDiag_spec hP).2
        exact nonConvexEmptyQuad_not_flippable hP q hqb hdiagT c hcfl (hcp.trans hqd.symm)
      · rw [Finset.not_subset] at hqb
        obtain ⟨b, hbq, hbnot⟩ := hqb
        have hb_spec : b ∈ specBoundaryEdges p.1 p.2 := by
          rw [← hqs, ← hqd, specBoundaryEdges_eq_nonConvex]; exact hbq
        refine ⟨(pVar i₀ i s.castSucc b, false), Or.inl ⟨b, hb_spec, rfl⟩, ?_⟩
        rw [hσ_pVar]; simp [hbnot]
    · -- (5) emptyTriClauses (repaired empty-triangle conflict clauses)
      simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
        Finset.mem_toList, true_implies, emptyTriConflictClauses, Clause.eval_eq_true_iff,
        List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      intro i s t ht e₃ he3 e₁ he1 e₂ he2
      rw [hσ_pVar]
      by_cases h3 : e₃ ∈ (seq i s.castSucc).edgeFinset
      · by_cases h1 : ∃ q₁ ∈ flips i s, q₁.presentDiag (seq i s.castSucc) = e₁
        · by_cases h2 : ∃ q₂ ∈ flips i s, q₂.presentDiag (seq i s.castSucc) = e₂
          · exfalso
            let _ : DecidableEq (Sym2 P) := Classical.decEq (Sym2 P)
            obtain ⟨q₁, hq1F, hq1p⟩ := h1
            obtain ⟨q₂, hq2F, hq2p⟩ := h2
            have he1t : e₁ ∈ triangleEdges t := (Finset.mem_erase.mp he1).2
            have he2t : e₂ ∈ triangleEdges t := (Finset.mem_erase.mp (Finset.mem_erase.mp he2).2).2
            have hne12 : e₁ ≠ e₂ := (Finset.mem_erase.mp he2).1.symm
            have hne13 : e₁ ≠ e₃ := (Finset.mem_erase.mp he1).1
            have hne23 : e₂ ≠ e₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp he2).2).1
            have hallT : ∀ e ∈ triangleEdges t, e ∈ (seq i s.castSucc).edgeFinset := by
              intro e he
              have ht_card : t.card = 3 := by
                simp only [emptyTriangles, Finset.mem_filter, Finset.mem_powersetCard] at ht
                exact ht.1.2
              have hcard_tri : (triangleEdges t).card = 3 := card_triangleEdges ht_card
              have htri_eq : triangleEdges t = {e₁, e₂, e₃} := by
                symm
                apply Finset.eq_of_subset_of_card_le
                · intro x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;> assumption
                · rw [hcard_tri]
                  simp [Finset.card_insert_of_notMem, hne12, hne13, hne23]
              rw [htri_eq] at he
              simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl
              · exact hq1p ▸ ((hvalid i s).flippable hq1F).presentDiag_spec hP |>.2
              · exact hq2p ▸ ((hvalid i s).flippable hq2F).presentDiag_spec hP |>.2
              · exact h3
            exact (hvalid i s).noConflict hq1F hq2F
              (conflict_of_emptyTriangle_diags hP ht ((hvalid i s).flippable hq1F)
                ((hvalid i s).flippable hq2F) (hq1p ▸ he1t) (hq2p ▸ he2t)
                (hq1p ▸ hq2p ▸ hne12) hallT)
          · right; right; simp [σ, h2]
        · right; left; simp [σ, h1]
      · left; simp [h3]
    · -- (6) pruneClauses
      simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
        Finset.mem_toList, Finset.mem_filter, true_implies, Clause.eval_eq_true_iff, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_left]
      intro i s e ⟨_, hlt⟩
      rw [hσ_pVar]
      have hnot : e ∉ (seq i s).edgeFinset := fun he ↦
        not_le_of_gt hlt (minDistFromCenter_le_of_parallelFlipReach hP hC (hseq_rem i s) e he)
      simp [hnot]

private theorem length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  rw [List.length_flatMap]
  calc (l.map fun x ↦ (f x).length).sum
      ≤ (l.map fun _ ↦ B).sum := List.sum_le_sum fun x hx ↦ hB x hx
    _ = l.length * B := by rw [List.map_const', List.sum_replicate, smul_eq_mul]

/-- **Explicit polynomial clause-count bound (`main.tex:290-335`)** for `nonXorCNF`:
every clause block scales polynomially in `n = P.card` and `∑ i, (d i + 1)`. -/
theorem nonXorCNF_length_le {P : Finset Point2D} (hP : InGeneralPosition P) {m : ℕ}
    (T : Fin m → Triangulation P) (d : Fin m → ℕ) (hm : 0 < m) :
    (nonXorCNF T d hm).length ≤
      m * Fintype.card (Sym2 P) +
      (∑ i : Fin m, (d i + 1)) * (Fintype.card (Sym2 P) + (P.card.choose 2) ^ 2 +
        P.card.choose 2) +
      (∑ i : Fin m, d i) * (3 * P.card.choose 2 + 2 * P.card.choose 4 +
        P.card.choose 4 * P.card.choose 2 + 6 * P.card.choose 3) := by
  classical
  have hfin_sum : ∀ f : Fin m → ℕ, ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
    intro f; rw [Fin.sum_univ_def]
  have hcard_nd : (nonDiagEdges P).card = P.card.choose 2 := card_nonDiagEdges P
  have hcard_cvx : Fintype.card (ConvexEmptyQuad P) ≤ P.card.choose 4 :=
    card_convexEmptyQuad_le_choose_four P
  have hcard_ncvx : (nonConvexSpecs P).card ≤ P.card.choose 4 * P.card.choose 2 := by
    calc (nonConvexSpecs P).card
        ≤ ((Finset.univ.powersetCard 4 : Finset (Finset P)) ×ˢ nonDiagEdges P).card :=
          Finset.card_filter_le _ _
      _ = P.card.choose 4 * P.card.choose 2 := by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe,
            hcard_nd]
  have hcard_et : (emptyTriangles P).card ≤ P.card.choose 3 := by
    calc (emptyTriangles P).card
        ≤ (Finset.univ.powersetCard 3 : Finset (Finset P)).card := Finset.card_filter_le _ _
      _ = P.card.choose 3 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
  have het_len : ∀ (i₀ i : Fin m) (s : Fin (d i)) (t : Finset P), t ∈ emptyTriangles P →
      (emptyTriConflictClauses i₀ i s t).length ≤ 6 := by
    intro i₀ i s t ht
    let _ : DecidableEq (Sym2 P) := Classical.decEq (Sym2 P)
    have ht_card : t.card = 3 := by
      simp only [emptyTriangles, Finset.mem_filter, Finset.mem_powersetCard] at ht; exact ht.1.2
    have htri_le : (triangleEdges t).card ≤ 3 := (card_triangleEdges ht_card).le
    unfold emptyTriConflictClauses
    refine (length_flatMap_le _ _ 2 fun e₃ he₃ ↦ ?_).trans ?_
    · have h1 : ((triangleEdges t).erase e₃).card ≤ 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_toList.mp he₃)]; omega
      refine (length_flatMap_le _ _ 1 fun e₁ he₁ ↦ ?_).trans ?_
      · rw [List.length_map, Finset.length_toList,
          Finset.card_erase_of_mem (Finset.mem_toList.mp he₁)]; omega
      · rw [Finset.length_toList]; omega
    · rw [Finset.length_toList]; omega
  unfold nonXorCNF
  simp only [List.length_append]
  have hstep_sum : ∀ {α : Type} (B : ℕ) (f : Fin m → ℕ)
      (g : (i : Fin m) → Fin (f i) → List α),
      (∀ i s, (g i s).length ≤ B) →
      ((List.finRange m).flatMap fun i ↦ (List.finRange (f i)).flatMap (g i)).length ≤
        (∑ i : Fin m, f i) * B := by
    intro α B f g hg
    rw [List.length_flatMap, hfin_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine (length_flatMap_le _ _ B fun s _ ↦ hg i s).trans (by simp)
  have hsum_eq :
      m * Fintype.card (Sym2 P) +
      (∑ i : Fin m, (d i + 1)) * Fintype.card (Sym2 P) +
      (∑ i : Fin m, (d i + 1)) * (P.card.choose 2) ^ 2 +
      (∑ i : Fin m, d i) * P.card.choose 2 +
      (∑ i : Fin m, d i) * P.card.choose 2 +
      (∑ i : Fin m, d i) * P.card.choose 2 +
      (∑ i : Fin m, d i) * (2 * P.card.choose 4) +
      (∑ i : Fin m, d i) * (P.card.choose 4 * P.card.choose 2) +
      (∑ i : Fin m, d i) * (6 * P.card.choose 3) +
      (∑ i : Fin m, (d i + 1)) * P.card.choose 2 =
      m * Fintype.card (Sym2 P) +
      (∑ i : Fin m, (d i + 1)) * (Fintype.card (Sym2 P) + (P.card.choose 2) ^ 2 +
        P.card.choose 2) +
      (∑ i : Fin m, d i) * (3 * P.card.choose 2 + 2 * P.card.choose 4 +
        P.card.choose 4 * P.card.choose 2 + 6 * P.card.choose 3) := by
    ring
  rw [← hsum_eq]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_
  · refine (length_flatMap_le _ _ (Fintype.card (Sym2 P)) fun i _ ↦ ?_).trans (by simp)
    rw [List.length_map, Finset.length_toList, Finset.card_univ]
  · exact hstep_sum _ (fun i ↦ d i + 1) _ fun i s ↦ by
      rw [List.length_map, Finset.length_toList]
      exact (@Finset.card_filter_le _ _ _ (Classical.decPred _)).trans (by simp)
  · exact hstep_sum _ (fun i ↦ d i + 1) _ fun i s ↦ by
      refine (length_flatMap_le _ _ (P.card.choose 2) fun e₀ _ ↦ ?_).trans
        (by rw [Finset.length_toList, hcard_nd, sq])
      rw [List.length_map, Finset.length_toList]
      exact (Finset.card_filter_le _ _).trans (le_of_eq hcard_nd)
  · exact hstep_sum _ d _ fun i s ↦ by rw [List.length_map, Finset.length_toList, hcard_nd]
  · exact hstep_sum _ d _ fun i s ↦ by
      rw [List.length_map, Finset.length_toList]
      exact (Finset.card_filter_le _ _).trans (le_of_eq hcard_nd)
  · exact hstep_sum _ d _ fun i s ↦ by rw [List.length_map, Finset.length_toList, hcard_nd]
  · exact hstep_sum _ d _ fun i s ↦ by
      refine (length_flatMap_le _ _ 2 fun q _ ↦ ?_).trans
        (by rw [Finset.length_toList, Finset.card_univ]; omega)
      rw [List.length_map, Finset.length_toList]
      obtain ⟨a, b, c, d', hv, o1, o2, o3, o4⟩ := q.exists_ccw_cycle hP
      obtain ⟨hdf, -⟩ := q.diagFinset_and_boundaryEdges_of_ccw hv o1 o2 o3 o4
      rw [hdf]
      exact (Finset.card_insert_le _ _).trans (by simp)
  · exact hstep_sum _ d _ fun i s ↦ by rw [List.length_map, Finset.length_toList]; exact hcard_ncvx
  · exact hstep_sum _ d _ fun i s ↦ by
      refine (length_flatMap_le _ _ 6 fun t ht ↦
        het_len ⟨0, hm⟩ i s t (Finset.mem_toList.mp ht)).trans ?_
      rw [Finset.length_toList]; omega
  · exact hstep_sum _ (fun i ↦ d i + 1) _ fun i s ↦ by
      rw [List.length_map, Finset.length_toList]
      exact (@Finset.card_filter_le _ _ _ (Classical.decPred _)).trans (le_of_eq hcard_nd)

/-- Non-degenerate joint-hypothesis witness for `nonXorCNF`: on the 6-point convex hexagon `hexPts`,
`![hexTriFan0, hexTriFan0]` is satisfiable at `d = ![1, 1]`, while `![hexTriFan0, hexTriFan1]` is
unsatisfiable at `d = ![1, 1]`. -/
theorem nonXorCNF_hex_witness :
    (nonXorCNF ![hexTriFan0, hexTriFan0] ![1, 1] (by norm_num)).Satisfiable ∧
      ¬ (nonXorCNF ![hexTriFan0, hexTriFan1] ![1, 1] (by norm_num)).Satisfiable := by
  rw [nonXorCNF_satisfiable_iff hexPts_inGeneralPosition,
    nonXorCNF_satisfiable_iff hexPts_inGeneralPosition]
  refine ⟨⟨hexTriFan0, fun i ↦ ?_⟩, ?_⟩
  · fin_cases i
    · exact parallelFlipReach_one_iff.mpr
        (parallelFlipStep_refl hexPts_inGeneralPosition hexTriFan0)
    · exact parallelFlipReach_one_iff.mpr
        (parallelFlipStep_refl hexPts_inGeneralPosition hexTriFan0)
  · rintro ⟨C, hC⟩
    refine (conflictOnlyTwoSAT_hex_counterexample
      (fun q ↦ (q.diagFinset.toList.head? |>.getD s(hexEquiv 0, hexEquiv 0)))).2
      ⟨C, fun i ↦ ?_⟩
    fin_cases i
    · simpa using hC 0
    · simpa using hC 1

end Papers.arxiv_2603_22456
