module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.IsolatedSCCSteps
import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 3c Word-RAM Steps (Phases 3c & 5): Cactus Cycle Labeling & Sink-Cycle Selection

Implements and certifies `labelCactusCycProg` (`O(Q.n + Q.m)` DFS-tree cactus cycle ID labeling)
and `findSinkCycProg` (`O(Q.m)` sink-cycle selection maximizing `T.tin (T.hiEp b)`).
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Subprogram 4: DFS-tree cactus cycle labeling (`labelCactusCycProg`) -/

/-- Set of non-root vertices `v` whose unique outgoing back-edge in the cactus is `b`. -/
@[expose] noncomputable def cactusUpVerts {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (htriv : ∀ x y, Q.ThreeEdgeConn x y → x = y) (T : DFSTree Q)
    (b : Fin Q.m) : Finset (Fin Q.n) := by
  classical
  exact Finset.univ.filter fun v => ∃ hv : v ≠ T.root, cactusUpBack h2 htriv T v hv = b

theorem mem_cactusUpVerts_iff {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (htriv : ∀ x y, Q.ThreeEdgeConn x y → x = y) (T : DFSTree Q)
    (b : Fin Q.m) (v : Fin Q.n) :
    v ∈ cactusUpVerts h2 htriv T b ↔ ∃ hv : v ≠ T.root, cactusUpBack h2 htriv T v hv = b := by
  simp [cactusUpVerts]

/-- In a cactus `Q` with DFS tree `T`, a vertex `v` belongs to `cactusUpVerts b` (`¬T.IsTreeEdge b`)
iff `T.loEp b ∈ T.subtree v` and `T.tin (T.hiEp b) < T.tin v`. -/
theorem mem_cactusUpVerts_iff_subtree {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (htriv : ∀ x y, Q.ThreeEdgeConn x y → x = y) (T : DFSTree Q)
    {b : Fin Q.m} (hnt : ¬T.IsTreeEdge b) (v : Fin Q.n) :
    v ∈ cactusUpVerts h2 htriv T b ↔
      T.loEp b ∈ T.subtree v ∧ T.tin (T.hiEp b) < T.tin v := by
  rw [mem_cactusUpVerts_iff]
  constructor
  · rintro ⟨hv, hEq⟩
    have hmem := (T.mem_outBackEdges_iff v b).mp ((cactusUpBack_eq_iff h2 htriv T hv b).mp hEq)
    exact ⟨hmem.2.1, hmem.2.2⟩
  · rintro ⟨hlo, hlt⟩
    have hv : v ≠ T.root := fun h => by rw [h, T.tin_root] at hlt; omega
    exact ⟨hv, (cactusUpBack_eq_iff h2 htriv T hv b).mpr
      ((T.mem_outBackEdges_iff v b).mpr ⟨hnt, hlo, hlt⟩)⟩

/-- Any vertex `v ∈ cactusUpVerts b` has `T.parent v = T.hiEp b` or `T.parent v ∈ cactusUpVerts b`.
-/
theorem parent_of_mem_cactusUpVerts {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (htriv : ∀ x y, Q.ThreeEdgeConn x y → x = y) (T : DFSTree Q)
    {b : Fin Q.m} (hnt : ¬T.IsTreeEdge b) {v : Fin Q.n}
    (hv : v ∈ cactusUpVerts h2 htriv T b) :
    v ≠ T.root ∧
    T.tin (T.parent v) < T.tin v ∧
    (T.parent v = T.hiEp b ∨ T.parent v ∈ cactusUpVerts h2 htriv T b) := by
  obtain ⟨hlo, hlt⟩ := (mem_cactusUpVerts_iff_subtree h2 htriv T hnt v).mp hv
  have hnr : v ≠ T.root := (mem_cactusUpVerts_iff h2 htriv T b v).mp hv |>.1
  have hp := T.parent_props v hnr
  have hv_par : v ∈ T.subtree (T.parent v) := (T.mem_subtree_iff (T.parent v) v).mpr
    ⟨Nat.le_of_lt hp.1, lt_of_lt_of_le (T.tin_lt_tout v).1 hp.2.1⟩
  have hlo_par : T.loEp b ∈ T.subtree (T.parent v) := T.subtree_subset_of_mem hv_par hlo
  have hhi_le : T.tin (T.hiEp b) ≤ T.tin (T.parent v) := by
    have hsub_hi_v : v ∈ T.subtree (T.hiEp b) := by
      rcases T.subtree_disjoint_or_nested (T.hiEp b) v with hd | hsub | hsub
      · exact absurd hlo (Finset.disjoint_left.mp hd (T.hiEp_loEp_props b).2.1)
      · exfalso
        have := (T.mem_subtree_iff v (T.hiEp b)).mp (hsub (T.self_mem_subtree _))
        rw [DFSTree.inSubtree_iff] at this; omega
      · exact hsub (T.self_mem_subtree v)
    have h1 := (T.mem_subtree_iff (T.hiEp b) v).mp hsub_hi_v
    have hstep := T.parent_step_in (T.hiEp b) v hnr h1.1 h1.2
      (fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt)
    exact hstep.1
  refine ⟨hnr, hp.1, ?_⟩
  by_cases hpeq : T.parent v = T.hiEp b
  · exact Or.inl hpeq
  · right
    have hne_t : T.tin (T.hiEp b) ≠ T.tin (T.parent v) := fun h => hpeq (T.tin_inj h).symm
    exact (mem_cactusUpVerts_iff_subtree h2 htriv T hnt (T.parent v)).mpr ⟨hlo_par, by omega⟩

/-- Sum of `|(cactusUpVerts b)|` across all edges `b` equals `Q.n - 1` (hence `≤ Q.n`). -/
theorem sum_card_cactusUpVerts_le {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (htriv : ∀ x y, Q.ThreeEdgeConn x y → x = y) (T : DFSTree Q) :
    ((List.finRange Q.m).map fun b => (cactusUpVerts h2 htriv T b).card).sum ≤ Q.n := by
  classical
  let f : Fin Q.n → Option (Fin Q.m) := fun v =>
    if hv : v ≠ T.root then some (cactusUpBack h2 htriv T v hv) else none
  have hcard : ∀ b : Fin Q.m, (cactusUpVerts h2 htriv T b).card =
      (Finset.univ.filter fun v : Fin Q.n => f v = some b).card := fun b => by
    congr 1; ext v
    simp only [cactusUpVerts, Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases hv : v ≠ T.root
    · simp [hv]
    · simp [hv]
  have hsum : ∀ l : List (Fin Q.m), l.Nodup →
      (l.map fun b => (cactusUpVerts h2 htriv T b).card).sum ≤
        (Finset.univ.filter fun v : Fin Q.n => ∃ b ∈ l, f v = some b).card := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons b r ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      have hr := ih hnd.2
      simp only [List.map_cons, List.sum_cons]
      have hdisj : Disjoint
          (Finset.univ.filter fun v : Fin Q.n => f v = some b)
          (Finset.univ.filter fun v : Fin Q.n => ∃ b' ∈ r, f v = some b') :=
        Finset.disjoint_left.mpr fun v h1 h2 => by
          obtain ⟨b', hb'r, hf'⟩ := (Finset.mem_filter.mp h2).2
          have h1' := (Finset.mem_filter.mp h1).2
          exact hnd.1 ((Option.some.inj (h1'.symm.trans hf')) ▸ hb'r)
      have hunion :
          (Finset.univ.filter fun v : Fin Q.n => f v = some b) ∪
          (Finset.univ.filter fun v : Fin Q.n => ∃ b' ∈ r, f v = some b') =
          (Finset.univ.filter fun v : Fin Q.n => ∃ b' ∈ b :: r, f v = some b') := by
        ext v; simp [or_and_right, exists_or]
      have hcu : (Finset.univ.filter fun v : Fin Q.n => f v = some b).card +
          (Finset.univ.filter fun v : Fin Q.n => ∃ b' ∈ r, f v = some b').card =
          (Finset.univ.filter fun v : Fin Q.n => ∃ b' ∈ b :: r, f v = some b').card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rw [hcard b]; omega
  calc _ ≤ (Finset.univ.filter fun v : Fin Q.n => ∃ b ∈ List.finRange Q.m, f v = some b).card :=
        hsum _ (List.nodup_finRange Q.m)
    _ ≤ (Finset.univ : Finset (Fin Q.n)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = Q.n := Fintype.card_fin Q.n

/-- Inner step walking one tree edge up (`cur ↦ T.parent cur`), setting `cycIdB[parEdge[cur]] := b`
and clearing the continuation flag once `T.parent cur = hi`. -/
def walkCycStep : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((((qParB, qParEdgeB), cycIdB), (b, hi)), (cur, _)) => do
    let pe ← Memory.read (qParEdgeB + cur)
    Memory.write (cycIdB + pe) b
    let p ← Memory.read (qParB + cur)
    if p = hi then pure (p, 0) else pure (p, 1)

/-- Realization precondition for `walkCycStep`. -/
@[expose] def walkCycSafe (w : ℕ) (d : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  let ((((qParB, qParEdgeB), cycIdB), (_b, _hi)), (cur, _cont)) := d
  let pe := s.mem (qParEdgeB + cur)
  Fits w (qParEdgeB + cur) ∧ Fits w (cycIdB + pe) ∧ Fits w (qParB + cur) ∧ Fits w 1

theorem walkCycStep_realizes :
    Realizes .exact walkCycStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) walkCycSafe (fun _ _ => 0) := by
  unfold walkCycStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨⟨pB, peB⟩, cB⟩, ⟨b, hi⟩⟩, ⟨cur, cont⟩⟩
    dsimp only [walkCycSafe] at *
    first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2)

theorem memoryCost_walkCycStep (x : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (walkCycStep x) s = 3 := by
  rcases x with ⟨⟨⟨⟨pB, peB⟩, cB⟩, ⟨b, hi⟩⟩, ⟨cur, cont⟩⟩
  unfold walkCycStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_write, clientState_write,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  split_ifs <;> rw [memoryCost_pure]

/-- Outer step for `labelCactusCycProg`: if `qIsTreeB[b] = 0`, mark `cycIdB[b] := b` and walk
from `loEp b` up to `hiEp b` marking `cycIdB[parentEdge cur] := b`. -/
def labelCactusStep : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ) → Memory.Prog ℕ
  | (((((qPairB, qTinB), (qParB, qParEdgeB)), ((qIsTreeB, cycIdB), qN)), b)) => do
    let it ← Memory.read (qIsTreeB + b)
    if it = 0 then do
      Memory.write (cycIdB + b) b
      let u ← Memory.read (qPairB + b + b)
      let v ← Memory.read (qPairB + b + b + 1)
      let tu ← Memory.read (qTinB + u)
      let tv ← Memory.read (qTinB + v)
      if tu < tv then do
        let _ ← boundedWhile (fun _ st => st.2 ≠ 0) walkCycStep
          (((qParB, qParEdgeB), cycIdB), (b, u)) qN (v, 1)
        pure (b + 1)
      else do
        let _ ← boundedWhile (fun _ st => st.2 ≠ 0) walkCycStep
          (((qParB, qParEdgeB), cycIdB), (b, v)) qN (u, 1)
        pure (b + 1)
    else pure (b + 1)

/-- Realization precondition for `labelCactusStep`. -/
@[expose] def labelCactusSafe (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ) (s : Memory.State) : Prop :=
  let ((((qPairB, qTinB), (qParB, qParEdgeB)), ((qIsTreeB, cycIdB), qN)), b) := d
  let it := s.mem (qIsTreeB + b)
  let s1 := (Memory.spec 0).clientState s (Memory.write (cycIdB + b) b)
  let u := s1.mem (qPairB + b + b)
  let v := s1.mem (qPairB + b + b + 1)
  let tu := s1.mem (qTinB + u)
  let tv := s1.mem (qTinB + v)
  let hi := if tu < tv then u else v
  let lo := if tu < tv then v else u
  Fits w (qIsTreeB + b) ∧ Fits w (b + 1) ∧
  (it = 0 →
    Fits w (cycIdB + b) ∧ Fits w (qPairB + 2 * b + 1) ∧
    Fits w (qTinB + u) ∧ Fits w (qTinB + v) ∧
    whileSafe (fun _ st => st.2 ≠ 0) walkCycStep walkCycSafe w
      (((qParB, qParEdgeB), cycIdB), (b, hi)) qN (lo, 1) s1)

theorem labelCactusStep_realizes :
    Realizes .exact labelCactusStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ)) labelCactusSafe (fun _ _ => 0) := by
  unfold labelCactusStep
  realize [walkCycStep_realizes]
  all_goals (
    rcases d with ⟨⟨⟨⟨qpB, qtB⟩, ⟨pB, peB⟩⟩, ⟨⟨itB, cB⟩, qN⟩⟩, b⟩
    dsimp only [labelCactusSafe] at *
    obtain ⟨h1, h2, h3⟩ := h
    first
    | exact h1 | exact h2 | exact h2.of_le (by omega)
    | exact (h3 (by assumption)).1
    | exact (h3 (by assumption)).2.1.of_le (by omega)
    | exact (h3 (by assumption)).2.2.1
    | exact (h3 (by assumption)).2.2.2.1
    | (intro _
       have h3' := (h3 (by assumption)).2.2.2.2
       rw [clientState_write] at h3'
       dsimp only at h3'
       split_ifs at h3'
       exact whileSafe_imp _ _ (fun _ => Iff.rfl) (fun _ => rfl) (fun ⟨_, _⟩ _ _ hx => hx) h3'))

/-- Iterated pass partitioning quotient vertices into directed cactus cycles. -/
@[expose] def labelCactusCycProg :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ) → Memory.Prog ℕ
  | (env, qM) => iterate labelCactusStep env qM 0

theorem labelCactusCycProg_realizes :
    Realizes .exact labelCactusCycProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe labelCactusStep labelCactusSafe w d.1 d.2 0 s)
      (fun _ _ => 0) := by
  unfold labelCactusCycProg
  realize [labelCactusStep_realizes]
  rcases d with ⟨env, qM⟩
  refine iterationSafe_map (step := labelCactusStep) (safe := labelCactusSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

/-- Exact tree-path walk specification for one non-tree edge `b` of cactus `Q`. -/
private theorem walkCyc_spec {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (htriv : ∀ x y, Q.ThreeEdgeConn x y → x = y) (T : DFSTree Q)
    {b : Fin Q.m} (hnt : ¬T.IsTreeEdge b)
    {w qParB qParEdgeB cycIdB : ℕ}
    (hd1 : qParB + Q.n ≤ cycIdB) (hd2 : qParEdgeB + Q.n ≤ cycIdB)
    (hfit : Fits w (cycIdB + Q.m + 1))
    {s : Memory.State} (hfr : cycIdB + Q.m ≤ s.frontier)
    (hpar : ∀ v : Fin Q.n, s.mem (qParB + v.val) = (T.parent v).val)
    (hpe : ∀ v : Fin Q.n, v ≠ T.root → s.mem (qParEdgeB + v.val) = (T.parentEdge v).val) :
    let env := (((qParB, qParEdgeB), cycIdB), (b.val, (T.hiEp b).val))
    let prog := boundedWhile (fun _ st => st.2 ≠ 0) walkCycStep
      env Q.n ((T.loEp b).val, 1)
    let t := (Memory.spec 0).clientState s prog
    whileSafe (fun _ st => st.2 ≠ 0) walkCycStep walkCycSafe w env Q.n
      ((T.loEp b).val, 1) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 3 * (cactusUpVerts h2 htriv T b).card ∧
    t.frontier = s.frontier ∧
    (∀ v ∈ cactusUpVerts h2 htriv T b, t.mem (cycIdB + (T.parentEdge v).val) = b.val) ∧
    (∀ a, (∀ v ∈ cactusUpVerts h2 htriv T b, a ≠ cycIdB + (T.parentEdge v).val) →
      t.mem a = s.mem a) := by
  classical
  let env := (((qParB, qParEdgeB), cycIdB), (b.val, (T.hiEp b).val))
  let contOf (cur : Fin Q.n) : ℕ := if cur = T.hiEp b then 0 else 1
  let upAt (cur : Fin Q.n) : Finset (Fin Q.n) :=
    (cactusUpVerts h2 htriv T b).filter fun v => T.tin v ≤ T.tin cur
  have hup_lo : upAt (T.loEp b) = cactusUpVerts h2 htriv T b := by
    ext v; simp only [upAt, Finset.mem_filter, and_iff_left_iff_imp]
    intro hv
    have hlo := ((mem_cactusUpVerts_iff_subtree h2 htriv T hnt v).mp hv).1
    exact ((T.mem_subtree_iff v (T.loEp b)).mp hlo).1
  have hgo : ∀ (fuel : ℕ) (cur : Fin Q.n) (t : Memory.State),
      (cur = T.hiEp b ∨ cur ∈ cactusUpVerts h2 htriv T b) →
      (upAt cur).card ≤ fuel → t.frontier = s.frontier →
      (∀ v : Fin Q.n, t.mem (qParB + v.val) = (T.parent v).val) →
      (∀ v : Fin Q.n, v ≠ T.root → t.mem (qParEdgeB + v.val) = (T.parentEdge v).val) →
      let prog := boundedWhile (fun _ st => st.2 ≠ 0) walkCycStep env fuel (cur.val, contOf cur)
      let t' := (Memory.spec 0).clientState t prog
      whileSafe (fun _ st => st.2 ≠ 0) walkCycStep walkCycSafe w env fuel (cur.val, contOf cur) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 3 * (upAt cur).card ∧
      t'.frontier = s.frontier ∧
      (∀ v ∈ upAt cur, t'.mem (cycIdB + (T.parentEdge v).val) = b.val) ∧
      (∀ a, (∀ v ∈ upAt cur, a ≠ cycIdB + (T.parentEdge v).val) → t'.mem a = t.mem a) := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur t hcur hcard hfr_t _ _
      have hce : cur = T.hiEp b := by
        rcases hcur with h | h
        · exact h
        · exfalso
          have hmem : cur ∈ upAt cur := Finset.mem_filter.mpr ⟨h, le_rfl⟩
          have := Finset.card_pos.mpr ⟨cur, hmem⟩; omega
      have hneg : ¬(contOf cur ≠ 0) := by simp [contOf, hce]
      refine ⟨by unfold whileSafe; exact hneg, validHistory_pure _ _ _,
        by simp [boundedWhile, memoryCost_pure],
        by unfold boundedWhile; rw [clientState_pure]; exact hfr_t,
        fun v hv => by have := Finset.card_pos.mpr ⟨v, hv⟩; omega,
        fun a _ => by unfold boundedWhile; rw [clientState_pure]⟩
    | succ fuel ih =>
      intro cur t hcur hcard hfr_t hpar_t hpe_t
      by_cases hce : cur = T.hiEp b
      · have hneg : ¬(contOf cur ≠ 0) := by simp [contOf, hce]
        have hemp : upAt cur = ∅ := by
          ext v; simp only [upAt, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hv; rw [hce]
          have hlt := ((mem_cactusUpVerts_iff_subtree h2 htriv T hnt v).mp hv).2; omega
        refine ⟨by unfold whileSafe; rw [ite_eq_right hneg]; trivial,
          by unfold boundedWhile; rw [ite_eq_right hneg]; exact validHistory_pure _ _ _,
          by unfold boundedWhile; rw [ite_eq_right hneg, memoryCost_pure]; omega,
          by unfold boundedWhile; rw [ite_eq_right hneg, clientState_pure]; exact hfr_t,
          fun v hv => by rw [hemp] at hv; simp at hv,
          fun a _ => by unfold boundedWhile; rw [ite_eq_right hneg, clientState_pure]⟩
      · have hpos : contOf cur ≠ 0 := by simp [contOf, hce]
        have hcur_in : cur ∈ cactusUpVerts h2 htriv T b := hcur.resolve_left hce
        obtain ⟨hcur_nr, hpar_lt, hpar_next⟩ := parent_of_mem_cactusUpVerts h2 htriv T hnt hcur_in
        have hpe_m : t.mem (qParEdgeB + cur.val) = (T.parentEdge cur).val := hpe_t cur hcur_nr
        have hpar_m : t.mem (qParB + cur.val) = (T.parent cur).val := hpar_t cur
        have hsafe1 : walkCycSafe w (env, (cur.val, contOf cur)) t := by
          dsimp only [walkCycSafe, env]; rw [hpe_m]
          have := cur.isLt; have := (T.parentEdge cur).isLt
          exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
            hfit.of_le (by omega)⟩
        set t1 : Memory.State :=
          ⟨Function.update t.mem (cycIdB + (T.parentEdge cur).val) b.val, t.frontier⟩
        have hres1 : (Memory.spec 0).clientResult t (walkCycStep (env, (cur.val, contOf cur))) =
            ((T.parent cur).val, contOf (T.parent cur)) := by
          unfold walkCycStep
          rw [clientResult_bind_read, hpe_m, clientResult_bind_write, clientResult_bind_read]
          dsimp only
          have hupd : Function.update t.mem (cycIdB + (T.parentEdge cur).val) b.val
              (qParB + cur.val) = (T.parent cur).val := by
            rw [Function.update_of_ne (by have := cur.isLt; omega), hpar_m]
          simp only [hupd, contOf]
          by_cases hp : T.parent cur = T.hiEp b
          · have hpv : (T.parent cur).val = (T.hiEp b).val := congrArg Fin.val hp
            rw [ite_eq_left hpv, ite_eq_left hp, clientResult_pure]
          · have hpv : (T.parent cur).val ≠ (T.hiEp b).val := fun h => hp (Fin.ext h)
            rw [ite_eq_right hpv, ite_eq_right hp, clientResult_pure]
        have hst1 : (Memory.spec 0).clientState t (walkCycStep (env, (cur.val, contOf cur))) =
            t1 := by
          unfold walkCycStep
          rw [clientState_bind_read, hpe_m, clientState_bind_write, clientState_bind_read]
          split_ifs <;> rw [clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (walkCycStep (env, (cur.val, contOf cur)))) := by
          unfold walkCycStep
          refine validHistory_read_bind (by have := cur.isLt; omega) ?_; rw [hpe_m]
          refine validHistory_write_bind (by have := (T.parentEdge cur).isLt; omega)
            (hfit.of_le (by have := b.isLt; omega)) ?_
          refine validHistory_read_bind (by dsimp only; have := cur.isLt; omega) ?_
          split_ifs <;> exact validHistory_pure _ _ _
        have hmc1 : memoryCost (walkCycStep (env, (cur.val, contOf cur))) t = 3 :=
          memoryCost_walkCycStep _ _
        -- `upAt cur = insert cur (upAt (T.parent cur))` with `cur ∉ upAt (T.parent cur)`!
        have hup_eq : upAt cur = insert cur (upAt (T.parent cur)) := by
          ext v; simp only [upAt, Finset.mem_insert, Finset.mem_filter]
          constructor
          · rintro ⟨hv, hle⟩
            by_cases hvc : v = cur
            · exact Or.inl hvc
            · right; refine ⟨hv, ?_⟩
              have hlt_vc : T.tin v < T.tin cur :=
                lt_of_le_of_ne hle (fun h => hvc (T.tin_inj h))
              have hlo_v := ((mem_cactusUpVerts_iff_subtree h2 htriv T hnt v).mp hv).1
              have hlo_c := ((mem_cactusUpVerts_iff_subtree h2 htriv T hnt cur).mp hcur_in).1
              have hcur_v : cur ∈ T.subtree v := by
                rcases T.subtree_disjoint_or_nested v cur with hd | hsub | hsub
                · exact absurd hlo_c (Finset.disjoint_left.mp hd hlo_v)
                · exfalso
                  have := (T.mem_subtree_iff cur v).mp (hsub (T.self_mem_subtree v))
                  rw [DFSTree.inSubtree_iff] at this; omega
                · exact hsub (T.self_mem_subtree cur)
              have h1 := (T.mem_subtree_iff v cur).mp hcur_v
              exact (T.parent_step_in v cur hcur_nr h1.1 h1.2 (fun h => hvc h)).1
          · rintro (rfl | ⟨hv, hle⟩)
            · exact ⟨hcur_in, le_rfl⟩
            · exact ⟨hv, le_trans hle (Nat.le_of_lt hpar_lt)⟩
        have hcur_not : cur ∉ upAt (T.parent cur) := fun hm => by
          have := (Finset.mem_filter.mp hm).2; omega
        have hcard_s : (upAt cur).card = (upAt (T.parent cur)).card + 1 := by
          rw [hup_eq, Finset.card_insert_of_notMem hcur_not]
        have hpar1 : ∀ v : Fin Q.n, t1.mem (qParB + v.val) = (T.parent v).val := fun v => by
          dsimp only [t1]
          rw [Function.update_of_ne (by have := v.isLt; omega)]; exact hpar_t v
        have hpe1 : ∀ v : Fin Q.n, v ≠ T.root → t1.mem (qParEdgeB + v.val) = (T.parentEdge v).val :=
          fun v hv => by
            dsimp only [t1]
            rw [Function.update_of_ne (by have := v.isLt; omega)]; exact hpe_t v hv
        have hih := ih (T.parent cur) t1 hpar_next (by omega) hfr_t hpar1 hpe1
        have hbw : boundedWhile (fun _ st => st.2 ≠ 0) walkCycStep env (fuel + 1)
            (cur.val, contOf cur) = (do
              let st' ← walkCycStep (env, (cur.val, contOf cur))
              boundedWhile (fun _ st => st.2 ≠ 0) walkCycStep env fuel st') := by
          conv_lhs => unfold boundedWhile
          exact ite_eq_left hpos
        refine ⟨by unfold whileSafe; rw [ite_eq_left hpos]
                   exact ⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          by rw [hbw]; exact validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by rw [hbw, memoryCost_bind', hres1, hst1, hmc1]; have := hih.2.2.1; omega,
          by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
          fun v hv => by
            rw [hbw, clientState_bind, hres1, hst1]
            rw [hup_eq, Finset.mem_insert] at hv
            rcases hv with rfl | hv_p
            · rw [hih.2.2.2.2.2 _ (fun u hu hEq => by
                have hueq : u = v := T.parentEdge_inj u v
                  ((mem_cactusUpVerts_iff h2 htriv T b u).mp (Finset.mem_filter.mp hu).1).1
                  hcur_nr (Fin.ext (by omega))
                exact hcur_not (hueq ▸ hu))]
              dsimp only [t1]; rw [Function.update_self]
            · exact hih.2.2.2.2.1 v hv_p,
          fun a ha => by
            rw [hbw, clientState_bind, hres1, hst1]
            rw [hih.2.2.2.2.2 a (fun v hv =>
              ha v (by rw [hup_eq]; exact Finset.mem_insert_of_mem hv))]
            dsimp only [t1]
            rw [Function.update_of_ne
              (ha cur (by rw [hup_eq]; exact Finset.mem_insert_self _ _))]⟩
  have hlo_ne : T.loEp b ≠ T.hiEp b := fun h => by
    have hlt := (T.hiEp_loEp_props b).1; rw [h] at hlt; exact Nat.lt_irrefl _ hlt
  have hcont_lo : contOf (T.loEp b) = 1 := ite_eq_right hlo_ne
  have hlo_in : T.loEp b ∈ cactusUpVerts h2 htriv T b :=
    (mem_cactusUpVerts_iff_subtree h2 htriv T hnt (T.loEp b)).mpr
      ⟨T.self_mem_subtree _, (T.hiEp_loEp_props b).1⟩
  have hcard_le : (upAt (T.loEp b)).card ≤ Q.n := by
    calc (upAt (T.loEp b)).card ≤ (Finset.univ : Finset (Fin Q.n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = Q.n := Fintype.card_fin Q.n
  have hres := hgo Q.n (T.loEp b) s (Or.inr hlo_in) hcard_le rfl hpar hpe
  simpa only [hup_lo, hcont_lo] using hres

/-- Exact specification of `labelCactusCycProg`: labels `cycIdB[q] = (cactusCycId q).val` for all
`q : Fin Q.m` in `≤ 6 * Q.m + 3 * Q.n` memory operations. -/
theorem labelCactusCyc_spec {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (htriv : ∀ x y, Q.ThreeEdgeConn x y → x = y) (T : DFSTree Q)
    {w qPairB qTinB qParB qParEdgeB qIsTreeB cycIdB : ℕ}
    (hd1 : qPairB + 2 * Q.m ≤ cycIdB) (hd2 : qTinB + Q.n ≤ cycIdB)
    (hd3 : qParB + Q.n ≤ cycIdB) (hd4 : qParEdgeB + Q.n ≤ cycIdB)
    (hd5 : qIsTreeB + Q.m ≤ cycIdB)
    (hfit : Fits w (cycIdB + Q.m + 1))
    {s : Memory.State} (hfr : cycIdB + Q.m ≤ s.frontier)
    (hpairs : UndirPairsAt Q qPairB s.mem)
    (htin : ∀ v : Fin Q.n, s.mem (qTinB + v.val) = T.tin v)
    (hpar : ∀ v : Fin Q.n, s.mem (qParB + v.val) = (T.parent v).val)
    (hpe : ∀ v : Fin Q.n, v ≠ T.root → s.mem (qParEdgeB + v.val) = (T.parentEdge v).val)
    (hit : ∀ e : Fin Q.m, (s.mem (qIsTreeB + e.val) = 1 ↔ T.IsTreeEdge e) ∧
      s.mem (qIsTreeB + e.val) ≤ 1) :
    let env := (((qPairB, qTinB), (qParB, qParEdgeB)), ((qIsTreeB, cycIdB), Q.n))
    let prog := labelCactusCycProg (env, Q.m)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe labelCactusStep labelCactusSafe w env Q.m 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 6 * Q.m + 3 * Q.n ∧
    t.frontier = s.frontier ∧
    (∀ q : Fin Q.m, t.mem (cycIdB + q.val) = (cactusCycId h2 htriv T q).val) ∧
    (∀ a, a < cycIdB ∨ cycIdB + Q.m ≤ a → t.mem a = s.mem a) := by
  classical
  let env := (((qPairB, qTinB), (qParB, qParEdgeB)), ((qIsTreeB, cycIdB), Q.n))
  let remCost (k : ℕ) : ℕ :=
    (((List.finRange Q.m).drop k).map fun b => (cactusUpVerts h2 htriv T b).card).sum
  have hgo : ∀ (rem b : ℕ) (t : Memory.State), b + rem = Q.m → t.frontier = s.frontier →
      (∀ q : Fin Q.m, (cactusCycId h2 htriv T q).val < b →
        t.mem (cycIdB + q.val) = (cactusCycId h2 htriv T q).val) →
      (∀ a, a < cycIdB ∨ cycIdB + Q.m ≤ a → t.mem a = s.mem a) →
      let prog := iterate labelCactusStep env rem b
      let t' := (Memory.spec 0).clientState t prog
      iterationSafe labelCactusStep labelCactusSafe w env rem b t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 6 * rem + 3 * remCost b ∧
      t'.frontier = s.frontier ∧
      (∀ q : Fin Q.m, t'.mem (cycIdB + q.val) = (cactusCycId h2 htriv T q).val) ∧
      (∀ a, a < cycIdB ∨ cycIdB + Q.m ≤ a → t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro b t hb hfr_t hdone hout
      refine ⟨trivial, validHistory_pure _ _ _, by simp [iterate, memoryCost_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr_t,
        fun q => by
          unfold iterate; rw [clientState_pure]
          exact hdone q (by have := (cactusCycId h2 htriv T q).isLt; omega),
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro b t hb hfr_t hdone hout
      let bF : Fin Q.m := ⟨b, by omega⟩
      have hdrop_s : (List.finRange Q.m).drop b = bF :: (List.finRange Q.m).drop (b + 1) := by
        have hlt : b < (List.finRange Q.m).length := by simp; omega
        rw [List.drop_eq_getElem_cons hlt, List.getElem_finRange]; rfl
      have hrc_s : remCost b = (cactusUpVerts h2 htriv T bF).card + remCost (b + 1) := by
        dsimp only [remCost]; rw [hdrop_s]; simp
      have hit_m : t.mem (qIsTreeB + b) = s.mem (qIsTreeB + b) :=
        hout _ (Or.inl (by omega))
      by_cases ht : T.IsTreeEdge bF
      · have hit1 : t.mem (qIsTreeB + b) = 1 := hit_m.trans ((hit bF).1.mpr ht)
        have hne0 : t.mem (qIsTreeB + b) ≠ 0 := by omega
        have hsafe1 : labelCactusSafe w (env, b) t := by
          dsimp only [labelCactusSafe, env]
          exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), fun h0 => absurd h0 hne0⟩
        have hres1 : (Memory.spec 0).clientResult t (labelCactusStep (env, b)) = b + 1 := by
          unfold labelCactusStep
          rw [clientResult_bind_read, ite_eq_right hne0, clientResult_pure]
        have hst1 : (Memory.spec 0).clientState t (labelCactusStep (env, b)) = t := by
          unfold labelCactusStep
          rw [clientState_bind_read, ite_eq_right hne0, clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (labelCactusStep (env, b))) := by
          unfold labelCactusStep
          refine validHistory_read_bind (by omega) ?_
          rw [ite_eq_right hne0]; exact validHistory_pure _ _ _
        have hmc1 : memoryCost (labelCactusStep (env, b)) t ≤ 6 := by
          unfold labelCactusStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            ite_eq_right hne0, memoryCost_pure]; omega
        have hdone1 : ∀ q : Fin Q.m, (cactusCycId h2 htriv T q).val < b + 1 →
            t.mem (cycIdB + q.val) = (cactusCycId h2 htriv T q).val := fun q hq => by
          have hne_b : (cactusCycId h2 htriv T q).val ≠ b := fun hEq => by
            have hqb : cactusCycId h2 htriv T q = bF := Fin.ext hEq
            have hnt' : ¬T.IsTreeEdge (cactusCycId h2 htriv T q) := by
              by_cases hqt : T.IsTreeEdge q
              · obtain ⟨v, hv, rfl⟩ := hqt
                rw [cactusCycId_parentEdge h2 htriv T hv]
                exact ((T.mem_outBackEdges v _).mp (cactusUpBack_mem h2 htriv T hv)).1
              · rw [cactusCycId_backEdge h2 htriv T hqt]; exact hqt
            exact hnt' (hqb ▸ ht)
          exact hdone q (by omega)
        have hih := ih (b + 1) t (by omega) hfr_t hdone1 hout
        refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2⟩
      · have hit0 : t.mem (qIsTreeB + b) = 0 := by
          have hle := (hit bF).2
          have hne1 : s.mem (qIsTreeB + b) ≠ 1 := fun h => ht ((hit bF).1.mp h)
          dsimp only [bF] at hle; omega
        set s1 : Memory.State := (Memory.spec 0).clientState t (Memory.write (cycIdB + b) b)
        have hs1_eq : s1 = ⟨Function.update t.mem (cycIdB + b) b, t.frontier⟩ :=
          clientState_write 0 t (cycIdB + b) b
        have hs1_lt : ∀ a, a < cycIdB → s1.mem a = s.mem a := fun a ha => by
          rw [hs1_eq]; dsimp only
          rw [Function.update_of_ne (by omega)]; exact hout a (Or.inl ha)
        have hu_m : s1.mem (qPairB + b + b) = (Q.ep1 bF).val :=
          (hs1_lt _ (by omega)).trans (hpairs bF).1
        have hv_m : s1.mem (qPairB + b + b + 1) = (Q.ep2 bF).val :=
          (hs1_lt _ (by omega)).trans (hpairs bF).2
        have htu_m : s1.mem (qTinB + (Q.ep1 bF).val) = T.tin (Q.ep1 bF) :=
          (hs1_lt _ (by have := (Q.ep1 bF).isLt; omega)).trans (htin (Q.ep1 bF))
        have htv_m : s1.mem (qTinB + (Q.ep2 bF).val) = T.tin (Q.ep2 bF) :=
          (hs1_lt _ (by have := (Q.ep2 bF).isLt; omega)).trans (htin (Q.ep2 bF))
        have hhi_eq : (if T.tin (Q.ep1 bF) < T.tin (Q.ep2 bF) then (Q.ep1 bF).val
            else (Q.ep2 bF).val) = (T.hiEp bF).val := by
          simp only [DFSTree.hiEp_eq]; split_ifs <;> rfl
        have hlo_eq : (if T.tin (Q.ep1 bF) < T.tin (Q.ep2 bF) then (Q.ep2 bF).val
            else (Q.ep1 bF).val) = (T.loEp bF).val := by
          simp only [DFSTree.loEp_eq]; split_ifs <;> rfl
        have hwalk := walkCyc_spec h2 htriv T ht (w := w) (qParB := qParB)
          (qParEdgeB := qParEdgeB) (cycIdB := cycIdB) hd3 hd4 hfit
          (s := s1) (by rw [hs1_eq]; dsimp only; omega)
          (fun v => (hs1_lt _ (by have := v.isLt; omega)).trans (hpar v))
          (fun v hv => (hs1_lt _ (by have := v.isLt; omega)).trans (hpe v hv))
        set t1 := (Memory.spec 0).clientState s1
          (boundedWhile (fun _ st => st.2 ≠ 0) walkCycStep
            (((qParB, qParEdgeB), cycIdB), (b, (T.hiEp bF).val)) Q.n ((T.loEp bF).val, 1))
        have hsafe1 : labelCactusSafe w (env, b) t := by
          dsimp only [labelCactusSafe, env]
          refine ⟨hfit.of_le (by omega), hfit.of_le (by omega), fun _ => ?_⟩
          change Fits w (cycIdB + b) ∧ Fits w (qPairB + 2 * b + 1) ∧
            Fits w (qTinB + s1.mem (qPairB + b + b)) ∧
            Fits w (qTinB + s1.mem (qPairB + b + b + 1)) ∧ _
          rw [hu_m, hv_m, htu_m, htv_m, hhi_eq, hlo_eq]
          have := (Q.ep1 bF).isLt; have := (Q.ep2 bF).isLt
          exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
            hfit.of_le (by omega), hwalk.1⟩
        have hbranch_eq :
            (if T.tin (Q.ep1 bF) < T.tin (Q.ep2 bF) then (do
              let _ ← boundedWhile (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) walkCycStep
                (((qParB, qParEdgeB), cycIdB), (b, (Q.ep1 bF).val)) Q.n ((Q.ep2 bF).val, 1)
              pure (b + 1))
            else (do
              let _ ← boundedWhile (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) walkCycStep
                (((qParB, qParEdgeB), cycIdB), (b, (Q.ep2 bF).val)) Q.n ((Q.ep1 bF).val, 1)
              pure (b + 1))) = (do
                let _ ← boundedWhile (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) walkCycStep
                  (((qParB, qParEdgeB), cycIdB), (b, (T.hiEp bF).val)) Q.n ((T.loEp bF).val, 1)
                pure (b + 1)) := by
          simp only [DFSTree.hiEp_eq, DFSTree.loEp_eq]; split_ifs <;> rfl
        have hres1 : (Memory.spec 0).clientResult t (labelCactusStep (env, b)) = b + 1 := by
          unfold labelCactusStep
          rw [clientResult_bind_read, ite_eq_left hit0, clientResult_bind_write]
          change (Memory.spec 0).clientResult s1 _ = _
          rw [clientResult_bind_read, hu_m, clientResult_bind_read, hv_m,
            clientResult_bind_read, htu_m, clientResult_bind_read, htv_m,
            hbranch_eq, clientResult_bind, clientResult_pure]
        have hst1 : (Memory.spec 0).clientState t (labelCactusStep (env, b)) = t1 := by
          unfold labelCactusStep
          rw [clientState_bind_read, ite_eq_left hit0, clientState_bind_write]
          change (Memory.spec 0).clientState s1 _ = _
          rw [clientState_bind_read, hu_m, clientState_bind_read, hv_m,
            clientState_bind_read, htu_m, clientState_bind_read, htv_m,
            hbranch_eq, clientState_bind, clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (labelCactusStep (env, b))) := by
          unfold labelCactusStep
          refine validHistory_read_bind (by omega) ?_; rw [ite_eq_left hit0]
          refine validHistory_write_bind (by omega) (hfit.of_le (by omega)) ?_
          change (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 _)
          refine validHistory_read_bind (by rw [hs1_eq]; dsimp only; omega) ?_; rw [hu_m]
          refine validHistory_read_bind (by rw [hs1_eq]; dsimp only; omega) ?_; rw [hv_m]
          refine validHistory_read_bind
            (by rw [hs1_eq]; dsimp only; have := (Q.ep1 bF).isLt; omega) ?_; rw [htu_m]
          refine validHistory_read_bind
            (by rw [hs1_eq]; dsimp only; have := (Q.ep2 bF).isLt; omega) ?_; rw [htv_m]
          rw [hbranch_eq]
          exact validHistory_bind_step hwalk.2.1 (validHistory_pure _ _ _)
        have hmc1 : memoryCost (labelCactusStep (env, b)) t ≤
            6 + 3 * (cactusUpVerts h2 htriv T bF).card := by
          unfold labelCactusStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            ite_eq_left hit0, memoryCost_bind', memoryCost_write]
          change 1 + (1 + memoryCost _ s1) ≤ _
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, htu_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, htv_m,
            hbranch_eq, memoryCost_bind', memoryCost_pure]
          have hwmc : memoryCost (boundedWhile (fun _ st => st.2 ≠ 0) walkCycStep
              (((qParB, qParEdgeB), cycIdB), (b, (T.hiEp bF).val)) Q.n ((T.loEp bF).val, 1)) s1 ≤
              3 * (cactusUpVerts h2 htriv T bF).card := hwalk.2.2.1
          omega
        have hdone1 : ∀ q : Fin Q.m, (cactusCycId h2 htriv T q).val < b + 1 →
            t1.mem (cycIdB + q.val) = (cactusCycId h2 htriv T q).val := fun q hq => by
          by_cases hqb : (cactusCycId h2 htriv T q).val = b
          · have hEq : cactusCycId h2 htriv T q = bF := Fin.ext hqb
            rw [hqb]
            by_cases hqt : T.IsTreeEdge q
            · obtain ⟨v, hv, rfl⟩ := hqt
              rw [cactusCycId_parentEdge h2 htriv T hv] at hEq
              have hv_in : v ∈ cactusUpVerts h2 htriv T bF :=
                (mem_cactusUpVerts_iff h2 htriv T bF v).mpr ⟨hv, hEq⟩
              exact hwalk.2.2.2.2.1 v hv_in
            · rw [cactusCycId_backEdge h2 htriv T hqt] at hEq
              subst hEq
              rw [hwalk.2.2.2.2.2 (cycIdB + bF.val) (fun v hv hEq' => by
                have hnr := ((mem_cactusUpVerts_iff h2 htriv T bF v).mp hv).1
                have heq' : T.parentEdge v = bF := Fin.ext (by omega)
                exact ht ⟨v, hnr, heq'⟩)]
              rw [hs1_eq]; dsimp only; exact Function.update_self _ _ _
          · have hlt_b : (cactusCycId h2 htriv T q).val < b := by omega
            have hne_up : ∀ v ∈ cactusUpVerts h2 htriv T bF,
                cycIdB + q.val ≠ cycIdB + (T.parentEdge v).val := fun v hv hEq => by
              have ⟨hnr, hup⟩ := (mem_cactusUpVerts_iff h2 htriv T bF v).mp hv
              have hqp : q = T.parentEdge v := Fin.ext (by omega)
              rw [hqp, cactusCycId_parentEdge h2 htriv T hnr, hup] at hlt_b
              exact Nat.lt_irrefl _ hlt_b
            have hne_b : cycIdB + q.val ≠ cycIdB + b := fun hEq => by
              have hqb' : q = bF := Fin.ext (by dsimp only [bF]; omega)
              rw [hqb', cactusCycId_backEdge h2 htriv T ht] at hlt_b
              exact Nat.lt_irrefl _ hlt_b
            rw [hwalk.2.2.2.2.2 _ hne_up, hs1_eq]; dsimp only
            rw [Function.update_of_ne hne_b]; exact hdone q hlt_b
        have hout1 : ∀ a, a < cycIdB ∨ cycIdB + Q.m ≤ a → t1.mem a = s.mem a := fun a ha => by
          rw [hwalk.2.2.2.2.2 a (fun v _ hEq => by
            have := (T.parentEdge v).isLt; rcases ha with h | h <;> omega)]
          rw [hs1_eq]; dsimp only
          rw [Function.update_of_ne (by rcases ha with h | h <;> omega)]
          exact hout a ha
        have hfr1 : t1.frontier = s.frontier := by
          rw [hwalk.2.2.2.1, hs1_eq]; exact hfr_t
        have hih := ih (b + 1) t1 (by omega) hfr1 hdone1 hout1
        refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1, hst1]
             have := hih.2.2.1; rw [hrc_s]; omega,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2⟩
  have hres := hgo Q.m 0 s (Nat.zero_add _) rfl (fun _ h => by omega) (fun _ _ => rfl)
  have hrc0 : remCost 0 ≤ Q.n := by
    dsimp only [remCost]; rw [List.drop_zero]; exact sum_card_cactusUpVerts_le h2 htriv T
  exact ⟨hres.1, hres.2.1,
    le_trans hres.2.2.1 (by omega), hres.2.2.2.1, hres.2.2.2.2.1,
    hres.2.2.2.2.2⟩

/-! ### Subprogram 5: Sink cactus cycle selection (`findSinkCycProg`) -/

/-- Scan quotient edge `b`: if `qIsTreeB[b] = 0` and `ptrB[hiEp b] = b` and `bestTin ≤ tin[hiEp b]`,
update `(bestB, bestTin) := (b, tin[hiEp b] + 1)`. -/
def findSinkCycStep :
    ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (((qPairB, qTinB), (qIsTreeB, ptrB)), (b, (bestB, bestTin))) => do
    let it ← Memory.read (qIsTreeB + b)
    if it = 0 then do
      let u ← Memory.read (qPairB + b + b)
      let v ← Memory.read (qPairB + b + b + 1)
      let tu ← Memory.read (qTinB + u)
      let tv ← Memory.read (qTinB + v)
      let hi := if tu < tv then u else v
      let thi := if tu < tv then tu else tv
      let p ← Memory.read (ptrB + hi)
      if p = b then
        if bestTin ≤ thi then pure (b + 1, (b, thi + 1))
        else pure (b + 1, (bestB, bestTin))
      else pure (b + 1, (bestB, bestTin))
    else pure (b + 1, (bestB, bestTin))

/-- Realization precondition for `findSinkCycStep`. -/
@[expose] def findSinkCycSafe (w : ℕ)
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) (s : Memory.State) : Prop :=
  let (((qPairB, qTinB), (qIsTreeB, ptrB)), (b, (_bestB, _bestTin))) := d
  let u := s.mem (qPairB + b + b)
  let v := s.mem (qPairB + b + b + 1)
  let tu := s.mem (qTinB + u)
  let tv := s.mem (qTinB + v)
  Fits w (qIsTreeB + b) ∧ Fits w (b + 1) ∧
  (s.mem (qIsTreeB + b) = 0 →
    Fits w (qPairB + 2 * b + 1) ∧ Fits w (qTinB + u) ∧ Fits w (qTinB + v) ∧
    Fits w (ptrB + u) ∧ Fits w (ptrB + v) ∧ Fits w (tu + 1) ∧ Fits w (tv + 1))

theorem findSinkCycStep_realizes :
    Realizes .exact findSinkCycStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ))) findSinkCycSafe (fun _ _ => 0) := by
  unfold findSinkCycStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨qpB, qtB⟩, ⟨itB, pB⟩⟩, ⟨b, ⟨bB, bT⟩⟩⟩
    dsimp only [findSinkCycSafe] at *
    obtain ⟨h1, h2, h3⟩ := h
    first
    | exact h1 | exact h2
    | exact (h3 (by assumption)).1.of_le (by omega)
    | exact (h3 (by assumption)).2.1
    | exact (h3 (by assumption)).2.2.1
    | exact (h3 (by assumption)).2.2.2.1
    | exact (h3 (by assumption)).2.2.2.2.1
    | exact (h3 (by assumption)).2.2.2.2.2.1
    | exact (h3 (by assumption)).2.2.2.2.2.2)

/-- Iterated pass locating a sink cycle of the cactus condensation. -/
@[expose] def findSinkCycProg : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (env, qM) => iterate findSinkCycStep env qM (0, (0, 0))

theorem findSinkCycProg_realizes :
    Realizes .exact findSinkCycProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d s => iterationSafe findSinkCycStep findSinkCycSafe w d.1 d.2 (0, (0, 0)) s)
      (fun _ _ => 0) := by
  unfold findSinkCycProg
  realize [findSinkCycStep_realizes]
  rcases d with ⟨env, qM⟩
  refine iterationSafe_map (step := findSinkCycStep) (safe := findSinkCycSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

/-- Exact specification of `findSinkCycProg`: selects a sink cactus cycle `b* : Fin Q.m`
(`¬T.IsTreeEdge b*` and `∀ x ∈ cactusCycVerts b*, ptr x = b*`) in `≤ 6 * Q.m` memory operations. -/
theorem findSinkCyc_spec {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    (htriv : ∀ x y, Q.ThreeEdgeConn x y → x = y) (T : DFSTree Q)
    (ptr : Fin Q.n → Fin Q.m)
    (hptr_nt : ∀ i : Fin Q.n, ¬T.IsTreeEdge (ptr i))
    (hptr_inc : ∀ i : Fin Q.n, i ∈ cactusCycVerts h2 htriv T (ptr i))
    {w qPairB qTinB qIsTreeB ptrB : ℕ}
    (hfit : Fits w (max (max (qPairB + 2 * Q.m + 1) (qTinB + Q.n + 1))
      (max (qIsTreeB + Q.m + 1) (ptrB + Q.n + 1))))
    {s : Memory.State}
    (hfr1 : qPairB + 2 * Q.m ≤ s.frontier) (hfr2 : qTinB + Q.n ≤ s.frontier)
    (hfr3 : qIsTreeB + Q.m ≤ s.frontier) (hfr4 : ptrB + Q.n ≤ s.frontier)
    (hpairs : UndirPairsAt Q qPairB s.mem)
    (htin : ∀ v : Fin Q.n, s.mem (qTinB + v.val) = T.tin v)
    (hit : ∀ e : Fin Q.m, (s.mem (qIsTreeB + e.val) = 1 ↔ T.IsTreeEdge e) ∧
      s.mem (qIsTreeB + e.val) ≤ 1)
    (hptr : ∀ i : Fin Q.n, s.mem (ptrB + i.val) = (ptr i).val) :
    let env := ((qPairB, qTinB), (qIsTreeB, ptrB))
    let prog := findSinkCycProg (env, Q.m)
    let res := (Memory.spec 0).clientResult s prog
    iterationSafe findSinkCycStep findSinkCycSafe w env Q.m (0, (0, 0)) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 6 * Q.m ∧
    (Memory.spec 0).clientState s prog = s ∧
    ∃ b_star : Fin Q.m, res.2.1 = b_star.val ∧ ¬T.IsTreeEdge b_star ∧
      ∀ x ∈ cactusCycVerts h2 htriv T b_star, ptr x = b_star := by
  let env := ((qPairB, qTinB), (qIsTreeB, ptrB))
  have hgo : ∀ (rem b bestB bestTin : ℕ), b + rem = Q.m →
      (0 < bestTin → ∃ hb : bestB < Q.m, ¬T.IsTreeEdge ⟨bestB, hb⟩ ∧
        ptr (T.hiEp ⟨bestB, hb⟩) = ⟨bestB, hb⟩ ∧ bestTin = T.tin (T.hiEp ⟨bestB, hb⟩) + 1) →
      (∀ e : Fin Q.m, e.val < b → ¬T.IsTreeEdge e → ptr (T.hiEp e) = e →
        T.tin (T.hiEp e) + 1 ≤ bestTin) →
      let prog := iterate findSinkCycStep env rem (b, (bestB, bestTin))
      let res := (Memory.spec 0).clientResult s prog
      iterationSafe findSinkCycStep findSinkCycSafe w env rem (b, (bestB, bestTin)) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s ≤ 6 * rem ∧
      (Memory.spec 0).clientState s prog = s ∧
      (0 < res.2.2 → ∃ hb : res.2.1 < Q.m, ¬T.IsTreeEdge ⟨res.2.1, hb⟩ ∧
        ptr (T.hiEp ⟨res.2.1, hb⟩) = ⟨res.2.1, hb⟩ ∧
        res.2.2 = T.tin (T.hiEp ⟨res.2.1, hb⟩) + 1) ∧
      (∀ e : Fin Q.m, ¬T.IsTreeEdge e → ptr (T.hiEp e) = e →
        T.tin (T.hiEp e) + 1 ≤ res.2.2) := by
    intro rem
    induction rem with
    | zero =>
      intro b bestB bestTin hb hpos hmax
      refine ⟨trivial, validHistory_pure _ _ _, by simp [iterate, memoryCost_pure],
        by unfold iterate; rw [clientState_pure],
        by simpa [iterate, clientResult_pure] using hpos,
        fun e hnt hpe => by
          simpa [iterate, clientResult_pure] using hmax e (by have := e.isLt; omega) hnt hpe⟩
    | succ rem ih =>
      intro b bestB bestTin hb hpos hmax
      let bF : Fin Q.m := ⟨b, by omega⟩
      have hu_m : s.mem (qPairB + b + b) = (Q.ep1 bF).val := (hpairs bF).1
      have hv_m : s.mem (qPairB + b + b + 1) = (Q.ep2 bF).val := (hpairs bF).2
      have htu_m : s.mem (qTinB + (Q.ep1 bF).val) = T.tin (Q.ep1 bF) := htin (Q.ep1 bF)
      have htv_m : s.mem (qTinB + (Q.ep2 bF).val) = T.tin (Q.ep2 bF) := htin (Q.ep2 bF)
      have hhi_eq : (if T.tin (Q.ep1 bF) < T.tin (Q.ep2 bF) then (Q.ep1 bF).val
          else (Q.ep2 bF).val) = (T.hiEp bF).val := by
        simp only [DFSTree.hiEp_eq]; split_ifs <;> rfl
      have hthi_eq : (if T.tin (Q.ep1 bF) < T.tin (Q.ep2 bF) then T.tin (Q.ep1 bF)
          else T.tin (Q.ep2 bF)) = T.tin (T.hiEp bF) := by
        simp only [DFSTree.hiEp_eq]; split_ifs <;> rfl
      have hptr_m : s.mem (ptrB + (T.hiEp bF).val) = (ptr (T.hiEp bF)).val := hptr (T.hiEp bF)
      have hsafe1 : findSinkCycSafe w (env, (b, (bestB, bestTin))) s := by
        dsimp only [findSinkCycSafe, env]; rw [hu_m, hv_m, htu_m, htv_m]
        have := (Q.ep1 bF).isLt; have := (Q.ep2 bF).isLt
        have := T.tin_lt (Q.ep1 bF); have := T.tin_lt (Q.ep2 bF)
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), fun _ =>
          ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
            hfit.of_le (by omega), hfit.of_le (by omega),
            hfit.of_le (by omega), hfit.of_le (by omega)⟩⟩
      by_cases ht : T.IsTreeEdge bF
      · have hit1 : s.mem (qIsTreeB + b) = 1 := (hit bF).1.mpr ht
        have hne0 : s.mem (qIsTreeB + b) ≠ 0 := by omega
        have hres1 : (Memory.spec 0).clientResult s
            (findSinkCycStep (env, (b, (bestB, bestTin)))) = (b + 1, (bestB, bestTin)) := by
          unfold findSinkCycStep
          rw [clientResult_bind_read, ite_eq_right hne0, clientResult_pure]
        have hst1 : (Memory.spec 0).clientState s
            (findSinkCycStep (env, (b, (bestB, bestTin)))) = s := by
          unfold findSinkCycStep
          rw [clientState_bind_read, ite_eq_right hne0, clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory s
            ((Memory.spec w).clientHistory s (findSinkCycStep (env, (b, (bestB, bestTin))))) := by
          unfold findSinkCycStep
          refine validHistory_read_bind (by omega) ?_
          rw [ite_eq_right hne0]; exact validHistory_pure _ _ _
        have hmc1 : memoryCost (findSinkCycStep (env, (b, (bestB, bestTin)))) s ≤ 6 := by
          unfold findSinkCycStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            ite_eq_right hne0, memoryCost_pure]; omega
        have hmax1 : ∀ e : Fin Q.m, e.val < b + 1 → ¬T.IsTreeEdge e → ptr (T.hiEp e) = e →
            T.tin (T.hiEp e) + 1 ≤ bestTin := fun e he hnt hpe => by
          by_cases heb : e.val = b
          · have heq : e = bF := Fin.ext (by dsimp only [bF]; exact heb)
            exact absurd (heq ▸ ht) hnt
          · exact hmax e (by omega) hnt hpe
        have hih := ih (b + 1) bestB bestTin (by omega) hpos hmax1
        have hreq : (Memory.spec 0).clientResult s
            (iterate findSinkCycStep env (rem + 1) (b, (bestB, bestTin))) =
            (Memory.spec 0).clientResult s
              (iterate findSinkCycStep env rem (b + 1, (bestB, bestTin))) := by
          conv_lhs => unfold iterate
          rw [clientResult_bind, hres1, hst1]
        refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
          by simpa only [hreq] using hih.2.2.2.2.1,
          by simpa only [hreq] using hih.2.2.2.2.2⟩
      · have hit0 : s.mem (qIsTreeB + b) = 0 := by
          have hle := (hit bF).2
          have hne1 : s.mem (qIsTreeB + b) ≠ 1 := fun h => ht ((hit bF).1.mp h)
          dsimp only [bF] at hle; omega
        set upd := ptr (T.hiEp bF) = bF ∧ bestTin ≤ T.tin (T.hiEp bF)
        set bestB' := if (ptr (T.hiEp bF)).val = b ∧ bestTin ≤ T.tin (T.hiEp bF) then b else bestB
        set bestTin' := if (ptr (T.hiEp bF)).val = b ∧ bestTin ≤ T.tin (T.hiEp bF)
          then T.tin (T.hiEp bF) + 1 else bestTin
        have hres1 : (Memory.spec 0).clientResult s
            (findSinkCycStep (env, (b, (bestB, bestTin)))) = (b + 1, (bestB', bestTin')) := by
          unfold findSinkCycStep
          rw [clientResult_bind_read, ite_eq_left hit0,
            clientResult_bind_read, hu_m, clientResult_bind_read, hv_m,
            clientResult_bind_read, htu_m, clientResult_bind_read, htv_m,
            hhi_eq, hthi_eq, clientResult_bind_read, hptr_m]
          dsimp only [bestB', bestTin']
          by_cases hp : (ptr (T.hiEp bF)).val = b
          · by_cases hle : bestTin ≤ T.tin (T.hiEp bF)
            · simp [hp, hle, clientResult_pure]
            · simp [hp, hle, clientResult_pure]
          · simp [hp, clientResult_pure]
        have hst1 : (Memory.spec 0).clientState s
            (findSinkCycStep (env, (b, (bestB, bestTin)))) = s := by
          unfold findSinkCycStep
          rw [clientState_bind_read, ite_eq_left hit0,
            clientState_bind_read, hu_m, clientState_bind_read, hv_m,
            clientState_bind_read, htu_m, clientState_bind_read, htv_m,
            hhi_eq, hthi_eq, clientState_bind_read, hptr_m]
          split_ifs <;> rw [clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory s
            ((Memory.spec w).clientHistory s (findSinkCycStep (env, (b, (bestB, bestTin))))) := by
          unfold findSinkCycStep
          refine validHistory_read_bind (by omega) ?_; rw [ite_eq_left hit0]
          refine validHistory_read_bind (by omega) ?_; rw [hu_m]
          refine validHistory_read_bind (by omega) ?_; rw [hv_m]
          refine validHistory_read_bind (by have := (Q.ep1 bF).isLt; omega) ?_; rw [htu_m]
          refine validHistory_read_bind (by have := (Q.ep2 bF).isLt; omega) ?_; rw [htv_m]
          rw [hhi_eq, hthi_eq]
          refine validHistory_read_bind (by have := (T.hiEp bF).isLt; omega) ?_; rw [hptr_m]
          split_ifs <;> exact validHistory_pure _ _ _
        have hmc1 : memoryCost (findSinkCycStep (env, (b, (bestB, bestTin)))) s ≤ 6 := by
          unfold findSinkCycStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            ite_eq_left hit0, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read, hu_m, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read, hv_m, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read, htu_m, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read, htv_m, hhi_eq, hthi_eq, memoryCost_bind', memoryCost_read,
            clientResult_read, clientState_read, hptr_m]
          split_ifs <;> rw [memoryCost_pure]
        have hpos1 : 0 < bestTin' → ∃ hb' : bestB' < Q.m, ¬T.IsTreeEdge ⟨bestB', hb'⟩ ∧
            ptr (T.hiEp ⟨bestB', hb'⟩) = ⟨bestB', hb'⟩ ∧
            bestTin' = T.tin (T.hiEp ⟨bestB', hb'⟩) + 1 := by
          dsimp only [bestB', bestTin']
          split_ifs with hc
          · intro _; exact ⟨bF.isLt, ht, Fin.ext hc.1, rfl⟩
          · exact hpos
        have hmax1 : ∀ e : Fin Q.m, e.val < b + 1 → ¬T.IsTreeEdge e → ptr (T.hiEp e) = e →
            T.tin (T.hiEp e) + 1 ≤ bestTin' := fun e he hnt hpe => by
          dsimp only [bestB', bestTin']
          by_cases heb : e.val = b
          · have hEq : e = bF := Fin.ext heb
            subst hEq
            have hpval : (ptr (T.hiEp bF)).val = b := congrArg Fin.val hpe
            split_ifs with hc
            · exact le_rfl
            · have : ¬bestTin ≤ T.tin (T.hiEp bF) := fun h => hc ⟨hpval, h⟩
              omega
          · have h1 := hmax e (by omega) hnt hpe
            split_ifs with hc
            · omega
            · exact h1
        have hih := ih (b + 1) bestB' bestTin' (by omega) hpos1 hmax1
        have hreq : (Memory.spec 0).clientResult s
            (iterate findSinkCycStep env (rem + 1) (b, (bestB, bestTin))) =
            (Memory.spec 0).clientResult s
              (iterate findSinkCycStep env rem (b + 1, (bestB', bestTin'))) := by
          conv_lhs => unfold iterate
          rw [clientResult_bind, hres1, hst1]
        refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
          by simpa only [hreq] using hih.2.2.2.2.1,
          by simpa only [hreq] using hih.2.2.2.2.2⟩
  have hres := hgo Q.m 0 0 0 (Nat.zero_add _) (fun h => by omega) (fun _ h => by omega)
  refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, ?_⟩
  have hr_hi : T.root = T.hiEp (ptr T.root) :=
    ((mem_cactusCycVerts_iff h2 htriv T (ptr T.root) T.root).mp
      (hptr_inc T.root)).resolve_right (fun ⟨hnr, _⟩ => hnr rfl)
  have hroot_le := hres.2.2.2.2.2 (ptr T.root) (hptr_nt T.root) (hr_hi ▸ rfl)
  obtain ⟨hb_lt, hb_nt, hb_ptr, hb_tin⟩ := hres.2.2.2.2.1 (by omega)
  let b_star : Fin Q.m := ⟨((Memory.spec 0).clientResult s (findSinkCycProg (env, Q.m))).2.1, hb_lt⟩
  refine ⟨b_star, rfl, hb_nt, fun x hx => ?_⟩
  rcases (mem_cactusCycVerts_iff h2 htriv T b_star x).mp hx with rfl | ⟨hx_nr, hx_up⟩
  · exact hb_ptr
  · rcases (mem_cactusCycVerts_iff h2 htriv T (ptr x) x).mp (hptr_inc x) with hhi_eq | ⟨_, hup_eq⟩
    · exfalso
      have hle := hres.2.2.2.2.2 (ptr x) (hptr_nt x) (hhi_eq ▸ rfl)
      have hlt := ((T.mem_outBackEdges_iff x b_star).mp
        ((cactusUpBack_eq_iff h2 htriv T hx_nr b_star).mp hx_up)).2.2
      rw [← hhi_eq] at hle
      have hb_tin' : ((Memory.spec 0).clientResult s
          (iterate findSinkCycStep env Q.m (0, (0, 0)))).2.2 = T.tin (T.hiEp b_star) + 1 := hb_tin
      rw [hb_tin'] at hle; omega
    · exact hup_eq.symm.trans hx_up

end Papers.arxiv_2605_13074
