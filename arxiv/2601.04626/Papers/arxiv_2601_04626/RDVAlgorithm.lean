module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Using
   Ray-shooting Queries for Sublinear Algorithms for Dominating Sets in RDV Graphs",
   arXiv:2601.04626, https://arxiv.org/abs/2601.04626. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04626.BoothJohnson
public import Papers.arxiv_2601_04626.DataStructures
public import Papers.arxiv_2601_04626.Geometry
public import Papers.arxiv_2601_04626.Preprocessing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 1: Client Implementation, Lemmas `opAlemma` and `opBlemma`, and Operation Counts

This module formalizes Algorithm 1 (`alg:reformulated_domset`, `main.tex:659-723`) of Biedl and
Gokhale (`arXiv:2601.04626`) as an adaptive client over `rdvAlgoSpec n`, together with its
semantic correctness proof and exact amortized operation bounds:

- **Algorithm 1 (`rdvDomSetClient`)**: uses only the geometric segments `hSeg`, `vSeg` and the
  bottom-sorted list `botSorted` over `PST`, `HorizRay`, `VertRay`, and `DomArray`.
- **Directionality of downward ray hits (`downwardRayHits_imp_le`, `main.tex:609-612`)**:
  every horizontal segment $\mathbf{h}(z_p)$ hit by the downward ray from $\mathbf{v}(z_q)$
  satisfies $p \le q$.
- **Operation B specification (`opBClient_spec`, Lemma `opBlemma`, `main.tex:583-656`)**:
  exact closed-neighborhood domination via `markDownwardLoop` ($N_{\le}[z_q]$) and
  `markRightwardLoop` ($N_{>}[z_q]$), with exact amortized operation bound.
- **Full client correctness & weighted op counts (`rdvDomSetClient_correct_and_rate`)**,
  specializing to **Lemma `opAlemma` (`lem_opA`, `≤ 3 * n` PST ops)** and **Lemma `opBlemma`
  (`lem_opB`, `≤ 7 * n` ray-shooting ops)**.

Cost contracts (`CostHoare`, `CostHoare.link`) and `Asymptotics.IsBigO` theorems (`thm_main`,
`cor_overmars_n_log_sq_n`, `thm_maxIndepSet_n_log_n`) are proved in `RDVCost.lean`.
All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_04626

open Cslib.DataStructure

private local instance instHasStepFnRdvAlgoSpec (n : ℕ) :
    (rdvAlgoSpec n).HasStepFn (rdvAlgoStepFn n) :=
  instHasStepFnProduct _ _

/-! ### 1. Algorithm 1 and Section 5 Client Definitions (`main.tex:659-723, 880-886`) -/

section ClientDef

/-- Initialize `S_H` and `S_V` by inserting every vertex's horizontal and vertical segment
(`main.tex:669-673`). -/
def initRayStructuresAux {n : ℕ} (hSeg : Fin n → HorizSeg) (vSeg : Fin n → VertSeg) :
    List (Fin n) → (rdvAlgoSpec n).Client Unit
  | [] => pure ()
  | i :: rest => do
    hRayInsert i (hSeg i)
    vRayInsert i (vSeg i)
    initRayStructuresAux hSeg vSeg rest

/-- Initialize `S_H` and `S_V` for all vertices `0, ..., n - 1` (`main.tex:669-673`). -/
def initRayStructures {n : ℕ} (hSeg : Fin n → HorizSeg) (vSeg : Fin n → VertSeg) :
    (rdvAlgoSpec n).Client Unit :=
  initRayStructuresAux hSeg vSeg (List.finRange n)

/-- Transfer from the front of the bottom-sorted list `L` into the priority search tree `P` all
vertices `p` with `yi ≤ (vSeg p).yMax` (`main.tex:676-678`). -/
def transferToPST {n : ℕ} (vSeg : Fin n → VertSeg) (yi : ℕ) :
    List (Fin n) → (rdvAlgoSpec n).Client (List (Fin n))
  | [] => pure []
  | p :: rest =>
    if yi ≤ (vSeg p).yMax then do
      pstInsert p (vSeg p).x p.val
      transferToPST vSeg yi rest
    else
      pure (p :: rest)

/-- Operation B, Phase 1 (`main.tex:688-700`): shoot a downward ray from the top end of
$\mathbf{v}(z_q)$ in `S_H` repeatedly, marking and deleting every hit vertex whose horizontal
segment lies in the $y$-range of $\mathbf{v}(z_q)$. -/
def markDownwardLoop {n : ℕ} (hSeg : Fin n → HorizSeg) (vSeg : Fin n → VertSeg)
    (q : Fin n) : ℕ → (rdvAlgoSpec n).Client Unit
  | 0 => pure ()
  | fuel + 1 => do
    match ← hRayShoot (vSeg q).x (vSeg q).yMin with
    | none => pure ()
    | some p =>
      if (hSeg p).y ≤ (vSeg q).yMax then do
        domMark p
        hRayDelete p
        vRayDelete p
        markDownwardLoop hSeg vSeg q fuel
      else
        pure ()

/-- Operation B, Phase 2 (`main.tex:702-714`): shoot a rightward ray from the left end of
$\mathbf{h}(z_q)$ in `S_V` repeatedly, marking and deleting every hit vertex whose vertical
segment lies in the $x$-range of $\mathbf{h}(z_q)$. -/
def markRightwardLoop {n : ℕ} (hSeg : Fin n → HorizSeg) (vSeg : Fin n → VertSeg)
    (q : Fin n) : ℕ → (rdvAlgoSpec n).Client Unit
  | 0 => pure ()
  | fuel + 1 => do
    match ← vRayShoot (hSeg q).xMin (hSeg q).y with
    | none => pure ()
    | some p =>
      if (vSeg p).x ≤ (hSeg q).xMax then do
        domMark p
        hRayDelete p
        vRayDelete p
        markRightwardLoop hSeg vSeg q fuel
      else
        pure ()

/-- **Operation B (`main.tex:688-714`)**: mark all undominated vertices in $N[z_q]$ as dominated
and remove their segments from `S_H` and `S_V`. -/
def opBClient {n : ℕ} (hSeg : Fin n → HorizSeg) (vSeg : Fin n → VertSeg) (q : Fin n) :
    (rdvAlgoSpec n).Client Unit := do
  markDownwardLoop hSeg vSeg q (n + 1)
  markRightwardLoop hSeg vSeg q (n + 1)

/-- Conditional dominating-set update inside `rdvIterStep`: no-op if `isD = true`, otherwise
queries `P` for the maximum active vertex `q` and invokes Operation B (`opBClient`) on `q`. -/
private def rdvIterBranch {n : ℕ} (hSeg : Fin n → HorizSeg) (vSeg : Fin n → VertSeg)
    (i : Fin n) (isD : Bool) (D : Finset (Fin n)) : (rdvAlgoSpec n).Client (Finset (Fin n)) :=
  if isD then
    pure D
  else do
    match ← pstRangeMax (hSeg i).xMin (hSeg i).xMax with
    | none => pure D
    | some q => do
      opBClient hSeg vSeg q
      pure (insert q D)

/-- Single main-loop iteration `i` of Algorithm 1 (`main.tex:675-721`). -/
def rdvIterStep {n : ℕ} (hSeg : Fin n → HorizSeg) (vSeg : Fin n → VertSeg)
    (i : Fin n) (rem : List (Fin n)) (D : Finset (Fin n)) :
    (rdvAlgoSpec n).Client (List (Fin n) × Finset (Fin n)) := do
  let rem' ← transferToPST vSeg (hSeg i).y rem
  let isD ← domCheck i
  let D' ← rdvIterBranch hSeg vSeg i isD D
  pstDelete i
  pure (rem', D')

/-- First `k` main-loop iterations (`0 ≤ k ≤ n`) of Algorithm 1. -/
def rdvIterPrefix {n : ℕ} (hSeg : Fin n → HorizSeg) (vSeg : Fin n → VertSeg)
    (botSorted : List (Fin n)) : (k : ℕ) → k ≤ n →
    (rdvAlgoSpec n).Client (List (Fin n) × Finset (Fin n))
  | 0, _ => pure (botSorted, ∅)
  | k + 1, hk => do
    let (rem, D) ← rdvIterPrefix hSeg vSeg botSorted k (Nat.le_of_succ_le hk)
    rdvIterStep hSeg vSeg ⟨k, hk⟩ rem D

/-- **Algorithm 1 (`alg:reformulated_domset`, `main.tex:659-723`)**: initializes `S_H` and `S_V`,
runs all `n` iterations with `P`, `S_H`, `S_V`, and returns the chosen dominating-set indices. -/
def rdvDomSetClient {n : ℕ} (hSeg : Fin n → HorizSeg) (vSeg : Fin n → VertSeg)
    (botSorted : List (Fin n)) : (rdvAlgoSpec n).Client (Finset (Fin n)) := do
  initRayStructures hSeg vSeg
  let (_, D) ← rdvIterPrefix hSeg vSeg botSorted n le_rfl
  pure D

/-- Weighted operation-count bound for Algorithm 1 under arbitrary per-kind weights `rate`. -/
@[expose]
def rdvRateBound (rate : RdvOpKind → ℕ) (n : ℕ) : ℕ :=
  n * (rate .hRayInsert + rate .vRayInsert + rate .pstInsert + rate .pstDelete +
    rate .pstRangeMax + rate .hRayShoot + rate .vRayShoot +
    max (rate .hRayShoot) (rate .vRayShoot) + rate .hRayDelete + rate .vRayDelete +
    2 * rate .domArray)

/-- Characterization of `rdvRateBound`. -/
theorem rdvRateBound_eq (rate : RdvOpKind → ℕ) (n : ℕ) :
    rdvRateBound rate n =
      n * (rate .hRayInsert + rate .vRayInsert + rate .pstInsert + rate .pstDelete +
        rate .pstRangeMax + rate .hRayShoot + rate .vRayShoot +
        max (rate .hRayShoot) (rate .vRayShoot) + rate .hRayDelete + rate .vRayDelete +
        2 * rate .domArray) := rfl

end ClientDef

/-! ### 2. Geometric & Directional Lemmas for Nice RDV Segments -/

section GeometricLemmas

variable {V W : Type*} {G : SimpleGraph V}

/-- **Directionality of downward ray hits (`main.tex:609-612`)**: in a nice RDV representation
ordered bottom-up, whenever the downward ray from the top end of $\mathbf{v}(z_q)$ hits
$\mathbf{h}(z_p)$, we necessarily have $p \le q$. -/
theorem downwardRayHits_imp_le [Fintype W] [DecidableEq W] (R : RDVRep G W)
    (O : OrderedChildren R.isTree R.root) (hnice : R.IsNice) {n : ℕ} {order : Fin n ≃ V}
    (hord : R.IsBottomUpOrder order) {p q : Fin n}
    (hhit : DownwardRayHits (vertSeg R O (order q)).x (vertSeg R O (order q)).yMin
      (horizSeg R O (order p))) :
    p ≤ q := by
  by_contra hlt
  push Not at hlt
  have hord' := R.isBottomUpOrder_iff.mp hord
  have hhit' := downwardRayHits_iff.mp hhit
  have hy_ge : R.depth (R.top (order q)) ≤ R.depth (R.top (order p)) := by
    simpa only [vertSeg_yMin, horizSeg_y] using hhit'.2.2
  have hy_le : R.depth (R.top (order p)) ≤ R.depth (R.top (order q)) := hord' q p hlt.le
  have hy_eq : treeDepth R.isTree R.root (R.top (order p)) =
      treeDepth R.isTree R.root (R.top (order q)) := by
    rw [← R.depth_eq, ← R.depth_eq]
    omega
  have hne_top : R.top (order p) ≠ R.top (order q) := fun h =>
    (ne_of_gt hlt) (order.injective (hnice.top_injective h))
  have hdisj := xRange_disjoint_of_ne_of_depth_eq O hne_top hy_eq
  have hself := segIntersects_iff.mp (self_segIntersects R O (order q))
  have hx1 : xCoord O (R.top (order p)) ≤ xCoord O (R.bot (order q)) := by
    simpa only [horizSeg_xMin, vertSeg_x] using hhit'.1
  have hx2 : xCoord O (R.bot (order q)) ≤ xMaxCoord O (R.top (order p)) := by
    simpa only [horizSeg_xMax, vertSeg_x] using hhit'.2.1
  have hx3 : xCoord O (R.top (order q)) ≤ xCoord O (R.bot (order q)) := by
    simpa only [horizSeg_xMin, vertSeg_x] using hself.1
  have hx4 : xCoord O (R.bot (order q)) ≤ xMaxCoord O (R.top (order q)) := by
    simpa only [horizSeg_xMax, vertSeg_x] using hself.2.1
  omega

/-- Symmetric closed-neighborhood equivalence for arbitrary pairs `p, q : Fin n` in a bottom-up
order: $z_p \in N[z_q]$ iff either $\mathbf{h}(z_p)$ intersects $\mathbf{v}(z_q)$ or
$\mathbf{h}(z_q)$ intersects $\mathbf{v}(z_p)$. -/
theorem mem_closedNeighborSet_iff_segIntersects_or [Fintype W] [DecidableEq W] (R : RDVRep G W)
    (O : OrderedChildren R.isTree R.root) {n : ℕ} {order : Fin n ≃ V}
    (hord : R.IsBottomUpOrder order) (p q : Fin n) :
    order p ∈ closedNeighborSet G (order q) ↔
      SegIntersects (horizSeg R O (order p)) (vertSeg R O (order q)) ∨
      SegIntersects (horizSeg R O (order q)) (vertSeg R O (order p)) := by
  constructor
  · intro hmem
    rcases le_total p q with hpq | hqp
    · left
      exact (mem_closedNeighborSet_iff_segIntersects R O hord hpq).mp
        (mem_closedNeighborSet_comm.mp hmem)
    · right
      exact (mem_closedNeighborSet_iff_segIntersects R O hord hqp).mp hmem
  · rintro (hpq | hqp)
    · have hmem := (segIntersects_horizSeg_vertSeg_iff R O (order p) (order q)).mp hpq
      exact R.mem_closedNeighborSet_iff_path_inter.mpr ⟨R.top (order p), hmem, R.top_mem_path _⟩
    · have hmem := (segIntersects_horizSeg_vertSeg_iff R O (order q) (order p)).mp hqp
      exact R.mem_closedNeighborSet_iff_path_inter.mpr ⟨R.top (order q), R.top_mem_path _, hmem⟩

end GeometricLemmas

/-! ### 3. Weighted Accounting Helpers & Component Specifications -/

section Proofs

/-- Weighted sum of operations in a history according to `rate`. -/
@[expose]
def rdvWeight {n : ℕ} (rate : RdvOpKind → ℕ) (os : List (rdvAlgoSpec n).Op) : ℕ :=
  (os.map fun o => rate (rdvOpKind o)).sum

/-- Empty history has weight `0`. -/
theorem rdvWeight_nil {n : ℕ} (rate : RdvOpKind → ℕ) :
    rdvWeight (n := n) rate [] = 0 := rfl

/-- Weight of a cons history. -/
theorem rdvWeight_cons {n : ℕ} (rate : RdvOpKind → ℕ) (o : (rdvAlgoSpec n).Op)
    (os : List (rdvAlgoSpec n).Op) :
    rdvWeight rate (o :: os) = rate (rdvOpKind o) + rdvWeight rate os := by
  simp only [rdvWeight, List.map_cons, List.sum_cons]

/-- Weight distributes over list append. -/
theorem rdvWeight_append {n : ℕ} (rate : RdvOpKind → ℕ)
    (xs ys : List (rdvAlgoSpec n).Op) :
    rdvWeight rate (xs ++ ys) = rdvWeight rate xs + rdvWeight rate ys := by
  simp only [rdvWeight, List.map_append, List.sum_append]

/-- Number of currently undominated vertices in `DomArray.State n`. -/
def undomCount {n : ℕ} (sD : DomArray.State n) : ℕ :=
  (Finset.univ.filter fun p : Fin n => sD p = false).card

/-- Initially all `n` vertices are undominated. -/
theorem undomCount_empty (n : ℕ) : undomCount (DomArray.empty n) = n := by
  simp [undomCount, DomArray.empty_apply]

private theorem undomCount_le (n : ℕ) (sD : DomArray.State n) : undomCount sD ≤ n := by
  calc undomCount sD ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

private theorem undomCount_mark {n : ℕ} (sD : DomArray.State n) {p : Fin n} (hp : sD p = false) :
    undomCount (Function.update sD p true) + 1 = undomCount sD := by
  have heq : (Finset.univ.filter fun x : Fin n => Function.update sD p true x = false) =
      (Finset.univ.filter fun x : Fin n => sD x = false).erase p := by
    ext x
    by_cases hxp : x = p
    · subst hxp; simp
    · simp [hxp]
  have hmem : p ∈ Finset.univ.filter (fun x : Fin n => sD x = false) := by
    simp [hp]
  rw [undomCount, undomCount, heq, Finset.card_erase_add_one hmem]

/-- Synchronization invariant between `S_H`, `S_V`, and `DomArray`: a segment is stored iff its
vertex is currently undominated (`main.tex:593, 639`). -/
def RaySync {n : ℕ} (hSeg : Fin n → HorizSeg) (vSeg : Fin n → VertSeg)
    (s : (rdvAlgoSpec n).State) : Prop :=
  (∀ p : Fin n, s.2.1 p = if s.2.2.2 p then none else some (hSeg p)) ∧
  (∀ p : Fin n, s.2.2.1 p = if s.2.2.2 p then none else some (vSeg p))

/-- Amortized potential weight per undominated vertex for Operation B. -/
@[expose]
def potDomRate (rate : RdvOpKind → ℕ) : ℕ :=
  max (rate .hRayShoot) (rate .vRayShoot) + rate .hRayDelete + rate .vRayDelete + rate .domArray

/-- Characterization of `potDomRate`. -/
theorem potDomRate_eq (rate : RdvOpKind → ℕ) :
    potDomRate rate =
      max (rate .hRayShoot) (rate .vRayShoot) + rate .hRayDelete + rate .vRayDelete +
        rate .domArray := rfl

private theorem horizPairwiseDisjoint_of_raySync {n : ℕ} (hSeg : Fin n → HorizSeg)
    (vSeg : Fin n → VertSeg) (hdisjH : ∀ i j, i ≠ j → HorizDisjoint (hSeg i) (hSeg j))
    {s : (rdvAlgoSpec n).State} (hsync : RaySync hSeg vSeg s) :
    HorizRay.PairwiseDisjoint s.2.1 := by
  intro i j si sj hij hsi hsj
  rw [hsync.1 i] at hsi
  rw [hsync.1 j] at hsj
  cases hdi : s.2.2.2 i
  · cases hdj : s.2.2.2 j
    · simp only [hdi, Bool.false_eq_true, ↓reduceIte] at hsi
      simp only [hdj, Bool.false_eq_true, ↓reduceIte] at hsj
      cases hsi; cases hsj
      exact hdisjH i j hij
    · simp only [hdj, ↓reduceIte] at hsj; cases hsj
  · simp only [hdi, ↓reduceIte] at hsi; cases hsi

private theorem vertPairwiseDisjoint_of_raySync {n : ℕ} (hSeg : Fin n → HorizSeg)
    (vSeg : Fin n → VertSeg) (hdisjV : ∀ i j, i ≠ j → VertDisjoint (vSeg i) (vSeg j))
    {s : (rdvAlgoSpec n).State} (hsync : RaySync hSeg vSeg s) :
    VertRay.PairwiseDisjoint s.2.2.1 := by
  intro i j si sj hij hsi hsj
  rw [hsync.2 i] at hsi
  rw [hsync.2 j] at hsj
  cases hdi : s.2.2.2 i
  · cases hdj : s.2.2.2 j
    · simp only [hdi, Bool.false_eq_true, ↓reduceIte] at hsi
      simp only [hdj, Bool.false_eq_true, ↓reduceIte] at hsj
      cases hsi; cases hsj
      exact hdisjV i j hij
    · simp only [hdj, ↓reduceIte] at hsj; cases hsj
  · simp only [hdi, ↓reduceIte] at hsi; cases hsi

private theorem initRayStructuresAux_spec {n : ℕ} (hSeg : Fin n → HorizSeg)
    (vSeg : Fin n → VertSeg)
    (hdisjH : ∀ i j, i ≠ j → HorizDisjoint (hSeg i) (hSeg j))
    (hdisjV : ∀ i j, i ≠ j → VertDisjoint (vSeg i) (vSeg j))
    (rate : RdvOpKind → ℕ) (l : List (Fin n)) (hnodup : l.Nodup)
    (s : (rdvAlgoSpec n).State)
    (habsH : ∀ i ∈ l, s.2.1 i = none)
    (habsV : ∀ i ∈ l, s.2.2.1 i = none)
    (hcurH : ∀ j seg, s.2.1 j = some seg → seg = hSeg j)
    (hcurV : ∀ j seg, s.2.2.1 j = some seg → seg = vSeg j) :
    let (_, s', os) := (rdvAlgoSpec n).runClient s (initRayStructuresAux hSeg vSeg l)
    (rdvAlgoSpec n).ValidHistory s os ∧
    s'.1 = s.1 ∧ s'.2.2.2 = s.2.2.2 ∧
    (∀ i, s'.2.1 i = if i ∈ l then some (hSeg i) else s.2.1 i) ∧
    (∀ i, s'.2.2.1 i = if i ∈ l then some (vSeg i) else s.2.2.1 i) ∧
    rdvWeight rate os = l.length * (rate .hRayInsert + rate .vRayInsert) := by
  induction l generalizing s with
  | nil =>
    simp [initRayStructuresAux, rdvWeight]
  | cons a t ih =>
    simp only [List.nodup_cons] at hnodup
    have haH : s.2.1 a = none := habsH a List.mem_cons_self
    have haV : s.2.2.1 a = none := habsV a List.mem_cons_self
    have hvalH : (rdvAlgoSpec n).valid s (.inr (.inl (.insert a (hSeg a)))) := by
      refine ⟨haH, fun j seg' hsj => ?_⟩
      have hne : a ≠ j := fun h => by subst h; rw [haH] at hsj; cases hsj
      rw [hcurH j seg' hsj]
      exact hdisjH a j hne
    let s₁ : (rdvAlgoSpec n).State :=
      (s.1, Function.update s.2.1 a (some (hSeg a)), s.2.2.1, s.2.2.2)
    have hvalV : (rdvAlgoSpec n).valid s₁ (.inr (.inr (.inl (.insert a (vSeg a))))) := by
      refine ⟨haV, fun j seg' hsj => ?_⟩
      have hne : a ≠ j := fun h => by subst h; rw [haV] at hsj; cases hsj
      rw [hcurV j seg' hsj]
      exact hdisjV a j hne
    let s₂ : (rdvAlgoSpec n).State :=
      (s.1, Function.update s.2.1 a (some (hSeg a)),
        Function.update s.2.2.1 a (some (vSeg a)), s.2.2.2)
    have hih := ih hnodup.2 s₂
      (fun i hi => by
        have hne : i ≠ a := fun h => hnodup.1 (h ▸ hi)
        simp only [s₂, Function.update_of_ne hne]
        exact habsH i (List.mem_cons_of_mem a hi))
      (fun i hi => by
        have hne : i ≠ a := fun h => hnodup.1 (h ▸ hi)
        simp only [s₂, Function.update_of_ne hne]
        exact habsV i (List.mem_cons_of_mem a hi))
      (fun j seg hsj => by
        by_cases hja : j = a
        · subst hja; simp only [s₂, Function.update_self] at hsj; cases hsj; rfl
        · simp only [s₂, Function.update_of_ne hja] at hsj; exact hcurH j seg hsj)
      (fun j seg hsj => by
        by_cases hja : j = a
        · subst hja; simp only [s₂, Function.update_self] at hsj; cases hsj; rfl
        · simp only [s₂, Function.update_of_ne hja] at hsj; exact hcurV j seg hsj)
    have hbind : (rdvAlgoSpec n).runClient s (initRayStructuresAux hSeg vSeg (a :: t)) =
        let (v, s', os') := (rdvAlgoSpec n).runClient s₂ (initRayStructuresAux hSeg vSeg t)
        (v, s', .inr (.inl (.insert a (hSeg a))) ::
          .inr (.inr (.inl (.insert a (vSeg a)))) :: os') := by
      have h1 := StateTransitionSpec.runClient_lift_bind (D := rdvAlgoSpec n) s
        (.inr (.inl (.insert a (hSeg a))))
        (fun _ => do vRayInsert a (vSeg a); initRayStructuresAux hSeg vSeg t)
      have h2 := StateTransitionSpec.runClient_lift_bind (D := rdvAlgoSpec n) s₁
        (.inr (.inr (.inl (.insert a (vSeg a)))))
        (fun _ => initRayStructuresAux hSeg vSeg t)
      exact h1.trans (congrArg (fun p => match p with
        | (v, s', os') =>
          (v, s', Sum.inr (Sum.inl (HorizRay.Op.insert a (hSeg a))) :: os')) h2)
    dsimp only
    rw [hbind]
    rcases hrun : (rdvAlgoSpec n).runClient s₂ (initRayStructuresAux hSeg vSeg t) with ⟨_, s', os'⟩
    rw [hrun] at hih
    dsimp only at hih ⊢
    obtain ⟨hvh, hs1, hsD, hsH', hsV', hw'⟩ := hih
    refine ⟨⟨hvalH, hvalV, hvh⟩, hs1, hsD, ?_, ?_, ?_⟩
    · intro i
      rw [hsH' i]
      by_cases hit : i ∈ t
      · simp [hit]
      · by_cases hia : i = a
        · subst hia; simp [s₂, hit]
        · simp [s₂, hit, hia]
    · intro i
      rw [hsV' i]
      by_cases hit : i ∈ t
      · simp [hit]
      · by_cases hia : i = a
        · subst hia; simp [s₂, hit]
        · simp [s₂, hit, hia]
    · rw [rdvWeight_cons, rdvWeight_cons, rdvOpKind_hRayInsert, rdvOpKind_vRayInsert, hw',
        List.length_cons]
      ring

/-- Specification of `initRayStructures` from `rdvInit n`: inserts all `n` horizontal and vertical
segments into `S_H` and `S_V`, establishing `RaySync` with exact weighted cost. -/
theorem initRayStructures_spec {n : ℕ} (hSeg : Fin n → HorizSeg)
    (vSeg : Fin n → VertSeg)
    (hdisjH : ∀ i j, i ≠ j → HorizDisjoint (hSeg i) (hSeg j))
    (hdisjV : ∀ i j, i ≠ j → VertDisjoint (vSeg i) (vSeg j))
    (rate : RdvOpKind → ℕ) :
    let (_, s', os) := (rdvAlgoSpec n).runClient (rdvInit n) (initRayStructures hSeg vSeg)
    (rdvAlgoSpec n).ValidHistory (rdvInit n) os ∧
    s'.1 = PST.empty n ∧ s'.2.2.2 = DomArray.empty n ∧
    RaySync hSeg vSeg s' ∧
    rdvWeight rate os = n * (rate .hRayInsert + rate .vRayInsert) := by
  have h := initRayStructuresAux_spec hSeg vSeg hdisjH hdisjV rate (List.finRange n)
    (List.nodup_finRange n) (rdvInit n) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  dsimp only [initRayStructures] at h ⊢
  rcases hrun : (rdvAlgoSpec n).runClient (rdvInit n)
      (initRayStructuresAux hSeg vSeg (List.finRange n)) with ⟨_, s', os⟩
  rw [hrun] at h
  dsimp only at h ⊢
  obtain ⟨hvh, hs1, hsD, hsH, hsV, hw⟩ := h
  refine ⟨hvh, hs1, hsD, ⟨?_, ?_⟩, ?_⟩
  · intro p; rw [hsH p, hsD]; simp only [List.mem_finRange, ↓reduceIte]; rfl
  · intro p; rw [hsV p, hsD]; simp only [List.mem_finRange, ↓reduceIte]; rfl
  · simpa only [List.length_finRange] using hw

private theorem transferToPST_spec {n : ℕ} (vSeg : Fin n → VertSeg) (yi : ℕ)
    (rate : RdvOpKind → ℕ) (rem : List (Fin n)) (hnodup : rem.Nodup)
    (hpw : rem.Pairwise (fun a b => (vSeg b).yMax ≤ (vSeg a).yMax))
    (s : (rdvAlgoSpec n).State) (habs : ∀ p ∈ rem, s.1 p = none) :
    let (rem', s', os) := (rdvAlgoSpec n).runClient s (transferToPST vSeg yi rem)
    (rdvAlgoSpec n).ValidHistory s os ∧
    s'.2 = s.2 ∧
    rem'.Nodup ∧
    rem'.Pairwise (fun a b => (vSeg b).yMax ≤ (vSeg a).yMax) ∧
    (∀ p, p ∈ rem' ↔ p ∈ rem ∧ (vSeg p).yMax < yi) ∧
    (∀ p, s'.1 p = if p ∈ rem ∧ yi ≤ (vSeg p).yMax then some ((vSeg p).x, p.val) else s.1 p) ∧
    rem'.length ≤ rem.length ∧
    rdvWeight rate os + rate .pstInsert * rem'.length = rate .pstInsert * rem.length := by
  induction rem generalizing s with
  | nil =>
    simp [transferToPST, rdvWeight]
  | cons a t ih =>
    simp only [List.nodup_cons, List.pairwise_cons] at hnodup hpw
    by_cases hle : yi ≤ (vSeg a).yMax
    · have hval : (rdvAlgoSpec n).valid s (.inl (.insert a (vSeg a).x a.val)) :=
        habs a List.mem_cons_self
      let s₁ : (rdvAlgoSpec n).State :=
        (Function.update s.1 a (some ((vSeg a).x, a.val)), s.2)
      have hih := ih hnodup.2 hpw.2 s₁ (fun p hp => by
        have hne : p ≠ a := fun h => hnodup.1 (h ▸ hp)
        simp only [s₁, Function.update_of_ne hne]
        exact habs p (List.mem_cons_of_mem a hp))
      have hbind : (rdvAlgoSpec n).runClient s (transferToPST vSeg yi (a :: t)) =
          let (rem', s', os') := (rdvAlgoSpec n).runClient s₁ (transferToPST vSeg yi t)
          (rem', s', .inl (.insert a (vSeg a).x a.val) :: os') := by
        dsimp only [transferToPST]
        simp only [hle, ↓reduceIte]
        exact StateTransitionSpec.runClient_lift_bind (D := rdvAlgoSpec n) s
          (.inl (.insert a (vSeg a).x a.val)) (fun _ => transferToPST vSeg yi t)
      dsimp only
      rw [hbind]
      rcases hrun : (rdvAlgoSpec n).runClient s₁ (transferToPST vSeg yi t) with ⟨rem', s', os'⟩
      rw [hrun] at hih
      dsimp only at hih ⊢
      obtain ⟨hvh, hs2, hnd', hpw', hmem', hs1', hlen', hw'⟩ := hih
      refine ⟨⟨hval, hvh⟩, hs2, hnd', hpw', ?_, ?_, ?_, ?_⟩
      · intro p
        rw [hmem']
        constructor
        · rintro ⟨hpt, hlt⟩; exact ⟨List.mem_cons_of_mem a hpt, hlt⟩
        · rintro ⟨hpa, hlt⟩
          rcases List.mem_cons.mp hpa with rfl | hpt
          · omega
          · exact ⟨hpt, hlt⟩
      · intro p
        rw [hs1' p]
        by_cases hpa : p = a
        · subst hpa
          simp only [List.mem_cons_self, hle, and_self, ↓reduceIte, hnodup.1, false_and,
            s₁, Function.update_self]
        · simp only [List.mem_cons, hpa, false_or, s₁, Function.update_of_ne hpa]
      · simp only [List.length_cons]; omega
      · rw [rdvWeight_cons, rdvOpKind_pstInsert, List.length_cons]
        nlinarith
    · have hstop :
          (rdvAlgoSpec n).runClient s (transferToPST vSeg yi (a :: t)) = (a :: t, s, []) := by
        dsimp only [transferToPST]
        simp only [hle, ↓reduceIte, StateTransitionSpec.runClient_pure']
      dsimp only
      rw [hstop]
      have hall_lt : ∀ p ∈ a :: t, (vSeg p).yMax < yi := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hpt
        · omega
        · have := hpw.1 p hpt; omega
      refine ⟨trivial, rfl, List.nodup_cons.mpr hnodup, List.pairwise_cons.mpr hpw, ?_, ?_,
        le_rfl, by simp [rdvWeight]⟩
      · intro p
        exact ⟨fun hp => ⟨hp, hall_lt p hp⟩, fun ⟨hp, _⟩ => hp⟩
      · intro p
        split_ifs with h
        · exfalso; have := hall_lt p h.1; omega
        · rfl

private theorem markDownwardLoop_spec {n : ℕ} (hSeg : Fin n → HorizSeg)
    (vSeg : Fin n → VertSeg)
    (hdisjH : ∀ i j, i ≠ j → HorizDisjoint (hSeg i) (hSeg j))
    (rate : RdvOpKind → ℕ) (q : Fin n) (fuel : ℕ) (s : (rdvAlgoSpec n).State)
    (hsync : RaySync hSeg vSeg s) (hfuel : undomCount s.2.2.2 < fuel) :
    let (_, s', os) := (rdvAlgoSpec n).runClient s (markDownwardLoop hSeg vSeg q fuel)
    (rdvAlgoSpec n).ValidHistory s os ∧
    s'.1 = s.1 ∧
    RaySync hSeg vSeg s' ∧
    (∀ r : Fin n, s'.2.2.2 r = true ↔ s.2.2.2 r = true ∨ SegIntersects (hSeg r) (vSeg q)) ∧
    rdvWeight rate os +
        (rate .hRayShoot + rate .hRayDelete + rate .vRayDelete + rate .domArray) *
          undomCount s'.2.2.2 ≤
      rate .hRayShoot +
        (rate .hRayShoot + rate .hRayDelete + rate .vRayDelete + rate .domArray) *
          undomCount s.2.2.2 := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    have hval_shoot :
        (rdvAlgoSpec n).valid s (.inr (.inl (.shootDown (vSeg q).x (vSeg q).yMin))) :=
      horizPairwiseDisjoint_of_raySync hSeg vSeg hdisjH hsync
    have hbind_top :
        (rdvAlgoSpec n).runClient s (markDownwardLoop hSeg vSeg q (fuel + 1)) =
        let (v, s', os') := (rdvAlgoSpec n).runClient s
          (match HorizRay.shootDownFn s.2.1 (vSeg q).x (vSeg q).yMin with
           | none => pure ()
           | some p =>
             if (hSeg p).y ≤ (vSeg q).yMax then do
               domMark p; hRayDelete p; vRayDelete p; markDownwardLoop hSeg vSeg q fuel
             else pure ())
        (v, s', .inr (.inl (.shootDown (vSeg q).x (vSeg q).yMin)) :: os') :=
      StateTransitionSpec.runClient_lift_bind (D := rdvAlgoSpec n) s
        (.inr (.inl (.shootDown (vSeg q).x (vSeg q).yMin))) _
    dsimp only
    rw [hbind_top]
    cases hres : HorizRay.shootDownFn s.2.1 (vSeg q).x (vSeg q).yMin with
    | none =>
      rw [StateTransitionSpec.runClient_pure']
      dsimp only
      have hnone := (HorizRay.shootDownFn_eq_none_iff s.2.1 _ _).mp hres
      refine ⟨⟨hval_shoot, trivial⟩, rfl, hsync, ?_, ?_⟩
      · intro r
        constructor
        · intro hr; exact Or.inl hr
        · rintro (hr | hinter)
          · exact hr
          · by_contra hfalse
            have hrf : s.2.2.2 r = false := Bool.eq_false_iff.mpr hfalse
            have hsHr : s.2.1 r = some (hSeg r) := by rw [hsync.1 r, hrf]; rfl
            have hhit : DownwardRayHits (vSeg q).x (vSeg q).yMin (hSeg r) := by
              obtain ⟨h1, h2, h3, _⟩ := segIntersects_iff.mp hinter
              exact downwardRayHits_iff.mpr ⟨h1, h2, h3⟩
            exact hnone r (hSeg r) hsHr hhit
      · rw [rdvWeight_cons, rdvWeight_nil, rdvOpKind_hRayShoot, Nat.add_zero]
    | some p =>
      obtain ⟨segp, hsp, hhitp, hminp⟩ := HorizRay.shootDownFn_eq_some s.2.1 _ _ hres
      have hpf : s.2.2.2 p = false := by
        cases hdp : s.2.2.2 p
        · rfl
        · rw [hsync.1 p, hdp] at hsp; cases hsp
      have hsegp_eq : segp = hSeg p := by
        rw [hsync.1 p, hpf] at hsp; cases hsp; rfl
      subst hsegp_eq
      by_cases hy : (hSeg p).y ≤ (vSeg q).yMax
      · simp only [hy, ↓reduceIte]
        let s₁ : (rdvAlgoSpec n).State :=
          (s.1, s.2.1, s.2.2.1, Function.update s.2.2.2 p true)
        let s₂ : (rdvAlgoSpec n).State :=
          (s.1, Function.update s.2.1 p none, s.2.2.1, Function.update s.2.2.2 p true)
        let s₃ : (rdvAlgoSpec n).State :=
          (s.1, Function.update s.2.1 p none, Function.update s.2.2.1 p none,
            Function.update s.2.2.2 p true)
        have hval_dm : (rdvAlgoSpec n).valid s (.inr (.inr (.inr (.markDom p)))) := hpf
        have hval_hd : (rdvAlgoSpec n).valid s₁ (.inr (.inl (.delete p))) := by
          change (s.2.1 p).isSome; rw [hsp]; rfl
        have hval_vd : (rdvAlgoSpec n).valid s₂ (.inr (.inr (.inl (.delete p)))) := by
          change (s.2.2.1 p).isSome; rw [hsync.2 p, hpf]; rfl
        have hsync₃ : RaySync hSeg vSeg s₃ := by
          refine ⟨fun r => ?_, fun r => ?_⟩
          · by_cases hrp : r = p
            · subst hrp; simp [s₃]
            · simp [s₃, Function.update_of_ne hrp, hsync.1 r]
          · by_cases hrp : r = p
            · subst hrp; simp [s₃]
            · simp [s₃, Function.update_of_ne hrp, hsync.2 r]
        have hundom₃ : undomCount s₃.2.2.2 + 1 = undomCount s.2.2.2 :=
          undomCount_mark s.2.2.2 hpf
        have hih := ih s₃ hsync₃ (by omega)
        have hbind3 : (rdvAlgoSpec n).runClient s
            (do domMark p; hRayDelete p; vRayDelete p; markDownwardLoop hSeg vSeg q fuel) =
            let (v, s', os') := (rdvAlgoSpec n).runClient s₃ (markDownwardLoop hSeg vSeg q fuel)
            (v, s', .inr (.inr (.inr (.markDom p))) :: .inr (.inl (.delete p)) ::
              .inr (.inr (.inl (.delete p))) :: os') := by
          have h1 := StateTransitionSpec.runClient_lift_bind (D := rdvAlgoSpec n) s
            (.inr (.inr (.inr (.markDom p))))
            (fun _ => do hRayDelete p; vRayDelete p; markDownwardLoop hSeg vSeg q fuel)
          have h2 := StateTransitionSpec.runClient_lift_bind (D := rdvAlgoSpec n) s₁
            (.inr (.inl (.delete p)))
            (fun _ => do vRayDelete p; markDownwardLoop hSeg vSeg q fuel)
          have h3 := StateTransitionSpec.runClient_lift_bind (D := rdvAlgoSpec n) s₂
            (.inr (.inr (.inl (.delete p))))
            (fun _ => markDownwardLoop hSeg vSeg q fuel)
          exact h1.trans (congrArg (fun t => match t with
            | (v, s', os') =>
              (v, s', Sum.inr (Sum.inr (Sum.inr (DomArray.Op.markDom p))) :: os'))
            (h2.trans (congrArg (fun t => match t with
              | (v, s', os') =>
                (v, s', Sum.inr (Sum.inl (HorizRay.Op.delete p)) :: os')) h3)))
        rw [hbind3]
        rcases hrun : (rdvAlgoSpec n).runClient s₃ (markDownwardLoop hSeg vSeg q fuel) with
          ⟨_, s', os'⟩
        rw [hrun] at hih
        dsimp only at hih ⊢
        obtain ⟨hvh', hs1', hsync', hdom', hw'⟩ := hih
        have hinter_p : SegIntersects (hSeg p) (vSeg q) := by
          obtain ⟨h1, h2, h3⟩ := downwardRayHits_iff.mp hhitp
          exact segIntersects_iff.mpr ⟨h1, h2, h3, hy⟩
        refine ⟨⟨hval_shoot, hval_dm, hval_hd, hval_vd, hvh'⟩, hs1', hsync', ?_, ?_⟩
        · intro r
          rw [hdom' r]
          by_cases hrp : r = p
          · subst hrp; simp [s₃, hinter_p]
          · simp [s₃, Function.update_of_ne hrp]
        · rw [rdvWeight_cons, rdvWeight_cons, rdvWeight_cons, rdvWeight_cons,
            rdvOpKind_hRayShoot, rdvOpKind_domArray, rdvOpKind_hRayDelete, rdvOpKind_vRayDelete]
          have hmul : (rate .hRayShoot + rate .hRayDelete + rate .vRayDelete + rate .domArray) *
              undomCount s.2.2.2 =
              (rate .hRayShoot + rate .hRayDelete + rate .vRayDelete + rate .domArray) *
                undomCount s₃.2.2.2 +
              (rate .hRayShoot + rate .hRayDelete + rate .vRayDelete + rate .domArray) := by
            rw [← hundom₃, Nat.mul_add, Nat.mul_one]
          omega
      · dsimp only
        simp only [hy, ↓reduceIte]
        rw [StateTransitionSpec.runClient_pure']
        dsimp only
        refine ⟨⟨hval_shoot, trivial⟩, rfl, hsync, ?_, ?_⟩
        · intro r
          constructor
          · intro hr; exact Or.inl hr
          · rintro (hr | hinter)
            · exact hr
            · by_contra hfalse
              have hrf : s.2.2.2 r = false := Bool.eq_false_iff.mpr hfalse
              have hsHr : s.2.1 r = some (hSeg r) := by rw [hsync.1 r, hrf]; rfl
              obtain ⟨h1, h2, h3, h4⟩ := segIntersects_iff.mp hinter
              have hhit_r : DownwardRayHits (vSeg q).x (vSeg q).yMin (hSeg r) :=
                downwardRayHits_iff.mpr ⟨h1, h2, h3⟩
              have hle := hminp r (hSeg r) hsHr hhit_r
              omega
        · rw [rdvWeight_cons, rdvWeight_nil, rdvOpKind_hRayShoot, Nat.add_zero]

private theorem markRightwardLoop_spec {n : ℕ} (hSeg : Fin n → HorizSeg)
    (vSeg : Fin n → VertSeg)
    (hdisjV : ∀ i j, i ≠ j → VertDisjoint (vSeg i) (vSeg j))
    (rate : RdvOpKind → ℕ) (q : Fin n) (fuel : ℕ) (s : (rdvAlgoSpec n).State)
    (hsync : RaySync hSeg vSeg s) (hfuel : undomCount s.2.2.2 < fuel) :
    let (_, s', os) := (rdvAlgoSpec n).runClient s (markRightwardLoop hSeg vSeg q fuel)
    (rdvAlgoSpec n).ValidHistory s os ∧
    s'.1 = s.1 ∧
    RaySync hSeg vSeg s' ∧
    (∀ r : Fin n, s'.2.2.2 r = true ↔ s.2.2.2 r = true ∨ SegIntersects (hSeg q) (vSeg r)) ∧
    rdvWeight rate os +
        (rate .vRayShoot + rate .hRayDelete + rate .vRayDelete + rate .domArray) *
          undomCount s'.2.2.2 ≤
      rate .vRayShoot +
        (rate .vRayShoot + rate .hRayDelete + rate .vRayDelete + rate .domArray) *
          undomCount s.2.2.2 := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    have hval_shoot :
        (rdvAlgoSpec n).valid s (.inr (.inr (.inl (.shootRight (hSeg q).xMin (hSeg q).y)))) :=
      vertPairwiseDisjoint_of_raySync hSeg vSeg hdisjV hsync
    have hbind_top :
        (rdvAlgoSpec n).runClient s (markRightwardLoop hSeg vSeg q (fuel + 1)) =
        let (v, s', os') := (rdvAlgoSpec n).runClient s
          (match VertRay.shootRightFn s.2.2.1 (hSeg q).xMin (hSeg q).y with
           | none => pure ()
           | some p =>
             if (vSeg p).x ≤ (hSeg q).xMax then do
               domMark p; hRayDelete p; vRayDelete p; markRightwardLoop hSeg vSeg q fuel
             else pure ())
        (v, s', .inr (.inr (.inl (.shootRight (hSeg q).xMin (hSeg q).y))) :: os') :=
      StateTransitionSpec.runClient_lift_bind (D := rdvAlgoSpec n) s
        (.inr (.inr (.inl (.shootRight (hSeg q).xMin (hSeg q).y)))) _
    dsimp only
    rw [hbind_top]
    cases hres : VertRay.shootRightFn s.2.2.1 (hSeg q).xMin (hSeg q).y with
    | none =>
      rw [StateTransitionSpec.runClient_pure']
      dsimp only
      have hnone := (VertRay.shootRightFn_eq_none_iff s.2.2.1 _ _).mp hres
      refine ⟨⟨hval_shoot, trivial⟩, rfl, hsync, ?_, ?_⟩
      · intro r
        constructor
        · intro hr; exact Or.inl hr
        · rintro (hr | hinter)
          · exact hr
          · by_contra hfalse
            have hrf : s.2.2.2 r = false := Bool.eq_false_iff.mpr hfalse
            have hsVr : s.2.2.1 r = some (vSeg r) := by rw [hsync.2 r, hrf]; rfl
            have hhit : RightwardRayHits (hSeg q).xMin (hSeg q).y (vSeg r) := by
              obtain ⟨h1, _, h3, h4⟩ := segIntersects_iff.mp hinter
              exact rightwardRayHits_iff.mpr ⟨h3, h4, h1⟩
            exact hnone r (vSeg r) hsVr hhit
      · rw [rdvWeight_cons, rdvWeight_nil, rdvOpKind_vRayShoot, Nat.add_zero]
    | some p =>
      obtain ⟨segp, hsp, hhitp, hminp⟩ := VertRay.shootRightFn_eq_some s.2.2.1 _ _ hres
      have hpf : s.2.2.2 p = false := by
        cases hdp : s.2.2.2 p
        · rfl
        · rw [hsync.2 p, hdp] at hsp; cases hsp
      have hsegp_eq : segp = vSeg p := by
        rw [hsync.2 p, hpf] at hsp; cases hsp; rfl
      subst hsegp_eq
      by_cases hx : (vSeg p).x ≤ (hSeg q).xMax
      · simp only [hx, ↓reduceIte]
        let s₁ : (rdvAlgoSpec n).State :=
          (s.1, s.2.1, s.2.2.1, Function.update s.2.2.2 p true)
        let s₂ : (rdvAlgoSpec n).State :=
          (s.1, Function.update s.2.1 p none, s.2.2.1, Function.update s.2.2.2 p true)
        let s₃ : (rdvAlgoSpec n).State :=
          (s.1, Function.update s.2.1 p none, Function.update s.2.2.1 p none,
            Function.update s.2.2.2 p true)
        have hval_dm : (rdvAlgoSpec n).valid s (.inr (.inr (.inr (.markDom p)))) := hpf
        have hval_hd : (rdvAlgoSpec n).valid s₁ (.inr (.inl (.delete p))) := by
          change (s.2.1 p).isSome; rw [hsync.1 p, hpf]; rfl
        have hval_vd : (rdvAlgoSpec n).valid s₂ (.inr (.inr (.inl (.delete p)))) := by
          change (s.2.2.1 p).isSome; rw [hsp]; rfl
        have hsync₃ : RaySync hSeg vSeg s₃ := by
          refine ⟨fun r => ?_, fun r => ?_⟩
          · by_cases hrp : r = p
            · subst hrp; simp [s₃]
            · simp [s₃, Function.update_of_ne hrp, hsync.1 r]
          · by_cases hrp : r = p
            · subst hrp; simp [s₃]
            · simp [s₃, Function.update_of_ne hrp, hsync.2 r]
        have hundom₃ : undomCount s₃.2.2.2 + 1 = undomCount s.2.2.2 :=
          undomCount_mark s.2.2.2 hpf
        have hih := ih s₃ hsync₃ (by omega)
        have hbind3 : (rdvAlgoSpec n).runClient s
            (do domMark p; hRayDelete p; vRayDelete p; markRightwardLoop hSeg vSeg q fuel) =
            let (v, s', os') := (rdvAlgoSpec n).runClient s₃ (markRightwardLoop hSeg vSeg q fuel)
            (v, s', .inr (.inr (.inr (.markDom p))) :: .inr (.inl (.delete p)) ::
              .inr (.inr (.inl (.delete p))) :: os') := by
          have h1 := StateTransitionSpec.runClient_lift_bind (D := rdvAlgoSpec n) s
            (.inr (.inr (.inr (.markDom p))))
            (fun _ => do hRayDelete p; vRayDelete p; markRightwardLoop hSeg vSeg q fuel)
          have h2 := StateTransitionSpec.runClient_lift_bind (D := rdvAlgoSpec n) s₁
            (.inr (.inl (.delete p)))
            (fun _ => do vRayDelete p; markRightwardLoop hSeg vSeg q fuel)
          have h3 := StateTransitionSpec.runClient_lift_bind (D := rdvAlgoSpec n) s₂
            (.inr (.inr (.inl (.delete p))))
            (fun _ => markRightwardLoop hSeg vSeg q fuel)
          exact h1.trans (congrArg (fun t => match t with
            | (v, s', os') =>
              (v, s', Sum.inr (Sum.inr (Sum.inr (DomArray.Op.markDom p))) :: os'))
            (h2.trans (congrArg (fun t => match t with
              | (v, s', os') =>
                (v, s', Sum.inr (Sum.inl (HorizRay.Op.delete p)) :: os')) h3)))
        rw [hbind3]
        rcases hrun : (rdvAlgoSpec n).runClient s₃ (markRightwardLoop hSeg vSeg q fuel) with
          ⟨_, s', os'⟩
        rw [hrun] at hih
        dsimp only at hih ⊢
        obtain ⟨hvh', hs1', hsync', hdom', hw'⟩ := hih
        have hinter_p : SegIntersects (hSeg q) (vSeg p) := by
          obtain ⟨h3, h4, h1⟩ := rightwardRayHits_iff.mp hhitp
          exact segIntersects_iff.mpr ⟨h1, hx, h3, h4⟩
        refine ⟨⟨hval_shoot, hval_dm, hval_hd, hval_vd, hvh'⟩, hs1', hsync', ?_, ?_⟩
        · intro r
          rw [hdom' r]
          by_cases hrp : r = p
          · subst hrp; simp [s₃, hinter_p]
          · simp [s₃, Function.update_of_ne hrp]
        · rw [rdvWeight_cons, rdvWeight_cons, rdvWeight_cons, rdvWeight_cons,
            rdvOpKind_vRayShoot, rdvOpKind_domArray, rdvOpKind_hRayDelete, rdvOpKind_vRayDelete]
          have hmul : (rate .vRayShoot + rate .hRayDelete + rate .vRayDelete + rate .domArray) *
              undomCount s.2.2.2 =
              (rate .vRayShoot + rate .hRayDelete + rate .vRayDelete + rate .domArray) *
                undomCount s₃.2.2.2 +
              (rate .vRayShoot + rate .hRayDelete + rate .vRayDelete + rate .domArray) := by
            rw [← hundom₃, Nat.mul_add, Nat.mul_one]
          omega
      · dsimp only
        simp only [hx, ↓reduceIte]
        rw [StateTransitionSpec.runClient_pure']
        dsimp only
        refine ⟨⟨hval_shoot, trivial⟩, rfl, hsync, ?_, ?_⟩
        · intro r
          constructor
          · intro hr; exact Or.inl hr
          · rintro (hr | hinter)
            · exact hr
            · by_contra hfalse
              have hrf : s.2.2.2 r = false := Bool.eq_false_iff.mpr hfalse
              have hsVr : s.2.2.1 r = some (vSeg r) := by rw [hsync.2 r, hrf]; rfl
              obtain ⟨h1, h2, h3, h4⟩ := segIntersects_iff.mp hinter
              have hhit_r : RightwardRayHits (hSeg q).xMin (hSeg q).y (vSeg r) :=
                rightwardRayHits_iff.mpr ⟨h3, h4, h1⟩
              have hle := hminp r (vSeg r) hsVr hhit_r
              omega
        · rw [rdvWeight_cons, rdvWeight_nil, rdvOpKind_vRayShoot, Nat.add_zero]

/-- Combined specification of Operation B (`opBClient`, Lemma `opBlemma`, `main.tex:583-656`):
marks exactly all undominated vertices in $N[z_q]$ as dominated and removes them from `S_H` and
`S_V`, with exact amortized potential bound. -/
theorem opBClient_spec {V W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    (R : RDVRep G W) (O : OrderedChildren R.isTree R.root) (hnice : R.IsNice)
    {n : ℕ} {order : Fin n ≃ V} (hord : R.IsBottomUpOrder order)
    (rate : RdvOpKind → ℕ) (q : Fin n) (s : (rdvAlgoSpec n).State)
    (hsync : RaySync (fun i => horizSeg R O (order i)) (fun i => vertSeg R O (order i)) s) :
    let hSeg := fun i => horizSeg R O (order i)
    let vSeg := fun i => vertSeg R O (order i)
    let (_, s', os) := (rdvAlgoSpec n).runClient s (opBClient hSeg vSeg q)
    (rdvAlgoSpec n).ValidHistory s os ∧
    s'.1 = s.1 ∧
    RaySync hSeg vSeg s' ∧
    (∀ r : Fin n, s'.2.2.2 r = true ↔
      s.2.2.2 r = true ∨ order r ∈ closedNeighborSet G (order q)) ∧
    rdvWeight rate os + potDomRate rate * undomCount s'.2.2.2 ≤
      (rate .hRayShoot + rate .vRayShoot) + potDomRate rate * undomCount s.2.2.2 := by
  let hSeg := fun i => horizSeg R O (order i)
  let vSeg := fun i => vertSeg R O (order i)
  have hdisjH : ∀ i j, i ≠ j → HorizDisjoint (hSeg i) (hSeg j) := fun i j hij =>
    horizSeg_disjoint_of_isNice R O hnice (fun h => hij (order.injective h))
  have hdisjV : ∀ i j, i ≠ j → VertDisjoint (vSeg i) (vSeg j) := fun i j hij =>
    vertSeg_disjoint_of_isNice R O hnice (fun h => hij (order.injective h))
  have h1 := markDownwardLoop_spec hSeg vSeg hdisjH rate q (n + 1) s hsync
    (Nat.lt_succ_of_le (undomCount_le n s.2.2.2))
  have hbind : (rdvAlgoSpec n).runClient s (opBClient hSeg vSeg q) =
      let (_, s₁, os₁) := (rdvAlgoSpec n).runClient s (markDownwardLoop hSeg vSeg q (n + 1))
      let (v, s₂, os₂) := (rdvAlgoSpec n).runClient s₁ (markRightwardLoop hSeg vSeg q (n + 1))
      (v, s₂, os₁ ++ os₂) := by
    dsimp only [opBClient]
    exact StateTransitionSpec.runClient_bind _ _ _
  dsimp only
  rw [hbind]
  rcases hrun1 : (rdvAlgoSpec n).runClient s (markDownwardLoop hSeg vSeg q (n + 1)) with
    ⟨_, s₁, os₁⟩
  rw [hrun1] at h1
  dsimp only at h1 ⊢
  obtain ⟨hvh1, hs1P, hsync1, hdom1, hw1⟩ := h1
  have h2 := markRightwardLoop_spec hSeg vSeg hdisjV rate q (n + 1) s₁ hsync1
    (Nat.lt_succ_of_le (undomCount_le n s₁.2.2.2))
  rcases hrun2 : (rdvAlgoSpec n).runClient s₁ (markRightwardLoop hSeg vSeg q (n + 1)) with
    ⟨_, s₂, os₂⟩
  rw [hrun2] at h2
  dsimp only at h2 ⊢
  obtain ⟨hvh2, hs2P, hsync2, hdom2, hw2⟩ := h2
  have hrun_s1 : ((rdvAlgoSpec n).run s os₁).1 = s₁ := by
    have := StateTransitionSpec.run_runClient (D := rdvAlgoSpec n)
      (markDownwardLoop hSeg vSeg q (n + 1)) s
    rw [StateTransitionSpec.clientHistory, StateTransitionSpec.clientState, hrun1] at this
    exact this
  have hmono1 : undomCount s₁.2.2.2 ≤ undomCount s.2.2.2 := by
    apply Finset.card_le_card
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    by_contra hne
    have htr : s.2.2.2 r = true := Bool.eq_true_of_not_eq_false hne
    have htr1 : s₁.2.2.2 r = true := (hdom1 r).mpr (Or.inl htr)
    rw [hr] at htr1; cases htr1
  have hmono2 : undomCount s₂.2.2.2 ≤ undomCount s₁.2.2.2 := by
    apply Finset.card_le_card
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    by_contra hne
    have htr : s₁.2.2.2 r = true := Bool.eq_true_of_not_eq_false hne
    have htr2 : s₂.2.2.2 r = true := (hdom2 r).mpr (Or.inl htr)
    rw [hr] at htr2; cases htr2
  refine ⟨(StateTransitionSpec.validHistory_append s os₁ os₂).mpr ⟨hvh1, hrun_s1 ▸ hvh2⟩,
    hs2P.trans hs1P, hsync2, ?_, ?_⟩
  · intro r
    rw [hdom2 r, hdom1 r, mem_closedNeighborSet_iff_segIntersects_or R O hord r q, or_assoc]
  · rw [rdvWeight_append]
    have hA : rate .hRayShoot + rate .hRayDelete + rate .vRayDelete + rate .domArray ≤
        potDomRate rate := by
      unfold potDomRate; have := le_max_left (rate .hRayShoot) (rate .vRayShoot); omega
    have hB : rate .vRayShoot + rate .hRayDelete + rate .vRayDelete + rate .domArray ≤
        potDomRate rate := by
      unfold potDomRate; have := le_max_right (rate .hRayShoot) (rate .vRayShoot); omega
    have h1' : rdvWeight rate os₁ + potDomRate rate * undomCount s₁.2.2.2 ≤
        rate .hRayShoot + potDomRate rate * undomCount s.2.2.2 := by
      have hdiff := Nat.mul_le_mul_right (undomCount s.2.2.2 - undomCount s₁.2.2.2) hA
      have he1 : potDomRate rate * undomCount s.2.2.2 =
          potDomRate rate * undomCount s₁.2.2.2 +
          potDomRate rate * (undomCount s.2.2.2 - undomCount s₁.2.2.2) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hmono1]
      have he2 : (rate .hRayShoot + rate .hRayDelete + rate .vRayDelete + rate .domArray) *
          undomCount s.2.2.2 =
          (rate .hRayShoot + rate .hRayDelete + rate .vRayDelete + rate .domArray) *
            undomCount s₁.2.2.2 +
          (rate .hRayShoot + rate .hRayDelete + rate .vRayDelete + rate .domArray) *
            (undomCount s.2.2.2 - undomCount s₁.2.2.2) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hmono1]
      omega
    have h2' : rdvWeight rate os₂ + potDomRate rate * undomCount s₂.2.2.2 ≤
        rate .vRayShoot + potDomRate rate * undomCount s₁.2.2.2 := by
      have hdiff := Nat.mul_le_mul_right (undomCount s₁.2.2.2 - undomCount s₂.2.2.2) hB
      have he1 : potDomRate rate * undomCount s₁.2.2.2 =
          potDomRate rate * undomCount s₂.2.2.2 +
          potDomRate rate * (undomCount s₁.2.2.2 - undomCount s₂.2.2.2) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hmono2]
      have he2 : (rate .vRayShoot + rate .hRayDelete + rate .vRayDelete + rate .domArray) *
          undomCount s₁.2.2.2 =
          (rate .vRayShoot + rate .hRayDelete + rate .vRayDelete + rate .domArray) *
            undomCount s₂.2.2.2 +
          (rate .vRayShoot + rate .hRayDelete + rate .vRayDelete + rate .domArray) *
            (undomCount s₁.2.2.2 - undomCount s₂.2.2.2) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hmono2]
      omega
    omega

private def RdvLoopInv {V W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    (R : RDVRep G W) (O : OrderedChildren R.isTree R.root) {n : ℕ} (order : Fin n ≃ V)
    (k : ℕ) (hk : k ≤ n) (rem : List (Fin n)) (D : Finset (Fin n))
    (s : (rdvAlgoSpec n).State) : Prop :=
  let hSeg := fun i => horizSeg R O (order i)
  let vSeg := fun i => vertSeg R O (order i)
  let bj := boothJohnsonPrefix G order k hk
  D = bj.domSet ∧
  (∀ r : Fin n, s.2.2.2 r = true ↔ r ∈ bj.dominated) ∧
  RaySync hSeg vSeg s ∧
  rem.Nodup ∧
  rem.Pairwise (fun a b => (vSeg b).yMax ≤ (vSeg a).yMax) ∧
  (k = 0 → (∀ p : Fin n, p ∈ rem) ∧ s.1 = PST.empty n) ∧
  (∀ hpos : 0 < k,
    let prev : Fin n := ⟨k - 1, by omega⟩
    (∀ p : Fin n, p ∈ rem ↔ (vSeg p).yMax < (hSeg prev).y) ∧
    (∀ p : Fin n, s.1 p =
      if k ≤ p.val ∧ (hSeg prev).y ≤ (vSeg p).yMax then some ((vSeg p).x, p.val) else none))

private def iterAmortizedRate (rate : RdvOpKind → ℕ) : ℕ :=
  rate .domArray + rate .pstRangeMax + rate .hRayShoot + rate .vRayShoot + rate .pstDelete

private def loopPot {n : ℕ} (rate : RdvOpKind → ℕ) (rem : List (Fin n))
    (s : (rdvAlgoSpec n).State) : ℕ :=
  rate .pstInsert * rem.length + potDomRate rate * undomCount s.2.2.2

private theorem pstRangeMax_eq_maxClosedNeighborIdx {V W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} (R : RDVRep G W) (O : OrderedChildren R.isTree R.root)
    {n : ℕ} {order : Fin n ≃ V} (hord : R.IsBottomUpOrder order)
    (i : Fin n) (sP : PST.State n)
    (hinv : ∀ p : Fin n, sP p =
      if i.val ≤ p.val ∧ (horizSeg R O (order i)).y ≤ (vertSeg R O (order p)).yMax then
        some ((vertSeg R O (order p)).x, p.val)
      else none) :
    PST.rangeMaxFn sP (horizSeg R O (order i)).xMin (horizSeg R O (order i)).xMax =
      some (maxClosedNeighborIdx G order i) := by
  have hord' := R.isBottomUpOrder_iff.mp hord
  have hstored_in_range : ∀ p : Fin n,
      (∃ x w, sP p = some (x, w) ∧
        (horizSeg R O (order i)).xMin ≤ x ∧ x ≤ (horizSeg R O (order i)).xMax) ↔
      (i ≤ p ∧ order p ∈ closedNeighborSet G (order i)) := by
    intro p
    rw [hinv p]
    by_cases hcond : i.val ≤ p.val ∧ (horizSeg R O (order i)).y ≤ (vertSeg R O (order p)).yMax
    · have hif : (if i.val ≤ p.val ∧ (horizSeg R O (order i)).y ≤ (vertSeg R O (order p)).yMax
          then some ((vertSeg R O (order p)).x, p.val) else none) =
          some ((vertSeg R O (order p)).x, p.val) := by simp [hcond]
      rw [hif]
      have hip : i ≤ p := hcond.1
      have hymin : (vertSeg R O (order p)).yMin ≤ (horizSeg R O (order i)).y := by
        simpa only [vertSeg_yMin, horizSeg_y] using hord' i p hip
      constructor
      · rintro ⟨x, w, hEq, hx1, hx2⟩
        cases hEq
        refine ⟨hip, (mem_closedNeighborSet_iff_segIntersects R O hord hip).mpr ?_⟩
        exact segIntersects_iff.mpr ⟨hx1, hx2, hymin, hcond.2⟩
      · rintro ⟨_, hmem⟩
        obtain ⟨hx1, hx2, _, _⟩ :=
          segIntersects_iff.mp ((mem_closedNeighborSet_iff_segIntersects R O hord hip).mp hmem)
        exact ⟨(vertSeg R O (order p)).x, p.val, rfl, hx1, hx2⟩
    · have hif : (if i.val ≤ p.val ∧ (horizSeg R O (order i)).y ≤ (vertSeg R O (order p)).yMax
          then some ((vertSeg R O (order p)).x, p.val) else none) = none := by
        split_ifs
        rfl
      rw [hif]
      simp only [reduceCtorEq, false_and, exists_false, false_iff]
      rintro ⟨hip, hmem⟩
      obtain ⟨_, _, _, hymax⟩ :=
        segIntersects_iff.mp ((mem_closedNeighborSet_iff_segIntersects R O hord hip).mp hmem)
      exact hcond ⟨hip, hymax⟩
  have hself := (hstored_in_range i).mpr ⟨le_rfl, self_mem_closedNeighborSet G _⟩
  cases hres : PST.rangeMaxFn sP (horizSeg R O (order i)).xMin (horizSeg R O (order i)).xMax with
  | none =>
    exfalso
    obtain ⟨x, w, hsi, hx1, hx2⟩ := hself
    exact (PST.rangeMaxFn_eq_none_iff sP _ _).mp hres i x w hsi ⟨hx1, hx2⟩
  | some q =>
    congr 1
    obtain ⟨xq, wq, hsq, hlo, hhi, hmax⟩ := PST.rangeMaxFn_eq_some sP _ _ hres
    have hq_mem := (hstored_in_range q).mp ⟨xq, wq, hsq, hlo, hhi⟩
    have hwq_eq : wq = q.val := by
      rw [hinv q] at hsq
      split_ifs at hsq
      cases hsq
      rfl
    refine (eq_maxClosedNeighborIdx_iff order).mpr ⟨hq_mem.2, fun j hj => ?_⟩
    rcases le_or_gt i j with hij | hji
    · obtain ⟨xj, wj, hsj, hloj, hhij⟩ := (hstored_in_range j).mpr ⟨hij, hj⟩
      have hwj_eq : wj = j.val := by
        rw [hinv j] at hsj
        split_ifs at hsj
        cases hsj
        rfl
      have hle := hmax j xj wj hsj ⟨hloj, hhij⟩
      rw [hwj_eq, hwq_eq] at hle
      exact hle
    · exact le_trans hji.le hq_mem.1

private theorem rdvIterPrefix_spec {V W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    (R : RDVRep G W) (O : OrderedChildren R.isTree R.root) (hnice : R.IsNice)
    {n : ℕ} {order : Fin n ≃ V} (hord : R.IsBottomUpOrder order)
    (botSorted : List (Fin n)) (hperm : botSorted.Perm (List.finRange n))
    (hpw : botSorted.Pairwise (fun a b =>
      (vertSeg R O (order b)).yMax ≤ (vertSeg R O (order a)).yMax))
    (rate : RdvOpKind → ℕ) (s₀ : (rdvAlgoSpec n).State)
    (hs0P : s₀.1 = PST.empty n) (hs0D : s₀.2.2.2 = DomArray.empty n)
    (hs0Sync : RaySync (fun i => horizSeg R O (order i)) (fun i => vertSeg R O (order i)) s₀) :
    ∀ (k : ℕ) (hk : k ≤ n),
      let hSeg := fun i => horizSeg R O (order i)
      let vSeg := fun i => vertSeg R O (order i)
      let ((rem, D), s', os) :=
        (rdvAlgoSpec n).runClient s₀ (rdvIterPrefix hSeg vSeg botSorted k hk)
      (rdvAlgoSpec n).ValidHistory s₀ os ∧
      RdvLoopInv R O order k hk rem D s' ∧
      rdvWeight rate os + loopPot rate rem s' ≤
        k * iterAmortizedRate rate + loopPot rate botSorted s₀ := by
  let hSeg := fun i => horizSeg R O (order i)
  let vSeg := fun i => vertSeg R O (order i)
  have hord' := R.isBottomUpOrder_iff.mp hord
  intro k hk
  induction k with
  | zero =>
    dsimp only [rdvIterPrefix, StateTransitionSpec.runClient_pure',
      StateTransitionSpec.ValidHistory]
    refine ⟨trivial, ?_, by simp [rdvWeight]⟩
    refine ⟨by rw [boothJohnsonPrefix_zero], ?_, hs0Sync,
      hperm.nodup_iff.mpr (List.nodup_finRange n), hpw, ?_, fun h => by omega⟩
    · intro r; rw [hs0D, boothJohnsonPrefix_zero]; simp [DomArray.empty_apply]
    · intro _; exact ⟨fun p => hperm.mem_iff.mpr (List.mem_finRange p), hs0P⟩
  | succ k ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le hk
    have hih := ih hkn
    have hbind_pre :
        (rdvAlgoSpec n).runClient s₀ (rdvIterPrefix hSeg vSeg botSorted (k + 1) hk) =
        let ((rem, D), s, os_pre) :=
          (rdvAlgoSpec n).runClient s₀ (rdvIterPrefix hSeg vSeg botSorted k hkn)
        let (res, s', os_step) :=
          (rdvAlgoSpec n).runClient s (rdvIterStep hSeg vSeg ⟨k, hk⟩ rem D)
        (res, s', os_pre ++ os_step) := by
      dsimp only [rdvIterPrefix]
      exact StateTransitionSpec.runClient_bind _ _ _
    dsimp only
    rw [hbind_pre]
    rcases hrun_pre :
        (rdvAlgoSpec n).runClient s₀ (rdvIterPrefix hSeg vSeg botSorted k hkn) with
      ⟨⟨rem, D⟩, s, os_pre⟩
    dsimp only at hih
    rw [hrun_pre] at hih
    dsimp only at hih ⊢
    obtain ⟨hvh_pre, hinv_k, hw_pre⟩ := hih
    have hrun_s : ((rdvAlgoSpec n).run s₀ os_pre).1 = s := by
      have := StateTransitionSpec.run_runClient (D := rdvAlgoSpec n)
        (rdvIterPrefix hSeg vSeg botSorted k hkn) s₀
      rw [StateTransitionSpec.clientHistory, StateTransitionSpec.clientState, hrun_pre] at this
      exact this
    obtain ⟨hD_eq, hdom_eq, hsync_s, hnd_rem, hpw_rem, hk0, hkpos⟩ := hinv_k
    let i : Fin n := ⟨k, hk⟩
    have habs_rem : ∀ p ∈ rem, s.1 p = none := by
      intro p hp
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [(hk0 rfl).2]; rfl
      · obtain ⟨hrem_iff, hsP_eq⟩ := hkpos hpos
        have hlt := (hrem_iff p).mp hp
        rw [hsP_eq p]
        split_ifs with hc
        · omega
        · rfl
    have htrans := transferToPST_spec vSeg (hSeg i).y rate rem hnd_rem hpw_rem s habs_rem
    have hstep_bind :
        (rdvAlgoSpec n).runClient s (rdvIterStep hSeg vSeg i rem D) =
        let (rem', s₁, os₁) := (rdvAlgoSpec n).runClient s (transferToPST vSeg (hSeg i).y rem)
        let (D', s₃, os₃) := (rdvAlgoSpec n).runClient s₁
          (rdvIterBranch hSeg vSeg i (s₁.2.2.2 i) D)
        ((rem', D'), (Function.update s₃.1 i none, s₃.2),
          os₁ ++ [.inr (.inr (.inr (.isDom i)))] ++ os₃ ++ [.inl (.delete i)]) := by
      have h1 := StateTransitionSpec.runClient_bind (D := rdvAlgoSpec n)
        (transferToPST vSeg (hSeg i).y rem)
        (fun rem' => do
          let isD ← domCheck i; let D' ← rdvIterBranch hSeg vSeg i isD D
          pstDelete i; pure (rem', D')) s
      refine h1.trans ?_
      rcases (rdvAlgoSpec n).runClient s (transferToPST vSeg (hSeg i).y rem) with ⟨rem', s₁, os₁⟩
      dsimp only
      have h2 :
          (rdvAlgoSpec n).runClient s₁
            (do let isD ← domCheck i; let D' ← rdvIterBranch hSeg vSeg i isD D
                pstDelete i; pure (rem', D')) =
          match (rdvAlgoSpec n).runClient s₁
              (do let D' ← rdvIterBranch hSeg vSeg i (s₁.2.2.2 i) D
                  pstDelete i; pure (rem', D')) with
          | (v, s', os') =>
            (v, s', Sum.inr (Sum.inr (Sum.inr (DomArray.Op.isDom i))) :: os') :=
        StateTransitionSpec.runClient_lift_bind (D := rdvAlgoSpec n) s₁
          (.inr (.inr (.inr (.isDom i)))) _
      have h3 : (rdvAlgoSpec n).runClient s₁
            (do let D' ← rdvIterBranch hSeg vSeg i (s₁.2.2.2 i) D; pstDelete i; pure (rem', D')) =
          match (rdvAlgoSpec n).runClient s₁ (rdvIterBranch hSeg vSeg i (s₁.2.2.2 i) D) with
          | (D', s₃, os₃) =>
            match (rdvAlgoSpec n).runClient s₃ (do pstDelete i; pure (rem', D')) with
            | (v, s', os') => (v, s', os₃ ++ os') :=
        StateTransitionSpec.runClient_bind (D := rdvAlgoSpec n)
          (rdvIterBranch hSeg vSeg i (s₁.2.2.2 i) D)
          (fun D' => do pstDelete i; pure (rem', D')) s₁
      have h23 :
          (rdvAlgoSpec n).runClient s₁
            (do let isD ← domCheck i; let D' ← rdvIterBranch hSeg vSeg i isD D
                pstDelete i; pure (rem', D')) =
          match (rdvAlgoSpec n).runClient s₁ (rdvIterBranch hSeg vSeg i (s₁.2.2.2 i) D) with
          | (D', s₃, os₃) =>
            ((rem', D'), (Function.update s₃.1 i none, s₃.2),
              .inr (.inr (.inr (.isDom i))) :: os₃ ++ [.inl (.delete i)]) := by
        refine h2.trans ?_
        rw [h3]
        rcases (rdvAlgoSpec n).runClient s₁ (rdvIterBranch hSeg vSeg i (s₁.2.2.2 i) D) with
          ⟨D', s₃, os₃⟩
        dsimp only
        have h4 : (rdvAlgoSpec n).runClient s₃ (do pstDelete i; pure (rem', D')) =
            ((rem', D'), (Function.update s₃.1 i none, s₃.2), [.inl (.delete i)]) :=
          (StateTransitionSpec.runClient_lift_bind (D := rdvAlgoSpec n) s₃
            (.inl (.delete i)) (fun _ => pure (rem', D'))).trans
            (by simp only [StateTransitionSpec.runClient_pure'])
        rw [h4]
        rfl
      refine congrArg (fun t => match t with | (v, s', os') => (v, s', os₁ ++ os')) h23 |>.trans ?_
      rcases (rdvAlgoSpec n).runClient s₁ (rdvIterBranch hSeg vSeg i (s₁.2.2.2 i) D) with
        ⟨D', s₃, os₃⟩
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rcases hrun1 : (rdvAlgoSpec n).runClient s (transferToPST vSeg (hSeg i).y rem) with
      ⟨rem', s₁, os₁⟩
    rw [hrun1] at htrans
    dsimp only at htrans ⊢
    obtain ⟨hvh1, hs1_2, hnd1, hpw1, hrem1_iff, hs1P_eq, _, hw1⟩ := htrans
    have hrem1_exact : ∀ p : Fin n, p ∈ rem' ↔ (vSeg p).yMax < (hSeg i).y := by
      intro p
      rw [hrem1_iff p]
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp [(hk0 rfl).1 p]
      · obtain ⟨hrem_iff, _⟩ := hkpos hpos
        rw [hrem_iff p]
        have hmono_y : (hSeg i).y ≤ (hSeg ⟨k - 1, by omega⟩).y := by
          simpa only [hSeg, horizSeg_y] using hord' ⟨k - 1, by omega⟩ i (by simp [i])
        dsimp only [hSeg, vSeg] at hmono_y ⊢
        omega
    have hs1P_exact : ∀ p : Fin n, s₁.1 p =
        if k ≤ p.val ∧ (hSeg i).y ≤ (vSeg p).yMax then some ((vSeg p).x, p.val) else none := by
      intro p
      rw [hs1P_eq p]
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · have hp0 : p ∈ rem := (hk0 rfl).1 p
        have hs0 : s.1 p = none := by rw [(hk0 rfl).2]; rfl
        simp [hp0, hs0]
      · obtain ⟨hrem_iff, hsP_eq⟩ := hkpos hpos
        have hmono_y : (hSeg i).y ≤ (hSeg ⟨k - 1, by omega⟩).y := by
          simpa only [hSeg, horizSeg_y] using hord' ⟨k - 1, by omega⟩ i (by simp [i])
        dsimp only [hSeg, vSeg] at hmono_y ⊢
        simp only [hrem_iff p, hsP_eq p]
        by_cases hlt_prev :
            (vertSeg R O (order p)).yMax < (horizSeg R O (order ⟨k - 1, by omega⟩)).y
        · have hk_le_p : k ≤ p.val := by
            by_contra hlt_k
            have hp_le : p ≤ ⟨k - 1, by omega⟩ := by change p.val ≤ k - 1; omega
            have hdp :
                (horizSeg R O (order ⟨k - 1, by omega⟩)).y ≤ (horizSeg R O (order p)).y := by
              simpa only [horizSeg_y] using hord' p ⟨k - 1, by omega⟩ hp_le
            have htb : (horizSeg R O (order p)).y ≤ (vertSeg R O (order p)).yMax := by
              simpa only [horizSeg_y, vertSeg_yMax] using R.depth_top_le_depth_bot _
            omega
          by_cases hge_i : (horizSeg R O (order i)).y ≤ (vertSeg R O (order p)).yMax
          · simp [hlt_prev, hge_i, hk_le_p]
          · have hnot_prev : ¬((horizSeg R O (order ⟨k - 1, by omega⟩)).y ≤
                (vertSeg R O (order p)).yMax) := by omega
            simp [hlt_prev, hge_i, hnot_prev]
        · have hge_prev : (horizSeg R O (order ⟨k - 1, by omega⟩)).y ≤
              (vertSeg R O (order p)).yMax := by omega
          have hge_i : (horizSeg R O (order i)).y ≤ (vertSeg R O (order p)).yMax :=
            hmono_y.trans hge_prev
          simp [hlt_prev, hge_prev, hge_i]
    have hsync1 : RaySync hSeg vSeg s₁ := by
      refine ⟨fun p => ?_, fun p => ?_⟩
      · rw [hs1_2]; exact hsync_s.1 p
      · rw [hs1_2]; exact hsync_s.2 p
    have hdom1_s : s₁.2.2.2 = s.2.2.2 := by rw [hs1_2]
    have hstep3_spec :
        let (D', s₃, os₃) := (rdvAlgoSpec n).runClient s₁
          (rdvIterBranch hSeg vSeg i (s₁.2.2.2 i) D)
        (rdvAlgoSpec n).ValidHistory s₁ os₃ ∧
        s₃.1 = s₁.1 ∧
        RaySync hSeg vSeg s₃ ∧
        D' = (boothJohnsonPrefix G order (k + 1) hk).domSet ∧
        (∀ r : Fin n, s₃.2.2.2 r = true ↔ r ∈ (boothJohnsonPrefix G order (k + 1) hk).dominated) ∧
        rdvWeight rate os₃ + potDomRate rate * undomCount s₃.2.2.2 ≤
          (rate .pstRangeMax + rate .hRayShoot + rate .vRayShoot) +
            potDomRate rate * undomCount s₁.2.2.2 := by
      cases hdi : s₁.2.2.2 i with
      | true =>
        have hi_mem : i ∈ (boothJohnsonPrefix G order k hkn).dominated :=
          (hdom_eq i).mp (hdom1_s ▸ hdi)
        have hbj_same : boothJohnsonPrefix G order (k + 1) hk =
            boothJohnsonPrefix G order k hkn := by
          rw [boothJohnsonPrefix_succ, boothJohnsonStep_of_mem G order _ hi_mem]
        rw [rdvIterBranch]
        simp only [↓reduceIte]
        rw [StateTransitionSpec.runClient_pure']
        dsimp only
        rw [hbj_same]
        refine ⟨trivial, rfl, hsync1, hD_eq, fun r => by rw [hdom1_s]; exact hdom_eq r,
          by simp [rdvWeight]⟩
      | false =>
        have hi_nmem : i ∉ (boothJohnsonPrefix G order k hkn).dominated := by
          intro hm; have htr := (hdom_eq i).mpr hm; rw [← hdom1_s, hdi] at htr; cases htr
        let q := maxClosedNeighborIdx G order i
        have hbj_new : boothJohnsonPrefix G order (k + 1) hk =
            ⟨insert q (boothJohnsonPrefix G order k hkn).domSet,
             (boothJohnsonPrefix G order k hkn).dominated ∪ closedNeighborIdxFinset G order q,
             insert i (boothJohnsonPrefix G order k hkn).packing⟩ := by
          rw [boothJohnsonPrefix_succ, boothJohnsonStep_of_notMem G order _ hi_nmem]
        have hrm_res : PST.rangeMaxFn s₁.1 (hSeg i).xMin (hSeg i).xMax = some q :=
          pstRangeMax_eq_maxClosedNeighborIdx R O hord i s₁.1 hs1P_exact
        have hbind3 :
            (rdvAlgoSpec n).runClient s₁ (rdvIterBranch hSeg vSeg i false D) =
            let (_, s₃, osB) := (rdvAlgoSpec n).runClient s₁ (opBClient hSeg vSeg q)
            (insert q D, s₃, .inl (.rangeMax (hSeg i).xMin (hSeg i).xMax) :: osB) := by
          have hrm : (rdvAlgoSpec n).runClient s₁ (rdvIterBranch hSeg vSeg i false D) =
              match (rdvAlgoSpec n).runClient s₁
                  (match PST.rangeMaxFn s₁.1 (hSeg i).xMin (hSeg i).xMax with
                   | none => pure D
                   | some q' => do opBClient hSeg vSeg q'; pure (insert q' D)) with
              | (v, s', os') =>
                (v, s', Sum.inl (PST.Op.rangeMax (hSeg i).xMin (hSeg i).xMax) :: os') :=
            StateTransitionSpec.runClient_lift_bind (D := rdvAlgoSpec n) s₁
              (.inl (.rangeMax (hSeg i).xMin (hSeg i).xMax)) _
          refine hrm.trans ?_
          rw [hrm_res]
          dsimp only
          have hbindB : (rdvAlgoSpec n).runClient s₁ (do opBClient hSeg vSeg q; pure (insert q D)) =
              let (_, s₃, osB) := (rdvAlgoSpec n).runClient s₁ (opBClient hSeg vSeg q)
              (insert q D, s₃, osB) := by
            refine (StateTransitionSpec.runClient_bind (D := rdvAlgoSpec n)
              (opBClient hSeg vSeg q) (fun _ => pure (insert q D)) s₁).trans ?_
            rcases (rdvAlgoSpec n).runClient s₁ (opBClient hSeg vSeg q) with ⟨_, s₃, osB⟩
            dsimp only
            simp only [StateTransitionSpec.runClient_pure', List.append_nil]
          rw [hbindB]
        dsimp only
        rw [hbind3]
        have hopB := opBClient_spec R O hnice hord rate q s₁ hsync1
        rcases hrunB : (rdvAlgoSpec n).runClient s₁ (opBClient hSeg vSeg q) with ⟨_, s₃, osB⟩
        dsimp only at hopB
        rw [hrunB] at hopB
        dsimp only at hopB ⊢
        obtain ⟨hvhB, hs3P, hsync3, hdom3, hwB⟩ := hopB
        refine ⟨⟨trivial, hvhB⟩, hs3P, hsync3, by rw [hbj_new, hD_eq], ?_, ?_⟩
        · intro r
          rw [hbj_new, hdom3 r, hdom1_s, hdom_eq r, Finset.mem_union,
            mem_closedNeighborIdxFinset_iff]
        · rw [rdvWeight_cons, rdvOpKind_pstRangeMax]; omega
    dsimp only [i] at hstep_bind
    rw [hstep_bind, hrun1]
    dsimp only
    rcases hrun3 : (rdvAlgoSpec n).runClient s₁ (rdvIterBranch hSeg vSeg i (s₁.2.2.2 i) D) with
      ⟨D', s₃, os₃⟩
    rw [hrun3] at hstep3_spec
    dsimp only at hstep3_spec ⊢
    obtain ⟨hvh3, hs3P, hsync3, hD'_eq, hdom3_eq, hw3⟩ := hstep3_spec
    have hval4 : (rdvAlgoSpec n).valid s₃ (.inl (.delete i)) := by
      change (s₃.1 i).isSome
      rw [hs3P, hs1P_exact i]
      have htb : (hSeg i).y ≤ (vSeg i).yMax := by
        simpa only [hSeg, vSeg, horizSeg_y, vertSeg_yMax] using R.depth_top_le_depth_bot _
      simp [i, htb]
    have hrun_os1 : ((rdvAlgoSpec n).run s os₁).1 = s₁ := by
      have := StateTransitionSpec.run_runClient (D := rdvAlgoSpec n)
        (transferToPST vSeg (hSeg i).y rem) s
      rw [StateTransitionSpec.clientHistory, StateTransitionSpec.clientState, hrun1] at this
      exact this
    have hrun_os3 : ((rdvAlgoSpec n).run s₁ os₃).1 = s₃ := by
      have := StateTransitionSpec.run_runClient (D := rdvAlgoSpec n)
        (rdvIterBranch hSeg vSeg i (s₁.2.2.2 i) D) s₁
      rw [StateTransitionSpec.clientHistory, StateTransitionSpec.clientState, hrun3] at this
      exact this
    have hvh_step : (rdvAlgoSpec n).ValidHistory s
        (os₁ ++ [.inr (.inr (.inr (.isDom i)))] ++ os₃ ++ [.inl (.delete i)]) := by
      rw [StateTransitionSpec.validHistory_append, StateTransitionSpec.validHistory_append,
        StateTransitionSpec.validHistory_append]
      refine ⟨⟨⟨hvh1, ?_⟩, ?_⟩, ?_⟩
      · rw [hrun_os1]; exact ⟨trivial, trivial⟩
      · rw [StateTransitionSpec.run_append, hrun_os1]
        exact hvh3
      · rw [StateTransitionSpec.run_append, StateTransitionSpec.run_append, hrun_os1]
        change (rdvAlgoSpec n).ValidHistory ((rdvAlgoSpec n).run s₁ os₃).1 [.inl (.delete i)]
        rw [hrun_os3]
        exact ⟨hval4, trivial⟩
    have hvh_all : (rdvAlgoSpec n).ValidHistory s₀
        (os_pre ++ (os₁ ++ [.inr (.inr (.inr (.isDom i)))] ++ os₃ ++ [.inl (.delete i)])) := by
      rw [StateTransitionSpec.validHistory_append, hrun_s]
      exact ⟨hvh_pre, hvh_step⟩
    refine ⟨hvh_all, ?_, ?_⟩
    · refine ⟨hD'_eq, hdom3_eq, hsync3, hnd1, hpw1, fun h => by omega, fun _ => ?_⟩
      refine ⟨hrem1_exact, fun p => ?_⟩
      change Function.update s₃.1 i none p = _
      by_cases hpi : p = i
      · subst hpi
        simp [i]
      · rw [Function.update_of_ne hpi, hs3P, hs1P_exact p]
        have hiff : (k ≤ p.val ↔ k + 1 ≤ p.val) := by
          have hne : p.val ≠ k := fun h => hpi (Fin.ext h)
          omega
        dsimp only [hSeg, vSeg, i]
        simp [hiff]
    · rw [rdvWeight_append, rdvWeight_append, rdvWeight_append, rdvWeight_append,
        rdvWeight_cons, rdvWeight_nil, rdvWeight_cons, rdvWeight_nil,
        rdvOpKind_domArray, rdvOpKind_pstDelete, Nat.add_zero, Nat.add_zero]
      change rdvWeight rate os_pre +
          (rdvWeight rate os₁ + rate .domArray + rdvWeight rate os₃ + rate .pstDelete) +
          (rate .pstInsert * rem'.length + potDomRate rate * undomCount s₃.2.2.2) ≤
        (k + 1) * iterAmortizedRate rate + loopPot rate botSorted s₀
      have hpot_s : loopPot rate rem s =
          rate .pstInsert * rem.length + potDomRate rate * undomCount s₁.2.2.2 := by
        unfold loopPot; rw [hdom1_s]
      rw [hpot_s] at hw_pre
      have hmul : (k + 1) * iterAmortizedRate rate =
          k * iterAmortizedRate rate + iterAmortizedRate rate := by
        rw [Nat.add_mul, Nat.one_mul]
      unfold iterAmortizedRate at hw_pre hmul ⊢
      omega

/-- **Main operational correctness and weighted operation-count theorem for Algorithm 1**:
running `rdvDomSetClient` from `rdvInit n` on a nice RDV representation is admissible, computes
the exact Booth–Johnson minimum dominating set, and satisfies
`(os.map fun o => rate (rdvOpKind o)).sum ≤ rdvRateBound rate n` for every weight assignment
`rate`. -/
theorem rdvDomSetClient_correct_and_rate {V W : Type*} [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} (R : RDVRep G W) (O : OrderedChildren R.isTree R.root)
    (hnice : R.IsNice) {n : ℕ} {order : Fin n ≃ V} (hord : R.IsBottomUpOrder order)
    (botSorted : List (Fin n)) (hperm : botSorted.Perm (List.finRange n))
    (hpw : botSorted.Pairwise (fun a b =>
      (vertSeg R O (order b)).yMax ≤ (vertSeg R O (order a)).yMax))
    (rate : RdvOpKind → ℕ) :
    let hSeg := fun i => horizSeg R O (order i)
    let vSeg := fun i => vertSeg R O (order i)
    let (D, _, os) := (rdvAlgoSpec n).runClient (rdvInit n) (rdvDomSetClient hSeg vSeg botSorted)
    (rdvAlgoSpec n).ValidHistory (rdvInit n) os ∧
    IsMinDominatingSet G (D.image order) ∧
    (os.map fun o => rate (rdvOpKind o)).sum ≤ rdvRateBound rate n := by
  let hSeg := fun i => horizSeg R O (order i)
  let vSeg := fun i => vertSeg R O (order i)
  have hdisjH : ∀ i j, i ≠ j → HorizDisjoint (hSeg i) (hSeg j) := fun i j hij =>
    horizSeg_disjoint_of_isNice R O hnice (fun h => hij (order.injective h))
  have hdisjV : ∀ i j, i ≠ j → VertDisjoint (vSeg i) (vSeg j) := fun i j hij =>
    vertSeg_disjoint_of_isNice R O hnice (fun h => hij (order.injective h))
  have hinit := initRayStructures_spec hSeg vSeg hdisjH hdisjV rate
  have hbind : (rdvAlgoSpec n).runClient (rdvInit n) (rdvDomSetClient hSeg vSeg botSorted) =
      let (_, s₀, os_init) := (rdvAlgoSpec n).runClient (rdvInit n) (initRayStructures hSeg vSeg)
      let ((_, D), s_end, os_pref) :=
        (rdvAlgoSpec n).runClient s₀ (rdvIterPrefix hSeg vSeg botSorted n le_rfl)
      (D, s_end, os_init ++ os_pref) := by
    dsimp only [rdvDomSetClient]
    change (rdvAlgoSpec n).runClient (rdvInit n)
      (PFunctor.FreeM.bind (initRayStructures hSeg vSeg) fun _ =>
        PFunctor.FreeM.bind (rdvIterPrefix hSeg vSeg botSorted n le_rfl) fun res =>
          pure res.2) = _
    rw [StateTransitionSpec.runClient_bind]
    rcases (rdvAlgoSpec n).runClient (rdvInit n) (initRayStructures hSeg vSeg) with ⟨_, s₀, os_init⟩
    dsimp only
    rw [StateTransitionSpec.runClient_bind]
    rcases (rdvAlgoSpec n).runClient s₀ (rdvIterPrefix hSeg vSeg botSorted n le_rfl) with
      ⟨⟨_, D⟩, s_end, os_pref⟩
    dsimp only
    simp only [StateTransitionSpec.runClient_pure', List.append_nil]
  dsimp only
  rw [hbind]
  rcases hrun_init : (rdvAlgoSpec n).runClient (rdvInit n) (initRayStructures hSeg vSeg) with
    ⟨_, s₀, os_init⟩
  rw [hrun_init] at hinit
  dsimp only at hinit ⊢
  obtain ⟨hvh_init, hs0P, hs0D, hs0Sync, hw_init⟩ := hinit
  have hpref := rdvIterPrefix_spec R O hnice hord botSorted hperm hpw rate s₀
    hs0P hs0D hs0Sync n le_rfl
  rcases hrun_pref :
      (rdvAlgoSpec n).runClient s₀ (rdvIterPrefix hSeg vSeg botSorted n le_rfl) with
    ⟨⟨rem, D⟩, s_end, os_pref⟩
  dsimp only at hpref
  rw [hrun_pref] at hpref
  dsimp only at hpref ⊢
  obtain ⟨hvh_pref, hinv_end, hw_pref⟩ := hpref
  have hrun_s0 : ((rdvAlgoSpec n).run (rdvInit n) os_init).1 = s₀ := by
    have := StateTransitionSpec.run_runClient (D := rdvAlgoSpec n)
      (initRayStructures hSeg vSeg) (rdvInit n)
    rw [StateTransitionSpec.clientHistory, StateTransitionSpec.clientState, hrun_init] at this
    exact this
  refine ⟨(StateTransitionSpec.validHistory_append (rdvInit n) os_init os_pref).mpr
      ⟨hvh_init, hrun_s0 ▸ hvh_pref⟩, ?_, ?_⟩
  · have hDeq : D = (boothJohnsonPrefix G order n le_rfl).domSet := hinv_end.1
    rw [hDeq, ← boothJohnsonDomSet_eq G order]
    exact boothJohnsonDomSet_isMinDominatingSet R hord
  · change rdvWeight rate (os_init ++ os_pref) ≤ rdvRateBound rate n
    rw [rdvWeight_append, hw_init]
    have hlen_bot : botSorted.length = n := by rw [hperm.length_eq, List.length_finRange]
    have hundom_s0 : undomCount s₀.2.2.2 = n := by rw [hs0D]; exact undomCount_empty n
    have hpot0 : loopPot rate botSorted s₀ =
        n * (rate .pstInsert + potDomRate rate) := by
      unfold loopPot
      rw [hlen_bot, hundom_s0]
      ring
    have hw_pref' : rdvWeight rate os_pref ≤
        n * iterAmortizedRate rate + n * (rate .pstInsert + potDomRate rate) := by
      rw [hpot0] at hw_pref
      omega
    have hbound_eq :
        n * (rate .hRayInsert + rate .vRayInsert) +
          (n * iterAmortizedRate rate + n * (rate .pstInsert + potDomRate rate)) =
        rdvRateBound rate n := by
      unfold iterAmortizedRate potDomRate rdvRateBound
      ring
    omega

end Proofs

end Papers.arxiv_2601_04626
