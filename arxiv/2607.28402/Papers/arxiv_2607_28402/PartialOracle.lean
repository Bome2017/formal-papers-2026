module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhong Nie, Wei Zi, "Nearly optimal
   quantum circuits for Boolean oracles", arXiv:2607.28402, https://arxiv.org/abs/2607.28402.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28402.AllBoolFuncs
public import Papers.arxiv_2607_28402.LinearHash
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial Boolean Oracles (`arXiv:2607.28402`, §5.2)

This module formalizes Section 5.2 of `arXiv:2607.28402`:

* `DTree` — binary decision trees for partial Boolean functions `{0, 1}^t → {0, 1}^b`
* `buildDTree` — decision tree of size `|Y|` and height `≤ t` for any nonempty `Y ⊆ {0, 1}^t`
* `lem_partial_rich_anc` (`lem:partial_rich_anc`, `main.tex:404-413`) — in-place tree routing
  using `≤ 2s` clean ancillas, `O(bs)` size, and `O(t + b log₂ s)` depth
* `decomposeDTree` — deterministic dummy-leaf decision-tree collapse into `O(d / m)` subtrees
  of size `O(m)` whose XOR equals `g` on `Y`
* `thm_partial_tradeoff` (`thm:partial_tradeoff`, `main.tex:81-83, 416-438`) — unconditional
  proof under standard Lean axioms of the complete depth–ancilla tradeoff for partial Boolean
  oracles
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset

private theorem fin_ne_po {N : ℕ} {a b : Fin N} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

/-! ### Binary decision trees for partial Boolean functions -/

/-- Binary decision tree over `t` Boolean input variables outputting `b`-bit values at leaves. -/
inductive DTree (t b : ℕ) : Type
  | leaf (val : Fin b → Bool) : DTree t b
  | branch (var : Fin t) (lo hi : DTree t b) : DTree t b

namespace DTree

/-- Number of leaves of a decision tree (always `≥ 1`). -/
def leaves {t b : ℕ} : DTree t b → ℕ
  | leaf _ => 1
  | branch _ lo hi => leaves lo + leaves hi

/-- Number of internal nodes of a decision tree (`= leaves - 1`). -/
def internals {t b : ℕ} : DTree t b → ℕ
  | leaf _ => 0
  | branch _ lo hi => 1 + internals lo + internals hi

/-- Height (maximum root-to-leaf depth) of a decision tree. -/
def height {t b : ℕ} : DTree t b → ℕ
  | leaf _ => 0
  | branch _ lo hi => 1 + max (height lo) (height hi)

/-- Evaluate a decision tree on an input `y : Fin t → Bool`. -/
def eval {t b : ℕ} : DTree t b → (Fin t → Bool) → Fin b → Bool
  | leaf val, _ => val
  | branch v lo hi, y => if y v then eval hi y else eval lo y

/-- Index of the unique leaf reached by input `y` (`∈ Fin (leaves T)`). -/
def leafIdx {t b : ℕ} : (T : DTree t b) → (Fin t → Bool) → Fin (leaves T)
  | leaf _, _ => ⟨0, by simp [leaves]⟩
  | branch v lo hi, y =>
    if y v then
      ⟨leaves lo + (leafIdx hi y).val, by simp [leaves, (leafIdx hi y).isLt]⟩
    else
      ⟨(leafIdx lo y).val, by
        have := (leafIdx lo y).isLt; simp only [leaves]; omega⟩

/-- Output vector stored at leaf `u : Fin (leaves T)`. -/
def leafVal {t b : ℕ} : (T : DTree t b) → Fin (leaves T) → Fin b → Bool
  | leaf val, _ => val
  | branch _ lo hi, u =>
    if h : u.val < leaves lo then leafVal lo ⟨u.val, h⟩
    else leafVal hi ⟨u.val - leaves lo, by have := u.isLt; simp only [leaves] at this; omega⟩

/-- Queried variable stored at internal node `u : Fin (internals T)`. -/
def nodeVar {t b : ℕ} : (T : DTree t b) → Fin (internals T) → Fin t
  | leaf _, u => Fin.elim0 u
  | branch v lo hi, u =>
    if h0 : u.val = 0 then v
    else if h1 : u.val - 1 < internals lo then nodeVar lo ⟨u.val - 1, h1⟩
    else nodeVar hi ⟨u.val - 1 - internals lo, by
      have := u.isLt; simp only [internals] at this; omega⟩

theorem leaves_pos {t b : ℕ} (T : DTree t b) : 1 ≤ leaves T := by
  induction T with
  | leaf _ => simp [leaves]
  | branch _ lo hi ih1 ih2 => simp only [leaves]; omega

theorem internals_add_one {t b : ℕ} (T : DTree t b) : internals T + 1 = leaves T := by
  induction T with
  | leaf _ => simp [internals, leaves]
  | branch _ lo hi ih1 ih2 => simp only [internals, leaves]; omega

theorem leafVal_leafIdx {t b : ℕ} (T : DTree t b) (y : Fin t → Bool) :
    leafVal T (leafIdx T y) = eval T y := by
  induction T with
  | leaf _ => rfl
  | branch v lo hi ih1 ih2 =>
    dsimp only [eval, leafIdx, leafVal]
    cases hv : y v
    · simp only [Bool.false_eq_true, ↓reduceIte, (leafIdx lo y).isLt, ↓reduceDIte]
      exact ih1
    · simp only [↓reduceIte, show ¬ (leaves lo + (leafIdx hi y).val < leaves lo) by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left]
      exact ih2

end DTree

/-- Build a decision tree of exact leaf count `Y.card` and height `≤ vars.length` representing
`g` on any nonempty `Y ⊆ {0, 1}^t` whose points are separated by `vars`. -/
private theorem exists_dtree_aux {t b : ℕ} (g : (Fin t → Bool) → Fin b → Bool) :
    ∀ (vars : List (Fin t)) (Y : Finset (Fin t → Bool)),
      1 ≤ Y.card →
      (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → ∃ v ∈ vars, y₁ v ≠ y₂ v) →
      ∃ T : DTree t b,
        T.leaves = Y.card ∧ T.height ≤ vars.length ∧ ∀ y ∈ Y, T.eval y = g y := by
  intro vars
  induction vars with
  | nil =>
    intro Y hY hsep
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
    have huniq : ∀ y ∈ Y, y = y₀ := fun y hy => by
      by_contra hne; obtain ⟨_, hv, _⟩ := hsep y hy y₀ hy₀ hne; cases hv
    have hsub : Y = {y₀} := by
      ext y; exact ⟨fun hy => Finset.mem_singleton.mpr (huniq y hy),
        fun h => (Finset.mem_singleton.mp h) ▸ hy₀⟩
    refine ⟨DTree.leaf (g y₀), by simp [DTree.leaves, hsub], by simp [DTree.height],
      fun y hy => by rw [huniq y hy]; rfl⟩
  | cons v rest ih =>
    intro Y hY hsep
    let Y0 := Y.filter fun y => y v = false
    let Y1 := Y.filter fun y => y v = true
    have hdisj : Disjoint Y0 Y1 := Finset.disjoint_left.mpr fun y h0 h1 => by
      have hb0 := (Finset.mem_filter.mp h0).2; have hb1 := (Finset.mem_filter.mp h1).2
      rw [hb0] at hb1; exact Bool.noConfusion hb1
    have hunion : Y0 ∪ Y1 = Y := by
      ext y; simp only [Finset.mem_union, Y0, Y1, Finset.mem_filter]; cases y v <;> simp
    have hsum : Y0.card + Y1.card = Y.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hsep_sub : ∀ (S : Finset (Fin t → Bool)) (val : Bool),
        (∀ y ∈ S, y ∈ Y ∧ y v = val) →
        ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → ∃ w ∈ rest, y₁ w ≠ y₂ w := by
      intro S val hS y₁ hy₁ y₂ hy₂ hne
      obtain ⟨w, hw, hdiff⟩ := hsep y₁ (hS y₁ hy₁).1 y₂ (hS y₂ hy₂).1 hne
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact absurd ((hS y₁ hy₁).2.trans (hS y₂ hy₂).2.symm) hdiff
      · exact ⟨w, hw', hdiff⟩
    by_cases h0 : Y0.card = 0
    · have hY1 : Y1 = Y := by
        rw [Finset.card_eq_zero.mp h0, Finset.empty_union] at hunion; exact hunion
      obtain ⟨T, hL, hH, hE⟩ := ih Y1 (by omega)
        (hsep_sub Y1 true fun y hy => Finset.mem_filter.mp hy)
      rw [hY1] at hL hE; exact ⟨T, hL, hH.trans (Nat.le_succ _), hE⟩
    · by_cases h1 : Y1.card = 0
      · have hY0 : Y0 = Y := by
          rw [Finset.card_eq_zero.mp h1, Finset.union_empty] at hunion; exact hunion
        obtain ⟨T, hL, hH, hE⟩ := ih Y0 (by omega)
          (hsep_sub Y0 false fun y hy => Finset.mem_filter.mp hy)
        rw [hY0] at hL hE; exact ⟨T, hL, hH.trans (Nat.le_succ _), hE⟩
      · obtain ⟨T0, hL0, hH0, hE0⟩ := ih Y0 (by omega)
          (hsep_sub Y0 false fun y hy => Finset.mem_filter.mp hy)
        obtain ⟨T1, hL1, hH1, hE1⟩ := ih Y1 (by omega)
          (hsep_sub Y1 true fun y hy => Finset.mem_filter.mp hy)
        refine ⟨DTree.branch v T0 T1, by simp only [DTree.leaves]; omega,
          by simp only [DTree.height, List.length_cons]; omega, fun y hy => ?_⟩
        dsimp only [DTree.eval]
        cases hvy : y v
        · exact hE0 y (Finset.mem_filter.mpr ⟨hy, hvy⟩)
        · exact hE1 y (Finset.mem_filter.mpr ⟨hy, hvy⟩)

/-- Every partial Boolean function `g : {0, 1}^t → {0, 1}^b` on a nonempty domain `Y ⊆ {0, 1}^t`
admits a binary decision tree of exact size `Y.card` and height `≤ t`. -/
theorem exists_dtree {t b : ℕ} (Y : Finset (Fin t → Bool)) (hY : 1 ≤ Y.card)
    (g : (Fin t → Bool) → Fin b → Bool) :
    ∃ T : DTree t b, T.leaves = Y.card ∧ T.height ≤ t ∧ ∀ y ∈ Y, T.eval y = g y := by
  obtain ⟨T, hL, hH, hE⟩ := exists_dtree_aux g (List.finRange t) Y hY (fun y₁ _ y₂ _ hne => by
    by_contra hall; push Not at hall
    exact hne (funext fun v => hall v (List.mem_finRange v)))
  simp only [List.length_finRange] at hH
  exact ⟨T, hL, hH, hE⟩

/-! ### In-place decision-tree routing & rich-ancilla partial oracle (`lem:partial_rich_anc`) -/

/-- Recursive in-place binary-tree routing circuit on `C` (slice `[cOff, cOff + T.leaves)`) and
`Q` (slice `[qOff, qOff + T.internals)`):
assuming wire `cOff` holds indicator `active`, all other wires in `C`-slice are `false`, and
wire `qOff + u` holds `y (T.nodeVar u)`, routes `active` exclusively to wire
`cOff + (T.leafIdx y).val` (setting all other `C`-slice wires to `false`), in `2 * T.internals`
gates and depth `≤ 2 * T.height`. -/
private noncomputable def routeDTree {t b N : ℕ} :
    (T : DTree t b) → (cOff qOff : ℕ) →
    cOff + T.leaves ≤ N → qOff + T.internals ≤ N → cOff + T.leaves ≤ qOff →
    Circuit N
  | DTree.leaf _, _, _, _, _, _ => []
  | DTree.branch _ lo hi, cOff, qOff, hc, hq, hdisj =>
    have hlo1 : 1 ≤ lo.leaves := lo.leaves_pos
    have hhi1 : 1 ≤ hi.leaves := hi.leaves_pos
    let c0 : Fin N := ⟨cOff, by simp only [DTree.leaves] at hc; omega⟩
    let c1 : Fin N := ⟨cOff + lo.leaves, by simp only [DTree.leaves] at hc; omega⟩
    let q0 : Fin N := ⟨qOff, by simp only [DTree.internals] at hq; omega⟩
    have hc01 : c0 ≠ c1 := fin_ne_po (by dsimp [c0, c1]; omega)
    have hc0q : c0 ≠ q0 := fin_ne_po (by dsimp [c0, q0]; simp only [DTree.leaves] at hdisj; omega)
    have hc1q : c1 ≠ q0 := fin_ne_po (by dsimp [c1, q0]; simp only [DTree.leaves] at hdisj; omega)
    let splitStep : Circuit N :=
      [toffoliGate c0 q0 c1 hc0q hc01 hc1q.symm, cnotGate c1 c0 hc01.symm]
    let leftC := routeDTree lo cOff (qOff + 1)
      (by simp only [DTree.leaves] at hc; omega)
      (by simp only [DTree.internals] at hq; omega)
      (by simp only [DTree.leaves] at hdisj; omega)
    let rightC := routeDTree hi (cOff + lo.leaves) (qOff + 1 + lo.internals)
      (by simp only [DTree.leaves] at hc; omega)
      (by simp only [DTree.internals] at hq; omega)
      (by simp only [DTree.leaves] at hdisj; omega)
    splitStep ++ leftC ++ rightC

private theorem isOver_routeDTree {t b N : ℕ} (T : DTree t b) (cOff qOff : ℕ)
    (hc : cOff + T.leaves ≤ N) (hq : qOff + T.internals ≤ N) (hdisj : cOff + T.leaves ≤ qOff) :
    Circuit.IsOver nctGateSet (routeDTree T cOff qOff hc hq hdisj) := by
  induction T generalizing cOff qOff with
  | leaf _ => intro g hg; cases hg
  | branch _ lo hi ih1 ih2 =>
    unfold routeDTree
    refine isOver_append (isOver_append ?_ (ih1 _ _ _ _ _)) (ih2 _ _ _ _ _)
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact toffoliGate_mem_nctGateSet _ _ _ _ _ _
    · exact cnotGate_mem_nctGateSet _ _ _

private theorem circuitWires_routeDTree_subset {t b N : ℕ} (T : DTree t b) (cOff qOff : ℕ)
    (hc : cOff + T.leaves ≤ N) (hq : qOff + T.internals ≤ N) (hdisj : cOff + T.leaves ≤ qOff)
    {w : Fin N} (hw : w ∈ circuitWires (routeDTree T cOff qOff hc hq hdisj)) :
    (cOff ≤ w.val ∧ w.val < cOff + T.leaves) ∨
    (qOff ≤ w.val ∧ w.val < qOff + T.internals) := by
  induction T generalizing cOff qOff with
  | leaf _ => simp [routeDTree, mem_circuitWires] at hw
  | branch _ lo hi ih1 ih2 =>
    unfold routeDTree at hw
    rw [circuitWires_append, circuitWires_append] at hw
    rcases Finset.mem_union.mp hw with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases mem_circuitWires.mp h1 with ⟨g, hg, hwg⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        have hlo1 := lo.leaves_pos; have hhi1 := hi.leaves_pos
        rcases hg with rfl | rfl
        · rw [wireSet_toffoliGate] at hwg
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwg
          rcases hwg with rfl | rfl | rfl <;>
            simp [DTree.leaves, DTree.internals] <;> omega
        · rw [wireSet_cnotGate] at hwg
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwg
          rcases hwg with rfl | rfl <;> simp [DTree.leaves] <;> omega
      · rcases ih1 _ _ _ _ _ h2 with ⟨a, b⟩ | ⟨a, b⟩
        · left; simp only [DTree.leaves]; omega
        · right; simp only [DTree.internals]; omega
    · rcases ih2 _ _ _ _ _ h3 with ⟨a, b⟩ | ⟨a, b⟩
      · left; simp only [DTree.leaves]; omega
      · right; simp only [DTree.internals]; omega

private theorem routeDTree_resources {t b N : ℕ} (T : DTree t b) (cOff qOff : ℕ)
    (hc : cOff + T.leaves ≤ N) (hq : qOff + T.internals ≤ N) (hdisj : cOff + T.leaves ≤ qOff) :
    (routeDTree T cOff qOff hc hq hdisj).length = 2 * T.internals ∧
    circuitDepth (routeDTree T cOff qOff hc hq hdisj) ≤ 2 * T.height := by
  induction T generalizing cOff qOff with
  | leaf _ => simp [routeDTree, DTree.internals, DTree.height, circuitDepth_nil]
  | branch _ lo hi ih1 ih2 =>
    unfold routeDTree
    have hlo_c : cOff + lo.leaves ≤ N := by simp only [DTree.leaves] at hc; omega
    have hlo_q : qOff + 1 + lo.internals ≤ N := by simp only [DTree.internals] at hq; omega
    have hlo_d : cOff + lo.leaves ≤ qOff + 1 := by simp only [DTree.leaves] at hdisj; omega
    have hhi_c : cOff + lo.leaves + hi.leaves ≤ N := by simp only [DTree.leaves] at hc; omega
    have hhi_q : qOff + 1 + lo.internals + hi.internals ≤ N := by
      simp only [DTree.internals] at hq; omega
    have hhi_d : cOff + lo.leaves + hi.leaves ≤ qOff + 1 + lo.internals := by
      simp only [DTree.leaves] at hdisj; omega
    obtain ⟨hL1, hD1⟩ := ih1 cOff (qOff + 1) hlo_c hlo_q hlo_d
    obtain ⟨hL2, hD2⟩ := ih2 (cOff + lo.leaves) (qOff + 1 + lo.internals) hhi_c hhi_q hhi_d
    constructor
    · simp only [List.length_append, List.length_cons, List.length_nil, hL1, hL2, DTree.internals]
      omega
    · have hdisjLR : CircuitsDisjoint
          (routeDTree (N := N) lo cOff (qOff + 1) hlo_c hlo_q hlo_d)
          (routeDTree (N := N) hi (cOff + lo.leaves) (qOff + 1 + lo.internals)
            hhi_c hhi_q hhi_d) := by
        rw [circuitsDisjoint_iff, Finset.disjoint_left]
        intro w hw1 hw2
        have h1 := circuitWires_routeDTree_subset lo _ _ _ _ _ hw1
        have h2 := circuitWires_routeDTree_subset hi _ _ _ _ _ hw2
        simp only [DTree.leaves] at hdisj
        rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hpar := circuitDepth_append_of_disjoint hdisjLR
      rw [List.append_assoc]
      refine (circuitDepth_append_le _ _).trans ?_
      simp only [DTree.height]; rw [Nat.mul_add, mul_one]
      refine Nat.add_le_add ((circuitDepth_le_length _).trans (by simp)) ?_
      rw [hpar]
      exact max_le (hD1.trans (Nat.mul_le_mul_left 2 (le_max_left lo.height hi.height)))
        (hD2.trans (Nat.mul_le_mul_left 2 (le_max_right lo.height hi.height)))

private theorem eval_routeDTree {t b N : ℕ} (T : DTree t b) (cOff qOff : ℕ)
    (hc : cOff + T.leaves ≤ N) (hq : qOff + T.internals ≤ N) (hdisj : cOff + T.leaves ≤ qOff)
    (y : Fin t → Bool) (w : Fin N → Bool)
    (hQ : ∀ u : Fin T.internals, w ⟨qOff + u.val, by have := u.isLt; omega⟩ = y (T.nodeVar u))
    (hCzero : ∀ r : Fin T.leaves, 1 ≤ r.val → w ⟨cOff + r.val, by have := r.isLt; omega⟩ = false) :
    Circuit.eval (routeDTree T cOff qOff hc hq hdisj) (ket w) =
      ket (fun p =>
        if _ : cOff ≤ p.val ∧ p.val < cOff + T.leaves then
          if p.val - cOff = (T.leafIdx y).val then w ⟨cOff, by have := T.leaves_pos; omega⟩
          else false
        else w p) := by
  induction T generalizing cOff qOff w with
  | leaf _ =>
    simp only [routeDTree, Circuit.eval_nil]
    congr 1; funext p
    by_cases hp : cOff ≤ p.val ∧ p.val < cOff + 1
    · have hp_eq : p = ⟨cOff, by omega⟩ := Fin.ext (by dsimp; omega)
      simp [DTree.leaves, DTree.leafIdx, hp_eq]
    · rw [dite_eq_right (by simpa [DTree.leaves] using hp)]
  | branch v lo hi ih1 ih2 =>
    have hlo1 := lo.leaves_pos; have hhi1 := hi.leaves_pos
    unfold routeDTree
    simp only [Circuit.eval_append]
    let c0 : Fin N := ⟨cOff, by simp only [DTree.leaves] at hc; omega⟩
    let c1 : Fin N := ⟨cOff + lo.leaves, by simp only [DTree.leaves] at hc; omega⟩
    let q0 : Fin N := ⟨qOff, by simp only [DTree.internals] at hq; omega⟩
    have hc01 : c0 ≠ c1 := fin_ne_po (by dsimp [c0, c1]; omega)
    have hc0q : c0 ≠ q0 := fin_ne_po (by dsimp [c0, q0]; simp only [DTree.leaves] at hdisj; omega)
    have hc1q : c1 ≠ q0 := fin_ne_po (by dsimp [c1, q0]; simp only [DTree.leaves] at hdisj; omega)
    have hsplit_eval : Circuit.eval [toffoliGate c0 q0 c1 hc0q hc01 hc1q.symm,
          cnotGate c1 c0 hc01.symm] (ket w) =
        ket (Function.update
          (Function.update w c1 (w c0 && y v)) c0 (w c0 && !y v)) := by
      have h1 := computesClassical_toffoliGate c0 q0 c1 hc0q hc01 hc1q.symm
      have h2 := computesClassical_cnotGate c1 c0 hc01.symm
      have hcomp := (computesClassical_append h1 h2).eval w
      change Circuit.eval [toffoliGate c0 q0 c1 hc0q hc01 hc1q.symm,
        cnotGate c1 c0 hc01.symm] (ket w) = _ at hcomp
      rw [hcomp]; congr 1; funext p
      simp only [Function.comp_apply]
      have hwc1 : w c1 = false := by
        have := hCzero ⟨lo.leaves, by simp only [DTree.leaves]; omega⟩ hlo1
        exact this
      have hwq0 : w q0 = y v := by
        have := hQ ⟨0, by simp only [DTree.internals]; omega⟩
        simpa [DTree.nodeVar] using this
      by_cases hp0 : p = c0
      · subst hp0
        rw [Function.update_self, Function.update_self, Function.update_of_ne hc01,
          Function.update_self, hwc1, Bool.false_xor, hwq0]
        cases w c0 <;> cases y v <;> rfl
      · rw [Function.update_of_ne hp0, Function.update_of_ne hp0]
        by_cases hp1 : p = c1
        · subst hp1
          rw [Function.update_self, Function.update_self, hwc1, Bool.false_xor, hwq0]
        · rw [Function.update_of_ne hp1, Function.update_of_ne hp1]
    rw [hsplit_eval]
    let w1 := Function.update (Function.update w c1 (w c0 && y v)) c0 (w c0 && !y v)
    have hQ1 : ∀ u : Fin lo.internals,
        w1 ⟨qOff + 1 + u.val, by have := u.isLt; simp only [DTree.internals] at hq; omega⟩ =
        y (lo.nodeVar u) := fun u => by
      dsimp only [w1]
      rw [Function.update_of_ne (fin_ne_po (by
          dsimp [c0]; simp only [DTree.leaves] at hdisj; omega)),
        Function.update_of_ne (fin_ne_po (by dsimp [c1]; simp only [DTree.leaves] at hdisj; omega))]
      have h := hQ ⟨u.val + 1, by have := u.isLt; simp only [DTree.internals]; omega⟩
      have hnv : (DTree.branch v lo hi).nodeVar
          ⟨u.val + 1, by have := u.isLt; simp only [DTree.internals]; omega⟩ = lo.nodeVar u := by
        simp [DTree.nodeVar, u.isLt]
      rw [hnv] at h
      convert h using 2; ext; dsimp; omega
    have hC1 : ∀ r : Fin lo.leaves, 1 ≤ r.val →
        w1 ⟨cOff + r.val, by have := r.isLt; simp only [DTree.leaves] at hc; omega⟩ = false := by
      intro r hr; dsimp only [w1]
      rw [Function.update_of_ne (fin_ne_po (by dsimp [c0]; omega)),
        Function.update_of_ne (fin_ne_po (by dsimp [c1]; have := r.isLt; omega))]
      exact hCzero ⟨r.val, by have := r.isLt; simp only [DTree.leaves]; omega⟩ hr
    rw [ih1 cOff (qOff + 1) _ _ _ w1 hQ1 hC1]
    let w2 : Fin N → Bool := fun p =>
      if h : cOff ≤ p.val ∧ p.val < cOff + lo.leaves then
        if p.val - cOff =
          (lo.leafIdx y).val then w1 ⟨cOff, by simp only [DTree.leaves] at hc; omega⟩
        else false
      else w1 p
    have hQ2 : ∀ u : Fin hi.internals,
        w2 ⟨qOff + 1 + lo.internals + u.val,
          by have := u.isLt; simp only [DTree.internals] at hq; omega⟩ =
        y (hi.nodeVar u) := fun u => by
      dsimp only [w2]
      rw [dite_eq_right (by simp only [DTree.leaves] at hdisj; omega)]
      dsimp only [w1]
      rw [Function.update_of_ne (fin_ne_po (by
          dsimp [c0]; simp only [DTree.leaves] at hdisj; omega)),
        Function.update_of_ne (fin_ne_po (by dsimp [c1]; simp only [DTree.leaves] at hdisj; omega))]
      have h := hQ ⟨1 + lo.internals + u.val, by have := u.isLt; simp only [DTree.internals]; omega⟩
      have hnv : (DTree.branch v lo hi).nodeVar
          ⟨1 + lo.internals + u.val, by have := u.isLt; simp only [DTree.internals]; omega⟩ =
          hi.nodeVar u := by
        dsimp only [DTree.nodeVar]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        congr 1; ext; dsimp; omega
      rw [hnv] at h
      convert h using 2; ext; dsimp; omega
    have hC2 : ∀ r : Fin hi.leaves, 1 ≤ r.val →
        w2 ⟨cOff + lo.leaves + r.val,
          by have := r.isLt; simp only [DTree.leaves] at hc; omega⟩ = false := by
      intro r hr; dsimp only [w2]
      rw [dite_eq_right (by omega)]
      dsimp only [w1]
      rw [Function.update_of_ne (fin_ne_po (by dsimp [c0]; omega)),
        Function.update_of_ne (fin_ne_po (by dsimp [c1]; omega))]
      have h := hCzero ⟨lo.leaves + r.val, by have := r.isLt; simp only [DTree.leaves]; omega⟩
        (by dsimp; omega)
      convert h using 2; ext; dsimp; omega
    rw [ih2 (cOff + lo.leaves) (qOff + 1 + lo.internals) _ _ _ w2 hQ2 hC2]
    congr 1; funext p
    have hw1_c0 : w1 c0 = (w c0 && !y v) := by
      dsimp only [w1]; rw [Function.update_self]
    have hw2_c1 : w2 c1 = (w c0 && y v) := by
      dsimp only [w2, c1]; rw [dite_eq_right (by omega)]
      dsimp only [w1]; rw [Function.update_of_ne hc01.symm, Function.update_self]
    by_cases hlo : cOff ≤ p.val ∧ p.val < cOff + lo.leaves
    · have hnotin_hi : ¬ (cOff + lo.leaves ≤ p.val ∧ p.val < cOff + lo.leaves + hi.leaves) := by
        omega
      have hin_all : cOff ≤ p.val ∧ p.val < cOff + (DTree.branch v lo hi).leaves := by
        simp only [DTree.leaves]; omega
      rw [dite_eq_right hnotin_hi, dite_eq_left hin_all]
      dsimp only [w2]; rw [dite_eq_left hlo]
      have hw1' : w1 ⟨cOff, by simp only [DTree.leaves] at hc; omega⟩ = (w c0 && !y v) := hw1_c0
      rw [hw1']
      cases hvy : y v
      · simp only [DTree.leafIdx, hvy, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.and_true, c0]
      · simp only [DTree.leafIdx, hvy, ↓reduceIte, Bool.not_true, Bool.and_false, ite_self]
        rw [ite_eq_right (by omega)]
    · by_cases hhi : cOff + lo.leaves ≤ p.val ∧ p.val < cOff + lo.leaves + hi.leaves
      · have hin_all : cOff ≤ p.val ∧ p.val < cOff + (DTree.branch v lo hi).leaves := by
          simp only [DTree.leaves]; omega
        rw [dite_eq_left hhi, dite_eq_left hin_all]
        have hw2' : w2 ⟨cOff + lo.leaves, by simp only [DTree.leaves] at hc; omega⟩ =
            (w c0 && y v) := hw2_c1
        rw [hw2']
        cases hvy : y v
        · simp only [DTree.leafIdx, hvy, Bool.false_eq_true, ↓reduceIte, Bool.and_false, ite_self]
          have := (lo.leafIdx y).isLt
          rw [ite_eq_right (by omega)]
        · simp only [DTree.leafIdx, hvy, ↓reduceIte, Bool.and_true]
          have hiff : p.val - (cOff + lo.leaves) = (hi.leafIdx y).val ↔
              p.val - cOff = lo.leaves + (hi.leafIdx y).val := by omega
          by_cases he : p.val - (cOff + lo.leaves) = (hi.leafIdx y).val
          · rw [ite_eq_left he, ite_eq_left (hiff.mp he)]
          · rw [ite_eq_right he, ite_eq_right (fun hh => he (hiff.mpr hh))]
      · have hnotin_all : ¬ (cOff ≤ p.val ∧ p.val < cOff + (DTree.branch v lo hi).leaves) := by
          simp only [DTree.leaves]; omega
        rw [dite_eq_right hhi, dite_eq_right hnotin_all]
        dsimp only [w2]; rw [dite_eq_right hlo]
        dsimp only [w1]
        rw [Function.update_of_ne (fin_ne_po (by dsimp [c0]; omega)),
          Function.update_of_ne (fin_ne_po (by dsimp [c1]; omega))]

/-- Concrete Nat-level circuit implementing ANY decision tree `T : DTree t b` as a total Boolean
oracle `|y, out, 0^(2s)⟩ ↦ |y, out ⊕ T.eval y, 0^(2s)⟩` with `2 * T.leaves` ancillas,
size `≤ (2 * b + 8) * T.leaves + 2`, and depth `≤ 4 * T.height + (b + 2) * (2 * clog₂ s + 1) +
  2`. -/
theorem exists_dtree_circuit {t b : ℕ} (T : DTree t b) :
    let s := T.leaves
    ∃ C : Circuit (t + b + 2 * s),
      Circuit.IsOver nctGateSet C ∧
      ImplementsBooleanOracle T.eval C ∧
      C.length ≤ (2 * b + 8) * s + 2 ∧
      circuitDepth C ≤ 4 * T.height + (b + 2) * (2 * Nat.clog 2 s + 1) + 2 := by
  intro s
  have hs1 : 1 ≤ s := T.leaves_pos
  have hint : T.internals + 1 = s := T.internals_add_one
  let N := t + b + 2 * s
  -- Wire layout:
  -- `[0, t)`: input `y`
  -- `[t, t + b)`: output `out`
  -- `[t + b, t + b + s)`: `C` register (leaf indicators)
  -- `[t + b + s, t + b + s + T.internals)`: `Q` register (internal node queries)
  -- `[t + b + s + T.internals, t + b + 2 * s)`: unused spare qubit
  let eFanQ : Fin (t + T.internals) ↪ Fin N :=
    finEmb (fun i =>
      if h : i.val < t then ⟨i.val, by omega⟩
      else ⟨t + b + s + (i.val - t), by have := i.isLt; omega⟩) (by
      intro a b hab
      by_cases ha : a.val < t <;> by_cases hb : b.val < t <;>
        simp only [ha, hb, ↓reduceDIte] at hab
      · exact Fin.ext (by have hv := congrArg Fin.val hab; dsimp at hv; exact hv)
      · have hv := congrArg Fin.val hab; dsimp at hv; omega
      · have hv := congrArg Fin.val hab; dsimp at hv; omega
      · have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega))
  let CfanQ : Circuit N := Circuit.mapWires eFanQ (indexedFanoutCircuit T.nodeVar)
  let Cnot0 : Circuit N := [notGate ⟨t + b, by omega⟩]
  let Croute : Circuit N := routeDTree T (t + b) (t + b + s) (by omega) (by omega) (by omega)
  let eOut : Fin b → Fin (s + 1) ↪ Fin N := fun j =>
    finEmb (fun p =>
      if hp : p.val < s then ⟨t + b + p.val, by omega⟩
      else ⟨t + j.val, by have := j.isLt; omega⟩) (by
      intro a b hab
      by_cases ha : a.val < s <;> by_cases hb : b.val < s <;>
        simp only [ha, hb, ↓reduceDIte] at hab
      · have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)
      · have hv := congrArg Fin.val hab; dsimp at hv; have := j.isLt; omega
      · have hv := congrArg Fin.val hab; dsimp at hv; have := j.isLt; omega
      · exact Fin.ext (by have := a.isLt; have := b.isLt; omega))
  let outBit : Fin b → Circuit N := fun j =>
    Circuit.mapWires (eOut j) (rowParityCircuit fun u : Fin s => T.leafVal u j)
  let Cout : Circuit N := (List.finRange b).flatMap outBit
  let Cpre : Circuit N := CfanQ ++ Cnot0 ++ Croute
  let C : Circuit N := Cpre ++ Cout ++ Cpre.reverse
  have hOverFanQ : Circuit.IsOver nctGateSet CfanQ :=
    isOver_mapWires _ (isOver_indexedFanoutCircuit _)
  have hOverRoute : Circuit.IsOver nctGateSet Croute := isOver_routeDTree _ _ _ _ _ _
  have hOverPre : Circuit.IsOver nctGateSet Cpre :=
    isOver_append (isOver_append hOverFanQ (isOver_notGate _)) hOverRoute
  have hOverOut : Circuit.IsOver nctGateSet Cout :=
    isOver_flatMap _ _ fun j _ => isOver_mapWires _ (isOver_rowParityCircuit _)
  refine ⟨C, isOver_append (isOver_append hOverPre hOverOut) (isOver_reverse hOverPre), ?_, ?_, ?_⟩
  · -- Correctness: evaluate `Cpre` on any `(y, out')`, apply `Cout`, uncompute `Cpre.reverse`.
    rw [implementsBooleanOracle_iff]; intro y out
    let preState : (Fin b → Bool) → Fin N → Bool := fun out' p =>
      if h1 : p.val < t then y ⟨p.val, h1⟩
      else if h2 : p.val < t + b then out' ⟨p.val - t, by omega⟩
      else if h3 : p.val < t + b + s then decide (p.val - (t + b) = (T.leafIdx y).val)
      else if h4 : p.val < t + b + s + T.internals then
        y (T.nodeVar ⟨p.val - (t + b + s), by omega⟩)
      else false
    have hEvalPre : ∀ out' : Fin b → Bool,
        Circuit.eval Cpre (ket (padZero (t + b) (2 * s) (Fin.append y out'))) =
          ket (preState out') := by
      intro out'
      let w0 := padZero (t + b) (2 * s) (Fin.append y out')
      let w1 : Fin N → Bool := fun p =>
        if h1 : t + b + s ≤ p.val ∧ p.val < t + b + s + T.internals then
          y (T.nodeVar ⟨p.val - (t + b + s), by omega⟩)
        else w0 p
      have hStep1 : Circuit.eval CfanQ (ket w0) = ket w1 := by
        rw [(computesClassical_mapWires eFanQ
          (computesClassical_indexedFanoutCircuit T.nodeVar)).eval w0]
        congr 1; funext p
        by_cases hq : t + b + s ≤ p.val ∧ p.val < t + b + s + T.internals
        · have hpe : p = eFanQ ⟨t + (p.val - (t + b + s)), by omega⟩ := by
            ext; dsimp only [eFanQ]; rw [finEmb_apply]
            dsimp; rw [dite_eq_right (by omega)]; dsimp; omega
          dsimp only [w1]; rw [dite_eq_left hq]
          conv_lhs => rw [hpe]; rw [glue_apply_emb]
          rw [dite_eq_left (by dsimp; omega)]
          simp only [Function.comp_apply]
          rw [← hpe]
          have hw0p : w0 p = false := by
            have h1 := padZero_append_anc y out' (m := 2 * s) ⟨p.val - (t + b), by omega⟩
            have heq : (⟨t + b + (p.val - (t + b)), by omega⟩ : Fin N) = p :=
              Fin.ext (by dsimp; omega)
            rw [heq] at h1; exact h1
          have hnv1 : (T.nodeVar ⟨t + (p.val - (t + b + s)) - t, by omega⟩).val < t :=
            (T.nodeVar ⟨t + (p.val - (t + b + s)) - t, by omega⟩).isLt
          have hnv2 : (T.nodeVar ⟨p.val - (t + b + s), by omega⟩).val < t :=
            (T.nodeVar ⟨p.val - (t + b + s), by omega⟩).isLt
          have henode : eFanQ ⟨(T.nodeVar ⟨t + (p.val - (t + b + s)) - t, by omega⟩).val,
              by omega⟩ =
              ⟨(T.nodeVar ⟨p.val - (t + b + s), by omega⟩).val, by dsimp only [N]; omega⟩ := by
            ext; dsimp only [eFanQ]; rw [finEmb_apply]
            dsimp; rw [dite_eq_left hnv1]; dsimp
            congr 1; congr 1; exact Fin.ext (by dsimp; omega)
          rw [hw0p, Bool.false_xor, henode]
          exact padZero_append_in y out' _
        · dsimp only [w1]; rw [dite_eq_right hq]
          by_cases hmem : ∃ i, eFanQ i = p
          · rcases hmem with ⟨i, rfl⟩
            rw [glue_apply_emb]
            by_cases hit : i.val < t
            · rw [dite_eq_right (by omega)]; rfl
            · exfalso; apply hq
              have hv : (eFanQ i).val = t + b + s + (i.val - t) := by
                dsimp only [eFanQ]; rw [finEmb_apply]; rw [dite_eq_right hit]
              have := i.isLt; omega
          · push Not at hmem; exact glue_of_not eFanQ _ w0 hmem
      simp only [Cpre, Circuit.eval_append]
      rw [hStep1, (computesClassical_notGate (N := N) ⟨t + b, by omega⟩).eval w1]
      let w2 := Function.update w1 ⟨t + b, by omega⟩ (!w1 ⟨t + b, by omega⟩)
      have hw2_c0 : w2 ⟨t + b, by omega⟩ = true := by
        dsimp only [w2]; rw [Function.update_self]
        dsimp only [w1]; rw [dite_eq_right (by omega)]
        have h1 := padZero_append_anc y out' (m := 2 * s) ⟨0, by omega⟩
        have heq : (⟨t + b + 0, by omega⟩ : Fin N) = ⟨t + b, by omega⟩ := rfl
        rw [heq] at h1; dsimp only [w0]; rw [h1]; rfl
      have hQ2 : ∀ u : Fin T.internals,
          w2 ⟨t + b + s + u.val, by have := u.isLt; omega⟩ = y (T.nodeVar u) := fun u => by
        dsimp only [w2]; rw [Function.update_of_ne (fin_ne_po (by dsimp; omega))]
        dsimp only [w1]; rw [dite_eq_left (by have := u.isLt; omega)]
        congr 2; ext; dsimp; omega
      have hC2 : ∀ r : Fin s, 1 ≤ r.val →
          w2 ⟨t + b + r.val, by have := r.isLt; omega⟩ = false := fun r hr => by
        dsimp only [w2]; rw [Function.update_of_ne (fin_ne_po (by dsimp; omega))]
        dsimp only [w1]; rw [dite_eq_right (by have := r.isLt; omega)]
        exact padZero_append_anc y out' ⟨r.val, by have := r.isLt; omega⟩
      rw [eval_routeDTree T (t + b) (t + b + s) _ _ _ y w2 hQ2 hC2]
      congr 1; funext p
      dsimp only [preState]
      by_cases h1 : p.val < t
      · rw [dite_eq_right (by omega), dite_eq_left h1]
        dsimp only [w2]; rw [Function.update_of_ne (fin_ne_po (by dsimp; omega))]
        dsimp only [w1]; rw [dite_eq_right (by omega)]
        exact padZero_append_in y out' ⟨p.val, h1⟩
      · by_cases h2 : p.val < t + b
        · rw [dite_eq_right (by omega), dite_eq_right h1, dite_eq_left h2]
          dsimp only [w2]; rw [Function.update_of_ne (fin_ne_po (by dsimp; omega))]
          dsimp only [w1]; rw [dite_eq_right (by omega)]
          have h := padZero_append_out y out' (m := 2 * s) ⟨p.val - t, by omega⟩
          have heq : (⟨t + (p.val - t), by omega⟩ : Fin N) = p := Fin.ext (by dsimp; omega)
          rw [heq] at h; exact h
        · by_cases h3 : p.val < t + b + s
          · rw [dite_eq_left (by omega), dite_eq_right h1, dite_eq_right h2, dite_eq_left h3,
            hw2_c0]
            by_cases he : p.val - (t + b) = (T.leafIdx y).val <;> simp [he]
          · by_cases h4 : p.val < t + b + s + T.internals
            · rw [dite_eq_right (by omega), dite_eq_right h1, dite_eq_right h2, dite_eq_right h3,
                dite_eq_left h4]
              dsimp only [w2]; rw [Function.update_of_ne (fin_ne_po (by dsimp; omega))]
              dsimp only [w1]; rw [dite_eq_left (by omega)]
            · rw [dite_eq_right (by omega), dite_eq_right h1, dite_eq_right h2, dite_eq_right h3,
                dite_eq_right h4]
              dsimp only [w2]; rw [Function.update_of_ne (fin_ne_po (by dsimp; omega))]
              dsimp only [w1]; rw [dite_eq_right (by omega)]
              have h := padZero_append_anc y out' (m := 2 * s) ⟨p.val - (t + b), by omega⟩
              have heq : (⟨t + b + (p.val - (t + b)), by omega⟩ : Fin N) = p :=
                Fin.ext (by dsimp; omega)
              rw [heq] at h; exact h
    -- Action of `Cout` on `preState out`.
    let outStep : ℕ → Fin b → Bool := fun lim j =>
      if j.val < lim then xor (out j) (T.eval y j) else out j
    have hOutBit : ∀ (j : Fin b) (out' : Fin b → Bool),
        Circuit.eval (outBit j) (ket (preState out')) =
          ket (preState (Function.update out' j (xor (out' j) (T.eval y j)))) := fun j out' => by
      dsimp only [outBit]
      rw [(computesClassical_mapWires (eOut j)
        (computesClassical_rowParityCircuit fun u : Fin s => T.leafVal u j)).eval (preState out')]
      congr 1; funext p
      have helast : eOut j ⟨s, by omega⟩ = ⟨t + j.val, by have := j.isLt; omega⟩ := by
        ext; dsimp only [eOut]; rw [finEmb_apply]; dsimp
        rw [dite_eq_right (show ¬ s < s by omega)]
      by_cases hp : p = ⟨t + j.val, by have := j.isLt; omega⟩
      · subst hp
        rw [← helast, glue_apply_emb, Function.update_self]
        simp only [Function.comp_apply, helast]
        have hpre_j : ∀ f' : Fin b → Bool,
            preState f' ⟨t + j.val, by have := j.isLt; omega⟩ = f' j := fun f' => by
          dsimp only [preState]
          rw [dite_eq_right (by omega), dite_eq_left (by have := j.isLt; omega)]
          congr 1; ext; dsimp; omega
        rw [hpre_j out', hpre_j _, Function.update_self]
        congr 1
        rw [← T.leafVal_leafIdx y]
        apply boolZ2_injective
        rw [boolZ2_finXor]
        rw [Finset.sum_eq_single (T.leafIdx y)]
        · have heu : eOut j ⟨(T.leafIdx y).val, by have := (T.leafIdx y).isLt; omega⟩ =
              ⟨t + b + (T.leafIdx y).val, by have := (T.leafIdx y).isLt; omega⟩ := by
            ext; dsimp only [eOut]; rw [finEmb_apply]; dsimp; rw [dite_eq_left (T.leafIdx y).isLt]
          rw [heu]
          have hpre_u : preState out' ⟨t + b + (T.leafIdx y).val,
              by have := (T.leafIdx y).isLt; omega⟩ = true := by
            dsimp only [preState]
            rw [dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_left (by have := (T.leafIdx y).isLt; omega)]
            simp
          rw [hpre_u, Bool.and_true]
        · intro u _ hne
          have heu : eOut j ⟨u.val, by have := u.isLt; omega⟩ =
              ⟨t + b + u.val, by have := u.isLt; omega⟩ := by
            ext; dsimp only [eOut]; rw [finEmb_apply]; dsimp; rw [dite_eq_left u.isLt]
          rw [heu]
          have hpre_u : preState out' ⟨t + b + u.val, by have := u.isLt; omega⟩ = false := by
            dsimp only [preState]
            rw [dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_left (by have := u.isLt; omega)]
            simp [show u.val ≠ (T.leafIdx y).val from fun h => hne (Fin.ext h)]
          rw [hpre_u, Bool.and_false, boolZ2_false_eq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hfix : ∀ v : Bool,
            glue (eOut j) (Function.update (preState out' ∘ eOut j) ⟨s, by omega⟩ v)
              (preState out') p = preState out' p := fun v => by
          by_cases hmem : ∃ i, eOut j i = p
          · rcases hmem with ⟨i, rfl⟩
            have hne : i ≠ ⟨s, by omega⟩ := fun h => hp (by rw [h, helast])
            rw [glue_apply_emb, Function.update_of_ne hne]; rfl
          · push Not at hmem; exact glue_of_not (eOut j) _ _ hmem
        rw [hfix _]
        dsimp only [preState]
        by_cases h1 : p.val < t
        · rw [dite_eq_left h1, dite_eq_left h1]
        · by_cases h2 : p.val < t + b
          · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_left h2, dite_eq_left h2]
            have hne : (⟨p.val - t, by omega⟩ : Fin b) ≠ j := fun h =>
              hp (Fin.ext (by
                have hval : p.val - t = j.val := congrArg Fin.val h
                change p.val = t + j.val; omega))
            rw [Function.update_of_ne hne]
          · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right h2, dite_eq_right h2]
    have hOutAll : ∀ (k : ℕ) (hk : k ≤ b),
        Circuit.eval ((List.finRange k).flatMap fun j => outBit ⟨j.val, by omega⟩)
          (ket (preState out)) = ket (preState (outStep k)) := by
      intro k hk
      induction k with
      | zero =>
        simp only [List.finRange_zero, List.flatMap_nil, Circuit.eval_nil]
        apply congrArg ket; apply congrArg preState; funext j; simp [outStep]
      | succ k ih =>
        have hflat : ((List.finRange (k + 1)).flatMap fun j => outBit ⟨j.val, by omega⟩) =
            ((List.finRange k).flatMap fun j => outBit ⟨j.val, by omega⟩) ++
              outBit ⟨k, by omega⟩ := by
          rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]; congr 1; rw [List.flatMap_map]; rfl
        rw [hflat, Circuit.eval_append, ih (by omega), hOutBit ⟨k, by omega⟩ (outStep k)]
        congr 2; funext j
        by_cases hjk : j = ⟨k, by omega⟩
        · subst hjk; simp [Function.update_self, outStep]
        · rw [Function.update_of_ne hjk]
          have hne : j.val ≠ k := fun h => hjk (Fin.ext h)
          dsimp only [outStep]
          by_cases hlt : j.val < k
          · rw [ite_eq_left hlt, ite_eq_left (by omega)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]
    let outFinal : Fin b → Bool := fun j => xor (out j) (T.eval y j)
    have hOutFinal : outStep b = outFinal := funext fun j => by simp [outStep, outFinal, j.isLt]
    simp only [C, Circuit.eval_append]
    rw [hEvalPre out, show Cout = (List.finRange b).flatMap fun j => outBit ⟨j.val, j.isLt⟩ from
      rfl, hOutAll b le_rfl, hOutFinal, ← hEvalPre outFinal,
      eval_reverse_eval_of_isOver_nct hOverPre]
  · -- Size bound: `≤ (2 * b + 8) * s + 2`.
    have hLenFanQ : CfanQ.length ≤ 2 * T.internals := by
      simpa [CfanQ, Circuit.mapWires] using (indexedFanoutCircuit_resources T.nodeVar).1
    have hLenRoute : Croute.length = 2 * T.internals := (routeDTree_resources T _ _ _ _ _).1
    have hLenOut : Cout.length ≤ 2 * b * s := by
      rw [show Cout.length = ∑ j : Fin b, (outBit j).length by
        dsimp only [Cout]; rw [List.length_flatMap, ← Fin.sum_univ_def]]
      calc ∑ j : Fin b, (outBit j).length
          ≤ ∑ _j : Fin b, (2 * s) := Finset.sum_le_sum fun j _ => by
            have hr := (rowParityCircuit_resources fun u : Fin s => T.leafVal u j).1
            have hw : rowWeight (fun u : Fin s => T.leafVal u j) ≤ s := by
              rw [rowWeight_eq]; exact (Finset.card_filter_le _ _).trans (by simp)
            simpa [outBit, Circuit.mapWires] using hr.trans (by omega)
        _ = 2 * b * s := by simp; ring
    have ha1 : (2 * b + 8) * s = 2 * b * s + 8 * s := by ring
    simp only [C, Cpre, Cnot0, List.length_append, List.length_reverse, List.length_singleton]
    omega
  · -- Depth bound: `≤ 4 * T.height + (b + 2) * (2 * clog₂ s + 1) + 2`.
    have hDepFanQ : circuitDepth CfanQ ≤ 2 * Nat.clog 2 s + 1 := by
      dsimp only [CfanQ]; rw [circuitDepth_mapWires]
      have h1 := (indexedFanoutCircuit_resources T.nodeVar).2
      have h2 := Nat.clog_mono_right 2 (show T.internals ≤ s by omega)
      omega
    have hDepNot0 : circuitDepth Cnot0 = 1 := circuitDepth_singleton _ (by simp)
    have hDepRoute : circuitDepth Croute ≤ 2 * T.height := (routeDTree_resources T _ _ _ _ _).2
    have hDepPre : circuitDepth Cpre ≤ 2 * Nat.clog 2 s + 1 + 1 + 2 * T.height := by
      have hd1 := circuitDepth_append_le (CfanQ ++ Cnot0) Croute
      have hd2 := circuitDepth_append_le CfanQ Cnot0
      dsimp only [Cpre]; omega
    have hDepOut : circuitDepth Cout ≤ b * (2 * Nat.clog 2 s + 1) := by
      calc circuitDepth Cout
          ≤ ((List.finRange b).map fun j => circuitDepth (outBit j)).sum :=
            circuitDepth_flatMap_le_sum (List.finRange b) outBit
        _ = ∑ j : Fin b, circuitDepth (outBit j) := by rw [← Fin.sum_univ_def]
        _ ≤ ∑ _j : Fin b, (2 * Nat.clog 2 s + 1) := Finset.sum_le_sum fun j _ => by
            dsimp only [outBit]; rw [circuitDepth_mapWires]
            have hr := (rowParityCircuit_resources fun u : Fin s => T.leafVal u j).2
            have hw : rowWeight (fun u : Fin s => T.leafVal u j) ≤ s := by
              rw [rowWeight_eq]; exact (Finset.card_filter_le _ _).trans (by simp)
            have hc := Nat.clog_mono_right 2 hw; omega
        _ = b * (2 * Nat.clog 2 s + 1) := by simp
    have hDepPreRev := circuitDepth_reverse Cpre (arity_pos_of_isOver_nct hOverPre)
    have hd1 := circuitDepth_append_le (Cpre ++ Cout) Cpre.reverse
    have hd2 := circuitDepth_append_le Cpre Cout
    have hmul : (b + 2) * (2 * Nat.clog 2 s + 1) =
        b * (2 * Nat.clog 2 s + 1) + 2 * (2 * Nat.clog 2 s + 1) := by ring
    dsimp only [C]; omega

private theorem clog2_le_two_logb {k : ℕ} (hk : 2 ≤ k) :
    (Nat.clog 2 k : ℝ) ≤ 2 * Real.logb 2 (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hk_pos]; norm_num; exact_mod_cast hk
  have hgt : 0 < Nat.clog 2 k := Nat.clog_pos (by omega) (by omega)
  have hlt : 2 ^ (Nat.clog 2 k - 1) < k := by
    have hnot : ¬ k ≤ 2 ^ (Nat.clog 2 k - 1) :=
      (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).not.mp (by omega)
    omega
  have hR : ((2 : ℝ) ^ (Nat.clog 2 k - 1)) ≤ (k : ℝ) := by exact_mod_cast le_of_lt hlt
  have hlog : ((Nat.clog 2 k - 1 : ℕ) : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hk_pos]; exact_mod_cast hR
  rw [Nat.cast_sub hgt, Nat.cast_one] at hlog; linarith

/-- **Lemma (`lem:partial_rich_anc`, `main.tex:404-413`)**:
Any partial Boolean function `g : {0, 1}^t → {0, 1, *}^b` defined on `Y ⊆ {0, 1}^t` of size
`s = Y.card ≥ 2` (`1 ≤ b`, `1 ≤ t`) can be implemented over `nctGateSet` in `O(bs)` size and
`O(t + b log₂ s)` depth, using `2s` clean ancillas. -/
theorem lem_partial_rich_anc :
    ∃ C_s C_d : ℝ, 0 < C_s ∧ 0 < C_d ∧
      ∀ (t b : ℕ), 1 ≤ t → 1 ≤ b →
        ∀ (Y : Finset (Fin t → Bool)), 2 ≤ Y.card →
          ∀ g : (Fin t → Bool) → Fin b → Option Bool,
            ∃ C : Circuit (t + b + 2 * Y.card),
              Circuit.IsOver nctGateSet C ∧
              ImplementsPartialBooleanOracle Y g C ∧
              (C.length : ℝ) ≤ C_s * ((b : ℝ) * (Y.card : ℝ)) ∧
              (circuitDepth C : ℝ) ≤ C_d * ((t : ℝ) + (b : ℝ) * Real.logb 2 (Y.card : ℝ)) := by
  refine ⟨12, 20, by norm_num, by norm_num, fun t b ht hb Y hY g => ?_⟩
  obtain ⟨T, hL, hH, hE⟩ := exists_dtree Y (by omega) (fun y j => (g y j).getD false)
  obtain ⟨C0, hOver0, hImpl0, hLen0, hDep0⟩ := exists_dtree_circuit T
  have hEx : ∃ C : Circuit (t + b + 2 * Y.card),
      Circuit.IsOver nctGateSet C ∧ ImplementsBooleanOracle T.eval C ∧
      C.length ≤ (2 * b + 8) * Y.card + 2 ∧
      circuitDepth C ≤ 4 * T.height + (b + 2) * (2 * Nat.clog 2 Y.card + 1) + 2 := by
    rw [← hL]; exact ⟨C0, hOver0, hImpl0, hLen0, hDep0⟩
  obtain ⟨C, hOver, hImpl0', hlen, hdep⟩ := hEx
  have hImpl : ImplementsPartialBooleanOracle Y g C := by
    rw [implementsPartialBooleanOracle_iff]; intro y hy out
    rw [((implementsBooleanOracle_iff _ _).mp hImpl0') y out, hE y hy]
  refine ⟨C, hOver, hImpl, ?_, ?_⟩
  · have hlenR : (C.length : ℝ) ≤ (2 * (b : ℝ) + 8) * (Y.card : ℝ) + 2 := by exact_mod_cast hlen
    have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hsR : (2 : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hY
    nlinarith
  · have hY_pos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast (by omega : 0 < Y.card)
    have hlogs_ge1 : (1 : ℝ) ≤ Real.logb 2 (Y.card : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hY_pos]; norm_num; exact_mod_cast hY
    have hclog : (Nat.clog 2 Y.card : ℝ) ≤ 2 * Real.logb 2 (Y.card : ℝ) := clog2_le_two_logb hY
    have hdepR : (circuitDepth C : ℝ) ≤
        4 * (t : ℝ) + ((b : ℝ) + 2) * (2 * (Nat.clog 2 Y.card : ℝ) + 1) + 2 := by
      have h1 : circuitDepth C ≤ 4 * t + (b + 2) * (2 * Nat.clog 2 Y.card + 1) + 2 := by omega
      exact_mod_cast h1
    have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith

/-! ### Dummy-leaf decision-tree collapse & unconditional `thm:partial_tradeoff` -/

/-- Peel one heavy subtree of size in `(M/2, M]` from any decision tree `T` with `M < T.leaves`
(`2 ≤ M`), replacing it with a dummy `0`-leaf in `T_rem` and padding the ancestor path with dummy
`0`-leaves in `T_peel`, so that `T.eval y = T_peel.eval y ⊕ T_rem.eval y` everywhere! -/
private theorem peel_dtree {t b : ℕ} (M : ℕ) (hM : 2 ≤ M) :
    ∀ (T : DTree t b), M < T.leaves →
      ∃ (T_peel T_rem : DTree t b),
        T_rem.leaves + M / 2 ≤ T.leaves ∧
        T_peel.leaves ≤ (T.leaves - T_rem.leaves) + 1 + T.height ∧
        T_peel.leaves ≤ M + T.height ∧
        T_peel.height ≤ T.height ∧
        T_rem.height ≤ T.height ∧
        ∀ (y : Fin t → Bool) (j : Fin b),
          T.eval y j = xor (T_peel.eval y j) (T_rem.eval y j) := by
  intro T
  induction T with
  | leaf _ => intro h; simp [DTree.leaves] at h; omega
  | branch v lo hi ih1 ih2 =>
    intro hgt
    simp only [DTree.leaves] at hgt
    let zLeaf : DTree t b := DTree.leaf fun _ => false
    by_cases hlo : M < lo.leaves
    · obtain ⟨P, R, hdec, hPlin, hPbd, hPh, hRh, hxor⟩ := ih1 hlo
      refine ⟨DTree.branch v P zLeaf, DTree.branch v R hi,
        by simp only [DTree.leaves]; omega,
        by simp only [DTree.leaves, DTree.height, zLeaf]; omega,
        by simp only [DTree.leaves, DTree.height, zLeaf]; omega,
        by simp only [DTree.height, zLeaf]; omega,
        by simp only [DTree.height]; omega,
        fun y j => by
          dsimp only [DTree.eval, zLeaf]
          cases y v with | false => exact hxor y j | true => simp⟩
    · by_cases hhi : M < hi.leaves
      · obtain ⟨P, R, hdec, hPlin, hPbd, hPh, hRh, hxor⟩ := ih2 hhi
        refine ⟨DTree.branch v zLeaf P, DTree.branch v lo R,
          by simp only [DTree.leaves]; omega,
          by simp only [DTree.leaves, DTree.height, zLeaf]; omega,
          by simp only [DTree.leaves, DTree.height, zLeaf]; omega,
          by simp only [DTree.height, zLeaf]; omega,
          by simp only [DTree.height]; omega,
          fun y j => by
            dsimp only [DTree.eval, zLeaf]
            cases y v with | false => simp | true => exact hxor y j⟩
      · by_cases hlo_big : M / 2 + 1 ≤ lo.leaves
        · refine ⟨DTree.branch v lo zLeaf, DTree.branch v zLeaf hi,
            by simp only [DTree.leaves, zLeaf]; omega,
            by simp only [DTree.leaves, DTree.height, zLeaf]; omega,
            by simp only [DTree.leaves, DTree.height, zLeaf]; omega,
            by simp only [DTree.height, zLeaf]; omega,
            by simp only [DTree.height, zLeaf]; omega,
            fun y j => by dsimp only [DTree.eval, zLeaf]; cases y v <;> simp⟩
        · have hhi_big : M / 2 + 1 ≤ hi.leaves := by omega
          refine ⟨DTree.branch v zLeaf hi, DTree.branch v lo zLeaf,
            by simp only [DTree.leaves, zLeaf]; omega,
            by simp only [DTree.leaves, DTree.height, zLeaf]; omega,
            by simp only [DTree.leaves, DTree.height, zLeaf]; omega,
            by simp only [DTree.height, zLeaf]; omega,
            by simp only [DTree.height, zLeaf]; omega,
            fun y j => by dsimp only [DTree.eval, zLeaf]; cases y v <;> simp⟩

/-- Full dummy-leaf collapse of a decision tree `T` into a list of subtrees whose XOR equals `T`,
with every subtree bounded by `M + T.height` leaves and total leaf count bounded cleanly. -/
private theorem decompose_dtree {t b : ℕ} (M : ℕ) (hM : 2 ≤ M) :
    ∀ (k : ℕ) (T : DTree t b), T.leaves ≤ k →
      ∃ Ts : List (DTree t b),
        1 ≤ Ts.length ∧
        (Ts.length - 1) * (M / 2) ≤ T.leaves ∧
        (Ts.map DTree.leaves).sum ≤ T.leaves + (Ts.length - 1) * (T.height + 1) ∧
        (∀ S ∈ Ts, S.leaves ≤ M + T.height ∧ S.height ≤ T.height) ∧
        ∀ (y : Fin t → Bool) (j : Fin b),
          T.eval y j = finXor fun i : Fin Ts.length => (Ts.get i).eval y j := by
  intro k
  induction k with
  | zero => intro T hT; have := T.leaves_pos; omega
  | succ k ih =>
    intro T hT
    by_cases hle : T.leaves ≤ M
    · refine ⟨[T], by simp, by simp, by simp, ?_, ?_⟩
      · intro S hS; simp only [List.mem_singleton] at hS; subst hS; exact ⟨by omega, le_rfl⟩
      · intro y j
        apply boolZ2_injective
        rw [boolZ2_finXor]; simp
    · obtain ⟨P, R, hdec, hPlin, hPbd, hPh, hRh, hxor⟩ := peel_dtree M hM T (by omega)
      have hR_le : R.leaves ≤ k := by omega
      obtain ⟨rest, hlen, hcnt, hsum, hmem, heval⟩ := ih R hR_le
      refine ⟨P :: rest, by simp, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, Nat.add_sub_cancel]
        have h1 : rest.length = (rest.length - 1) + 1 := by omega
        calc rest.length * (M / 2) = (rest.length - 1) * (M / 2) + M / 2 := by
              conv_lhs => rw [h1]; rw [Nat.add_mul, one_mul]
          _ ≤ R.leaves + M / 2 := Nat.add_le_add_right hcnt _
          _ ≤ T.leaves := hdec
      · simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
        have hRh' : (rest.length - 1) * (R.height + 1) ≤ (rest.length - 1) * (T.height + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h1 : rest.length * (T.height + 1) =
            (rest.length - 1) * (T.height + 1) + (T.height + 1) := by
          have : rest.length = (rest.length - 1) + 1 := by omega
          conv_lhs => rw [this]; rw [Nat.add_mul, one_mul]
        omega
      · intro S hS
        rcases List.mem_cons.mp hS with rfl | hSrest
        · exact ⟨hPbd, hPh⟩
        · obtain ⟨h1, h2⟩ := hmem S hSrest
          exact ⟨by omega, h2.trans hRh⟩
      · intro y j
        rw [hxor y j, heval y j]
        apply boolZ2_injective
        rw [boolZ2_xor, boolZ2_finXor, boolZ2_finXor]
        change boolZ2 (P.eval y j) + ∑ i : Fin rest.length, boolZ2 ((rest.get i).eval y j) =
          ∑ i : Fin (rest.length + 1), boolZ2 (((P :: rest).get i).eval y j)
        rw [Fin.sum_univ_succ]; rfl

/-- Helper: execute a list of `b`-bit oracles `Cs` sequentially on `t + b + m_sub` qubits so that
their outputs XOR together into the `b`-bit output register. -/
private theorem implementsBooleanOracle_fold_xor_multi {t b m K : ℕ}
    (gs : Fin K → (Fin t → Bool) → Fin b → Bool)
    (Cs : Fin K → Circuit (t + b + m))
    (hImpl : ∀ i, ImplementsBooleanOracle (gs i) (Cs i)) :
    ImplementsBooleanOracle (fun y j => finXor fun i => gs i y j)
      ((List.finRange K).flatMap Cs) := by
  rw [implementsBooleanOracle_iff]; intro y out
  suffices hpref : ∀ (r : ℕ) (hr : r ≤ K),
      Circuit.eval ((List.finRange r).flatMap fun i => Cs ⟨i.val, by omega⟩)
        (ket (padZero (t + b) m (Fin.append y out))) =
        ket (padZero (t + b) m (Fin.append y
          (fun j => xor (out j) (finXor fun i : Fin r => gs ⟨i.val, by omega⟩ y j)))) by
    have hEq : (List.finRange K).flatMap Cs =
        (List.finRange K).flatMap fun i => Cs ⟨i.val, i.isLt⟩ := rfl
    rw [hEq, hpref K le_rfl]
  intro r hr
  induction r with
  | zero =>
    simp only [List.finRange_zero, List.flatMap_nil, Circuit.eval_nil, finXor_zero, Bool.xor_false]
  | succ r ih =>
    have hflat : ((List.finRange (r + 1)).flatMap fun i => Cs ⟨i.val, by omega⟩) =
        ((List.finRange r).flatMap fun i => Cs ⟨i.val, by omega⟩) ++ Cs ⟨r, by omega⟩ := by
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      congr 1; rw [List.flatMap_map]; rfl
    rw [hflat, Circuit.eval_append, ih (by omega),
      ((implementsBooleanOracle_iff _ _).mp (hImpl ⟨r, by omega⟩)) y _]
    congr 1; congr 1; congr 1; funext j
    rw [Bool.xor_assoc]
    congr 1
    apply boolZ2_injective
    rw [boolZ2_xor, boolZ2_finXor, boolZ2_finXor, Fin.sum_univ_castSucc]
    rfl

/-- **Theorem (`thm:partial_tradeoff`, `main.tex:81-83, 416-438`)**:
For any upper-bound constant `c_max > 0`, there exist constants `c_min, C_s, C_d > 0` such that
any partial Boolean function `f : {0, 1}^n → {0, 1, *}^b` (`n ≥ 2`, `b ≥ 1`) with effective
support `X ⊆ {0, 1}^n` of size `d = X.card ≥ 2` and `c_min · log₂ d ≤ m ≤ c_max · d` clean
ancillas can be implemented over `nctGateSet` in `O(n log₂ d + b d)` size and
`O(n log₂ n log₂ d / (n + m) + log₂ n + d (log₂ d + b log₂ m) / m)` depth.
Proved unconditionally under standard Lean axioms via `lem_hash_distinct`, `lem_hash_tradeoff`,
`exists_dtree_circuit`, and deterministic dummy-leaf decision-tree collapse. -/
theorem thm_partial_tradeoff (c_max : ℝ) (hc : 0 < c_max) :
    ∃ c_min C_s C_d : ℝ, 0 < c_min ∧ 0 < C_s ∧ 0 < C_d ∧
      ∀ (n b m : ℕ), 2 ≤ n → 1 ≤ b →
        ∀ (X : Finset (Fin n → Bool)), 2 ≤ X.card →
          c_min * Real.logb 2 (X.card : ℝ) ≤ (m : ℝ) →
          (m : ℝ) ≤ c_max * (X.card : ℝ) →
          ∀ f : (Fin n → Bool) → Fin b → Option Bool,
            ∃ C : Circuit (n + b + m),
              Circuit.IsOver nctGateSet C ∧
              ImplementsPartialBooleanOracle X f C ∧
              (C.length : ℝ) ≤ C_s * ((n : ℝ) * Real.logb 2 (X.card : ℝ) + (b : ℝ) * (X.card : ℝ)) ∧
              (circuitDepth C : ℝ) ≤
                C_d * (((n : ℝ) * Real.logb 2 (n : ℝ) * Real.logb 2 (X.card : ℝ)) /
                    ((n : ℝ) + (m : ℝ)) +
                  Real.logb 2 (n : ℝ) +
                  ((X.card : ℝ) * (Real.logb 2 (X.card : ℝ) +
                    (b : ℝ) * Real.logb 2 (m : ℝ))) / (m : ℝ)) := by
  obtain ⟨C_hs, C_hd, hChs, hChd, hHash⟩ := lem_hash_tradeoff
  let C_s : ℝ := max (8 * C_hs) 24
  let C_d : ℝ := 16 * C_hd * (1 + c_max) + 400 * (1 + c_max)
  refine ⟨48, C_s, C_d, by norm_num, by positivity, by positivity,
    fun n b m hn hb X hX hm_lb hm_ub f => ?_⟩
  let d := X.card
  let t := 2 * Nat.clog 2 d
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlogd_ge1 : (1 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hd_pos]; norm_num; exact_mod_cast hX
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]; norm_num; exact_mod_cast hn
  have hclog_d : (Nat.clog 2 d : ℝ) ≤ 2 * Real.logb 2 (d : ℝ) := clog2_le_two_logb hX
  have ht_pos : 2 ≤ t := by
    have : 1 ≤ Nat.clog 2 d := Nat.clog_pos (by omega) (by omega)
    dsimp only [t]; omega
  have ht_ub : (t : ℝ) ≤ 4 * Real.logb 2 (d : ℝ) := by
    have : (t : ℝ) = 2 * (Nat.clog 2 d : ℝ) := by dsimp only [t]; push_cast; ring
    linarith
  have hm_ge48 : 48 ≤ m := by
    have h1 : (48 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogm_ge1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hm_pos]; norm_num; exact_mod_cast (by omega : 2 ≤ m)
  have h12t_le_m : 12 * t ≤ m := by
    have h1 : 12 * (t : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast h1
  -- Step 1: Collision-free linear hash `h₁ : 𝔽₂ⁿ → 𝔽₂ᵗ` on `X`.
  obtain ⟨A, hA_inj⟩ := lem_hash_distinct X
  let Y : Finset (Fin t → Bool) := X.image (linearHash A)
  have hY_card : Y.card = d := Finset.card_image_of_injOn hA_inj
  -- Induced partial function `g : {0, 1}^t → {0, 1}^b` with
  -- `g (linearHash A x) j = (f x j).getD false` on `X`.
  classical
  let g : (Fin t → Bool) → Fin b → Bool := fun y j =>
    if h : ∃ x ∈ X, linearHash A x = y then (f (Classical.choose h) j).getD false else false
  have hg_eq : ∀ x ∈ X, g (linearHash A x) = fun j => (f x j).getD false := fun x hx => by
    funext j
    have hex : ∃ x' ∈ X, linearHash A x' = linearHash A x := ⟨x, hx, rfl⟩
    dsimp only [g]; rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    rw [hA_inj hspec.1 hx hspec.2]
  -- Step 2: Build decision tree `T` for `g` on `Y` (`T.leaves = d`, `T.height ≤ t`) and collapse
  -- it.
  obtain ⟨T, hT_leaves, hT_height, hT_eval⟩ := exists_dtree Y (by omega) g
  let M := m / 4
  have hM_ge12 : 12 ≤ M := by omega
  have ht_le_Mhalf : t + 1 ≤ M / 2 := by omega
  obtain ⟨Ts, hTs_pos, hTs_cnt, hTs_sum, hTs_mem, hTs_xor⟩ :=
    decompose_dtree M (by omega) d T (by omega)
  have hTs_sum_le : (Ts.map DTree.leaves).sum ≤ 2 * d := by
    have h1 : (Ts.length - 1) * (T.height + 1) ≤ (Ts.length - 1) * (M / 2) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  -- Step 3: Build hash circuit `C_h1` on `n + t + (m - t)` qubits and tree circuits `Cs` on
  -- `t + b + (m - t)` qubits, then embed both into `N = n + b + m` qubits!
  let mRem := m - t
  have hmRem_ge : 2 * (M + t) ≤ mRem := by omega
  obtain ⟨Ch0, hOverCh0, hImplCh0, hLenCh0, hDepCh0⟩ := hHash n t mRem hn (by omega) A
  have hTreeCircs : ∀ i : Fin Ts.length,
      ∃ Ct : Circuit (t + b + mRem),
        Circuit.IsOver nctGateSet Ct ∧
        ImplementsBooleanOracle (Ts.get i).eval Ct ∧
        Ct.length ≤ (2 * b + 8) * (Ts.get i).leaves + 2 ∧
        circuitDepth Ct ≤ 4 * t + (b + 2) * (2 * Nat.clog 2 m + 1) + 2 := fun i => by
    obtain ⟨hS_le, hS_h⟩ := hTs_mem (Ts.get i) (List.get_mem Ts i)
    obtain ⟨C0, hOv0, hIm0, hL0, hD0⟩ := exists_dtree_circuit (Ts.get i)
    have hpad : 2 * (Ts.get i).leaves ≤ mRem := by omega
    obtain ⟨Ct, hOv, hIm, hL, hD⟩ := implementsBooleanOracle_padAncilla hpad hOv0 hIm0
    refine ⟨Ct, hOv, hIm, by rw [hL]; exact hL0, ?_⟩
    rw [hD]
    have hS_le_m : (Ts.get i).leaves ≤ m := by omega
    have hclog_mono : Nat.clog 2 (Ts.get i).leaves ≤ Nat.clog 2 m :=
      Nat.clog_mono_right 2 hS_le_m
    have hmul_le : (b + 2) * (2 * Nat.clog 2 (Ts.get i).leaves + 1) ≤
        (b + 2) * (2 * Nat.clog 2 m + 1) :=
      Nat.mul_le_mul_left (b + 2) (by omega)
    omega
  choose Cs hOverCs hImplCs hLenCs hDepCs using hTreeCircs
  let Ctrees0 : Circuit (t + b + mRem) := (List.finRange Ts.length).flatMap Cs
  have hOverTrees0 : Circuit.IsOver nctGateSet Ctrees0 :=
    isOver_flatMap _ _ fun i _ => hOverCs i
  have hImplTrees0 : ImplementsBooleanOracle T.eval Ctrees0 := by
    have hfold := implementsBooleanOracle_fold_xor_multi (fun i => (Ts.get i).eval) Cs hImplCs
    rw [implementsBooleanOracle_iff] at hfold ⊢
    intro y out
    rw [hfold y out]
    congr 1; congr 1; congr 1; funext j; congr 1
    exact (hTs_xor y j).symm
  -- Wire embeddings into `N = n + b + m`:
  -- `[0, n)`: input `x`
  -- `[n, n + b)`: output `out`
  -- `[n + b, n + b + t)`: hashed register `h₁(x)`
  -- `[n + b + t, n + b + m)`: remaining `mRem = m - t` scratch ancillas
  let N := n + b + m
  let eHash : Fin (n + t + mRem) ↪ Fin N :=
    finEmb (fun i =>
      if h1 : i.val < n then ⟨i.val, by omega⟩
      else ⟨n + b + (i.val - n), by have := i.isLt; omega⟩) (by
      intro a b hab
      by_cases ha : a.val < n <;> by_cases hb : b.val < n <;>
        simp only [ha, hb, ↓reduceDIte] at hab
      · exact Fin.ext (by have hv := congrArg Fin.val hab; dsimp at hv; exact hv)
      · have hv := congrArg Fin.val hab; dsimp at hv; omega
      · have hv := congrArg Fin.val hab; dsimp at hv; omega
      · have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega))
  let eTrees : Fin (t + b + mRem) ↪ Fin N :=
    finEmb (fun i =>
      if h1 : i.val < t then ⟨n + b + i.val, by omega⟩
      else if h2 : i.val < t + b then ⟨n + (i.val - t), by omega⟩
      else ⟨n + b + t + (i.val - (t + b)), by have := i.isLt; omega⟩) (by
      intro a₁ a₂ hab
      by_cases ha1 : a₁.val < t <;> by_cases hb1 : a₂.val < t <;>
        simp only [ha1, hb1, ↓reduceDIte] at hab
      · have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)
      · by_cases hb2 : a₂.val < t + b <;> simp only [hb2, ↓reduceDIte] at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv; omega)
      · by_cases ha2 : a₁.val < t + b <;> simp only [ha2, ↓reduceDIte] at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv; omega)
      · by_cases ha2 : a₁.val < t + b <;> by_cases hb2 : a₂.val < t + b <;>
          simp only [ha2, hb2, ↓reduceDIte] at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
  let Ch := Circuit.mapWires eHash Ch0
  let Ct := Circuit.mapWires eTrees Ctrees0
  let C : Circuit N := Ch ++ Ct ++ Ch.reverse
  have hOverCh : Circuit.IsOver nctGateSet Ch := isOver_mapWires eHash hOverCh0
  have hOverCt : Circuit.IsOver nctGateSet Ct := isOver_mapWires eTrees hOverTrees0
  refine ⟨C, isOver_append (isOver_append hOverCh hOverCt) (isOver_reverse hOverCh), ?_, ?_, ?_⟩
  · -- Correctness on all `x ∈ X`.
    rw [implementsPartialBooleanOracle_iff]; intro x hx out
    let y : Fin t → Bool := linearHash A x
    let midState : (Fin b → Bool) → Fin N → Bool := fun out' q =>
      if h1 : q.val < n then x ⟨q.val, h1⟩
      else if h2 : q.val < n + b then out' ⟨q.val - n, by omega⟩
      else if h3 : q.val < n + b + t then y ⟨q.val - (n + b), by omega⟩
      else false
    have hEvalHash : ∀ out' : Fin b → Bool,
        Circuit.eval Ch (ket (padZero (n + b) m (Fin.append x out'))) = ket (midState out') := by
      intro out'
      let w0 := padZero (n + b) m (Fin.append x out')
      have hcomp_eq : w0 ∘ eHash = padZero (n + t) mRem (Fin.append x fun _ => false) := by
        funext i; simp only [Function.comp_apply]
        by_cases h1 : i.val < n
        · have hei : eHash i = ⟨i.val, by omega⟩ := by
            ext; dsimp only [eHash]; rw [finEmb_apply]; rw [dite_eq_left h1]
          rw [hei]; dsimp only [w0]
          rw [padZero_append_in x out' ⟨i.val, h1⟩, padZero_append_in x _ ⟨i.val, h1⟩]
        · have hei : eHash i = ⟨n + b + (i.val - n), by have := i.isLt; omega⟩ := by
            ext; dsimp only [eHash]; rw [finEmb_apply]; rw [dite_eq_right h1]
          rw [hei]; dsimp only [w0]
          rw [padZero_append_anc x out'
            ⟨i.val - n, by have := i.isLt; dsimp only [mRem] at *; omega⟩]
          by_cases h2 : i.val < n + t
          · have h := padZero_append_out x (fun _ : Fin t => false) (m :=
            mRem) ⟨i.val - n, by omega⟩
            have heq : (⟨n + (i.val - n), by have := i.isLt; omega⟩ : Fin (n + t + mRem)) = i :=
              Fin.ext (by dsimp; omega)
            rw [heq] at h; exact h.symm
          · have h := padZero_append_anc x (fun _ : Fin t => false) (m := mRem)
              ⟨i.val - (n + t), by have := i.isLt; omega⟩
            have heq : (⟨n + t + (i.val - (n + t)), by have := i.isLt; omega⟩ :
                Fin (n + t + mRem)) = i := Fin.ext (by dsimp; omega)
            rw [heq] at h; exact h.symm
      have hsub := ((implementsBooleanOracle_iff _ _).mp hImplCh0) x (fun _ => false)
      rw [← hcomp_eq] at hsub
      rw [eval_mapWires_ket eHash Ch0 w0 _ hsub]
      congr 1; funext q
      dsimp only [midState]
      by_cases h1 : q.val < n
      · have hqe : q = eHash ⟨q.val, by omega⟩ := by
          ext; dsimp only [eHash]; rw [finEmb_apply]; dsimp; rw [dite_eq_left h1]
        rw [dite_eq_left h1]
        conv_lhs => rw [hqe]; rw [glue_apply_emb]
        exact padZero_append_in x _ ⟨q.val, h1⟩
      · by_cases h2 : q.val < n + b
        · have hnot : ∀ i, eHash i ≠ q := fun i hi => by
            have hv := congrArg Fin.val hi; dsimp only [eHash] at hv; rw [finEmb_apply] at hv
            split_ifs at hv <;> (dsimp at hv; omega)
          rw [glue_of_not eHash _ w0 hnot, dite_eq_right h1, dite_eq_left h2]
          have h := padZero_append_out x out' (m := m) ⟨q.val - n, by omega⟩
          have heq : (⟨n + (q.val - n), by omega⟩ : Fin N) = q := Fin.ext (by dsimp; omega)
          rw [heq] at h; exact h
        · have hqe : q = eHash
              ⟨n + (q.val - (n + b)), by have := q.isLt; dsimp only [N, mRem] at *; omega⟩ := by
            ext; dsimp only [eHash]; rw [finEmb_apply]; dsimp; rw [dite_eq_right (by omega)]
            dsimp; omega
          rw [dite_eq_right h1, dite_eq_right h2]
          conv_lhs => rw [hqe]; rw [glue_apply_emb]
          by_cases h3 : q.val < n + b + t
          · rw [dite_eq_left h3]
            have h := padZero_append_out x (fun j => xor false (linearHash A x j)) (m := mRem)
              ⟨q.val - (n + b), by dsimp only [t, d] at *; omega⟩
            simpa [y] using h
          · rw [dite_eq_right h3]
            have h := padZero_append_anc x (fun j => xor false (linearHash A x j)) (m := mRem)
              ⟨q.val - (n + b + t), by have := q.isLt; omega⟩
            have heq : (⟨n + t + (q.val - (n + b + t)), by have := q.isLt; omega⟩ :
                Fin (n + t + mRem)) = ⟨n + (q.val - (n + b)), by have := q.isLt; omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq] at h; exact h
    let outFinal : Fin b → Bool := fun j => xor (out j) ((f x j).getD false)
    have hT_fx : T.eval y = fun j => (f x j).getD false := by
      have hy : y ∈ Y := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      rw [hT_eval y hy, hg_eq x hx]
    have hEvalTrees : Circuit.eval Ct (ket (midState out)) = ket (midState outFinal) := by
      have hcomp_eq : midState out ∘ eTrees = padZero (t + b) mRem (Fin.append y out) := by
        funext i; simp only [Function.comp_apply]
        by_cases h1 : i.val < t
        · have hei : eTrees i = ⟨n + b + i.val, by omega⟩ := by
            ext; dsimp only [eTrees]; rw [finEmb_apply]; rw [dite_eq_left h1]
          rw [hei]; dsimp only [midState]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          rw [padZero_append_in y out ⟨i.val, h1⟩]; congr 1; ext; dsimp; omega
        · by_cases h2 : i.val < t + b
          · have hei : eTrees i = ⟨n + (i.val - t), by omega⟩ := by
              ext; dsimp only [eTrees]; rw [finEmb_apply]; rw [dite_eq_right h1, dite_eq_left h2]
            rw [hei]; dsimp only [midState]
            rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            have h := padZero_append_out y out (m := mRem) ⟨i.val - t, by omega⟩
            have heq : (⟨t + (i.val - t), by have := i.isLt; omega⟩ : Fin (t + b + mRem)) = i :=
              Fin.ext (by dsimp; omega)
            rw [heq] at h; rw [h]; congr 1; ext; dsimp; omega
          · have hei : eTrees i = ⟨n + b + t + (i.val - (t + b)), by have := i.isLt; omega⟩ := by
              ext; dsimp only [eTrees]; rw [finEmb_apply]; rw [dite_eq_right h1, dite_eq_right h2]
            rw [hei]; dsimp only [midState]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
            have h := padZero_append_anc y out (m := mRem)
              ⟨i.val - (t + b), by have := i.isLt; omega⟩
            have heq : (⟨t + b + (i.val - (t + b)), by have := i.isLt; omega⟩ :
                Fin (t + b + mRem)) = i := Fin.ext (by dsimp; omega)
            rw [heq] at h; exact h.symm
      have hsub := ((implementsBooleanOracle_iff _ _).mp hImplTrees0) y out
      rw [← hcomp_eq, hT_fx] at hsub
      rw [eval_mapWires_ket eTrees Ctrees0 (midState out) _ hsub]
      congr 1; funext q
      dsimp only [midState]
      by_cases h1 : q.val < n
      · have hnot : ∀ i, eTrees i ≠ q := fun i hi => by
          have hv := congrArg Fin.val hi; dsimp only [eTrees] at hv; rw [finEmb_apply] at hv
          split_ifs at hv <;> (dsimp at hv; omega)
        rw [glue_of_not eTrees _ _ hnot, dite_eq_left h1, dite_eq_left h1]
      · by_cases h2 : q.val < n + b
        · have hqe : q = eTrees ⟨t + (q.val - n), by omega⟩ := by
            ext; dsimp only [eTrees]; rw [finEmb_apply]; dsimp
            rw [dite_eq_right (by omega), dite_eq_left (by omega)]; dsimp; omega
          rw [dite_eq_right h1, dite_eq_left h2]
          conv_lhs => rw [hqe]; rw [glue_apply_emb]
          exact padZero_append_out y outFinal ⟨q.val - n, by omega⟩
        · by_cases h3 : q.val < n + b + t
          · have hqe : q = eTrees ⟨q.val - (n + b), by omega⟩ := by
              ext; dsimp only [eTrees]; rw [finEmb_apply]; dsimp; rw [dite_eq_left (by omega)]
              dsimp; omega
            rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
            conv_lhs => rw [hqe]; rw [glue_apply_emb]
            exact padZero_append_in y outFinal ⟨q.val - (n + b), by omega⟩
          · have hqe : q = eTrees ⟨t + b + (q.val - (n + b + t)),
                by have := q.isLt; dsimp only [N, mRem] at *; omega⟩ := by
              ext; dsimp only [eTrees]; rw [finEmb_apply]; dsimp
              rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp; omega
            rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
            conv_lhs => rw [hqe]; rw [glue_apply_emb]
            exact padZero_append_anc y outFinal ⟨q.val - (n + b + t), by have := q.isLt; omega⟩
    simp only [C, Circuit.eval_append]
    rw [hEvalHash out, hEvalTrees, ← hEvalHash outFinal, eval_reverse_eval_of_isOver_nct hOverCh]
  · -- Size bound: `O(n log₂ d + b d)`.
    have hLenCh : (Ch.length : ℝ) ≤ 4 * C_hs * ((n : ℝ) * Real.logb 2 (d : ℝ)) := by
      rw [show (Ch.length : ℝ) = (Ch0.length : ℝ) by simp [Ch, Circuit.mapWires]]
      calc (Ch0.length : ℝ) ≤ C_hs * ((n : ℝ) * (t : ℝ)) := hLenCh0
        _ ≤ C_hs * ((n : ℝ) * (4 * Real.logb 2 (d : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_ub (le_of_lt hn_pos))
              (le_of_lt hChs)
        _ = 4 * C_hs * ((n : ℝ) * Real.logb 2 (d : ℝ)) := by ring
    have hLenCt : (Ct.length : ℝ) ≤ 24 * ((b : ℝ) * (d : ℝ)) := by
      have hsum_nat : Ct.length ≤ (2 * b + 8) * (Ts.map DTree.leaves).sum + 2 * Ts.length := by
        rw [show Ct.length = ∑ i : Fin Ts.length, (Cs i).length by
          dsimp only [Ct, Ctrees0]; simp only [Circuit.mapWires, List.length_map]
          rw [List.length_flatMap, ← Fin.sum_univ_def]]
        calc ∑ i : Fin Ts.length, (Cs i).length
            ≤ ∑ i : Fin Ts.length, ((2 * b + 8) * (Ts.get i).leaves + 2) :=
              Finset.sum_le_sum fun i _ => hLenCs i
          _ = (2 * b + 8) * (∑ i : Fin Ts.length, (Ts.get i).leaves) + 2 * Ts.length := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
          _ = (2 * b + 8) * (Ts.map DTree.leaves).sum + 2 * Ts.length := by
              congr 2; rw [Fin.sum_univ_def]
              change ((List.finRange Ts.length).map (DTree.leaves ∘ Ts.get)).sum = _
              rw [← List.map_map, List.map_get_finRange]
      have hlen_le_d : Ts.length ≤ d + 1 := by
        have := Nat.le_mul_of_pos_right (Ts.length - 1) (show 0 < M / 2 by omega); omega
      have htot_nat : Ct.length ≤ 24 * (b * d) := by
        have hbd1 : d ≤ b * d := Nat.le_mul_of_pos_left d hb
        have h2 : (2 * b + 8) * (2 * d) = 4 * (b * d) + 16 * d := by ring
        have h3 := Nat.mul_le_mul_left (2 * b + 8) hTs_sum_le
        omega
      exact_mod_cast htot_nat
    have hlenC : (C.length : ℝ) = 2 * (Ch.length : ℝ) + (Ct.length : ℝ) := by
      exact_mod_cast (show C.length = 2 * Ch.length + Ct.length by
        simp only [C, List.length_append, List.length_reverse]; omega)
    have hCs1 : 8 * C_hs ≤ C_s := le_max_left _ _
    have hCs2 : (24 : ℝ) ≤ C_s := le_max_right _ _
    have hterm1 : 0 ≤ (n : ℝ) * Real.logb 2 (d : ℝ) := by positivity
    have hterm2 : 0 ≤ (b : ℝ) * (d : ℝ) := by positivity
    nlinarith
  · -- Depth bound: `O(n log₂ n log₂ d / (n + m) + log₂ n + d (log₂ d + b log₂ m) / m)`.
    have hDepCh : (circuitDepth Ch : ℝ) ≤
        8 * C_hd * (1 + c_max) *
          (((n : ℝ) * Real.logb 2 (n : ℝ) * Real.logb 2 (d : ℝ)) / ((n : ℝ) + (m : ℝ)) +
            Real.logb 2 (n : ℝ) +
            ((d : ℝ) * (Real.logb 2 (d : ℝ) + (b : ℝ) * Real.logb 2 (m : ℝ))) / (m : ℝ)) := by
      rw [show (circuitDepth Ch : ℝ) = (circuitDepth Ch0 : ℝ) by
        dsimp only [Ch]; rw [circuitDepth_mapWires]]
      have hdenom : ((n : ℝ) + (m : ℝ)) ≤ 2 * ((n : ℝ) + (mRem : ℝ)) := by
        exact_mod_cast (show n + m ≤ 2 * (n + mRem) by dsimp only [mRem]; omega)
      have hfrac1 : ((n : ℝ) * (t : ℝ) * Real.logb 2 (n : ℝ)) / ((n : ℝ) + (mRem : ℝ)) ≤
          8 * (((n : ℝ) * Real.logb 2 (n : ℝ) * Real.logb 2 (d : ℝ)) / ((n : ℝ) + (m : ℝ))) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hnum : (n : ℝ) * (t : ℝ) * Real.logb 2 (n : ℝ) ≤
            4 * ((n : ℝ) * Real.logb 2 (n : ℝ) * Real.logb 2 (d : ℝ)) := by
          have h := mul_le_mul_of_nonneg_left ht_ub
            (by positivity : 0 ≤ (n : ℝ) * Real.logb 2 (n : ℝ))
          linarith
        calc ((n : ℝ) * (t : ℝ) * Real.logb 2 (n : ℝ)) * ((n : ℝ) + (m : ℝ))
            ≤ (4 * ((n : ℝ) * Real.logb 2 (n : ℝ) * Real.logb 2 (d : ℝ))) *
                (2 * ((n : ℝ) + (mRem : ℝ))) :=
              mul_le_mul hnum hdenom (by positivity) (by positivity)
          _ = 8 * ((n : ℝ) * Real.logb 2 (n : ℝ) * Real.logb 2 (d : ℝ)) *
                ((n : ℝ) + (mRem : ℝ)) := by ring
      have hlognt : Real.logb 2 ((n : ℝ) * (t : ℝ)) ≤
          Real.logb 2 (n : ℝ) + 4 * Real.logb 2 (d : ℝ) := by
        rw [Real.logb_mul (ne_of_gt hn_pos) (by positivity)]
        have hlogt' : Real.logb 2 (t : ℝ) ≤ 4 * Real.logb 2 (d : ℝ) := by
          rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast (by omega : 0 < t))]
          have hd_pow : (2 : ℝ) ^ (4 * Real.logb 2 (d : ℝ)) = (d : ℝ) ^ (4 : ℕ) := by
            rw [mul_comm, Real.rpow_mul (by norm_num),
              Real.rpow_logb (by norm_num) (by norm_num) hd_pos]; norm_cast
          have hlog_le_d : Real.logb 2 (d : ℝ) ≤ (d : ℝ) := by
            rw [Real.logb_le_iff_le_rpow (by norm_num) hd_pos]
            exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := d))
          have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hX
          rw [hd_pow]; nlinarith [sq_nonneg ((d : ℝ) - 2)]
        linarith
      have hlogd_le_term : Real.logb 2 (d : ℝ) ≤
          c_max * (((d : ℝ) * (Real.logb 2 (d : ℝ) +
            (b : ℝ) * Real.logb 2 (m : ℝ))) / (m : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hm_pos]
        have h1 := mul_le_mul_of_nonneg_left hm_ub (by linarith only [hlogd_ge1] :
          (0 : ℝ) ≤ Real.logb 2 (d : ℝ))
        have h2 : c_max * (d : ℝ) * Real.logb 2 (d : ℝ) ≤
            c_max * ((d : ℝ) * (Real.logb 2 (d : ℝ) + (b : ℝ) * Real.logb 2 (m : ℝ))) := by
          have hnn : 0 ≤ (b : ℝ) * Real.logb 2 (m : ℝ) := by positivity
          calc c_max * (d : ℝ) * Real.logb 2 (d : ℝ)
              ≤ c_max * (d : ℝ) * (Real.logb 2 (d : ℝ) + (b : ℝ) * Real.logb 2 (m : ℝ)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = c_max * ((d : ℝ) * (Real.logb 2 (d : ℝ) + (b : ℝ) * Real.logb 2 (m : ℝ))) := by
                ring
        linarith
      have hcomb : ((n : ℝ) * (t : ℝ) * Real.logb 2 (n : ℝ)) / ((n : ℝ) + (mRem : ℝ)) +
            Real.logb 2 ((n : ℝ) * (t : ℝ)) ≤
          8 * (1 + c_max) *
            (((n : ℝ) * Real.logb 2 (n : ℝ) * Real.logb 2 (d : ℝ)) / ((n : ℝ) + (m : ℝ)) +
              Real.logb 2 (n : ℝ) +
              ((d : ℝ) * (Real.logb 2 (d : ℝ) + (b : ℝ) * Real.logb 2 (m : ℝ))) / (m : ℝ)) := by
        have hA := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ 8 * (1 + c_max) by linarith)
          (by positivity : 0 ≤ ((n : ℝ) * Real.logb 2 (n : ℝ) * Real.logb 2 (d : ℝ)) /
            ((n : ℝ) + (m : ℝ)))
        have hB := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 8 * (1 + c_max) by linarith)
          (show 0 ≤ Real.logb 2 (n : ℝ) by linarith)
        have hD := mul_le_mul_of_nonneg_right (show 4 * c_max ≤ 8 * (1 + c_max) by linarith)
          (by positivity : 0 ≤ ((d : ℝ) * (Real.logb 2 (d : ℝ) +
            (b : ℝ) * Real.logb 2 (m : ℝ))) / (m : ℝ))
        linarith
      calc (circuitDepth Ch0 : ℝ)
          ≤ C_hd * (((n : ℝ) * (t : ℝ) * Real.logb 2 (n : ℝ)) / ((n : ℝ) + (mRem : ℝ)) +
              Real.logb 2 ((n : ℝ) * (t : ℝ))) := hDepCh0
        _ ≤ C_hd * (8 * (1 + c_max) * _) := mul_le_mul_of_nonneg_left hcomb (le_of_lt hChd)
        _ = 8 * C_hd * (1 + c_max) * _ := by ring
    have hDepCt : (circuitDepth Ct : ℝ) ≤
        400 * (1 + c_max) *
          (((d : ℝ) * (Real.logb 2 (d : ℝ) + (b : ℝ) * Real.logb 2 (m : ℝ))) / (m : ℝ)) := by
      have h1 : circuitDepth Ct ≤ Ts.length * (4 * t + (b + 2) * (2 * Nat.clog 2 m + 1) + 2) := by
        dsimp only [Ct, Ctrees0]; rw [circuitDepth_mapWires]
        have hd := circuitDepth_flatMap_le_sum (List.finRange Ts.length) Cs
        calc circuitDepth ((List.finRange Ts.length).flatMap Cs)
            ≤ ((List.finRange Ts.length).map fun i => circuitDepth (Cs i)).sum := hd
          _ = ∑ i : Fin Ts.length, circuitDepth (Cs i) := by rw [← Fin.sum_univ_def]
          _ ≤ ∑ _i : Fin Ts.length, (4 * t + (b + 2) * (2 * Nat.clog 2 m + 1) + 2) :=
              Finset.sum_le_sum fun i _ => hDepCs i
          _ = Ts.length * (4 * t + (b + 2) * (2 * Nat.clog 2 m + 1) + 2) := by simp
      have hTs_R : (Ts.length : ℝ) ≤ (10 + c_max) * ((d : ℝ) / (m : ℝ)) := by
        have hM2_lb : (m : ℝ) ≤ 10 * ((M / 2 : ℕ) : ℝ) := by
          have : m ≤ 10 * (M / 2) := by dsimp only [M]; omega
          exact_mod_cast this
        have hcntR : ((Ts.length - 1 : ℕ) : ℝ) * ((M / 2 : ℕ) : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast (hTs_cnt.trans (hT_leaves.trans hY_card).le)
        have hlen_sub : ((Ts.length - 1 : ℕ) : ℝ) = (Ts.length : ℝ) - 1 := by
          rw [Nat.cast_sub hTs_pos, Nat.cast_one]
        rw [mul_div_assoc', le_div_iff₀ hm_pos]
        have h1 : ((Ts.length : ℝ) - 1) * (m : ℝ) ≤ 10 * (d : ℝ) := by
          calc ((Ts.length : ℝ) - 1) * (m : ℝ)
              ≤ ((Ts.length : ℝ) - 1) * (10 * ((M / 2 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hM2_lb (by rw [← hlen_sub]; exact Nat.cast_nonneg _)
            _ = 10 * (((Ts.length - 1 : ℕ) : ℝ) * ((M / 2 : ℕ) : ℝ)) := by rw [hlen_sub]; ring
            _ ≤ 10 * (d : ℝ) := mul_le_mul_of_nonneg_left hcntR (by norm_num)
        linarith
      have hclog_m : (Nat.clog 2 m : ℝ) ≤ 2 * Real.logb 2 (m : ℝ) := clog2_le_two_logb (by omega)
      have hper : (4 * (t : ℝ) + ((b : ℝ) + 2) * (2 * (Nat.clog 2 m : ℝ) + 1) + 2) ≤
          20 * (Real.logb 2 (d : ℝ) + (b : ℝ) * Real.logb 2 (m : ℝ)) := by
        have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        have hbm_nn : 0 ≤ (b : ℝ) * Real.logb 2 (m : ℝ) :=
          mul_nonneg (by linarith only [hbR]) (by linarith only [hlogm_ge1])
        have hcl_nn : (0 : ℝ) ≤ (Nat.clog 2 m : ℝ) := Nat.cast_nonneg _
        have hm1 : ((b : ℝ) + 2) * (2 * (Nat.clog 2 m : ℝ) + 1) ≤
            15 * ((b : ℝ) * Real.logb 2 (m : ℝ)) := by
          have h := mul_le_mul (show (b : ℝ) + 2 ≤ 3 * (b : ℝ) by linarith only [hbR])
            (show 2 * (Nat.clog 2 m : ℝ) + 1 ≤ 5 * Real.logb 2 (m : ℝ) by
              linarith only [hclog_m, hlogm_ge1])
            (by linarith only [hcl_nn]) (by linarith only [hbR])
          linarith only [h]
        linarith only [ht_ub, hm1, hlogd_ge1, hbm_nn]
      have hdepR : (circuitDepth Ct : ℝ) ≤
          (Ts.length : ℝ) * (4 * (t : ℝ) + ((b : ℝ) + 2) * (2 * (Nat.clog 2 m : ℝ) + 1) + 2) := by
        exact_mod_cast h1
      have hper_nn : 0 ≤ 4 * (t : ℝ) + ((b : ℝ) + 2) * (2 * (Nat.clog 2 m : ℝ) + 1) + 2 := by
        have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
        have hcl_nn : (0 : ℝ) ≤ (Nat.clog 2 m : ℝ) := Nat.cast_nonneg _
        have hprod := mul_nonneg (show (0 : ℝ) ≤ (b : ℝ) + 2 by linarith only [hb_pos])
          (show (0 : ℝ) ≤ 2 * (Nat.clog 2 m : ℝ) + 1 by linarith only [hcl_nn])
        linarith only [ht_nn, hprod]
      have hTs_nn : 0 ≤ (10 + c_max) * ((d : ℝ) / (m : ℝ)) :=
        mul_nonneg (by linarith only [hc]) (div_nonneg (le_of_lt hd_pos) (le_of_lt hm_pos))
      have hB_nn : 0 ≤ ((d : ℝ) * (Real.logb 2 (d : ℝ) + (b : ℝ) * Real.logb 2 (m : ℝ))) /
          (m : ℝ) :=
        div_nonneg (mul_nonneg (le_of_lt hd_pos)
          (add_nonneg (by linarith only [hlogd_ge1])
            (mul_nonneg (le_of_lt hb_pos) (by linarith only [hlogm_ge1])))) (le_of_lt hm_pos)
      calc (circuitDepth Ct : ℝ)
          ≤ ((10 + c_max) * ((d : ℝ) / (m : ℝ))) *
              (20 * (Real.logb 2 (d : ℝ) + (b : ℝ) * Real.logb 2 (m : ℝ))) :=
            hdepR.trans (mul_le_mul hTs_R hper hper_nn hTs_nn)
        _ = 20 * (10 + c_max) *
              (((d : ℝ) * (Real.logb 2 (d : ℝ) + (b : ℝ) * Real.logb 2 (m : ℝ))) / (m : ℝ)) := by
            ring
        _ ≤ 400 * (1 + c_max) *
              (((d : ℝ) * (Real.logb 2 (d : ℝ) + (b : ℝ) * Real.logb 2 (m : ℝ))) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hc]) hB_nn
    have hDepRev := circuitDepth_reverse Ch (arity_pos_of_isOver_nct hOverCh)
    have hdepC : (circuitDepth C : ℝ) ≤ 2 * (circuitDepth Ch : ℝ) + (circuitDepth Ct : ℝ) := by
      have hd1 := circuitDepth_append_le (Ch ++ Ct) Ch.reverse
      have hd2 := circuitDepth_append_le Ch Ct
      exact_mod_cast (show circuitDepth ((Ch ++ Ct) ++ Ch.reverse) ≤
        2 * circuitDepth Ch + circuitDepth Ct by omega)
    have hA_pad : 0 ≤ 400 * (1 + c_max) * (((n : ℝ) * Real.logb 2 (n : ℝ) * Real.logb 2 (d : ℝ)) /
        ((n : ℝ) + (m : ℝ)) + Real.logb 2 (n : ℝ)) :=
      mul_nonneg (by linarith only [hc]) (add_nonneg (div_nonneg
        (mul_nonneg (mul_nonneg (le_of_lt hn_pos) (by linarith only [hlogn_ge1]))
          (by linarith only [hlogd_ge1])) (by linarith only [hn_pos, hm_pos]))
        (by linarith only [hlogn_ge1]))
    dsimp only [C_d]; linarith only [hdepC, hDepCh, hDepCt, hA_pad]

end Papers.arxiv_2607_28402
