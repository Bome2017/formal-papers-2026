module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elfarouk Harb, "Improved Integrality Gap
   for Multicommodity Flow on Trees", arXiv:2609.07949 (v1), https://arxiv.org/abs/2609.07949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07949.Defs
public import Papers.arxiv_2609_07949.EnlargedTree
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2609_07949.IteratedRelaxation

/-!
# Four-Copy Reduction to Leaf-to-Leaf Path Coloring

This module formalizes Harb's four-copy reduction from weighted unit-demand multicommodity flow on
trees to bounded-congestion leaf-to-leaf path coloring on `enlargedTree`, proved under standard
Lean axioms.

Starting from an LP-feasible solution `x` on `T` with capacities `u` and request set `F`:
1. Making four labeled copies `F × Fin 4` of every extended request on `enlargedTree T F s t`
   and scaling capacities to `4 * enlargedCap u` preserves LP feasibility and multiplies the LP
   objective by `4`.
2. Applying Könemann–Parekh–Pritchard rounding (`exists_kpp_rounding_steps`) selects a
   leaf-to-leaf copy subset `J` of weight at least `4 * lpObjective F w x` with edge load at
   most `4 * enlargedCap u e + 2` in at most `6 * F.card + T.edgeFinset.card` steps.
3. Any capacity-respecting `Fin k`-coloring of `J` under the unscaled capacities `enlargedCap u`
   places at most one copy of each original request in any color class (via the capacity-one
   private edges), so the heaviest color class projects without weight loss to a feasible subset
   `S ⊆ F` of weight at least `(4 / k) * lpObjective F w x`.

## Main declarations

- `Papers.arxiv_2609_07949.copySrc`, `Papers.arxiv_2609_07949.copyDst`,
  `Papers.arxiv_2609_07949.copyWeight`, `Papers.arxiv_2609_07949.copyAssign`,
  `Papers.arxiv_2609_07949.card_fourCopy`,
  `Papers.arxiv_2609_07949.usesEdge_enlargedTree_inl_iff`,
  `Papers.arxiv_2609_07949.usesEdge_enlargedTree_private_false_iff`,
  `Papers.arxiv_2609_07949.usesEdge_enlargedTree_private_true_iff`,
  `Papers.arxiv_2609_07949.isLeafPathSystem_fourCopy`: four-copy instance on `F × Fin 4`.
- `Papers.arxiv_2609_07949.exists_kpp_fourCopy_selection`,
  `Papers.arxiv_2609_07949.exists_kpp_fourCopy_selection_steps`: four-copy KPP rounding and its
  quantitative `6 * F.card + T.edgeFinset.card` step bound.
- `Papers.arxiv_2609_07949.exists_feasibleSubset_of_validPathColoring_fourCopy`,
  `Papers.arxiv_2609_07949.exists_feasibleSubset_of_leafPathColoring`,
  `Papers.arxiv_2609_07949.exists_feasibleSubset_of_leafPathColoring_rat`: extraction of a
  capacity-feasible subset of weight at least `(4 / k) * W` from a valid leaf-path coloring.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.07949v1`),
`sec:rounding` (`fig:private`, lines 148--188) and `sec:algorithm` (lines 273--279).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07949

open SimpleGraph

/-! ### Four-Copy Instance and Reduction to Leaf-to-Leaf Path Coloring -/

section FourCopyReduction

variable {V ι : Type*}

/-- Source leaf `(p.1, false)` of copy `p : F × Fin 4` in `enlargedTree`. -/
def copySrc (F : Finset ι) (p : F × Fin 4) : V ⊕ (F × Bool) :=
  .inr (p.1, false)

theorem copySrc_def (F : Finset ι) :
    copySrc (V := V) F = fun p : F × Fin 4 ↦ .inr (p.1, false) := by rfl

@[simp, grind =]
theorem copySrc_apply (F : Finset ι) (p : F × Fin 4) :
    copySrc (V := V) F p = .inr (p.1, false) := by rfl

/-- Target leaf `(p.1, true)` of copy `p : F × Fin 4` in `enlargedTree`. -/
def copyDst (F : Finset ι) (p : F × Fin 4) : V ⊕ (F × Bool) :=
  .inr (p.1, true)

theorem copyDst_def (F : Finset ι) :
    copyDst (V := V) F = fun p : F × Fin 4 ↦ .inr (p.1, true) := by rfl

@[simp, grind =]
theorem copyDst_apply (F : Finset ι) (p : F × Fin 4) :
    copyDst (V := V) F p = .inr (p.1, true) := by rfl

/-- Weight of copy `p : F × Fin 4`, inherited from its underlying request `p.1.1`. -/
def copyWeight {F : Finset ι} (w : ι → ℝ) (p : F × Fin 4) : ℝ :=
  w p.1.1

theorem copyWeight_def {F : Finset ι} (w : ι → ℝ) :
    copyWeight (F := F) w = fun p : F × Fin 4 ↦ w p.1.1 := by rfl

@[simp, grind =]
theorem copyWeight_apply {F : Finset ι} (w : ι → ℝ) (p : F × Fin 4) :
    copyWeight w p = w p.1.1 := by rfl

/-- Fractional LP value of copy `p : F × Fin 4`, inherited from `p.1.1`. -/
def copyAssign {F : Finset ι} (x : ι → ℝ) (p : F × Fin 4) : ℝ :=
  x p.1.1

theorem copyAssign_def {F : Finset ι} (x : ι → ℝ) :
    copyAssign (F := F) x = fun p : F × Fin 4 ↦ x p.1.1 := by rfl

@[simp, grind =]
theorem copyAssign_apply {F : Finset ι} (x : ι → ℝ) (p : F × Fin 4) :
    copyAssign x p = x p.1.1 := by rfl

/-- Total number of labeled copies in `F × Fin 4`: `4 * |F|`. -/
theorem card_fourCopy (F : Finset ι) :
    Fintype.card (F × Fin 4) = 4 * F.card := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]

/-- An extended copy `p : F × Fin 4` uses a lifted original edge `s(.inl a, .inl b)` in
`enlargedTree T F s t` if and only if its underlying request `p.1.1` uses `s(a, b)` in `T`. -/
theorem usesEdge_enlargedTree_inl_iff {T : SimpleGraph V} (hT : T.IsTree) (F : Finset ι)
    (s t : ι → V) (p : F × Fin 4) (a b : V) :
    usesEdge (isTree_enlargedTree hT F s t) (copySrc F) (copyDst F) p s(.inl a, .inl b) ↔
      usesEdge hT s t p.1.1 s(a, b) := by
  rw [usesEdge_iff, usesEdge_iff, copySrc_apply, copyDst_apply,
    uniquePath_enlargedTree_inr_edges hT]
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false]
  have hnot1 : s(Sum.inl a, Sum.inl b) ≠ s(Sum.inr (p.1, false), Sum.inl (s p.1.1)) := by
    simp
  have hnot2 : s(Sum.inl a, Sum.inl b) ≠ s(Sum.inl (t p.1.1), Sum.inr (p.1, true)) := by
    simp
  simp only [hnot1, hnot2, false_or, or_false]
  constructor
  · rintro ⟨e, he, heq⟩
    have hinj : Function.Injective (Sym2.map (Sum.inl : V → V ⊕ (F × Bool))) :=
      Sym2.map.injective Sum.inl_injective
    have heq' : Sym2.map (Sum.inl : V → V ⊕ (F × Bool)) s(a, b) = Sym2.map Sum.inl e := by
      simpa using heq.symm
    rwa [hinj heq']
  · intro he
    exact ⟨s(a, b), he, rfl⟩

/-- An extended copy `p : F × Fin 4` uses the source private edge
`s(.inr (g, false), .inl (s g.1))` if and only if `p` is one of the four copies of `g`. -/
theorem usesEdge_enlargedTree_private_false_iff {T : SimpleGraph V} (hT : T.IsTree)
    (F : Finset ι) (s t : ι → V) (p : F × Fin 4) (g : F) :
    usesEdge (isTree_enlargedTree hT F s t) (copySrc F) (copyDst F) p
      s(.inr (g, false), .inl (s g.1)) ↔ p.1 = g := by
  rw [usesEdge_iff, copySrc_apply, copyDst_apply, uniquePath_enlargedTree_inr_edges hT]
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false]
  have hnot_mid : ∀ e ∈ (hT.uniquePath (s p.1.1) (t p.1.1)).edges,
      Sym2.map Sum.inl e ≠ s(Sum.inr (g, false), Sum.inl (s g.1)) := by
    intro e _
    induction e using Sym2.ind with
    | _ u v => simp
  have hnot_end : s(Sum.inr (g, false), Sum.inl (s g.1)) ≠
      s(Sum.inl (t p.1.1), Sum.inr (p.1, true)) := by
    simp
  constructor
  · rintro (heq | ⟨e, he, heq⟩ | heq)
    · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (Prod.mk.inj (Sum.inr_injective h1)).1.symm
      · exact (Sum.inr_ne_inl h1).elim
    · exact (hnot_mid e he heq).elim
    · exact (hnot_end heq).elim
  · rintro rfl
    exact Or.inl rfl

/-- An extended copy `p : F × Fin 4` uses the target private edge
`s(.inl (t g.1), .inr (g, true))` if and only if `p` is one of the four copies of `g`. -/
theorem usesEdge_enlargedTree_private_true_iff {T : SimpleGraph V} (hT : T.IsTree)
    (F : Finset ι) (s t : ι → V) (p : F × Fin 4) (g : F) :
    usesEdge (isTree_enlargedTree hT F s t) (copySrc F) (copyDst F) p
      s(.inl (t g.1), .inr (g, true)) ↔ p.1 = g := by
  rw [usesEdge_iff, copySrc_apply, copyDst_apply, uniquePath_enlargedTree_inr_edges hT]
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false]
  have hnot_start : s(Sum.inl (t g.1), Sum.inr (g, true)) ≠
      s(Sum.inr (p.1, false), Sum.inl (s p.1.1)) := by
    simp
  have hnot_mid : ∀ e ∈ (hT.uniquePath (s p.1.1) (t p.1.1)).edges,
      Sym2.map Sum.inl e ≠ s(Sum.inl (t g.1), Sum.inr (g, true)) := by
    intro e _
    induction e using Sym2.ind with
    | _ u v => simp
  constructor
  · rintro (heq | ⟨e, he, heq⟩ | heq)
    · exact (hnot_start heq).elim
    · exact (hnot_mid e he heq).elim
    · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact (Prod.mk.inj (Sum.inr_injective h2)).1.symm
      · exact (Sum.inl_ne_inr h1).elim
  · rintro rfl
    exact Or.inr (Or.inr rfl)

/-- Every subset `J` of extended four-copy requests forms a leaf-to-leaf path system with
distinct endpoints on `enlargedTree T F s t`. -/
theorem isLeafPathSystem_fourCopy [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (F : Finset ι) (s t : ι → V) (J : Finset (F × Fin 4)) :
    IsLeafPathSystem (enlargedTree T F s t) J (copySrc F) (copyDst F) := by
  rw [isLeafPathSystem_iff]
  refine fun _ _ ↦ ⟨inr_mem_leaves_enlargedTree T F s t _,
    inr_mem_leaves_enlargedTree T F s t _, ?_⟩
  simp

private theorem fractionalEdgeLoad_fourCopy_inl {T : SimpleGraph V} (hT : T.IsTree)
    (F : Finset ι) (s t : ι → V) (x : ι → ℝ) (a b : V) :
    fractionalEdgeLoad (isTree_enlargedTree hT F s t) Finset.univ (copySrc F) (copyDst F)
      (copyAssign x) s(.inl a, .inl b) =
      4 * fractionalEdgeLoad hT F s t x s(a, b) := by
  rw [fractionalEdgeLoad_def, Fintype.sum_prod_type, fractionalEdgeLoad_def,
    ← Finset.sum_attach F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hcongr : ∀ i : Fin 4,
      (@ite ℝ (usesEdge (isTree_enlargedTree hT F s t) (copySrc F) (copyDst F) (f, i)
          s(.inl a, .inl b)) (Classical.propDecidable _) (copyAssign x (f, i)) 0) =
      (@ite ℝ (usesEdge hT s t f.1 s(a, b)) (Classical.propDecidable _) (x f.1) 0) := by
    intro i
    have hiff := usesEdge_enlargedTree_inl_iff hT F s t (f, i) a b
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (hiff.mp h1)).elim
    · exact (h1 (hiff.mpr h2)).elim
    · rfl
  simp only [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]

private theorem fractionalEdgeLoad_fourCopy_private_false {T : SimpleGraph V} (hT : T.IsTree)
    (F : Finset ι) (s t : ι → V) (x : ι → ℝ) (g : F) :
    fractionalEdgeLoad (isTree_enlargedTree hT F s t) Finset.univ (copySrc F) (copyDst F)
      (copyAssign x) s(.inr (g, false), .inl (s g.1)) = 4 * x g.1 := by
  rw [fractionalEdgeLoad_def, Fintype.sum_prod_type, Finset.sum_eq_single g]
  · have htrue : ∀ i : Fin 4,
        (@ite ℝ (usesEdge (isTree_enlargedTree hT F s t) (copySrc F) (copyDst F) (g, i)
            s(.inr (g, false), .inl (s g.1)))
          (Classical.propDecidable _) (copyAssign x (g, i)) 0) = x g.1 := by
      intro i
      have _ := (usesEdge_enlargedTree_private_false_iff hT F s t (g, i) g).mpr rfl
      split_ifs
      rfl
    simp only [htrue, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
  · intro f _ hf_ne
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have _ : ¬usesEdge (isTree_enlargedTree hT F s t) (copySrc F) (copyDst F) (f, i)
        s(.inr (g, false), .inl (s g.1)) := fun hm ↦
      hf_ne ((usesEdge_enlargedTree_private_false_iff hT F s t (f, i) g).mp hm)
    split_ifs
    rfl
  · exact fun h ↦ (h (Finset.mem_univ g)).elim

private theorem fractionalEdgeLoad_fourCopy_private_true {T : SimpleGraph V} (hT : T.IsTree)
    (F : Finset ι) (s t : ι → V) (x : ι → ℝ) (g : F) :
    fractionalEdgeLoad (isTree_enlargedTree hT F s t) Finset.univ (copySrc F) (copyDst F)
      (copyAssign x) s(.inl (t g.1), .inr (g, true)) = 4 * x g.1 := by
  rw [fractionalEdgeLoad_def, Fintype.sum_prod_type, Finset.sum_eq_single g]
  · have htrue : ∀ i : Fin 4,
        (@ite ℝ (usesEdge (isTree_enlargedTree hT F s t) (copySrc F) (copyDst F) (g, i)
            s(.inl (t g.1), .inr (g, true)))
          (Classical.propDecidable _) (copyAssign x (g, i)) 0) = x g.1 := by
      intro i
      have _ := (usesEdge_enlargedTree_private_true_iff hT F s t (g, i) g).mpr rfl
      split_ifs
      rfl
    simp only [htrue, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
  · intro f _ hf_ne
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have _ : ¬usesEdge (isTree_enlargedTree hT F s t) (copySrc F) (copyDst F) (f, i)
        s(.inl (t g.1), .inr (g, true)) := fun hm ↦
      hf_ne ((usesEdge_enlargedTree_private_true_iff hT F s t (f, i) g).mp hm)
    split_ifs
    rfl
  · exact fun h ↦ (h (Finset.mem_univ g)).elim

private theorem isLPFeasible_fourCopy {T : SimpleGraph V} (hT : T.IsTree) {u : Sym2 V → ℕ}
    {F : Finset ι} {s t : ι → V} {x : ι → ℝ} (hx : IsLPFeasible T hT u F s t x) :
    IsLPFeasible (enlargedTree T F s t) (isTree_enlargedTree hT F s t)
      (fun e ↦ 4 * enlargedCap u e) Finset.univ (copySrc F) (copyDst F) (copyAssign x) := by
  rw [isLPFeasible_iff (T := T) (hT := hT)] at hx
  rw [isLPFeasible_iff (T := enlargedTree T F s t) (hT := isTree_enlargedTree hT F s t)]
  refine ⟨fun e he ↦ ?_, fun p _ ↦ hx.2 p.1.1 p.1.2⟩
  rcases mem_edgeSet_enlargedTree_iff.mp he with ⟨a, b, hab, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩
  · rw [fractionalEdgeLoad_fourCopy_inl hT, enlargedCap_inl_inl, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (hx.1 s(a, b) hab) (by norm_num)
  · rw [fractionalEdgeLoad_fourCopy_private_false hT, enlargedCap_inr_left]
    push_cast
    linarith [(hx.2 g.1 g.2).2]
  · rw [fractionalEdgeLoad_fourCopy_private_true hT, enlargedCap_inr_right]
    push_cast
    linarith [(hx.2 g.1 g.2).2]

private theorem lpObjective_fourCopy (F : Finset ι) (w x : ι → ℝ) :
    lpObjective (Finset.univ : Finset (F × Fin 4)) (copyWeight w) (copyAssign x) =
      4 * lpObjective F w x := by
  rw [lpObjective_apply (Finset.univ : Finset (F × Fin 4)), lpObjective_apply F,
    Fintype.sum_prod_type, ← Finset.sum_attach F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp [nsmul_eq_mul]

/-- Quantitative step-bounded four-copy Könemann–Parekh–Pritchard rounding on
`enlargedTree T F s t`, terminating in at most `6 * F.card + T.edgeFinset.card` monotone
request/edge elimination steps and producing a leaf-to-leaf path selection `J` of total weight
at least `4 * lpObjective F w x` with edge load at most `4 * enlargedCap u e + 2`. -/
theorem exists_kpp_fourCopy_selection_steps [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (u : Sym2 V → ℕ) (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e)
    (F : Finset ι) (s t : ι → V) (w : ι → ℝ) (hw : ∀ f ∈ F, 0 ≤ w f)
    (x : ι → ℝ) (hx : IsLPFeasible T hT u F s t x) :
    ∃ (m : ℕ) (FSeq : ℕ → Finset (F × Fin 4)) (ESeq : ℕ → Finset (Sym2 (V ⊕ (F × Bool))))
      (J : Finset (F × Fin 4)),
      m ≤ 6 * F.card + T.edgeFinset.card ∧
      FSeq 0 = Finset.univ ∧ ESeq 0 = (enlargedTree T F s t).edgeFinset ∧ FSeq m = ∅ ∧
      (∀ i < m, FSeq (i + 1) ⊆ FSeq i ∧ ESeq (i + 1) ⊆ ESeq i ∧
        (FSeq (i + 1)).card + (ESeq (i + 1)).card < (FSeq i).card + (ESeq i).card) ∧
      IsLeafPathSystem (enlargedTree T F s t) J (copySrc F) (copyDst F) ∧
      4 * lpObjective F w x ≤ requestWeight (copyWeight w) J ∧
      ∀ e ∈ (enlargedTree T F s t).edgeSet,
        edgeLoad (isTree_enlargedTree hT F s t) (copySrc F) (copyDst F) J e ≤
          4 * enlargedCap u e + 2 := by
  set hTe := isTree_enlargedTree hT F s t
  obtain ⟨m, FSeq, ESeq, J, hm, hF0, hE0, hFm, hstep, _, hobjJ, hloadJ⟩ :=
    exists_kpp_rounding_steps (enlargedTree T F s t) hTe (fun e ↦ 4 * enlargedCap u e)
      (fun e he ↦ by have := one_le_enlargedCap hu he; omega)
      Finset.univ (copySrc F) (copyDst F) (fun _ _ ↦ by simp)
      (copyWeight w) (fun p _ ↦ hw p.1.1 p.1.2)
      (copyAssign x) (isLPFeasible_fourCopy hT hx)
  have hm_bound : m ≤ 6 * F.card + T.edgeFinset.card := by
    rw [Finset.card_univ, card_fourCopy F, card_edges_enlargedTree hT F s t] at hm
    omega
  exact ⟨m, FSeq, ESeq, J, hm_bound, hF0, hE0, hFm, hstep,
    isLeafPathSystem_fourCopy T F s t J, lpObjective_fourCopy F w x ▸ hobjJ, hloadJ⟩

/-- Applying `thm_kpp` to the four-copy instance `F × Fin 4` on `enlargedTree T F s t` with
scaled capacities `4 * enlargedCap u` produces a leaf-to-leaf path selection `J` of total weight
at least `4 * lpObjective F w x` and edge load at most `4 * enlargedCap u e + 2`. -/
theorem exists_kpp_fourCopy_selection [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (u : Sym2 V → ℕ) (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e)
    (F : Finset ι) (s t : ι → V) (w : ι → ℝ) (hw : ∀ f ∈ F, 0 ≤ w f)
    (x : ι → ℝ) (hx : IsLPFeasible T hT u F s t x) :
    ∃ J : Finset (F × Fin 4),
      IsLeafPathSystem (enlargedTree T F s t) J (copySrc F) (copyDst F) ∧
      4 * lpObjective F w x ≤ requestWeight (copyWeight w) J ∧
      ∀ e ∈ (enlargedTree T F s t).edgeSet,
        edgeLoad (isTree_enlargedTree hT F s t) (copySrc F) (copyDst F) J e ≤
          4 * enlargedCap u e + 2 := by
  obtain ⟨_, _, _, J, _, _, _, _, _, hleaf, hobjJ, hloadJ⟩ :=
    exists_kpp_fourCopy_selection_steps T hT u hu F s t w hw x hx
  exact ⟨J, hleaf, hobjJ, hloadJ⟩

/-- Given any valid `Fin k`-coloring (`1 ≤ k`) of a selected four-copy subset `J` on
`enlargedTree T F s t` with unscaled capacities `enlargedCap u`, the heaviest color class
projects injectively onto a capacity-feasible subset `S ⊆ F` of weight at least
`(1 / k) * requestWeight (copyWeight w) J`. -/
theorem exists_feasibleSubset_of_validPathColoring_fourCopy (T : SimpleGraph V) (hT : T.IsTree)
    (u : Sym2 V → ℕ) (F : Finset ι) (s t : ι → V) (w : ι → ℝ)
    (J : Finset (F × Fin 4)) {k : ℕ} (hk : 1 ≤ k) (col : F × Fin 4 → Fin k)
    (hvalid : IsValidPathColoring (enlargedTree T F s t) (isTree_enlargedTree hT F s t)
      (enlargedCap u) J (copySrc F) (copyDst F) col) :
    ∃ S ⊆ F, IsFeasibleSubset T hT u s t S ∧
      (1 / (k : ℝ)) * requestWeight (copyWeight w) J ≤ requestWeight w S := by
  classical
  set hTe := isTree_enlargedTree hT F s t
  rw [isValidPathColoring_iff] at hvalid
  let Jc : Fin k → Finset (F × Fin 4) := fun c ↦ J.filter fun p ↦ col p = c
  let Sc : Fin k → Finset ι := fun c ↦ (Jc c).image fun p ↦ p.1.1
  have hSc_sub : ∀ c : Fin k, Sc c ⊆ F := by
    intro c f hf
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hf
    exact p.1.2
  have hinj_c : ∀ c : Fin k, Set.InjOn (fun p : F × Fin 4 ↦ p.1.1) (Jc c : Set (F × Fin 4)) := by
    intro c p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hp₁J, hc₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)
    obtain ⟨hp₂J, hc₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)
    have hp_fst : p₁.1 = p₂.1 := Subtype.ext heq
    let g := p₁.1
    let eg := s(Sum.inr (g, false), Sum.inl (s g.1))
    have heg_mem : eg ∈ (enlargedTree T F s t).edgeSet :=
      (enlargedTree T F s t).mem_edgeSet.mpr
        ((enlargedTree_adj_inr_false_inl T F s t g (s g.1)).mpr rfl)
    have hle1 : {p : F × Fin 4 | p ∈ J ∧ col p = c ∧
        usesEdge hTe (copySrc F) (copyDst F) p eg}.ncard ≤ 1 := by
      simpa [eg] using hvalid c eg heg_mem
    let M_fin := J.filter fun p ↦ col p = c ∧ usesEdge hTe (copySrc F) (copyDst F) p eg
    have hM_eq : {p : F × Fin 4 | p ∈ J ∧ col p = c ∧
        usesEdge hTe (copySrc F) (copyDst F) p eg} = (M_fin : Set (F × Fin 4)) := by
      ext p
      simp [M_fin]
    rw [hM_eq, Set.ncard_coe_finset] at hle1
    have hp₁M : p₁ ∈ M_fin := Finset.mem_filter.mpr
      ⟨hp₁J, hc₁, (usesEdge_enlargedTree_private_false_iff hT F s t p₁ g).mpr rfl⟩
    have hp₂M : p₂ ∈ M_fin := Finset.mem_filter.mpr
      ⟨hp₂J, hc₂, (usesEdge_enlargedTree_private_false_iff hT F s t p₂ g).mpr hp_fst.symm⟩
    by_contra hp_ne
    have hpair_le : ({p₁, p₂} : Finset (F × Fin 4)).card ≤ M_fin.card :=
      Finset.card_le_card fun q hq ↦ by
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hp₁M
        · rw [Finset.mem_singleton.mp hq]
          exact hp₂M
    rw [Finset.card_pair hp_ne] at hpair_le
    omega
  have hw_eq : ∀ c : Fin k, requestWeight w (Sc c) = requestWeight (copyWeight w) (Jc c) := by
    intro c
    rw [requestWeight_apply, requestWeight_apply, Finset.sum_image (hinj_c c)]
    rfl
  have hSc_feas : ∀ c : Fin k, IsFeasibleSubset T hT u s t (Sc c) := by
    intro c
    rw [isFeasibleSubset_iff]
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab_en : s(Sum.inl a, Sum.inl b) ∈ (enlargedTree T F s t).edgeSet := by
        rw [mem_edgeSet, enlargedTree_adj_inl_inl]
        exact T.mem_edgeSet.mp he
      let B := (Jc c).filter fun p ↦
        usesEdge hTe (copySrc F) (copyDst F) p s(.inl a, .inl b)
      have hB_card : B.card ≤ u s(a, b) := by
        have hB_eq : {p : F × Fin 4 | p ∈ J ∧ col p = c ∧
            usesEdge hTe (copySrc F) (copyDst F) p s(.inl a, .inl b)} =
            (B : Set (F × Fin 4)) := by
          ext p
          simp [B, Jc, and_assoc]
        have hv := hvalid c s(.inl a, .inl b) hab_en
        rwa [hB_eq, Set.ncard_coe_finset, enlargedCap_inl_inl] at hv
      rw [edgeLoad_eq_card_filter]
      have hsub_img : ((Sc c).filter fun f ↦ s(a, b) ∈ (hT.uniquePath (s f) (t f)).edges) ⊆
          B.image fun p ↦ p.1.1 := by
        intro f hf
        obtain ⟨hf_Sc, hf_edge⟩ := Finset.mem_filter.mp hf
        obtain ⟨p, hp_Jc, rfl⟩ := Finset.mem_image.mp hf_Sc
        refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp_Jc, ?_⟩, rfl⟩
        exact (usesEdge_enlargedTree_inl_iff hT F s t p a b).mpr (usesEdge_iff.mpr hf_edge)
      exact (Finset.card_le_card hsub_img).trans (Finset.card_image_le.trans hB_card)
  have hsum_c : (∑ c : Fin k, requestWeight w (Sc c)) = requestWeight (copyWeight w) J := by
    simp only [hw_eq, requestWeight_apply, Jc]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext p
      simp
    · intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
      rw [← (Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
  have hfin_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  obtain ⟨c_max, _, hc_max⟩ :=
    (Finset.univ : Finset (Fin k)).exists_max_image (fun c ↦ requestWeight w (Sc c)) hfin_ne
  refine ⟨Sc c_max, hSc_sub c_max, hSc_feas c_max, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk_pos, ← hsum_c]
  calc
    (∑ c : Fin k, requestWeight w (Sc c)) ≤ ∑ _c : Fin k, requestWeight w (Sc c_max) :=
      Finset.sum_le_sum fun c _ ↦ hc_max c (Finset.mem_univ c)
    _ = requestWeight w (Sc c_max) * (k : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **Four-copy private-leaf reduction**: if every leaf-to-leaf path system `J` on
`enlargedTree T F s t` with edge load at most `4 * enlargedCap u e + 2` admits a capacity-valid
`Fin k`-coloring (`1 ≤ k`), then every LP-feasible fractional solution `x` on `T` rounds to a
capacity-feasible subset `S ⊆ F` of weight at least `(4 / k) * lpObjective F w x`. -/
theorem exists_feasibleSubset_of_leafPathColoring [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (u : Sym2 V → ℕ) (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e)
    (F : Finset ι) (s t : ι → V)
    (w : ι → ℝ) (hw : ∀ f ∈ F, 0 ≤ w f)
    (x : ι → ℝ) (hx : IsLPFeasible T hT u F s t x)
    {k : ℕ} (hk : 1 ≤ k)
    (hcol : ∀ J : Finset (F × Fin 4),
      IsLeafPathSystem (enlargedTree T F s t) J (copySrc F) (copyDst F) →
      (∀ e ∈ (enlargedTree T F s t).edgeSet,
        edgeLoad (isTree_enlargedTree hT F s t) (copySrc F) (copyDst F) J e ≤
          4 * enlargedCap u e + 2) →
      ∃ col : F × Fin 4 → Fin k,
        IsValidPathColoring (enlargedTree T F s t) (isTree_enlargedTree hT F s t)
          (enlargedCap u) J (copySrc F) (copyDst F) col) :
    ∃ S ⊆ F, IsFeasibleSubset T hT u s t S ∧
      (4 / (k : ℝ)) * lpObjective F w x ≤ requestWeight w S := by
  obtain ⟨J, hleaf, hobj4, hload4⟩ :=
    exists_kpp_fourCopy_selection T hT u hu F s t w hw x hx
  obtain ⟨col, hvalid⟩ := hcol J hleaf hload4
  obtain ⟨S, hSF, hS_feas, hwS⟩ :=
    exists_feasibleSubset_of_validPathColoring_fourCopy T hT u F s t w J hk col hvalid
  refine ⟨S, hSF, hS_feas, ?_⟩
  have hk_nonneg : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  calc
    (4 / (k : ℝ)) * lpObjective F w x = (1 / (k : ℝ)) * (4 * lpObjective F w x) := by ring
    _ ≤ (1 / (k : ℝ)) * requestWeight (copyWeight w) J :=
      mul_le_mul_of_nonneg_left hobj4 hk_nonneg
    _ ≤ requestWeight w S := hwS

/-- Rational-input specialization of `exists_feasibleSubset_of_leafPathColoring` for rationally
encoded weights `w : ι → ℚ` and fractional LP assignments `x : ι → ℚ`. -/
theorem exists_feasibleSubset_of_leafPathColoring_rat [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (u : Sym2 V → ℕ) (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e)
    (F : Finset ι) (s t : ι → V)
    (w : ι → ℚ) (hw : ∀ f ∈ F, 0 ≤ w f)
    (x : ι → ℚ)
    (hx_load : ∀ e ∈ T.edgeSet,
      (∑ f ∈ F, @ite ℚ (usesEdge hT s t f e) (Classical.propDecidable _) (x f) 0) ≤ u e)
    (hx_box : ∀ f ∈ F, 0 ≤ x f ∧ x f ≤ 1)
    {k : ℕ} (hk : 1 ≤ k)
    (hcol : ∀ J : Finset (F × Fin 4),
      IsLeafPathSystem (enlargedTree T F s t) J (copySrc F) (copyDst F) →
      (∀ e ∈ (enlargedTree T F s t).edgeSet,
        edgeLoad (isTree_enlargedTree hT F s t) (copySrc F) (copyDst F) J e ≤
          4 * enlargedCap u e + 2) →
      ∃ col : F × Fin 4 → Fin k,
        IsValidPathColoring (enlargedTree T F s t) (isTree_enlargedTree hT F s t)
          (enlargedCap u) J (copySrc F) (copyDst F) col) :
    ∃ S ⊆ F, IsFeasibleSubset T hT u s t S ∧
      (4 / (k : ℚ)) * (∑ f ∈ F, w f * x f) ≤ ∑ f ∈ S, w f := by
  have hxR : IsLPFeasible T hT u F s t (fun f ↦ (x f : ℝ)) := by
    rw [isLPFeasible_iff]
    refine ⟨fun e he ↦ ?_, fun f hf ↦ ?_⟩
    · rw [fractionalEdgeLoad_def]
      have hcast : (∑ f ∈ F, @ite ℝ (usesEdge hT s t f e) (Classical.propDecidable _)
          (x f : ℝ) 0) =
          ((∑ f ∈ F, @ite ℚ (usesEdge hT s t f e) (Classical.propDecidable _)
            (x f) 0 : ℚ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        split_ifs <;> simp
      rw [hcast]
      exact_mod_cast hx_load e he
    · exact ⟨by exact_mod_cast (hx_box f hf).1, by exact_mod_cast (hx_box f hf).2⟩
  obtain ⟨S, hSF, hS_feas, hwS⟩ :=
    exists_feasibleSubset_of_leafPathColoring T hT u hu F s t
      (fun f ↦ (w f : ℝ)) (fun f hf ↦ by exact_mod_cast hw f hf)
      (fun f ↦ (x f : ℝ)) hxR hk hcol
  refine ⟨S, hSF, hS_feas, ?_⟩
  rw [lpObjective_apply, requestWeight_apply] at hwS
  have hq : ((4 / (k : ℚ) * ∑ f ∈ F, w f * x f : ℚ) : ℝ) ≤ ((∑ f ∈ S, w f : ℚ) : ℝ) := by
    push_cast
    exact hwS
  exact Rat.cast_le.mp hq

end FourCopyReduction

end Papers.arxiv_2609_07949
