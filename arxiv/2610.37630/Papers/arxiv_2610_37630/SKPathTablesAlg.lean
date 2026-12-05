module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Approximate Counting for Mixed
   $p$-Spin Glasses in Weak External Fields via Cluster Expansion", arXiv:2610.37630,
   https://arxiv.org/abs/2610.37630v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37630.SKColorCoding
public import Papers.arxiv_2610_37630.RealComp

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step-Counted Dynamic Programming Computation of SK Path and Closing Tables

Formalization under standard Lean axioms of the step-counted `RealAlg` dynamic programming
algorithms for the augmented pair-weight array $\omega_{uv}$, the walk tables $P_a(S, j)$ and
$P_r^\circ(S, j)$ computed in increasing order of $|S|$, and the piece-closing tables
$p_{aa'}(S)$, $q_a(S)$, and $\zeta(S)$ in Section 4.3 (`\label{subsec:sk-colorful}`, L1020–1052,
L1185–1186) and Algorithm 2 (`\label{alg:sk-sum}`, L1230, L1235–1237) of Qiang Wu, *"Approximate
Counting for Mixed $p$-Spin Glasses in Weak External Fields via Cluster Expansion"*
(`arXiv:2610.37630v1`).

## Main declarations

- `Papers.arxiv_2610_37630.augPairWeightAlg`, `Papers.arxiv_2610_37630.augPairTableCostConst`,
  `Papers.arxiv_2610_37630.buildAugPairTableAlg`,
  `Papers.arxiv_2610_37630.get_buildAugPairTableAlg_eval`,
  `Papers.arxiv_2610_37630.buildAugPairTableAlg_ops_le`.
- `Papers.arxiv_2610_37630.buildSKPathTableAlg`,
  `Papers.arxiv_2610_37630.get_buildSKPathTableAlg_eval`,
  `Papers.arxiv_2610_37630.buildSKPathTableAlg_ops_le`,
  `Papers.arxiv_2610_37630.skPathTableAlg`, `Papers.arxiv_2610_37630.get_skPathTableAlg_eval`,
  `Papers.arxiv_2610_37630.skPathTableAlg_ops_le`,
  `Papers.arxiv_2610_37630.buildSKCyclePathTableAlg`,
  `Papers.arxiv_2610_37630.get_buildSKCyclePathTableAlg_eval`,
  `Papers.arxiv_2610_37630.buildSKCyclePathTableAlg_ops_le`,
  `Papers.arxiv_2610_37630.skCyclePathTableAlg`,
  `Papers.arxiv_2610_37630.get_skCyclePathTableAlg_eval`,
  `Papers.arxiv_2610_37630.skCyclePathTableAlg_ops_le`.
- `Papers.arxiv_2610_37630.SKClosedTables`, `Papers.arxiv_2610_37630.skClosedTablesCostConst`,
  `Papers.arxiv_2610_37630.skClosedTablesAlg`,
  `Papers.arxiv_2610_37630.skClosedTablesAlg_pair_eval`,
  `Papers.arxiv_2610_37630.skClosedTablesAlg_path_eval`,
  `Papers.arxiv_2610_37630.skClosedTablesAlg_return_eval`,
  `Papers.arxiv_2610_37630.skClosedTablesAlg_cycle_eval`,
  `Papers.arxiv_2610_37630.skClosedTablesAlg_ops_le`.

## Source correspondence

- `main.tex` (`arXiv:2610.37630v1`), Section 4.3
  (`\label{subsec:sk-colorful}`, `\eqref{eq:sk-path-recurrence}`, `\eqref{eq:sk-cycle-recurrence}`,
  `\eqref{eq:sk-path-close}`–`\eqref{eq:sk-cycle-close}`, L1020–1052, L1185–1186) and Section 4.4
  (`\label{alg:sk-sum}`, L1230, L1235–1237).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset
open scoped BigOperators

section AugPairTable

private lemma buildTable_ops_le_of_bound {ι κ : Type*} [Fintype κ] (f : κ → RealAlg ι ℝ)
    (B : ℕ) (env : ι → ℝ) (hB : ∀ k : κ, (f k).ops env ≤ B) :
    (buildTable f).ops env ≤ 1 + Fintype.card κ * (B + 1) := by
  have hbt := ops_buildTable_le f env
  have hsum : ∑ k : κ, (f k).ops env ≤ Fintype.card κ * B :=
    (Finset.sum_le_sum fun k _ ↦ hB k).trans (by simp)
  linarith

private lemma sumFinsetAlg_univ_ops_le {ι α : Type*} [Fintype α] (f : α → RealAlg ι ℝ)
    (B : ℕ) (env : ι → ℝ) (hB : ∀ x : α, (f x).ops env ≤ B) :
    (sumFinsetAlg (Finset.univ : Finset α) f).ops env ≤ 1 + Fintype.card α * (B + 2) := by
  have hs := sumFinsetAlg_ops_le (Finset.univ : Finset α) f env
  have hsum : ∑ x : α, (f x).ops env ≤ Fintype.card α * B :=
    (Finset.sum_le_sum fun x _ ↦ hB x).trans (by simp)
  rw [Finset.card_univ] at hs; linarith

/-- Direct computation of a single augmented pair weight $\omega_{uv}$ on $\mathrm{Fin}\,(N + 1)$,
evaluating $\tanh h$ on auxiliary edges $\{0, i\}$, reading $\omega_e$ on original pair edges, and
returning $0$ on the diagonal. -/
noncomputable def augPairWeightAlg {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (u v : Fin (N + 1)) : RealAlg (Unit ⊕ Interaction M N) ℝ :=
  if huv : u = v then RealAlg.zero
  else if h0 : (0 : Fin (N + 1)) ∈ (mkAugEdge huv).1 then tanhAlg (RealAlg.readInput (Sum.inl ()))
  else RealAlg.readInput (Sum.inr (unembedOrigEdge hM (mkAugEdge huv) h0))

/-- `augPairWeightAlg` evaluates to `augPairWeight hM h ω u v`. -/
@[simp] theorem augPairWeightAlg_eval {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (u v : Fin (N + 1)) (h : ℝ) (ω : Interaction M N → ℝ) :
    (augPairWeightAlg hM N u v).eval (Sum.elim (fun _ ↦ h) ω) = augPairWeight hM h ω u v := by
  unfold augPairWeightAlg; rw [augPairWeight_def]; split_ifs with huv h0
  · simp
  · rw [augEdgeWeight_def]; simp [h0]
  · rw [augEdgeWeight_def]; simp [h0]

/-- Evaluating a single pair weight via `augPairWeightAlg` uses at most `2` operations. -/
theorem augPairWeightAlg_ops_le {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (u v : Fin (N + 1)) (env : Unit ⊕ Interaction M N → ℝ) :
    (augPairWeightAlg hM N u v).ops env ≤ 2 := by
  unfold augPairWeightAlg; split_ifs <;> simp

private noncomputable def augPairCellAlg {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (hhReg : MemoVal) (p : Fin (N + 1) × Fin (N + 1)) : RealAlg (Unit ⊕ Interaction M N) ℝ :=
  if huv : p.1 = p.2 then RealAlg.zero
  else if h0 : (0 : Fin (N + 1)) ∈ (mkAugEdge huv).1 then readVal hhReg
  else RealAlg.readInput (Sum.inr (unembedOrigEdge hM (mkAugEdge huv) h0))

private lemma augPairCellAlg_eval {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ) (hhReg : MemoVal)
    (h : ℝ) (ω : Interaction M N → ℝ) (hh : hhReg.val = Real.tanh h)
    (p : Fin (N + 1) × Fin (N + 1)) :
    (augPairCellAlg hM N hhReg p).eval (Sum.elim (fun _ ↦ h) ω) = augPairWeight hM h ω p.1 p.2 := by
  unfold augPairCellAlg; rw [augPairWeight_def]; split_ifs with huv h0
  · simp
  · rw [augEdgeWeight_def]; simp [h0, hh]
  · rw [augEdgeWeight_def]; simp [h0]

/-- Operation-count constant for tabulating the $(N + 1) \times (N + 1)$ augmented pair weights. -/
def augPairTableCostConst : ℝ := 6

/-- Definitional unfolding of `augPairTableCostConst`. -/
lemma augPairTableCostConst_def : augPairTableCostConst = 6 := by unfold augPairTableCostConst; rfl

/-- Positivity of `augPairTableCostConst`. -/
lemma augPairTableCostConst_pos : 0 < augPairTableCostConst := by
  rw [augPairTableCostConst_def]; positivity

/-- Precompute $\hat h = \tanh h$ once and tabulate all augmented pair weights $\omega_{uv}$ on
$\mathrm{Fin}\,(N + 1) \times \mathrm{Fin}\,(N + 1)$ into a `MemoTable`. -/
noncomputable def buildAugPairTableAlg {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ) :
    RealAlg (Unit ⊕ Interaction M N) (MemoTable (Fin (N + 1) × Fin (N + 1))) :=
  (memoVal (tanhAlg (RealAlg.readInput (Sum.inl ())))).seqBind fun hhReg ↦
    buildTable (augPairCellAlg hM N hhReg)

/-- Every entry `(u, v)` of `buildAugPairTableAlg hM N` equals `augPairWeight hM h ω u v`. -/
@[simp] theorem get_buildAugPairTableAlg_eval {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (h : ℝ) (ω : Interaction M N → ℝ) (u v : Fin (N + 1)) :
    (((buildAugPairTableAlg hM N).eval (Sum.elim (fun _ ↦ h) ω)).get (u, v)) =
      augPairWeight hM h ω u v := by
  unfold buildAugPairTableAlg; rw [RealAlg.seqBind_eval, get_buildTable_eval]
  exact augPairCellAlg_eval hM N _ h ω (by simp) (u, v)

private lemma buildAugPairTableAlg_ops_nat_le {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (env : Unit ⊕ Interaction M N → ℝ) :
    (buildAugPairTableAlg hM N).ops env ≤ 6 * (N + 1) ^ 2 := by
  unfold buildAugPairTableAlg; rw [RealAlg.seqBind_ops]
  simp only [memoVal_ops, tanhAlg_ops, RealAlg.readInput_ops]
  have hbt := buildTable_ops_le_of_bound
    (augPairCellAlg hM N ((memoVal (tanhAlg (RealAlg.readInput (Sum.inl ())))).eval env)) 1 env
    fun p ↦ by unfold augPairCellAlg; split_ifs <;> simp
  have hcard : Fintype.card (Fin (N + 1) × Fin (N + 1)) = (N + 1) ^ 2 := by simp [sq]
  have h1 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow 2 (N + 1) (Nat.succ_pos N)
  rw [hcard] at hbt; linarith

/-- Tabulating the augmented pair-weight array uses at most
`augPairTableCostConst * (N + 1) ^ 2` operations. -/
theorem buildAugPairTableAlg_ops_le {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (h : ℝ) (ω : Interaction M N → ℝ) :
    ((buildAugPairTableAlg hM N).ops (Sum.elim (fun _ ↦ h) ω) : ℝ) ≤
      augPairTableCostConst * ((N : ℝ) + 1) ^ 2 := by
  rw [augPairTableCostConst_def]
  exact_mod_cast buildAugPairTableAlg_ops_nat_le hM N (Sum.elim (fun _ ↦ h) ω)

end AugPairTable

section WalkDPTables

private lemma choose_two_mul_le_four_pow (L k : ℕ) : Nat.choose (2 * L) k ≤ 4 ^ L := by
  calc Nat.choose (2 * L) k = ((Finset.univ : Finset (Fin (2 * L))).powersetCard k).card := by simp
    _ ≤ ((Finset.univ : Finset (Fin (2 * L))).powerset).card :=
        Finset.card_le_card fun _ hS ↦ Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1
    _ = 4 ^ L := by simp [pow_mul]

private lemma card_finset_fin_two_mul (L : ℕ) : Fintype.card (Finset (Fin (2 * L))) = 4 ^ L := by
  simp [pow_mul]

private noncomputable def writeListTable {ι κ : Type*} [DecidableEq κ]
    (keys : List κ) (T : MemoTable κ) (f : κ → RealAlg ι ℝ) : RealAlg ι (MemoTable κ) :=
  match keys with
  | [] => RealAlg.ret T
  | k :: ks =>
    (RealAlg.tick 1).andThen ((writeTable T k (f k)).seqBind fun T' ↦ writeListTable ks T' f)

private lemma get_writeListTable_eval {ι κ : Type*} [DecidableEq κ]
    (keys : List κ) (T : MemoTable κ) (f : κ → RealAlg ι ℝ) (env : ι → ℝ) (k' : κ) :
    ((writeListTable keys T f).eval env).get k' =
      if k' ∈ keys then (f k').eval env else T.get k' := by
  induction keys generalizing T with
  | nil => simp [writeListTable]
  | cons k ks ih =>
    simp only [writeListTable, RealAlg.andThen_eval, RealAlg.seqBind_eval, ih,
      get_writeTable_eval, List.mem_cons]
    by_cases hks : k' ∈ ks <;> by_cases hk : k' = k <;> simp [hks, hk]

private lemma writeListTable_ops_le {ι κ : Type*} [DecidableEq κ]
    (keys : List κ) (T : MemoTable κ) (f : κ → RealAlg ι ℝ) (B : ℕ) (env : ι → ℝ)
    (hB : ∀ k ∈ keys, (f k).ops env ≤ B) :
    (writeListTable keys T f).ops env ≤ keys.length * (B + 2) := by
  induction keys generalizing T with
  | nil => simp [writeListTable]
  | cons k ks ih =>
    simp only [writeListTable, RealAlg.andThen_ops, RealAlg.tick_ops, RealAlg.seqBind_ops,
      writeTable_ops, List.length_cons]
    have hk := hB k (List.mem_cons_self ..)
    have hks := ih ((writeTable T k (f k)).eval env) fun x hx ↦ hB x (List.mem_cons_of_mem k hx)
    nlinarith

private noncomputable def layerPairKeys {α β γ : Type*} [Fintype α] [Fintype β] (S : γ) :
    List (α × γ × β) := (Finset.univ : Finset (α × β)).toList.map fun p ↦ (p.1, S, p.2)

private lemma mem_layerPairKeys_iff {α β γ : Type*} [Fintype α] [Fintype β]
    (S S₀ : γ) (x : α) (y : β) : (x, S₀, y) ∈ layerPairKeys (α := α) (β := β) S ↔ S₀ = S := by
  simp only [layerPairKeys, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  exact ⟨fun ⟨_, _, hS, _⟩ ↦ hS.symm, fun hS ↦ ⟨(x, y), rfl, hS.symm, rfl⟩⟩

private lemma length_layerPairKeys {α β γ : Type*} [Fintype α] [Fintype β] (S : γ) :
    (layerPairKeys (α := α) (β := β) S).length = Fintype.card α * Fintype.card β := by
  simp [layerPairKeys]

private noncomputable def writeSubsetsLayer {ι α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (L : ℕ) (sets : List (Finset (Fin (2 * L))))
    (T_prev T_cur : MemoTable (α × Finset (Fin (2 * L)) × β))
    (cell : MemoTable (α × Finset (Fin (2 * L)) × β) →
      α → Finset (Fin (2 * L)) → β → RealAlg ι ℝ) :
    RealAlg ι (MemoTable (α × Finset (Fin (2 * L)) × β)) :=
  match sets with
  | [] => RealAlg.ret T_cur
  | S :: rest =>
    (RealAlg.tick 1).andThen <|
      (writeListTable (layerPairKeys S) T_cur
        (fun k ↦ cell T_prev k.1 k.2.1 k.2.2)).seqBind fun T_next ↦
        writeSubsetsLayer L rest T_prev T_next cell

private lemma get_writeSubsetsLayer_eval {ι α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (L : ℕ) (sets : List (Finset (Fin (2 * L))))
    (T_prev T_cur : MemoTable (α × Finset (Fin (2 * L)) × β))
    (cell : MemoTable (α × Finset (Fin (2 * L)) × β) →
      α → Finset (Fin (2 * L)) → β → RealAlg ι ℝ)
    (env : ι → ℝ) (x : α) (S₀ : Finset (Fin (2 * L))) (y : β) :
    ((writeSubsetsLayer L sets T_prev T_cur cell).eval env).get (x, S₀, y) =
      if S₀ ∈ sets then (cell T_prev x S₀ y).eval env else T_cur.get (x, S₀, y) := by
  induction sets generalizing T_cur with
  | nil => simp [writeSubsetsLayer]
  | cons S rest ih =>
    simp only [writeSubsetsLayer, RealAlg.andThen_eval, RealAlg.seqBind_eval, ih,
      get_writeListTable_eval, mem_layerPairKeys_iff, List.mem_cons]
    by_cases hr : S₀ ∈ rest <;> by_cases hS : S₀ = S <;> simp [hr, hS]

private lemma writeSubsetsLayer_ops_le {ι α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (L : ℕ) (sets : List (Finset (Fin (2 * L))))
    (T_prev T_cur : MemoTable (α × Finset (Fin (2 * L)) × β))
    (cell : MemoTable (α × Finset (Fin (2 * L)) × β) →
      α → Finset (Fin (2 * L)) → β → RealAlg ι ℝ)
    (B : ℕ) (env : ι → ℝ) (hB : ∀ x S y, (cell T_prev x S y).ops env ≤ B) :
    (writeSubsetsLayer L sets T_prev T_cur cell).ops env ≤
      sets.length * (Fintype.card α * Fintype.card β * (B + 2) + 1) := by
  induction sets generalizing T_cur with
  | nil => simp [writeSubsetsLayer]
  | cons S rest ih =>
    simp only [writeSubsetsLayer, RealAlg.andThen_ops, RealAlg.tick_ops, RealAlg.seqBind_ops,
      List.length_cons]
    have hw := writeListTable_ops_le (layerPairKeys (α := α) (β := β) S) T_cur
      (fun k ↦ cell T_prev k.1 k.2.1 k.2.2) B env (fun k _ ↦ hB k.1 k.2.1 k.2.2)
    rw [length_layerPairKeys] at hw
    have hrest := ih ((writeListTable (layerPairKeys S) T_cur
      (fun k ↦ cell T_prev k.1 k.2.1 k.2.2)).eval env)
    nlinarith

private noncomputable def dpLayerStep {ι α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (L : ℕ)
    (cell : MemoTable (α × Finset (Fin (2 * L)) × β) →
      α → Finset (Fin (2 * L)) → β → RealAlg ι ℝ)
    (s : ℕ) (T : MemoTable (α × Finset (Fin (2 * L)) × β)) :
    RealAlg ι (MemoTable (α × Finset (Fin (2 * L)) × β)) :=
  (subsetsCardAlg (2 * L) (s + 1)).seqBind fun sets ↦ writeSubsetsLayer L sets T T cell

private noncomputable def dpByCardAlg {ι α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (L : ℕ)
    (cell : MemoTable (α × Finset (Fin (2 * L)) × β) →
      α → Finset (Fin (2 * L)) → β → RealAlg ι ℝ) :
    RealAlg ι (MemoTable (α × Finset (Fin (2 * L)) × β)) :=
  constZeroTable.seqBind fun T₀ ↦ foldRangeAlg (2 * L) T₀ (dpLayerStep L cell)

private lemma get_dpByCardAlg_eval {ι α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (L : ℕ)
    (cell : MemoTable (α × Finset (Fin (2 * L)) × β) →
      α → Finset (Fin (2 * L)) → β → RealAlg ι ℝ)
    (target : α → Finset (Fin (2 * L)) → β → ℝ) (env : ι → ℝ)
    (h0 : ∀ x S y, S.card = 0 → target x S y = 0)
    (hstep : ∀ (T : MemoTable (α × Finset (Fin (2 * L)) × β)) (s : ℕ), s < 2 * L →
      (∀ x S' y, S'.card ≤ s → T.get (x, S', y) = target x S' y) →
      ∀ x S y, S.card = s + 1 → (cell T x S y).eval env = target x S y)
    (x : α) (S : Finset (Fin (2 * L))) (y : β) :
    ((dpByCardAlg L cell).eval env).get (x, S, y) = target x S y := by
  unfold dpByCardAlg; rw [RealAlg.seqBind_eval]
  let Inv : ℕ → MemoTable (α × Finset (Fin (2 * L)) × β) → Prop := fun m T ↦
    ∀ x' S' y', T.get (x', S', y') = if S'.card ≤ m then target x' S' y' else 0
  have hInv : Inv (2 * L) ((foldRangeAlg (2 * L) ((constZeroTable : RealAlg ι _).eval env)
      (dpLayerStep L cell)).eval env) := by
    refine foldRangeAlg_invariant Inv (2 * L) _ _ env (fun x' S' y' ↦ ?_) ?_
    · rw [get_constZeroTable_eval]; split_ifs with hle
      · exact (h0 x' S' y' (Nat.eq_zero_of_le_zero hle)).symm
      · rfl
    · intro s hs T hT x' S' y'
      unfold dpLayerStep
      simp only [RealAlg.seqBind_eval, get_writeSubsetsLayer_eval, mem_subsetsCardAlg_iff]
      by_cases hSc : S'.card = s + 1
      · simp only [hSc, le_rfl, ↓reduceIte]
        exact hstep T s hs (fun u U v hU ↦ by simpa [hU] using hT u U v) x' S' y' hSc
      · have hiff : S'.card ≤ s + 1 ↔ S'.card ≤ s := by omega
        simpa [hSc, hiff] using hT x' S' y'
  have hcard : S.card ≤ 2 * L := by simpa using S.card_le_univ
  simpa [Inv, hcard] using hInv x S y

private lemma dpByCardAlg_ops_le {ι α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (N L : ℕ)
    (hα : Fintype.card α ≤ N + 2 * L + 1) (hβ : Fintype.card β ≤ N + 2 * L + 1)
    (cell : MemoTable (α × Finset (Fin (2 * L)) × β) →
      α → Finset (Fin (2 * L)) → β → RealAlg ι ℝ) (env : ι → ℝ)
    (hB : ∀ T x S y, (cell T x S y).ops env ≤ 5 * (N + 2 * L + 1) + 1) :
    (dpByCardAlg L cell).ops env ≤ 28 * (N + 2 * L + 1) ^ 4 * 4 ^ L := by
  set Ntil : ℕ := N + 2 * L + 1
  have hN1 : 1 ≤ Ntil := by omega
  have h4pos : 1 ≤ 4 ^ L := Nat.one_le_pow L 4 (by norm_num)
  have hM : Fintype.card α * Fintype.card β ≤ Ntil ^ 2 := by rw [sq]; exact Nat.mul_le_mul hα hβ
  unfold dpByCardAlg; rw [RealAlg.seqBind_ops, constZeroTable_ops]
  have hinit : 1 + Fintype.card (α × Finset (Fin (2 * L)) × β) ≤ 2 * Ntil ^ 4 * 4 ^ L := by
    have hct : Fintype.card (α × Finset (Fin (2 * L)) × β) =
        Fintype.card α * Fintype.card β * 4 ^ L := by
      rw [Fintype.card_prod, Fintype.card_prod, card_finset_fin_two_mul]; ring
    rw [hct]
    have hmul : Fintype.card α * Fintype.card β * 4 ^ L ≤ Ntil ^ 4 * 4 ^ L :=
      Nat.mul_le_mul_right (4 ^ L) (hM.trans (Nat.pow_le_pow_right hN1 (show 2 ≤ 4 by omega)))
    have h1le : 1 ≤ Ntil ^ 4 * 4 ^ L := Nat.mul_pos (Nat.pow_pos hN1) h4pos
    linarith
  set stepB : ℕ := 25 * Ntil ^ 3 * 4 ^ L
  have hfold : (foldRangeAlg (2 * L) ((constZeroTable : RealAlg ι _).eval env)
      (dpLayerStep L cell)).ops env ≤ 2 * L * (stepB + 1) := by
    refine foldRangeAlg_ops_le (2 * L) stepB _ _ env fun s hs T ↦ ?_
    unfold dpLayerStep; rw [RealAlg.seqBind_ops]
    have hchoose : Nat.choose (2 * L) (s + 1) ≤ 4 ^ L := choose_two_mul_le_four_pow L (s + 1)
    have h2L1 : (2 * L + 1) ^ 2 ≤ Ntil ^ 3 :=
      (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right hN1 (by omega))
    have hsub : (subsetsCardAlg (2 * L) (s + 1) : RealAlg ι _).ops env ≤ 16 * Ntil ^ 3 * 4 ^ L := by
      calc (subsetsCardAlg (2 * L) (s + 1) : RealAlg ι _).ops env
          ≤ 16 * (2 * L + 1) ^ 2 * Nat.choose (2 * L) (s + 1) :=
            subsetsCardAlg_ops_le (ι := ι) (by omega) env
        _ ≤ 16 * (2 * L + 1) ^ 2 * 4 ^ L := Nat.mul_le_mul_left _ hchoose
        _ ≤ 16 * Ntil ^ 3 * 4 ^ L := by
            rw [Nat.mul_assoc 16, Nat.mul_assoc 16]
            exact Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right (4 ^ L) h2L1)
    set sets := (subsetsCardAlg (2 * L) (s + 1) : RealAlg ι _).eval env
    have hw := writeSubsetsLayer_ops_le L sets T T cell (5 * Ntil + 1) env (hB T)
    rw [subsetsCardAlg_length] at hw
    have hcp : Fintype.card α * Fintype.card β * (5 * Ntil + 1 + 2) + 1 ≤ 9 * Ntil ^ 3 := by
      have hp1 := Nat.mul_le_mul hM (show 5 * Ntil + 1 + 2 ≤ 8 * Ntil by omega)
      have hp3 : 1 ≤ Ntil ^ 3 := Nat.one_le_pow 3 Ntil hN1
      linarith [show Ntil ^ 2 * (8 * Ntil) = 8 * Ntil ^ 3 by ring]
    have hw' : (writeSubsetsLayer L sets T T cell).ops env ≤ 9 * Ntil ^ 3 * 4 ^ L := by
      calc (writeSubsetsLayer L sets T T cell).ops env
          ≤ Nat.choose (2 * L) (s + 1) * (9 * Ntil ^ 3) := hw.trans (Nat.mul_le_mul_left _ hcp)
        _ ≤ 4 ^ L * (9 * Ntil ^ 3) := Nat.mul_le_mul_right _ hchoose
        _ = 9 * Ntil ^ 3 * 4 ^ L := by ring
    dsimp [stepB]; linarith
  have hstep1 : stepB + 1 ≤ 26 * Ntil ^ 3 * 4 ^ L := by
    dsimp [stepB]; linarith [Nat.mul_pos (Nat.pow_pos hN1 (n := 3)) h4pos]
  have hfold' : 2 * L * (stepB + 1) ≤ 26 * Ntil ^ 4 * 4 ^ L := by
    calc 2 * L * (stepB + 1) ≤ Ntil * (26 * Ntil ^ 3 * 4 ^ L) := Nat.mul_le_mul (by omega) hstep1
      _ = 26 * Ntil ^ 4 * 4 ^ L := by ring
  linarith

private noncomputable def skPathCellAlg {ι : Type*} {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (χ : SKColoring N A L) (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (T : MemoTable (enlargedSet A × Finset (Fin (2 * L)) × OutsideVertex N A))
    (a : enlargedSet A) (S : Finset (Fin (2 * L))) (j : OutsideVertex N A) : RealAlg ι ℝ :=
  if χ j ∈ S then
    if S.card = 1 then readTable W (a.1, Fin.succ j.1)
    else sumFinsetAlg (Finset.univ : Finset (OutsideVertex N A)) fun i ↦
      if χ i ∈ S.erase (χ j) then
        mulAlg (readTable T (a, S.erase (χ j), i)) (readTable W (Fin.succ i.1, Fin.succ j.1))
      else RealAlg.zero
  else RealAlg.zero

private lemma skPathCellAlg_ops_le {ι : Type*} {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (χ : SKColoring N A L) (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (T : MemoTable (enlargedSet A × Finset (Fin (2 * L)) × OutsideVertex N A))
    (a : enlargedSet A) (S : Finset (Fin (2 * L))) (j : OutsideVertex N A) (env : ι → ℝ) :
    (skPathCellAlg A χ W T a S j).ops env ≤ 5 * (N + 2 * L + 1) + 1 := by
  unfold skPathCellAlg; split_ifs
  · simp
  · refine (sumFinsetAlg_univ_ops_le _ 3 env fun _ ↦ ?_).trans ?_
    · split_ifs <;> simp
    · have hc : Fintype.card (OutsideVertex N A) ≤ N + 2 * L + 1 := by
        rw [card_outsideVertex]; omega
      linarith
  · simp

/-- Compute the dynamic programming path table $P_a(S, j)$ in increasing order of $|S|$ from a
cached pair-weight table `W`. -/
noncomputable def buildSKPathTableAlg {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (χ : SKColoring N A L) (W : MemoTable (Fin (N + 1) × Fin (N + 1))) :
    RealAlg ι (MemoTable (enlargedSet A × Finset (Fin (2 * L)) × OutsideVertex N A)) :=
  dpByCardAlg L (skPathCellAlg A χ W)

private lemma get_buildSKPathTableAlg_eval_aux {ι : Type*} {M : MixedSpinOrders} (hM : M.IsSK)
    {N : ℕ} (h : ℝ) (ω : Interaction M N → ℝ) (A : Finset (Fin N)) (L : ℕ)
    (χ : SKColoring N A L) (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (hW : ∀ u v, W.get (u, v) = augPairWeight hM h ω u v) (env : ι → ℝ)
    (a : enlargedSet A) (S : Finset (Fin (2 * L))) (j : OutsideVertex N A) :
    (((buildSKPathTableAlg N A L χ W : RealAlg ι _).eval env).get (a, S, j)) =
      skPathTable hM h ω A χ a S j := by
  unfold buildSKPathTableAlg
  refine get_dpByCardAlg_eval L (skPathCellAlg A χ W) (skPathTable hM h ω A χ) env
    (fun a' S' j' h0 ↦ Finset.card_eq_zero.mp h0 ▸
      skPathTable_of_notMem hM h ω A χ a' (Finset.notMem_empty _))
    (fun T s _ hprev a' S' j' hSc ↦ ?_) a S j
  unfold skPathCellAlg; by_cases hj : χ j' ∈ S'
  · rcases s with _ | s'
    · simp only [hj, hSc, ↓reduceIte, readTable_eval, hW,
        skPathTable_of_card_eq_one hM h ω A χ a' hSc j']
    · have h2 : 2 ≤ S'.card := by omega
      have hSc1 : S'.card ≠ 1 := by omega
      simp only [hj, hSc1, ↓reduceIte, sumFinsetAlg_eval,
        apply_ite (fun q : RealAlg ι ℝ ↦ q.eval env), RealAlg.zero_eval]
      rw [skPathTable_of_two_le hM h ω A χ a' h2 hj, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have herase : (S'.erase (χ j')).card ≤ s' + 1 := by rw [Finset.card_erase_of_mem hj]; omega
      simp [hprev a' (S'.erase (χ j')) i herase, hW]
  · simp [hj, skPathTable_of_notMem hM h ω A χ a' hj]

/-- Exactness of `buildSKPathTableAlg` on the cached pair-weight table `buildAugPairTableAlg`. -/
@[simp] theorem get_buildSKPathTableAlg_eval {ι : Type*} {M : MixedSpinOrders} (hM : M.IsSK)
    (N : ℕ) (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) (h : ℝ)
    (ω : Interaction M N → ℝ) (env : ι → ℝ)
    (a : enlargedSet A) (S : Finset (Fin (2 * L))) (j : OutsideVertex N A) :
    (((buildSKPathTableAlg N A L χ
        ((buildAugPairTableAlg hM N).eval (Sum.elim (fun _ ↦ h) ω)) : RealAlg ι _).eval env).get
      (a, S, j)) = skPathTable hM h ω A χ a S j :=
  get_buildSKPathTableAlg_eval_aux hM h ω A L χ _ (get_buildAugPairTableAlg_eval hM N h ω) env a S j

/-- Computing `buildSKPathTableAlg` uses at most `28 * (N + 2 * L + 1) ^ 4 * 4 ^ L` operations. -/
theorem buildSKPathTableAlg_ops_le {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (χ : SKColoring N A L) (W : MemoTable (Fin (N + 1) × Fin (N + 1))) (env : ι → ℝ) :
    (buildSKPathTableAlg N A L χ W : RealAlg ι _).ops env ≤ 28 * (N + 2 * L + 1) ^ 4 * 4 ^ L := by
  have hA : A.card ≤ N := by simpa using A.card_le_univ
  have hα : Fintype.card (enlargedSet A) ≤ N + 2 * L + 1 := by
    rw [Fintype.card_coe, card_enlargedSet]; omega
  have hβ : Fintype.card (OutsideVertex N A) ≤ N + 2 * L + 1 := by rw [card_outsideVertex]; omega
  exact dpByCardAlg_ops_le N L hα hβ (skPathCellAlg A χ W) env
    (fun T a S j ↦ skPathCellAlg_ops_le A χ W T a S j env)

/-- Standalone computation of the walk table $P_a(S, j)$ (`skPathTable`) in increasing $|S|$. -/
noncomputable def skPathTableAlg {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) :
    RealAlg (Unit ⊕ Interaction M N)
      (MemoTable (enlargedSet A × Finset (Fin (2 * L)) × OutsideVertex N A)) :=
  (buildAugPairTableAlg hM N).seqBind (buildSKPathTableAlg N A L χ)

/-- Exactness of `skPathTableAlg`: every entry `(a, S, j)` equals `skPathTable hM h ω A χ a S j`. -/
@[simp] theorem get_skPathTableAlg_eval {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) (h : ℝ) (ω : Interaction M N → ℝ)
    (a : enlargedSet A) (S : Finset (Fin (2 * L))) (j : OutsideVertex N A) :
    (((skPathTableAlg hM N A L χ).eval (Sum.elim (fun _ ↦ h) ω)).get (a, S, j)) =
      skPathTable hM h ω A χ a S j := by
  unfold skPathTableAlg; simp

/-- Polynomial-times-$4^L$ operation-count bound for `skPathTableAlg`. -/
theorem skPathTableAlg_ops_le {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) (h : ℝ) (ω : Interaction M N → ℝ) :
    ((skPathTableAlg hM N A L χ).ops (Sum.elim (fun _ ↦ h) ω) : ℝ) ≤
      34 * ((N : ℝ) + 2 * (L : ℝ) + 1) ^ 4 * (4 : ℝ) ^ L := by
  set env : Unit ⊕ Interaction M N → ℝ := Sum.elim (fun _ ↦ h) ω
  set Ntil : ℕ := N + 2 * L + 1
  have hnat : (skPathTableAlg hM N A L χ).ops env ≤ 34 * Ntil ^ 4 * 4 ^ L := by
    unfold skPathTableAlg; rw [RealAlg.seqBind_ops]
    have h1 : (buildAugPairTableAlg hM N).ops env ≤ 6 * Ntil ^ 4 * 4 ^ L := by
      calc (buildAugPairTableAlg hM N).ops env
          ≤ 6 * (N + 1) ^ 2 := buildAugPairTableAlg_ops_nat_le hM N env
        _ ≤ 6 * Ntil ^ 4 := Nat.mul_le_mul_left 6 ((Nat.pow_le_pow_left (by omega) 2).trans
            (Nat.pow_le_pow_right (by omega) (show 2 ≤ 4 by omega)))
        _ ≤ 6 * Ntil ^ 4 * 4 ^ L := Nat.le_mul_of_pos_right _ (Nat.one_le_pow L 4 (by norm_num))
    have h2 : (buildSKPathTableAlg N A L χ ((buildAugPairTableAlg hM N).eval env)).ops env ≤
        28 * Ntil ^ 4 * 4 ^ L := buildSKPathTableAlg_ops_le N A L χ _ env
    linarith
  exact_mod_cast hnat

private noncomputable def skCyclePathCellAlg {ι : Type*} {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (χ : SKColoring N A L) (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (T : MemoTable (OutsideVertex N A × Finset (Fin (2 * L)) × OutsideVertex N A))
    (r : OutsideVertex N A) (S : Finset (Fin (2 * L))) (j : OutsideVertex N A) : RealAlg ι ℝ :=
  if S.card = 0 then RealAlg.zero
  else if S.card = 1 then if S = {χ r} ∧ j = r then RealAlg.one else RealAlg.zero
  else if χ r ∈ S ∧ χ j ∈ S.erase (χ r) then
    sumFinsetAlg (Finset.univ : Finset (OutsideVertex N A)) fun i ↦
      if χ i ∈ S.erase (χ j) then
        mulAlg (readTable T (r, S.erase (χ j), i)) (readTable W (Fin.succ i.1, Fin.succ j.1))
      else RealAlg.zero
  else RealAlg.zero

private lemma skCyclePathCellAlg_ops_le {ι : Type*} {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (χ : SKColoring N A L) (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (T : MemoTable (OutsideVertex N A × Finset (Fin (2 * L)) × OutsideVertex N A))
    (r : OutsideVertex N A) (S : Finset (Fin (2 * L))) (j : OutsideVertex N A) (env : ι → ℝ) :
    (skCyclePathCellAlg A χ W T r S j).ops env ≤ 5 * (N + 2 * L + 1) + 1 := by
  unfold skCyclePathCellAlg; split_ifs
  · simp
  · simp
  · simp
  · refine (sumFinsetAlg_univ_ops_le _ 3 env fun _ ↦ ?_).trans ?_
    · split_ifs <;> simp
    · have hc : Fintype.card (OutsideVertex N A) ≤ N + 2 * L + 1 := by
        rw [card_outsideVertex]; omega
      linarith
  · simp

/-- Compute the dynamic programming outside-walk table $P_r^\circ(S, j)$ in increasing order of
$|S|$ from a cached pair-weight table `W`. -/
noncomputable def buildSKCyclePathTableAlg {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (χ : SKColoring N A L) (W : MemoTable (Fin (N + 1) × Fin (N + 1))) :
    RealAlg ι (MemoTable (OutsideVertex N A × Finset (Fin (2 * L)) × OutsideVertex N A)) :=
  dpByCardAlg L (skCyclePathCellAlg A χ W)

private lemma get_buildSKCyclePathTableAlg_eval_aux {ι : Type*} {M : MixedSpinOrders}
    (hM : M.IsSK) {N : ℕ} (h : ℝ) (ω : Interaction M N → ℝ) (A : Finset (Fin N)) (L : ℕ)
    (χ : SKColoring N A L) (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (hW : ∀ u v, W.get (u, v) = augPairWeight hM h ω u v) (env : ι → ℝ)
    (r : OutsideVertex N A) (S : Finset (Fin (2 * L))) (j : OutsideVertex N A) :
    (((buildSKCyclePathTableAlg N A L χ W : RealAlg ι _).eval env).get (r, S, j)) =
      skCyclePathTable hM h ω A χ r S j := by
  unfold buildSKCyclePathTableAlg
  refine get_dpByCardAlg_eval L (skCyclePathCellAlg A χ W) (skCyclePathTable hM h ω A χ) env
    (fun r' S' j' h0 ↦ skCyclePathTable_of_card_eq_zero hM h ω A χ r' h0 j')
    (fun T s _ hprev r' S' j' hSc ↦ ?_) r S j
  unfold skCyclePathCellAlg; rcases s with _ | s'
  · have hSc1 : S'.card = 1 := by omega
    rw [skCyclePathTable_of_card_eq_one hM h ω A χ r' hSc1 j']
    simp only [hSc1, one_ne_zero, ↓reduceIte]; split_ifs <;> simp
  · have h2 : 2 ≤ S'.card := by omega
    have h0 : S'.card ≠ 0 := by omega
    have h1 : S'.card ≠ 1 := by omega
    simp only [h0, h1, ↓reduceIte, skCyclePathTable_of_two_le hM h ω A χ r' h2 j']
    split_ifs with hcond
    · simp only [sumFinsetAlg_eval, apply_ite (fun q : RealAlg ι ℝ ↦ q.eval env), RealAlg.zero_eval]
      rw [← Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hj_mem : χ j' ∈ S' := Finset.mem_of_mem_erase hcond.2
      have herase : (S'.erase (χ j')).card ≤ s' + 1 := by
        rw [Finset.card_erase_of_mem hj_mem]; omega
      simp [hprev r' (S'.erase (χ j')) i herase, hW]
    · simp

/-- Exactness of `buildSKCyclePathTableAlg` on `buildAugPairTableAlg`. -/
@[simp] theorem get_buildSKCyclePathTableAlg_eval {ι : Type*} {M : MixedSpinOrders} (hM : M.IsSK)
    (N : ℕ) (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) (h : ℝ)
    (ω : Interaction M N → ℝ) (env : ι → ℝ)
    (r : OutsideVertex N A) (S : Finset (Fin (2 * L))) (j : OutsideVertex N A) :
    (((buildSKCyclePathTableAlg N A L χ
        ((buildAugPairTableAlg hM N).eval (Sum.elim (fun _ ↦ h) ω)) : RealAlg ι _).eval env).get
      (r, S, j)) = skCyclePathTable hM h ω A χ r S j :=
  get_buildSKCyclePathTableAlg_eval_aux hM h ω A L χ _
    (get_buildAugPairTableAlg_eval hM N h ω) env r S j

/-- Computing `buildSKCyclePathTableAlg` uses at most `28 * (N + 2 * L + 1) ^ 4 * 4 ^ L`
operations. -/
theorem buildSKCyclePathTableAlg_ops_le {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (χ : SKColoring N A L) (W : MemoTable (Fin (N + 1) × Fin (N + 1))) (env : ι → ℝ) :
    (buildSKCyclePathTableAlg N A L χ W : RealAlg ι _).ops env ≤
      28 * (N + 2 * L + 1) ^ 4 * 4 ^ L := by
  have hβ : Fintype.card (OutsideVertex N A) ≤ N + 2 * L + 1 := by rw [card_outsideVertex]; omega
  exact dpByCardAlg_ops_le N L hβ hβ (skCyclePathCellAlg A χ W) env
    (fun T r S j ↦ skCyclePathCellAlg_ops_le A χ W T r S j env)

/-- Standalone computation of the outside-walk table $P_r^\circ(S, j)$ (`skCyclePathTable`) in
increasing $|S|$. -/
noncomputable def skCyclePathTableAlg {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) :
    RealAlg (Unit ⊕ Interaction M N)
      (MemoTable (OutsideVertex N A × Finset (Fin (2 * L)) × OutsideVertex N A)) :=
  (buildAugPairTableAlg hM N).seqBind (buildSKCyclePathTableAlg N A L χ)

/-- Exactness of `skCyclePathTableAlg`: every entry `(r, S, j)` equals
`skCyclePathTable hM h ω A χ r S j`. -/
@[simp] theorem get_skCyclePathTableAlg_eval {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) (h : ℝ) (ω : Interaction M N → ℝ)
    (r : OutsideVertex N A) (S : Finset (Fin (2 * L))) (j : OutsideVertex N A) :
    (((skCyclePathTableAlg hM N A L χ).eval (Sum.elim (fun _ ↦ h) ω)).get (r, S, j)) =
      skCyclePathTable hM h ω A χ r S j := by
  unfold skCyclePathTableAlg; simp

/-- Polynomial-times-$4^L$ operation-count bound for `skCyclePathTableAlg`. -/
theorem skCyclePathTableAlg_ops_le {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) (h : ℝ) (ω : Interaction M N → ℝ) :
    ((skCyclePathTableAlg hM N A L χ).ops (Sum.elim (fun _ ↦ h) ω) : ℝ) ≤
      34 * ((N : ℝ) + 2 * (L : ℝ) + 1) ^ 4 * (4 : ℝ) ^ L := by
  set env : Unit ⊕ Interaction M N → ℝ := Sum.elim (fun _ ↦ h) ω
  set Ntil : ℕ := N + 2 * L + 1
  have hnat : (skCyclePathTableAlg hM N A L χ).ops env ≤ 34 * Ntil ^ 4 * 4 ^ L := by
    unfold skCyclePathTableAlg; rw [RealAlg.seqBind_ops]
    have h1 : (buildAugPairTableAlg hM N).ops env ≤ 6 * Ntil ^ 4 * 4 ^ L := by
      calc (buildAugPairTableAlg hM N).ops env
          ≤ 6 * (N + 1) ^ 2 := buildAugPairTableAlg_ops_nat_le hM N env
        _ ≤ 6 * Ntil ^ 4 := Nat.mul_le_mul_left 6 ((Nat.pow_le_pow_left (by omega) 2).trans
            (Nat.pow_le_pow_right (by omega) (show 2 ≤ 4 by omega)))
        _ ≤ 6 * Ntil ^ 4 * 4 ^ L := Nat.le_mul_of_pos_right _ (Nat.one_le_pow L 4 (by norm_num))
    have h2 : (buildSKCyclePathTableAlg N A L χ ((buildAugPairTableAlg hM N).eval env)).ops env ≤
        28 * Ntil ^ 4 * 4 ^ L := buildSKCyclePathTableAlg_ops_le N A L χ _ env
    linarith
  exact_mod_cast hnat

end WalkDPTables

section ClosingSumTables

/-- Safe computation carrier bundling the cached pair-weight table $\omega_{uv}$ together with the
three memoized piece-closing tables $p_{aa'}(S)$, $q_a(S)$, and $\zeta(S)$. -/
abbrev SKClosedTables (N : ℕ) (A : Finset (Fin N)) (L : ℕ) : Type :=
  MemoTable (Fin (N + 1) × Fin (N + 1)) ×
    MemoTable (enlargedSet A × enlargedSet A × Finset (Fin (2 * L))) ×
    MemoTable (enlargedSet A × Finset (Fin (2 * L))) ×
    MemoTable (Finset (Fin (2 * L)))

private noncomputable def skPathCloseCellAlg {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (P_table : MemoTable (enlargedSet A × Finset (Fin (2 * L)) × OutsideVertex N A))
    (k : enlargedSet A × enlargedSet A × Finset (Fin (2 * L))) : RealAlg ι ℝ :=
  if k.1.1 < k.2.1.1 ∧ 1 ≤ k.2.2.card then
    sumFinsetAlg (Finset.univ : Finset (OutsideVertex N A)) fun j ↦
      mulAlg (readTable P_table (k.1, k.2.2, j)) (readTable W (Fin.succ j.1, k.2.1.1))
  else RealAlg.zero

private noncomputable def buildSKPathCloseTableAlg {ι : Type*} (N : ℕ) (A : Finset (Fin N))
    (L : ℕ) (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (P_table : MemoTable (enlargedSet A × Finset (Fin (2 * L)) × OutsideVertex N A)) :
    RealAlg ι (MemoTable (enlargedSet A × enlargedSet A × Finset (Fin (2 * L)))) :=
  buildTable (skPathCloseCellAlg N A L W P_table)

private lemma buildSKPathCloseTableAlg_ops_le {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (P_table : MemoTable (enlargedSet A × Finset (Fin (2 * L)) × OutsideVertex N A))
    (env : ι → ℝ) :
    (buildSKPathCloseTableAlg N A L W P_table : RealAlg ι _).ops env ≤
      8 * (N + 2 * L + 1) ^ 3 * 4 ^ L := by
  set Ntil : ℕ := N + 2 * L + 1
  have hN1 : 1 ≤ Ntil := by omega
  have h4pos : 1 ≤ 4 ^ L := Nat.one_le_pow L 4 (by norm_num)
  have hA : A.card ≤ N := by simpa using A.card_le_univ
  have hc : Fintype.card (OutsideVertex N A) ≤ Ntil := by rw [card_outsideVertex]; omega
  unfold buildSKPathCloseTableAlg
  refine (buildTable_ops_le_of_bound _ (5 * Ntil + 1) env fun k ↦ ?_).trans ?_
  · unfold skPathCloseCellAlg; split_ifs
    · exact (sumFinsetAlg_univ_ops_le _ 3 env fun _ ↦ by simp).trans (by linarith)
    · simp
  · set K := Fintype.card (enlargedSet A × enlargedSet A × Finset (Fin (2 * L)))
    have hE : Fintype.card (enlargedSet A) ≤ Ntil := by
      rw [Fintype.card_coe, card_enlargedSet]; omega
    have hK : K ≤ Ntil ^ 2 * 4 ^ L := by
      dsimp [K]
      rw [Fintype.card_prod, Fintype.card_prod, card_finset_fin_two_mul, ← mul_assoc, sq]
      exact Nat.mul_le_mul_right (4 ^ L) (Nat.mul_le_mul hE hE)
    have hprod : K * (5 * Ntil + 1 + 1) ≤ 7 * Ntil ^ 3 * 4 ^ L := by
      calc K * (5 * Ntil + 1 + 1) ≤ (Ntil ^ 2 * 4 ^ L) * (7 * Ntil) := Nat.mul_le_mul hK (by omega)
        _ = 7 * Ntil ^ 3 * 4 ^ L := by ring
    linarith [Nat.mul_pos (Nat.pow_pos hN1 (n := 3)) h4pos]

private noncomputable def skReturnCloseCellAlg {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (P_table : MemoTable (enlargedSet A × Finset (Fin (2 * L)) × OutsideVertex N A))
    (k : enlargedSet A × Finset (Fin (2 * L))) : RealAlg ι ℝ :=
  if 2 ≤ k.2.card then
    divAlg (sumFinsetAlg (Finset.univ : Finset (OutsideVertex N A)) fun j ↦
      mulAlg (readTable P_table (k.1, k.2, j)) (readTable W (Fin.succ j.1, k.1.1)))
      (RealAlg.ofNat 2)
  else RealAlg.zero

private noncomputable def buildSKReturnCloseTableAlg {ι : Type*} (N : ℕ) (A : Finset (Fin N))
    (L : ℕ) (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (P_table : MemoTable (enlargedSet A × Finset (Fin (2 * L)) × OutsideVertex N A)) :
    RealAlg ι (MemoTable (enlargedSet A × Finset (Fin (2 * L)))) :=
  buildTable (skReturnCloseCellAlg N A L W P_table)

private lemma buildSKReturnCloseTableAlg_ops_le {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (P_table : MemoTable (enlargedSet A × Finset (Fin (2 * L)) × OutsideVertex N A))
    (env : ι → ℝ) :
    (buildSKReturnCloseTableAlg N A L W P_table : RealAlg ι _).ops env ≤
      10 * (N + 2 * L + 1) ^ 2 * 4 ^ L := by
  set Ntil : ℕ := N + 2 * L + 1
  have hN1 : 1 ≤ Ntil := by omega
  have h4pos : 1 ≤ 4 ^ L := Nat.one_le_pow L 4 (by norm_num)
  have hA : A.card ≤ N := by simpa using A.card_le_univ
  have hc : Fintype.card (OutsideVertex N A) ≤ Ntil := by rw [card_outsideVertex]; omega
  unfold buildSKReturnCloseTableAlg
  refine (buildTable_ops_le_of_bound _ (5 * Ntil + 3) env fun k ↦ ?_).trans ?_
  · unfold skReturnCloseCellAlg; split_ifs
    · simp only [divAlg_ops, RealAlg.ofNat_ops]
      have hs := (sumFinsetAlg_univ_ops_le (ι := ι)
        (fun j : OutsideVertex N A ↦
          mulAlg (readTable P_table (k.1, k.2, j)) (readTable W (Fin.succ j.1, k.1.1))) 3 env
        fun _ ↦ by simp)
      linarith
    · simp
  · set K := Fintype.card (enlargedSet A × Finset (Fin (2 * L)))
    have hE : Fintype.card (enlargedSet A) ≤ Ntil := by
      rw [Fintype.card_coe, card_enlargedSet]; omega
    have hK : K ≤ Ntil * 4 ^ L := by
      dsimp [K]; rw [Fintype.card_prod, card_finset_fin_two_mul]
      exact Nat.mul_le_mul_right (4 ^ L) hE
    have hprod : K * (5 * Ntil + 3 + 1) ≤ 9 * Ntil ^ 2 * 4 ^ L := by
      calc K * (5 * Ntil + 3 + 1) ≤ (Ntil * 4 ^ L) * (9 * Ntil) := Nat.mul_le_mul hK (by omega)
        _ = 9 * Ntil ^ 2 * 4 ^ L := by ring
    linarith [Nat.mul_pos (Nat.pow_pos hN1 (n := 2)) h4pos]

private noncomputable def skCycleCloseCellAlg {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (χ : SKColoring N A L) (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (Pcirc_table : MemoTable (OutsideVertex N A × Finset (Fin (2 * L)) × OutsideVertex N A))
    (S : Finset (Fin (2 * L))) : RealAlg ι ℝ :=
  if 3 ≤ S.card then
    divAlg (sumFinsetAlg (Finset.univ : Finset (OutsideVertex N A)) fun r ↦
      if χ r ∈ S then
        sumFinsetAlg (Finset.univ : Finset (OutsideVertex N A)) fun j ↦
          mulAlg (readTable Pcirc_table (r, S, j)) (readTable W (Fin.succ j.1, Fin.succ r.1))
      else RealAlg.zero)
      (mulAlg (RealAlg.ofNat 2) (RealAlg.ofNat S.card))
  else RealAlg.zero

private noncomputable def buildSKCycleCloseTableAlg {ι : Type*} (N : ℕ) (A : Finset (Fin N))
    (L : ℕ) (χ : SKColoring N A L) (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (Pcirc_table : MemoTable (OutsideVertex N A × Finset (Fin (2 * L)) × OutsideVertex N A)) :
    RealAlg ι (MemoTable (Finset (Fin (2 * L)))) :=
  buildTable (skCycleCloseCellAlg N A L χ W Pcirc_table)

private lemma buildSKCycleCloseTableAlg_ops_le {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (χ : SKColoring N A L) (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (Pcirc_table : MemoTable (OutsideVertex N A × Finset (Fin (2 * L)) × OutsideVertex N A))
    (env : ι → ℝ) :
    (buildSKCycleCloseTableAlg N A L χ W Pcirc_table : RealAlg ι _).ops env ≤
      15 * (N + 2 * L + 1) ^ 2 * 4 ^ L := by
  set Ntil : ℕ := N + 2 * L + 1
  have hN1 : 1 ≤ Ntil := by omega
  have h4pos : 1 ≤ 4 ^ L := Nat.one_le_pow L 4 (by norm_num)
  have hc : Fintype.card (OutsideVertex N A) ≤ Ntil := by rw [card_outsideVertex]; omega
  unfold buildSKCycleCloseTableAlg
  refine (buildTable_ops_le_of_bound _ (13 * Ntil ^ 2) env fun S ↦ ?_).trans ?_
  · unfold skCycleCloseCellAlg; split_ifs
    · simp only [divAlg_ops, mulAlg_ops, RealAlg.ofNat_ops]
      have ho := sumFinsetAlg_univ_ops_le (ι := ι)
        (fun r : OutsideVertex N A ↦
          if χ r ∈ S then
            sumFinsetAlg (Finset.univ : Finset (OutsideVertex N A)) fun j ↦
              mulAlg (readTable Pcirc_table (r, S, j)) (readTable W (Fin.succ j.1, Fin.succ r.1))
          else RealAlg.zero) (5 * Ntil + 1) env
        fun r ↦ by
          split_ifs
          · exact (sumFinsetAlg_univ_ops_le _ 3 env fun _ ↦ by simp).trans (by linarith)
          · simp
      nlinarith
    · simp; nlinarith
  · rw [card_finset_fin_two_mul]; nlinarith [Nat.one_le_pow 2 Ntil hN1]

/-- Operation-count constant for computing all SK pair-weight, walk, and piece-closing tables. -/
def skClosedTablesCostConst : ℝ := 95

/-- Definitional unfolding of `skClosedTablesCostConst`. -/
lemma skClosedTablesCostConst_def : skClosedTablesCostConst = 95 := by
  unfold skClosedTablesCostConst; rfl

/-- Positivity of `skClosedTablesCostConst`. -/
lemma skClosedTablesCostConst_pos : 0 < skClosedTablesCostConst := by
  rw [skClosedTablesCostConst_def]; positivity

/-- Polymorphic step-counted computation of all closing tables `(W, p_table, q_table, zeta_table)`
for a precomputed augmented pair-weight table `W`. -/
noncomputable def skClosedTablesFromPairAlg {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (χ : SKColoring N A L) (W : MemoTable (Fin (N + 1) × Fin (N + 1))) :
    RealAlg ι (SKClosedTables N A L) :=
  (buildSKPathTableAlg N A L χ W).seqBind fun P_table ↦
    (buildSKCyclePathTableAlg N A L χ W).seqBind fun Pcirc_table ↦
      (buildSKPathCloseTableAlg N A L W P_table).seqBind fun p_table ↦
        (buildSKReturnCloseTableAlg N A L W P_table).seqBind fun q_table ↦
          (buildSKCycleCloseTableAlg N A L χ W Pcirc_table).mapSafe fun zeta_table ↦
            (W, p_table, q_table, zeta_table)

/-- Exactness of `skClosedTablesFromPairAlg` whenever `W` stores `augPairWeight hM h ω`. -/
theorem skClosedTablesFromPairAlg_eval {ι : Type*} {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) (h : ℝ) (ω : Interaction M N → ℝ)
    (W : MemoTable (Fin (N + 1) × Fin (N + 1))) (env : ι → ℝ)
    (hW : ∀ u v : Fin (N + 1), W.get (u, v) = augPairWeight hM h ω u v) :
    let res := (skClosedTablesFromPairAlg N A L χ W : RealAlg ι _).eval env
    (∀ u v, res.1.get (u, v) = augPairWeight hM h ω u v) ∧
      (∀ a a' S, res.2.1.get (a, a', S) = skPathClose hM h ω A χ a a' S) ∧
      (∀ a S, res.2.2.1.get (a, S) = skReturnClose hM h ω A χ a S) ∧
      (∀ S, res.2.2.2.get S = skCycleClose hM h ω A χ S) := by
  dsimp only
  refine ⟨fun u v ↦ ?_, fun a a' S ↦ ?_, fun a S ↦ ?_, fun S ↦ ?_⟩
  · unfold skClosedTablesFromPairAlg; simp [hW]
  · unfold skClosedTablesFromPairAlg buildSKPathCloseTableAlg skPathCloseCellAlg
    simp only [RealAlg.seqBind_eval, RealAlg.mapSafe_eval, get_buildTable_eval]
    rw [skPathClose_def]; split_ifs
    · simp only [sumFinsetAlg_eval, mulAlg_eval, readTable_eval]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [get_buildSKPathTableAlg_eval_aux hM h ω A L χ W hW env a S j, hW]
    · simp
  · unfold skClosedTablesFromPairAlg buildSKReturnCloseTableAlg skReturnCloseCellAlg
    simp only [RealAlg.seqBind_eval, RealAlg.mapSafe_eval, get_buildTable_eval]
    rw [skReturnClose_def]; split_ifs
    · simp only [divAlg_eval, sumFinsetAlg_eval, mulAlg_eval, readTable_eval, RealAlg.ofNat_eval,
        Nat.cast_ofNat]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [get_buildSKPathTableAlg_eval_aux hM h ω A L χ W hW env a S j, hW]
    · simp
  · unfold skClosedTablesFromPairAlg buildSKCycleCloseTableAlg skCycleCloseCellAlg
    simp only [RealAlg.seqBind_eval, RealAlg.mapSafe_eval, get_buildTable_eval]
    rw [skCycleClose_def]; split_ifs
    · simp only [divAlg_eval, sumFinsetAlg_eval, mulAlg_eval, RealAlg.ofNat_eval, Nat.cast_ofNat,
        apply_ite (fun q : RealAlg ι ℝ ↦ q.eval env), RealAlg.zero_eval]
      congr 1; rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [readTable_eval]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [get_buildSKCyclePathTableAlg_eval_aux hM h ω A L χ W hW env r S j, hW]
    · simp

/-- Operation-count bound $89 (N + 2L + 1)^6 4^L$ for `skClosedTablesFromPairAlg`. -/
theorem skClosedTablesFromPairAlg_ops_le {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (χ : SKColoring N A L) (W : MemoTable (Fin (N + 1) × Fin (N + 1))) (env : ι → ℝ) :
    ((skClosedTablesFromPairAlg N A L χ W : RealAlg ι _).ops env : ℝ) ≤
      89 * ((N : ℝ) + 2 * (L : ℝ) + 1) ^ 6 * (4 : ℝ) ^ L := by
  set Ntil : ℕ := N + 2 * L + 1
  have hN1 : 1 ≤ Ntil := by omega
  have hpow2 : Ntil ^ 2 ≤ Ntil ^ 6 := Nat.pow_le_pow_right hN1 (by omega)
  have hpow3 : Ntil ^ 3 ≤ Ntil ^ 6 := Nat.pow_le_pow_right hN1 (by omega)
  have hpow4 : Ntil ^ 4 ≤ Ntil ^ 6 := Nat.pow_le_pow_right hN1 (by omega)
  have hnat : (skClosedTablesFromPairAlg N A L χ W : RealAlg ι _).ops env ≤
      89 * Ntil ^ 6 * 4 ^ L := by
    unfold skClosedTablesFromPairAlg; simp only [RealAlg.seqBind_ops, RealAlg.mapSafe_ops]
    set P_table := (buildSKPathTableAlg N A L χ W).eval env
    set Pcirc_table := (buildSKCyclePathTableAlg N A L χ W).eval env
    have h2 : (buildSKPathTableAlg N A L χ W).ops env ≤ 28 * Ntil ^ 6 * 4 ^ L :=
      (buildSKPathTableAlg_ops_le N A L χ W env).trans
        (Nat.mul_le_mul_right (4 ^ L) (Nat.mul_le_mul_left 28 hpow4))
    have h3 : (buildSKCyclePathTableAlg N A L χ W).ops env ≤ 28 * Ntil ^ 6 * 4 ^ L :=
      (buildSKCyclePathTableAlg_ops_le N A L χ W env).trans
        (Nat.mul_le_mul_right (4 ^ L) (Nat.mul_le_mul_left 28 hpow4))
    have h4 : (buildSKPathCloseTableAlg N A L W P_table).ops env ≤ 8 * Ntil ^ 6 * 4 ^ L :=
      (buildSKPathCloseTableAlg_ops_le N A L W P_table env).trans
        (Nat.mul_le_mul_right (4 ^ L) (Nat.mul_le_mul_left 8 hpow3))
    have h5 : (buildSKReturnCloseTableAlg N A L W P_table).ops env ≤ 10 * Ntil ^ 6 * 4 ^ L :=
      (buildSKReturnCloseTableAlg_ops_le N A L W P_table env).trans
        (Nat.mul_le_mul_right (4 ^ L) (Nat.mul_le_mul_left 10 hpow2))
    have h6 : (buildSKCycleCloseTableAlg N A L χ W Pcirc_table).ops env ≤ 15 * Ntil ^ 6 * 4 ^ L :=
      (buildSKCycleCloseTableAlg_ops_le N A L χ W Pcirc_table env).trans
        (Nat.mul_le_mul_right (4 ^ L) (Nat.mul_le_mul_left 15 hpow2))
    linarith
  exact_mod_cast hnat

/-- Step-counted dynamic programming computation producing the cached pair weights $\omega_{uv}$
and the three piece-closing tables $p_{aa'}(S)$, $q_a(S)$, and $\zeta(S)$ via the increasing-$|S|$
walk tables $P_a(S, j)$ and $P_r^\circ(S, j)$. -/
noncomputable def skClosedTablesAlg {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) :
    RealAlg (Unit ⊕ Interaction M N) (SKClosedTables N A L) :=
  (buildAugPairTableAlg hM N).seqBind (skClosedTablesFromPairAlg N A L χ)

/-- Exactness of the cached pair-weight component of `skClosedTablesAlg`. -/
@[simp] theorem skClosedTablesAlg_pair_eval {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) (h : ℝ) (ω : Interaction M N → ℝ)
    (u v : Fin (N + 1)) :
    ((skClosedTablesAlg hM N A L χ).eval (Sum.elim (fun _ ↦ h) ω)).1.get (u, v) =
      augPairWeight hM h ω u v := by
  unfold skClosedTablesAlg; rw [RealAlg.seqBind_eval]
  exact (skClosedTablesFromPairAlg_eval hM N A L χ h ω _ _
    (get_buildAugPairTableAlg_eval hM N h ω)).1 u v

/-- Exactness of the path-closing component $p_{aa'}(S)$ of `skClosedTablesAlg`. -/
@[simp] theorem skClosedTablesAlg_path_eval {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) (h : ℝ) (ω : Interaction M N → ℝ)
    (a a' : enlargedSet A) (S : Finset (Fin (2 * L))) :
    ((skClosedTablesAlg hM N A L χ).eval (Sum.elim (fun _ ↦ h) ω)).2.1.get (a, a', S) =
      skPathClose hM h ω A χ a a' S := by
  unfold skClosedTablesAlg; rw [RealAlg.seqBind_eval]
  exact (skClosedTablesFromPairAlg_eval hM N A L χ h ω _ _
    (get_buildAugPairTableAlg_eval hM N h ω)).2.1 a a' S

/-- Exactness of the return-closing component $q_a(S)$ of `skClosedTablesAlg`. -/
@[simp] theorem skClosedTablesAlg_return_eval {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) (h : ℝ) (ω : Interaction M N → ℝ)
    (a : enlargedSet A) (S : Finset (Fin (2 * L))) :
    ((skClosedTablesAlg hM N A L χ).eval (Sum.elim (fun _ ↦ h) ω)).2.2.1.get (a, S) =
      skReturnClose hM h ω A χ a S := by
  unfold skClosedTablesAlg; rw [RealAlg.seqBind_eval]
  exact (skClosedTablesFromPairAlg_eval hM N A L χ h ω _ _
    (get_buildAugPairTableAlg_eval hM N h ω)).2.2.1 a S

/-- Exactness of the outside-cycle closing component $\zeta(S)$ of `skClosedTablesAlg`. -/
@[simp] theorem skClosedTablesAlg_cycle_eval {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) (h : ℝ) (ω : Interaction M N → ℝ)
    (S : Finset (Fin (2 * L))) :
    ((skClosedTablesAlg hM N A L χ).eval (Sum.elim (fun _ ↦ h) ω)).2.2.2.get S =
      skCycleClose hM h ω A χ S := by
  unfold skClosedTablesAlg; rw [RealAlg.seqBind_eval]
  exact (skClosedTablesFromPairAlg_eval hM N A L χ h ω _ _
    (get_buildAugPairTableAlg_eval hM N h ω)).2.2.2 S

/-- Polynomial-times-$4^L$ operation-count bound $O((N + 2L + 1)^6 4^L)$ for `skClosedTablesAlg`.
-/
theorem skClosedTablesAlg_ops_le {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) (h : ℝ) (ω : Interaction M N → ℝ) :
    ((skClosedTablesAlg hM N A L χ).ops (Sum.elim (fun _ ↦ h) ω) : ℝ) ≤
      skClosedTablesCostConst * ((N : ℝ) + 2 * (L : ℝ) + 1) ^ 6 * (4 : ℝ) ^ L := by
  set env : Unit ⊕ Interaction M N → ℝ := Sum.elim (fun _ ↦ h) ω
  set Ntil : ℕ := N + 2 * L + 1
  have hN1 : 1 ≤ Ntil := by omega
  have h4pos : 1 ≤ 4 ^ L := Nat.one_le_pow L 4 (by norm_num)
  have hpow2 : Ntil ^ 2 ≤ Ntil ^ 6 := Nat.pow_le_pow_right hN1 (by omega)
  have h1 : ((buildAugPairTableAlg hM N).ops env : ℝ) ≤ 6 * (Ntil : ℝ) ^ 6 * (4 : ℝ) ^ L := by
    have hnat : (buildAugPairTableAlg hM N).ops env ≤ 6 * Ntil ^ 6 * 4 ^ L := by
      calc (buildAugPairTableAlg hM N).ops env
          ≤ 6 * (N + 1) ^ 2 := buildAugPairTableAlg_ops_nat_le hM N env
        _ ≤ 6 * Ntil ^ 2 := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) 2)
        _ ≤ 6 * Ntil ^ 6 := Nat.mul_le_mul_left 6 hpow2
        _ ≤ 6 * Ntil ^ 6 * 4 ^ L := Nat.le_mul_of_pos_right _ h4pos
    exact_mod_cast hnat
  have h2 := skClosedTablesFromPairAlg_ops_le N A L χ ((buildAugPairTableAlg hM N).eval env) env
  unfold skClosedTablesAlg
  rw [RealAlg.seqBind_ops, Nat.cast_add, skClosedTablesCostConst_def]
  push_cast [Ntil] at h1
  linarith

end ClosingSumTables

end Papers.arxiv_2610_37630
