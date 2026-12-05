module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty and Anna Gal, "Nearly
   Tight Bounds on the Block Number of Boolean Functions in Terms of Sensitivity",
   lipics-mfcs-2026-61, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2026.61. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2026_61.Examples
public import CslibFrontier.Computability.QueryComplexity.AndOrTree.Randomized
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composed tree/DNF bounds and non-constant sub-functions (Sections 8–9)

This file formalizes Observation 32, Corollaries 33 and 34, the Section 9 addressing-function
lower bound on non-constant sub-function blocks, and concrete non-vacuity witnesses from
`lipics-mfcs-2026-61`.

## Main results

- `sensitivity_address_comp_andOrTree_le`, `randTreeSize_le_randTreeSize_composeFun_left`,
  `randTreeSize_le_randTreeSize_composeFun_right`, `log_randTreeSize_address_comp_andOrTree_le`:
  Observation 32.
- `log_detTreeSize_address_comp_andOrTree_le`, `corollary33_bound`: Corollary 33.
- `log_dnfSize_address_comp_andOrTree_le`, `corollary34_bound`: Corollary 34.
- `nonConstSubfunctionNumberLeAt_addressFun_ge`: Section 9 lower bound
  `∑ i ∈ Icc 1 (ℓ - k), (2 ^ k).choose i` on non-constant sub-function blocks of `ADDRESS_k`.
-/

public section

namespace Papers.lipics_mfcs_2026_61

open Finset Cslib Cslib.BitString Cslib.DecisionTree Cslib.QueryComplexity Convexity

/-! ## Observation 32: Sensitivity and randomized tree size of `ADDRESS_k ∘ T_{2m}` -/

/-- **Observation 32 (Part 1)**: `s(ADDRESS_k ∘ T_{2m}) ≤ (k + 1) * 2 ^ m`. -/
theorem sensitivity_address_comp_andOrTree_le (k m : ℕ) :
    sensitivity (composeFun (addressFun k) (andOrTreeFun (2 * m))) ≤ (k + 1) * 2 ^ m := by
  calc sensitivity (composeFun (addressFun k) (andOrTreeFun (2 * m)))
      ≤ sensitivity (addressFun k) * sensitivity (andOrTreeFun (2 * m)) :=
        sensitivity_composeFun_le _ _
    _ = (k + 1) * 2 ^ m := by rw [sensitivity_addressFun, sensitivity_andOrTreeFun_even]

/-- Prune a decision tree on `Fin (m * r)` to `Fin m` by substituting `u₀` for `false` blocks and
`u₁` for `true` blocks. -/
private def substBlocks {m r : ℕ} (u₀ u₁ : BitString r) :
    DecisionTree (Fin (m * r)) Bool → DecisionTree (Fin m) Bool
  | .leaf b => .leaf b
  | .node k l r' =>
    let ij := finProdFinEquiv.symm k
    match u₀ ij.2, u₁ ij.2 with
    | false, false => substBlocks u₀ u₁ l
    | true, true => substBlocks u₀ u₁ r'
    | false, true => .node ij.1 (substBlocks u₀ u₁ l) (substBlocks u₀ u₁ r')
    | true, false => .node ij.1 (substBlocks u₀ u₁ r') (substBlocks u₀ u₁ l)

private theorem leafCount_substBlocks_le {m r : ℕ} (u₀ u₁ : BitString r)
    (t : DecisionTree (Fin (m * r)) Bool) : (substBlocks u₀ u₁ t).leafCount ≤ t.leafCount := by
  induction t with
  | leaf _ => exact le_rfl
  | node k l r' ihl ihr =>
    unfold substBlocks
    dsimp only
    cases u₀ (finProdFinEquiv.symm k).2 <;> cases u₁ (finProdFinEquiv.symm k).2
    · exact ihl.trans (Nat.le_add_right _ _)
    · exact Nat.add_le_add ihl ihr
    · exact (Nat.add_le_add ihr ihl).trans (by rw [add_comm]; exact le_rfl)
    · exact ihr.trans (Nat.le_add_left _ _)

private theorem eval_substBlocks {m r : ℕ} (u₀ u₁ : BitString r)
    (t : DecisionTree (Fin (m * r)) Bool) (y : BitString m) :
    (substBlocks u₀ u₁ t).eval y =
      t.eval fun k =>
        let ij := finProdFinEquiv.symm k
        if y ij.1 then u₁ ij.2 else u₀ ij.2 := by
  induction t with
  | leaf _ => rfl
  | node k l r' ihl ihr =>
    unfold substBlocks
    dsimp only
    cases h0 : u₀ (finProdFinEquiv.symm k).2 <;> cases h1 : u₁ (finProdFinEquiv.symm k).2 <;>
      cases hy : y (finProdFinEquiv.symm k).1 <;>
      simp only [eval_node, h0, h1, hy, ↓reduceIte, Bool.false_eq_true,
        Bool.cond_false, Bool.cond_true, ihl, ihr]

/-- **Observation 32 (composition lower bound, left)**: if `g` is non-constant, then
`RSize_ε(f) ≤ RSize_ε(f ∘ g)`. -/
theorem randTreeSize_le_randTreeSize_composeFun_left {m r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {f : BooleanFunction m} {g : BooleanFunction r}
    (hg0 : ∃ u₀, g u₀ = false) (hg1 : ∃ u₁, g u₁ = true) :
    randTreeSize ε f ≤ randTreeSize ε (composeFun f g) := by
  obtain ⟨u₀, hu₀⟩ := hg0
  obtain ⟨u₁, hu₁⟩ := hg1
  refine le_randTreeSize hε fun μ hμ => ?_
  let μ' : RandomizedDecisionTree (Fin m) Bool := StdSimplex.map (substBlocks u₀ u₁) μ
  have hμ'_comp : μ'.Computes ε f := by
    intro y
    let x : BitString (m * r) := fun k =>
      let ij := finProdFinEquiv.symm k
      if y ij.1 then u₁ ij.2 else u₀ ij.2
    have hfx : composeFun f g x = f y := by
      rw [composeFun_apply]
      congr 1; funext i
      have hbi : getBlock x i = if y i then u₁ else u₀ := by
        funext j; rw [getBlock_apply]; dsimp only [x]; rw [Equiv.symm_apply_apply]
        split_ifs <;> rfl
      rw [hbi]
      cases y i <;> simp [hu₀, hu₁]
    rw [RandomizedDecisionTree.errorProb_eq_sum, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
    have hx := hμ x
    rw [RandomizedDecisionTree.errorProb_eq_sum, hfx] at hx
    refine le_trans ?_ hx
    refine Finset.sum_le_sum fun t _ => ?_
    dsimp only
    rw [eval_substBlocks u₀ u₁ t y]
  have hexp_le : expectedLeafCount μ' ≤ expectedLeafCount μ := by
    rw [expectedLeafCount_eq, expectedLeafCount_eq, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
    refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (μ.weights_nonneg t)
    exact_mod_cast leafCount_substBlocks_le u₀ u₁ t
  exact (randTreeSize_le_expectedLeafCount hμ'_comp).trans hexp_le

/-- Prune a decision tree on `Fin (m * r)` to `Fin r` by fixing all blocks except `i₀` to `x₀`. -/
private def restrictToBlock {m r : ℕ} (i₀ : Fin m) (x₀ : BitString (m * r)) :
    DecisionTree (Fin (m * r)) Bool → DecisionTree (Fin r) Bool
  | .leaf b => .leaf b
  | .node k l r' =>
    let ij := finProdFinEquiv.symm k
    if ij.1 = i₀ then .node ij.2 (restrictToBlock i₀ x₀ l) (restrictToBlock i₀ x₀ r')
    else if x₀ k then restrictToBlock i₀ x₀ r' else restrictToBlock i₀ x₀ l

private theorem leafCount_restrictToBlock_le {m r : ℕ} (i₀ : Fin m) (x₀ : BitString (m * r))
    (t : DecisionTree (Fin (m * r)) Bool) : (restrictToBlock i₀ x₀ t).leafCount ≤ t.leafCount := by
  induction t with
  | leaf _ => exact le_rfl
  | node k l r' ihl ihr =>
    unfold restrictToBlock
    dsimp only
    split_ifs
    · exact Nat.add_le_add ihl ihr
    · exact ihr.trans (Nat.le_add_left _ _)
    · exact ihl.trans (Nat.le_add_right _ _)

private theorem eval_restrictToBlock {m r : ℕ} (i₀ : Fin m) (x₀ : BitString (m * r))
    (t : DecisionTree (Fin (m * r)) Bool) (u : BitString r) :
    (restrictToBlock i₀ x₀ t).eval u =
      t.eval fun k =>
        let ij := finProdFinEquiv.symm k
        if ij.1 = i₀ then u ij.2 else x₀ k := by
  induction t with
  | leaf _ => rfl
  | node k l r' ihl ihr =>
    unfold restrictToBlock
    dsimp only
    split_ifs with h1 h2
    · simp only [eval_node, h1, ↓reduceIte]
      cases u (finProdFinEquiv.symm k).2 <;> simp [ihl, ihr]
    · simp only [eval_node, h1, ↓reduceIte, h2, Bool.cond_true]
      exact ihr
    · have h2' : x₀ k = false := Bool.eq_false_iff.mpr h2
      simp only [eval_node, h1, ↓reduceIte, h2', Bool.cond_false]
      exact ihl

/-- **Observation 32 (composition lower bound, right)**: if `f` has a sensitive coordinate and `g`
takes both Boolean values, then `RSize_ε(g) ≤ RSize_ε(f ∘ g)`. -/
theorem randTreeSize_le_randTreeSize_composeFun_right {m r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {f : BooleanFunction m} {g : BooleanFunction r}
    (hf : ∃ y₀ i₀, IsSensitiveCoord f y₀ i₀)
    (hg0 : ∃ u₀, g u₀ = false) (hg1 : ∃ u₁, g u₁ = true) :
    randTreeSize ε g ≤ randTreeSize ε (composeFun f g) := by
  obtain ⟨y₀, i₀, hsens⟩ := hf
  obtain ⟨u₀, hu₀⟩ := hg0
  obtain ⟨u₁, hu₁⟩ := hg1
  refine le_randTreeSize hε fun μ hμ => ?_
  let x₀ : BitString (m * r) := fun k =>
    let ij := finProdFinEquiv.symm k
    if y₀ ij.1 then u₁ ij.2 else u₀ ij.2
  let flipOut : Bool → Bool := if f (Function.update y₀ i₀ false) = false then id else (!·)
  have hflip_eq : ∀ b : Bool, flipOut (f (Function.update y₀ i₀ b)) = b := by
    intro b
    have hneq : f (Function.update y₀ i₀ false) ≠ f (Function.update y₀ i₀ true) := by
      cases hy : y₀ i₀
      · have h1 : Function.update y₀ i₀ false = y₀ := by
          funext i; by_cases h : i = i₀ <;> simp [h, hy]
        have h2 : Function.update y₀ i₀ true = Function.update y₀ i₀ (!y₀ i₀) := by simp [hy]
        rw [h1, h2]; exact Ne.symm hsens
      · have h1 : Function.update y₀ i₀ true = y₀ := by
          funext i; by_cases h : i = i₀ <;> simp [h, hy]
        have h2 : Function.update y₀ i₀ false = Function.update y₀ i₀ (!y₀ i₀) := by simp [hy]
        rw [h1, h2]; exact hsens
    cases h0 : f (Function.update y₀ i₀ false) <;> cases h1 : f (Function.update y₀ i₀ true) <;>
      cases b <;> simp_all [flipOut]
  let transform : DecisionTree (Fin (m * r)) Bool → DecisionTree (Fin r) Bool :=
    fun t => (restrictToBlock i₀ x₀ t).map flipOut
  let μ' : RandomizedDecisionTree (Fin r) Bool := StdSimplex.map transform μ
  have hμ'_comp : μ'.Computes ε g := by
    intro u
    let x : BitString (m * r) := fun k =>
      let ij := finProdFinEquiv.symm k
      if ij.1 = i₀ then u ij.2 else x₀ k
    have hfx : flipOut (composeFun f g x) = g u := by
      have hvec : (fun i => g (getBlock x i)) = Function.update y₀ i₀ (g u) := by
        funext i
        by_cases hi : i = i₀
        · subst hi
          have hbi : getBlock x i = u := by
            funext j; rw [getBlock_apply]; dsimp only [x]; rw [Equiv.symm_apply_apply]; simp
          rw [hbi, Function.update_self]
        · have hbi : getBlock x i = if y₀ i then u₁ else u₀ := by
            funext j; rw [getBlock_apply]; dsimp only [x, x₀]; rw [Equiv.symm_apply_apply]
            simp only [hi, ↓reduceIte]; split_ifs <;> rfl
          rw [hbi, Function.update_of_ne hi]
          cases y₀ i <;> simp [hu₀, hu₁]
      rw [composeFun_apply, hvec, hflip_eq]
    rw [RandomizedDecisionTree.errorProb_eq_sum, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
    have hx := hμ x
    rw [RandomizedDecisionTree.errorProb_eq_sum] at hx
    refine le_trans ?_ hx
    refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (μ.weights_nonneg t)
    have hev : (transform t).eval u = flipOut (t.eval x) := by
      simp [transform, eval_restrictToBlock, x]
    rw [hev, ← hfx]
    by_cases h : t.eval x = composeFun f g x
    · rw [h]; simp
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  have hexp_le : expectedLeafCount μ' ≤ expectedLeafCount μ := by
    rw [expectedLeafCount_eq, expectedLeafCount_eq, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
    refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (μ.weights_nonneg t)
    have hmap : ∀ (s : DecisionTree (Fin r) Bool), (s.map flipOut).leafCount = s.leafCount := by
      intro s; induction s with
      | leaf _ => rfl
      | node _ _ _ ihl ihr => simp [DecisionTree.map, leafCount, ihl, ihr]
    dsimp only [transform]
    rw [hmap]
    exact_mod_cast leafCount_restrictToBlock_le i₀ x₀ t
  exact (randTreeSize_le_expectedLeafCount hμ'_comp).trans hexp_le

/-- Truncate a decision tree at depth `d`, preserving leaves and replacing deeper nodes with
`.leaf false`. -/
private def truncateDepth {ι : Type*} : ℕ → DecisionTree ι Bool → DecisionTree ι Bool
  | _, .leaf b => .leaf b
  | 0, .node _ _ _ => .leaf false
  | d + 1, .node i l r => .node i (truncateDepth d l) (truncateDepth d r)

private theorem depth_truncateDepth_le {ι : Type*} :
    ∀ (d : ℕ) (t : DecisionTree ι Bool), (truncateDepth d t).depth ≤ d
  | _, .leaf _ => by simp [truncateDepth]
  | 0, .node _ _ _ => by simp [truncateDepth]
  | d + 1, .node _ l r => by
    simp only [truncateDepth, depth_node]
    have hl := depth_truncateDepth_le d l
    have hr := depth_truncateDepth_le d r
    omega

private theorem eval_truncateDepth_of_cost_le {ι : Type*} :
    ∀ {d : ℕ} {t : DecisionTree ι Bool} {x : ι → Bool},
      t.cost x ≤ d → (truncateDepth d t).eval x = t.eval x
  | _, .leaf _, _, _ => by simp [truncateDepth]
  | 0, .node _ _ _, _, h => by simp [DecisionTree.cost] at h
  | d + 1, .node i l r, x, h => by
    simp only [truncateDepth, eval_node]
    simp only [DecisionTree.cost, DecisionTree.weightedCost_node] at h
    cases hxi : x i
    · simp only [hxi, Bool.cond_false] at h ⊢
      exact eval_truncateDepth_of_cost_le (by change l.weightedCost (fun _ => 1) x ≤ d; omega)
    · simp only [hxi, Bool.cond_true] at h ⊢
      exact eval_truncateDepth_of_cost_le (by change r.weightedCost (fun _ => 1) x ≤ d; omega)

private theorem leafCount_mapQueries {ι κ β : Type*} (f : ι → κ) (t : DecisionTree ι β) :
    (t.mapQueries f).leafCount = t.leafCount := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ihl ihr => simp [DecisionTree.mapQueries, leafCount, ihl, ihr]

/-- Composed decision tree evaluating `ADDRESS_k ∘ g` using a single inner tree `t` for `g` on all
`k + 1` queried blocks. -/
private def addressCompTree (k r : ℕ) (t : DecisionTree (Fin r) Bool) :
    DecisionTree (Fin ((k + 2 ^ k) * r)) Bool :=
  (DecisionTree.seqFin fun i : Fin k =>
      t.mapQueries fun u => finProdFinEquiv (addrIdx k i, u)).bind
    fun a =>
      t.mapQueries fun u =>
        finProdFinEquiv (dataIdx k ⟨bitsToNat a, bitsToNat_lt a⟩, u)

private theorem leafCount_bind_le {ι β γ : Type*} (t : DecisionTree ι β) (f : β → DecisionTree ι γ)
    (B : ℕ) (hB : ∀ b, (f b).leafCount ≤ B) : (t.bind f).leafCount ≤ t.leafCount * B := by
  induction t with
  | leaf b => simpa [leafCount] using hB b
  | node _ l r' ihl ihr => simp only [node_bind, leafCount, add_mul]; exact Nat.add_le_add ihl ihr

private theorem leafCount_seqFin_le {ι β : Type*} {M : ℕ} :
    ∀ {s : ℕ} (us : Fin s → DecisionTree ι β),
      (∀ i, (us i).leafCount ≤ M) → (DecisionTree.seqFin us).leafCount ≤ M ^ s
  | 0, _, _ => by simp [DecisionTree.seqFin, leafCount]
  | s + 1, us, hus => by
    simp only [DecisionTree.seqFin, pow_succ']
    refine (leafCount_bind_le (us 0) _ (M ^ s) fun b => ?_).trans (Nat.mul_le_mul_right _ (hus 0))
    refine (leafCount_bind_le (DecisionTree.seqFin fun j => us j.succ) _ 1 fun _ => by
      simp [leafCount]).trans ?_
    simpa [mul_one] using leafCount_seqFin_le (fun j => us j.succ) (fun j => hus j.succ)

private theorem leafCount_addressCompTree_le {k r M : ℕ}
    (t : DecisionTree (Fin r) Bool) (hM : t.leafCount ≤ M) :
    (addressCompTree k r t).leafCount ≤ M ^ (k + 1) := by
  unfold addressCompTree
  rw [pow_succ]
  refine (leafCount_bind_le _ _ M fun a => ?_).trans (Nat.mul_le_mul_right M ?_)
  · rw [leafCount_mapQueries]; exact hM
  · refine leafCount_seqFin_le _ fun i => ?_
    rw [leafCount_mapQueries]; exact hM

/-- **Observation 32 (Part 2, upper bound)**:
`log₂(RSize_{1/3}(ADDRESS_k ∘ T_{2m})) ≤ 5 * (k + 1)^2 * (4^m)^(log₂ α)`
where `α = (1 + √33) / 4` (`NandTree.directionalRate`). -/
theorem log_randTreeSize_address_comp_andOrTree_le (k m : ℕ) :
    Real.logb 2 (randTreeSize (1 / 3) (composeFun (addressFun k) (andOrTreeFun (2 * m)))) ≤
      5 * ((k : ℝ) + 1) ^ 2 * ((4 : ℝ) ^ m) ^ Real.logb 2 NandTree.directionalRate := by
  classical
  set α := NandTree.directionalRate
  have hα_gt : (3 / 2 : ℝ) < α := NandTree.three_halves_lt_directionalRate
  have hα_lt : α < 7 / 4 := NandTree.directionalRate_lt_seven_fourths
  have hα_pos : (0 : ℝ) < α := by linarith
  have h4pow : ((4 : ℝ) ^ m) ^ Real.logb 2 α = α ^ (2 * m) := by
    have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
    rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hα_pos, Real.rpow_natCast]
  set E : ℝ := (α - 1 / 2) * α ^ (2 * m)
  have hE_ge1 : 1 ≤ E := by
    have h1 : (1 : ℝ) ≤ α - 1 / 2 := by linarith
    have h2 : (1 : ℝ) ≤ α ^ (2 * m) := one_le_pow₀ (by linarith)
    dsimp only [E]; nlinarith
  set d : ℕ := Nat.ceil (3 * ((k : ℝ) + 1) * E)
  have hd_ge : 3 * ((k : ℝ) + 1) * E ≤ (d : ℝ) := Nat.le_ceil _
  have hd_lt : (d : ℝ) < 3 * ((k : ℝ) + 1) * E + 1 := Nat.ceil_lt_add_one (by positivity)
  set μ₀ := NandTree.directional (2 * m)
  let toBase (t : DecisionTree (Fin (2 * m) → Bool) Bool) :
      DecisionTree (Fin (2 ^ (2 * m))) Bool :=
    t.dual.mapQueries (finTwoPowEquiv (2 * m)).symm
  let toTrunc (t : DecisionTree (Fin (2 * m) → Bool) Bool) :
      DecisionTree (Fin (2 ^ (2 * m))) Bool :=
    truncateDepth d (toBase t)
  -- Every `t ∈ μ₀.support` computes `nandTree (2 * m)` exactly, so `toBase t` computes `T_{2m}`.
  have hbase_eval : ∀ t ∈ μ₀.support, ∀ (u : BitString (2 ^ (2 * m))),
      (toBase t).eval u = andOrTreeFun (2 * m) u := by
    intro t ht u
    let z : (Fin (2 * m) → Bool) → Bool := fun p => !(u ((finTwoPowEquiv (2 * m)).symm p))
    have herr0 : μ₀.errorProb (nandTree (2 * m)) z ≤ 0 := NandTree.directional_computes (2 * m) z
    rw [RandomizedDecisionTree.errorProb_eq_sum] at herr0
    have hterm_le : μ₀.weights t * (if t.eval z = nandTree (2 * m) z then (0 : ℝ) else 1) ≤ 0 := by
      have hle := Finset.single_le_sum
        (f := fun s => μ₀.weights s * (if s.eval z = nandTree (2 * m) z then (0 : ℝ) else 1))
        (fun s _ => mul_nonneg (μ₀.weights_nonneg s) (by split_ifs <;> norm_num)) ht
      exact hle.trans herr0
    have hw_pos : 0 < μ₀.weights t := lt_of_le_of_ne (μ₀.weights_nonneg t)
      (Ne.symm (Finsupp.mem_support_iff.mp ht))
    have ht_eq : t.eval z = nandTree (2 * m) z := by
      by_contra hne
      rw [ite_eq_right hne, mul_one] at hterm_le
      linarith
    rw [andOrTreeFun_even_eq_andOrTree, andOrTree_eq_not_orAndTree, orAndTree_eq_nandTree]
    simp only [toBase, DecisionTree.eval_mapQueries, DecisionTree.eval_dual]
    exact congrArg (!·) ht_eq
  -- By Markov's inequality on `μ₀`, for every `u`, the weight of trees erring after truncation is
  -- at most `1 / (3 * (k + 1))`.
  have htrunc_err : ∀ (u : BitString (2 ^ (2 * m))),
      (∑ t ∈ μ₀.support,
        μ₀.weights t * (if (toTrunc t).eval u = andOrTreeFun (2 * m) u then (0 : ℝ) else 1)) ≤
        1 / (3 * ((k : ℝ) + 1)) := by
    intro u
    let z : (Fin (2 * m) → Bool) → Bool := fun p => !(u ((finTwoPowEquiv (2 * m)).symm p))
    have hcost_le : μ₀.expectedCost z ≤ E := NandTree.expectedCost_directional_le_rate (2 * m) z
    rw [RandomizedDecisionTree.expectedCost_eq_sum] at hcost_le
    have hmul_le : ((d : ℝ) + 1) *
        (∑ t ∈ μ₀.support,
          μ₀.weights t * (if (toTrunc t).eval u = andOrTreeFun (2 * m) u then (0 : ℝ) else 1)) ≤
        μ₀.weights.sum (fun t w => w * (t.cost z : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      by_cases heq : (toTrunc t).eval u = andOrTreeFun (2 * m) u
      · rw [ite_eq_left heq, mul_zero, mul_zero]
        exact mul_nonneg (μ₀.weights_nonneg t) (Nat.cast_nonneg _)
      · rw [ite_eq_right heq, mul_one]
        have hgt : d + 1 ≤ (toBase t).cost u := by
          by_contra hle
          push Not at hle
          exact heq ((eval_truncateDepth_of_cost_le (by omega)).trans (hbase_eval t ht u))
        have hcost_eq : (toBase t).cost u = t.cost z := by
          simp [toBase, DecisionTree.cost_mapQueries, DecisionTree.cost_dual, Function.comp_def, z]
        rw [hcost_eq] at hgt
        have hgt' : (d : ℝ) + 1 ≤ (t.cost z : ℝ) := by exact_mod_cast hgt
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hgt' (μ₀.weights_nonneg t)
    have h1 : ((d : ℝ) + 1) *
        (∑ t ∈ μ₀.support,
          μ₀.weights t * (if (toTrunc t).eval u = andOrTreeFun (2 * m) u then (0 : ℝ) else 1)) ≤
        E := hmul_le.trans hcost_le
    have hsum_nn : 0 ≤ ∑ t ∈ μ₀.support,
        μ₀.weights t * (if (toTrunc t).eval u = andOrTreeFun (2 * m) u then (0 : ℝ) else 1) :=
      Finset.sum_nonneg fun t _ => mul_nonneg (μ₀.weights_nonneg t) (by split_ifs <;> norm_num)
    have h2 : 3 * ((k : ℝ) + 1) * E ≤ (d : ℝ) + 1 := by linarith
    have h3 : (3 * ((k : ℝ) + 1) * E) *
        (∑ t ∈ μ₀.support,
          μ₀.weights t * (if (toTrunc t).eval u = andOrTreeFun (2 * m) u then (0 : ℝ) else 1)) ≤
        E := (mul_le_mul_of_nonneg_right h2 hsum_nn).trans h1
    have h4 : (3 * ((k : ℝ) + 1)) *
        (∑ t ∈ μ₀.support,
          μ₀.weights t * (if (toTrunc t).eval u = andOrTreeFun (2 * m) u then (0 : ℝ) else 1)) ≤
        1 := by nlinarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * ((k : ℝ) + 1))]
    linarith
  -- Map `μ₀` to a randomized decision tree for `ADDRESS_k ∘ T_{2m}` via `addressCompTree`.
  let fam (t : DecisionTree (Fin (2 * m) → Bool) Bool) :
      DecisionTree (Fin ((k + 2 ^ k) * 2 ^ (2 * m))) Bool :=
    addressCompTree k (2 ^ (2 * m)) (toTrunc t)
  let μ : RandomizedDecisionTree (Fin ((k + 2 ^ k) * 2 ^ (2 * m))) Bool := StdSimplex.map fam μ₀
  have hμ_comp : μ.Computes (1 / 3) (composeFun (addressFun k) (andOrTreeFun (2 * m))) := by
    intro x
    rw [RandomizedDecisionTree.errorProb_eq_sum, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
    let aTrue : BitString k := fun i => andOrTreeFun (2 * m) (getBlock x (addrIdx k i))
    let idx : Fin (k + 1) → Fin (k + 2 ^ k) := fun j =>
      if hj : j.1 < k then addrIdx k ⟨j.1, hj⟩
      else dataIdx k ⟨bitsToNat aTrue, bitsToNat_lt aTrue⟩
    -- Pointwise union bound for each `t ∈ μ₀.support`.
    have hpt : ∀ t,
        (if (fam t).eval x = composeFun (addressFun k) (andOrTreeFun (2 * m)) x
          then (0 : ℝ) else 1) ≤
        ∑ j : Fin (k + 1),
          if (toTrunc t).eval (getBlock x (idx j)) = andOrTreeFun (2 * m) (getBlock x (idx j))
          then (0 : ℝ) else 1 := by
      intro t
      by_cases hgood : ∀ j : Fin (k + 1),
          (toTrunc t).eval (getBlock x (idx j)) = andOrTreeFun (2 * m) (getBlock x (idx j))
      · have heval : (fam t).eval x = composeFun (addressFun k) (andOrTreeFun (2 * m)) x := by
          have ha_eq : (fun i : Fin k => ((toTrunc t).mapQueries
              fun u => finProdFinEquiv (addrIdx k i, u)).eval x) = aTrue := by
            funext i
            rw [DecisionTree.eval_mapQueries]
            have hcomp : (x ∘ fun u => finProdFinEquiv (addrIdx k i, u)) =
                getBlock x (addrIdx k i) := by
              funext u; rw [Function.comp_apply, getBlock_apply]
            rw [hcomp]
            have hj : idx ⟨i.1, by have := i.2; omega⟩ = addrIdx k i := by simp [idx, i.2]
            have hg := hgood ⟨i.1, by have := i.2; omega⟩
            rwa [hj] at hg
          dsimp only [fam, addressCompTree]
          rw [DecisionTree.eval_bind, DecisionTree.eval_seqFin, ha_eq, DecisionTree.eval_mapQueries]
          have hcomp :
              (x ∘ fun u => finProdFinEquiv (dataIdx k ⟨bitsToNat aTrue, bitsToNat_lt aTrue⟩, u)) =
                getBlock x (dataIdx k ⟨bitsToNat aTrue, bitsToNat_lt aTrue⟩) := by
            funext u; rw [Function.comp_apply, getBlock_apply]
          rw [hcomp]
          have hjk : idx ⟨k, by omega⟩ = dataIdx k ⟨bitsToNat aTrue, bitsToNat_lt aTrue⟩ := by
            simp [idx]
          have hgk := hgood ⟨k, by omega⟩
          rw [hjk] at hgk
          rw [hgk, composeFun_apply, addressFun_apply]
        rw [ite_eq_left heval]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      · push Not at hgood
        obtain ⟨j₀, hj₀⟩ := hgood
        have h1 : (1 : ℝ) ≤ ∑ j : Fin (k + 1),
            if (toTrunc t).eval (getBlock x (idx j)) = andOrTreeFun (2 * m) (getBlock x (idx j))
            then (0 : ℝ) else 1 := by
          have hle := Finset.single_le_sum
            (f := fun j : Fin (k + 1) =>
              if (toTrunc t).eval (getBlock x (idx j)) = andOrTreeFun (2 * m) (getBlock x (idx j))
              then (0 : ℝ) else 1)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j₀)
          rwa [ite_eq_right hj₀] at hle
        split_ifs
        · linarith
        · exact h1
    calc μ₀.weights.sum (fun t w =>
            w * (if (fam t).eval x = composeFun (addressFun k) (andOrTreeFun (2 * m)) x
              then (0 : ℝ) else 1))
        ≤ ∑ t ∈ μ₀.support, μ₀.weights t * ∑ j : Fin (k + 1),
            if (toTrunc t).eval (getBlock x (idx j)) = andOrTreeFun (2 * m) (getBlock x (idx j))
            then (0 : ℝ) else 1 :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hpt t) (μ₀.weights_nonneg t)
      _ = ∑ j : Fin (k + 1), ∑ t ∈ μ₀.support,
            μ₀.weights t * (if (toTrunc t).eval (getBlock x (idx j)) =
              andOrTreeFun (2 * m) (getBlock x (idx j)) then (0 : ℝ) else 1) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ _j : Fin (k + 1), 1 / (3 * ((k : ℝ) + 1)) :=
          Finset.sum_le_sum fun j _ => htrunc_err (getBlock x (idx j))
      _ = 1 / 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          push_cast; field_simp
  have hexp_le : expectedLeafCount μ ≤ (2 : ℝ) ^ ((k + 1) * d) := by
    rw [expectedLeafCount_eq, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
    calc μ₀.weights.sum (fun t w => w * ((fam t).leafCount : ℝ))
        ≤ μ₀.weights.sum (fun _ w => w * (2 : ℝ) ^ ((k + 1) * d)) := by
          refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (μ₀.weights_nonneg t)
          have hleaf : (fam t).leafCount ≤ (2 ^ d) ^ (k + 1) :=
            leafCount_addressCompTree_le (toTrunc t)
              ((toTrunc t).leafCount_le_two_pow_depth.trans
                (Nat.pow_le_pow_right (by omega) (depth_truncateDepth_le d _)))
          rw [← pow_mul, mul_comm d (k + 1)] at hleaf
          exact_mod_cast hleaf
      _ = (2 : ℝ) ^ ((k + 1) * d) := by rw [← Finsupp.sum_mul, μ₀.total, one_mul]
  have hR_le : randTreeSize (1 / 3) (composeFun (addressFun k) (andOrTreeFun (2 * m))) ≤
      (2 : ℝ) ^ ((k + 1) * d) :=
    (randTreeSize_le_expectedLeafCount hμ_comp).trans hexp_le
  have hR_pos : 0 < randTreeSize (1 / 3) (composeFun (addressFun k) (andOrTreeFun (2 * m))) :=
    lt_of_lt_of_le (by norm_num) (one_le_randTreeSize (by norm_num) _)
  rw [h4pow]
  calc Real.logb 2 (randTreeSize (1 / 3) (composeFun (addressFun k) (andOrTreeFun (2 * m))))
      ≤ Real.logb 2 ((2 : ℝ) ^ ((k + 1) * d)) :=
        Real.logb_le_logb_of_le (by norm_num) hR_pos hR_le
    _ = (((k + 1) * d : ℕ) : ℝ) * Real.logb 2 2 := Real.logb_pow _ _ _
    _ = ((k : ℝ) + 1) * (d : ℝ) := by
        rw [Real.logb_self_eq_one (by norm_num), mul_one]; push_cast; ring
    _ ≤ ((k : ℝ) + 1) * (3 * ((k : ℝ) + 1) * E + 1) := by nlinarith
    _ ≤ 5 * ((k : ℝ) + 1) ^ 2 * α ^ (2 * m) := by
        have h1 : (1 : ℝ) ≤ α ^ (2 * m) := one_le_pow₀ (by linarith)
        have h2 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hE_le : E ≤ (5 / 4) * α ^ (2 * m) := by
          dsimp only [E]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hsq : ((k : ℝ) + 1) ^ 2 ≥ (k : ℝ) + 1 := by nlinarith
        nlinarith

/-! ## Corollaries 33 and 34: Concrete sublinear exponents for `ADDRESS_k ∘ T_{2m}` -/

/-- Numerical upper bound `log₂((1 + √33) / 4) < 0.754`. -/
theorem logb_directionalRate_lt :
    Real.logb 2 NandTree.directionalRate < 754 / 1000 := by
  have hα_gt : (3 / 2 : ℝ) < NandTree.directionalRate := NandTree.three_halves_lt_directionalRate
  have hα_sq : 2 * NandTree.directionalRate ^ 2 = NandTree.directionalRate + 4 :=
    NandTree.two_mul_directionalRate_sq
  have hα_lt : NandTree.directionalRate < 16862 / 10000 := by nlinarith
  have hα_pos : 0 < NandTree.directionalRate := by linarith
  have hpow : (16862 / 10000 : ℝ) ^ (65 : ℕ) < (2 : ℝ) ^ (49 : ℕ) := by norm_num
  have hα_pow : NandTree.directionalRate ^ (65 : ℕ) < (2 : ℝ) ^ (49 : ℕ) :=
    (pow_lt_pow_left₀ hα_lt hα_pos.le (by omega)).trans hpow
  have hlog : Real.logb 2 (NandTree.directionalRate ^ (65 : ℕ)) <
      Real.logb 2 ((2 : ℝ) ^ (49 : ℕ)) :=
    Real.logb_lt_logb (by norm_num) (pow_pos hα_pos 65) hα_pow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  push_cast at hlog
  linarith

/-- Concrete exponent bound `(1 + 2 * log₂ α) / 3 < 0.836` for Corollaries 33 and 34. -/
theorem corollary_exponent_lt :
    (1 + 2 * Real.logb 2 NandTree.directionalRate) / 3 < 836 / 1000 := by
  linarith [logb_directionalRate_lt]

/-- **Corollary 33 (parametric form)**: Theorem 25 applied to `ADDRESS_k ∘ T_{2m}` gives
`log₂(DSize(ADDRESS_k ∘ T_{2m})) ≤ 325000000 * (k + 1)^6 * log₂(6(k+1)2^m + 2)^2 * log₂(N + 1) *
(4^m)^(1 + 2 log₂ α)` where `N = (k + 2^k) * 4^m`. -/
theorem log_detTreeSize_address_comp_andOrTree_le (k m : ℕ) :
    Real.logb 2 (detTreeSize (composeFun (addressFun k) (andOrTreeFun (2 * m)))) ≤
      325000000 * ((k : ℝ) + 1) ^ 6 *
        (Real.logb 2 (6 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) + 2)) ^ 2 *
        Real.logb 2 ((((k + 2 ^ k) * 2 ^ (2 * m) : ℕ) : ℝ) + 1) *
        ((4 : ℝ) ^ m) ^ (1 + 2 * Real.logb 2 NandTree.directionalRate) := by
  set f := composeFun (addressFun k) (andOrTreeFun (2 * m))
  have h25 := log_detTreeSize_le f
  have hs_le : (sensitivity f : ℝ) ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ m := by
    exact_mod_cast sensitivity_address_comp_andOrTree_le k m
  have hlogR_le := log_randTreeSize_address_comp_andOrTree_le k m
  have hs_nn : (0 : ℝ) ≤ (sensitivity f : ℝ) := Nat.cast_nonneg _
  have hlogS_nn : 0 ≤ Real.logb 2 (6 * (sensitivity f : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hlogS_le : Real.logb 2 (6 * (sensitivity f : ℝ) + 2) ≤
      Real.logb 2 (6 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hlogR_nn : 0 ≤ Real.logb 2 (randTreeSize (1 / 3) f) :=
    Real.logb_nonneg (by norm_num) (one_le_randTreeSize (by norm_num) f)
  have hlogN_nn : 0 ≤ Real.logb 2 ((((k + 2 ^ k) * 2 ^ (2 * m) : ℕ) : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) ((k + 2 ^ k) * 2 ^ (2 * m))])
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have hpow_comb : ((2 : ℝ) ^ m) ^ 2 * (((4 : ℝ) ^ m) ^ Real.logb 2 NandTree.directionalRate) ^ 2 =
      ((4 : ℝ) ^ m) ^ (1 + 2 * Real.logb 2 NandTree.directionalRate) := by
    have h2sq : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
    rw [h2sq, Real.rpow_add h4pos, Real.rpow_one,
      show (2 : ℝ) * Real.logb 2 NandTree.directionalRate =
        Real.logb 2 NandTree.directionalRate * (2 : ℕ) by push_cast; ring,
      Real.rpow_mul h4pos.le, Real.rpow_natCast]
  calc Real.logb 2 (detTreeSize f)
      ≤ 13000000 * (sensitivity f : ℝ) ^ 2 *
          (Real.logb 2 (6 * (sensitivity f : ℝ) + 2)) ^ 2 *
          (Real.logb 2 (randTreeSize (1 / 3) f)) ^ 2 *
          Real.logb 2 ((((k + 2 ^ k) * 2 ^ (2 * m) : ℕ) : ℝ) + 1) := h25
    _ ≤ 13000000 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) ^ 2 *
          (Real.logb 2 (6 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) + 2)) ^ 2 *
          (5 * ((k : ℝ) + 1) ^ 2 * ((4 : ℝ) ^ m) ^ Real.logb 2 NandTree.directionalRate) ^ 2 *
          Real.logb 2 ((((k + 2 ^ k) * 2 ^ (2 * m) : ℕ) : ℝ) + 1) := by
          gcongr
    _ = 325000000 * ((k : ℝ) + 1) ^ 6 *
          (Real.logb 2 (6 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) + 2)) ^ 2 *
          Real.logb 2 ((((k + 2 ^ k) * 2 ^ (2 * m) : ℕ) : ℝ) + 1) *
          (((2 : ℝ) ^ m) ^ 2 * (((4 : ℝ) ^ m) ^ Real.logb 2 NandTree.directionalRate) ^ 2) := by
          ring
    _ = 325000000 * ((k : ℝ) + 1) ^ 6 *
          (Real.logb 2 (6 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) + 2)) ^ 2 *
          Real.logb 2 ((((k + 2 ^ k) * 2 ^ (2 * m) : ℕ) : ℝ) + 1) *
          ((4 : ℝ) ^ m) ^ (1 + 2 * Real.logb 2 NandTree.directionalRate) := by
          rw [hpow_comb]

/-- **Corollary 33 (sublinear regime `t = 4^m ≤ N^(1/3)`)**: when `(4^m)^3 ≤ N`
(where `N = (k + 2^k) * 4^m`), the polynomial factor is at most `N ^ 0.836`. -/
theorem corollary33_bound (k m : ℕ)
    (hregime : ((4 : ℝ) ^ m) ^ 3 ≤ (((k + 2 ^ k) * 2 ^ (2 * m) : ℕ) : ℝ)) :
    Real.logb 2 (detTreeSize (composeFun (addressFun k) (andOrTreeFun (2 * m)))) ≤
      325000000 * ((k : ℝ) + 1) ^ 6 *
        (Real.logb 2 (6 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) + 2)) ^ 2 *
        Real.logb 2 ((((k + 2 ^ k) * 2 ^ (2 * m) : ℕ) : ℝ) + 1) *
        ((((k + 2 ^ k) * 2 ^ (2 * m) : ℕ) : ℝ)) ^ (836 / 1000 : ℝ) := by
  set N : ℝ := (((k + 2 ^ k) * 2 ^ (2 * m) : ℕ) : ℝ)
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hNge1 : (1 : ℝ) ≤ N := (one_le_pow₀ h4ge1).trans hregime
  have hlogα_nn : 0 ≤ Real.logb 2 NandTree.directionalRate :=
    Real.logb_nonneg (by norm_num) (by linarith [NandTree.three_halves_lt_directionalRate])
  have h4_le_N : (4 : ℝ) ^ m ≤ N ^ ((1 : ℝ) / 3) := by
    have h1 := Real.rpow_le_rpow (by positivity) hregime (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast ((4 : ℝ) ^ m) 3, ← Real.rpow_mul h4pos.le] at h1
    simpa using h1
  have hpow_le : ((4 : ℝ) ^ m) ^ (1 + 2 * Real.logb 2 NandTree.directionalRate) ≤
      N ^ (836 / 1000 : ℝ) := by
    calc ((4 : ℝ) ^ m) ^ (1 + 2 * Real.logb 2 NandTree.directionalRate)
        ≤ (N ^ ((1 : ℝ) / 3)) ^ (1 + 2 * Real.logb 2 NandTree.directionalRate) :=
          Real.rpow_le_rpow h4pos.le h4_le_N (by positivity)
      _ = N ^ ((1 + 2 * Real.logb 2 NandTree.directionalRate) / 3) := by
          rw [← Real.rpow_mul (by linarith)]; ring_nf
      _ ≤ N ^ (836 / 1000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNge1 corollary_exponent_lt.le
  have hpref_nn : 0 ≤ 325000000 * ((k : ℝ) + 1) ^ 6 *
      (Real.logb 2 (6 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) + 2)) ^ 2 *
      Real.logb 2 (N + 1) := by
    have h1 : 0 ≤ Real.logb 2 (N + 1) := Real.logb_nonneg (by norm_num) (by linarith)
    positivity
  exact (log_detTreeSize_address_comp_andOrTree_le k m).trans
    (mul_le_mul_of_nonneg_left hpow_le hpref_nn)

/-- **Corollary 34 (parametric form)**: Theorem 24 applied to `ADDRESS_k ∘ T_{2m}` gives
`log₂(DNFSize(ADDRESS_k ∘ T_{2m})) ≤ 12500 * (k + 1)^3 * log₂(6(k+1)2^m + 2) *
(4^m)^(1/2 + log₂ α)`. -/
theorem log_dnfSize_address_comp_andOrTree_le (k m : ℕ) :
    Real.logb 2 (dnfSize (composeFun (addressFun k) (andOrTreeFun (2 * m)))) ≤
      12500 * ((k : ℝ) + 1) ^ 3 *
        Real.logb 2 (6 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) + 2) *
        ((4 : ℝ) ^ m) ^ (1 / 2 + Real.logb 2 NandTree.directionalRate) := by
  set f := composeFun (addressFun k) (andOrTreeFun (2 * m))
  have h24 := log_dnfSize_le f
  have hs_le : (sensitivity f : ℝ) ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ m := by
    exact_mod_cast sensitivity_address_comp_andOrTree_le k m
  have hlogR_le := log_randTreeSize_address_comp_andOrTree_le k m
  have hs_nn : (0 : ℝ) ≤ (sensitivity f : ℝ) := Nat.cast_nonneg _
  have hlogS_nn : 0 ≤ Real.logb 2 (6 * (sensitivity f : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hlogS_le : Real.logb 2 (6 * (sensitivity f : ℝ) + 2) ≤
      Real.logb 2 (6 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hlogS'_nn : 0 ≤ Real.logb 2 (6 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) + 2) :=
    hlogS_nn.trans hlogS_le
  have hlogR_nn : 0 ≤ Real.logb 2 (randTreeSize (1 / 3) f) :=
    Real.logb_nonneg (by norm_num) (one_le_randTreeSize (by norm_num) f)
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have hpow_comb : (2 : ℝ) ^ m * ((4 : ℝ) ^ m) ^ Real.logb 2 NandTree.directionalRate =
      ((4 : ℝ) ^ m) ^ (1 / 2 + Real.logb 2 NandTree.directionalRate) := by
    have hhalf : ((4 : ℝ) ^ m) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ m := by
      rw [show (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ (2 : ℕ) by
          rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num,
        ← Real.rpow_natCast ((2 : ℝ) ^ m) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [Real.rpow_add h4pos, hhalf]
  calc Real.logb 2 (dnfSize f)
      ≤ 2500 * (sensitivity f : ℝ) * Real.logb 2 (6 * (sensitivity f : ℝ) + 2) *
          Real.logb 2 (randTreeSize (1 / 3) f) := h24
    _ ≤ 2500 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) *
          Real.logb 2 (6 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) + 2) *
          (5 * ((k : ℝ) + 1) ^ 2 * ((4 : ℝ) ^ m) ^ Real.logb 2 NandTree.directionalRate) := by
          have hmul1 : 2500 * (sensitivity f : ℝ) * Real.logb 2 (6 * (sensitivity f : ℝ) + 2) ≤
              2500 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) *
                Real.logb 2 (6 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) + 2) := by gcongr
          exact mul_le_mul hmul1 hlogR_le hlogR_nn (by positivity)
    _ = 12500 * ((k : ℝ) + 1) ^ 3 *
          Real.logb 2 (6 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) + 2) *
          ((2 : ℝ) ^ m * ((4 : ℝ) ^ m) ^ Real.logb 2 NandTree.directionalRate) := by ring
    _ = 12500 * ((k : ℝ) + 1) ^ 3 *
          Real.logb 2 (6 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) + 2) *
          ((4 : ℝ) ^ m) ^ (1 / 2 + Real.logb 2 NandTree.directionalRate) := by rw [hpow_comb]

/-- **Corollary 34 (sublinear regime `t = 4^m ≤ N^(2/3)`)**: when `(4^m)^3 ≤ N^2`
(where `N = (k + 2^k) * 4^m`), the polynomial factor is at most `N ^ 0.836`. -/
theorem corollary34_bound (k m : ℕ)
    (hregime : ((4 : ℝ) ^ m) ^ 3 ≤ (((k + 2 ^ k) * 2 ^ (2 * m) : ℕ) : ℝ) ^ 2) :
    Real.logb 2 (dnfSize (composeFun (addressFun k) (andOrTreeFun (2 * m)))) ≤
      12500 * ((k : ℝ) + 1) ^ 3 *
        Real.logb 2 (6 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) + 2) *
        ((((k + 2 ^ k) * 2 ^ (2 * m) : ℕ) : ℝ)) ^ (836 / 1000 : ℝ) := by
  set N : ℝ := (((k + 2 ^ k) * 2 ^ (2 * m) : ℕ) : ℝ)
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have hNge1 : (1 : ℝ) ≤ N := by
    have h1 : 1 ≤ (k + 2 ^ k) * 2 ^ (2 * m) :=
      Nat.mul_pos (by have := Nat.one_le_two_pow (n := k); omega) (Nat.pow_pos (by omega))
    dsimp only [N]
    exact_mod_cast h1
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogα_nn : 0 ≤ Real.logb 2 NandTree.directionalRate :=
    Real.logb_nonneg (by norm_num) (by linarith [NandTree.three_halves_lt_directionalRate])
  have h4_le_N : (4 : ℝ) ^ m ≤ N ^ ((2 : ℝ) / 3) := by
    have h1 := Real.rpow_le_rpow (by positivity) hregime (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast ((4 : ℝ) ^ m) 3, ← Real.rpow_mul h4pos.le,
      ← Real.rpow_natCast N 2, ← Real.rpow_mul hNpos.le] at h1
    norm_num at h1
    exact h1
  have hpow_le : ((4 : ℝ) ^ m) ^ (1 / 2 + Real.logb 2 NandTree.directionalRate) ≤
      N ^ (836 / 1000 : ℝ) := by
    calc ((4 : ℝ) ^ m) ^ (1 / 2 + Real.logb 2 NandTree.directionalRate)
        ≤ (N ^ ((2 : ℝ) / 3)) ^ (1 / 2 + Real.logb 2 NandTree.directionalRate) :=
          Real.rpow_le_rpow h4pos.le h4_le_N (by positivity)
      _ = N ^ ((1 + 2 * Real.logb 2 NandTree.directionalRate) / 3) := by
          rw [← Real.rpow_mul hNpos.le]; ring_nf
      _ ≤ N ^ (836 / 1000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNge1 corollary_exponent_lt.le
  have hpref_nn : 0 ≤ 12500 * ((k : ℝ) + 1) ^ 3 *
      Real.logb 2 (6 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) + 2) := by
    have h1 : 0 ≤ Real.logb 2 (6 * (((k : ℝ) + 1) * (2 : ℝ) ^ m) + 2) :=
      Real.logb_nonneg (by norm_num) (by
        have : (0 : ℝ) ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ m := by positivity
        linarith)
    positivity
  exact (log_dnfSize_address_comp_andOrTree_le k m).trans
    (mul_le_mul_of_nonneg_left hpow_le hpref_nn)

/-! ## Section 9: Non-constant sub-functions of `ADDRESS_k` -/

/-- **Section 9 lower bound**: For any `k`, any input `x ∈ {0, 1}^{k + 2^k}`, and any `ℓ > k`,
the number of blocks `B` of size `≤ ℓ` for which the restricted sub-function
`(ADDRESS_k)_{B, x}` is non-constant is at least `∑ i ∈ Icc 1 (ℓ - k), (2 ^ k).choose i`
(showing that unlike `Nbs_ℓ` and `Nbr_ℓ`, non-constant sub-function blocks cannot be bounded by
`(O(s))^ℓ` since `s(ADDRESS_k) = k + 1`). -/
theorem nonConstSubfunctionNumberLeAt_addressFun_ge (k ℓ : ℕ) (x : BitString (k + 2 ^ k))
    (hkl : k < ℓ) :
    ∑ i ∈ Finset.Icc 1 (ℓ - k), (2 ^ k).choose i ≤
      nonConstSubfunctionNumberLeAt (addressFun k) x ℓ := by
  classical
  let addrSet : Finset (Fin (k + 2 ^ k)) := (Finset.univ : Finset (Fin k)).image (addrIdx k)
  let dataSet : Finset (Fin (k + 2 ^ k)) := (Finset.univ : Finset (Fin (2 ^ k))).image (dataIdx k)
  have haddr_card : addrSet.card = k := by
    rw [Finset.card_image_of_injective _ fun i j he =>
      Fin.ext (by simpa [addrIdx_val] using congrArg Fin.val he)]
    simp
  have hdata_card : dataSet.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ fun i j he => Fin.ext (by
      have := congrArg Fin.val he; rw [dataIdx_val, dataIdx_val] at this; omega)]
    simp
  have hdisj : Disjoint addrSet dataSet := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp2
    have := congrArg Fin.val hj; rw [addrIdx_val, dataIdx_val] at this; have := i.2; omega
  let target : Finset (Block (k + 2 ^ k)) :=
    Finset.univ.filter fun B : Block (k + 2 ^ k) =>
      B.card ≤ ℓ ∧ IsNonConstSubfunctionBlock (addressFun k) x B
  let F : Finset (Block (k + 2 ^ k)) :=
    ((Finset.Icc 1 (ℓ - k)).biUnion fun i => dataSet.powersetCard i).image (fun Y => addrSet ∪ Y)
  have hF_sub : F ⊆ target := by
    intro B hB
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨i, hi, hYi⟩ := Finset.mem_biUnion.mp hY
    obtain ⟨hYsub, hYcard⟩ := Finset.mem_powersetCard.mp hYi
    obtain ⟨hi1, hile⟩ := Finset.mem_Icc.mp hi
    have hdisjY : Disjoint addrSet Y := Disjoint.mono_right hYsub hdisj
    have hBcard : (addrSet ∪ Y).card = k + i := by
      rw [Finset.card_union_of_disjoint hdisjY, haddr_card, hYcard]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩
    rw [isNonConstSubfunctionBlock_iff_exists_sensitive_subset]
    obtain ⟨p, hpY⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp (hYsub hpY)
    let y₀ : BitString (k + 2 ^ k) := fun q =>
      if hq : q.1 < k then natToBits k j₀.1 ⟨q.1, hq⟩
      else if q = dataIdx k j₀ then false else x q
    let y₁ : BitString (k + 2 ^ k) := fun q =>
      if hq : q.1 < k then natToBits k j₀.1 ⟨q.1, hq⟩
      else if q = dataIdx k j₀ then true else x q
    have haddr_y0 : bitsToNat (fun i : Fin k => y₀ (addrIdx k i)) = j₀.1 := by
      have h : (fun i : Fin k => y₀ (addrIdx k i)) = natToBits k j₀.1 := by
        funext i
        dsimp only [y₀]
        have hlt : (addrIdx k i).1 < k := by rw [addrIdx_val]; exact i.2
        rw [dite_eq_left hlt]
        congr 1; apply Fin.ext; exact addrIdx_val k i
      rw [h, bitsToNat_natToBits k j₀.1 j₀.2]
    have haddr_y1 : bitsToNat (fun i : Fin k => y₁ (addrIdx k i)) = j₀.1 := by
      have h : (fun i : Fin k => y₁ (addrIdx k i)) = natToBits k j₀.1 := by
        funext i
        dsimp only [y₁]
        have hlt : (addrIdx k i).1 < k := by rw [addrIdx_val]; exact i.2
        rw [dite_eq_left hlt]
        congr 1; apply Fin.ext; exact addrIdx_val k i
      rw [h, bitsToNat_natToBits k j₀.1 j₀.2]
    have hy0_val : addressFun k y₀ = false := by
      rw [addressFun_apply]
      simp_rw [haddr_y0]
      dsimp only [y₀]
      have hnot_lt : ¬ (dataIdx k j₀).1 < k := by rw [dataIdx_val]; omega
      rw [dite_eq_right hnot_lt, ite_eq_left rfl]
    have hy1_val : addressFun k y₁ = true := by
      rw [addressFun_apply]
      simp_rw [haddr_y1]
      dsimp only [y₁]
      have hnot_lt : ¬ (dataIdx k j₀).1 < k := by rw [dataIdx_val]; omega
      rw [dite_eq_right hnot_lt, ite_eq_left rfl]
    have hdiff_sub : ∀ (z : BitString (k + 2 ^ k)),
        (∀ q, q ∉ addrSet ∪ Y → z q = x q) → addressFun k z ≠ addressFun k x →
        ∃ B' ⊆ addrSet ∪ Y, IsSensitiveBlock (addressFun k) x B' := by
      intro z hagree hne
      let B' : Block (k + 2 ^ k) := Finset.univ.filter fun q => z q ≠ x q
      refine ⟨B', ?_, ?_⟩
      · intro q hq
        by_contra hnot
        exact (Finset.mem_filter.mp hq).2 (hagree q hnot)
      · have hflip : flipBlock B' x = z := by
          funext q
          by_cases hqz : z q = x q
          · have hnot : q ∉ B' := by simp [B', hqz]
            rw [flipBlock_apply_of_notMem hnot, hqz]
          · have hmem : q ∈ B' := by simp [B', hqz]
            rw [flipBlock_apply_of_mem hmem]
            cases hz : z q <;> cases hx : x q <;> simp_all
        rw [isSensitiveBlock_iff, hflip]
        exact hne
    have hagree0 : ∀ q, q ∉ addrSet ∪ Y → y₀ q = x q := by
      intro q hq
      have hnot_lt : ¬ q.1 < k := fun hlt =>
        hq (Finset.mem_union_left Y (Finset.mem_image.mpr
          ⟨⟨q.1, hlt⟩, Finset.mem_univ _, Fin.ext (addrIdx_val k ⟨q.1, hlt⟩)⟩))
      have hne_p : q ≠ dataIdx k j₀ := fun he =>
        hq (Finset.mem_union_right addrSet (he ▸ hpY))
      dsimp only [y₀]
      rw [dite_eq_right hnot_lt, ite_eq_right hne_p]
    have hagree1 : ∀ q, q ∉ addrSet ∪ Y → y₁ q = x q := by
      intro q hq
      have hnot_lt : ¬ q.1 < k := fun hlt =>
        hq (Finset.mem_union_left Y (Finset.mem_image.mpr
          ⟨⟨q.1, hlt⟩, Finset.mem_univ _, Fin.ext (addrIdx_val k ⟨q.1, hlt⟩)⟩))
      have hne_p : q ≠ dataIdx k j₀ := fun he =>
        hq (Finset.mem_union_right addrSet (he ▸ hpY))
      dsimp only [y₁]
      rw [dite_eq_right hnot_lt, ite_eq_right hne_p]
    cases hfx : addressFun k x
    · exact hdiff_sub y₁ hagree1 (by rw [hy1_val, hfx]; decide)
    · exact hdiff_sub y₀ hagree0 (by rw [hy0_val, hfx]; decide)
  have hinj : Set.InjOn (fun Y => addrSet ∪ Y)
      (((Finset.Icc 1 (ℓ - k)).biUnion fun i => dataSet.powersetCard i) :
        Set (Block (k + 2 ^ k))) := by
    intro Y₁ hY₁ Y₂ hY₂ heq
    obtain ⟨_, _, h1⟩ := Finset.mem_biUnion.mp hY₁
    obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hY₂
    have hd1 : Disjoint addrSet Y₁ := Disjoint.mono_right (Finset.mem_powersetCard.mp h1).1 hdisj
    have hd2 : Disjoint addrSet Y₂ := Disjoint.mono_right (Finset.mem_powersetCard.mp h2).1 hdisj
    have := congrArg (fun S => S \ addrSet) heq
    simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
  have hpw : ((Finset.Icc 1 (ℓ - k)) : Set ℕ).PairwiseDisjoint fun i => dataSet.powersetCard i := by
    intro i _ j _ hij
    change Disjoint (dataSet.powersetCard i) (dataSet.powersetCard j)
    rw [Finset.disjoint_left]
    intro Y hYi hYj
    exact hij ((Finset.mem_powersetCard.mp hYi).2.symm.trans (Finset.mem_powersetCard.mp hYj).2)
  calc ∑ i ∈ Finset.Icc 1 (ℓ - k), (2 ^ k).choose i
      = ∑ i ∈ Finset.Icc 1 (ℓ - k), (dataSet.powersetCard i).card := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_powersetCard, hdata_card]
    _ = ((Finset.Icc 1 (ℓ - k)).biUnion fun i => dataSet.powersetCard i).card :=
        (Finset.card_biUnion hpw).symm
    _ = F.card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ target.card := Finset.card_le_card hF_sub
    _ = nonConstSubfunctionNumberLeAt (addressFun k) x ℓ :=
        (nonConstSubfunctionNumberLeAt_eq_card _ _ _).symm

/-! ## Concrete non-vacuity witnesses -/

/-- Non-vacuity witness: `T_2` on 4 variables has sensitivity `2`, `ADDRESS_2` on 6 variables has
sensitivity `3`, and `ADDRESS_2 ∘ T_2` on 24 variables has sensitivity at most `6`. -/
theorem nonvacuity_witness_examples :
    sensitivity (andOrTreeFun 2) = 2 ∧
    sensitivity (addressFun 2) = 3 ∧
    sensitivity (composeFun (addressFun 2) (andOrTreeFun 2)) ≤ 6 :=
  ⟨by simpa using sensitivity_andOrTreeFun_even 1,
   sensitivity_addressFun 2,
   by simpa using sensitivity_address_comp_andOrTree_le 2 1⟩

/-- Non-vacuity witness for Theorem 5, Theorem 9, and parity separation at `n = 3`. -/
theorem nonvacuity_witness_parity :
    blockNumber (parity 3) = 3 ∧
    brickNumber (parity 3) = 7 ∧
    blockNumber (parity 3) ≤ (6 * sensitivity (parity 3)) ^ sensitivity (parity 3) :=
  ⟨blockNumber_parity 3, brickNumber_parity 3, blockNumber_le (parity 3)⟩

end Papers.lipics_mfcs_2026_61
