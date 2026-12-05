module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Mastropietro, Vyacheslav Kungurtsev,
   "Multistage Stochastic Programming for Rare Event Risk Mitigation in Power Systems
   Management", arXiv:2603.04734 (v2), https://arxiv.org/abs/2603.04734v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04734.FlemingViotRegeneration
public import Papers.arxiv_2603_04734.ScenarioTreeOptimization

/-!
# Rare-Event Branch Splitting, Mixture Wind Realizations, and Evaluation

Formalization of the Section 4.1, 4.3, and 4.4 rare-event branch-splitting scenario tree
(connecting `rareChangeLaw` from `FlemingViotRegeneration` with `TreeNode`), Eq. (6) mixture wind
realization model, greedy closest-scenario tree tracking (Section 4.3 item 1 footnote 1), Table 1
numerical consistency analysis, and an explicit 5-stage Benchmark vs. Biased witness for
`arXiv:2603.04734v2`.

## Main declarations

- `rareIncrement_ae_mem_rareSetExp`, `treeWindOfIncrements`, `splitBranchTree`,
  `splitBranchTree_childNode_normal`, `splitBranchTree_childNode_rare`, `mixtureIncrement`,
  `realizedWind`, `IsRareRealization`, `prob_isRareRealization_bernoulli`: node-dependent
  branch-splitting wind trees, rare-change sampling support via `rareChangeLaw`, Eq. (6) mixture
  wind model, and exact rare-realization probability $1 - (1 - q)^{H-1}$.
- `argminFin`, `trackedNode`, `trackedBranch`, `trackedScenario`, `scenarioPrefix_trackedScenario`,
  `trackedNode_optimal_step`, `trackedPlan_isFeasiblePlan`: greedy closest-scenario tree
  tracking (Section 4.3 item 1 footnote 1) and operational feasibility of tracked plans.
- `realizedDispatchPower`, `realizedPower_eq`, `unsatisfiedDemandAt`, `unsatisfiedDemandAt_pos_iff`,
  `hasUnsatisfiedDemand`, `hasUnsatisfiedDemand_iff_exists_unsatisfiedDemandAt`,
  `realizedTotalCost`, `evalAvgCost`, `evalFracUnsatisfied`, `evalUnsatisfiedDemandRatio`,
  `evalRareFracUnsatisfied`, `evalRareUnsatisfiedDemandRatio`, `table1_q5_unique_counts`,
  `table1_q10_unique_counts`, `table1_discrepancy`: realized dispatch metrics and exact consistency
  analysis of Table 1.
- `bmWindTree`, `biasedWindTree`, `bmPlan`, `biasedPlan`, `bmPlan_isTreeFeasible`,
  `biasedPlan_isTreeFeasible`, `bm_fails_on_rare`, `biased_satisfies_both`,
  `bm_cheaper_than_biased_on_normal`: concrete 5-stage witness demonstrating the Benchmark vs.
  Biased cost/robustness trade-off.

## Source correspondence

Anchored to `main_withbib.tex` (`arXiv:2603.04734v2`),
Sections 4.1, 4.3, and 4.4:
- Section 3 (line 197) and Section 4.1 (`\label{sec:scenario_generation}`, line 328):
  `treeWindOfIncrements`, `splitBranchTree`, `rareIncrement_ae_mem_rareSetExp`.
- Section 4.3: Eq. (6) (`\label{equ:wind_power_generation_model}`,
  line 373), rare-realization classification (line 397), greedy closest-node tracking (item 1
  footnote 1, line 409), and realized coal power dispatch (item 2, line 412).
- Section 4.4 (`\label{tab:results}`, Table 1 lines 490--541): Table 1 evaluation metrics and
  consistency analysis.
-/

public section

open MeasureTheory Filter Finset
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2603_04734

/-! ### 1. Rare-event branch splitting, mixture wind model, and greedy tree tracking -/

section BranchSplittingAndMixture

/-- Any draw `r` distributed according to `rareChangeLaw pHat` falls in `rareSetExp = (-∞, -3)`
almost surely. -/
theorem rareIncrement_ae_mem_rareSetExp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R : Ω → ℝ} {pHat : Fin 6 → ℝ} (hR : ProbabilityTheory.HasLaw R (rareChangeLaw pHat) μ) :
    ∀ᵐ ω ∂μ, R ω ∈ rareSetExp := by
  have hmem : ∀ᵐ x ∂rareChangeLaw pHat, x ∈ rareSetExp := by
    rw [ae_iff]
    exact rareChangeLaw_compl_rareSetExp pHat
  rw [← hR.map_eq] at hmem
  exact ae_of_ae_map hR.aemeasurable hmem

/-- Cumulative wind power at tree node `n` computed recursively from initial wind `W0` and
node-dependent branch-wise increment function `inc`. -/
def treeWindOfIncrementsAux {H B : ℕ}
    (inc : (n : TreeNode H B) → n.1.val + 1 < H → Fin B → ℝ) (W0 : ℝ) :
    ∀ h : ℕ, h < H → (Fin h → Fin B) → ℝ
  | 0, _, _ => W0
  | h + 1, hh, p =>
    let h_prev : h < H := Nat.lt_of_succ_lt hh
    let p_prev : Fin h → Fin B := fun i ↦ p i.castSucc
    treeWindOfIncrementsAux inc W0 h h_prev p_prev +
      inc ⟨⟨h, h_prev⟩, p_prev⟩ hh (p ⟨h, Nat.lt_succ_self h⟩)

/-- Wind power `W(n)` at every node `n : TreeNode H B` from root value `W0` and node-dependent
branch increments `inc`. -/
def treeWindOfIncrements {H B : ℕ} (W0 : ℝ)
    (inc : (n : TreeNode H B) → n.1.val + 1 < H → Fin B → ℝ)
    (n : TreeNode H B) : ℝ :=
  treeWindOfIncrementsAux inc W0 n.1.val n.1.isLt n.2

theorem treeWindOfIncrements_def {H B : ℕ} (W0 : ℝ)
    (inc : (n : TreeNode H B) → n.1.val + 1 < H → Fin B → ℝ)
    (n : TreeNode H B) :
    treeWindOfIncrements W0 inc n = treeWindOfIncrementsAux inc W0 n.1.val n.1.isLt n.2 := by
  rfl

@[simp]
theorem treeWindOfIncrements_root {H B : ℕ} (hH : 0 < H) (W0 : ℝ)
    (inc : (n : TreeNode H B) → n.1.val + 1 < H → Fin B → ℝ) :
    treeWindOfIncrements W0 inc (rootNode hH) = W0 := by
  rfl

@[simp]
theorem treeWindOfIncrements_childNode {H B : ℕ} (W0 : ℝ)
    (inc : (n : TreeNode H B) → n.1.val + 1 < H → Fin B → ℝ)
    (n : TreeNode H B) (hn : n.1.val + 1 < H) (b : Fin B) :
    treeWindOfIncrements W0 inc (childNode n hn b) =
      treeWindOfIncrements W0 inc n + inc n hn b := by
  rcases n with ⟨⟨k, hk⟩, p⟩
  rw [treeWindOfIncrements, treeWindOfIncrements, childNode_def]
  dsimp only [treeWindOfIncrementsAux]
  have hp : (fun i : Fin k ↦
      Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin B) p b i.castSucc) = p :=
    funext fun i ↦ Fin.snoc_castSucc (α := fun _ : Fin (k + 1) ↦ Fin B) b p i
  have hb : Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin B) p b ⟨k, Nat.lt_succ_self k⟩ = b :=
    Fin.snoc_last (α := fun _ : Fin (k + 1) ↦ Fin B) b p
  rw [hp, hb]

/-- 50/50 branch-splitting wind tree (Section 3, line 197; Section 4.1, line 328): `B` normal
branches (`b.val < B`, using `incNorm`) and `B` rare negative-change branches (`B ≤ b.val`, using
`incRare`), for `2 * B` total branches per node, allowing node- and path-dependent increments. -/
def splitBranchTree {H B : ℕ} (W0 : ℝ)
    (incNorm incRare : (n : TreeNode H (2 * B)) → n.1.val + 1 < H → Fin B → ℝ) :
    TreeNode H (2 * B) → ℝ :=
  treeWindOfIncrements W0 fun n hn (b : Fin (2 * B)) ↦
    if hb : b.val < B then incNorm n hn ⟨b.val, hb⟩
    else incRare n hn ⟨b.val - B, by omega⟩

theorem splitBranchTree_def {H B : ℕ} (W0 : ℝ)
    (incNorm incRare : (n : TreeNode H (2 * B)) → n.1.val + 1 < H → Fin B → ℝ)
    (n : TreeNode H (2 * B)) :
    splitBranchTree W0 incNorm incRare n =
      treeWindOfIncrements W0 (fun n hn (b : Fin (2 * B)) ↦
        if hb : b.val < B then incNorm n hn ⟨b.val, hb⟩
        else incRare n hn ⟨b.val - B, by omega⟩) n := by
  rfl

/-- Child update along a normal branch (`b.val < B`) in `splitBranchTree`. -/
theorem splitBranchTree_childNode_normal {H B : ℕ} (W0 : ℝ)
    (incNorm incRare : (n : TreeNode H (2 * B)) → n.1.val + 1 < H → Fin B → ℝ)
    (n : TreeNode H (2 * B)) (hn : n.1.val + 1 < H) (b : Fin (2 * B)) (hb : b.val < B) :
    splitBranchTree W0 incNorm incRare (childNode n hn b) =
      splitBranchTree W0 incNorm incRare n + incNorm n hn ⟨b.val, hb⟩ := by
  rw [splitBranchTree_def, splitBranchTree_def, treeWindOfIncrements_childNode]
  simp [hb]

/-- Child update along a rare negative-change branch (`B ≤ b.val`) in `splitBranchTree`. -/
theorem splitBranchTree_childNode_rare {H B : ℕ} (W0 : ℝ)
    (incNorm incRare : (n : TreeNode H (2 * B)) → n.1.val + 1 < H → Fin B → ℝ)
    (n : TreeNode H (2 * B)) (hn : n.1.val + 1 < H) (b : Fin (2 * B)) (hb : B ≤ b.val) :
    splitBranchTree W0 incNorm incRare (childNode n hn b) =
      splitBranchTree W0 incNorm incRare n + incRare n hn ⟨b.val - B, by omega⟩ := by
  rw [splitBranchTree_def, splitBranchTree_def, treeWindOfIncrements_childNode]
  simp [show ¬ b.val < B by omega]

/-- Mixture wind-change increment at stage `h` (Section 4.3, Eq. (6), line 373):
`Z_h 1_{J_h = 0} + R_h 1_{J_h = 1}`. -/
def mixtureIncrement {H : ℕ} (Z R : ℕ → ℝ) (J : Fin (H - 1) → Bool) (h : ℕ) : ℝ :=
  if hlt : h < H - 1 then if J ⟨h, hlt⟩ then R (h + 1) else Z (h + 1) else 0

/-- Realized wind-power process `Y_h` (Section 4.3, Eq. (6), line 373) starting from `Y_0 = W0`.
-/
def realizedWind {H : ℕ} (W0 : ℝ) (Z R : ℕ → ℝ) (J : Fin (H - 1) → Bool) : ℕ → ℝ
  | 0 => W0
  | h + 1 => realizedWind W0 Z R J h + mixtureIncrement Z R J h

@[simp]
theorem realizedWind_zero {H : ℕ} (W0 : ℝ) (Z R : ℕ → ℝ) (J : Fin (H - 1) → Bool) :
    realizedWind W0 Z R J 0 = W0 := by
  rfl

/-- Stepwise recurrence for `realizedWind`: at stage `h < H - 1`, wind changes by `R (h + 1)`
when `J h = true` and `Z (h + 1)` otherwise. -/
theorem realizedWind_succ {H : ℕ} (W0 : ℝ) (Z R : ℕ → ℝ) (J : Fin (H - 1) → Bool)
    {h : ℕ} (hh : h < H - 1) :
    realizedWind W0 Z R J (h + 1) =
      realizedWind W0 Z R J h + (if J ⟨h, hh⟩ then R (h + 1) else Z (h + 1)) := by
  simp [realizedWind, mixtureIncrement, hh]

/-- A wind realization is classified as "rare" iff `J_h = true` for at least one transition stage
`h : Fin (H - 1)` (Section 4.3, line 397). -/
def IsRareRealization (H : ℕ) (J : Fin (H - 1) → Bool) : Prop :=
  ∃ h : Fin (H - 1), J h = true

theorem isRareRealization_def (H : ℕ) (J : Fin (H - 1) → Bool) :
    IsRareRealization H J ↔ ∃ h : Fin (H - 1), J h = true :=
  Iff.rfl

@[simp, grind =]
theorem isRareRealization_iff (H : ℕ) (J : Fin (H - 1) → Bool) :
    IsRareRealization H J ↔ ∃ h : Fin (H - 1), J h = true :=
  Iff.rfl

/-- Under independent `Bernoulli(q)` jumps across the `H - 1` transitions, the probability of a
rare realization equals `1 - (1 - q) ^ (H - 1)`. -/
theorem prob_isRareRealization_bernoulli (H : ℕ) (q : unitInterval) :
    (Measure.pi (fun _ : Fin (H - 1) ↦
        ProbabilityTheory.bernoulliMeasure true false q)).real
      {J : Fin (H - 1) → Bool | IsRareRealization H J} =
      1 - (1 - (q : ℝ)) ^ (H - 1) := by
  let P := ProbabilityTheory.bernoulliMeasure true false q
  let μ := Measure.pi (fun _ : Fin (H - 1) ↦ P)
  let R : Set (Fin (H - 1) → Bool) := {J | IsRareRealization H J}
  have hcompl_eq : Rᶜ = Set.univ.pi fun _ : Fin (H - 1) ↦ ({false} : Set Bool) := by
    ext J
    simp only [R, Set.mem_compl_iff, Set.mem_ofPred_eq, isRareRealization_iff, not_exists,
      Bool.not_eq_true, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff, forall_true_left]
  have hmeas_c : MeasurableSet Rᶜ := by
    rw [hcompl_eq]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton false
  have hP_false : P.real {false} = 1 - (q : ℝ) := by
    simp [P]
  have hvol_c : μ.real Rᶜ = (1 - (q : ℝ)) ^ (H - 1) := by
    rw [hcompl_eq, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
      ENNReal.toReal_pow, ← measureReal_def, hP_false]
  have hle1 : μ Rᶜ ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  change μ.real R = 1 - (1 - (q : ℝ)) ^ (H - 1)
  have hR_eq : R = (Rᶜ)ᶜ := (compl_compl R).symm
  rw [hR_eq, measureReal_def, measure_compl hmeas_c (measure_ne_top μ Rᶜ), measure_univ,
    ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one, ← measureReal_def,
    hvol_c]

/-- Prefix minimizer recursion over indices `0..m` of `f : Fin (B + 1) → ℝ`. -/
noncomputable def argminAux {B : ℕ} (f : Fin (B + 1) → ℝ) : (m : ℕ) → m ≤ B → Fin (B + 1)
  | 0, _ => 0
  | m + 1, hm =>
    let prev := argminAux f m (Nat.le_of_succ_le hm)
    let cur : Fin (B + 1) := ⟨m + 1, Nat.lt_succ_of_le hm⟩
    if f cur < f prev then cur else prev

private lemma argminAux_le {B : ℕ} (f : Fin (B + 1) → ℝ) (m : ℕ) (hm : m ≤ B)
    (b : Fin (B + 1)) (hb : b.val ≤ m) : f (argminAux f m hm) ≤ f b := by
  induction m with
  | zero =>
    have hb0 : b = 0 := Fin.ext (Nat.le_zero.mp hb)
    subst hb0
    simp [argminAux]
  | succ m ih =>
    simp only [argminAux]
    rcases Nat.lt_or_eq_of_le hb with hlt | heq
    · have ihb := ih (Nat.le_of_succ_le hm) (Nat.lt_succ_iff.mp hlt)
      split_ifs with hc <;> linarith
    · have hcur : b = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := Fin.ext heq
      rw [hcur]
      split_ifs with hc <;> linarith

/-- Deterministic minimizer over `Fin (B + 1)` (smallest index achieving the minimum). -/
noncomputable def argminFin {B : ℕ} (f : Fin (B + 1) → ℝ) : Fin (B + 1) :=
  argminAux f B le_rfl

/-- `argminFin f` achieves a value no larger than any `f b`. -/
theorem argminFin_le {B : ℕ} (f : Fin (B + 1) → ℝ) (b : Fin (B + 1)) :
    f (argminFin f) ≤ f b :=
  argminAux_le f B le_rfl b (Nat.lt_succ_iff.mp b.isLt)

/-- Uniqueness of `argminFin f` at a strict global minimizer `b₀`. -/
theorem argminFin_eq_of_lt {B : ℕ} {f : Fin (B + 1) → ℝ} {b₀ : Fin (B + 1)}
    (h : ∀ b ≠ b₀, f b₀ < f b) : argminFin f = b₀ := by
  by_contra hne
  have h1 := argminFin_le f b₀
  have h2 := h (argminFin f) hne
  linarith

/-- Recursive helper defining the greedily tracked tree node at stage `h < H`. -/
noncomputable def trackedNodeAux {H B : ℕ} (Y : Fin H → ℝ) (W : TreeNode H (B + 1) → ℝ) :
    ∀ h : ℕ, h < H → TreeNode H (B + 1)
  | 0, hh => rootNode hh
  | h + 1, hh =>
    let par := trackedNodeAux Y W h (Nat.lt_of_succ_lt hh)
    if hpar : par.1.val + 1 < H then
      let b := argminFin (fun b : Fin (B + 1) ↦ |Y ⟨h + 1, hh⟩ - W (childNode par hpar b)|)
      childNode par hpar b
    else
      rootNode (by omega)

private lemma trackedNodeAux_stage {H B : ℕ} (Y : Fin H → ℝ) (W : TreeNode H (B + 1) → ℝ)
    (h : ℕ) (hh : h < H) : (trackedNodeAux Y W h hh).1.val = h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [trackedNodeAux]
    have hpar : (trackedNodeAux Y W h (Nat.lt_of_succ_lt hh)).1.val + 1 < H := by
      rw [ih (Nat.lt_of_succ_lt hh)]
      exact hh
    simp only [hpar, ↓reduceDIte, childNode_fst]
    exact congrArg (· + 1) (ih (Nat.lt_of_succ_lt hh))

/-- Greedy closest-scenario node `n_h` (Section 4.3 item 1 footnote 1, line 409): recursively
selects among the children of `n_{h-1}` the node minimizing `|Y_h - W(n)|`. -/
noncomputable def trackedNode {H B : ℕ} (Y : Fin H → ℝ) (W : TreeNode H (B + 1) → ℝ) (h : Fin H) :
    TreeNode H (B + 1) :=
  trackedNodeAux Y W h.val h.isLt

@[simp]
theorem trackedNode_stage {H B : ℕ} (Y : Fin H → ℝ) (W : TreeNode H (B + 1) → ℝ) (h : Fin H) :
    (trackedNode Y W h).1 = h :=
  Fin.ext (trackedNodeAux_stage Y W h.val h.isLt)

@[simp]
theorem trackedNode_zero {H B : ℕ} (hH : 0 < H) (Y : Fin H → ℝ) (W : TreeNode H (B + 1) → ℝ) :
    trackedNode Y W ⟨0, hH⟩ = rootNode hH := by
  rfl

/-- Helper selecting the greedy child branch index at transition `h → h + 1`. -/
noncomputable def trackedBranchAux {H B : ℕ} (Y : Fin H → ℝ) (W : TreeNode H (B + 1) → ℝ)
    (h : ℕ) (hh : h + 1 < H) : Fin (B + 1) :=
  let n := trackedNodeAux Y W h (Nat.lt_of_succ_lt hh)
  let hpar : n.1.val + 1 < H := by rw [trackedNodeAux_stage]; exact hh
  argminFin (fun b : Fin (B + 1) ↦ |Y ⟨h + 1, hh⟩ - W (childNode n hpar b)|)

/-- Closest child branch selected at stage `h` (`h + 1 < H`) during greedy tree tracking. -/
noncomputable def trackedBranch {H B : ℕ} (Y : Fin H → ℝ) (W : TreeNode H (B + 1) → ℝ)
    (h : Fin (H - 1)) : Fin (B + 1) :=
  trackedBranchAux Y W h.val (by omega)

/-- Full scenario leaf traced out by greedy closest-node tracking. -/
noncomputable def trackedScenario {H B : ℕ} (Y : Fin H → ℝ) (W : TreeNode H (B + 1) → ℝ) :
    Scenario H (B + 1) :=
  trackedBranch Y W

/-- Stepwise recurrence for `trackedNode` as `childNode` of the previous tracked node along
`trackedBranch`. -/
theorem trackedNode_succ {H B : ℕ} (Y : Fin H → ℝ) (W : TreeNode H (B + 1) → ℝ)
    {h : ℕ} (h1 : h + 1 < H) :
    trackedNode Y W ⟨h + 1, h1⟩ =
      childNode (trackedNode Y W ⟨h, Nat.lt_of_succ_lt h1⟩)
        (by rw [trackedNode_stage]; exact h1) (trackedBranch Y W ⟨h, by omega⟩) := by
  dsimp only [trackedNode, trackedNodeAux, trackedBranch, trackedBranchAux]
  have hpar : (trackedNodeAux Y W h (Nat.lt_of_succ_lt h1)).1.val + 1 < H := by
    rw [trackedNodeAux_stage]; exact h1
  rw [dite_eq_left hpar]

/-- Coherence between `trackedNode` and `scenarioPrefix (trackedScenario Y W)`. -/
theorem scenarioPrefix_trackedScenario {H B : ℕ} (Y : Fin H → ℝ) (W : TreeNode H (B + 1) → ℝ)
    (h : Fin H) : scenarioPrefix (trackedScenario Y W) h = trackedNode Y W h := by
  rcases h with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hsucc := scenarioPrefix_succ (trackedScenario Y W) hk
    have hih := ih (Nat.lt_of_succ_lt hk)
    rw [hsucc, trackedNode_succ Y W hk]
    simp only [trackedScenario]
    congr 1

/-- Stepwise optimality of greedy tree tracking (Section 4.3 item 1 footnote 1, line 409): at
every stage `h + 1`, `trackedNode Y W ⟨h + 1, h1⟩` minimizes `|Y (h + 1) - W c|` over all
children `c` of `trackedNode Y W ⟨h, _⟩`. -/
theorem trackedNode_optimal_step {H B : ℕ} (Y : Fin H → ℝ) (W : TreeNode H (B + 1) → ℝ)
    {h : ℕ} (h1 : h + 1 < H) (b : Fin (B + 1)) :
    let hn : (trackedNode Y W ⟨h, Nat.lt_of_succ_lt h1⟩).1.val + 1 < H := by
      rw [trackedNode_stage]; exact h1
    |Y ⟨h + 1, h1⟩ - W (trackedNode Y W ⟨h + 1, h1⟩)| ≤
      |Y ⟨h + 1, h1⟩ - W (childNode (trackedNode Y W ⟨h, Nat.lt_of_succ_lt h1⟩) hn b)| := by
  dsimp only
  rw [trackedNode_succ Y W h1]
  exact argminFin_le
    (fun b' : Fin (B + 1) ↦ |Y ⟨h + 1, h1⟩ - W (childNode (trackedNode Y W ⟨h, _⟩) _ b')|) b

/-- Any operationally feasible scenario-tree decision yields an `IsFeasiblePlan` along the
greedily tracked node sequence. -/
theorem trackedPlan_isFeasiblePlan {H B : ℕ} (x : TreeNode H (B + 1) → Fin 4 → ℝ)
    (hx : TreeBinary x ∧ TreeSingleState x ∧ TreeTemporal x)
    (Y : Fin H → ℝ) (W : TreeNode H (B + 1) → ℝ) :
    IsFeasiblePlan (fun h : Fin H ↦ x (trackedNode Y W h)) := by
  have heq : (fun h : Fin H ↦ x (trackedNode Y W h)) =
      planOfTree x (trackedScenario Y W) := by
    ext h j
    rw [planOfTree_apply, scenarioPrefix_trackedScenario]
  rw [heq]
  exact (tree_operational_iff_forall_scenario (Nat.succ_pos B) x).mp hx (trackedScenario Y W)

end BranchSplittingAndMixture

/-! ### 2. Realized dispatch, evaluation metrics, Table 1 discrepancy, and witness -/

section EvaluationAndTable1

/-- Realized coal power dispatch formula in Section 4.3 item 2 (line 412): nonzero only when
operating (`x3 = 1`), where it equals `coalPower pMax D Y = min pMax (max (D - Y) 0)`. -/
def realizedDispatchPower (pMax D Y x3 : ℝ) : ℝ :=
  coalPower pMax D Y * x3

theorem realizedDispatchPower_def (pMax D Y x3 : ℝ) :
    realizedDispatchPower pMax D Y x3 = coalPower pMax D Y * x3 := by
  rfl

/-- Unconditional equivalence between `realizedDispatchPower` (Section 4.3 item 2, line 412) and
`coalPower pMax D Y * x3` (i.e. `min pMax (max (D - Y) 0) * x3`). -/
theorem realizedPower_eq (pMax D Y x3 : ℝ) :
    realizedDispatchPower pMax D Y x3 = coalPower pMax D Y * x3 := by
  rfl

/-- Stagewise unsatisfied power demand `max (D - Y - p) 0`. -/
def unsatisfiedDemandAt (pMax D Y x3 : ℝ) : ℝ :=
  max (D - Y - realizedDispatchPower pMax D Y x3) 0

/-- Stagewise unsatisfied demand `unsatisfiedDemandAt` is strictly positive iff realized coal power
falls strictly below the net shortfall `D - Y`. -/
theorem unsatisfiedDemandAt_pos_iff (pMax D Y x3 : ℝ) :
    0 < unsatisfiedDemandAt pMax D Y x3 ↔ coalPower pMax D Y * x3 < D - Y := by
  rw [unsatisfiedDemandAt, realizedDispatchPower]
  simp only [lt_max_iff, lt_self_iff_false, or_false, sub_pos]

/-- Predicate asserting that realization `Y` experiences strictly positive unsatisfied demand at
some stage under operating indicator `x3`. -/
def hasUnsatisfiedDemand {H : ℕ} (pMax : ℝ) (D Y x3 : Fin H → ℝ) : Prop :=
  ∃ h : Fin H, coalPower pMax (D h) (Y h) * x3 h < D h - Y h

theorem hasUnsatisfiedDemand_def {H : ℕ} (pMax : ℝ) (D Y x3 : Fin H → ℝ) :
    hasUnsatisfiedDemand pMax D Y x3 ↔ ∃ h : Fin H, coalPower pMax (D h) (Y h) * x3 h < D h - Y h :=
  Iff.rfl

@[simp, grind =]
theorem hasUnsatisfiedDemand_iff {H : ℕ} (pMax : ℝ) (D Y x3 : Fin H → ℝ) :
    hasUnsatisfiedDemand pMax D Y x3 ↔ ∃ h : Fin H, coalPower pMax (D h) (Y h) * x3 h < D h - Y h :=
  Iff.rfl

/-- Equivalence between `hasUnsatisfiedDemand` and existence of a stage with strictly positive
`unsatisfiedDemandAt`. -/
theorem hasUnsatisfiedDemand_iff_exists_unsatisfiedDemandAt {H : ℕ} (pMax : ℝ)
    (D Y x3 : Fin H → ℝ) :
    hasUnsatisfiedDemand pMax D Y x3 ↔
      ∃ h : Fin H, 0 < unsatisfiedDemandAt pMax (D h) (Y h) (x3 h) := by
  simp only [hasUnsatisfiedDemand_iff, unsatisfiedDemandAt_pos_iff]

/-- Realized total coal operational cost over `H` stages. -/
def realizedTotalCost {H : ℕ} (c2 c3 c4 c pMax : ℝ) (D Y : Fin H → ℝ) (x : Fin H → Fin 4 → ℝ) :
    ℝ :=
  ∑ h : Fin H, stageCost c2 c3 c4 c pMax (x h) (D h) (Y h)

theorem realizedTotalCost_def {H : ℕ} (c2 c3 c4 c pMax : ℝ) (D Y : Fin H → ℝ)
    (x : Fin H → Fin 4 → ℝ) :
    realizedTotalCost c2 c3 c4 c pMax D Y x =
      ∑ h : Fin H, stageCost c2 c3 c4 c pMax (x h) (D h) (Y h) := by
  rfl

/-- Row 1 of Table 1: average observed cost across `n` realizations. -/
noncomputable def evalAvgCost {n : ℕ} (cost : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, cost i

/-- Row 2 of Table 1: fraction of `n` realizations with some unsatisfied demand. -/
noncomputable def evalFracUnsatisfied {n : ℕ} (hasUnsat : Fin n → Bool) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, if hasUnsat i then (1 : ℝ) else 0

/-- Row 3 of Table 1: fraction of total demand unsatisfied across all `n` realizations. -/
noncomputable def evalUnsatisfiedDemandRatio {n : ℕ} (unsat tot : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, unsat i) / (∑ i : Fin n, tot i)

/-- Row 4 of Table 1: fraction of `rare` realizations with some unsatisfied demand. -/
noncomputable def evalRareFracUnsatisfied {n : ℕ} (isRare hasUnsat : Fin n → Bool) : ℝ :=
  (∑ i : Fin n, if isRare i && hasUnsat i then (1 : ℝ) else 0) /
    (∑ i : Fin n, if isRare i then (1 : ℝ) else 0)

/-- Row 5 of Table 1: fraction of demand unsatisfied across `rare` realizations. -/
noncomputable def evalRareUnsatisfiedDemandRatio {n : ℕ} (isRare : Fin n → Bool)
    (unsat tot : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, if isRare i then unsat i else 0) /
    (∑ i : Fin n, if isRare i then tot i else 0)

/-- Exact count identification for Table 1 at `q = 5%` (`n = 100, n_r = 19`):
`6 / 100 = 6.0%` and `6 / 19 ≈ 31.6%` (`31.55% ≤ 6/19 ≤ 31.65%`), with `0` normal failures. -/
theorem table1_q5_unique_counts (k_all k_rare : ℕ)
    (hrow2 : (k_all : ℝ) / 100 = 6 / 100)
    (hrow4_lo : (3155 : ℝ) / 10000 ≤ (k_rare : ℝ) / 19)
    (hrow4_hi : (k_rare : ℝ) / 19 ≤ 3165 / 10000) :
    k_all = 6 ∧ k_rare = 6 := by
  have hk_all : k_all = 6 := by exact_mod_cast (by linarith : (k_all : ℝ) = 6)
  have hk_rare : k_rare = 6 := by
    have h1 : (59945 : ℝ) / 10000 ≤ (k_rare : ℝ) := by linarith
    have h2 : (k_rare : ℝ) ≤ 60135 / 10000 := by linarith
    have hlt : 5 < k_rare := by
      by_contra hle5
      have : (k_rare : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_not_lt hle5
      linarith [h1]
    have hgt : k_rare < 7 := by
      by_contra hge7
      have : (7 : ℝ) ≤ k_rare := by exact_mod_cast Nat.le_of_not_lt hge7
      linarith [h2]
    omega
  exact ⟨hk_all, hk_rare⟩

/-- Exact count identification for Table 1 at `q = 10%` (`n = 100, n_r = 36`):
`13 / 100 = 13.0%` and `13 / 36 ≈ 36.1%` (`36.05% ≤ 13/36 ≤ 36.15%`), with `0` normal failures. -/
theorem table1_q10_unique_counts (k_all k_rare : ℕ)
    (hrow2 : (k_all : ℝ) / 100 = 13 / 100)
    (hrow4_lo : (3605 : ℝ) / 10000 ≤ (k_rare : ℝ) / 36)
    (hrow4_hi : (k_rare : ℝ) / 36 ≤ 3615 / 10000) :
    k_all = 13 ∧ k_rare = 13 := by
  have hk_all : k_all = 13 := by exact_mod_cast (by linarith : (k_all : ℝ) = 13)
  have hk_rare : k_rare = 13 := by
    have h1 : (12978 : ℝ) / 1000 ≤ (k_rare : ℝ) := by linarith
    have h2 : (k_rare : ℝ) ≤ 13014 / 1000 := by linarith
    have hlt : 12 < k_rare := by
      by_contra hle12
      have : (k_rare : ℝ) ≤ 12 := by exact_mod_cast Nat.le_of_not_lt hle12
      linarith [h1]
    have hgt : k_rare < 14 := by
      by_contra hge14
      have : (14 : ℝ) ≤ k_rare := by exact_mod_cast Nat.le_of_not_lt hge14
      linarith [h2]
    omega
  exact ⟨hk_all, hk_rare⟩

/-- Structural identity linking Table 1 rows 3 and 5 when all normal realizations satisfy demand
(`unsat i = 0` whenever `isRare i = false`) and per-realization total demand `D_tot > 0` is
constant (`tot i = D_tot`): `row3 = (n_r / n) * row5`. -/
theorem table1_unconditional_ratio_of_no_normal_shortfall {n : ℕ} (hn : 0 < n)
    (isRare : Fin n → Bool) (unsat : Fin n → ℝ) (D_tot : ℝ) (hD : 0 < D_tot)
    (hno_norm : ∀ i : Fin n, isRare i = false → unsat i = 0)
    (hnr : 0 < (∑ i : Fin n, if isRare i then (1 : ℝ) else 0)) :
    evalUnsatisfiedDemandRatio unsat (fun _ ↦ D_tot) =
      ((∑ i : Fin n, if isRare i then (1 : ℝ) else 0) / (n : ℝ)) *
        evalRareUnsatisfiedDemandRatio isRare unsat (fun _ ↦ D_tot) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_unsat : ∑ i : Fin n, unsat i = ∑ i : Fin n, if isRare i then unsat i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hr : isRare i
    · simp [hno_norm i hr]
    · simp
  have hsum_tot_all : ∑ _i : Fin n, D_tot = (n : ℝ) * D_tot := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_tot_rare : (∑ i : Fin n, if isRare i then D_tot else 0) =
      (∑ i : Fin n, if isRare i then (1 : ℝ) else 0) * D_tot := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by cases isRare i <;> simp
  rw [evalUnsatisfiedDemandRatio, evalRareUnsatisfiedDemandRatio, hsum_unsat, hsum_tot_all,
    hsum_tot_rare]
  field_simp [hn_ne, hD.ne', hnr.ne']

/-- **Table 1 discrepancy witness** (Section 4.4, Table 1 lines 490--541): when `n = 100`, all
`k_all = k_rare` unsatisfied realizations are rare (`unsat i = 0` on normal realizations), and
total demand per realization is a positive constant `D_tot`, the unconditional ratio
`(n_r / 100) * row5` disagrees with Table 1's reported pairs `(row3 = 23.7%, row5 = 24.6%)` at
`q = 5%` (`n_r = 19`) and `(row3 = 30.4%, row5 = 30.6%)` at `q = 10%` (`n_r = 36`). -/
theorem table1_discrepancy {n : ℕ} (hn : n = 100) (isRare : Fin n → Bool) (unsat : Fin n → ℝ)
    (D_tot : ℝ) (hD : 0 < D_tot)
    (hno_norm : ∀ i : Fin n, isRare i = false → unsat i = 0) :
    let r3 := evalUnsatisfiedDemandRatio unsat (fun _ ↦ D_tot)
    let r5 := evalRareUnsatisfiedDemandRatio isRare unsat (fun _ ↦ D_tot)
    ((∑ i : Fin n, if isRare i then (1 : ℝ) else 0) = 19 →
      (r5 ∈ Set.Icc (2455 / 10000 : ℝ) (2465 / 10000) →
        r3 ∉ Set.Icc (2365 / 10000 : ℝ) (2375 / 10000))) ∧
    ((∑ i : Fin n, if isRare i then (1 : ℝ) else 0) = 36 →
      (r5 ∈ Set.Icc (3055 / 10000 : ℝ) (3065 / 10000) →
        r3 ∉ Set.Icc (3035 / 10000 : ℝ) (3045 / 10000))) := by
  subst hn
  have hrel : 0 < (∑ i : Fin 100, if isRare i then (1 : ℝ) else 0) →
      evalUnsatisfiedDemandRatio unsat (fun _ ↦ D_tot) =
        ((∑ i : Fin 100, if isRare i then (1 : ℝ) else 0) / 100) *
          evalRareUnsatisfiedDemandRatio isRare unsat (fun _ ↦ D_tot) := fun hpos ↦ by
    simpa using table1_unconditional_ratio_of_no_normal_shortfall (by norm_num) isRare unsat
      D_tot hD hno_norm hpos
  refine ⟨fun h19 ⟨_, hr5_hi⟩ ⟨hr3_lo, _⟩ ↦ ?_,
    fun h36 ⟨_, hr5_hi⟩ ⟨hr3_lo, _⟩ ↦ ?_⟩
  · have hpos : 0 < (∑ i : Fin 100, if isRare i then (1 : ℝ) else 0) := by linarith
    have heq := hrel hpos
    rw [h19] at heq
    linarith
  · have hpos : 0 < (∑ i : Fin 100, if isRare i then (1 : ℝ) else 0) := by linarith
    have heq := hrel hpos
    rw [h36] at heq
    linarith

/-! ### 3. Explicit 5-stage Benchmark vs. Biased scenario-tree trade-off witness -/

/-- Constant paper demand `D = 6` GW across all nodes. -/
def paperDemand (H B : ℕ) : TreeNode H B → ℝ := fun _ ↦ 6

/-- Explicit 5-stage, 2-branch Benchmark wind tree (`W0 = 10`): normal branches keep `W ≥ 6`
(`b = 0` increments `+0`, `b = 1` increments `-1`). -/
def bmWindTree : TreeNode 5 2 → ℝ :=
  treeWindOfIncrements 10 fun _ _ b ↦ if b = 0 then 0 else -1

/-- Explicit 5-stage, 2-branch Biased wind tree (`W0 = 10`): lower branch (`b = 0`) is normal
(`0`), while upper branch (`b = 1`) models a rare wind drop (`-5` GW). -/
def biasedWindTree : TreeNode 5 2 → ℝ :=
  splitBranchTree (B := 1) 10 (fun _ _ _ ↦ 0) (fun _ _ _ ↦ -5)

/-- Benchmark tree optimal plan under `bmWindTree`: stays `idle` everywhere since `W ≥ 6 = D`
on every tree node. -/
def bmPlan : TreeNode 5 2 → Fin 4 → ℝ :=
  fun _ ↦ CoalState.idle.indicator

/-- Biased tree feasible plan under `biasedWindTree`: starts at the root node (`h = 0`) and
operates for `h ≥ 1`. -/
def biasedPlan : TreeNode 5 2 → Fin 4 → ℝ :=
  fun n ↦ (if n.1.val = 0 then CoalState.starting else CoalState.operating).indicator

/-- Across the 5-stage Benchmark wind tree `bmWindTree`, wind power never falls below `6` GW. -/
lemma bmWindTree_ge_six (n : TreeNode 5 2) : 6 ≤ bmWindTree n := by
  rcases n with ⟨⟨h, hh⟩, p⟩
  have haux : ∀ (k : ℕ) (hk : k < 5) (q : Fin k → Fin 2),
      (10 - (k : ℝ)) ≤ treeWindOfIncrementsAux (fun _ _ b ↦ if b = 0 then (0 : ℝ) else -1)
        10 k hk q := by
    intro k hk q
    induction k with
    | zero => simp [treeWindOfIncrementsAux]
    | succ k ih =>
      have hk' := ih (Nat.lt_of_succ_lt hk) (fun i ↦ q i.castSucc)
      change _ ≤ treeWindOfIncrementsAux _ 10 k (Nat.lt_of_succ_lt hk) (fun i ↦ q i.castSucc) +
        (if q ⟨k, Nat.lt_succ_self k⟩ = 0 then (0 : ℝ) else -1)
      split_ifs <;> push_cast <;> linarith
  have h1 := haux h hh p
  have h5 : (h : ℝ) ≤ 4 := by
    have : h ≤ 4 := by omega
    exact_mod_cast this
  change (10 - (h : ℝ)) ≤ bmWindTree ⟨⟨h, hh⟩, p⟩ at h1
  linarith

/-- `bmPlan` is `IsTreeFeasible` on `bmWindTree` at `pMax = 400`, `D = 6`. -/
theorem bmPlan_isTreeFeasible :
    IsTreeFeasible 5 2 400 (paperDemand 5 2) bmWindTree bmPlan := by
  refine ⟨fun _ ↦ CoalState.idle.indicator_binary, fun _ ↦ CoalState.idle.sum_indicator_eq_one,
    fun n hn b ↦ ?_, fun n ↦ ?_⟩
  · simp [bmPlan, CoalState.indicator_apply]
  · have hW : 6 ≤ bmWindTree n := bmWindTree_ge_six n
    have hpow0 : coalPower 400 (paperDemand 5 2 n) (bmWindTree n) = 0 := by
      rw [coalPower_def, paperDemand]
      have : max (6 - bmWindTree n) 0 = 0 := max_eq_right (by linarith)
      rw [this]
      norm_num
    rw [hpow0]
    simp

/-- `biasedPlan` is `IsTreeFeasible` on `biasedWindTree` at `pMax = 400`, `D = 6`. -/
theorem biasedPlan_isTreeFeasible :
    IsTreeFeasible 5 2 400 (paperDemand 5 2) biasedWindTree biasedPlan := by
  refine ⟨fun n ↦ by dsimp [biasedPlan]; split_ifs <;> exact CoalState.indicator_binary _,
    fun n ↦ by dsimp [biasedPlan]; split_ifs <;> exact CoalState.sum_indicator_eq_one _,
    fun n hn b ↦ ?_, fun n ↦ ?_⟩
  · dsimp only [biasedPlan]
    rcases Nat.eq_zero_or_pos n.1.val with h0 | hpos
    · simp [h0]
    · simp [show n.1.val ≠ 0 by omega]
  · rcases Nat.eq_zero_or_pos n.1.val with h0 | hpos
    · have hn0 : n = rootNode (by omega) :=
        treeNode_ext (Fin.ext h0) fun i hm _ ↦ (by exfalso; omega)
      rw [hn0, biasedWindTree, splitBranchTree, treeWindOfIncrements_root]
      simp [coalPower_def, paperDemand]
      norm_num
    · have hx2 : biasedPlan n 2 = 1 := by simp [biasedPlan, show n.1.val ≠ 0 by omega]
      rw [hx2, mul_one]

/-- Normal realization (`Y_h = 10` for all `h`). -/
def normalRealization : Fin 5 → ℝ := fun h ↦
  realizedWind (H := 5) 10 (fun _ ↦ 0) (fun _ ↦ -5) (fun _ ↦ false) h.val

/-- Rare realization (`J_0 = true`, dropping by `-5` at stage `1` to `Y_1 = 5 < 6`). -/
def rareRealization : Fin 5 → ℝ := fun h ↦
  realizedWind (H := 5) 10 (fun _ ↦ 0) (fun _ ↦ -5) (fun k ↦ k == 0) h.val

@[simp]
lemma normalRealization_apply (h : Fin 5) : normalRealization h = 10 := by
  fin_cases h <;> simp [normalRealization, realizedWind, mixtureIncrement]

@[simp]
lemma rareRealization_zero : rareRealization 0 = 10 := by
  simp [rareRealization]

@[simp]
lemma rareRealization_one : rareRealization 1 = 5 := by
  simp only [rareRealization, realizedWind, mixtureIncrement]
  norm_num

/-- On `rareRealization`, the Benchmark plan `bmPlan` has strictly positive unsatisfied demand
because the plant remains idle (`x^3 = 0`) at stage `1` when wind drops to `5 < 6`. -/
theorem bm_fails_on_rare :
    hasUnsatisfiedDemand 400 (fun _ ↦ 6) rareRealization
      (fun h ↦ bmPlan (trackedNode rareRealization bmWindTree h) 2) := by
  refine ⟨1, ?_⟩
  have hx : bmPlan (trackedNode rareRealization bmWindTree 1) 2 = 0 := by
    simp [bmPlan]
  change coalPower 400 6 (rareRealization 1) *
    bmPlan (trackedNode rareRealization bmWindTree 1) 2 < 6 - rareRealization 1
  rw [hx, mul_zero, rareRealization_one]
  norm_num

/-- On both `normalRealization` and `rareRealization`, `biasedPlan` tracks feasible decisions and
incurs zero unsatisfied demand across all 5 stages. -/
theorem biased_satisfies_both :
    (¬ hasUnsatisfiedDemand 400 (fun _ ↦ 6) normalRealization
      (fun h ↦ biasedPlan (trackedNode normalRealization biasedWindTree h) 2)) ∧
    (¬ hasUnsatisfiedDemand 400 (fun _ ↦ 6) rareRealization
      (fun h ↦ biasedPlan (trackedNode rareRealization biasedWindTree h) 2)) := by
  have hsat : ∀ (Y : Fin 5 → ℝ), Y 0 = 10 → (∀ h : Fin 5, 6 - Y h ≤ 400) →
      ¬ hasUnsatisfiedDemand 400 (fun _ ↦ 6) Y
        (fun h ↦ biasedPlan (trackedNode Y biasedWindTree h) 2) := by
    intro Y hY0 hcap ⟨h, hlt⟩
    rcases Fin.eq_zero_or_eq_succ h with rfl | ⟨k, rfl⟩
    · rw [hY0] at hlt
      have h0 : 0 ≤ coalPower 400 6 10 * biasedPlan (trackedNode Y biasedWindTree 0) 2 := by
        rw [coalPower_def]
        simp [biasedPlan]
      linarith
    · have hx2 : biasedPlan (trackedNode Y biasedWindTree k.succ) 2 = 1 := by
        simp [biasedPlan]
      change coalPower 400 6 (Y k.succ) * biasedPlan (trackedNode Y biasedWindTree k.succ) 2 <
        6 - Y k.succ at hlt
      rw [hx2, mul_one] at hlt
      exact not_lt_of_ge (sub_le_coalPower (hcap k.succ) (by norm_num)) hlt
  have hnorm_cap : ∀ h : Fin 5, 6 - normalRealization h ≤ 400 := fun h ↦ by
    rw [normalRealization_apply]
    norm_num
  have hrare_cap : ∀ h : Fin 5, 6 - rareRealization h ≤ 400 := fun h ↦ by
    fin_cases h <;> simp [rareRealization, realizedWind, mixtureIncrement] <;> norm_num
  exact ⟨hsat normalRealization (normalRealization_apply 0) hnorm_cap,
    hsat rareRealization rareRealization_zero hrare_cap⟩

/-- Benchmark vs. Biased cost trade-off on `normalRealization` under the paper's cost parameters
(`c2 = 3, c3 = 5, c4 = 2, c = 20, pMax = 400`): `bmPlan` has cost `0 < 23` incurred by
`biasedPlan`, while failing on `rareRealization`. -/
theorem bm_cheaper_than_biased_on_normal :
    realizedTotalCost 3 5 2 20 400 (fun _ ↦ 6) normalRealization
        (fun h ↦ bmPlan (trackedNode normalRealization bmWindTree h)) = 0 ∧
      realizedTotalCost 3 5 2 20 400 (fun _ ↦ 6) normalRealization
        (fun h ↦ biasedPlan (trackedNode normalRealization biasedWindTree h)) = 23 := by
  have hbm : ∀ h : Fin 5, bmPlan (trackedNode normalRealization bmWindTree h) =
      CoalState.idle.indicator := fun _ ↦ rfl
  have hbi0 : biasedPlan (trackedNode normalRealization biasedWindTree 0) =
      CoalState.starting.indicator := by
    simp [biasedPlan]
  have hbi_succ : ∀ k : Fin 4, biasedPlan (trackedNode normalRealization biasedWindTree k.succ) =
      CoalState.operating.indicator := fun k ↦ by
    simp [biasedPlan]
  refine ⟨?_, ?_⟩
  · simp [realizedTotalCost, hbm]
  · simp only [realizedTotalCost, Fin.sum_univ_five]
    change stageCost 3 5 2 20 400 (biasedPlan (trackedNode normalRealization biasedWindTree 0)) 6
          (normalRealization 0) +
        stageCost 3 5 2 20 400
          (biasedPlan (trackedNode normalRealization biasedWindTree (0 : Fin 4).succ)) 6
          (normalRealization 1) +
        stageCost 3 5 2 20 400
          (biasedPlan (trackedNode normalRealization biasedWindTree (1 : Fin 4).succ)) 6
          (normalRealization 2) +
        stageCost 3 5 2 20 400
          (biasedPlan (trackedNode normalRealization biasedWindTree (2 : Fin 4).succ)) 6
          (normalRealization 3) +
        stageCost 3 5 2 20 400
          (biasedPlan (trackedNode normalRealization biasedWindTree (3 : Fin 4).succ)) 6
          (normalRealization 4) = 23
    rw [hbi0, hbi_succ 0, hbi_succ 1, hbi_succ 2, hbi_succ 3]
    simp only [normalRealization_apply, stageCost_starting, stageCost_operating]
    have hpow : coalPower 400 6 10 = 0 := by
      rw [coalPower_def]
      norm_num
    rw [hpow]
    norm_num

end EvaluationAndTable1

end Papers.arxiv_2603_04734
