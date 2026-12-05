module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Kilby, Sevvandi Kandanaarachchi,
   Matthew J. Morgan, Amy M. Paten, Mariana Velasque, Andrew C. Warden, Juan P. Molina Ortiz, "A
   Combinatorial Optimisation Approach to Multi-factorial Gap-filling in Genome-scale Metabolic
   Models (GEMs)", arXiv:2604.25233v1, https://arxiv.org/abs/2604.25233v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25233.GapFillFormulations

/-!
# Multi-Factorial Metabolic Gap-Filling: Sequential Baselines

Formalization of the single-medium sequential gap-filling reference baselines (`MIP-Seq` and
`LP-Seq`), trajectory existence, monotonicity and cost-lock-in invariants, order dependence, and
false-positive growth pathology for Kilby, Kandanaarachchi, Morgan, Paten, Velasque, Warden, and
Molina Ortiz, *A Combinatorial Optimisation Approach to Multi-factorial Gap-filling in Genome-scale
Metabolic Models (GEMs)* (`arXiv:2604.25233`).

## Main declarations

- **Sequential cost and reaction updates**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.seqLockInCost`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.seqInitialCost`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.seqStepCostUpdate`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.seqFinalReactions`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.geneIndicated_subset_seqFinalReactions`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsGrowthScoreSorted`.
- **`MIP-Seq` and `LP-Seq` trajectories**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsMipSeqStep`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsMipSeqTrajectory`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsLpSeqStep`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsLpSeqTrajectory`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsMipSeqTrajectory.sels_mono`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsMipSeqTrajectory.cost_eq_lockIn_of_mem`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsMipSeqTrajectory.cost_eq_one_of_geneIndicated`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsLpSeqTrajectory.sels_mono`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsLpSeqTrajectory.cost_eq_lockIn_of_mem`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsLpSeqTrajectory.cost_eq_one_of_geneIndicated`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsLpSeqTrajectory.cost_nonneg`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_isMipSeqTrajectory_of_stoich_neg`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_isLpSeqTrajectory_of_stoich_neg`.
- **Order-dependence witnesses**: `Papers.arxiv_2604_25233.MetabolicGapFill.seqOrderStoich`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.seqOrderNet`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.seqOrderMedia`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_mipSeq_order_dependence`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_lpSeq_order_dependence`.
- **False-positive growth witness**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.seqFalsePosStoich`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.seqFalsePosNet`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.seqFalsePosMedia`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_seq_falsePositive_growth`.

## Source correspondence (`main.tex`)

- Sec. 7.1 (`\label{sec:seq}`): `seqLockInCost`, `seqInitialCost`, `seqStepCostUpdate`,
  `seqFinalReactions`, `IsGrowthScoreSorted`.
- Sec. 7.2 (`\label{sec:mipseq}`): `IsMipSeqStep`, `IsMipSeqTrajectory`,
  `exists_isMipSeqTrajectory_of_stoich_neg`, `exists_mipSeq_order_dependence`.
- Sec. 7.3 (`\label{sec:lpseq}`): `IsLpSeqStep`, `IsLpSeqTrajectory`,
  `exists_isLpSeqTrajectory_of_stoich_neg`, `exists_lpSeq_order_dependence`.
- Sec. 1 and Sec. 7.1–7.3 (`order-dependent`, `false positive growth`):
  `exists_mipSeq_order_dependence`, `exists_lpSeq_order_dependence`,
  `exists_seq_falsePositive_growth`.
-/

@[expose] public section

namespace Papers.arxiv_2604_25233

namespace MetabolicGapFill

/-! ### Sequential gap-filling baselines (`MIP-Seq` and `LP-Seq`) -/

section SequentialBaselines
variable {M R : Type*}

/-- Lock-in cost `1.01` assigned to newly selected non-gene-indicated reactions in `MIP-Seq` and
`LP-Seq`. -/
noncomputable def seqLockInCost : ℝ := 101 / 100
lemma seqLockInCost_def : seqLockInCost = 101 / 100 := rfl
/-- The sequential lock-in cost `1.01` is strictly positive. -/
theorem seqLockInCost_pos : 0 < seqLockInCost := by norm_num [seqLockInCost_def]
/-- The sequential lock-in cost `1.01` strictly exceeds unit cost `1`. -/
theorem one_lt_seqLockInCost : 1 < seqLockInCost := by norm_num [seqLockInCost_def]

/-- Initial reaction costs for sequential gap-filling: `1` on gene-indicated reactions and
`net.taxCost i` otherwise. -/
noncomputable def seqInitialCost (net : MetabolicNetwork M R) (i : R) : ℝ :=
  @ite ℝ (net.geneIndicated i) (Classical.propDecidable _) 1 (net.taxCost i)
lemma seqInitialCost_def (net : MetabolicNetwork M R) (i : R) : seqInitialCost net i =
    @ite ℝ (net.geneIndicated i) (Classical.propDecidable _) 1 (net.taxCost i) := rfl
@[simp, grind =] lemma seqInitialCost_of_geneIndicated {net : MetabolicNetwork M R} {i : R}
    (h : net.geneIndicated i) : seqInitialCost net i = 1 := by simp [seqInitialCost_def, h]
@[simp, grind =] lemma seqInitialCost_of_not_geneIndicated {net : MetabolicNetwork M R} {i : R}
    (h : ¬ net.geneIndicated i) : seqInitialCost net i = net.taxCost i := by
  simp [seqInitialCost_def, h]
/-- Initial sequential costs are nonnegative whenever `net.taxCost` is nonnegative. -/
theorem seqInitialCost_nonneg {net : MetabolicNetwork M R} (htax : ∀ i, 0 ≤ net.taxCost i)
    (i : R) : 0 ≤ seqInitialCost net i := by by_cases hg : net.geneIndicated i <;> simp [hg, htax i]

/-- Per-step cost update in `MIP-Seq` and `LP-Seq`: locks in selected non-gene-indicated reactions
to `seqLockInCost`, leaving gene-indicated and unselected reaction costs unchanged. -/
noncomputable def seqStepCostUpdate (net : MetabolicNetwork M R) (selected : Finset R)
    (c : R → ℝ) (i : R) : ℝ :=
  @ite ℝ (i ∈ selected ∧ ¬ net.geneIndicated i) (Classical.propDecidable _) seqLockInCost (c i)
lemma seqStepCostUpdate_def (net : MetabolicNetwork M R) (selected : Finset R)
    (c : R → ℝ) (i : R) : seqStepCostUpdate net selected c i =
    @ite ℝ (i ∈ selected ∧ ¬ net.geneIndicated i) (Classical.propDecidable _)
      seqLockInCost (c i) := rfl
@[simp, grind =] lemma seqStepCostUpdate_of_mem {net : MetabolicNetwork M R}
    {selected : Finset R} {c : R → ℝ} {i : R} (hmem : i ∈ selected)
    (hng : ¬ net.geneIndicated i) : seqStepCostUpdate net selected c i = seqLockInCost := by
  simp [seqStepCostUpdate_def, hmem, hng]
@[simp, grind =] lemma seqStepCostUpdate_of_not_mem {net : MetabolicNetwork M R}
    {selected : Finset R} {c : R → ℝ} {i : R} (h : ¬ (i ∈ selected ∧ ¬ net.geneIndicated i)) :
    seqStepCostUpdate net selected c i = c i := by simp [seqStepCostUpdate_def, h]
/-- Updating reaction costs preserves nonnegativity. -/
theorem seqStepCostUpdate_nonneg {net : MetabolicNetwork M R} {selected : Finset R} {c : R → ℝ}
    {i : R} (hci : 0 ≤ c i) : 0 ≤ seqStepCostUpdate net selected c i := by
  by_cases h : i ∈ selected ∧ ¬ net.geneIndicated i
  · simp [h.1, h.2, seqLockInCost_pos.le]
  · simp [h, hci]

/-- Final reaction set produced by sequential gap-filling: all gene-indicated reactions together
with all reactions selected across the media sequence. -/
noncomputable def seqFinalReactions [Fintype R] (net : MetabolicNetwork M R)
    (selected : Finset R) : Finset R :=
  @Finset.filter R (fun i ↦ net.geneIndicated i ∨ i ∈ selected) (Classical.decPred _) Finset.univ
lemma seqFinalReactions_def [Fintype R] (net : MetabolicNetwork M R) (selected : Finset R) :
    seqFinalReactions net selected = @Finset.filter R (fun i ↦ net.geneIndicated i ∨ i ∈ selected)
      (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] lemma mem_seqFinalReactions_iff [Fintype R] {net : MetabolicNetwork M R}
    {selected : Finset R} {i : R} :
    i ∈ seqFinalReactions net selected ↔ net.geneIndicated i ∨ i ∈ selected := by
  simp [seqFinalReactions_def]
/-- Every gene-indicated reaction is included in `seqFinalReactions net selected`. -/
theorem geneIndicated_subset_seqFinalReactions [Fintype R] (net : MetabolicNetwork M R)
    (selected : Finset R) : {i | net.geneIndicated i} ⊆ (seqFinalReactions net selected : Set R) :=
  fun _ hi ↦ mem_seqFinalReactions_iff.mpr (Or.inl hi)
/-- Every sequentially selected reaction is included in `seqFinalReactions net selected`. -/
theorem selected_subset_seqFinalReactions [Fintype R] (net : MetabolicNetwork M R)
    (selected : Finset R) : selected ⊆ seqFinalReactions net selected :=
  fun _ hi ↦ mem_seqFinalReactions_iff.mpr (Or.inr hi)

/-- Decreasing empirical growth-score ordering on a finite sequence of media conditions. -/
def IsGrowthScoreSorted {n : ℕ} (meds : Fin n → MediumCondition M) : Prop :=
  ∀ a b : Fin n, a ≤ b → (meds b).growthScore ≤ (meds a).growthScore
lemma isGrowthScoreSorted_def {n : ℕ} (meds : Fin n → MediumCondition M) :
    IsGrowthScoreSorted meds =
      (∀ a b : Fin n, a ≤ b → (meds b).growthScore ≤ (meds a).growthScore) := rfl
@[simp, grind =] lemma isGrowthScoreSorted_iff {n : ℕ} {meds : Fin n → MediumCondition M} :
    IsGrowthScoreSorted meds ↔
      ∀ a b : Fin n, a ≤ b → (meds b).growthScore ≤ (meds a).growthScore := Iff.rfl

section StepAndTrajectory
variable [Fintype R]

/-- Single relational step of `MIP-Seq`: solve the single-medium MILP at `med`, adjoin all
selected binary reactions `y i = 1`, and update costs via `seqStepCostUpdate`. -/
def IsMipSeqStep (net : MetabolicNetwork M R) (med : MediumCondition M)
    (sel : Finset R) (cost : R → ℝ) (sel' : Finset R) (cost' : R → ℝ) : Prop :=
  ∃ (y : R → ℝ) (x : Option R → ℝ), IsGfOptimal net med cost med.tradeoffAlpha y x ∧
    sel' = @Finset.filter R (fun i ↦ i ∈ sel ∨ y i = 1) (Classical.decPred _) Finset.univ ∧
    cost' = seqStepCostUpdate net sel' cost
lemma isMipSeqStep_def (net : MetabolicNetwork M R) (med : MediumCondition M)
    (sel : Finset R) (cost : R → ℝ) (sel' : Finset R) (cost' : R → ℝ) :
    IsMipSeqStep net med sel cost sel' cost' = (∃ (y : R → ℝ) (x : Option R → ℝ),
      IsGfOptimal net med cost med.tradeoffAlpha y x ∧ sel' = @Finset.filter R
        (fun i ↦ i ∈ sel ∨ y i = 1) (Classical.decPred _) Finset.univ ∧
      cost' = seqStepCostUpdate net sel' cost) := rfl
@[simp, grind =] lemma isMipSeqStep_iff {net : MetabolicNetwork M R} {med : MediumCondition M}
    {sel : Finset R} {cost : R → ℝ} {sel' : Finset R} {cost' : R → ℝ} :
    IsMipSeqStep net med sel cost sel' cost' ↔ ∃ (y : R → ℝ) (x : Option R → ℝ),
      IsGfOptimal net med cost med.tradeoffAlpha y x ∧ sel' = @Finset.filter R
        (fun i ↦ i ∈ sel ∨ y i = 1) (Classical.decPred _) Finset.univ ∧
      cost' = seqStepCostUpdate net sel' cost := Iff.rfl

/-- Full `n`-medium trajectory predicate for `MIP-Seq`. -/
def IsMipSeqTrajectory {n : ℕ} (net : MetabolicNetwork M R) (meds : Fin n → MediumCondition M)
    (sels : Fin (n + 1) → Finset R) (costs : Fin (n + 1) → R → ℝ) : Prop :=
  sels 0 = ∅ ∧ costs 0 = seqInitialCost net ∧ ∀ k : Fin n, IsMipSeqStep net (meds k)
    (sels k.castSucc) (costs k.castSucc) (sels k.succ) (costs k.succ)
lemma isMipSeqTrajectory_def {n : ℕ} (net : MetabolicNetwork M R)
    (meds : Fin n → MediumCondition M) (sels : Fin (n + 1) → Finset R)
    (costs : Fin (n + 1) → R → ℝ) : IsMipSeqTrajectory net meds sels costs =
    (sels 0 = ∅ ∧ costs 0 = seqInitialCost net ∧ ∀ k : Fin n, IsMipSeqStep net (meds k)
      (sels k.castSucc) (costs k.castSucc) (sels k.succ) (costs k.succ)) := rfl
@[simp, grind =] lemma isMipSeqTrajectory_iff {n : ℕ} {net : MetabolicNetwork M R}
    {meds : Fin n → MediumCondition M} {sels : Fin (n + 1) → Finset R}
    {costs : Fin (n + 1) → R → ℝ} : IsMipSeqTrajectory net meds sels costs ↔
    sels 0 = ∅ ∧ costs 0 = seqInitialCost net ∧ ∀ k : Fin n, IsMipSeqStep net (meds k)
      (sels k.castSucc) (costs k.castSucc) (sels k.succ) (costs k.succ) := Iff.rfl

/-- Single relational step of `LP-Seq`: solve cost-weighted pFBA at `med`, adjoin all reactions
carrying positive flux `0 < x (some i)`, and update costs via `seqStepCostUpdate`. -/
def IsLpSeqStep (net : MetabolicNetwork M R) (med : MediumCondition M)
    (sel : Finset R) (cost : R → ℝ) (sel' : Finset R) (cost' : R → ℝ) : Prop :=
  ∃ x : Option R → ℝ, IsCostPfbaOptimal net med cost med.tradeoffAlpha x ∧
    sel' = @Finset.filter R (fun i ↦ i ∈ sel ∨ 0 < x (some i))
      (Classical.decPred _) Finset.univ ∧ cost' = seqStepCostUpdate net sel' cost
lemma isLpSeqStep_def (net : MetabolicNetwork M R) (med : MediumCondition M)
    (sel : Finset R) (cost : R → ℝ) (sel' : Finset R) (cost' : R → ℝ) :
    IsLpSeqStep net med sel cost sel' cost' = (∃ x : Option R → ℝ,
      IsCostPfbaOptimal net med cost med.tradeoffAlpha x ∧ sel' = @Finset.filter R
        (fun i ↦ i ∈ sel ∨ 0 < x (some i)) (Classical.decPred _) Finset.univ ∧
      cost' = seqStepCostUpdate net sel' cost) := rfl
@[simp, grind =] lemma isLpSeqStep_iff {net : MetabolicNetwork M R} {med : MediumCondition M}
    {sel : Finset R} {cost : R → ℝ} {sel' : Finset R} {cost' : R → ℝ} :
    IsLpSeqStep net med sel cost sel' cost' ↔ ∃ x : Option R → ℝ,
      IsCostPfbaOptimal net med cost med.tradeoffAlpha x ∧ sel' = @Finset.filter R
        (fun i ↦ i ∈ sel ∨ 0 < x (some i)) (Classical.decPred _) Finset.univ ∧
      cost' = seqStepCostUpdate net sel' cost := Iff.rfl

/-- Full `n`-medium trajectory predicate for `LP-Seq`. -/
def IsLpSeqTrajectory {n : ℕ} (net : MetabolicNetwork M R) (meds : Fin n → MediumCondition M)
    (sels : Fin (n + 1) → Finset R) (costs : Fin (n + 1) → R → ℝ) : Prop :=
  sels 0 = ∅ ∧ costs 0 = seqInitialCost net ∧ ∀ k : Fin n, IsLpSeqStep net (meds k)
    (sels k.castSucc) (costs k.castSucc) (sels k.succ) (costs k.succ)
lemma isLpSeqTrajectory_def {n : ℕ} (net : MetabolicNetwork M R)
    (meds : Fin n → MediumCondition M) (sels : Fin (n + 1) → Finset R)
    (costs : Fin (n + 1) → R → ℝ) : IsLpSeqTrajectory net meds sels costs =
    (sels 0 = ∅ ∧ costs 0 = seqInitialCost net ∧ ∀ k : Fin n, IsLpSeqStep net (meds k)
      (sels k.castSucc) (costs k.castSucc) (sels k.succ) (costs k.succ)) := rfl
@[simp, grind =] lemma isLpSeqTrajectory_iff {n : ℕ} {net : MetabolicNetwork M R}
    {meds : Fin n → MediumCondition M} {sels : Fin (n + 1) → Finset R}
    {costs : Fin (n + 1) → R → ℝ} : IsLpSeqTrajectory net meds sels costs ↔
    sels 0 = ∅ ∧ costs 0 = seqInitialCost net ∧ ∀ k : Fin n, IsLpSeqStep net (meds k)
      (sels k.castSucc) (costs k.castSucc) (sels k.succ) (costs k.succ) := Iff.rfl

omit [Fintype R] in
private lemma seq_cost1_of_mem {net : MetabolicNetwork M R} {sels : Fin 3 → Finset R}
    {costs : Fin 3 → R → ℝ}
    (hstep : costs (0 : Fin 2).succ = seqStepCostUpdate net (sels (0 : Fin 2).succ)
      (costs (0 : Fin 2).castSucc)) {i : R} (hi : i ∈ sels 1) (hng : ¬ net.geneIndicated i) :
    costs 1 i = seqLockInCost := by
  have hsucc : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  rw [← hsucc, hstep, hsucc]
  exact seqStepCostUpdate_of_mem hi hng

omit [Fintype R] in
private lemma seq_cost1_of_not_mem {net : MetabolicNetwork M R} {sels : Fin 3 → Finset R}
    {costs : Fin 3 → R → ℝ} (hc0 : costs 0 = seqInitialCost net)
    (hstep : costs (0 : Fin 2).succ = seqStepCostUpdate net (sels (0 : Fin 2).succ)
      (costs (0 : Fin 2).castSucc)) {i : R} (hi : i ∉ sels 1) :
    costs 1 i = seqInitialCost net i := by
  have hsucc : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  have hcast : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  rw [← hsucc, hstep, hsucc, hcast, hc0]
  exact seqStepCostUpdate_of_not_mem fun h ↦ hi h.1

omit [Fintype R] in
private lemma seq_sels_mono {n : ℕ} {sels : Fin (n + 1) → Finset R}
    (hstep : ∀ k : Fin n, sels k.castSucc ⊆ sels k.succ) : Monotone sels := by
  intro a b hab
  have aux : ∀ d : ℕ, ∀ r : Fin (n + 1), r.val = a.val + d → sels a ⊆ sels r := by
    intro d; induction d with
    | zero => intro r hr; rw [Fin.ext (by omega : r.val = a.val)]
    | succ d ih =>
      intro r hr; let t : Fin n := ⟨a.val + d, by omega⟩
      rw [show r = t.succ from Fin.ext (by simp [t]; omega)]
      exact (ih t.castSucc (by dsimp [t])).trans (hstep t)
  exact aux (b.val - a.val) b (by have := Fin.le_def.mp hab; omega)

omit [Fintype R] in
private lemma seq_cost_eq_lockIn_of_mem {n : ℕ} {net : MetabolicNetwork M R}
    {sels : Fin (n + 1) → Finset R} {costs : Fin (n + 1) → R → ℝ}
    (hs0 : sels 0 = ∅)
    (hstep : ∀ k : Fin n, costs k.succ = seqStepCostUpdate net (sels k.succ) (costs k.castSucc))
    {k : Fin (n + 1)} {i : R} (hmem : i ∈ sels k) (hng : ¬ net.geneIndicated i) :
    costs k i = seqLockInCost := by
  induction k using Fin.cases with
  | zero => simp [hs0] at hmem
  | succ m => rw [hstep m]; exact seqStepCostUpdate_of_mem hmem hng

omit [Fintype R] in
private lemma seq_cost_eq_one_of_geneIndicated {n : ℕ} {net : MetabolicNetwork M R}
    {sels : Fin (n + 1) → Finset R} {costs : Fin (n + 1) → R → ℝ}
    (hc0 : costs 0 = seqInitialCost net)
    (hstep : ∀ k : Fin n, costs k.succ = seqStepCostUpdate net (sels k.succ) (costs k.castSucc))
    (k : Fin (n + 1)) {i : R} (hg : net.geneIndicated i) : costs k i = 1 := by
  induction k using Fin.induction with
  | zero => simp [hc0, hg]
  | succ m ih => rw [hstep m, seqStepCostUpdate_of_not_mem (fun h ↦ h.2 hg)]; exact ih

omit [Fintype R] in
private lemma seq_cost_nonneg {n : ℕ} {net : MetabolicNetwork M R}
    {sels : Fin (n + 1) → Finset R} {costs : Fin (n + 1) → R → ℝ}
    (hc0 : costs 0 = seqInitialCost net)
    (hstep : ∀ k : Fin n, costs k.succ = seqStepCostUpdate net (sels k.succ) (costs k.castSucc))
    (htax : ∀ i, 0 ≤ net.taxCost i) (k : Fin (n + 1)) (i : R) : 0 ≤ costs k i := by
  induction k using Fin.induction with
  | zero => rw [hc0]; exact seqInitialCost_nonneg htax i
  | succ m ih => rw [hstep m]; exact seqStepCostUpdate_nonneg ih

/-- Cumulative selected reaction sets along any `MIP-Seq` trajectory are monotone. -/
theorem IsMipSeqTrajectory.sels_mono {n : ℕ} {net : MetabolicNetwork M R}
    {meds : Fin n → MediumCondition M} {sels : Fin (n + 1) → Finset R}
    {costs : Fin (n + 1) → R → ℝ} (h : IsMipSeqTrajectory net meds sels costs) :
    Monotone sels :=
  seq_sels_mono fun k i hi ↦ by obtain ⟨_, _, _, hsel, _⟩ := h.2.2 k; simp [hsel, hi]

/-- Along any `MIP-Seq` trajectory, every selected non-gene-indicated reaction has locked-in cost
`seqLockInCost`. -/
theorem IsMipSeqTrajectory.cost_eq_lockIn_of_mem {n : ℕ} {net : MetabolicNetwork M R}
    {meds : Fin n → MediumCondition M} {sels : Fin (n + 1) → Finset R}
    {costs : Fin (n + 1) → R → ℝ} (h : IsMipSeqTrajectory net meds sels costs)
    {k : Fin (n + 1)} {i : R} (hmem : i ∈ sels k) (hng : ¬ net.geneIndicated i) :
    costs k i = seqLockInCost :=
  seq_cost_eq_lockIn_of_mem h.1 (fun k ↦ (h.2.2 k).choose_spec.choose_spec.2.2) hmem hng

/-- Along any `MIP-Seq` trajectory, every gene-indicated reaction retains cost `1`. -/
theorem IsMipSeqTrajectory.cost_eq_one_of_geneIndicated {n : ℕ} {net : MetabolicNetwork M R}
    {meds : Fin n → MediumCondition M} {sels : Fin (n + 1) → Finset R}
    {costs : Fin (n + 1) → R → ℝ} (h : IsMipSeqTrajectory net meds sels costs)
    (k : Fin (n + 1)) {i : R} (hg : net.geneIndicated i) : costs k i = 1 :=
  seq_cost_eq_one_of_geneIndicated h.2.1 (fun k ↦ (h.2.2 k).choose_spec.choose_spec.2.2) k hg

/-- Cumulative selected reaction sets along any `LP-Seq` trajectory are monotone. -/
theorem IsLpSeqTrajectory.sels_mono {n : ℕ} {net : MetabolicNetwork M R}
    {meds : Fin n → MediumCondition M} {sels : Fin (n + 1) → Finset R}
    {costs : Fin (n + 1) → R → ℝ} (h : IsLpSeqTrajectory net meds sels costs) :
    Monotone sels :=
  seq_sels_mono fun k i hi ↦ by obtain ⟨_, _, hsel, _⟩ := h.2.2 k; simp [hsel, hi]

/-- Along any `LP-Seq` trajectory, every selected non-gene-indicated reaction has locked-in cost
`seqLockInCost`. -/
theorem IsLpSeqTrajectory.cost_eq_lockIn_of_mem {n : ℕ} {net : MetabolicNetwork M R}
    {meds : Fin n → MediumCondition M} {sels : Fin (n + 1) → Finset R}
    {costs : Fin (n + 1) → R → ℝ} (h : IsLpSeqTrajectory net meds sels costs)
    {k : Fin (n + 1)} {i : R} (hmem : i ∈ sels k) (hng : ¬ net.geneIndicated i) :
    costs k i = seqLockInCost :=
  seq_cost_eq_lockIn_of_mem h.1 (fun k ↦ (h.2.2 k).choose_spec.2.2) hmem hng

/-- Along any `LP-Seq` trajectory, every gene-indicated reaction retains cost `1`. -/
theorem IsLpSeqTrajectory.cost_eq_one_of_geneIndicated {n : ℕ} {net : MetabolicNetwork M R}
    {meds : Fin n → MediumCondition M} {sels : Fin (n + 1) → Finset R}
    {costs : Fin (n + 1) → R → ℝ} (h : IsLpSeqTrajectory net meds sels costs)
    (k : Fin (n + 1)) {i : R} (hg : net.geneIndicated i) : costs k i = 1 :=
  seq_cost_eq_one_of_geneIndicated h.2.1 (fun k ↦ (h.2.2 k).choose_spec.2.2) k hg

/-- Along any `LP-Seq` trajectory, reaction costs remain nonnegative when `0 \le net.taxCost`. -/
theorem IsLpSeqTrajectory.cost_nonneg {n : ℕ} {net : MetabolicNetwork M R}
    {meds : Fin n → MediumCondition M} {sels : Fin (n + 1) → Finset R}
    {costs : Fin (n + 1) → R → ℝ} (h : IsLpSeqTrajectory net meds sels costs)
    (htax : ∀ i, 0 ≤ net.taxCost i) (k : Fin (n + 1)) (i : R) : 0 ≤ costs k i :=
  seq_cost_nonneg h.2.1 (fun k ↦ (h.2.2 k).choose_spec.2.2) htax k i

omit [Fintype R] in
private lemma exists_seq_traj_of_step {n : ℕ} (s₀ : Finset R × (R → ℝ))
    (P : Finset R × (R → ℝ) → Prop) (hP₀ : P s₀)
    (Step : MediumCondition M → Finset R → (R → ℝ) → Finset R → (R → ℝ) → Prop)
    (meds : Fin n → MediumCondition M)
    (hstep : ∀ k s, P s → ∃ s', Step (meds k) s.1 s.2 s'.1 s'.2 ∧ P s') :
    ∃ (sels : Fin (n + 1) → Finset R) (costs : Fin (n + 1) → R → ℝ),
      sels 0 = s₀.1 ∧ costs 0 = s₀.2 ∧ (∀ k, P (sels k, costs k)) ∧
      ∀ k : Fin n, Step (meds k) (sels k.castSucc) (costs k.castSucc)
        (sels k.succ) (costs k.succ) := by
  induction n with
  | zero => exact ⟨fun _ ↦ s₀.1, fun _ ↦ s₀.2, rfl, rfl, fun _ ↦ hP₀, fun k ↦ Fin.elim0 k⟩
  | succ m ih =>
    obtain ⟨sels₀, costs₀, hs0, hc0, hP, htraj⟩ :=
      ih (meds ∘ Fin.castSucc) (fun k s h ↦ hstep k.castSucc s h)
    obtain ⟨sLast, hLastStep, hPLast⟩ :=
      hstep (Fin.last m) (sels₀ (Fin.last m), costs₀ (Fin.last m)) (hP (Fin.last m))
    let sels : Fin (m + 2) → Finset R := @Fin.snoc (m + 1) (fun _ ↦ Finset R) sels₀ sLast.1
    let costs : Fin (m + 2) → R → ℝ := @Fin.snoc (m + 1) (fun _ ↦ R → ℝ) costs₀ sLast.2
    refine ⟨sels, costs, by change sels (0 : Fin (m + 1)).castSucc = _; simp [sels, hs0],
      by change costs (0 : Fin (m + 1)).castSucc = _; simp [costs, hc0], fun k ↦ ?_, fun k ↦ ?_⟩
    · induction k using Fin.lastCases with
      | last => dsimp only [sels, costs]; rw [Fin.snoc_last, Fin.snoc_last]; exact hPLast
      | cast j => dsimp only [sels, costs]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hP j
    · induction k using Fin.lastCases with
      | last =>
        have hSucc : (Fin.last m).succ = Fin.last (m + 1) := rfl
        dsimp only [sels, costs]
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hSucc, Fin.snoc_last, Fin.snoc_last]
        exact hLastStep
      | cast j =>
        have hSucc : (j.castSucc).succ = (j.succ).castSucc := rfl
        dsimp only [sels, costs]
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact htraj j

/-- Total existence of a `MIP-Seq` trajectory across any `n` feasible media with `\alpha^k \ge 0`
and biomass metabolite consumption. -/
theorem exists_isMipSeqTrajectory_of_stoich_neg [Finite M] {n : ℕ}
    (net : MetabolicNetwork M R) (meds : Fin n → MediumCondition M)
    (hfeas : ∀ k : Fin n, ∃ y x, IsGfFeasible net (meds k) y x)
    (halpha : ∀ k : Fin n, 0 ≤ (meds k).tradeoffAlpha)
    (hneg : ∃ j₀, net.stoich j₀ none < 0) :
    ∃ (sels : Fin (n + 1) → Finset R) (costs : Fin (n + 1) → R → ℝ),
      IsMipSeqTrajectory net meds sels costs := by
  classical
  obtain ⟨sels, costs, hs0, hc0, _, htraj⟩ :=
    exists_seq_traj_of_step (∅, seqInitialCost net) (fun _ ↦ True) trivial
      (IsMipSeqStep net) meds fun k s _ ↦ by
        obtain ⟨y, x, hOpt⟩ := exists_isGfOptimal_of_stoich_neg (c := s.2) (hfeas k) (halpha k) hneg
        let sel' := @Finset.filter R (fun i ↦ i ∈ s.1 ∨ y i = 1) (Classical.decPred _) Finset.univ
        exact ⟨(sel', seqStepCostUpdate net sel' s.2), ⟨y, x, hOpt, rfl, rfl⟩, trivial⟩
  exact ⟨sels, costs, hs0, hc0, htraj⟩

/-- Total existence of an `LP-Seq` trajectory across any `n` pFBA-feasible media with nonnegative
taxonomic costs, `\alpha^k \ge 0`, and biomass metabolite consumption. -/
theorem exists_isLpSeqTrajectory_of_stoich_neg [Finite M] {n : ℕ}
    (net : MetabolicNetwork M R) (meds : Fin n → MediumCondition M)
    (hfeas : ∀ k : Fin n, ∃ x, IsPfbaFeasible net (meds k) x)
    (htax : ∀ i : R, 0 ≤ net.taxCost i)
    (halpha : ∀ k : Fin n, 0 ≤ (meds k).tradeoffAlpha)
    (hneg : ∃ j₀, net.stoich j₀ none < 0) :
    ∃ (sels : Fin (n + 1) → Finset R) (costs : Fin (n + 1) → R → ℝ),
      IsLpSeqTrajectory net meds sels costs := by
  classical
  obtain ⟨sels, costs, hs0, hc0, _, htraj⟩ :=
    exists_seq_traj_of_step (∅, seqInitialCost net) (fun s ↦ ∀ i, 0 ≤ s.2 i)
      (seqInitialCost_nonneg htax) (IsLpSeqStep net) meds fun k s hs ↦ by
        obtain ⟨x, _, hOpt, _, _⟩ :=
          @exists_isCostPfbaOptimal_of_stoich_neg M R _ (Fintype.ofFinite M) net (meds k) s.2
            (meds k).tradeoffAlpha (hfeas k) hs (halpha k) hneg
        let sel' := @Finset.filter R (fun i ↦ i ∈ s.1 ∨ 0 < x (some i))
          (Classical.decPred _) Finset.univ
        exact ⟨(sel', seqStepCostUpdate net sel' s.2), ⟨x, hOpt, rfl, rfl⟩,
          fun _ ↦ seqStepCostUpdate_nonneg (hs _)⟩
  exact ⟨sels, costs, hs0, hc0, htraj⟩

end StepAndTrajectory

end SequentialBaselines

/-! ### Order-dependence witnesses for `MIP-Seq` and `LP-Seq` -/

section OrderDependence

/-- Stoichiometric matrix for the three-metabolite (`0: A`, `1: I`, `2: B`), three-reaction
order-dependence network (`R0: A -> B`, `R1: A -> I`, `R2: I -> B`, biomass `B -> ∅`). -/
noncomputable def seqOrderStoich (j : Fin 3) (r : Option (Fin 3)) : ℝ :=
  match r, j with
  | none, 2 => -1 | some 0, 0 => -1 | some 0, 2 => 1
  | some 1, 0 => -1 | some 1, 1 => 1 | some 2, 1 => -1 | some 2, 2 => 1 | _, _ => 0
@[simp, grind =] lemma seqOrderStoich_none (j : Fin 3) :
    seqOrderStoich j none = ![0, 0, -1] j := by fin_cases j <;> rfl
@[simp, grind =] lemma seqOrderStoich_zero (j : Fin 3) :
    seqOrderStoich j (some 0) = ![-1, 0, 1] j := by fin_cases j <;> rfl
@[simp, grind =] lemma seqOrderStoich_one (j : Fin 3) :
    seqOrderStoich j (some 1) = ![-1, 1, 0] j := by fin_cases j <;> rfl
@[simp, grind =] lemma seqOrderStoich_two (j : Fin 3) :
    seqOrderStoich j (some 2) = ![0, -1, 1] j := by fin_cases j <;> rfl

/-- Three-reaction network demonstrating sequential order dependence for both `MIP-Seq` and
`LP-Seq`, with taxonomic costs `![28/10, 15/10, 15/10]`, unit upper bounds, and no gene-indicated
reactions. -/
noncomputable def seqOrderNet : MetabolicNetwork (Fin 3) (Fin 3) :=
  ⟨seqOrderStoich, ![1, 1, 1], ![28 / 10, 15 / 10, 15 / 10], fun _ ↦ False⟩
@[simp, grind =] lemma seqOrderNet_stoich (j : Fin 3) (r : Option (Fin 3)) :
    seqOrderNet.stoich j r = seqOrderStoich j r := rfl
@[simp, grind =] lemma seqOrderNet_upperBound : seqOrderNet.upperBound = ![1, 1, 1] := rfl
@[simp, grind =] lemma seqOrderNet_taxCost :
    seqOrderNet.taxCost = ![28 / 10, 15 / 10, 15 / 10] := rfl
@[simp, grind =] lemma seqOrderNet_geneIndicated (i : Fin 3) :
    seqOrderNet.geneIndicated i ↔ False := Iff.rfl

/-- Two-medium sequence `(M0, M1)` for `seqOrderNet`: `M0` supplies `A = 1`, `M1` supplies `I = 1`,
both with empirical growth score `1` and `\alpha = 10`. -/
noncomputable def seqOrderMedia : Fin 2 → MediumCondition (Fin 3)
  | 0 => ⟨![1, 0, 0], ![1, 1, 1], 1, 10⟩ | 1 => ⟨![0, 1, 0], ![1, 1, 1], 1, 10⟩
@[simp, grind =] lemma seqOrderMedia_zero :
    seqOrderMedia 0 = ⟨![1, 0, 0], ![1, 1, 1], 1, 10⟩ := rfl
@[simp, grind =] lemma seqOrderMedia_one :
    seqOrderMedia 1 = ⟨![0, 1, 0], ![1, 1, 1], 1, 10⟩ := rfl

private lemma seqOrderNet_stoichFluxSum (x : Option (Fin 3) → ℝ) (j : Fin 3) :
    stoichFluxSum seqOrderNet x j = ![-x (some 0) - x (some 1), x (some 1) - x (some 2),
      x (some 0) + x (some 2) - x none] j := by
  fin_cases j <;> simp [Fintype.sum_option, Fin.sum_univ_three] <;> ring

private lemma seqOrderNet_M0_bounds {x : Option (Fin 3) → ℝ}
    (h : ∀ j, -(seqOrderMedia 0).supply j ≤ stoichFluxSum seqOrderNet x j) :
    x (some 0) + x (some 1) ≤ 1 ∧ x (some 2) ≤ x (some 1) ∧ x none ≤ x (some 0) + x (some 2) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [seqOrderMedia_zero, seqOrderNet_stoichFluxSum, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma seqOrderNet_M1_bounds {x : Option (Fin 3) → ℝ}
    (h : ∀ j, -(seqOrderMedia 1).supply j ≤ stoichFluxSum seqOrderNet x j)
    (hx0 : 0 ≤ x (some 0)) (hx1 : 0 ≤ x (some 1)) :
    x (some 0) = 0 ∧ x (some 1) = 0 ∧ x (some 2) ≤ 1 ∧ x none ≤ x (some 2) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [seqOrderMedia_one, seqOrderNet_stoichFluxSum, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma seqOrder_M0_feasible_R0 : IsPfbaFeasible seqOrderNet (seqOrderMedia 0)
    (fun r ↦ match r with | none => 1 | some 0 => 1 | some _ => 0) :=
  ⟨⟨fun j ↦ by rw [seqOrderNet_stoichFluxSum]; fin_cases j <;> simp,
    fun i ↦ by fin_cases i <;> simp⟩,
    fun r ↦ by cases r with | none => norm_num | some i => fin_cases i <;> norm_num⟩

private lemma seqOrder_M0_feasible_R12 : IsPfbaFeasible seqOrderNet (seqOrderMedia 0)
    (fun r ↦ match r with | none => 1 | some 0 => 0 | some _ => 1) :=
  ⟨⟨fun j ↦ by rw [seqOrderNet_stoichFluxSum]; fin_cases j <;> simp,
    fun i ↦ by fin_cases i <;> simp⟩,
    fun r ↦ by cases r with | none => norm_num | some i => fin_cases i <;> norm_num⟩

private lemma seqOrder_M1_feasible_R2 : IsPfbaFeasible seqOrderNet (seqOrderMedia 1)
    (fun r ↦ match r with | none => 1 | some 2 => 1 | some _ => 0) :=
  ⟨⟨fun j ↦ by rw [seqOrderNet_stoichFluxSum]; fin_cases j <;> simp,
    fun i ↦ by fin_cases i <;> simp⟩,
    fun r ↦ by cases r with | none => norm_num | some i => fin_cases i <;> norm_num⟩

private lemma seqOrder_M0_gf_lb {c : Fin 3 → ℝ} (hc1 : 0 ≤ c 1) (hc2 : 0 ≤ c 2)
    {y : Fin 3 → ℝ} {x : Option (Fin 3) → ℝ} (hf : IsGfFeasible seqOrderNet (seqOrderMedia 0) y x) :
    (y = ![1, 0, 0] ∧ c 0 - 10 ≤ gfObj c 10 y x) ∨
    (y = ![0, 1, 1] ∧ c 1 + c 2 - 10 ≤ gfObj c 10 y x) ∨
    (0 ≤ gfObj c 10 y x) ∨ (c 0 + min (c 1) (c 2) - 10 ≤ gfObj c 10 y x) := by
  obtain ⟨h01, h21, hb⟩ := seqOrderNet_M0_bounds hf.neg_supply_le
  have hu0 := hf.le_mul_upperBound 0; have hu1 := hf.le_mul_upperBound 1
  have hu2 := hf.le_mul_upperBound 2
  simp only [seqOrderNet_upperBound, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_one] at hu0 hu1 hu2
  have hx0 := hf.nonneg (some 0); have hx1 := hf.nonneg (some 1)
  have hx2 := hf.nonneg (some 2); have hxb := hf.nonneg none
  simp only [gfObj_apply, Fin.sum_univ_three]
  rcases hf.isBinaryVec 0 with hy0 | hy0 <;> rcases hf.isBinaryVec 1 with hy1 | hy1 <;>
    rcases hf.isBinaryVec 2 with hy2 | hy2 <;> simp only [hy0, hy1, hy2, mul_zero, mul_one]
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inl ⟨by ext i; fin_cases i <;> simp [hy0, hy1, hy2], by linarith⟩)
  · exact Or.inl ⟨by ext i; fin_cases i <;> simp [hy0, hy1, hy2], by linarith⟩
  · exact Or.inr (Or.inr (Or.inr (by linarith [min_le_right (c 1) (c 2)])))
  · exact Or.inr (Or.inr (Or.inr (by linarith [min_le_left (c 1) (c 2)])))
  · exact Or.inr (Or.inr (Or.inr (by linarith [min_le_left (c 1) (c 2)])))

private lemma seqOrder_M0_mip_R0 {c : Fin 3 → ℝ} (hc1 : 0 < c 1) (hc2 : 0 < c 2)
    (hlt1 : c 0 < c 1 + c 2) (hlt10 : c 0 < 10) {y : Fin 3 → ℝ} {x : Option (Fin 3) → ℝ}
    (hopt : IsGfOptimal seqOrderNet (seqOrderMedia 0) c 10 y x) : y = ![1, 0, 0] := by
  have hfeasR0 : IsGfFeasible seqOrderNet (seqOrderMedia 0) ![1, 0, 0]
      (fun r ↦ match r with | none => 1 | some 0 => 1 | some _ => 0) :=
    ⟨⟨fun i ↦ by fin_cases i <;> simp, seqOrder_M0_feasible_R0.1.1,
      fun i ↦ by fin_cases i <;> simp⟩, seqOrder_M0_feasible_R0.2⟩
  have hle := hopt.le_gfObj hfeasR0
  simp only [gfObj_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_one, mul_zero, add_zero] at hle
  rcases seqOrder_M0_gf_lb hc1.le hc2.le hopt.isGfFeasible with
    ⟨hy, _⟩ | ⟨_, h⟩ | h | h <;> simp only [gfObj_apply, Fin.sum_univ_three] at *
  exacts [hy, by linarith, by linarith, by linarith [lt_min hc1 hc2]]

private lemma seqOrder_M0_mip_R12 {c : Fin 3 → ℝ} (hc1 : 0 < c 1) (hc2 : 0 < c 2)
    (hlt0 : c 1 + c 2 < c 0) (hlt10 : c 1 + c 2 < 10) {y : Fin 3 → ℝ} {x : Option (Fin 3) → ℝ}
    (hopt : IsGfOptimal seqOrderNet (seqOrderMedia 0) c 10 y x) : y = ![0, 1, 1] := by
  have hfeasR12 : IsGfFeasible seqOrderNet (seqOrderMedia 0) ![0, 1, 1]
      (fun r ↦ match r with | none => 1 | some 0 => 0 | some _ => 1) :=
    ⟨⟨fun i ↦ by fin_cases i <;> simp, seqOrder_M0_feasible_R12.1.1,
      fun i ↦ by fin_cases i <;> simp⟩, seqOrder_M0_feasible_R12.2⟩
  have hle := hopt.le_gfObj hfeasR12
  simp only [gfObj_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_one, mul_zero, zero_add] at hle
  rcases seqOrder_M0_gf_lb hc1.le hc2.le hopt.isGfFeasible with
    ⟨_, h⟩ | ⟨hy, _⟩ | h | h <;> simp only [gfObj_apply, Fin.sum_univ_three] at *
  exacts [by linarith, hy, by linarith, by linarith [le_min hc1.le hc2.le]]

private lemma seqOrder_M1_mip_R2 {c : Fin 3 → ℝ} (hc0 : 0 < c 0) (hc1 : 0 < c 1)
    (hc2 : c 2 = 15 / 10) {y : Fin 3 → ℝ} {x : Option (Fin 3) → ℝ}
    (hopt : IsGfOptimal seqOrderNet (seqOrderMedia 1) c 10 y x) : y = ![0, 0, 1] := by
  have hfeasR2 : IsGfFeasible seqOrderNet (seqOrderMedia 1) ![0, 0, 1]
      (fun r ↦ match r with | none => 1 | some 2 => 1 | some _ => 0) :=
    ⟨⟨fun i ↦ by fin_cases i <;> simp, seqOrder_M1_feasible_R2.1.1,
      fun i ↦ by fin_cases i <;> simp⟩, seqOrder_M1_feasible_R2.2⟩
  have hle := hopt.le_gfObj hfeasR2
  simp only [gfObj_apply, Fin.sum_univ_three, hc2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_one, mul_zero, zero_add] at hle
  obtain ⟨_, _, _, hbx2⟩ := seqOrderNet_M1_bounds hopt.isGfFeasible.neg_supply_le
    (hopt.isGfFeasible.nonneg (some 0)) (hopt.isGfFeasible.nonneg (some 1))
  have hu2 := hopt.isGfFeasible.le_mul_upperBound 2
  simp only [seqOrderNet_upperBound, Matrix.cons_val, mul_one] at hu2
  have hy0nn := (hopt.isGfFeasible.isBinaryVec 0).nonneg
  have hy1nn := (hopt.isGfFeasible.isBinaryVec 1).nonneg
  rcases hopt.isGfFeasible.isBinaryVec 2 with hy2 | hy2
  · exfalso; rw [hy2] at hu2; rw [hy2, mul_zero] at hle
    linarith [mul_nonneg hc0.le hy0nn, mul_nonneg hc1.le hy1nn, hopt.isGfFeasible.nonneg none]
  · have hy0z : y 0 = 0 := by
      rcases hopt.isGfFeasible.isBinaryVec 0 with h | h
      · exact h
      · exfalso; rw [h, mul_one, hy2, mul_one] at hle; linarith [mul_nonneg hc1.le hy1nn]
    have hy1z : y 1 = 0 := by
      rcases hopt.isGfFeasible.isBinaryVec 1 with h | h
      · exact h
      · exfalso; rw [h, mul_one, hy2, mul_one] at hle; linarith [mul_nonneg hc0.le hy0nn]
    ext i; fin_cases i <;> simp [hy0z, hy1z, hy2]

private lemma seqOrder_M0_lp_R0 {c : Fin 3 → ℝ} (hc0 : c 0 = 28 / 10)
    (hc1 : c 1 = 15 / 10) (hc2 : c 2 = 15 / 10) {x : Option (Fin 3) → ℝ}
    (hopt : IsCostPfbaOptimal seqOrderNet (seqOrderMedia 0) c 10 x) :
    0 < x (some 0) ∧ ¬ (0 < x (some 1)) ∧ ¬ (0 < x (some 2)) := by
  have hle := hopt.le_costPfbaObj seqOrder_M0_feasible_R0
  simp only [costPfbaObj_apply, Fin.sum_univ_three, hc0, hc1, hc2] at hle
  obtain ⟨h01, h21, hb⟩ := seqOrderNet_M0_bounds hopt.isPfbaFeasible.neg_supply_le
  have hx0 := hopt.isPfbaFeasible.nonneg (some 0); have hx1 := hopt.isPfbaFeasible.nonneg (some 1)
  have hx2 := hopt.isPfbaFeasible.nonneg (some 2); have hxb := hopt.isPfbaFeasible.nonneg none
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma seqOrder_M1_lp_R2 {c : Fin 3 → ℝ} (hc2 : c 2 = 15 / 10) {x : Option (Fin 3) → ℝ}
    (hopt : IsCostPfbaOptimal seqOrderNet (seqOrderMedia 1) c 10 x) :
    ¬ (0 < x (some 0)) ∧ ¬ (0 < x (some 1)) ∧ 0 < x (some 2) := by
  have hle := hopt.le_costPfbaObj seqOrder_M1_feasible_R2
  simp only [costPfbaObj_apply, Fin.sum_univ_three, hc2] at hle
  obtain ⟨hx0z, hx1z, hx21, hbx2⟩ := seqOrderNet_M1_bounds hopt.isPfbaFeasible.neg_supply_le
    (hopt.isPfbaFeasible.nonneg (some 0)) (hopt.isPfbaFeasible.nonneg (some 1))
  have hx2 := hopt.isPfbaFeasible.nonneg (some 2); have hxb := hopt.isPfbaFeasible.nonneg none
  rw [hx0z, hx1z] at hle; exact ⟨by linarith, by linarith, by linarith⟩

private lemma seqOrder_M0_lp_R12 {c : Fin 3 → ℝ} (hc0 : c 0 = 28 / 10)
    (hc1 : c 1 = 15 / 10) (hc2 : c 2 = seqLockInCost) {x : Option (Fin 3) → ℝ}
    (hopt : IsCostPfbaOptimal seqOrderNet (seqOrderMedia 0) c 10 x) :
    ¬ (0 < x (some 0)) ∧ 0 < x (some 1) ∧ 0 < x (some 2) := by
  have hle := hopt.le_costPfbaObj seqOrder_M0_feasible_R12
  simp only [costPfbaObj_apply, Fin.sum_univ_three, hc0, hc1, hc2, seqLockInCost_def] at hle
  obtain ⟨h01, h21, hb⟩ := seqOrderNet_M0_bounds hopt.isPfbaFeasible.neg_supply_le
  have hx0 := hopt.isPfbaFeasible.nonneg (some 0); have hx1 := hopt.isPfbaFeasible.nonneg (some 1)
  have hx2 := hopt.isPfbaFeasible.nonneg (some 2); have hxb := hopt.isPfbaFeasible.nonneg none
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma seqOrder_common_props :
    IsGrowthScoreSorted seqOrderMedia ∧ IsGrowthScoreSorted (seqOrderMedia ∘ Equiv.swap 0 1) ∧
      (∀ k : Fin 2, ∃ x, IsPfbaFeasible seqOrderNet (seqOrderMedia k) x) ∧
      (∀ k : Fin 2, ∃ y x, IsGfFeasible seqOrderNet (seqOrderMedia k) y x) ∧
      (∀ i : Fin 3, 0 ≤ seqOrderNet.taxCost i) ∧
      (∀ k : Fin 2, 0 ≤ (seqOrderMedia k).tradeoffAlpha) ∧
      (∃ j₀, seqOrderNet.stoich j₀ none < 0) :=
  ⟨fun a b _ ↦ by fin_cases a <;> fin_cases b <;> simp,
    fun a b _ ↦ by fin_cases a <;> fin_cases b <;> simp,
    fun k ↦ by fin_cases k; exacts [⟨_, seqOrder_M0_feasible_R0⟩, ⟨_, seqOrder_M1_feasible_R2⟩],
    fun k ↦ by fin_cases k; exacts [⟨_, _, seqOrder_M0_feasible_R0.isGfFeasible_allAvailable⟩,
      ⟨_, _, seqOrder_M1_feasible_R2.isGfFeasible_allAvailable⟩],
    fun i ↦ by fin_cases i <;> simp <;> norm_num, fun k ↦ by fin_cases k <;> simp, ⟨2, by simp⟩⟩

private lemma seqOrder_mip_fwd {sels : Fin 3 → Finset (Fin 3)} {costs : Fin 3 → Fin 3 → ℝ}
    (hF : IsMipSeqTrajectory seqOrderNet seqOrderMedia sels costs) :
    seqFinalReactions seqOrderNet (sels (Fin.last 2)) = ({0, 2} : Finset (Fin 3)) := by
  obtain ⟨y₀, _, hOpt0, hSel1, hCost1⟩ := hF.2.2 0
  rw [show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, hF.2.1] at hOpt0
  have hy0 := seqOrder_M0_mip_R0 (by simp) (by simp) (by simp; norm_num) (by simp; norm_num) hOpt0
  have hs1 : sels 1 = ({0} : Finset (Fin 3)) := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, hSel1,
      show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, hF.1, hy0]; ext i; fin_cases i <;> simp
  have hc1_0 := seq_cost1_of_mem hCost1 (i := 0) (by simp [hs1]) (by simp)
  have hc1_1 : costs 1 1 = 15 / 10 := by
    rw [seq_cost1_of_not_mem hF.2.1 hCost1 (by simp [hs1])]; simp
  have hc1_2 : costs 1 2 = 15 / 10 := by
    rw [seq_cost1_of_not_mem hF.2.1 hCost1 (by simp [hs1])]; simp
  obtain ⟨y₁, _, hOpt1, hSel2, _⟩ := hF.2.2 1
  rw [show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl] at hOpt1 hSel2
  have hy1 := seqOrder_M1_mip_R2 (hc1_0 ▸ seqLockInCost_pos) (by rw [hc1_1]; norm_num) hc1_2 hOpt1
  change seqFinalReactions seqOrderNet (sels (1 : Fin 2).succ) = _
  rw [hSel2, hs1, hy1]; ext i; fin_cases i <;> simp

private lemma seqOrder_mip_rev {sels : Fin 3 → Finset (Fin 3)} {costs : Fin 3 → Fin 3 → ℝ}
    (hR : IsMipSeqTrajectory seqOrderNet (seqOrderMedia ∘ Equiv.swap 0 1) sels costs) :
    seqFinalReactions seqOrderNet (sels (Fin.last 2)) = ({1, 2} : Finset (Fin 3)) := by
  obtain ⟨y₀, _, hOpt0, hSel1, hCost1⟩ := hR.2.2 0
  have hswap0 : (seqOrderMedia ∘ Equiv.swap 0 1) 0 = seqOrderMedia 1 := by simp
  have hswap1 : (seqOrderMedia ∘ Equiv.swap 0 1) 1 = seqOrderMedia 0 := by simp
  rw [show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, hR.2.1, hswap0] at hOpt0
  have hy0 := seqOrder_M1_mip_R2 (by simp) (by simp) (by simp) hOpt0
  have hs1 : sels 1 = ({2} : Finset (Fin 3)) := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, hSel1,
      show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, hR.1, hy0]; ext i; fin_cases i <;> simp
  have hc1_0 : costs 1 0 = 28 / 10 := by
    rw [seq_cost1_of_not_mem hR.2.1 hCost1 (by simp [hs1])]; simp
  have hc1_1 : costs 1 1 = 15 / 10 := by
    rw [seq_cost1_of_not_mem hR.2.1 hCost1 (by simp [hs1])]; simp
  have hc1_2 := seq_cost1_of_mem hCost1 (i := 2) (by simp [hs1]) (by simp)
  obtain ⟨y₁, _, hOpt1, hSel2, _⟩ := hR.2.2 1
  rw [show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, hswap1] at hOpt1
  have hy1 := seqOrder_M0_mip_R12 (by rw [hc1_1]; norm_num) (hc1_2 ▸ seqLockInCost_pos)
    (by rw [hc1_0, hc1_1, hc1_2, seqLockInCost_def]; norm_num)
    (by rw [hc1_1, hc1_2, seqLockInCost_def]; norm_num) hOpt1
  change seqFinalReactions seqOrderNet (sels (1 : Fin 2).succ) = _
  rw [hSel2, show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, hs1, hy1]
  ext i; fin_cases i <;> simp

/-- Order-dependence theorem for `MIP-Seq` on `seqOrderNet`: both forward `(M0, M1)` and
reversed `(M1, M0)` orderings are growth-score sorted and admit trajectories, yet every
forward `MIP-Seq` trajectory selects `{0, 2}` (`1 ∉ final`) whereas every reversed
`MIP-Seq` trajectory selects `{1, 2}` (`0 ∉ final`). -/
theorem exists_mipSeq_order_dependence :
    IsGrowthScoreSorted seqOrderMedia ∧ IsGrowthScoreSorted (seqOrderMedia ∘ Equiv.swap 0 1) ∧
      (∃ sels costs, IsMipSeqTrajectory seqOrderNet seqOrderMedia sels costs) ∧
      (∃ sels costs, IsMipSeqTrajectory seqOrderNet (seqOrderMedia ∘ Equiv.swap 0 1) sels costs) ∧
      (∀ sels costs, IsMipSeqTrajectory seqOrderNet seqOrderMedia sels costs →
        seqFinalReactions seqOrderNet (sels (Fin.last 2)) = ({0, 2} : Finset (Fin 3)) ∧
          (1 : Fin 3) ∉ seqFinalReactions seqOrderNet (sels (Fin.last 2))) ∧
      (∀ sels costs, IsMipSeqTrajectory seqOrderNet (seqOrderMedia ∘ Equiv.swap 0 1) sels costs →
        seqFinalReactions seqOrderNet (sels (Fin.last 2)) = ({1, 2} : Finset (Fin 3)) ∧
          (0 : Fin 3) ∉ seqFinalReactions seqOrderNet (sels (Fin.last 2))) := by
  obtain ⟨hsF, hsR, _, hgf, _, halpha, hneg⟩ := seqOrder_common_props
  exact ⟨hsF, hsR,
    exists_isMipSeqTrajectory_of_stoich_neg seqOrderNet seqOrderMedia hgf halpha hneg,
    exists_isMipSeqTrajectory_of_stoich_neg seqOrderNet (seqOrderMedia ∘ Equiv.swap 0 1)
      (fun k ↦ hgf (Equiv.swap 0 1 k)) (fun k ↦ halpha (Equiv.swap 0 1 k)) hneg,
    fun _ _ hF ↦ ⟨seqOrder_mip_fwd hF, by rw [seqOrder_mip_fwd hF]; decide⟩,
    fun _ _ hR ↦ ⟨seqOrder_mip_rev hR, by rw [seqOrder_mip_rev hR]; decide⟩⟩

private lemma seqOrder_lp_fwd {sels : Fin 3 → Finset (Fin 3)} {costs : Fin 3 → Fin 3 → ℝ}
    (hF : IsLpSeqTrajectory seqOrderNet seqOrderMedia sels costs) :
    seqFinalReactions seqOrderNet (sels (Fin.last 2)) = ({0, 2} : Finset (Fin 3)) := by
  obtain ⟨x₀, hOpt0, hSel1, hCost1⟩ := hF.2.2 0
  rw [show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, hF.2.1] at hOpt0
  obtain ⟨hx0, hx1, hx2⟩ := seqOrder_M0_lp_R0 (by simp) (by simp) (by simp) hOpt0
  have hs1 : sels 1 = ({0} : Finset (Fin 3)) := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, hSel1,
      show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, hF.1]; ext i; fin_cases i <;> simp [*]
  have hc1_2 : costs 1 2 = 15 / 10 := by
    rw [seq_cost1_of_not_mem hF.2.1 hCost1 (by simp [hs1])]; simp
  obtain ⟨x₁, hOpt1, hSel2, _⟩ := hF.2.2 1
  rw [show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl] at hOpt1 hSel2
  obtain ⟨hx10, hx11, hx12⟩ := seqOrder_M1_lp_R2 hc1_2 hOpt1
  change seqFinalReactions seqOrderNet (sels (1 : Fin 2).succ) = _
  rw [hSel2, hs1]; ext i; fin_cases i <;> simp [*]

private lemma seqOrder_lp_rev {sels : Fin 3 → Finset (Fin 3)} {costs : Fin 3 → Fin 3 → ℝ}
    (hR : IsLpSeqTrajectory seqOrderNet (seqOrderMedia ∘ Equiv.swap 0 1) sels costs) :
    seqFinalReactions seqOrderNet (sels (Fin.last 2)) = ({1, 2} : Finset (Fin 3)) := by
  obtain ⟨x₀, hOpt0, hSel1, hCost1⟩ := hR.2.2 0
  have hswap0 : (seqOrderMedia ∘ Equiv.swap 0 1) 0 = seqOrderMedia 1 := by simp
  have hswap1 : (seqOrderMedia ∘ Equiv.swap 0 1) 1 = seqOrderMedia 0 := by simp
  rw [show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, hR.2.1, hswap0] at hOpt0
  obtain ⟨hx00, hx01, hx02⟩ := seqOrder_M1_lp_R2 (by simp) hOpt0
  have hs1 : sels 1 = ({2} : Finset (Fin 3)) := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, hSel1,
      show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, hR.1]; ext i; fin_cases i <;> simp [*]
  have hc1_0 : costs 1 0 = 28 / 10 := by
    rw [seq_cost1_of_not_mem hR.2.1 hCost1 (by simp [hs1])]; simp
  have hc1_1 : costs 1 1 = 15 / 10 := by
    rw [seq_cost1_of_not_mem hR.2.1 hCost1 (by simp [hs1])]; simp
  have hc1_2 := seq_cost1_of_mem hCost1 (i := 2) (by simp [hs1]) (by simp)
  obtain ⟨x₁, hOpt1, hSel2, _⟩ := hR.2.2 1
  rw [show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, hswap1] at hOpt1
  obtain ⟨hx10, hx11, hx12⟩ := seqOrder_M0_lp_R12 hc1_0 hc1_1 hc1_2 hOpt1
  change seqFinalReactions seqOrderNet (sels (1 : Fin 2).succ) = _
  rw [hSel2, show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, hs1]; ext i; fin_cases i <;> simp [*]

/-- Order-dependence theorem for `LP-Seq` on the same network `seqOrderNet`: every forward
`LP-Seq` trajectory selects `{0, 2}` (`1 ∉ final`) whereas every reversed `LP-Seq` trajectory
selects `{1, 2}` (`0 ∉ final`). -/
theorem exists_lpSeq_order_dependence :
    IsGrowthScoreSorted seqOrderMedia ∧ IsGrowthScoreSorted (seqOrderMedia ∘ Equiv.swap 0 1) ∧
      (∃ sels costs, IsLpSeqTrajectory seqOrderNet seqOrderMedia sels costs) ∧
      (∃ sels costs, IsLpSeqTrajectory seqOrderNet (seqOrderMedia ∘ Equiv.swap 0 1) sels costs) ∧
      (∀ sels costs, IsLpSeqTrajectory seqOrderNet seqOrderMedia sels costs →
        seqFinalReactions seqOrderNet (sels (Fin.last 2)) = ({0, 2} : Finset (Fin 3)) ∧
          (1 : Fin 3) ∉ seqFinalReactions seqOrderNet (sels (Fin.last 2))) ∧
      (∀ sels costs, IsLpSeqTrajectory seqOrderNet (seqOrderMedia ∘ Equiv.swap 0 1) sels costs →
        seqFinalReactions seqOrderNet (sels (Fin.last 2)) = ({1, 2} : Finset (Fin 3)) ∧
          (0 : Fin 3) ∉ seqFinalReactions seqOrderNet (sels (Fin.last 2))) := by
  obtain ⟨hsF, hsR, hp, _, htax, halpha, hneg⟩ := seqOrder_common_props
  exact ⟨hsF, hsR,
    exists_isLpSeqTrajectory_of_stoich_neg seqOrderNet seqOrderMedia hp htax halpha hneg,
    exists_isLpSeqTrajectory_of_stoich_neg seqOrderNet (seqOrderMedia ∘ Equiv.swap 0 1)
      (fun k ↦ hp (Equiv.swap 0 1 k)) htax (fun k ↦ halpha (Equiv.swap 0 1 k)) hneg,
    fun _ _ hF ↦ ⟨seqOrder_lp_fwd hF, by rw [seqOrder_lp_fwd hF]; decide⟩,
    fun _ _ hR ↦ ⟨seqOrder_lp_rev hR, by rw [seqOrder_lp_rev hR]; decide⟩⟩

end OrderDependence

/-! ### False-positive growth witness for `MIP-Seq` and `LP-Seq` -/

section FalsePositiveGrowth

/-- Stoichiometric matrix for the four-metabolite (`0: A`, `1: C`, `2: D`, `3: B`), two-reaction
false-positive network (`R0: C + D -> B`, `R1: A + D -> B`, biomass `B -> ∅`). -/
noncomputable def seqFalsePosStoich (j : Fin 4) (r : Option (Fin 2)) : ℝ :=
  match r, j with
  | none, 3 => -1 | some 0, 1 => -1 | some 0, 2 => -1 | some 0, 3 => 1
  | some 1, 0 => -1 | some 1, 2 => -1 | some 1, 3 => 1 | _, _ => 0
@[simp, grind =] lemma seqFalsePosStoich_none (j : Fin 4) :
    seqFalsePosStoich j none = ![0, 0, 0, -1] j := by fin_cases j <;> rfl
@[simp, grind =] lemma seqFalsePosStoich_zero (j : Fin 4) :
    seqFalsePosStoich j (some 0) = ![0, -1, -1, 1] j := by fin_cases j <;> rfl
@[simp, grind =] lemma seqFalsePosStoich_one (j : Fin 4) :
    seqFalsePosStoich j (some 1) = ![-1, 0, -1, 1] j := by fin_cases j <;> rfl

/-- Two-reaction network demonstrating false-positive growth introduced by `MIP-Seq` and `LP-Seq`:
`R0` (`taxCost = 1.5`) uses metabolite `C` shared by both media, whereas `R1` (`taxCost = 2`) uses
metabolite `A` available only on the growth medium. -/
noncomputable def seqFalsePosNet : MetabolicNetwork (Fin 4) (Fin 2) :=
  ⟨seqFalsePosStoich, ![1, 1], ![15 / 10, 2], fun _ ↦ False⟩
@[simp, grind =] lemma seqFalsePosNet_stoich (j : Fin 4) (r : Option (Fin 2)) :
    seqFalsePosNet.stoich j r = seqFalsePosStoich j r := rfl
@[simp, grind =] lemma seqFalsePosNet_upperBound : seqFalsePosNet.upperBound = ![1, 1] := rfl
@[simp, grind =] lemma seqFalsePosNet_taxCost : seqFalsePosNet.taxCost = ![15 / 10, 2] := rfl
@[simp, grind =] lemma seqFalsePosNet_geneIndicated (i : Fin 2) :
    seqFalsePosNet.geneIndicated i ↔ False := Iff.rfl

/-- Two-medium sequence for `seqFalsePosNet`: medium `0` supplies `(A, C, D)` with empirical growth
score `1`, while medium `1` supplies `(C, D)` without `A` and has empirical no-growth score `0`. -/
noncomputable def seqFalsePosMedia : Fin 2 → MediumCondition (Fin 4)
  | 0 => ⟨![1, 1, 1, 0], ![1, 1, 1, 1], 1, 10⟩ | 1 => ⟨![0, 1, 1, 0], ![1, 1, 1, 1], 0, 10⟩
@[simp, grind =] lemma seqFalsePosMedia_zero :
    seqFalsePosMedia 0 = ⟨![1, 1, 1, 0], ![1, 1, 1, 1], 1, 10⟩ := rfl
@[simp, grind =] lemma seqFalsePosMedia_one :
    seqFalsePosMedia 1 = ⟨![0, 1, 1, 0], ![1, 1, 1, 1], 0, 10⟩ := rfl

private lemma seqFalsePosNet_stoichFluxSum (x : Option (Fin 2) → ℝ) (j : Fin 4) :
    stoichFluxSum seqFalsePosNet x j = ![-x (some 1), -x (some 0), -x (some 0) - x (some 1),
      x (some 0) + x (some 1) - x none] j := by
  fin_cases j <;> simp [Fintype.sum_option, Fin.sum_univ_two] <;> ring

private lemma seqFalsePos_feasible_R0 (k : Fin 2) :
    IsPfbaFeasible seqFalsePosNet (seqFalsePosMedia k)
      (fun r ↦ match r with | none => 1 | some 0 => 1 | some 1 => 0) :=
  ⟨⟨fun j ↦ by rw [seqFalsePosNet_stoichFluxSum]; fin_cases k <;> fin_cases j <;> simp,
    fun i ↦ by fin_cases i <;> simp⟩,
    fun r ↦ by cases r with | none => norm_num | some i => fin_cases i <;> norm_num⟩

private lemma seqFalsePos_bounds (k : Fin 2) {x : Option (Fin 2) → ℝ}
    (hx : IsPfbaFeasible seqFalsePosNet (seqFalsePosMedia k) x) :
    x (some 0) + x (some 1) ≤ 1 ∧ x none ≤ x (some 0) + x (some 1) ∧
      (k = 1 → x (some 1) = 0) := by
  have h0 := hx.neg_supply_le 0; have h1 := hx.neg_supply_le 1
  have h2 := hx.neg_supply_le 2; have h3 := hx.neg_supply_le 3
  have hx1 := hx.nonneg (some 1)
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    simp only [seqFalsePosMedia_zero, seqFalsePosMedia_one, seqFalsePosNet_stoichFluxSum,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  · exact ⟨by linarith, by linarith, fun h ↦ by contradiction⟩
  · exact ⟨by linarith, by linarith, fun _ ↦ by linarith⟩

private lemma seqFalsePos_mip_unique (k : Fin 2) {c : Fin 2 → ℝ} (hc0 : 0 < c 0)
    (hc01 : c 0 < c 1) (hc0lt : c 0 < 10) {y : Fin 2 → ℝ} {x : Option (Fin 2) → ℝ}
    (hopt : IsGfOptimal seqFalsePosNet (seqFalsePosMedia k) c 10 y x) : y = ![1, 0] := by
  have hfeasR0 : IsGfFeasible seqFalsePosNet (seqFalsePosMedia k) ![1, 0]
      (fun r ↦ match r with | none => 1 | some 0 => 1 | some 1 => 0) :=
    ⟨⟨fun i ↦ by fin_cases i <;> simp, (seqFalsePos_feasible_R0 k).1.1,
      fun i ↦ by fin_cases i <;> simp⟩, (seqFalsePos_feasible_R0 k).2⟩
  have hle := hopt.le_gfObj hfeasR0
  simp only [gfObj_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, add_zero] at hle
  have hpf : IsPfbaFeasible seqFalsePosNet (seqFalsePosMedia k) x :=
    ⟨⟨hopt.isGfFeasible.1.2.1, fun i ↦ (hopt.isGfFeasible.le_mul_upperBound i).trans
      (mul_le_of_le_one_left (by fin_cases i <;> simp)
        (hopt.isGfFeasible.isBinaryVec i).le_one)⟩, hopt.isGfFeasible.2⟩
  obtain ⟨_, hb, _⟩ := seqFalsePos_bounds k hpf
  have hu0 := hopt.isGfFeasible.le_mul_upperBound 0
  have hu1 := hopt.isGfFeasible.le_mul_upperBound 1
  simp only [seqFalsePosNet_upperBound, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    at hu0 hu1
  have hxb := hopt.isGfFeasible.nonneg none
  rcases hopt.isGfFeasible.isBinaryVec 0 with hy0 | hy0 <;>
    rcases hopt.isGfFeasible.isBinaryVec 1 with hy1 | hy1 <;>
    simp only [hy0, hy1, mul_zero, mul_one] at hu0 hu1 hle
  exacts [False.elim (by linarith), False.elim (by linarith),
    by ext i; fin_cases i <;> simp [hy0, hy1], False.elim (by linarith)]

private lemma seqFalsePos_lp_unique (k : Fin 2) {c : Fin 2 → ℝ} (hc01 : c 0 < c 1)
    (hc0lt : c 0 < 10) {x : Option (Fin 2) → ℝ}
    (hopt : IsCostPfbaOptimal seqFalsePosNet (seqFalsePosMedia k) c 10 x) :
    0 < x (some 0) ∧ ¬ (0 < x (some 1)) := by
  have hle := hopt.le_costPfbaObj (seqFalsePos_feasible_R0 k)
  simp only [costPfbaObj_apply, Fin.sum_univ_two, mul_one, mul_zero, add_zero] at hle
  obtain ⟨h01, hb, _⟩ := seqFalsePos_bounds k hopt.isPfbaFeasible
  have hx1 := hopt.isPfbaFeasible.nonneg (some 1)
  have hT1 := mul_nonneg (by linarith : 0 ≤ 10 - c 0)
    (by linarith : 0 ≤ 1 - x (some 0) - x (some 1))
  have hT2 := mul_nonneg (by linarith : 0 ≤ c 1 - c 0) hx1
  have hT3 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 10)
    (by linarith : 0 ≤ x (some 0) + x (some 1) - x none)
  have hId : (10 - c 0) * (1 - x (some 0) - x (some 1)) + (c 1 - c 0) * x (some 1) +
      10 * (x (some 0) + x (some 1) - x none) =
      (10 - c 0) + (c 0 * x (some 0) + c 1 * x (some 1) - 10 * x none) := by ring
  have hSum : (10 - c 0) * (1 - x (some 0) - x (some 1)) + (c 1 - c 0) * x (some 1) +
      10 * (x (some 0) + x (some 1) - x none) ≤ 0 := by rw [hId]; linarith
  have hx1z : x (some 1) = 0 := by
    by_contra hne
    have hmul := mul_pos (by linarith : 0 < c 1 - c 0) (lt_of_le_of_ne hx1 (Ne.symm hne))
    linarith
  have h1le : 1 ≤ x (some 0) := by
    by_contra hlt
    have hmul := mul_pos (by linarith : 0 < 10 - c 0)
      (by linarith : 0 < 1 - x (some 0) - x (some 1))
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma seqFalsePos_gated_M1_pos {c : Fin 2 → ℝ} (hc0_nonneg : 0 ≤ c 0)
    (hc0_lt : c 0 < 10) {x : Option (Fin 2) → ℝ}
    (hopt : IsCostPfbaOptimal (gatedNetwork seqFalsePosNet ![true, false])
      (seqFalsePosMedia 1) c 10 x) : 0 < x none := by
  have hfeasR0 : IsPfbaFeasible (gatedNetwork seqFalsePosNet ![true, false])
      (seqFalsePosMedia 1) (fun r ↦ match r with | none => 1 | some 0 => 1 | some 1 => 0) :=
    ⟨⟨fun j ↦ by rw [stoichFluxSum_gatedNetwork]; exact (seqFalsePos_feasible_R0 1).1.1 j,
      fun i ↦ by fin_cases i <;> simp⟩, (seqFalsePos_feasible_R0 1).2⟩
  have hle := hopt.le_costPfbaObj hfeasR0
  simp only [costPfbaObj_apply, Fin.sum_univ_two, mul_one, mul_zero, add_zero] at hle
  have hpf := hopt.isPfbaFeasible.mono_upperBound (net := seqFalsePosNet) (by simp)
    (fun i ↦ by fin_cases i <;> simp)
  obtain ⟨_, hb, hx1z⟩ := seqFalsePos_bounds 1 hpf
  rw [hx1z rfl, mul_zero, add_zero] at hle
  have hc0x : c 0 * x none ≤ c 0 * x (some 0) :=
    mul_le_mul_of_nonneg_left (by linarith [hx1z rfl]) hc0_nonneg
  by_contra hle0
  have hx0 : x none = 0 := le_antisymm (not_lt.mp hle0) (hopt.isPfbaFeasible.nonneg none)
  rw [hx0, mul_zero] at hc0x; rw [hx0, mul_zero, sub_zero] at hle; linarith

private lemma seqFalsePos_mip_final {sels : Fin 3 → Finset (Fin 2)} {costs : Fin 3 → Fin 2 → ℝ}
    (hM : IsMipSeqTrajectory seqFalsePosNet seqFalsePosMedia sels costs) :
    seqFinalReactions seqFalsePosNet (sels (Fin.last 2)) = ({0} : Finset (Fin 2)) := by
  obtain ⟨y₀, _, hOpt0, hSel1, hCost1⟩ := hM.2.2 0
  rw [show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, hM.2.1] at hOpt0
  have hy0 := seqFalsePos_mip_unique 0 (by simp) (by simp; norm_num) (by simp; norm_num) hOpt0
  have hs1 : sels 1 = ({0} : Finset (Fin 2)) := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, hSel1,
      show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, hM.1, hy0]; ext i; fin_cases i <;> simp
  have hc1_0 := seq_cost1_of_mem hCost1 (i := 0) (by simp [hs1]) (by simp)
  have hc1_1 : costs 1 1 = 2 := by rw [seq_cost1_of_not_mem hM.2.1 hCost1 (by simp [hs1])]; simp
  obtain ⟨y₁, _, hOpt1, hSel2, _⟩ := hM.2.2 1
  rw [show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl] at hOpt1 hSel2
  have hy1 := seqFalsePos_mip_unique 1 (hc1_0 ▸ seqLockInCost_pos)
    (by rw [hc1_0, hc1_1, seqLockInCost_def]; norm_num)
    (by rw [hc1_0, seqLockInCost_def]; norm_num) hOpt1
  change seqFinalReactions seqFalsePosNet (sels (1 : Fin 2).succ) = _
  rw [hSel2, hs1, hy1]; ext i; fin_cases i <;> simp

private lemma seqFalsePos_lp_final {sels : Fin 3 → Finset (Fin 2)} {costs : Fin 3 → Fin 2 → ℝ}
    (hL : IsLpSeqTrajectory seqFalsePosNet seqFalsePosMedia sels costs) :
    seqFinalReactions seqFalsePosNet (sels (Fin.last 2)) = ({0} : Finset (Fin 2)) := by
  obtain ⟨x₀, hOpt0, hSel1, hCost1⟩ := hL.2.2 0
  rw [show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, hL.2.1] at hOpt0
  obtain ⟨hx00, hx01⟩ := seqFalsePos_lp_unique 0 (by simp; norm_num) (by simp; norm_num) hOpt0
  have hs1 : sels 1 = ({0} : Finset (Fin 2)) := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, hSel1,
      show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, hL.1]; ext i; fin_cases i <;> simp [*]
  have hc1_0 := seq_cost1_of_mem hCost1 (i := 0) (by simp [hs1]) (by simp)
  have hc1_1 : costs 1 1 = 2 := by rw [seq_cost1_of_not_mem hL.2.1 hCost1 (by simp [hs1])]; simp
  obtain ⟨x₁, hOpt1, hSel2, _⟩ := hL.2.2 1
  rw [show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl] at hOpt1 hSel2
  obtain ⟨hx10, hx11⟩ := seqFalsePos_lp_unique 1
    (by rw [hc1_0, hc1_1, seqLockInCost_def]; norm_num)
    (by rw [hc1_0, seqLockInCost_def]; norm_num) hOpt1
  change seqFinalReactions seqFalsePosNet (sels (1 : Fin 2).succ) = _
  rw [hSel2, hs1]; ext i; fin_cases i <;> simp [*]

/-- False-positive growth theorem for sequential gap-filling: on `seqFalsePosNet` and
growth-score-sorted `seqFalsePosMedia` (where medium `0` exhibits growth `1 > 0` and medium `1`
exhibits no-growth `0 ≤ 0` at `obsGrowthThresh = 0`), both `MIP-Seq` and `LP-Seq` trajectories
exist and select `{0}`, which forces strictly positive optimal biomass (`0 < x none`) on the
no-growth medium `1` under both unweighted pFBA and cost-weighted pFBA, even though the alternative
selection `![false, true]` achieves growth on medium `0` and zero biomass on medium `1`. -/
theorem exists_seq_falsePositive_growth :
    IsGrowthScoreSorted seqFalsePosMedia ∧
      0 < (seqFalsePosMedia 0).growthScore ∧ (seqFalsePosMedia 1).growthScore = 0 ∧
      costErrorConfig.obsGrowthThresh = 0 ∧
      (∃ sels costs, IsMipSeqTrajectory seqFalsePosNet seqFalsePosMedia sels costs) ∧
      (∃ sels costs, IsLpSeqTrajectory seqFalsePosNet seqFalsePosMedia sels costs) ∧
      (∀ sels costs, IsMipSeqTrajectory seqFalsePosNet seqFalsePosMedia sels costs →
        seqFinalReactions seqFalsePosNet (sels (Fin.last 2)) = ({0} : Finset (Fin 2))) ∧
      (∀ sels costs, IsLpSeqTrajectory seqFalsePosNet seqFalsePosMedia sels costs →
        seqFinalReactions seqFalsePosNet (sels (Fin.last 2)) = ({0} : Finset (Fin 2))) ∧
      (∀ x, IsPfbaOptimal (gatedNetwork seqFalsePosNet ![true, false])
          (seqFalsePosMedia 1) (seqFalsePosMedia 1).tradeoffAlpha x → 0 < x none) ∧
      (∀ x, IsCostPfbaOptimal (gatedNetwork seqFalsePosNet ![true, false])
          (seqFalsePosMedia 1) seqFalsePosNet.taxCost (seqFalsePosMedia 1).tradeoffAlpha x →
        0 < x none) ∧
      (∃ x, IsPfbaFeasible (gatedNetwork seqFalsePosNet ![false, true]) (seqFalsePosMedia 0) x ∧
        0 < x none) ∧
      (∀ x, IsPfbaFeasible (gatedNetwork seqFalsePosNet ![false, true]) (seqFalsePosMedia 1) x →
        x none = 0) := by
  have hsorted : IsGrowthScoreSorted seqFalsePosMedia :=
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hpf : ∀ k : Fin 2, ∃ x, IsPfbaFeasible seqFalsePosNet (seqFalsePosMedia k) x :=
    fun k ↦ ⟨_, seqFalsePos_feasible_R0 k⟩
  have hgf : ∀ k : Fin 2, ∃ y x, IsGfFeasible seqFalsePosNet (seqFalsePosMedia k) y x :=
    fun k ↦ ⟨_, _, (seqFalsePos_feasible_R0 k).isGfFeasible_allAvailable⟩
  have htax : ∀ i : Fin 2, 0 ≤ seqFalsePosNet.taxCost i := fun i ↦ by fin_cases i <;> simp; norm_num
  have halpha : ∀ k : Fin 2, 0 ≤ (seqFalsePosMedia k).tradeoffAlpha :=
    fun k ↦ by fin_cases k <;> simp
  have hneg : ∃ j₀, seqFalsePosNet.stoich j₀ none < 0 := ⟨3, by simp⟩
  refine ⟨hsorted, by simp, by simp, by simp,
    exists_isMipSeqTrajectory_of_stoich_neg seqFalsePosNet seqFalsePosMedia hgf halpha hneg,
    exists_isLpSeqTrajectory_of_stoich_neg seqFalsePosNet seqFalsePosMedia hpf htax halpha hneg,
    fun _ _ hM ↦ seqFalsePos_mip_final hM, fun _ _ hL ↦ seqFalsePos_lp_final hL,
    fun x hx ↦ seqFalsePos_gated_M1_pos (c := fun _ ↦ 1) (by norm_num) (by norm_num)
      (by simpa [seqFalsePosMedia_one] using hx.to_isCostPfbaOptimal),
    fun x hx ↦ seqFalsePos_gated_M1_pos (c := seqFalsePosNet.taxCost) (htax 0)
      (by simp; norm_num) (by simpa [seqFalsePosMedia_one] using hx),
    ⟨fun r ↦ match r with | none => 1 | some 0 => 0 | some 1 => 1, ⟨⟨fun j ↦ by
        rw [stoichFluxSum_gatedNetwork, seqFalsePosNet_stoichFluxSum]; fin_cases j <;> simp,
      fun i ↦ by fin_cases i <;> simp⟩,
      fun r ↦ by cases r with | none => norm_num | some i => fin_cases i <;> simp⟩, by norm_num⟩,
    fun x hx ↦ ?_⟩
  have hu0 := hx.le_upperBound 0
  simp only [gatedNetwork_upperBound, boolVec_apply, seqFalsePosNet_upperBound,
    Matrix.cons_val_zero, Fin.isValue, Bool.false_eq_true, ↓reduceIte, zero_mul] at hu0
  have hx0z : x (some 0) = 0 := le_antisymm hu0 (hx.nonneg (some 0))
  obtain ⟨_, _, hx1z⟩ := seqFalsePos_bounds 1
    (hx.mono_upperBound (net := seqFalsePosNet) (by simp) (fun i ↦ by fin_cases i <;> simp))
  exact le_antisymm (by linarith [hx1z rfl]) (hx.nonneg none)

end FalsePositiveGrowth

end MetabolicGapFill

end Papers.arxiv_2604_25233
