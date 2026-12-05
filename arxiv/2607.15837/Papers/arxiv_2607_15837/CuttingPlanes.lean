module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Ghannam, Ambros Gleixner, Gioni
   Mexi, Edward Lam, "A Numerically-safe Branch-Price-and-Cut Algorithm for the
   Length-Constrained Cycle Partition Problem", arXiv:2607.15837 (v1),
   https://arxiv.org/abs/2607.15837v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2607_15837.Labeling
public import Papers.arxiv_2607_15837.MasterProblem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cutting Planes: Subset Row Cuts, Clique Cuts, Lifting, and Cut-Augmented Duality

Formalizes Section 4 (`\label{sec:cuts}`, `main.tex:611–677`) of Mohammed Ghannam, Ambros
Gleixner, Gioni Mexi, and Edward Lam, *"A Numerically-safe Branch-Price-and-Cut Algorithm for the
Length-Constrained Cycle Partition Problem"*, `arXiv:2607.15837v1`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Subset Row Cuts (SRCs)**: `srcCoeff`, `srcRhs`, `srcCoeff_two_three_eq_one_iff`,
  `srcCoeff_two_three_eq_zero_iff`, `src_valid_of_isCyclePartition`,
  `src_valid_of_isSPBinaryFeasible`, `exists_fractional_violating_src_two_three`.
- **Discrepancy 1 (Eq. 4 index typo)**: `literalEq4Coeff`,
  `exists_counterexample_literal_eq4_src`.
- **SRC Pricing Resource, Discrepancy 2, and Jepsen Repair**: `ActiveSRC`, `srcLabelRedCost`,
  `srcCycleRedCost`, `srcLabelRedCost_eq_srcCycleRedCost`,
  `exists_counterexample_raw_src_dominance`, `srcRemainder`, `div_add_sub_div_mono_of_mod_le`,
  `div_add_sub_div_le_add_one`, `src_dominate_sound_jepsen`, `src_dominate_sound_of_mod_le`.
- **Clique Cuts**: `cycleConflictGraph`, `cliqueCut_valid_of_isCyclePartition`,
  `cliqueCut_valid_of_isSPBinaryFeasible`, `exists_fractional_violating_four_cliqueCut`.
- **Cut-Strengthened Master, Inheritance, Lifting & Weak Duality**: `ValidCutFamily`,
  `srcValidCutFamily`, `cliqueValidCutFamily`, `IsCutMPFeasible`, `mp_le_cutMP_le_sp`,
  `IsCutValidOnSubset`, `cut_inheritance`, `cut_lifting`, `IsCutMPDualFeasible`,
  `cutMP_weak_duality`, `cutMP_dual_le_card_of_isCyclePartition`.

## Formalization notes

1. In `arXiv:2607.15837v1` (`main.tex:620`, Eq. 4), the inner sum is printed as
   $\sum_{i \in C} a_i^C$ instead of $\sum_{i \in R} a_i^C$; `exists_counterexample_literal_eq4_src`
   refutes the literal formula on a 4-cycle with `R = {0, 1, 2}` and `k = 2`.
2. In `arXiv:2607.15837v1` (`main.tex:634–636`), the raw SRC dominance test
   $|R_r \cap \mathscr{N}(\ell_a)| \le |R_r \cap \mathscr{N}(\ell_b)|$ is unsound when
   `ℓ_a` has larger remainder modulo `k` (`exists_counterexample_raw_src_dominance`); the
   modulo-`k` and Jepsen penalty tests repair it (`src_dominate_sound_of_mod_le`,
   `src_dominate_sound_jepsen`).
-/

public section

namespace Papers.arxiv_2607_15837

open scoped Matrix

/-! ### 1. Subset Row Cuts (SRCs) and Chvátal–Gomory Validity -/

section SubsetRowCuts
variable {V : Type*}

/-- Subset row cut coefficient $\lfloor |R \cap V(C)| / k \rfloor$ for a cycle `C`. -/
def srcCoeff [DecidableEq V] {G : SimpleGraph V} (R : Finset V) (k : ℕ)
    (C : ElementaryCycle G) : ℕ :=
  (R ∩ C.nodes).card / k

lemma srcCoeff_def [DecidableEq V] {G : SimpleGraph V} (R : Finset V) (k : ℕ)
    (C : ElementaryCycle G) : srcCoeff R k C = (R ∩ C.nodes).card / k := by rfl

@[simp, grind =] lemma srcCoeff_apply [DecidableEq V] {G : SimpleGraph V} (R : Finset V) (k : ℕ)
    (C : ElementaryCycle G) : srcCoeff R k C = (R ∩ C.nodes).card / k := by rfl

/-- Subset row cut right-hand side $\lfloor |R| / k \rfloor$. -/
def srcRhs (R : Finset V) (k : ℕ) : ℕ :=
  R.card / k

lemma srcRhs_def (R : Finset V) (k : ℕ) : srcRhs R k = R.card / k := by rfl

@[simp, grind =] lemma srcRhs_apply (R : Finset V) (k : ℕ) : srcRhs R k = R.card / k := by rfl

/-- For `(k = 2, |R| = 3)`, the SRC right-hand side is `1`. -/
lemma srcRhs_two_three {R : Finset V} (hR : R.card = 3) : srcRhs R 2 = 1 := by
  rw [srcRhs_apply, hR]

/-- For `(k = 2, |R| = 3)`, `srcCoeff R 2 C = 1` iff `C` visits at least 2 nodes of `R`. -/
theorem srcCoeff_two_three_eq_one_iff [DecidableEq V] {G : SimpleGraph V} {R : Finset V}
    (hR : R.card = 3) (C : ElementaryCycle G) :
    srcCoeff R 2 C = 1 ↔ 2 ≤ (R ∩ C.nodes).card := by
  have hle : (R ∩ C.nodes).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hR
  rw [srcCoeff_apply]; omega

/-- For `(k = 2, |R| = 3)`, `srcCoeff R 2 C = 0` iff `C` visits at most 1 node of `R`. -/
theorem srcCoeff_two_three_eq_zero_iff [DecidableEq V] {G : SimpleGraph V} {R : Finset V}
    (hR : R.card = 3) (C : ElementaryCycle G) :
    srcCoeff R 2 C = 0 ↔ (R ∩ C.nodes).card ≤ 1 := by
  have hle : (R ∩ C.nodes).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hR
  rw [srcCoeff_apply]; omega

/-- **Chvátal–Gomory validity of SRCs on combinatorial cycle partitions**: for every `R ⊆ V`,
`k ≥ 1`, and cycle partition `P`, `∑ C ∈ P, srcCoeff R k C.1 ≤ srcRhs R k`. -/
theorem src_valid_of_isCyclePartition [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} (R : Finset V) {k : ℕ} (hk : 1 ≤ k)
    {P : Finset (FeasibleCycle G t q)} (hP : IsCyclePartition P) :
    ∑ C ∈ P, srcCoeff R k C.1 ≤ srcRhs R k := by
  rw [srcRhs_apply, Nat.le_div_iff_mul_le (by omega), mul_comm, Finset.mul_sum]
  have hle : ∑ C ∈ P, k * srcCoeff R k C.1 ≤ ∑ C ∈ P, (R ∩ C.1.nodes).card :=
    Finset.sum_le_sum fun C _ ↦ by rw [srcCoeff_apply]; exact Nat.mul_div_le _ k
  obtain ⟨hPdisj, hPcov⟩ := isCyclePartition_iff.mp hP
  have hdisj : (P : Set (FeasibleCycle G t q)).PairwiseDisjoint fun C ↦ R ∩ C.1.nodes :=
    fun C₁ h₁ C₂ h₂ hne ↦
      (hPdisj h₁ h₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hbiUnion : P.biUnion (fun C ↦ R ∩ C.1.nodes) = R := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨_, _, hiR, _⟩; exact hiR
    · intro hiR
      obtain ⟨C, hCP, hiC⟩ := Finset.mem_biUnion.mp (hPcov.symm ▸ Finset.mem_univ i)
      exact ⟨C, hCP, hiR, hiC⟩
  have hsum_eq : ∑ C ∈ P, (R ∩ C.1.nodes).card = R.card := by
    rw [← Finset.card_biUnion hdisj, hbiUnion]
  exact hle.trans_eq hsum_eq

/-- **Chvátal–Gomory validity of SRCs on binary `(SP)` solutions**. -/
theorem src_valid_of_isSPBinaryFeasible [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} (R : Finset V) {k : ℕ} (hk : 1 ≤ k)
    {x : FeasibleCycle G t q → ℝ} (hx : IsSPBinaryFeasible G t q x) :
    ∑ C : FeasibleCycle G t q, (srcCoeff R k C.1 : ℝ) * x C ≤ (srcRhs R k : ℝ) := by
  obtain ⟨hpart, hind, _⟩ := isCyclePartition_spBinarySupport hx
  rw [← hind]
  have hsum :
      (∑ C : FeasibleCycle G t q,
        (srcCoeff R k C.1 : ℝ) * cyclePartitionIndicator (spBinarySupport x) C) =
      ((∑ C ∈ spBinarySupport x, srcCoeff R k C.1 : ℕ) : ℝ) := by
    rw [Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ (spBinarySupport x))
      (fun C _ hC ↦ by simp [cyclePartitionIndicator_apply, hC])]
    refine Finset.sum_congr rfl fun C hC ↦ by simp [cyclePartitionIndicator_apply, hC]
  rw [hsum]
  exact Nat.cast_le.mpr (src_valid_of_isCyclePartition R hk hpart)

/-- **Fractional violation witness for `(k = 2, |R| = 3)` SRC**: on `K₃` with `t ≡ 1`, `q ≡ 2`,
assigning weight `1/2` to the three 2-cycles is `(MP)`-feasible and violates the SRC
(`LHS = 3/2 > 1 = RHS`). -/
theorem exists_fractional_violating_src_two_three :
    ∃ (G : SimpleGraph (Fin 3)) (t : Fin 3 → Fin 3 → ℝ) (q : Fin 3 → ℝ) (R : Finset (Fin 3))
      (x : FeasibleCycle G t q → ℝ),
      (∀ u v, t u v = t v u) ∧ (∀ u v, G.Adj u v → 0 ≤ t u v) ∧ (∀ i, 0 < q i) ∧
      R.card = 3 ∧
      LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x ∧
      (srcRhs R 2 : ℝ) < ∑ C : FeasibleCycle G t q, (srcCoeff R 2 C.1 : ℝ) * x C := by
  let G : SimpleGraph (Fin 3) := ⊤
  let t : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
  let q : Fin 3 → ℝ := fun _ ↦ 2
  let c01 : FeasibleCycle G t q :=
    ⟨ElementaryCycle.twoCycle (show G.Adj 0 1 by decide), by
      rw [ElementaryCycle.isLengthFeasible_iff, ElementaryCycle.travelTime_twoCycle,
        ElementaryCycle.critTime_twoCycle]; norm_num [t, q]⟩
  let c12 : FeasibleCycle G t q :=
    ⟨ElementaryCycle.twoCycle (show G.Adj 1 2 by decide), by
      rw [ElementaryCycle.isLengthFeasible_iff, ElementaryCycle.travelTime_twoCycle,
        ElementaryCycle.critTime_twoCycle]; norm_num [t, q]⟩
  let c20 : FeasibleCycle G t q :=
    ⟨ElementaryCycle.twoCycle (show G.Adj 2 0 by decide), by
      rw [ElementaryCycle.isLengthFeasible_iff, ElementaryCycle.travelTime_twoCycle,
        ElementaryCycle.critTime_twoCycle]; norm_num [t, q]⟩
  have hne01_12 : c01 ≠ c12 := fun h ↦ by
    have := congrArg (fun C : FeasibleCycle G t q ↦ (0 : Fin 3) ∈ C.1.nodes) h
    simp [c01, c12] at this
  have hne01_20 : c01 ≠ c20 := fun h ↦ by
    have := congrArg (fun C : FeasibleCycle G t q ↦ (1 : Fin 3) ∈ C.1.nodes) h
    simp [c01, c20] at this
  have hne12_20 : c12 ≠ c20 := fun h ↦ by
    have := congrArg (fun C : FeasibleCycle G t q ↦ (2 : Fin 3) ∈ C.1.nodes) h
    have h0 := congrArg (fun C : FeasibleCycle G t q ↦ (1 : Fin 3) ∈ C.1.nodes) h
    simp [c12, c20] at h0
  let S : Finset (FeasibleCycle G t q) := {c01, c12, c20}
  let x : FeasibleCycle G t q → ℝ := fun C ↦ if C ∈ S then (1 / 2 : ℝ) else 0
  have hsum_S : ∀ f : FeasibleCycle G t q → ℝ,
      (∑ C : FeasibleCycle G t q, f C * x C) = (f c01 + f c12 + f c20) * (1 / 2) := fun f ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun C _ hC ↦ by simp [x, hC])]
    have hcongr : (∑ C ∈ S, f C * x C) = ∑ C ∈ S, f C * (1 / 2) :=
      Finset.sum_congr rfl fun C hC ↦ by simp [x, hC]
    rw [hcongr, ← Finset.sum_mul]
    dsimp only [S]
    rw [Finset.sum_insert (by simp [hne01_12, hne01_20]),
      Finset.sum_insert (by simp [hne12_20]), Finset.sum_singleton]
    ring
  refine ⟨G, t, q, Finset.univ, x, fun _ _ ↦ rfl, fun _ _ _ ↦ zero_le_one, fun _ ↦ by norm_num,
    by decide, ?_, ?_⟩
  · rw [LinearProgramming.isPrimalFeasible_iff]
    refine ⟨funext fun i ↦ ?_, fun C ↦ by dsimp only [x]; split_ifs <;> norm_num⟩
    simp only [Matrix.mulVec, dotProduct, mpMatrix_apply]
    rw [hsum_S (fun C ↦ cycleIncidence i C.1)]
    fin_cases i <;> simp [c01, c12, c20] <;> norm_num
  · rw [hsum_S (fun C ↦ (srcCoeff Finset.univ 2 C.1 : ℝ))]
    have h1 : srcCoeff Finset.univ 2 c01.1 = 1 := by simp [c01]
    have h2 : srcCoeff Finset.univ 2 c12.1 = 1 := by simp [c12]
    have h3 : srcCoeff Finset.univ 2 c20.1 = 1 := by simp [c20]
    rw [h1, h2, h3, srcRhs_two_three (by decide)]
    norm_num

/-! ### 2. Discrepancy 1: Literal Eq. 4 Index Typo (`main.tex:620`) -/

/-- Literal coefficient $\lfloor |V(C)| / k \rfloor$ from the printed index $i \in C$ in
Eq. 4 (`main.tex:620`), instead of the intended $i \in R$. -/
def literalEq4Coeff [DecidableEq V] {G : SimpleGraph V} (k : ℕ) (C : ElementaryCycle G) : ℕ :=
  C.nodes.card / k

lemma literalEq4Coeff_def [DecidableEq V] {G : SimpleGraph V} (k : ℕ) (C : ElementaryCycle G) :
    literalEq4Coeff k C = C.nodes.card / k := by rfl

@[simp, grind =] lemma literalEq4Coeff_apply [DecidableEq V] {G : SimpleGraph V} (k : ℕ)
    (C : ElementaryCycle G) : literalEq4Coeff k C = C.nodes.card / k := by rfl

/-- **Discrepancy 1 (`main.tex:620`, Eq. 4)**: on `K₄` with `t ≡ 1`, `q ≡ 4`, `R = {0, 1, 2}`,
and `k = 2`, the valid integer 4-cycle partition `P = {[0, 1, 2, 3]}` violates the literal printed
Eq. 4 inequality (`LHS = 4/2 = 2 > 1 = 3/2 = RHS`). -/
theorem exists_counterexample_literal_eq4_src :
    ∃ (G : SimpleGraph (Fin 4)) (t : Fin 4 → Fin 4 → ℝ) (q : Fin 4 → ℝ) (R : Finset (Fin 4))
      (P : Finset (FeasibleCycle G t q)),
      (∀ u v, t u v = t v u) ∧ (∀ u v, G.Adj u v → 0 ≤ t u v) ∧ (∀ i, 0 < q i) ∧
      R.card = 3 ∧ IsCyclePartition P ∧
      srcRhs R 2 < ∑ C ∈ P, literalEq4Coeff 2 C.1 := by
  let G : SimpleGraph (Fin 4) := ⊤
  let t : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 1
  let q : Fin 4 → ℝ := fun _ ↦ 4
  let pc : PreCycle G :=
    ⟨[0, 1, 2, 3], by simp, by decide, fun _ k ↦ by fin_cases k <;> decide⟩
  have hnodes : (ElementaryCycle.mk pc).nodes = Finset.univ := by
    ext x; fin_cases x <;> simp [pc]
  have hfeas : (ElementaryCycle.mk pc).IsLengthFeasible t q := by
    rw [ElementaryCycle.isLengthFeasible_iff,
      ElementaryCycle.travelTime_const_one_eq_card_of_two_le _ (by simp [hnodes]),
      ElementaryCycle.critTime_def, Finset.inf'_const]
    simp [hnodes]
  let C4 : FeasibleCycle G t q := ⟨ElementaryCycle.mk pc, hfeas⟩
  let R : Finset (Fin 4) := {0, 1, 2}
  refine ⟨G, t, q, R, {C4}, fun _ _ ↦ rfl, fun _ _ _ ↦ zero_le_one, fun _ ↦ by norm_num,
    by decide, ?_, ?_⟩
  · rw [isCyclePartition_iff]
    exact ⟨by simp, by simpa [C4] using hnodes⟩
  · rw [Finset.sum_singleton, literalEq4Coeff_apply, srcRhs_apply]
    have hcard : C4.1.nodes.card = 4 := by simp [C4, hnodes]
    have hR : R.card = 3 := by decide
    omega

end SubsetRowCuts

/-! ### 3. SRC Pricing Resource, Discrepancy 2, and Jepsen Mod-`k` Repair -/

section SRCPricingAndDominance
variable {V : Type*}

/-- Active subset row cut in the pricing subproblem, carrying node subset `R`, divisor `k > 0`,
and nonnegative dual penalty `μ = -σ ≥ 0` (where `σ ≤ 0` is the dual of the `≤` cut). -/
structure ActiveSRC (V : Type*) where
  /-- Subset `R` of vertices participating in the subset row cut. -/
  nodes : Finset V
  /-- Positive integer Chvátal–Gomory divisor `k > 0`. -/
  divisor : ℕ
  divisor_pos : 0 < divisor
  /-- Nonnegative dual penalty `μ = -σ ≥ 0` associated with the cut. -/
  μ : ℝ
  μ_nonneg : 0 ≤ μ

/-- SRC-augmented reduced cost of a path label `ℓ`. -/
def srcLabelRedCost [DecidableEq V] {ι : Type*} [Fintype ι] (cuts : ι → ActiveSRC V)
    (ℓ : PathLabel V) : ℝ :=
  ℓ.redCost + ∑ r : ι, (cuts r).μ * ((((cuts r).nodes ∩ ℓ.nodes).card / (cuts r).divisor : ℕ) : ℝ)

lemma srcLabelRedCost_def [DecidableEq V] {ι : Type*} [Fintype ι] (cuts : ι → ActiveSRC V)
    (ℓ : PathLabel V) :
    srcLabelRedCost cuts ℓ =
      ℓ.redCost +
        ∑ r : ι, (cuts r).μ * ((((cuts r).nodes ∩ ℓ.nodes).card / (cuts r).divisor : ℕ) : ℝ) := by
  rfl

@[simp, grind =] lemma srcLabelRedCost_apply [DecidableEq V] {ι : Type*} [Fintype ι]
    (cuts : ι → ActiveSRC V) (ℓ : PathLabel V) :
    srcLabelRedCost cuts ℓ =
      ℓ.redCost +
        ∑ r : ι, (cuts r).μ * ((((cuts r).nodes ∩ ℓ.nodes).card / (cuts r).divisor : ℕ) : ℝ) := by
  rfl

/-- SRC-augmented reduced cost of a complete elementary cycle `C`. -/
def srcCycleRedCost [DecidableEq V] {G : SimpleGraph V} {ι : Type*} [Fintype ι]
    (π : V → ℝ) (cuts : ι → ActiveSRC V) (C : ElementaryCycle G) : ℝ :=
  reducedCost π C + ∑ r : ι, (cuts r).μ * (srcCoeff (cuts r).nodes (cuts r).divisor C : ℝ)

lemma srcCycleRedCost_def [DecidableEq V] {G : SimpleGraph V} {ι : Type*} [Fintype ι]
    (π : V → ℝ) (cuts : ι → ActiveSRC V) (C : ElementaryCycle G) :
    srcCycleRedCost π cuts C =
      reducedCost π C + ∑ r : ι, (cuts r).μ * (srcCoeff (cuts r).nodes (cuts r).divisor C : ℝ) := by
  rfl

@[simp, grind =] lemma srcCycleRedCost_apply [DecidableEq V] {G : SimpleGraph V} {ι : Type*}
    [Fintype ι] (π : V → ℝ) (cuts : ι → ActiveSRC V) (C : ElementaryCycle G) :
    srcCycleRedCost π cuts C =
      reducedCost π C + ∑ r : ι, (cuts r).μ * (srcCoeff (cuts r).nodes (cuts r).divisor C : ℝ) := by
  rfl

/-- On any closed valid label, `srcLabelRedCost` agrees identically with `srcCycleRedCost`. -/
theorem srcLabelRedCost_eq_srcCycleRedCost [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q π : V → ℝ} {s : V} {ℓ : PathLabel V} {ι : Type*} [Fintype ι]
    (cuts : ι → ActiveSRC V) (hv : ValidLabel G t q π s ℓ) (hne : ℓ.tail ≠ [])
    (hlast : ℓ.last = s) :
    srcLabelRedCost cuts ℓ = srcCycleRedCost π cuts (hv.toElementaryCycle hne hlast) := by
  rw [srcLabelRedCost_apply, srcCycleRedCost_apply, hv.reducedCost_toElementaryCycle hne hlast]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [srcCoeff_apply, hv.nodes_toElementaryCycle hne hlast]

/-- **Discrepancy 2 (`main.tex:634–636`, raw SRC dominance counterexample)**:
two valid labels `ℓ_a, ℓ_b` at the same vertex satisfy all raw paper dominance conditions
(`last =`, `srcLabelRedCost ≤`, `time ≤`, `nodes ⊆`, and
`|R ∩ ℓ_a.nodes| = 1 ≤ 2 = |R ∩ ℓ_b.nodes|`), yet extending both by `w = [3, 0]` produces a
strictly worse SRC reduced cost for `ℓ_a`. -/
theorem exists_counterexample_raw_src_dominance :
    ∃ (G : SimpleGraph (Fin 4)) (t : Fin 4 → Fin 4 → ℝ) (q π : Fin 4 → ℝ) (s : Fin 4)
      (cuts : Unit → ActiveSRC (Fin 4)) (ℓ_a ℓ_b : PathLabel (Fin 4)) (w : List (Fin 4)),
      (∀ u v, t u v = t v u) ∧ (∀ u v, G.Adj u v → 0 ≤ t u v) ∧ (∀ i, 0 < q i) ∧
      (cuts ()).nodes.card = 3 ∧ (cuts ()).divisor = 2 ∧ 0 < (cuts ()).μ ∧
      ValidLabel G t q π s ℓ_a ∧ ValidLabel G t q π s ℓ_b ∧
      ℓ_a.last = ℓ_b.last ∧
      srcLabelRedCost cuts ℓ_a ≤ srcLabelRedCost cuts ℓ_b ∧
      ℓ_a.time ≤ ℓ_b.time ∧ ℓ_a.nodes ⊆ ℓ_b.nodes ∧
      ((cuts ()).nodes ∩ ℓ_a.nodes).card ≤ ((cuts ()).nodes ∩ ℓ_b.nodes).card ∧
      w ≠ [] ∧ w.Nodup ∧ Disjoint w.toFinset ℓ_b.nodes ∧
      w.getLastD ℓ_b.last = s ∧ s ∉ w.dropLast ∧ (ℓ_b.last :: w).IsChain G.Adj ∧
      (extendWalk t q π ℓ_b w).time ≤ (extendWalk t q π ℓ_b w).minCrit ∧
      srcLabelRedCost cuts (extendWalk t q π ℓ_b w) <
        srcLabelRedCost cuts (extendWalk t q π ℓ_a w) := by
  let G : SimpleGraph (Fin 4) := ⊤
  let t : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 1
  let q : Fin 4 → ℝ := fun _ ↦ 10
  let π : Fin 4 → ℝ := ![0, 0, 1, 0]
  let cut0 : ActiveSRC (Fin 4) := ⟨{1, 2, 3}, 2, by decide, 1, zero_le_one⟩
  let cuts : Unit → ActiveSRC (Fin 4) := fun _ ↦ cut0
  let ℓ_a : PathLabel (Fin 4) := extendLabel t q π (initialLabel q 0) 1
  let ℓ_b : PathLabel (Fin 4) := extendLabel t q π (extendLabel t q π (initialLabel q 0) 2) 1
  let w : List (Fin 4) := [3, 0]
  have hva : ValidLabel G t q π 0 ℓ_a :=
    validLabel_extendLabel (validLabel_initialLabel G) (by simp) (by simp [G]) (by simp)
  have hvb : ValidLabel G t q π 0 ℓ_b :=
    validLabel_extendLabel
      (validLabel_extendLabel (validLabel_initialLabel G) (by simp) (by simp [G]) (by simp))
      (by simp) (by simp [G]) (by simp)
  have ha_nodes : ℓ_a.nodes = {1} := by simp [ℓ_a]
  have hb_nodes : ℓ_b.nodes = {1, 2} := by simp [ℓ_b]
  have ha_card : (cut0.nodes ∩ ℓ_a.nodes).card = 1 := by rw [ha_nodes]; decide
  have hb_card : (cut0.nodes ∩ ℓ_b.nodes).card = 2 := by rw [hb_nodes]; decide
  have ha_ext_nodes : (extendWalk t q π ℓ_a w).nodes = {0, 1, 3} := by
    simp only [extendWalk_nodes, ha_nodes, w]; decide
  have hb_ext_nodes : (extendWalk t q π ℓ_b w).nodes = {0, 1, 2, 3} := by
    simp only [extendWalk_nodes, hb_nodes, w]; decide
  have ha_ext_card : (cut0.nodes ∩ (extendWalk t q π ℓ_a w).nodes).card = 2 := by
    rw [ha_ext_nodes]; decide
  have hb_ext_card : (cut0.nodes ∩ (extendWalk t q π ℓ_b w).nodes).card = 3 := by
    rw [hb_ext_nodes]; decide
  refine ⟨G, t, q, π, 0, cuts, ℓ_a, ℓ_b, w, fun _ _ ↦ rfl, fun _ _ _ ↦ zero_le_one,
    fun _ ↦ by norm_num, by decide, rfl, zero_lt_one, hva, hvb, by simp [ℓ_a, ℓ_b], ?_, ?_, ?_, ?_,
    by simp [w], by decide, ?_, by simp [ℓ_b, w], by decide, by simp [ℓ_b, w, G], ?_, ?_⟩
  · simp only [srcLabelRedCost_apply, Fintype.sum_unique, cuts, ha_card, hb_card]
    norm_num [ℓ_a, ℓ_b, π, cut0]
  · norm_num [ℓ_a, ℓ_b, t]
  · rw [ha_nodes, hb_nodes]; decide
  · dsimp only [cuts]; rw [ha_card, hb_card]; decide
  · rw [hb_nodes]; decide
  · norm_num [ℓ_b, w, t, q, walkTime_cons_cons, walkTime_singleton, extendWalk_minCrit]
  · simp only [srcLabelRedCost_apply, Fintype.sum_unique, cuts, ha_ext_card, hb_ext_card]
    norm_num [ℓ_a, ℓ_b, w, π, cut0]

/-- Remainder resource $\tilde{\rho}_r(S) = |R_r \cap S| \bmod k_r$ (Jepsen et al.). -/
def srcRemainder [DecidableEq V] (R : Finset V) (k : ℕ) (S : Finset V) : ℕ :=
  (R ∩ S).card % k

lemma srcRemainder_def [DecidableEq V] (R : Finset V) (k : ℕ) (S : Finset V) :
    srcRemainder R k S = (R ∩ S).card % k := by rfl

@[simp, grind =] lemma srcRemainder_apply [DecidableEq V] (R : Finset V) (k : ℕ) (S : Finset V) :
    srcRemainder R k S = (R ∩ S).card % k := by rfl

private lemma div_add_sub_div_eq_mod_add_div (a m : ℕ) {k : ℕ} (hk : 0 < k) :
    (a + m) / k - a / k = (a % k + m) / k := by
  have hdecomp : a + m = k * (a / k) + (a % k + m) := by
    have h := Nat.div_add_mod a k; omega
  rw [hdecomp, Nat.mul_add_div hk, Nat.add_sub_cancel_left]

/-- Modulo-`k` increment monotonicity: if `a % k ≤ b % k`, adding `m` triggers at most as many
new multiples of `k` starting from `a` as from `b`. -/
theorem div_add_sub_div_mono_of_mod_le {a b m k : ℕ} (hk : 0 < k) (hmod : a % k ≤ b % k) :
    (a + m) / k - a / k ≤ (b + m) / k - b / k := by
  rw [div_add_sub_div_eq_mod_add_div a m hk, div_add_sub_div_eq_mod_add_div b m hk]
  exact Nat.div_le_div_right (Nat.add_le_add_right hmod m)

/-- Sharp Jepsen increment bound: adding `m` triggers at most one extra multiple of `k` from `a`
compared to `b`, and only when `b % k < a % k`. -/
theorem div_add_sub_div_le_add_one {a b m k : ℕ} (hk : 0 < k) :
    (a + m) / k - a / k ≤ (b + m) / k - b / k + if b % k < a % k then 1 else 0 := by
  split_ifs with hlt
  · rw [div_add_sub_div_eq_mod_add_div a m hk, div_add_sub_div_eq_mod_add_div b m hk]
    have ha_lt : a % k < k := Nat.mod_lt a hk
    calc (a % k + m) / k ≤ (b % k + m + k) / k := Nat.div_le_div_right (by omega)
      _ = (b % k + m) / k + 1 := Nat.add_div_right _ hk
  · rw [add_zero]
    exact div_add_sub_div_mono_of_mod_le hk (Nat.le_of_not_lt hlt)

private lemma srcLabelRedCost_extendWalk_le [DecidableEq V] {t : V → V → ℝ} {q π : V → ℝ}
    {ι : Type*} [Fintype ι] (cuts : ι → ActiveSRC V) {ℓ_a ℓ_b : PathLabel V}
    (hsub : ℓ_a.nodes ⊆ ℓ_b.nodes)
    (hjepsen : srcLabelRedCost cuts ℓ_a +
      ∑ r ∈ Finset.univ.filter (fun r ↦
        srcRemainder (cuts r).nodes (cuts r).divisor ℓ_b.nodes <
          srcRemainder (cuts r).nodes (cuts r).divisor ℓ_a.nodes), (cuts r).μ ≤
      srcLabelRedCost cuts ℓ_b)
    {w : List V} (hw_disj : Disjoint w.toFinset ℓ_b.nodes) :
    srcLabelRedCost cuts (extendWalk t q π ℓ_a w) ≤
      srcLabelRedCost cuts (extendWalk t q π ℓ_b w) := by
  have hdisj_a : Disjoint w.toFinset ℓ_a.nodes := Finset.disjoint_of_subset_right hsub hw_disj
  have hcard_union : ∀ (R S : Finset V), Disjoint w.toFinset S →
      (R ∩ (S ∪ w.toFinset)).card = (R ∩ S).card + (R ∩ w.toFinset).card := fun R S hd ↦ by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
    exact hd.symm.mono Finset.inter_subset_right Finset.inter_subset_right
  have hterm : ∀ r : ι,
      (cuts r).μ * ((((cuts r).nodes ∩ (extendWalk t q π ℓ_a w).nodes).card /
          (cuts r).divisor : ℕ) : ℝ) -
        (cuts r).μ * ((((cuts r).nodes ∩ ℓ_a.nodes).card / (cuts r).divisor : ℕ) : ℝ) ≤
      (cuts r).μ * ((((cuts r).nodes ∩ (extendWalk t q π ℓ_b w).nodes).card /
          (cuts r).divisor : ℕ) : ℝ) -
        (cuts r).μ * ((((cuts r).nodes ∩ ℓ_b.nodes).card / (cuts r).divisor : ℕ) : ℝ) +
        if srcRemainder (cuts r).nodes (cuts r).divisor ℓ_b.nodes <
            srcRemainder (cuts r).nodes (cuts r).divisor ℓ_a.nodes
        then (cuts r).μ else 0 := fun r ↦ by
    rw [extendWalk_nodes, extendWalk_nodes,
      hcard_union (cuts r).nodes ℓ_a.nodes hdisj_a,
      hcard_union (cuts r).nodes ℓ_b.nodes hw_disj]
    set a := ((cuts r).nodes ∩ ℓ_a.nodes).card
    set b := ((cuts r).nodes ∩ ℓ_b.nodes).card
    set m := ((cuts r).nodes ∩ w.toFinset).card
    set k := (cuts r).divisor
    have hk : 0 < k := (cuts r).divisor_pos
    have hnat := div_add_sub_div_le_add_one (a := a) (b := b) (m := m) hk
    have ha_le : a / k ≤ (a + m) / k := Nat.div_le_div_right (Nat.le_add_right a m)
    have hb_le : b / k ≤ (b + m) / k := Nat.div_le_div_right (Nat.le_add_right b m)
    have hreal : (((a + m) / k : ℕ) : ℝ) - ((a / k : ℕ) : ℝ) ≤
        (((b + m) / k : ℕ) : ℝ) - ((b / k : ℕ) : ℝ) +
          if b % k < a % k then (1 : ℝ) else 0 := by
      have hcast : (((a + m) / k - a / k : ℕ) : ℝ) ≤
          (((b + m) / k - b / k + if b % k < a % k then 1 else 0 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      rw [Nat.cast_sub ha_le, Nat.cast_add, Nat.cast_sub hb_le] at hcast
      simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hcast
    have hmul := mul_le_mul_of_nonneg_left hreal (cuts r).μ_nonneg
    simp only [srcRemainder_apply]
    split_ifs at hmul ⊢ <;> linarith
  have hsum_le := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hterm r
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter] at hsum_le
  simp only [srcLabelRedCost_apply, extendWalk_redCost] at hjepsen ⊢
  linarith

/-- **Jepsen et al. sharp SRC dominance soundness**: if `ℓ_a` and `ℓ_b` end at the same vertex,
`ℓ_a.time ≤ ℓ_b.time`, `ℓ_a.nodes ⊆ ℓ_b.nodes`, and
`srcLabelRedCost cuts ℓ_a + ∑_{r : rem(ℓ_b) < rem(ℓ_a)} μ_r ≤ srcLabelRedCost cuts ℓ_b`,
then every feasible closing suffix `w` for `ℓ_b` yields a feasible cycle `C_a` extending `ℓ_a`
with `srcCycleRedCost π cuts C_a.1 ≤ srcLabelRedCost cuts (extendWalk t q π ℓ_b w)`. -/
theorem src_dominate_sound_jepsen [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    (ht : ∀ u v, t u v = t v u) {q π : V → ℝ} {s : V} {ι : Type*} [Fintype ι]
    (cuts : ι → ActiveSRC V) {ℓ_a ℓ_b : PathLabel V}
    (hva : ValidLabel G t q π s ℓ_a) (hvb : ValidLabel G t q π s ℓ_b)
    (hlast : ℓ_a.last = ℓ_b.last) (htime : ℓ_a.time ≤ ℓ_b.time) (hsub : ℓ_a.nodes ⊆ ℓ_b.nodes)
    (hjepsen : srcLabelRedCost cuts ℓ_a +
      ∑ r ∈ Finset.univ.filter (fun r ↦
        srcRemainder (cuts r).nodes (cuts r).divisor ℓ_b.nodes <
          srcRemainder (cuts r).nodes (cuts r).divisor ℓ_a.nodes), (cuts r).μ ≤
      srcLabelRedCost cuts ℓ_b)
    {w : List V} (hw_ne : w ≠ []) (hw_nd : w.Nodup) (hw_disj : Disjoint w.toFinset ℓ_b.nodes)
    (hw_last : w.getLastD ℓ_b.last = s) (hw_drop : s ∉ w.dropLast)
    (hw_chain : (ℓ_b.last :: w).IsChain G.Adj)
    (hfeas_b : (extendWalk t q π ℓ_b w).time ≤ (extendWalk t q π ℓ_b w).minCrit) :
    ∃ C_a : FeasibleCycle G t q,
      srcCycleRedCost π cuts C_a.1 ≤ srcLabelRedCost cuts (extendWalk t q π ℓ_b w) := by
  have hs_w : s ∈ w := by
    have hlast_eq : w.getLast hw_ne = s := by
      cases w with
      | nil => exact absurd rfl hw_ne
      | cons x xs =>
        have hget : ∀ (l : List V) (d : V) (h : l ≠ []), l.getLastD d = l.getLast h := by
          intro l; induction l with
          | nil => intro _ h; exact absurd rfl h
          | cons a r ih =>
            intro d _; cases r with
            | nil => rfl
            | cons b r' => simp [List.getLastD, List.getLast_cons]
        rwa [← hget (x :: xs) ℓ_b.last hw_ne]
    exact hlast_eq ▸ List.getLast_mem hw_ne
  have hs_a : s ∉ ℓ_a.nodes := fun hs ↦
    Finset.disjoint_left.mp hw_disj (List.mem_toFinset.mpr hs_w) (hsub hs)
  have hva' := validLabel_extendWalk hva hs_a hw_nd
    (Finset.disjoint_of_subset_right hsub hw_disj) hw_drop (hlast ▸ hw_chain)
  have hcrit : (extendWalk t q π ℓ_b w).minCrit ≤ (extendWalk t q π ℓ_a w).minCrit := by
    rw [extendWalk_minCrit hw_ne, extendWalk_minCrit hw_ne]
    exact min_le_min (minCrit_ge_of_subset hva hvb hsub) le_rfl
  have htime' : (extendWalk t q π ℓ_a w).time ≤ (extendWalk t q π ℓ_b w).time := by
    rw [extendWalk_time, extendWalk_time, hlast]; linarith
  have hne_a : (extendWalk t q π ℓ_a w).tail ≠ [] := by simp [hw_ne]
  have hlast_a : (extendWalk t q π ℓ_a w).last = s := by simpa [hlast] using hw_last
  refine ⟨⟨hva'.toElementaryCycle hne_a hlast_a,
    (hva'.isLengthFeasible_toElementaryCycle ht hne_a hlast_a).mpr
      (htime'.trans (hfeas_b.trans hcrit))⟩, ?_⟩
  rw [← srcLabelRedCost_eq_srcCycleRedCost cuts hva' hne_a hlast_a]
  exact srcLabelRedCost_extendWalk_le cuts hsub hjepsen hw_disj

/-- **Modulo-`k` SRC dominance soundness**: replacing the paper's raw cardinality check with
`srcRemainder (cuts r).nodes (cuts r).divisor ℓ_a.nodes ≤ srcRemainder ... ℓ_b.nodes` for all `r`
yields a sound dominance rule. -/
theorem src_dominate_sound_of_mod_le [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    (ht : ∀ u v, t u v = t v u) {q π : V → ℝ} {s : V} {ι : Type*} [Fintype ι]
    (cuts : ι → ActiveSRC V) {ℓ_a ℓ_b : PathLabel V}
    (hva : ValidLabel G t q π s ℓ_a) (hvb : ValidLabel G t q π s ℓ_b)
    (hlast : ℓ_a.last = ℓ_b.last)
    (hrc : srcLabelRedCost cuts ℓ_a ≤ srcLabelRedCost cuts ℓ_b)
    (htime : ℓ_a.time ≤ ℓ_b.time) (hsub : ℓ_a.nodes ⊆ ℓ_b.nodes)
    (hmod : ∀ r : ι,
      srcRemainder (cuts r).nodes (cuts r).divisor ℓ_a.nodes ≤
        srcRemainder (cuts r).nodes (cuts r).divisor ℓ_b.nodes)
    {w : List V} (hw_ne : w ≠ []) (hw_nd : w.Nodup) (hw_disj : Disjoint w.toFinset ℓ_b.nodes)
    (hw_last : w.getLastD ℓ_b.last = s) (hw_drop : s ∉ w.dropLast)
    (hw_chain : (ℓ_b.last :: w).IsChain G.Adj)
    (hfeas_b : (extendWalk t q π ℓ_b w).time ≤ (extendWalk t q π ℓ_b w).minCrit) :
    ∃ C_a : FeasibleCycle G t q,
      srcCycleRedCost π cuts C_a.1 ≤ srcLabelRedCost cuts (extendWalk t q π ℓ_b w) := by
  have hempty : Finset.univ.filter (fun r : ι ↦
      srcRemainder (cuts r).nodes (cuts r).divisor ℓ_b.nodes <
        srcRemainder (cuts r).nodes (cuts r).divisor ℓ_a.nodes) = ∅ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_lt]
    exact hmod r
  have hjepsen : srcLabelRedCost cuts ℓ_a +
      ∑ r ∈ Finset.univ.filter (fun r ↦
        srcRemainder (cuts r).nodes (cuts r).divisor ℓ_b.nodes <
          srcRemainder (cuts r).nodes (cuts r).divisor ℓ_a.nodes), (cuts r).μ ≤
      srcLabelRedCost cuts ℓ_b := by
    rw [hempty, Finset.sum_empty, add_zero]
    exact hrc
  exact src_dominate_sound_jepsen ht cuts hva hvb hlast htime hsub hjepsen
    hw_ne hw_nd hw_disj hw_last hw_drop hw_chain hfeas_b

end SRCPricingAndDominance

/-! ### 4. Clique Cuts (`main.tex:638–653`) -/

section CliqueCuts
variable {V : Type*}

/-- Conflict graph on feasible cycles $\Omega$: two distinct cycles are adjacent iff they share
at least one vertex. -/
def cycleConflictGraph [DecidableEq V] (G : SimpleGraph V) (t : V → V → ℝ) (q : V → ℝ) :
    SimpleGraph (FeasibleCycle G t q) where
  Adj C₁ C₂ := C₁ ≠ C₂ ∧ ¬ Disjoint C₁.1.nodes C₂.1.nodes
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] lemma cycleConflictGraph_adj [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} {C₁ C₂ : FeasibleCycle G t q} :
    (cycleConflictGraph G t q).Adj C₁ C₂ ↔ C₁ ≠ C₂ ∧ ¬ Disjoint C₁.1.nodes C₂.1.nodes := by rfl

/-- Every clique `Q` in `cycleConflictGraph G t q` intersects any cycle partition `P` in at most
one cycle. -/
theorem cliqueCut_valid_of_isCyclePartition [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {Q : Finset (FeasibleCycle G t q)}
    (hQ : (cycleConflictGraph G t q).IsClique (Q : Set (FeasibleCycle G t q)))
    {P : Finset (FeasibleCycle G t q)} (hP : IsCyclePartition P) :
    (P ∩ Q).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun C₁ h₁ C₂ h₂ ↦ ?_
  by_contra hne
  have hQ_adj := hQ (Finset.mem_inter.mp h₁).2 (Finset.mem_inter.mp h₂).2 hne
  exact hQ_adj.2
    ((isCyclePartition_iff.mp hP).1 (Finset.mem_inter.mp h₁).1 (Finset.mem_inter.mp h₂).1 hne)

/-- Every clique `Q` in `cycleConflictGraph G t q` yields a valid inequality `∑ C ∈ Q, x C ≤ 1`
on all binary `(SP)` solutions `x`. -/
theorem cliqueCut_valid_of_isSPBinaryFeasible [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {Q : Finset (FeasibleCycle G t q)}
    (hQ : (cycleConflictGraph G t q).IsClique (Q : Set (FeasibleCycle G t q)))
    {x : FeasibleCycle G t q → ℝ} (hx : IsSPBinaryFeasible G t q x) :
    ∑ C ∈ Q, x C ≤ 1 := by
  obtain ⟨hpart, hind, _⟩ := isCyclePartition_spBinarySupport hx
  rw [← hind]
  have hfilter : Q.filter (fun C ↦ C ∈ spBinarySupport x) = spBinarySupport x ∩ Q := by
    ext C; simp [Finset.mem_inter, and_comm]
  have hsum : ∑ C ∈ Q, cyclePartitionIndicator (spBinarySupport x) C =
      ((spBinarySupport x ∩ Q).card : ℝ) := by
    simp only [cyclePartitionIndicator_apply, Finset.sum_boole, hfilter]
  rw [hsum]
  exact_mod_cast cliqueCut_valid_of_isCyclePartition hQ hpart

/-- **Fractional violation witness for a 4-clique cut (`main.tex:651`)**: on `K₄` with `t ≡ 1`,
`q ≡ 3`, the four 3-cycles form a 4-clique `Q` in `cycleConflictGraph` violated by the
`(MP)`-feasible vector assigning weight `1/3` to each (`∑ C ∈ Q, x C = 4/3 > 1`). -/
theorem exists_fractional_violating_four_cliqueCut :
    ∃ (G : SimpleGraph (Fin 4)) (t : Fin 4 → Fin 4 → ℝ) (q : Fin 4 → ℝ)
      (Q : Finset (FeasibleCycle G t q)) (x : FeasibleCycle G t q → ℝ),
      (∀ u v, t u v = t v u) ∧ (∀ u v, G.Adj u v → 0 ≤ t u v) ∧ (∀ i, 0 < q i) ∧
      Q.card = 4 ∧ (cycleConflictGraph G t q).IsClique (Q : Set (FeasibleCycle G t q)) ∧
      LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x ∧
      (1 : ℝ) < ∑ C ∈ Q, x C := by
  let G : SimpleGraph (Fin 4) := ⊤
  let t : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 1
  let q : Fin 4 → ℝ := fun _ ↦ 3
  let mkTri : (a b c : Fin 4) → a ≠ b → b ≠ c → c ≠ a → FeasibleCycle G t q :=
    fun a b c hab hbc hca ↦
      let pc : PreCycle G :=
        ⟨[a, b, c], by simp, by simp [hab, hbc, hca.symm], fun _ k ↦ by
          fin_cases k <;> simp [G, hab, hbc, hca]⟩
      ⟨ElementaryCycle.mk pc, by
        rw [ElementaryCycle.isLengthFeasible_iff,
          ElementaryCycle.travelTime_const_one_eq_card_of_two_le _
            (by rw [ElementaryCycle.card_nodes_mk]; simp [pc]),
          ElementaryCycle.card_nodes_mk, ElementaryCycle.critTime_def, Finset.inf'_const]
        simp [pc]⟩
  let c0 := mkTri 1 2 3 (by decide) (by decide) (by decide)
  let c1 := mkTri 0 2 3 (by decide) (by decide) (by decide)
  let c2 := mkTri 0 1 3 (by decide) (by decide) (by decide)
  let c3 := mkTri 0 1 2 (by decide) (by decide) (by decide)
  have hn0 : c0.1.nodes = {1, 2, 3} := by ext x; simp [c0, mkTri]
  have hn1 : c1.1.nodes = {0, 2, 3} := by ext x; simp [c1, mkTri]
  have hn2 : c2.1.nodes = {0, 1, 3} := by ext x; simp [c2, mkTri]
  have hn3 : c3.1.nodes = {0, 1, 2} := by ext x; simp [c3, mkTri]
  have hne01 : c0 ≠ c1 := fun h ↦ by
    have := congrArg (fun C : FeasibleCycle G t q ↦ (0 : Fin 4) ∈ C.1.nodes) h
    simp [hn0, hn1] at this
  have hne02 : c0 ≠ c2 := fun h ↦ by
    have := congrArg (fun C : FeasibleCycle G t q ↦ (0 : Fin 4) ∈ C.1.nodes) h
    simp [hn0, hn2] at this
  have hne03 : c0 ≠ c3 := fun h ↦ by
    have := congrArg (fun C : FeasibleCycle G t q ↦ (0 : Fin 4) ∈ C.1.nodes) h
    simp [hn0, hn3] at this
  have hne12 : c1 ≠ c2 := fun h ↦ by
    have := congrArg (fun C : FeasibleCycle G t q ↦ (1 : Fin 4) ∈ C.1.nodes) h
    simp [hn1, hn2] at this
  have hne13 : c1 ≠ c3 := fun h ↦ by
    have := congrArg (fun C : FeasibleCycle G t q ↦ (1 : Fin 4) ∈ C.1.nodes) h
    simp [hn1, hn3] at this
  have hne23 : c2 ≠ c3 := fun h ↦ by
    have := congrArg (fun C : FeasibleCycle G t q ↦ (2 : Fin 4) ∈ C.1.nodes) h
    simp [hn2, hn3] at this
  let Q : Finset (FeasibleCycle G t q) := {c0, c1, c2, c3}
  let x : FeasibleCycle G t q → ℝ := fun C ↦ if C ∈ Q then (1 / 3 : ℝ) else 0
  have hQcard : Q.card = 4 := by
    simp only [Q, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      hne01, hne02, hne03, hne12, hne13, hne23, or_self, not_false_eq_true, Finset.card_singleton]
  refine ⟨G, t, q, Q, x, fun _ _ ↦ rfl, fun _ _ _ ↦ zero_le_one, fun _ ↦ by norm_num,
    hQcard, ?_, ?_, ?_⟩
  · intro A hA B hB hAB
    rw [cycleConflictGraph_adj]
    refine ⟨hAB, ?_⟩
    simp only [Finset.mem_coe, Q, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hAB | (simp only [hn0, hn1, hn2, hn3]; decide)
  · rw [LinearProgramming.isPrimalFeasible_iff]
    refine ⟨funext fun i ↦ ?_, fun C ↦ by dsimp only [x]; split_ifs <;> norm_num⟩
    simp only [Matrix.mulVec, dotProduct, mpMatrix_apply]
    rw [← Finset.sum_subset (Finset.subset_univ Q) (fun C _ hC ↦ by simp [x, hC])]
    have hcongr : (∑ C ∈ Q, cycleIncidence i C.1 * x C) =
        ∑ C ∈ Q, cycleIncidence i C.1 * (1 / 3) :=
      Finset.sum_congr rfl fun C hC ↦ by simp [x, hC]
    rw [hcongr, ← Finset.sum_mul]
    dsimp only [Q]
    rw [Finset.sum_insert (by simp [hne01, hne02, hne03]),
      Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
    fin_cases i <;> simp [hn0, hn1, hn2, hn3] <;> norm_num
  · have hsum : ∑ C ∈ Q, x C = ∑ _C ∈ Q, (1 / 3 : ℝ) :=
      Finset.sum_congr rfl fun C hC ↦ by simp [x, hC]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, hQcard]; norm_num

end CliqueCuts

/-! ### 5. Cut-Strengthened `(MP)`, Inheritance, Lifting & Cut-Augmented Weak Duality -/

section CutMasterAndDuality
variable {V : Type*}

/-- General family of valid linear cuts $\sum_{C \in \Omega} b_{r,C} \lambda_C \le d_r$ with
nonnegative coefficients $b_{r,C} \ge 0$, satisfied by every binary `(SP)` solution. -/
structure ValidCutFamily [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : V → V → ℝ)
    (q : V → ℝ) (ι : Type*) where
  /-- Nonnegative cut coefficient `b_{r, C}` for cut `r` and feasible cycle `C`. -/
  cutRow : ι → FeasibleCycle G t q → ℝ
  /-- Right-hand side bound `d_r` for cut `r`. -/
  cutRhs : ι → ℝ
  cutRow_nonneg : ∀ r C, 0 ≤ cutRow r C
  valid_sp : ∀ (r : ι) (x : FeasibleCycle G t q → ℝ),
    IsSPBinaryFeasible G t q x → ∑ C : FeasibleCycle G t q, cutRow r C * x C ≤ cutRhs r

/-- Any indexed family of subset row cuts with `1 ≤ k r` instantiates `ValidCutFamily`. -/
def srcValidCutFamily [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : V → V → ℝ)
    (q : V → ℝ) {ι : Type*} (R : ι → Finset V) (k : ι → ℕ) (hk : ∀ r, 1 ≤ k r) :
    ValidCutFamily G t q ι where
  cutRow r C := (srcCoeff (R r) (k r) C.1 : ℝ)
  cutRhs r := (srcRhs (R r) (k r) : ℝ)
  cutRow_nonneg _ _ := Nat.cast_nonneg _
  valid_sp r _ hx := src_valid_of_isSPBinaryFeasible (R r) (hk r) hx

@[simp, grind =] lemma srcValidCutFamily_cutRow [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (t : V → V → ℝ) (q : V → ℝ) {ι : Type*} (R : ι → Finset V) (k : ι → ℕ)
    (hk : ∀ r, 1 ≤ k r) (r : ι) (C : FeasibleCycle G t q) :
    (srcValidCutFamily G t q R k hk).cutRow r C = (srcCoeff (R r) (k r) C.1 : ℝ) := by rfl

@[simp, grind =] lemma srcValidCutFamily_cutRhs [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (t : V → V → ℝ) (q : V → ℝ) {ι : Type*} (R : ι → Finset V) (k : ι → ℕ)
    (hk : ∀ r, 1 ≤ k r) (r : ι) :
    (srcValidCutFamily G t q R k hk).cutRhs r = (srcRhs (R r) (k r) : ℝ) := by rfl

/-- Any indexed family of cliques in `cycleConflictGraph G t q` instantiates `ValidCutFamily`. -/
def cliqueValidCutFamily [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : V → V → ℝ)
    (q : V → ℝ) {ι : Type*} (Q : ι → Finset (FeasibleCycle G t q))
    (hQ : ∀ r, (cycleConflictGraph G t q).IsClique (Q r : Set (FeasibleCycle G t q))) :
    ValidCutFamily G t q ι where
  cutRow r C := if C ∈ Q r then 1 else 0
  cutRhs _ := 1
  cutRow_nonneg _ _ := by split_ifs <;> norm_num
  valid_sp r x hx := by
    have hsum : (∑ C : FeasibleCycle G t q, (if C ∈ Q r then (1 : ℝ) else 0) * x C) =
        ∑ C ∈ Q r, x C := by
      rw [← Finset.sum_subset (Finset.subset_univ (Q r)) (fun C _ hC ↦ by simp [hC])]
      refine Finset.sum_congr rfl fun C hC ↦ by simp [hC]
    rw [hsum]
    exact cliqueCut_valid_of_isSPBinaryFeasible (hQ r) hx

@[simp, grind =] lemma cliqueValidCutFamily_cutRow [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (t : V → V → ℝ) (q : V → ℝ) {ι : Type*} (Q : ι → Finset (FeasibleCycle G t q))
    (hQ : ∀ r, (cycleConflictGraph G t q).IsClique (Q r : Set (FeasibleCycle G t q)))
    (r : ι) (C : FeasibleCycle G t q) :
    (cliqueValidCutFamily G t q Q hQ).cutRow r C = if C ∈ Q r then 1 else 0 := by rfl

@[simp, grind =] lemma cliqueValidCutFamily_cutRhs [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (t : V → V → ℝ) (q : V → ℝ) {ι : Type*} (Q : ι → Finset (FeasibleCycle G t q))
    (hQ : ∀ r, (cycleConflictGraph G t q).IsClique (Q r : Set (FeasibleCycle G t q)))
    (r : ι) : (cliqueValidCutFamily G t q Q hQ).cutRhs r = 1 := by rfl

/-- Primal feasibility for the cut-strengthened master problem `(MP) + cuts`. -/
def IsCutMPFeasible [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    {ι : Type*} (cuts : ValidCutFamily G t q ι) (x : FeasibleCycle G t q → ℝ) : Prop :=
  LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x ∧
    ∀ r : ι, ∑ C : FeasibleCycle G t q, cuts.cutRow r C * x C ≤ cuts.cutRhs r

lemma isCutMPFeasible_def [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} {ι : Type*} (cuts : ValidCutFamily G t q ι) (x : FeasibleCycle G t q → ℝ) :
    IsCutMPFeasible cuts x =
      (LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x ∧
        ∀ r : ι, ∑ C : FeasibleCycle G t q, cuts.cutRow r C * x C ≤ cuts.cutRhs r) := by rfl

@[simp, grind =] lemma isCutMPFeasible_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {ι : Type*} {cuts : ValidCutFamily G t q ι}
    {x : FeasibleCycle G t q → ℝ} :
    IsCutMPFeasible cuts x ↔
      LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x ∧
        ∀ r : ι, ∑ C : FeasibleCycle G t q, cuts.cutRow r C * x C ≤ cuts.cutRhs r := by rfl

/-- Adding valid cuts preserves all binary `(SP)` feasible solutions. -/
theorem isCutMPFeasible_of_isSPBinaryFeasible [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {ι : Type*} (cuts : ValidCutFamily G t q ι)
    {x : FeasibleCycle G t q → ℝ} (hx : IsSPBinaryFeasible G t q x) :
    IsCutMPFeasible cuts x :=
  ⟨(isSPBinaryFeasible_iff.mp hx).1, fun r ↦ cuts.valid_sp r x hx⟩

/-- **Relaxation sandwich**: the cut-strengthened LP optimum lies between the `(MP)` optimum and
every binary `(SP)` solution objective. -/
theorem mp_le_cutMP_le_sp [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} {ι : Type*} (cuts : ValidCutFamily G t q ι)
    {x_mp x_cut x_sp : FeasibleCycle G t q → ℝ}
    (hmp : LinearProgramming.IsPrimalOptimal (mpMatrix G t q) (fun _ ↦ 1) (fun _ ↦ 1) x_mp)
    (hcut_feas : IsCutMPFeasible cuts x_cut)
    (hcut_opt : ∀ x', IsCutMPFeasible cuts x' →
      (fun _ : FeasibleCycle G t q ↦ (1 : ℝ)) ⬝ᵥ x_cut ≤ (fun _ ↦ 1) ⬝ᵥ x')
    (hsp : IsSPBinaryFeasible G t q x_sp) :
    (fun _ : FeasibleCycle G t q ↦ (1 : ℝ)) ⬝ᵥ x_mp ≤ (fun _ ↦ 1) ⬝ᵥ x_cut ∧
      (fun _ : FeasibleCycle G t q ↦ (1 : ℝ)) ⬝ᵥ x_cut ≤ (fun _ ↦ 1) ⬝ᵥ x_sp :=
  ⟨hmp.le_dotProduct hcut_feas.1, hcut_opt x_sp (isCutMPFeasible_of_isSPBinaryFeasible cuts hsp)⟩

/-- Validity of a linear cut `(row, rhs)` on all binary `(SP)` solutions supported in `Ω_node`. -/
def IsCutValidOnSubset [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} (Ω_node : Finset (FeasibleCycle G t q))
    (row : FeasibleCycle G t q → ℝ) (rhs : ℝ) : Prop :=
  ∀ x : FeasibleCycle G t q → ℝ, IsSPBinaryFeasible G t q x →
    (∀ C, C ∉ Ω_node → x C = 0) → ∑ C : FeasibleCycle G t q, row C * x C ≤ rhs

@[simp, grind =] lemma isCutValidOnSubset_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {Ω_node : Finset (FeasibleCycle G t q)}
    {row : FeasibleCycle G t q → ℝ} {rhs : ℝ} :
    IsCutValidOnSubset Ω_node row rhs ↔
      ∀ x : FeasibleCycle G t q → ℝ, IsSPBinaryFeasible G t q x →
        (∀ C, C ∉ Ω_node → x C = 0) → ∑ C : FeasibleCycle G t q, row C * x C ≤ rhs := by rfl

/-- **Cut inheritance (`main.tex:674–675`)**: any cut valid at a branch-and-bound node `Ω_node`
remains valid at every child node `Ω_child ⊆ Ω_node`. -/
theorem cut_inheritance [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} {Ω_child Ω_node : Finset (FeasibleCycle G t q)} (hsub : Ω_child ⊆ Ω_node)
    {row : FeasibleCycle G t q → ℝ} {rhs : ℝ} (hvalid : IsCutValidOnSubset Ω_node row rhs) :
    IsCutValidOnSubset Ω_child row rhs :=
  fun x hx hsupp ↦ hvalid x hx fun C hC ↦ hsupp C (fun hC' ↦ hC (hsub hC'))

/-- **Cut lifting (`main.tex:666, 676`)**: when a new column `C_new` is added to `(RMP)` pool `Ω'`,
lifting every active cut `r` by assigning coefficient `cuts.cutRow r C_new` preserves validity on
all binary `(SP)` solutions supported in `insert C_new Ω'`. -/
theorem cut_lifting [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    {ι : Type*} (cuts : ValidCutFamily G t q ι) (Ω' : Finset (FeasibleCycle G t q))
    (C_new : FeasibleCycle G t q) (r : ι) {x : FeasibleCycle G t q → ℝ}
    (hx : IsSPBinaryFeasible G t q x) (hsupp : ∀ C, C ∉ insert C_new Ω' → x C = 0) :
    ∑ C ∈ insert C_new Ω', cuts.cutRow r C * x C ≤ cuts.cutRhs r := by
  have hsum : ∑ C ∈ insert C_new Ω', cuts.cutRow r C * x C =
      ∑ C : FeasibleCycle G t q, cuts.cutRow r C * x C :=
    Finset.sum_subset (Finset.subset_univ _) fun C _ hC ↦ by rw [hsupp C hC, mul_zero]
  rw [hsum]
  exact cuts.valid_sp r x hx

/-- Dual feasibility for the cut-strengthened master problem `(MP) + cuts`, using nonnegative
cut dual penalties `μ r ≥ 0` (so `σ r = -μ r ≤ 0` for the `≤` cuts). -/
def IsCutMPDualFeasible [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} {ι : Type*} [Fintype ι] (cuts : ValidCutFamily G t q ι)
    (π : V → ℝ) (μ : ι → ℝ) : Prop :=
  (∀ r : ι, 0 ≤ μ r) ∧
    ∀ C : FeasibleCycle G t q, ∑ i ∈ C.1.nodes, π i - ∑ r : ι, cuts.cutRow r C * μ r ≤ 1

lemma isCutMPDualFeasible_def [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} {ι : Type*} [Fintype ι] (cuts : ValidCutFamily G t q ι)
    (π : V → ℝ) (μ : ι → ℝ) :
    IsCutMPDualFeasible cuts π μ =
      ((∀ r : ι, 0 ≤ μ r) ∧
        ∀ C : FeasibleCycle G t q, ∑ i ∈ C.1.nodes, π i - ∑ r : ι, cuts.cutRow r C * μ r ≤ 1) := by
  rfl

@[simp, grind =] lemma isCutMPDualFeasible_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {ι : Type*} [Fintype ι] {cuts : ValidCutFamily G t q ι}
    {π : V → ℝ} {μ : ι → ℝ} :
    IsCutMPDualFeasible cuts π μ ↔
      (∀ r : ι, 0 ≤ μ r) ∧
        ∀ C : FeasibleCycle G t q, ∑ i ∈ C.1.nodes, π i - ∑ r : ι, cuts.cutRow r C * μ r ≤ 1 := by
  rfl

/-- **Cut-augmented dual weak duality**: any cut-dual-feasible `(π, μ)` bounds the objective of
every cut-feasible `(MP)` vector `x` from below. -/
theorem cutMP_weak_duality [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} {ι : Type*} [Fintype ι] {cuts : ValidCutFamily G t q ι}
    {π : V → ℝ} {μ : ι → ℝ} (hdual : IsCutMPDualFeasible cuts π μ)
    {x : FeasibleCycle G t q → ℝ} (hx : IsCutMPFeasible cuts x) :
    ∑ i : V, π i - ∑ r : ι, cuts.cutRhs r * μ r ≤
      (fun _ : FeasibleCycle G t q ↦ (1 : ℝ)) ⬝ᵥ x := by
  have hpi : ∑ i : V, π i = ∑ C : FeasibleCycle G t q, (∑ i ∈ C.1.nodes, π i) * x C := by
    calc ∑ i : V, π i
        = ∑ i : V, (mpMatrix G t q *ᵥ x) i * π i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [congrFun hx.1.mulVec_eq i, one_mul]
      _ = ∑ i : V, ∑ C : FeasibleCycle G t q, (cycleIncidence i C.1 * x C) * π i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, mpMatrix_apply, Finset.sum_mul]
      _ = ∑ C : FeasibleCycle G t q, ∑ i : V, (cycleIncidence i C.1 * π i) * x C := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ C : FeasibleCycle G t q, (∑ i ∈ C.1.nodes, π i) * x C := by
          refine Finset.sum_congr rfl fun C _ ↦ ?_
          rw [← Finset.sum_mul, sum_cycleIncidence_mul]
  have hcut_le : ∑ C : FeasibleCycle G t q, (∑ r : ι, cuts.cutRow r C * μ r) * x C ≤
      ∑ r : ι, cuts.cutRhs r * μ r := by
    have hcomm :
        (∑ C : FeasibleCycle G t q, (∑ r : ι, cuts.cutRow r C * μ r) * x C) =
        ∑ r : ι, (∑ C : FeasibleCycle G t q, cuts.cutRow r C * x C) * μ r := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun C _ ↦ by ring
    rw [hcomm]
    exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hx.2 r) (hdual.1 r)
  have hobj_le :
      ∑ C : FeasibleCycle G t q,
        (∑ i ∈ C.1.nodes, π i - ∑ r : ι, cuts.cutRow r C * μ r) * x C ≤
      (fun _ : FeasibleCycle G t q ↦ (1 : ℝ)) ⬝ᵥ x := by
    simp only [dotProduct, one_mul]
    exact Finset.sum_le_sum fun C _ ↦ by
      simpa using mul_le_mul_of_nonneg_right (hdual.2 C) (hx.1.nonneg C)
  have hsub :
      ∑ C : FeasibleCycle G t q,
        (∑ i ∈ C.1.nodes, π i - ∑ r : ι, cuts.cutRow r C * μ r) * x C =
      ∑ C : FeasibleCycle G t q, (∑ i ∈ C.1.nodes, π i) * x C -
        ∑ C : FeasibleCycle G t q, (∑ r : ι, cuts.cutRow r C * μ r) * x C := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  linarith

/-- Any cut-dual-feasible `(π, μ)` bounds `P.card` from below for every cycle partition `P`. -/
theorem cutMP_dual_le_card_of_isCyclePartition [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {ι : Type*} [Fintype ι] {cuts : ValidCutFamily G t q ι}
    {π : V → ℝ} {μ : ι → ℝ} (hdual : IsCutMPDualFeasible cuts π μ)
    {P : Finset (FeasibleCycle G t q)} (hP : IsCyclePartition P) :
    ∑ i : V, π i - ∑ r : ι, cuts.cutRhs r * μ r ≤ (P.card : ℝ) := by
  have hwd := cutMP_weak_duality hdual
    (isCutMPFeasible_of_isSPBinaryFeasible cuts (isSPBinaryFeasible_cyclePartitionIndicator hP))
  rwa [dotProduct_one_cyclePartitionIndicator] at hwd

end CutMasterAndDuality

end Papers.arxiv_2607_15837
