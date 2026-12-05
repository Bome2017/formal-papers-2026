module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Sroka, "Empirical Evaluation of No
   Free Lunch Violations in Permutation-Based Optimization", arXiv:2603.03613 (v1),
   https://arxiv.org/abs/2603.03613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.NoFreeLunch.Basic
public import PaperLib.Optimization.Combinatorial.NoFreeLunch.Hypercube
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Discrete Iterative Search Framework, Permutational Algorithms, and Benchmark Tables

Formalization of Sections 3 and 4 of Grzegorz Sroka, *Empirical Evaluation of No Free Lunch
Violations in Permutation-Based Optimization* (`arXiv:2603.03613v1`):

- **Binary preparation functions (`prepFun`)**: the 16 binary objective functions
  $f_1, \dots, f_{16} : \mathrm{Fin}\,4 \to \mathrm{Fin}\,2$ ordered by least-significant-bit-first
  binary expansion of $j - 1$, together with `prepFunEquiv : Fin 16 ≃ (Fin 4 → Fin 2)` and the
  partial-information space cardinality $|\mathcal{D}| = 3^4 = 81$.
- **Sampling policies (`fig1Policy`, `permAlgo`)**: the adaptive decision-tree policy of Figure 1
  with its non-repeating certificate `isNonRepeatingPolicy_fig1Policy`, and the 24 non-adaptive
  permutation algorithms `permAlgo : Fin 24 → Equiv.Perm (Fin 4)` with bijection
  `permAlgoEquiv : Fin 24 ≃ Equiv.Perm (Fin 4)`.
- **Hitting-time and efficiency tables (`stepCount`, `efficiencyScore`)**: 1-indexed first-zero
  hitting steps $s_{i,j}$ (summing to $30$ for every $a_i$), normalized efficiencies
  $E_{a_i, f_j} = (4 - s_{i,j}) / 3$ (averaging $17/24$ for every $a_i$), Example 2's non-c.u.p.
  witness $\{f_2\}$ under transposition $(1\,2)$, and dimension scaling for $n = 2, 3, 4$.

## Main declarations

- `Papers.arxiv_2603_03613.prepFun`, `Papers.arxiv_2603_03613.prepFunEquiv`
- `Papers.arxiv_2603_03613.fig1Policy`
- `Papers.arxiv_2603_03613.isNonRepeatingPolicy_fig1Policy`
- `Papers.arxiv_2603_03613.permAlgo`, `Papers.arxiv_2603_03613.permAlgoEquiv`,
  `Papers.arxiv_2603_03613.permAlgoPolicy`
- `Papers.arxiv_2603_03613.stepCount`, `Papers.arxiv_2603_03613.efficiencyScore`
- `Papers.arxiv_2603_03613.sum_stepCount_eq_thirty`,
  `Papers.arxiv_2603_03613.mean_efficiencyScore_eq`,
  `Papers.arxiv_2603_03613.example2_not_isCUP`,
  `Papers.arxiv_2603_03613.hypercube_dimension_comparison`

## Source correspondence

Anchored to `NFLTG.Sroka_03.03.2026r..tex`: Section 3 (Definitions
1–4, Example 1, Figure 1) and Section 4 (Definitions 5–6, Example 2, Equation 1, Tables 1–4).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03613

/-! ### Section 3: Binary Preparation Functions, Partial Data, and Decision-Tree Policy -/

section PreparationFunctionsAndTreePolicy

/-- The 16 binary objective functions $f_1, \dots, f_{16} : \mathrm{Fin}\,4 \to \mathrm{Fin}\,2$
(indexed 0-based by `i : Fin 16`), defined by least-significant-bit-first binary expansion of `i`.
-/
def prepFun (i : Fin 16) (x : Fin 4) : Fin 2 :=
  ⟨(i.1 / 2 ^ x.1) % 2, Nat.mod_lt _ (by decide)⟩

/-- Unfolding of `prepFun`. -/
theorem prepFun_def (i : Fin 16) (x : Fin 4) :
    prepFun i x = ⟨(i.1 / 2 ^ x.1) % 2, Nat.mod_lt _ (by decide)⟩ := rfl

/-- Pointwise evaluation of `prepFun`. -/
@[simp, grind =]
theorem prepFun_apply (i : Fin 16) (x : Fin 4) :
    prepFun i x = ⟨(i.1 / 2 ^ x.1) % 2, Nat.mod_lt _ (by decide)⟩ := rfl

/-- Canonical bijection between `Fin 16` and the 16 binary functions `Fin 4 → Fin 2`. -/
def prepFunEquiv : Fin 16 ≃ (Fin 4 → Fin 2) where
  toFun := prepFun
  invFun f := ⟨(f 0).1 + 2 * (f 1).1 + 4 * (f 2).1 + 8 * (f 3).1, by omega⟩
  left_inv i := by fin_cases i <;> decide
  right_inv f := by
    ext x
    have h01 : ∀ v : Fin 2, v = 0 ∨ v = 1 := by decide
    rcases h01 (f 0) with h0 | h0 <;> rcases h01 (f 1) with h1 | h1 <;>
      rcases h01 (f 2) with h2 | h2 <;> rcases h01 (f 3) with h3 | h3 <;>
      fin_cases x <;> simp [prepFun_apply, h0, h1, h2, h3]

/-- Pointwise evaluation of `prepFunEquiv`. -/
@[simp, grind =]
theorem prepFunEquiv_apply (i : Fin 16) : prepFunEquiv i = prepFun i := rfl

/-- Cardinalities of the 4-bit binary function space $|\mathcal{F}| = 2^4 = 16$ and the partial
search history space $|\mathcal{D}| = (2 + 1)^4 = 81$. -/
theorem card_searchData_binary_four :
    Fintype.card (Fin 4 → Fin 2) = 16 ∧
      Fintype.card (Optimization.SearchData (Fin 4) (Fin 2)) = 81 := by
  refine ⟨by decide, ?_⟩
  simp [Fintype.card_option]

/-- Verification of key preparation functions (`f₁, f₂, f₃, f₄, f₅, f₁₀, f₁₄, f₁₆`). -/
theorem prepFun_selected_values :
    prepFun 0 = ![0, 0, 0, 0] ∧
      prepFun 1 = ![1, 0, 0, 0] ∧
      prepFun 2 = ![0, 1, 0, 0] ∧
      prepFun 3 = ![1, 1, 0, 0] ∧
      prepFun 4 = ![0, 0, 1, 0] ∧
      prepFun 9 = ![1, 0, 0, 1] ∧
      prepFun 13 = ![1, 0, 1, 1] ∧
      prepFun 15 = ![1, 1, 1, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext x <;> fin_cases x <;> decide

/-- Adaptive decision-tree sampling policy of Figure 1 (`EVO:graph-27A`), selecting the first
unsampled coordinate in `(0, 1, 2, 3)` (`(1, 2, 3, 4)` in 1-based indexing). -/
def fig1Policy : Optimization.SamplingPolicy (Fin 4) (Fin 2) :=
  fun d ↦ match Fin.find? (fun x : Fin 4 ↦ (d x).isNone) with
    | some x => x
    | none => 0

/-- Unfolding of `fig1Policy`. -/
theorem fig1Policy_def (d : Optimization.SearchData (Fin 4) (Fin 2)) :
    fig1Policy d = match Fin.find? (fun x : Fin 4 ↦ (d x).isNone) with
      | some x => x | none => 0 := rfl

/-- Pointwise evaluation of `fig1Policy`. -/
@[simp, grind =]
theorem fig1Policy_apply (d : Optimization.SearchData (Fin 4) (Fin 2)) :
    fig1Policy d = match Fin.find? (fun x : Fin 4 ↦ (d x).isNone) with
      | some x => x | none => 0 := rfl

/-- `fig1Policy` is a valid non-repeating sampling policy (`Optimization.IsNonRepeatingPolicy`). -/
theorem isNonRepeatingPolicy_fig1Policy :
    Optimization.IsNonRepeatingPolicy fig1Policy := by
  intro d
  by_cases hfull : Optimization.sampledCount d = Fintype.card (Fin 4)
  · exact Or.inr hfull
  · left
    obtain ⟨x, hx⟩ := Optimization.exists_isNone_of_sampledCount_lt
      (lt_of_le_of_ne (Optimization.sampledCount_le_card d) hfull)
    have hex : ∃ x : Fin 4, (d x).isNone = true := ⟨x, hx⟩
    rw [fig1Policy_apply, Fin.find?_eq_some_find_of_exists hex]
    exact Fin.find_spec hex

/-- Explicit verification of Figure 1's 15 internal decision-tree transitions across depths 0–3.
-/
theorem fig1Policy_tree_nodes (b₀ b₁ b₂ : Fin 2) :
    fig1Policy (Optimization.emptySearchData (X := Fin 4) (Y := Fin 2)) = 0 ∧
      fig1Policy (fun x : Fin 4 ↦ if x = 0 then some b₀ else none) = 1 ∧
      fig1Policy (fun x : Fin 4 ↦ if x = 0 then some b₀ else if x = 1 then some b₁ else none) =
        2 ∧
      fig1Policy (fun x : Fin 4 ↦
        if x = 0 then some b₀ else if x = 1 then some b₁ else
          if x = 2 then some b₂ else none) = 3 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · fin_cases b₀ <;> decide
  · fin_cases b₀ <;> fin_cases b₁ <;> decide
  · fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂ <;> decide

end PreparationFunctionsAndTreePolicy

/-! ### Section 4: The 24 Permutation Algorithms, Hitting Times, and Efficiency Scores -/

section PermutationAlgorithmsAndTables

/-- Underlying query-order tuple `Fin 4 → Fin 4` of permutation algorithm $a_{i+1}$ (`i : Fin 24`)
from Table 2 (`EVO:tab-24-compact`), in exact paper order (`a₂₁ = (4,2,3,1)`, `a₂₂ = (4,2,1,3)`).
-/
def permAlgoTuple (i : Fin 24) : Fin 4 → Fin 4 :=
  match i.1 with
  | 0 => ![0, 1, 2, 3]
  | 1 => ![0, 1, 3, 2]
  | 2 => ![0, 2, 1, 3]
  | 3 => ![0, 2, 3, 1]
  | 4 => ![0, 3, 1, 2]
  | 5 => ![0, 3, 2, 1]
  | 6 => ![1, 0, 2, 3]
  | 7 => ![1, 0, 3, 2]
  | 8 => ![1, 2, 0, 3]
  | 9 => ![1, 2, 3, 0]
  | 10 => ![1, 3, 0, 2]
  | 11 => ![1, 3, 2, 0]
  | 12 => ![2, 0, 1, 3]
  | 13 => ![2, 0, 3, 1]
  | 14 => ![2, 1, 0, 3]
  | 15 => ![2, 1, 3, 0]
  | 16 => ![2, 3, 0, 1]
  | 17 => ![2, 3, 1, 0]
  | 18 => ![3, 0, 1, 2]
  | 19 => ![3, 0, 2, 1]
  | 20 => ![3, 1, 2, 0]
  | 21 => ![3, 1, 0, 2]
  | 22 => ![3, 2, 0, 1]
  | _ => ![3, 2, 1, 0]

/-- The 24 permutation algorithms $a_1, \dots, a_{24}$ (indexed 0-based by `i : Fin 24`) listed in
Table 2 (`EVO:tab-24-compact`), in exact paper order (with `a₂₁ = (4,2,3,1)` and `a₂₂ = (4,2,1,3)`).
-/
def permAlgo (i : Fin 24) : Equiv.Perm (Fin 4) where
  toFun := permAlgoTuple i
  invFun y := (Fin.find? (fun x : Fin 4 ↦ decide (permAlgoTuple i x = y))).getD 0
  left_inv x := by fin_cases i <;> fin_cases x <;> decide
  right_inv y := by fin_cases i <;> fin_cases y <;> decide

/-- Pointwise evaluation of `permAlgo` via `permAlgoTuple`. -/
theorem permAlgo_def (i : Fin 24) (x : Fin 4) :
    permAlgo i x = permAlgoTuple i x := rfl

/-- Injectivity of the 24-algorithm enumeration `permAlgo`. -/
theorem permAlgo_injective : Function.Injective permAlgo := by
  have hdec : ∀ i j : Fin 24, (∀ x : Fin 4, permAlgo i x = permAlgo j x) → i = j := by decide
  exact fun i j hij ↦ hdec i j (fun x ↦ DFunLike.congr_fun hij x)

/-- Canonical bijection `Fin 24 ≃ Equiv.Perm (Fin 4)` induced by Table 2. -/
noncomputable def permAlgoEquiv : Fin 24 ≃ Equiv.Perm (Fin 4) := by
  classical
  exact Equiv.ofBijective permAlgo ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨permAlgo_injective, by decide⟩)

/-- Pointwise evaluation of `permAlgoEquiv`. -/
@[simp, grind =]
theorem permAlgoEquiv_apply (i : Fin 24) : permAlgoEquiv i = permAlgo i := by
  classical
  exact Equiv.ofBijective_apply permAlgo _ i

/-- Non-adaptive sampling policy associated with algorithm $a_{i+1}$ (`i : Fin 24`). -/
def permAlgoPolicy (i : Fin 24) : Optimization.SamplingPolicy (Fin 4) (Fin 2) :=
  Optimization.permPolicy ((finCongr (Fintype.card_fin 4)).trans (permAlgo i))

/-- Unfolding of `permAlgoPolicy`. -/
theorem permAlgoPolicy_def (i : Fin 24) :
    permAlgoPolicy i =
      Optimization.permPolicy ((finCongr (Fintype.card_fin 4)).trans (permAlgo i)) := rfl

/-- Every `permAlgoPolicy i` is a non-repeating sampling policy. -/
theorem isNonRepeatingPolicy_permAlgoPolicy (i : Fin 24) :
    Optimization.IsNonRepeatingPolicy (permAlgoPolicy i) :=
  Optimization.isNonRepeatingPolicy_permPolicy
    ((finCongr (Fintype.card_fin 4)).trans (permAlgo i))

/-- Explicit verification of selected permutations from Table 2 (`a₁, a₄, a₁₀, a₁₁, a₂₁, a₂₂, a₂₄`).
-/
theorem permAlgo_table2_entries :
    (fun x ↦ permAlgo 0 x) = ![0, 1, 2, 3] ∧
      (fun x ↦ permAlgo 3 x) = ![0, 2, 3, 1] ∧
      (fun x ↦ permAlgo 9 x) = ![1, 2, 3, 0] ∧
      (fun x ↦ permAlgo 10 x) = ![1, 3, 0, 2] ∧
      (fun x ↦ permAlgo 20 x) = ![3, 1, 2, 0] ∧
      (fun x ↦ permAlgo 21 x) = ![3, 1, 0, 2] ∧
      (fun x ↦ permAlgo 23 x) = ![3, 2, 1, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext x <;> fin_cases x <;> decide

/-- Number of evaluations $s_{i, j} \in \{1, 2, 3, 4\}$ required by algorithm $a_{i+1}$ to reach
the global minimum value `0` of preparation function $f_{j+1}$ (Table 3, `tab22`). -/
def stepCount (i : Fin 24) (j : Fin 16) : ℕ :=
  Optimization.firstHitStep (Optimization.obsValueSeq (permAlgoPolicy i) (prepFun j)) 0

/-- Unfolding of `stepCount`. -/
theorem stepCount_def (i : Fin 24) (j : Fin 16) :
    stepCount i j =
      Optimization.firstHitStep (Optimization.obsValueSeq (permAlgoPolicy i) (prepFun j)) 0 := rfl

/-- Direct evaluation of `stepCount i j` along the permutation `permAlgo i`. -/
@[simp, grind =]
theorem stepCount_eq_firstHitStep (i : Fin 24) (j : Fin 16) :
    stepCount i j = Optimization.firstHitStep (prepFun j ∘ permAlgo i) 0 := by
  rw [stepCount_def, permAlgoPolicy_def, Optimization.obsValueSeq_permPolicy]
  rfl

/-- Normalized search efficiency $E_{a_{i+1}, f_{j+1}} = (4 - s_{i, j}) / 3$ (Equation 1,
Table 4, `tab23`). -/
noncomputable def efficiencyScore (i : Fin 24) (j : Fin 16) : ℝ :=
  Optimization.normalizedEfficiency 4 (stepCount i j)

/-- Unfolding of `efficiencyScore`. -/
theorem efficiencyScore_def (i : Fin 24) (j : Fin 16) :
    efficiencyScore i j = Optimization.normalizedEfficiency 4 (stepCount i j) := rfl

/-- Direct rational formula $E_{a_{i+1}, f_{j+1}} = (4 - s_{i, j}) / 3$. -/
@[simp, grind =]
theorem efficiencyScore_eq (i : Fin 24) (j : Fin 16) :
    efficiencyScore i j = ((4 : ℝ) - (stepCount i j : ℝ)) / 3 := by
  rw [efficiencyScore_def, Optimization.normalizedEfficiency_apply]
  norm_num

/-- **Example 2 (not-c.u.p.)**: for $f_2 = (1, 0, 0, 0)$ (`prepFun 1`) and the transposition
$\phi = (1\,2)$ (`Equiv.swap 0 1`), $(f_2)_\phi = (0, 1, 0, 0) \neq f_2$, so $\{f_2\}$ is not
closed under permutation. -/
theorem example2_not_isCUP :
    Optimization.domainPermAct (Equiv.swap (0 : Fin 4) 1) (prepFun 1) = prepFun 2 ∧
      Optimization.domainPermAct (Equiv.swap (0 : Fin 4) 1) (prepFun 1) ≠ prepFun 1 ∧
      ¬ Optimization.IsCUP ({prepFun 1} : Set (Fin 4 → Fin 2)) := by
  have hact : Optimization.domainPermAct (Equiv.swap (0 : Fin 4) 1) (prepFun 1) = prepFun 2 := by
    ext x
    fin_cases x <;> decide
  have hne : Optimization.domainPermAct (Equiv.swap (0 : Fin 4) 1) (prepFun 1) ≠ prepFun 1 := by
    rw [hact]
    decide
  refine ⟨hact, hne, fun hcup ↦ hne ?_⟩
  simpa using hcup (prepFun 1) rfl (Equiv.swap 0 1)

/-- Column-sum invariance in Table 3 (`tab22`): for every algorithm $a_i$ (`i : Fin 24`), the total
number of evaluation steps across all 16 preparation functions equals `30`. -/
theorem sum_stepCount_eq_thirty (i : Fin 24) : ∑ j : Fin 16, stepCount i j = 30 := by
  have hsum : ∑ j : Fin 16, stepCount i j =
      ∑ f : Fin 4 → Fin 2,
        Optimization.firstHitStep (Optimization.obsValueSeq (permAlgoPolicy i) f) 0 := by
    simp only [stepCount_def]
    exact Fintype.sum_equiv prepFunEquiv _
      (fun f ↦ Optimization.firstHitStep (Optimization.obsValueSeq (permAlgoPolicy i) f) 0)
      (fun _ ↦ rfl)
  rw [hsum, Optimization.sum_firstHitStep_binary_eq (permAlgoPolicy i)
    (isNonRepeatingPolicy_permAlgoPolicy i), Fintype.card_fin]
  norm_num

/-- Column-mean invariance in Table 4 (`tab23`): for every algorithm $a_i$ (`i : Fin 24`), the
average normalized efficiency across all 16 preparation functions equals `17 / 24` ($\approx 0.71$).
-/
theorem mean_efficiencyScore_eq (i : Fin 24) :
    (∑ j : Fin 16, efficiencyScore i j) / 16 = 17 / 24 := by
  have hsum : (∑ j : Fin 16, efficiencyScore i j) =
      ∑ f : Fin 4 → Fin 2, Optimization.normalizedEfficiency 4
        (Optimization.firstHitStep (Optimization.obsValueSeq (permAlgoPolicy i) f) 0) := by
    simp only [efficiencyScore_def]
    exact Fintype.sum_equiv prepFunEquiv _ _ (fun _ ↦ rfl)
  have hmean := Optimization.mean_normalizedEfficiency_binary_eq
    (by decide : 1 < Fintype.card (Fin 4)) (permAlgoPolicy i)
    (isNonRepeatingPolicy_permAlgoPolicy i)
  simp only [Fintype.card_fin] at hmean
  have hcard16 : (Fintype.card (Fin 4 → Fin 2) : ℝ) = 16 := by norm_num
  rw [hsum, ← hcard16, hmean]
  norm_num

/-- Selected row verifications of Table 3 (`tab22`) and Table 4 (`tab23`): $f_1$ requires 1 step
(efficiency 1) for every algorithm, $f_{16}$ requires 4 steps (efficiency 0) for all
algorithms, and $f_8, f_{14}$ exhibit algorithm-dependent step counts. -/
theorem table3_table4_row_witnesses (i : Fin 24) :
    stepCount i 0 = 1 ∧ efficiencyScore i 0 = 1 ∧
      stepCount i 15 = 4 ∧ efficiencyScore i 15 = 0 ∧
      stepCount 3 13 = 4 ∧ efficiencyScore 3 13 = 0 ∧
      stepCount 6 13 = 1 ∧ efficiencyScore 6 13 = 1 ∧
      stepCount 0 7 = 4 ∧ stepCount 18 7 = 1 := by
  have hprep0 : ∀ y : Fin 4, prepFun 0 y = 0 := by decide
  have hprep15 : ∀ y : Fin 4, prepFun 15 y = 1 := by decide
  have hi0 : stepCount i 0 = 1 := by
    rw [stepCount_eq_firstHitStep, Optimization.firstHitStep_apply]
    have h0 : (prepFun 0 ∘ permAlgo i) 0 = 0 := hprep0 _
    have hfind : Fin.find? (fun t : Fin 4 ↦ decide ((prepFun 0 ∘ permAlgo i) t = 0)) = some 0 :=
      Option.mem_def.mp ((Fin.mem_find?_iff (i := 0)).mpr
        ⟨decide_eq_true h0, fun k hk ↦ False.elim (Nat.not_lt_zero k.1 hk)⟩)
    rw [hfind]
    rfl
  have hi15 : stepCount i 15 = 4 := by
    rw [stepCount_eq_firstHitStep, Optimization.firstHitStep_apply]
    have hnone : Fin.find? (fun t : Fin 4 ↦ decide ((prepFun 15 ∘ permAlgo i) t = 0)) = none :=
      Fin.find?_eq_none_iff.mpr fun t ↦ by rw [Function.comp_apply, hprep15]; decide
    rw [hnone]
  have h3_13 : stepCount 3 13 = 4 := by
    rw [stepCount_eq_firstHitStep]; decide
  have h6_13 : stepCount 6 13 = 1 := by
    rw [stepCount_eq_firstHitStep]; decide
  have h0_7 : stepCount 0 7 = 4 := by
    rw [stepCount_eq_firstHitStep]; decide
  have h18_7 : stepCount 18 7 = 1 := by
    rw [stepCount_eq_firstHitStep]; decide
  refine ⟨hi0, ?_, hi15, ?_, h3_13, ?_, h6_13, ?_, h0_7, h18_7⟩
  · rw [efficiencyScore_eq, hi0]; norm_num
  · rw [efficiencyScore_eq, hi15]; norm_num
  · rw [efficiencyScore_eq, h3_13]; norm_num
  · rw [efficiencyScore_eq, h6_13]; norm_num

/-- Cross-dimensional hypercube comparison (Section 4.2): for any non-repeating policy on
`Fin n → Fin 2` ($n \in \{2, 3, 4\}$), total first-zero hitting steps equal $2^{n+1} - 2 \in
\{6, 14, 30\}$ (while extended hitting steps counting $n + 1$ on the all-ones function equal
$2^{n+1} - 1 \in \{7, 15, 31\}$), and mean normalized efficiency equals $1/2$, $5/8$, and $17/24$.
-/
theorem hypercube_dimension_comparison :
    (∀ (s : Optimization.SamplingPolicy (Fin 2) (Fin 2)),
      Optimization.IsNonRepeatingPolicy s →
      (∑ f : Fin 2 → Fin 2, Optimization.firstHitStep (Optimization.obsValueSeq s f) 0 = 6 ∧
       ∑ f : Fin 2 → Fin 2, Optimization.extendedHitStep (Optimization.obsValueSeq s f) 0 = 7 ∧
       (∑ f : Fin 2 → Fin 2, Optimization.normalizedEfficiency 2
         (Optimization.firstHitStep (Optimization.obsValueSeq s f) 0)) /
         (Fintype.card (Fin 2 → Fin 2) : ℝ) = 1 / 2)) ∧
    (∀ (s : Optimization.SamplingPolicy (Fin 3) (Fin 2)),
      Optimization.IsNonRepeatingPolicy s →
      (∑ f : Fin 3 → Fin 2, Optimization.firstHitStep (Optimization.obsValueSeq s f) 0 = 14 ∧
       ∑ f : Fin 3 → Fin 2, Optimization.extendedHitStep (Optimization.obsValueSeq s f) 0 = 15 ∧
       (∑ f : Fin 3 → Fin 2, Optimization.normalizedEfficiency 3
         (Optimization.firstHitStep (Optimization.obsValueSeq s f) 0)) /
         (Fintype.card (Fin 3 → Fin 2) : ℝ) = 5 / 8)) ∧
    (∀ (s : Optimization.SamplingPolicy (Fin 4) (Fin 2)),
      Optimization.IsNonRepeatingPolicy s →
      (∑ f : Fin 4 → Fin 2, Optimization.firstHitStep (Optimization.obsValueSeq s f) 0 = 30 ∧
       ∑ f : Fin 4 → Fin 2, Optimization.extendedHitStep (Optimization.obsValueSeq s f) 0 = 31 ∧
       (∑ f : Fin 4 → Fin 2, Optimization.normalizedEfficiency 4
         (Optimization.firstHitStep (Optimization.obsValueSeq s f) 0)) /
         (Fintype.card (Fin 4 → Fin 2) : ℝ) = 17 / 24)) := by
  refine ⟨fun s hs ↦ ⟨?_, ?_, ?_⟩, fun s hs ↦ ⟨?_, ?_, ?_⟩, fun s hs ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa using Optimization.sum_firstHitStep_binary_eq s hs
  · simpa using Optimization.sum_extendedHitStep_binary_eq s hs
  · have h := Optimization.mean_normalizedEfficiency_binary_eq
      (by decide : 1 < Fintype.card (Fin 2)) s hs
    simp only [Fintype.card_fin] at h
    rw [h]
    norm_num
  · simpa using Optimization.sum_firstHitStep_binary_eq s hs
  · simpa using Optimization.sum_extendedHitStep_binary_eq s hs
  · have h := Optimization.mean_normalizedEfficiency_binary_eq
      (by decide : 1 < Fintype.card (Fin 3)) s hs
    simp only [Fintype.card_fin] at h
    rw [h]
    norm_num
  · simpa using Optimization.sum_firstHitStep_binary_eq s hs
  · simpa using Optimization.sum_extendedHitStep_binary_eq s hs
  · have h := Optimization.mean_normalizedEfficiency_binary_eq
      (by decide : 1 < Fintype.card (Fin 4)) s hs
    simp only [Fintype.card_fin] at h
    rw [h]
    norm_num

end PermutationAlgorithmsAndTables

end Papers.arxiv_2603_03613
