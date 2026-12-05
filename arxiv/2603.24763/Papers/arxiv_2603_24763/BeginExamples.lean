module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sicheng Zhou and Kai Zhang,
"Binary Expansion Group Intersection Network", arXiv:2603.24763 (v1),
https://arxiv.org/abs/2603.24763v1. Original paper copyright (c) 2026 Sicheng Zhou and Kai Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.GraphicalModel.MarkovRandomField
public import Papers.arxiv_2603_24763.BeginNetwork

/-!
# Binary Expansion Group Intersection Network: Graphical Examples

Formalization of Section 2.2 (`\label{subsec:examples}`, Examples 1–4) of Zhou and Zhang
(`arXiv:2603.24763v1`):

1. **Three binary variables ($r = s = t = 1$)**: `example1_three_binary_separates` showing that
   for $A \perp\!\!\!\perp C \mid B$, $\{B\}$ separates $\{A, AB\}$ from $\{C, BC\}$ in the BEGIN
   graph.
2. **Binary first-order Markov chain**: `IsBinaryMarkovChain`, `example2_markov_molecule_separates`
   for adjacent molecules $\langle X_j, X_{j+1} \rangle \cap \langle X_{j+1}, X_{j+2} \rangle$,
   `card_markovChainBeginVertex`, and `example2_chain_four_assembly` for the assembled
   $2k - 1$ interaction graph at $k = 4$.
3. **Higher-order conditioning set**: `pairwiseProduct3` and `example3_higher_order_cond_separates`
   for $B \perp\!\!\!\perp (A_1, A_2, A_3) \mid (A_1 A_2, A_2 A_3, A_3 A_1)$.
4. **Four-cycle global Markov random field beyond the Ising model**: `fourCycleGraph`,
   `example4_fourCycle_isGlobalMarkov`, `fourCycleNonPosMeasure`, and
   `example4_exists_nonpos_fourCycle_mrf`.

## Source correspondence

`BEGIN2026.tex` (`arXiv:2603.24763v1`), Section 2.2
(`\label{subsec:examples}`, Examples 1–4).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_24763

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal ProbabilityTheory

private lemma discreteMeasurableSpace_pi_unitsInt_ex (p : ℕ) :
    DiscreteMeasurableSpace (Fin p → ℤˣ) := by
  have : MeasurableSingletonClass ℤˣ :=
    ⟨fun u ↦ ⟨{(u : ℤ)}, trivial, by ext v; simp [Units.ext_iff]⟩⟩
  infer_instance

/-! ### 1. Example 1: Three binary variables ($r = s = t = 1$) -/

section Examples

/-- Cardinality of `BeginBIndex 1` (`{B}`) is `1`. -/
lemma card_beginBIndex_one : Fintype.card (BeginBIndex 1) = 1 := by decide
/-- Cardinality of `BeginLIndex 1 1` (`{A, AB}`) is `2`. -/
lemma card_beginLIndex_one_one : Fintype.card (BeginLIndex 1 1) = 2 := by decide
/-- Cardinality of `BeginRIndex 1 1` (`{C, BC}`) is `2`. -/
lemma card_beginRIndex_one_one : Fintype.card (BeginRIndex 1 1) = 2 := by decide
/-- Cardinality of `BeginVertex 1 1 1` (`{B, A, AB, C, BC}`) is `5`. -/
lemma card_beginVertex_one_one_one : Fintype.card (BeginVertex 1 1 1) = 5 := by decide
/-- The unique center vertex `{B}` in `BeginVertex 1 1 1`. -/
def example1CenterNode : BeginVertex 1 1 1 := Sum.inl ⟨fun _ ↦ 1, by decide⟩
/-- The main-effect vertex `A` in `BeginVertex 1 1 1`. -/
def example1ANode : BeginVertex 1 1 1 := Sum.inr (Sum.inl (⟨fun _ ↦ 1, by decide⟩, fun _ ↦ 0))
/-- The two-way interaction vertex `AB` in `BeginVertex 1 1 1`. -/
def example1ABNode : BeginVertex 1 1 1 := Sum.inr (Sum.inl (⟨fun _ ↦ 1, by decide⟩, fun _ ↦ 1))
/-- The main-effect vertex `C` in `BeginVertex 1 1 1`. -/
def example1CNode : BeginVertex 1 1 1 := Sum.inr (Sum.inr (fun _ ↦ 0, ⟨fun _ ↦ 1, by decide⟩))
/-- The two-way interaction vertex `BC` in `BeginVertex 1 1 1`. -/
def example1BCNode : BeginVertex 1 1 1 := Sum.inr (Sum.inr (fun _ ↦ 1, ⟨fun _ ↦ 1, by decide⟩))
private lemma fin_one_bit_eq_zero_or_one (Δ : Fin 1 → Fin 2) : Δ = 0 ∨ Δ = fun _ ↦ 1 := by
  generalize h : Δ 0 = x; fin_cases x
  · exact Or.inl (by ext i; fin_cases i; exact congrArg Fin.val h)
  · exact Or.inr (by ext i; fin_cases i; exact congrArg Fin.val h)
/-- The center range `Set.range Sum.inl` in `BeginVertex 1 1 1` equals `{B}`. -/
lemma range_inl_one_one_one_eq :
    (Set.range (Sum.inl : BeginBIndex 1 → BeginVertex 1 1 1)) = {example1CenterNode} := by
  ext v; refine ⟨?_, fun h ↦ h ▸ ⟨⟨fun _ ↦ 1, by decide⟩, rfl⟩⟩
  rintro ⟨⟨Δ, hΔ⟩, rfl⟩
  rcases fin_one_bit_eq_zero_or_one Δ with rfl | rfl
  · exact absurd rfl hΔ
  · rfl
/-- The left-wing range `Set.range (Sum.inr ∘ Sum.inl)` in `BeginVertex 1 1 1` equals `{A, AB}`. -/
lemma range_inr_inl_one_one_one_eq :
    (Set.range ((Sum.inr ∘ Sum.inl) : BeginLIndex 1 1 → BeginVertex 1 1 1)) =
      {example1ANode, example1ABNode} := by
  ext v; refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨⟨⟨Λ, hΛ⟩, Δ'⟩, rfl⟩
    rcases fin_one_bit_eq_zero_or_one Λ with rfl | rfl
    · exact absurd rfl hΛ
    · rcases fin_one_bit_eq_zero_or_one Δ' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rcases h with rfl | rfl
    · exact ⟨(⟨fun _ ↦ 1, by decide⟩, 0), rfl⟩
    · exact ⟨(⟨fun _ ↦ 1, by decide⟩, fun _ ↦ 1), rfl⟩
/-- The right-wing range `Set.range (Sum.inr ∘ Sum.inr)` in `BeginVertex 1 1 1` equals `{C, BC}`. -/
lemma range_inr_inr_one_one_one_eq :
    (Set.range ((Sum.inr ∘ Sum.inr) : BeginRIndex 1 1 → BeginVertex 1 1 1)) =
      {example1CNode, example1BCNode} := by
  ext v; refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨⟨Δ', ⟨Λ, hΛ⟩⟩, rfl⟩
    rcases fin_one_bit_eq_zero_or_one Λ with rfl | rfl
    · exact absurd rfl hΛ
    · rcases fin_one_bit_eq_zero_or_one Δ' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rcases h with rfl | rfl
    · exact ⟨(0, ⟨fun _ ↦ 1, by decide⟩), rfl⟩
    · exact ⟨(fun _ ↦ 1, ⟨fun _ ↦ 1, by decide⟩), rfl⟩
/-- **Section 2.2, Example 1**: for three binary random variables `A, B, C : Ω → Fin 1 → ℤˣ`
with `BinaryCondIndep P A B C`, the center `{B}` separates the left wing `{A, AB}` from the right
wing `{C, BC}` in `beginGraph P A B C`. -/
theorem example1_three_binary_separates {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Ω → Fin 1 → ℤˣ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) (hCI : BinaryCondIndep P A B C) :
    (beginGraph P A B C).Separates
      {example1ANode, example1ABNode} {example1CNode, example1BCNode} {example1CenterNode} := by
  rw [← range_inl_one_one_one_eq, ← range_inr_inl_one_one_one_eq, ← range_inr_inr_one_one_one_eq]
  exact (binaryCondIndep_iff_beginGraph_separates hA hB hC).mp hCI

/-! ### 2. Example 2: A binary first-order Markov chain -/

/-- A sequence `X : ℕ → Ω → Fin 1 → ℤˣ` is a (not necessarily stationary) first-order binary
Markov chain under `P` if for every `j : ℕ`, `X (j + 2)` is conditionally independent of the past
`(X 0, ..., X j)` given `X (j + 1)`. -/
def IsBinaryMarkovChain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → Fin 1 → ℤˣ) : Prop :=
  ∀ j : ℕ, BinaryCondIndep P (fun ω (i : Fin (j + 1)) ↦ X i.val ω 0) (X (j + 1)) (X (j + 2))
/-- Definitional equality for `IsBinaryMarkovChain`. -/
lemma isBinaryMarkovChain_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → Fin 1 → ℤˣ) : IsBinaryMarkovChain P X =
      (∀ j : ℕ, BinaryCondIndep P
        (fun ω (i : Fin (j + 1)) ↦ X i.val ω 0) (X (j + 1)) (X (j + 2))) := rfl
/-- Every first-order binary Markov chain satisfies
`BinaryCondIndep P (X j) (X (j + 1)) (X (j + 2))` for all `j : ℕ`. -/
lemma IsBinaryMarkovChain.binaryCondIndep_triple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Fin 1 → ℤˣ} (hX : ∀ n, Measurable (X n))
    (hMC : IsBinaryMarkovChain P X) (j : ℕ) :
    BinaryCondIndep P (X j) (X (j + 1)) (X (j + 2)) := by
  let _ : DiscreteMeasurableSpace (Fin (j + 1) → ℤˣ) :=
    discreteMeasurableSpace_pi_unitsInt_ex (j + 1)
  have hpast : Measurable (fun ω (i : Fin (j + 1)) ↦ X i.val ω 0) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply 0).comp (hX i.val)
  have hsub := (binaryCondIndep_iff_subsigmaCondIndep hpast (hX (j + 1)) (hX (j + 2))).mp (hMC j)
  have hle : MeasurableSpace.comap (X j) inferInstance ≤
      MeasurableSpace.comap (fun ω (i : Fin (j + 1)) ↦ X i.val ω 0) inferInstance := by
    rintro _ ⟨S, _, rfl⟩
    refine ⟨(fun (v : Fin (j + 1) → ℤˣ) (_ : Fin 1) ↦ v ⟨j, Nat.lt_succ_self j⟩) ⁻¹' S,
      .of_discrete, ?_⟩
    ext ω : 1; exact iff_of_eq (congrArg (· ∈ S) (by ext k; fin_cases k; rfl))
  exact (binaryCondIndep_iff_subsigmaCondIndep (hX j) (hX (j + 1)) (hX (j + 2))).mpr
    (hsub.mono_left hle)
/-- **Section 2.2, Example 2 (general molecule `j`)**: in a binary first-order Markov chain `X`,
for every `j : ℕ`, `{X_{j+1}}` separates `{X_j, X_j X_{j+1}}` from `{X_{j+2}, X_{j+1} X_{j+2}}`
in the local BEGIN molecule `beginGraph P (X j) (X (j + 1)) (X (j + 2))`. -/
theorem example2_markov_molecule_separates {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Fin 1 → ℤˣ} (hX : ∀ n, Measurable (X n))
    (hMC : IsBinaryMarkovChain P X) (j : ℕ) :
    (beginGraph P (X j) (X (j + 1)) (X (j + 2))).Separates
      {example1ANode, example1ABNode} {example1CNode, example1BCNode} {example1CenterNode} :=
  example1_three_binary_separates (hX j) (hX (j + 1)) (hX (j + 2)) (hMC.binaryCondIndep_triple hX j)
/-- Adjacency predicate for the assembled Markov-chain BEGIN graph on `Fin k ⊕ Fin (k - 1)`:
each center vertex `X_{j+1}` (`Sum.inl ⟨j + 1, _⟩`) is adjacent to `X_j`, `X_j X_{j+1}`,
`X_{j+2}`, and `X_{j+1} X_{j+2}`. -/
def markovChainAdj (k : ℕ) (u v : Fin k ⊕ Fin (k - 1)) : Prop :=
  ∃ j : Fin (k - 2),
    (u = Sum.inl ⟨j.val + 1, by omega⟩ ∧
      v ∈ ({Sum.inl ⟨j.val, by omega⟩, Sum.inr ⟨j.val, by omega⟩,
            Sum.inl ⟨j.val + 2, by omega⟩, Sum.inr ⟨j.val + 1, by omega⟩} :
            Set (Fin k ⊕ Fin (k - 1)))) ∨
    (v = Sum.inl ⟨j.val + 1, by omega⟩ ∧
      u ∈ ({Sum.inl ⟨j.val, by omega⟩, Sum.inr ⟨j.val, by omega⟩,
            Sum.inl ⟨j.val + 2, by omega⟩, Sum.inr ⟨j.val + 1, by omega⟩} :
            Set (Fin k ⊕ Fin (k - 1))))
/-- Assembled BEGIN interaction graph on the `2 * k - 1` chain and adjacent-pair nodes
`X_0, ..., X_{k-1}` (`Sum.inl i`) and `X_j X_{j+1}` (`Sum.inr j`), obtained as the union of the
`k - 2` local Markov molecules centered at `X_{j+1}`. -/
def markovChainBeginGraph (k : ℕ) : SimpleGraph (Fin k ⊕ Fin (k - 1)) where
  Adj := markovChainAdj k
  symm := ⟨fun _ _ ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩
  loopless := ⟨fun _ ⟨⟨j, _⟩, hj⟩ ↦ by
    rcases hj with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, Fin.mk.injEq,
        reduceCtorEq, or_false, false_or] at hw <;> rcases hw with hw | hw <;> omega⟩
/-- For `k ≥ 1`, the assembled Markov-chain BEGIN graph has `2 * k - 1` interaction nodes. -/
lemma card_markovChainBeginVertex {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Fin k ⊕ Fin (k - 1)) = 2 * k - 1 := by simp; omega
private lemma markovChain4_separates_of_closed {L R C : Set (Fin 4 ⊕ Fin 3)} (hdisj : Disjoint L R)
    (hstep : ∀ u ∈ L, ∀ v, (markovChainBeginGraph 4).Adj u v → v ∈ L ∨ v ∈ C) :
    (markovChainBeginGraph 4).Separates L R C := by
  intro a ha b hb p; induction p with
  | nil => exact (Set.disjoint_left.mp hdisj ha hb).elim
  | @cons u v w hadj q ih =>
    rcases hstep u ha v hadj with hvL | hvC
    · obtain ⟨z, hz, hzC⟩ := ih hvL hb; exact ⟨z, List.mem_cons_of_mem _ hz, hzC⟩
    · exact ⟨v, List.mem_cons_of_mem _ q.start_mem_support, hvC⟩
/-- **Section 2.2, Example 2 ($k = 4$ overlapping molecule assembly)**: for a 4-step binary Markov
chain `(X 0, X 1, X 2, X 3)`, both overlapping BEGIN molecules `beginGraph P (X 0) (X 1) (X 2)`
and `beginGraph P (X 1) (X 2) (X 3)` hold simultaneously, and in `markovChainBeginGraph 4`,
`{X 1}` separates `{X 0, X 0 X 1}` from `{X 2, X 1 X 2, X 3, X 2 X 3}` and `{X 2}` separates
`{X 0, X 0 X 1, X 1, X 1 X 2}` from `{X 3, X 2 X 3}`. -/
theorem example2_chain_four_assembly {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Fin 1 → ℤˣ} (hX : ∀ n, Measurable (X n))
    (hMC : IsBinaryMarkovChain P X) :
    (beginGraph P (X 0) (X 1) (X 2)).Separates
        {example1ANode, example1ABNode} {example1CNode, example1BCNode} {example1CenterNode} ∧
      (beginGraph P (X 1) (X 2) (X 3)).Separates
        {example1ANode, example1ABNode} {example1CNode, example1BCNode} {example1CenterNode} ∧
      (markovChainBeginGraph 4).Separates
        {Sum.inl 0, Sum.inr 0} {Sum.inl 2, Sum.inr 1, Sum.inl 3, Sum.inr 2} {Sum.inl 1} ∧
      (markovChainBeginGraph 4).Separates
        {Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1} {Sum.inl 3, Sum.inr 2} {Sum.inl 2} := by
  refine ⟨example2_markov_molecule_separates hX hMC 0, example2_markov_molecule_separates hX hMC 1,
    markovChain4_separates_of_closed ?_ ?_, markovChain4_separates_of_closed ?_ ?_⟩
  · rw [Set.disjoint_left]; intro u hu1 hu2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1 hu2
    rcases hu1 with rfl | rfl <;> rcases hu2 with h | h | h | h <;> cases h
  · intro u hu v ⟨⟨j, hj⟩, hadj⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hadj ⊢
    rcases j with _ | _ | j
    · rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rcases hu with h | h <;> cases h
      · exact Or.inr rfl
    · rcases hadj with ⟨rfl, _⟩ | ⟨rfl, hu'⟩
      · rcases hu with h | h <;> cases h
      · rcases hu with rfl | rfl <;> rcases hu' with h | h | h | h <;> cases h
    · omega
  · rw [Set.disjoint_left]; intro u hu1 hu2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1 hu2
    rcases hu1 with rfl | rfl | rfl | rfl <;> rcases hu2 with h | h <;> cases h
  · intro u hu v ⟨⟨j, hj⟩, hadj⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hadj ⊢
    rcases j with _ | _ | j
    · rcases hadj with ⟨rfl, hv⟩ | ⟨rfl, _⟩
      · rcases hv with rfl | rfl | rfl | rfl <;> simp
      · simp
    · rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rcases hu with h | h | h | h <;> cases h
      · exact Or.inr rfl
    · omega

/-! ### 3. Example 3: A higher-order conditioning set -/

section Ex3
variable {Ω : Type*}
/-- The three pairwise products `(A₁ A₂, A₂ A₃, A₃ A₁)` of a 3-bit binary random vector
`A : Ω → Fin 3 → ℤˣ`. -/
def pairwiseProduct3 (A : Ω → Fin 3 → ℤˣ) (ω : Ω) : Fin 3 → ℤˣ
  | 0 => A ω 0 * A ω 1 | 1 => A ω 1 * A ω 2 | 2 => A ω 2 * A ω 0
/-- Evaluation of `pairwiseProduct3` at coordinate `0` (`A₁ A₂`). -/
@[simp, grind =] lemma pairwiseProduct3_zero (A : Ω → Fin 3 → ℤˣ) (ω : Ω) :
    pairwiseProduct3 A ω 0 = A ω 0 * A ω 1 := rfl
/-- Evaluation of `pairwiseProduct3` at coordinate `1` (`A₂ A₃`). -/
@[simp, grind =] lemma pairwiseProduct3_one (A : Ω → Fin 3 → ℤˣ) (ω : Ω) :
    pairwiseProduct3 A ω 1 = A ω 1 * A ω 2 := rfl
/-- Evaluation of `pairwiseProduct3` at coordinate `2` (`A₃ A₁`). -/
@[simp, grind =] lemma pairwiseProduct3_two (A : Ω → Fin 3 → ℤˣ) (ω : Ω) :
    pairwiseProduct3 A ω 2 = A ω 2 * A ω 0 := rfl
/-- Deterministic relation $(A_1 A_2)(A_2 A_3)(A_3 A_1) = 1$ among the three pairwise products. -/
lemma pairwiseProduct3_prod_eq_one (A : Ω → Fin 3 → ℤˣ) (ω : Ω) :
    pairwiseProduct3 A ω 0 * pairwiseProduct3 A ω 1 * pairwiseProduct3 A ω 2 = 1 := by
  simp only [pairwiseProduct3]
  have hsq : ∀ u : ℤˣ, u * u = 1 := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  calc (A ω 0 * A ω 1) * (A ω 1 * A ω 2) * (A ω 2 * A ω 0)
      = (A ω 0 * A ω 0) * ((A ω 1 * A ω 1) * (A ω 2 * A ω 2)) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = 1 := by simp [hsq]
/-- Measurability of `pairwiseProduct3 A` for measurable `A`. -/
lemma measurable_pairwiseProduct3 [MeasurableSpace Ω] {A : Ω → Fin 3 → ℤˣ}
    (hA : Measurable A) : Measurable (pairwiseProduct3 A) := by
  let _ : DiscreteMeasurableSpace (Fin 3 → ℤˣ) := discreteMeasurableSpace_pi_unitsInt_ex 3
  exact (Measurable.of_discrete : Measurable (pairwiseProduct3 (Ω := Fin 3 → ℤˣ) id)).comp hA
/-- **Section 2.2, Example 3**: when $B \perp\!\!\!\perp (A_1, A_2, A_3) \mid (A_1 A_2, A_2 A_3,
A_3 A_1)$, the conditioning interaction group $\langle A_1 A_2, A_2 A_3, A_3 A_1 \rangle \setminus
\{1\}$ (`Set.range Sum.inl`) separates the left wing (`Set.range (Sum.inr ∘ Sum.inl)`) from the
right wing (`Set.range (Sum.inr ∘ Sum.inr)`) in `beginGraph P B (pairwiseProduct3 A) A`. -/
theorem example3_higher_order_cond_separates [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → Fin 1 → ℤˣ} {A : Ω → Fin 3 → ℤˣ}
    (hB : Measurable B) (hA : Measurable A) (hCI : BinaryCondIndep P B (pairwiseProduct3 A) A) :
    (beginGraph P B (pairwiseProduct3 A) A).Separates
      (Set.range (Sum.inr ∘ Sum.inl)) (Set.range (Sum.inr ∘ Sum.inr)) (Set.range Sum.inl) :=
  (binaryCondIndep_iff_beginGraph_separates hB (measurable_pairwiseProduct3 hA) hA).mp hCI
end Ex3

/-! ### 4. Example 4: Four-cycle global Markov random field beyond the Ising model -/

/-- The undirected four-cycle graph $0 - 1 - 2 - 3 - 0$ on `Fin 4`. -/
def fourCycleGraph : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> revert h <;> decide⟩

private lemma comap_eq_of_comp {Ω α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : Ω → α} {g : Ω → β} (φ : α → β) (ψ : β → α)
    (h1 : g = φ ∘ f) (h2 : f = ψ ∘ g) (hφ : Measurable φ) (hψ : Measurable ψ) :
    MeasurableSpace.comap f inferInstance = MeasurableSpace.comap g inferInstance := by
  refine le_antisymm ?_ ?_
  · rw [h2, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hψ.comap_le
  · rw [h1, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hφ.comap_le

private lemma blockCondIndep_singleton_pair_of_binaryCondIndep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin 4 → ℤˣ} (hX : Measurable X)
    {i j k l : Fin 4} {U : Ω → Fin 1 → ℤˣ} {V : Ω → Fin 2 → ℤˣ} {W : Ω → Fin 1 → ℤˣ}
    (hU : ∀ ω, U ω 0 = X ω i) (hV0 : ∀ ω, V ω 0 = X ω k) (hV1 : ∀ ω, V ω 1 = X ω l)
    (hW : ∀ ω, W ω 0 = X ω j) (hCI : BinaryCondIndep P U V W) :
    blockCondIndep (fun (idx : Fin 4) (ω : Ω) ↦ X ω idx) P {i} {j} {k, l} := by
  have hcomp : ∀ (idx : Fin 4) (g : Ω → ℤˣ), (∀ ω, g ω = X ω idx) → Measurable g := fun idx g hg ↦
    (funext hg : g = (fun x : Fin 4 → ℤˣ ↦ x idx) ∘ X) ▸ ((measurable_pi_apply idx).comp hX)
  have h1 : ∀ (idx : Fin 4) (F : Ω → Fin 1 → ℤˣ), (∀ ω, F ω 0 = X ω idx) → Measurable F :=
    fun idx F hF ↦ Measurable.of_eval fun a ↦ by fin_cases a; exact hcomp idx _ hF
  have hVm : Measurable V := Measurable.of_eval fun a ↦ by
    fin_cases a
    · exact hcomp k _ hV0
    · exact hcomp l _ hV1
  have hSub := (binaryCondIndep_iff_subsigmaCondIndep (h1 i U hU) hVm (h1 j W hW)).mp hCI
  have hEqSingle : ∀ (idx : Fin 4) (F : Ω → Fin 1 → ℤˣ), (∀ ω, F ω 0 = X ω idx) →
      blockSigma (fun (q : Fin 4) (ω : Ω) ↦ X ω q) {idx} =
        MeasurableSpace.comap F inferInstance := fun idx F hF ↦ by
    rw [blockSigma_eq_comap_restrict]
    refine comap_eq_of_comp (fun r _ ↦ r ⟨idx, Set.mem_singleton idx⟩) (fun u _ ↦ u 0) ?_ ?_
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
      (Measurable.of_eval fun _ ↦ measurable_pi_apply 0)
    · ext ω a; fin_cases a; exact congrArg Units.val (hF ω)
    · ext ω ⟨q, hq⟩; cases Set.mem_singleton_iff.mp hq; exact congrArg Units.val (hF ω).symm
  have hEqB : blockSigma (fun (q : Fin 4) (ω : Ω) ↦ X ω q) {k, l} =
      MeasurableSpace.comap V inferInstance := by
    rw [blockSigma_eq_comap_restrict]
    refine comap_eq_of_comp
      (fun r (a : Fin 2) ↦ if a = 0 then r ⟨k, by simp⟩ else r ⟨l, by simp⟩)
      (fun v q ↦ if q.val = k then v 0 else v 1) ?_ ?_
      (Measurable.of_eval fun a ↦ by fin_cases a <;> exact measurable_pi_apply _)
      (Measurable.of_eval fun q ↦ by
        by_cases hqk : q.val = k <;> simp only [hqk, ↓reduceIte] <;> exact measurable_pi_apply _)
    · ext ω a; fin_cases a <;> simp [hV0, hV1]
    · ext ω ⟨q, hq⟩; by_cases hqk : q = k
      · subst hqk; simp [hV0]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hqk, false_or] at hq; subst hq
        simp [hqk, hV1]
  rw [blockCondIndep_iff, hEqSingle i U hU, hEqB, hEqSingle j W hW]; exact hSub

private lemma fourCycle_not_adj_of_separates {A B C : Set (Fin 4)}
    (hAC : Disjoint A C) (hBC : Disjoint B C) (hsep : fourCycleGraph.Separates A B C)
    {x y : Fin 4} (hx : x ∈ A) (hy : y ∈ B) : ¬ fourCycleGraph.Adj x y := fun hadj ↦ by
  obtain ⟨z, hz, hzC⟩ := hsep hx hy hadj.toWalk
  simp only [SimpleGraph.Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact Set.disjoint_left.mp hAC hx hzC
  · exact Set.disjoint_left.mp hBC hy hzC

private lemma fourCycle_antipodal_sets {A B C : Set (Fin 4)} (u v w₁ w₂ : Fin 4)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsep : fourCycleGraph.Separates A B C) (hu : u ∈ A) (hv : v ∈ B)
    (huw₁ : fourCycleGraph.Adj u w₁) (hw₁v : fourCycleGraph.Adj w₁ v)
    (huw₂ : fourCycleGraph.Adj u w₂) (hw₂v : fourCycleGraph.Adj w₂ v)
    (hne : u ≠ v ∧ u ≠ w₁ ∧ u ≠ w₂ ∧ v ≠ w₁ ∧ v ≠ w₂)
    (hall : ∀ z : Fin 4, z = u ∨ z = v ∨ z = w₁ ∨ z = w₂) : A = {u} ∧ B = {v} ∧ C = {w₁, w₂} := by
  have hnot {x y} (hx : x ∈ A) (hy : y ∈ B) := fourCycle_not_adj_of_separates hAC hBC hsep hx hy
  obtain ⟨huv, huw₁', huw₂', hvw₁, hvw₂⟩ := hne
  have hvA : v ∉ A := Set.disjoint_right.mp hAB hv
  have hw₁A : w₁ ∉ A := fun h ↦ hnot h hv hw₁v
  have hw₂A : w₂ ∉ A := fun h ↦ hnot h hv hw₂v
  have huB : u ∉ B := Set.disjoint_left.mp hAB hu
  have hw₁B : w₁ ∉ B := fun h ↦ hnot hu h huw₁
  have hw₂B : w₂ ∉ B := fun h ↦ hnot hu h huw₂
  have hw_mem_C : ∀ {w : Fin 4}, fourCycleGraph.Adj u w → fourCycleGraph.Adj w v → w ∈ C := by
    intro w huw hwv; obtain ⟨z, hz, hzC⟩ := hsep hu hv (.cons huw (.cons hwv .nil))
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact (Set.disjoint_left.mp hAC hu hzC).elim
    · exact hzC
    · exact (Set.disjoint_left.mp hBC hv hzC).elim
  refine ⟨?_, ?_, ?_⟩
  · ext z; rcases hall z with rfl | rfl | rfl | rfl <;>
      simp [hu, hvA, hw₁A, hw₂A, huv.symm, huw₁'.symm, huw₂'.symm]
  · ext z; rcases hall z with rfl | rfl | rfl | rfl <;>
      simp [hv, huB, hw₁B, hw₂B, huv, hvw₁.symm, hvw₂.symm]
  · ext z; rcases hall z with rfl | rfl | rfl | rfl <;>
      simp [Set.disjoint_left.mp hAC hu, Set.disjoint_left.mp hBC hv, hw_mem_C huw₁ hw₁v,
        hw_mem_C huw₂ hw₂v, huw₁', huw₂', hvw₁, hvw₂]

/-- **Section 2.2, Example 4 (Global Markov property without strict positivity)**: if a measurable
four-bit random vector `X : Ω → Fin 4 → ℤˣ` under a probability measure `P` satisfies the two
BEGIN molecules $X_1 \perp\!\!\!\perp X_3 \mid (X_2, X_4)$ and
$X_2 \perp\!\!\!\perp X_4 \mid (X_1, X_3)$, then `X` satisfies `IsGlobalMarkov fourCycleGraph`
without assuming strict positivity of the joint pmf. -/
theorem example4_fourCycle_isGlobalMarkov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Fin 4 → ℤˣ} (hX : Measurable X)
    (h13 : BinaryCondIndep P (fun ω (_ : Fin 1) ↦ X ω 0)
      (fun ω (i : Fin 2) ↦ if i = 0 then X ω 1 else X ω 3) (fun ω (_ : Fin 1) ↦ X ω 2))
    (h24 : BinaryCondIndep P (fun ω (_ : Fin 1) ↦ X ω 1)
      (fun ω (i : Fin 2) ↦ if i = 0 then X ω 0 else X ω 2) (fun ω (_ : Fin 1) ↦ X ω 3)) :
    IsGlobalMarkov fourCycleGraph (blockCondIndep (fun (i : Fin 4) (ω : Ω) ↦ X ω i) P) := by
  have hsemi := isSemiGraphoid_blockCondIndep (μ := P) fun i ↦ (measurable_pi_apply i).comp hX
  have hm13 := blockCondIndep_singleton_pair_of_binaryCondIndep hX
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) h13
  have hm24 := blockCondIndep_singleton_pair_of_binaryCondIndep hX
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) h24
  intro A B C hAB hAC hBC hsep
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩; · exact hsemi.trivial_left B C
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩; · exact hsemi.trivial_right A C
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x ↦ by fin_cases x <;> decide
  have hpair : ∀ {u v : Fin 4} (w₁ w₂ : Fin 4), u ∈ A → v ∈ B →
      fourCycleGraph.Adj u w₁ ∧ fourCycleGraph.Adj w₁ v ∧
      fourCycleGraph.Adj u w₂ ∧ fourCycleGraph.Adj w₂ v →
      u ≠ v ∧ u ≠ w₁ ∧ u ≠ w₂ ∧ v ≠ w₁ ∧ v ≠ w₂ →
      (∀ z : Fin 4, z = u ∨ z = v ∨ z = w₁ ∨ z = w₂) →
      blockCondIndep (fun (i : Fin 4) (ω : Ω) ↦ X ω i) P {u} {v} {w₁, w₂} →
      blockCondIndep (fun (i : Fin 4) (ω : Ω) ↦ X ω i) P A B C := by
    rintro u v w₁ w₂ hu hv ⟨hw₁, hw₁', hw₂, hw₂'⟩ hne hall hm
    obtain ⟨rfl, rfl, rfl⟩ :=
      fourCycle_antipodal_sets u v w₁ w₂ hAB hAC hBC hsep hu hv hw₁ hw₁' hw₂ hw₂' hne hall
    exact hm
  rcases hfin4 a with rfl | rfl | rfl | rfl <;> rcases hfin4 b with rfl | rfl | rfl | rfl
  all_goals try first
    | exact (Set.disjoint_left.mp hAB ha hb).elim
    | exact (fourCycle_not_adj_of_separates hAC hBC hsep ha hb
        (by simp only [fourCycleGraph]; decide)).elim
  · exact hpair 1 3 ha hb (by simp only [fourCycleGraph]; decide) (by decide)
      (by intro z; fin_cases z <;> decide) hm13
  · exact hpair 0 2 ha hb (by simp only [fourCycleGraph]; decide) (by decide)
      (by intro z; fin_cases z <;> decide) hm24
  · exact hpair 1 3 ha hb (by simp only [fourCycleGraph]; decide) (by decide)
      (by intro z; fin_cases z <;> decide) (hsemi.symm hm13)
  · exact hpair 0 2 ha hb (by simp only [fourCycleGraph]; decide) (by decide)
      (by intro z; fin_cases z <;> decide) (hsemi.symm hm24)

private def finFourUnitsEquiv : (ℤˣ × ℤˣ × ℤˣ × ℤˣ) ≃ (Fin 4 → ℤˣ) where
  toFun t i := match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
  right_inv x := by funext i; fin_cases i <;> rfl
private lemma sum_fin_four_units (g : (Fin 4 → ℤˣ) → ℝ) :
    (∑ x : Fin 4 → ℤˣ, g x) = ∑ x0 ∈ ({1, -1} : Finset ℤˣ), ∑ x1 ∈ ({1, -1} : Finset ℤˣ),
      ∑ x2 ∈ ({1, -1} : Finset ℤˣ), ∑ x3 ∈ ({1, -1} : Finset ℤˣ),
        g (finFourUnitsEquiv (x0, x1, x2, x3)) := by
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u; rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [← finFourUnitsEquiv.sum_comp, Fintype.sum_prod_type]; simp only [huniv, Fintype.sum_prod_type]
/-- Probability mass function on `Fin 4 → ℤˣ` assigning mass `1/4` to the four configurations
with `x 0 = 1` and `x 2 = 1`, and mass `0` to the remaining twelve configurations. -/
noncomputable def fourCycleNonPosDist (x : Fin 4 → ℤˣ) : ℝ := if x 0 = 1 ∧ x 2 = 1 then 1 / 4 else 0
/-- `fourCycleNonPosDist` is a valid probability distribution on `Fin 4 → ℤˣ`. -/
lemma isProbDist_fourCycleNonPosDist : IsProbDist fourCycleNonPosDist := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ by dsimp only [fourCycleNonPosDist]; split_ifs <;> norm_num, ?_⟩
  simp only [sum_fin_four_units, Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1),
    fourCycleNonPosDist, finFourUnitsEquiv, Equiv.coe_fn_mk]; norm_num
/-- Explicit probability measure on `Fin 4 → ℤˣ` induced by `fourCycleNonPosDist`. -/
noncomputable def fourCycleNonPosMeasure : Measure (Fin 4 → ℤˣ) :=
  isProbDist_fourCycleNonPosDist.toPMF.toMeasure
/-- `fourCycleNonPosMeasure` is a probability measure on `Fin 4 → ℤˣ`. -/
instance isProbabilityMeasure_fourCycleNonPosMeasure :
    IsProbabilityMeasure fourCycleNonPosMeasure := PMF.toMeasure.isProbabilityMeasure _
/-- **Section 2.2, Example 4 (Explicit non-Ising four-cycle global MRF witness)**:
`fourCycleNonPosMeasure` is a probability measure on `Fin 4 → ℤˣ` satisfying both BEGIN
molecules $X_1 \perp\!\!\!\perp X_3 \mid (X_2, X_4)$ and
$X_2 \perp\!\!\!\perp X_4 \mid (X_1, X_3)$ as well as `IsGlobalMarkov fourCycleGraph`, while
assigning zero probability to `fun _ ↦ -1` (hence outside the strictly positive Ising family). -/
theorem example4_exists_nonpos_fourCycle_mrf :
    IsProbabilityMeasure fourCycleNonPosMeasure ∧
      BinaryCondIndep fourCycleNonPosMeasure (fun x (_ : Fin 1) ↦ x 0)
        (fun x (i : Fin 2) ↦ if i = 0 then x 1 else x 3) (fun x (_ : Fin 1) ↦ x 2) ∧
      BinaryCondIndep fourCycleNonPosMeasure (fun x (_ : Fin 1) ↦ x 1)
        (fun x (i : Fin 2) ↦ if i = 0 then x 0 else x 2) (fun x (_ : Fin 1) ↦ x 3) ∧
      IsGlobalMarkov fourCycleGraph
        (blockCondIndep (fun (i : Fin 4) (x : Fin 4 → ℤˣ) ↦ x i) fourCycleNonPosMeasure) ∧
      ∃ x : Fin 4 → ℤˣ, fourCycleNonPosMeasure {x} = 0 := by
  classical
  let _ : DiscreteMeasurableSpace (Fin 4 → ℤˣ) := discreteMeasurableSpace_pi_unitsInt_ex 4
  have hreal_set : ∀ (E : Set (Fin 4 → ℤˣ)) [DecidablePred (· ∈ E)],
      fourCycleNonPosMeasure.real E =
        ∑ x0 ∈ ({1, -1} : Finset ℤˣ), ∑ x1 ∈ ({1, -1} : Finset ℤˣ),
          ∑ x2 ∈ ({1, -1} : Finset ℤˣ), ∑ x3 ∈ ({1, -1} : Finset ℤˣ),
            if finFourUnitsEquiv (x0, x1, x2, x3) ∈ E then
              fourCycleNonPosDist (finFourUnitsEquiv (x0, x1, x2, x3)) else 0 := by
    intro E _
    conv_lhs =>
      rw [show E = ⋃ x ∈ (Finset.univ.filter (· ∈ E)), ({x} : Set (Fin 4 → ℤˣ)) by ext y; simp]
    rw [measureReal_biUnion_finset (fun x _ y _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ .of_discrete), Finset.sum_filter]
    have hpt : (∑ x : Fin 4 → ℤˣ, if x ∈ E then fourCycleNonPosMeasure.real {x} else 0) =
        ∑ x : Fin 4 → ℤˣ, if x ∈ E then fourCycleNonPosDist x else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs
      · simp [Measure.real, fourCycleNonPosMeasure,
          ENNReal.toReal_ofReal (isProbDist_fourCycleNonPosDist.nonneg x)]
      · rfl
    rw [hpt, sum_fin_four_units]
  have hci_pair : ∀ (i j k l : Fin 4),
      (i = 0 ∧ j = 2 ∧ k = 1 ∧ l = 3) ∨ (i = 1 ∧ j = 3 ∧ k = 0 ∧ l = 2) →
      BinaryCondIndep fourCycleNonPosMeasure (fun x (_ : Fin 1) ↦ x i)
        (fun x (idx : Fin 2) ↦ if idx = 0 then x k else x l) (fun x (_ : Fin 1) ↦ x j) := by
    rintro i j k l (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    all_goals
      rw [binaryCondIndep_iff_mul]; intro a b c
      simp only [hreal_set, Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1),
        fourCycleNonPosDist, finFourUnitsEquiv, Equiv.coe_fn_mk, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Fin.forall_fin_one, Fin.forall_fin_two]
      rcases Int.units_eq_one_or (a 0) with ha0 | ha0 <;>
        rcases Int.units_eq_one_or (b 0) with hb0 | hb0 <;>
        rcases Int.units_eq_one_or (b 1) with hb1 | hb1 <;>
        rcases Int.units_eq_one_or (c 0) with hc0 | hc0 <;>
        simp [ha0, hb0, hb1, hc0] <;> norm_num
  have h13 := hci_pair 0 2 1 3 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  have h24 := hci_pair 1 3 0 2 (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  exact ⟨isProbabilityMeasure_fourCycleNonPosMeasure, h13, h24,
    example4_fourCycle_isGlobalMarkov measurable_id h13 h24,
    ⟨fun _ ↦ -1, by simp [fourCycleNonPosMeasure, fourCycleNonPosDist]⟩⟩
end Examples
end Papers.arxiv_2603_24763
