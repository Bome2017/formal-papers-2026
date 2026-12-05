module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilge Varol, Tınaz Ekim, Kübra
   Tanınmış, "A Benders Decomposition Approach for the k-Defensive Domination Problem",
   arXiv:2605.17982, https://arxiv.org/abs/2605.17982. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Defensive
public import PaperLib.Computability.Complexity.IndependentSet
public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith

/-!
# The $k$-Defensive Domination Problem and $\mathrm{coNP}$-Hardness of Verification

Formalization of the optimization problem ($k$-DefDom) and the computational complexity theorem
for $k$-defensive dominating set verification from Section 2 of Bilge Varol, Tınaz Ekim, and
Kübra Tanınmış, *"A Benders Decomposition Approach for the k-Defensive Domination Problem"*
(`arXiv:2605.17982`), verified under standard Lean axioms.

## Main declarations

- **Optimization problem ($k$-DefDom)**: `Papers.«arxiv-2605.17982».KDefDomProblem`,
  `Papers.«arxiv-2605.17982».IsOptimalKDefDom`,
  `Papers.«arxiv-2605.17982».isOptimalKDefDom_iff_card_eq_kDefDomNumber`,
  `Papers.«arxiv-2605.17982».exists_isOptimalKDefDom`,
  `Papers.«arxiv-2605.17982».KDefDomProblem.IsFeasible`,
  `Papers.«arxiv-2605.17982».KDefDomProblem.IsOptimal`,
  `Papers.«arxiv-2605.17982».KDefDomProblem.optNumber`,
  `Papers.«arxiv-2605.17982».KDefDomProblem.exists_isOptimal`.
- **Verification language & encoding**: `Papers.«arxiv-2605.17982».KDefDomVerifyInstance`,
  `Papers.«arxiv-2605.17982».encodeKDefDomVerify`,
  `Papers.«arxiv-2605.17982».encodeKDefDomVerify_injective`,
  `Papers.«arxiv-2605.17982».kDefDomVerifyLanguage`,
  `Papers.«arxiv-2605.17982».IsCoNPHard`, `Papers.«arxiv-2605.17982».IsCoNPComplete`,
  `Papers.«arxiv-2605.17982».isCoNPHard_iff_isNPHard_compl`,
  `Papers.«arxiv-2605.17982».kDefDomVerifyLanguage_inCoNP`.
- **Karp reduction & $\mathrm{coNP}$-hardness**:
  `Papers.«arxiv-2605.17982».independentSetToKDefDomVerify`,
  `Papers.«arxiv-2605.17982».independentSetToKDefDomVerify_mem_iff`,
  `Papers.«arxiv-2605.17982».computableInPolyTime_independentSetToKDefDomVerify`,
  `Papers.«arxiv-2605.17982».polyTimeManyOneReducible_independentSet_not_kDefDomVerify`,
  `Papers.«arxiv-2605.17982».kDefDomVerifyLanguage_isCoNPHard`,
  `Papers.«arxiv-2605.17982».kDefDomVerifyLanguage_isCoNPComplete`.
- **Concrete witnesses**: `Papers.«arxiv-2605.17982».isOptimalKDefDom_cycleGraph_four_three`,
  `Papers.«arxiv-2605.17982».yesWitnessKDefDomVerify`,
  `Papers.«arxiv-2605.17982».noWitnessKDefDomVerify`,
  `Papers.«arxiv-2605.17982».exists_mem_and_not_mem_kDefDomVerifyLanguage`,
  `Papers.«arxiv-2605.17982».red_yesWitness_not_mem`,
  `Papers.«arxiv-2605.17982».red_noWitness_mem`.

## Source correspondence

- `arXiv:2605.17982`, Section 2, Definition 1 ($k$-DefDom problem): `KDefDomProblem`,
  `IsOptimalKDefDom`, `exists_isOptimalKDefDom`,
  `isOptimalKDefDom_iff_card_eq_kDefDomNumber`.
- `arXiv:2605.17982`, Section 2, `\label{thm:coNPhard}`: `KDefDomVerifyInstance`,
  `kDefDomVerifyLanguage`, `IsCoNPHard`, `kDefDomVerifyLanguage_isCoNPHard` (together with
  `kDefDomVerifyLanguage_inCoNP` and `kDefDomVerifyLanguage_isCoNPComplete`).
-/

@[expose] public section

namespace Papers.arxiv_2605_17982

open Computability

/-! ### 1. The $k$-Defensive Domination Optimization Problem -/

section OptimizationProblem

/-- An instance of the $k$-defensive domination optimization problem on a vertex type `V`:
a simple graph `graph : SimpleGraph V` together with the attack-cardinality parameter `k : ℕ`. -/
@[ext]
structure KDefDomProblem (V : Type*) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- The number `k` of simultaneously attacked vertices to be defended. -/
  k : ℕ

/-- A finite vertex subset `D : Finset V` is an optimal `k`-defensive dominating set for `G` if
it is `k`-defensive dominating and has minimum cardinality among all `k`-defensive dominating
finsets of `G`. -/
def IsOptimalKDefDom {V : Type*} (G : SimpleGraph V) (k : ℕ) (D : Finset V) : Prop :=
  G.IsKDefensiveDominatingSet k (D : Set V) ∧
    ∀ D' : Finset V, G.IsKDefensiveDominatingSet k (D' : Set V) → D.card ≤ D'.card

lemma isOptimalKDefDom_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    IsOptimalKDefDom G k D = (G.IsKDefensiveDominatingSet k (D : Set V) ∧
      ∀ D' : Finset V, G.IsKDefensiveDominatingSet k (D' : Set V) → D.card ≤ D'.card) := rfl

@[simp, grind =]
lemma isOptimalKDefDom_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {D : Finset V} :
    IsOptimalKDefDom G k D ↔ G.IsKDefensiveDominatingSet k (D : Set V) ∧
      ∀ D' : Finset V, G.IsKDefensiveDominatingSet k (D' : Set V) → D.card ≤ D'.card := Iff.rfl

/-- An optimal `k`-defensive dominating set is `k`-defensive dominating. -/
lemma IsOptimalKDefDom.isKDefensiveDominatingSet {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {D : Finset V} (hD : IsOptimalKDefDom G k D) : G.IsKDefensiveDominatingSet k (D : Set V) :=
  hD.1

/-- An optimal `k`-defensive dominating set has cardinality at most that of any feasible `D'`. -/
lemma IsOptimalKDefDom.card_le {V : Type*} {G : SimpleGraph V} {k : ℕ} {D D' : Finset V}
    (hD : IsOptimalKDefDom G k D) (hD' : G.IsKDefensiveDominatingSet k (D' : Set V)) :
    D.card ≤ D'.card :=
  hD.2 D' hD'

/-- On a finite vertex type, `D` is an optimal `k`-defensive dominating set if and only if `D` is
`k`-defensive dominating and its cardinality equals `G.kDefDomNumber k`. -/
theorem isOptimalKDefDom_iff_card_eq_kDefDomNumber {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {D : Finset V} :
    IsOptimalKDefDom G k D ↔
      G.IsKDefensiveDominatingSet k (D : Set V) ∧ D.card = G.kDefDomNumber k := by
  refine ⟨fun hD ↦ ⟨hD.1, le_antisymm ?_ (G.kDefDomNumber_le_of_isKDefensiveDominatingSet hD.1)⟩,
    fun ⟨hD, hc⟩ ↦ ⟨hD, fun D' hD' ↦ ?_⟩⟩
  · obtain ⟨D', hD', hc'⟩ := G.exists_isKDefensiveDominatingSet_card_eq_kDefDomNumber k
    exact (hD.2 D' hD').trans_eq hc'
  · exact hc.trans_le (G.kDefDomNumber_le_of_isKDefensiveDominatingSet hD')

/-- Every optimal `k`-defensive dominating set on a finite vertex type has cardinality equal to
`G.kDefDomNumber k`. -/
theorem IsOptimalKDefDom.card_eq_kDefDomNumber {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {D : Finset V} (hD : IsOptimalKDefDom G k D) :
    D.card = G.kDefDomNumber k :=
  (isOptimalKDefDom_iff_card_eq_kDefDomNumber.mp hD).2

/-- Every finite graph admits an optimal `k`-defensive dominating set for any `k : ℕ`. -/
theorem exists_isOptimalKDefDom {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ D : Finset V, IsOptimalKDefDom G k D := by
  let _ := Fintype.ofFinite V
  obtain ⟨D, hD, hc⟩ := G.exists_isKDefensiveDominatingSet_card_eq_kDefDomNumber k
  exact ⟨D, isOptimalKDefDom_iff_card_eq_kDefDomNumber.mpr ⟨hD, hc⟩⟩

namespace KDefDomProblem

/-- Feasibility predicate for a `KDefDomProblem V`: `D` is a `P.k`-defensive dominating set of
`P.graph`. -/
def IsFeasible {V : Type*} (P : KDefDomProblem V) (D : Finset V) : Prop :=
  P.graph.IsKDefensiveDominatingSet P.k (D : Set V)

lemma isFeasible_def {V : Type*} (P : KDefDomProblem V) (D : Finset V) :
    P.IsFeasible D = P.graph.IsKDefensiveDominatingSet P.k (D : Set V) := rfl

@[simp, grind =]
lemma isFeasible_iff {V : Type*} {P : KDefDomProblem V} {D : Finset V} :
    P.IsFeasible D ↔ P.graph.IsKDefensiveDominatingSet P.k (D : Set V) := Iff.rfl

/-- Optimality predicate for a `KDefDomProblem V`: `D` is a minimum-cardinality `P.k`-defensive
dominating finset of `P.graph`. -/
def IsOptimal {V : Type*} (P : KDefDomProblem V) (D : Finset V) : Prop :=
  IsOptimalKDefDom P.graph P.k D

lemma isOptimal_def {V : Type*} (P : KDefDomProblem V) (D : Finset V) :
    P.IsOptimal D = IsOptimalKDefDom P.graph P.k D := rfl

@[simp, grind =]
lemma isOptimal_iff {V : Type*} {P : KDefDomProblem V} {D : Finset V} :
    P.IsOptimal D ↔ IsOptimalKDefDom P.graph P.k D := Iff.rfl

/-- Optimal objective value of a finite `KDefDomProblem V`, namely `P.graph.kDefDomNumber P.k`. -/
noncomputable def optNumber {V : Type*} [Fintype V] (P : KDefDomProblem V) : ℕ :=
  P.graph.kDefDomNumber P.k

lemma optNumber_def {V : Type*} [Fintype V] (P : KDefDomProblem V) :
    P.optNumber = P.graph.kDefDomNumber P.k := rfl

/-- Every finite `KDefDomProblem` admits an optimal solution. -/
theorem exists_isOptimal {V : Type*} [Finite V] (P : KDefDomProblem V) :
    ∃ D : Finset V, P.IsOptimal D :=
  exists_isOptimalKDefDom P.graph P.k

/-- Every optimal solution of a finite `KDefDomProblem` attains cardinality `P.optNumber`. -/
theorem IsOptimal.card_eq_optNumber {V : Type*} [Fintype V] {P : KDefDomProblem V}
    {D : Finset V} (hD : P.IsOptimal D) : D.card = P.optNumber :=
  hD.card_eq_kDefDomNumber

end KDefDomProblem

/-- Concrete optimality witness: on `cycleGraph 4` with `k = 3`, `{0, 1, 2}` is an optimal
`3`-defensive dominating set. -/
theorem isOptimalKDefDom_cycleGraph_four_three :
    IsOptimalKDefDom (SimpleGraph.cycleGraph 4) 3 ({0, 1, 2} : Finset (Fin 4)) :=
  isOptimalKDefDom_iff_card_eq_kDefDomNumber.mpr
    ⟨SimpleGraph.isKDefensiveDominatingSet_cycleGraph_four_three,
      (by decide : ({0, 1, 2} : Finset (Fin 4)).card = 3).trans
        SimpleGraph.kDefDomNumber_cycleGraph_four_three.symm⟩

/-- On `cycleGraph 4` with `k = 3`, `{0, 1}` is not optimal (not even feasible). -/
theorem not_isOptimalKDefDom_cycleGraph_four_two :
    ¬ IsOptimalKDefDom (SimpleGraph.cycleGraph 4) 3 ({0, 1} : Finset (Fin 4)) :=
  fun h ↦ SimpleGraph.not_isKDefensiveDominatingSet_cycleGraph_four_two h.isKDefensiveDominatingSet

/-- On `cycleGraph 4` with `k = 3`, `Finset.univ` (size `4`) is feasible yet not optimal. -/
theorem not_isOptimalKDefDom_cycleGraph_four_univ :
    ¬ IsOptimalKDefDom (SimpleGraph.cycleGraph 4) 3 (Finset.univ : Finset (Fin 4)) := by
  intro h
  have hcard := h.card_eq_kDefDomNumber
  rw [Finset.card_univ, Fintype.card_fin, SimpleGraph.kDefDomNumber_cycleGraph_four_three] at hcard
  exact absurd hcard (by decide)

end OptimizationProblem

/-! ### 2. Decision Formulation, Encoding, $\mathrm{coNP}$-Hardness, and Non-Vacuity -/

section VerificationProblem

/-- A canonical decision instance `(n, G, k, D)` for $k$-defensive dominating set verification:
a finite simple graph `graph` on `Fin n`, an attack bound `k : ℕ`, and a candidate defender subset
`defenders : Finset (Fin n)`. -/
structure KDefDomVerifyInstance where
  /-- Number of vertices in the graph (vertices are `Fin n`). -/
  n : ℕ
  /-- Simple graph on `Fin n`. -/
  graph : SimpleGraph (Fin n)
  /-- Simultaneous attack size bound `k`. -/
  k : ℕ
  /-- Candidate defender subset `D ⊆ Fin n`. -/
  defenders : Finset (Fin n)

/-- Extensionality for `KDefDomVerifyInstance`. -/
@[ext]
theorem KDefDomVerifyInstance.ext {I₁ I₂ : KDefDomVerifyInstance}
    (hn : I₁.n = I₂.n) (hg : HEq I₁.graph I₂.graph) (hk : I₁.k = I₂.k)
    (hd : HEq I₁.defenders I₂.defenders) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hn hg hk hd; subst hn; cases hg; subst hk; cases hd; rfl

/-- Characteristic bit-vector of `inst.defenders` ordered over `List.finRange inst.n`. -/
def KDefDomVerifyInstance.defendersMask (inst : KDefDomVerifyInstance) : List Bool :=
  (List.finRange inst.n).map fun v ↦ decide (v ∈ inst.defenders)

lemma KDefDomVerifyInstance.defendersMask_def (inst : KDefDomVerifyInstance) :
    inst.defendersMask = (List.finRange inst.n).map fun v ↦ decide (v ∈ inst.defenders) := rfl

@[simp, grind =]
lemma KDefDomVerifyInstance.length_defendersMask (inst : KDefDomVerifyInstance) :
    inst.defendersMask.length = inst.n := by
  simp [defendersMask]

/-- Canonical finite-alphabet (`Bool ⊕ Unit`) encoding of `KDefDomVerifyInstance`: the `n × n`
row-major adjacency matrix (`SimpleGraph.encodeFinGraph`) followed by the `n`-bit defender
indicator vector on `Sum.inl`, paired with the unary encoding of `k` on `Sum.inr`. -/
noncomputable def encodeKDefDomVerify (inst : KDefDomVerifyInstance) : List (Bool ⊕ Unit) :=
  encodeProdList (id : List Bool → List Bool) unaryUnit
    (SimpleGraph.encodeFinGraph ⟨inst.n, inst.graph⟩ ++ inst.defendersMask, inst.k)

lemma encodeKDefDomVerify_def (inst : KDefDomVerifyInstance) :
    encodeKDefDomVerify inst =
      encodeProdList (id : List Bool → List Bool) unaryUnit
        (SimpleGraph.encodeFinGraph ⟨inst.n, inst.graph⟩ ++ inst.defendersMask, inst.k) := rfl

@[simp, grind =]
lemma encodeKDefDomVerify_apply (inst : KDefDomVerifyInstance) :
    encodeKDefDomVerify inst =
      (SimpleGraph.encodeFinGraph ⟨inst.n, inst.graph⟩ ++ inst.defendersMask).map Sum.inl ++
        (unaryUnit inst.k).map Sum.inr := by
  rw [encodeKDefDomVerify_def, encodeProdList_apply, id_eq]

lemma length_encodeKDefDomVerify (inst : KDefDomVerifyInstance) :
    (encodeKDefDomVerify inst).length = inst.n * inst.n + inst.n + inst.k := by
  rw [encodeKDefDomVerify_def, length_encodeProdList, id_eq, List.length_append,
    SimpleGraph.length_encodeFinGraph, KDefDomVerifyInstance.length_defendersMask,
    length_unaryUnit]

private lemma sqrt_sq_add_self (m : ℕ) : Nat.sqrt (m * m + m) = m := by
  refine le_antisymm ?_ (Nat.le_sqrt.mpr (by omega))
  rw [← Nat.lt_succ_iff]
  exact Nat.sqrt_lt.mpr (by nlinarith)

private lemma filterMap_getLeft_encodeKDefDomVerify (inst : KDefDomVerifyInstance) :
    (encodeKDefDomVerify inst).filterMap Sum.getLeft? =
      SimpleGraph.encodeFinGraph ⟨inst.n, inst.graph⟩ ++ inst.defendersMask := by
  simp [encodeKDefDomVerify_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]

private lemma filterMap_getRight_encodeKDefDomVerify (inst : KDefDomVerifyInstance) :
    (encodeKDefDomVerify inst).filterMap Sum.getRight? = unaryUnit inst.k := by
  simp [encodeKDefDomVerify_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]

/-- The encoding `encodeKDefDomVerify` is injective on `KDefDomVerifyInstance`. -/
theorem encodeKDefDomVerify_injective : Function.Injective encodeKDefDomVerify := by
  rintro ⟨n₁, G₁, k₁, D₁⟩ ⟨n₂, G₂, k₂, D₂⟩ h
  have hk_list : unaryUnit k₁ = unaryUnit k₂ := by
    simpa only [filterMap_getRight_encodeKDefDomVerify] using
      congrArg (List.filterMap Sum.getRight?) h
  have hk : k₁ = k₂ := by
    simpa only [length_unaryUnit] using congrArg List.length hk_list
  have hleft :
      SimpleGraph.encodeFinGraph ⟨n₁, G₁⟩ ++
          (⟨n₁, G₁, k₁, D₁⟩ : KDefDomVerifyInstance).defendersMask =
        SimpleGraph.encodeFinGraph ⟨n₂, G₂⟩ ++
          (⟨n₂, G₂, k₂, D₂⟩ : KDefDomVerifyInstance).defendersMask := by
    simpa only [filterMap_getLeft_encodeKDefDomVerify] using
      congrArg (List.filterMap Sum.getLeft?) h
  have hlen : n₁ * n₁ + n₁ = n₂ * n₂ + n₂ := by
    have hl := congrArg List.length hleft
    simpa only [List.length_append, SimpleGraph.length_encodeFinGraph,
      KDefDomVerifyInstance.length_defendersMask] using hl
  have hn : n₁ = n₂ := by
    have hs := congrArg Nat.sqrt hlen
    rwa [sqrt_sq_add_self, sqrt_sq_add_self] at hs
  subst hn hk
  have henc_len : (SimpleGraph.encodeFinGraph ⟨n₁, G₁⟩).length =
      (SimpleGraph.encodeFinGraph ⟨n₁, G₂⟩).length := by
    simp only [SimpleGraph.length_encodeFinGraph]
  obtain ⟨hG_enc, hmask⟩ := List.append_inj hleft henc_len
  have hG : G₁ = G₂ :=
    eq_of_heq (Sigma.ext_iff.mp (SimpleGraph.encodeFinGraph_injective hG_enc)).2
  subst hG
  have hD : D₁ = D₂ := by
    ext v
    have hget := congrArg (fun L : List Bool ↦ L[v.1]?) hmask
    simp only [KDefDomVerifyInstance.defendersMask_def, List.getElem?_eq_getElem,
      List.length_map, List.length_finRange, v.2, List.getElem_map,
      List.getElem_finRange, Fin.cast_mk, Fin.eta, Option.some.injEq, decide_eq_decide] at hget
    exact hget
  subst hD
  rfl

/-- Canonical decision language of $k$-defensive dominating set verification: instances
`(n, G, k, D)` where `D` is a `k`-defensive dominating set of `G`. -/
def kDefDomVerifyLanguage : Set KDefDomVerifyInstance :=
  {inst | inst.graph.IsKDefensiveDominatingSet inst.k (inst.defenders : Set (Fin inst.n))}

lemma kDefDomVerifyLanguage_def :
    kDefDomVerifyLanguage =
      {inst : KDefDomVerifyInstance |
        inst.graph.IsKDefensiveDominatingSet inst.k (inst.defenders : Set (Fin inst.n))} := rfl

@[simp, grind =]
lemma mem_kDefDomVerifyLanguage_iff {inst : KDefDomVerifyInstance} :
    inst ∈ kDefDomVerifyLanguage ↔
      inst.graph.IsKDefensiveDominatingSet inst.k (inst.defenders : Set (Fin inst.n)) := Iff.rfl

/-- Decidable membership instance for `kDefDomVerifyLanguage` via Hall/injective defense check. -/
noncomputable instance instDecidableMemKDefDomVerifyLanguage (inst : KDefDomVerifyInstance) :
    Decidable (inst ∈ kDefDomVerifyLanguage) := by
  classical
  exact SimpleGraph.decidableIsKDefensiveDominatingSetCoe inst.graph inst.k inst.defenders

/-- When `inst.k ≤ inst.n`, `inst ∈ kDefDomVerifyLanguage` if and only if every subset `S` of
size at most `inst.k` satisfies `|S| ≤ |N[S] ∩ D|`. -/
theorem mem_kDefDomVerifyLanguage_iff_hall {inst : KDefDomVerifyInstance} (hk : inst.k ≤ inst.n) :
    inst ∈ kDefDomVerifyLanguage ↔
      ∀ S : Finset (Fin inst.n), S.card ≤ inst.k →
        S.card ≤ (inst.graph.finsetClosedNeighborFinset S ∩ inst.defenders).card := by
  classical
  exact SimpleGraph.isKDefensiveDominatingSet_coe_iff_hall inst.graph
    (by simpa [Fintype.card_fin] using hk) inst.defenders

/-- Unconditional Hall violator characterization of non-membership in `kDefDomVerifyLanguage`. -/
theorem not_mem_kDefDomVerifyLanguage_iff_exists_hallViolator {inst : KDefDomVerifyInstance} :
    inst ∉ kDefDomVerifyLanguage ↔
      inst.k ≤ inst.n ∧ ∃ S : Finset (Fin inst.n), S.card ≤ inst.k ∧
        (inst.graph.finsetClosedNeighborFinset S ∩ inst.defenders).card < S.card := by
  classical
  by_cases hk : inst.k ≤ inst.n
  · rw [mem_kDefDomVerifyLanguage_iff_hall hk]
    push Not
    exact ⟨fun ⟨S, hSk, hlt⟩ ↦ ⟨hk, S, hSk, hlt⟩, fun ⟨_, S, hSk, hlt⟩ ↦ ⟨S, hSk, hlt⟩⟩
  · have hlt : Fintype.card (Fin inst.n) < inst.k := by
      rw [Fintype.card_fin]; omega
    have hmem : inst ∈ kDefDomVerifyLanguage :=
      SimpleGraph.isKDefensiveDominatingSet_of_card_lt (inst.defenders : Set (Fin inst.n)) hlt
    exact ⟨fun h ↦ (h hmem).elim, fun ⟨hk', _⟩ ↦ (hk hk').elim⟩

/-- $\mathrm{coNP}$-hardness on an encoding `ea : α → List αΓ`: every language `L' : Set α` in
`InCoNP ea` polynomial-time many-one reduces to `L`. -/
def IsCoNPHard {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ L' : Set α, InCoNP ea L' → PolyTimeManyOneReducible ea ea L' L

lemma isCoNPHard_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    IsCoNPHard ea L =
      (∀ L' : Set α, InCoNP ea L' → PolyTimeManyOneReducible ea ea L' L) := rfl

@[simp, grind =]
lemma isCoNPHard_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    IsCoNPHard ea L ↔ ∀ L' : Set α, InCoNP ea L' → PolyTimeManyOneReducible ea ea L' L := Iff.rfl

/-- $\mathrm{coNP}$-completeness on an encoding `ea : α → List αΓ`: membership in `InCoNP ea`
together with `IsCoNPHard ea`. -/
def IsCoNPComplete {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  InCoNP ea L ∧ IsCoNPHard ea L

lemma isCoNPComplete_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    IsCoNPComplete ea L = (InCoNP ea L ∧ IsCoNPHard ea L) := rfl

@[simp, grind =]
lemma isCoNPComplete_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    IsCoNPComplete ea L ↔ InCoNP ea L ∧ IsCoNPHard ea L := Iff.rfl

/-- Equivalence between `IsCoNPHard ea L` and `IsNPHard ea Lᶜ`. -/
theorem isCoNPHard_iff_isNPHard_compl {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    IsCoNPHard ea L ↔ IsNPHard ea Lᶜ := by
  rw [isCoNPHard_iff, isNPHard_iff]
  refine ⟨fun h L' hL' ↦ ?_, fun h L' hL' ↦ ?_⟩
  · have hco : InCoNP ea L'ᶜ := by rwa [inCoNP_iff_compl_inNP, compl_compl]
    rcases polyTimeManyOneReducible_iff.mp (h L'ᶜ hco) with ⟨f, hf, hred⟩
    exact polyTimeManyOneReducible_iff.mpr ⟨f, hf, fun x ↦ by
      have hx := hred x; simp only [Set.mem_compl_iff] at hx ⊢; tauto⟩
  · have hnp : InNP ea L'ᶜ := inCoNP_iff_compl_inNP.mp hL'
    rcases polyTimeManyOneReducible_iff.mp (h L'ᶜ hnp) with ⟨f, hf, hred⟩
    exact polyTimeManyOneReducible_iff.mpr ⟨f, hf, fun x ↦ by
      have hx := hred x; simp only [Set.mem_compl_iff] at hx; tauto⟩

/-- Concrete positive verification witness: `(cycleGraph 4, 3, {0, 1, 2})`. -/
def yesWitnessKDefDomVerify : KDefDomVerifyInstance :=
  ⟨4, SimpleGraph.cycleGraph 4, 3, {0, 1, 2}⟩

/-- Concrete negative verification witness: `(cycleGraph 4, 3, {0, 1})`. -/
def noWitnessKDefDomVerify : KDefDomVerifyInstance :=
  ⟨4, SimpleGraph.cycleGraph 4, 3, {0, 1}⟩

/-- `yesWitnessKDefDomVerify` belongs to `kDefDomVerifyLanguage`. -/
theorem yesWitnessKDefDomVerify_mem : yesWitnessKDefDomVerify ∈ kDefDomVerifyLanguage :=
  SimpleGraph.isKDefensiveDominatingSet_cycleGraph_four_three

/-- `noWitnessKDefDomVerify` does not belong to `kDefDomVerifyLanguage`. -/
theorem noWitnessKDefDomVerify_not_mem : noWitnessKDefDomVerify ∉ kDefDomVerifyLanguage :=
  SimpleGraph.not_isKDefensiveDominatingSet_cycleGraph_four_two

/-- Non-vacuity: `kDefDomVerifyLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_kDefDomVerifyLanguage :
    ∃ I₁ I₂ : KDefDomVerifyInstance,
      I₁ ∈ kDefDomVerifyLanguage ∧ I₂ ∉ kDefDomVerifyLanguage :=
  ⟨yesWitnessKDefDomVerify, noWitnessKDefDomVerify,
    yesWitnessKDefDomVerify_mem, noWitnessKDefDomVerify_not_mem⟩

end VerificationProblem

/-! ### 3. Local `ArrayMachine` Combinators and $\mathrm{coNP}$ Membership -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

section EncodingHelpers

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma encodeFinGraph_eq_range (n : ℕ) (G : SimpleGraph (Fin n)) (adj : ℕ → ℕ → Bool)
    (hadj : ∀ u v : Fin n, adj u.1 v.1 = let _ := Classical.decRel G.Adj; decide (G.Adj u v)) :
    SimpleGraph.encodeFinGraph ⟨n, G⟩ =
      (List.range n).flatMap fun u ↦ (List.range n).map fun v ↦ adj u v := by
  classical
  have hr : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [SimpleGraph.encodeFinGraph_def, hr, List.flatMap_map]
  refine List.flatMap_congr fun u _ ↦ ?_
  rw [List.map_map]
  exact List.map_congr_left fun v _ ↦ by simpa [Function.comp_def] using (hadj u v).symm

private lemma count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext x; simp
  rw [← hlen]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun u _ ↦ by simp [u.2]

end EncodingHelpers

section CoNPMembership

private noncomputable def verifyLeftBits (inst : KDefDomVerifyInstance) : List Bool :=
  SimpleGraph.encodeFinGraph ⟨inst.n, inst.graph⟩ ++ inst.defendersMask

private lemma verifyLeftBits_getD_adj (inst : KDefDomVerifyInstance) {u v : ℕ}
    (hu : u < inst.n) (hv : v < inst.n) :
    (verifyLeftBits inst).getD (u * inst.n + v) false =
      let _ := Classical.decRel inst.graph.Adj
      decide (inst.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩) := by
  have hlt : u * inst.n + v < (SimpleGraph.encodeFinGraph ⟨inst.n, inst.graph⟩).length := by
    rw [SimpleGraph.length_encodeFinGraph]; nlinarith
  rw [verifyLeftBits, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
    ← List.getD_eq_getElem?_getD]
  exact encodeFinGraph_getD_entry ⟨inst.n, inst.graph⟩ ⟨u, hu⟩ ⟨v, hv⟩

private lemma verifyLeftBits_getD_def (inst : KDefDomVerifyInstance) {d : ℕ} (hd : d < inst.n) :
    (verifyLeftBits inst).getD (inst.n * inst.n + d) false =
      decide ((⟨d, hd⟩ : Fin inst.n) ∈ inst.defenders) := by
  have hlen : (SimpleGraph.encodeFinGraph ⟨inst.n, inst.graph⟩).length = inst.n * inst.n :=
    SimpleGraph.length_encodeFinGraph _
  rw [verifyLeftBits, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
    Nat.add_sub_cancel_left, KDefDomVerifyInstance.defendersMask_def, List.getElem?_map,
    List.getElem?_eq_getElem (by simp [hd])]
  simp

private lemma card_mask_and_closedNeighbor_eq (inst : KDefDomVerifyInstance)
    (S : Finset (Fin inst.n)) (w : List Bool)
    (hw : ∀ u (hu : u < inst.n), w.getD u false = decide (⟨u, hu⟩ ∈ S)) :
    ((List.range inst.n).filter fun u ↦ w.getD u false).length = S.card ∧
      ((List.range inst.n).filter fun d ↦
        (verifyLeftBits inst).getD (inst.n * inst.n + d) false &&
          (w.getD d false || (List.range inst.n).any fun u ↦
            w.getD u false && (verifyLeftBits inst).getD (u * inst.n + d) false)).length =
        (inst.graph.finsetClosedNeighborFinset S ∩ inst.defenders).card := by
  classical
  have hS : ((List.range inst.n).filter fun u ↦ w.getD u false).length = S.card := by
    have hflt : (List.range inst.n).filter (fun u ↦ w.getD u false) =
        (List.range inst.n).filter
          (fun u ↦ if h : u < inst.n then decide (⟨u, h⟩ ∈ S) else false) := by
      refine List.filter_congr fun u hu ↦ ?_
      have hlt : u < inst.n := List.mem_range.mp hu
      rw [dite_eq_left_of_eq_true (eq_true hlt)]; exact hw u hlt
    rw [hflt, count_range_finset_filter inst.n (fun u ↦ decide (u ∈ S))]
    congr 1; ext u; simp
  refine ⟨hS, ?_⟩
  let pred : Fin inst.n → Bool := fun d ↦
    decide (d ∈ inst.graph.finsetClosedNeighborFinset S ∩ inst.defenders)
  have hflt :
      ((List.range inst.n).filter fun d ↦
        (verifyLeftBits inst).getD (inst.n * inst.n + d) false &&
          (w.getD d false || (List.range inst.n).any fun u ↦
            w.getD u false && (verifyLeftBits inst).getD (u * inst.n + d) false)) =
        (List.range inst.n).filter
          (fun d ↦ if h : d < inst.n then pred ⟨d, h⟩ else false) := by
    refine List.filter_congr fun d hd ↦ ?_
    have hdn : d < inst.n := List.mem_range.mp hd
    rw [dite_eq_left_of_eq_true (eq_true hdn), verifyLeftBits_getD_def inst hdn, hw d hdn]
    have hany :
        ((List.range inst.n).any fun u ↦
          w.getD u false && (verifyLeftBits inst).getD (u * inst.n + d) false) =
          decide (∃ u ∈ S, inst.graph.Adj u ⟨d, hdn⟩) := by
      rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨u, hu_rng, hu_and⟩
        have hun : u < inst.n := List.mem_range.mp hu_rng
        rw [Bool.and_eq_true, hw u hun, verifyLeftBits_getD_adj inst hun hdn,
          decide_eq_true_eq, decide_eq_true_eq] at hu_and
        exact ⟨⟨u, hun⟩, hu_and.1, hu_and.2⟩
      · rintro ⟨u, huS, hadj⟩
        refine ⟨u.1, List.mem_range.mpr u.2, ?_⟩
        rw [Bool.and_eq_true, hw u.1 u.2, verifyLeftBits_getD_adj inst u.2 hdn,
          decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨huS, hadj⟩
    rw [hany]
    dsimp only [pred]
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      decide_eq_true_eq, decide_eq_true_eq, Finset.mem_inter,
      SimpleGraph.mem_finsetClosedNeighborFinset, and_comm]
  rw [hflt, count_range_finset_filter inst.n pred]
  congr 1; ext d; simp [pred]

private lemma computableInPolyTime_verifyLeftBits :
    ComputableInPolyTime encodeKDefDomVerify (id : List Bool → List Bool) verifyLeftBits :=
  (computableInPolyTime_filterMap Sum.getLeft?).reencode fun inst ↦
    (filterMap_getLeft_encodeKDefDomVerify inst).symm

private lemma computableInPolyTime_verifyK :
    ComputableInPolyTime encodeKDefDomVerify unaryUnit (fun inst ↦ inst.k) :=
  (computableInPolyTime_filterMap Sum.getRight?).reencode fun inst ↦
    (filterMap_getRight_encodeKDefDomVerify inst).symm

private lemma computableInPolyTime_verifyN :
    ComputableInPolyTime encodeKDefDomVerify unaryUnit (fun inst ↦ inst.n) :=
  ((computableInPolyTime_verifyLeftBits.comp (computableInPolyTime_length id)).comp
    computableInPolyTime_isqrt_unary).of_eq fun inst ↦ by
    dsimp only [Function.comp_apply, verifyLeftBits, id_eq]
    rw [List.length_append, SimpleGraph.length_encodeFinGraph,
      KDefDomVerifyInstance.length_defendersMask, sqrt_sq_add_self]

/-- `kDefDomVerifyLanguage` belongs to `InCoNP encodeKDefDomVerify`. -/
theorem kDefDomVerifyLanguage_inCoNP :
    InCoNP encodeKDefDomVerify kDefDomVerifyLanguage := by
  classical
  rw [inCoNP_iff_compl_inNP]
  let enc := encodeProdList encodeKDefDomVerify (id : List Bool → List Bool)
  let encU := encodeProdList enc unaryUnit
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : KDefDomVerifyInstance × List Bool ↦ verifyLeftBits p.1) :=
    pfst.comp computableInPolyTime_verifyLeftBits
  have hn : ComputableInPolyTime enc unaryUnit
      (fun p : KDefDomVerifyInstance × List Bool ↦ p.1.n) :=
    pfst.comp computableInPolyTime_verifyN
  have hk : ComputableInPolyTime enc unaryUnit
      (fun p : KDefDomVerifyInstance × List Bool ↦ p.1.k) :=
    pfst.comp computableInPolyTime_verifyK
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : KDefDomVerifyInstance × List Bool ↦ p.2) := psnd
  have hcardS := hn.count_lt (pgetD (pfst.comp hw) psnd)
  have hbitsU : ComputableInPolyTime encU (id : List Bool → List Bool)
      (fun q : (KDefDomVerifyInstance × List Bool) × ℕ ↦ verifyLeftBits q.1.1) := pfst.comp hbits
  have hnU : ComputableInPolyTime encU unaryUnit
      (fun q : (KDefDomVerifyInstance × List Bool) × ℕ ↦ q.1.1.n) := pfst.comp hn
  have hwU : ComputableInPolyTime encU (id : List Bool → List Bool)
      (fun q : (KDefDomVerifyInstance × List Bool) × ℕ ↦ q.1.2) := pfst.comp hw
  have hdU : ComputableInPolyTime encU unaryUnit
      (fun q : (KDefDomVerifyInstance × List Bool) × ℕ ↦ q.2) := psnd
  have hadjUV := pgetD (pfst.comp hbitsU) (padd (pmul psnd (pfst.comp hnU)) (pfst.comp hdU))
  have hinNS := (pgetD hwU hdU).or (hnU.exists_lt ((pgetD (pfst.comp hwU) psnd).and hadjUV))
  have hinD := pgetD hbitsU (padd (pmul hnU hnU) hdU)
  have hcardNSD := hn.count_lt (hinD.and hinNS)
  have hV := ((ple hk hn).and (ple hcardS hk)).and (plt hcardNSD hcardS)
  refine inNP_iff.mpr ⟨Polynomial.X, _, hV, fun inst ↦ ?_⟩
  simp only [Set.mem_compl_iff, not_mem_kDefDomVerifyLanguage_iff_exists_hallViolator,
    Polynomial.eval_X, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hk_le, S, hSk, hlt⟩
    let w : List Bool := (List.finRange inst.n).map fun u ↦ decide (u ∈ S)
    have hw_len : w.length ≤ (encodeKDefDomVerify inst).length := by
      rw [length_encodeKDefDomVerify]
      have hwl : w.length = inst.n := by simp [w]
      have hsq : inst.n ≤ inst.n * inst.n := Nat.le_mul_self inst.n
      omega
    have hw_eq : ∀ u (hu : u < inst.n), w.getD u false = decide (⟨u, hu⟩ ∈ S) := by
      intro u hu; simp [w, List.getD_eq_getElem?_getD, hu]
    obtain ⟨hS_eq, hNSD_eq⟩ := card_mask_and_closedNeighbor_eq inst S w hw_eq
    exact ⟨w, hw_len, ⟨hk_le, hS_eq.symm ▸ hSk⟩, hNSD_eq.symm ▸ hS_eq.symm ▸ hlt⟩
  · rintro ⟨w, _, ⟨hk_le, hSk⟩, hlt⟩
    let S : Finset (Fin inst.n) :=
      Finset.univ.filter fun u : Fin inst.n ↦ w.getD u.1 false = true
    have hw_eq : ∀ u (hu : u < inst.n), w.getD u false = decide (⟨u, hu⟩ ∈ S) := by
      intro u hu; simp [S]
    obtain ⟨hS_eq, hNSD_eq⟩ := card_mask_and_closedNeighbor_eq inst S w hw_eq
    exact ⟨hk_le, S, hS_eq ▸ hSk, hNSD_eq ▸ hS_eq ▸ hlt⟩

end CoNPMembership

/-! ### 4. Karp Reduction from Independent Set to Complement of $k$-DefDom Verification -/

section KarpReduction

/-- Padded vertex count `n + 4` used in the Independent Set reduction. -/
def padN (I : IndependentSetInstance) : ℕ := I.1.1 + 4

/-- Padded target size `t + 4` used in the Independent Set reduction. -/
def padT (I : IndependentSetInstance) : ℕ := I.2 + 4

/-- Target simultaneous attack bound `k = (t + 4)(t + 3)/2` of the reduced instance. -/
def redK (I : IndependentSetInstance) : ℕ := padT I * (padT I - 1) / 2

/-- Buffer vertex count `B = k - (t + 4) - 1` of the reduced instance. -/
def redB (I : IndependentSetInstance) : ℕ := redK I - padT I - 1

/-- Total vertex count `N = n'^2 + n' + B + k` of the reduced verification instance. -/
def redTotalVerts (I : IndependentSetInstance) : ℕ :=
  padN I * padN I + padN I + redB I + redK I

private lemma two_mul_redK (I : IndependentSetInstance) :
    2 * redK I = padT I * (padT I - 1) := by
  dsimp only [redK]
  have hmul : 2 ∣ padT I * (padT I - 1) := by
    rcases Nat.even_or_odd (padT I) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m * (padT I - 1), by rw [hm]; ring⟩
    · refine ⟨padT I * m, ?_⟩
      have hsub : padT I - 1 = 2 * m := by omega
      rw [hsub]; ring
  exact Nat.mul_div_cancel' hmul

private lemma four_le_padT (I : IndependentSetInstance) : 4 ≤ padT I := by
  dsimp only [padT]; omega

private lemma padT_add_two_le_redK (I : IndependentSetInstance) : padT I + 2 ≤ redK I := by
  have h4 := four_le_padT I
  have h2k := two_mul_redK I
  have hdiff : padT I = (padT I - 4) + 4 := by omega
  have hsub : padT I - 1 = (padT I - 4) + 3 := by omega
  have hmul : 2 * (padT I + 2) ≤ padT I * (padT I - 1) := by
    rw [hsub, hdiff]; nlinarith
  omega

private lemma one_le_redB (I : IndependentSetInstance) : 1 ≤ redB I := by
  have hle := padT_add_two_le_redK I; dsimp only [redB]; omega

private lemma padT_add_redB_add_one (I : IndependentSetInstance) :
    padT I + redB I + 1 = redK I := by
  have hle := padT_add_two_le_redK I; dsimp only [redB]; omega

private lemma redK_le_redTotalVerts (I : IndependentSetInstance) :
    redK I ≤ redTotalVerts I := by
  dsimp only [redTotalVerts]; omega

/-- Adjacency predicate lifted to `ℕ` on the original graph `I.1` inside `I.1 ⊕ ⊥₄`. -/
def adjPadded (I : IndependentSetInstance) (u v : ℕ) : Prop :=
  ∃ (hu : u < I.1.1) (hv : v < I.1.1), I.1.2.Adj ⟨u, hu⟩ ⟨v, hv⟩

private lemma adjPadded_symm (I : IndependentSetInstance) {u v : ℕ} :
    adjPadded I u v ↔ adjPadded I v u :=
  ⟨fun ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩, fun ⟨hv, hu, h⟩ ↦ ⟨hu, hv, h.symm⟩⟩

/-- Predicate identifying index `idx = u * n' + v < n'^2` as an ordered non-edge pair
`u < v` in the padded graph `I.1 ⊕ ⊥₄`. -/
def goodPair (I : IndependentSetInstance) (idx : ℕ) : Prop :=
  let n' := padN I
  idx < n' * n' ∧ idx / n' < idx % n' ∧ ¬ adjPadded I (idx / n') (idx % n')

/-- Directed edge relation defining the adjacency of the reduced graph. -/
def redDirEdge (I : IndependentSetInstance) (x y : ℕ) : Prop :=
  let n' := padN I
  let n2 := n' * n'
  let d0End := n2 + n' + redB I
  let N := d0End + redK I
  (goodPair I x ∧
    (y = n2 + x / n' ∨ y = n2 + x % n' ∨ (n2 + n' ≤ y ∧ y < d0End))) ∨
  (((x < n2 ∧ ¬ goodPair I x) ∨ (n2 ≤ x ∧ x < d0End)) ∧ d0End ≤ y ∧ y < N)

/-- Directed edges of the reduction graph strictly increase vertex index:
`redDirEdge I x y → x < y`. -/
lemma redDirEdge_lt {I : IndependentSetInstance} {x y : ℕ} (h : redDirEdge I x y) :
    x < y := by
  dsimp only [redDirEdge] at h
  rcases h with ⟨hx, hy | hy | hy⟩ | ⟨hx, hy, _⟩
  · subst hy; exact lt_of_lt_of_le hx.1 (Nat.le_add_right _ _)
  · subst hy; exact lt_of_lt_of_le hx.1 (Nat.le_add_right _ _)
  · exact lt_of_lt_of_le hx.1 (by omega)
  · rcases hx with ⟨hx, _⟩ | ⟨_, hx⟩ <;> omega

private lemma redDirEdge_good_right {I : IndependentSetInstance} {x y : ℕ}
    (hx : goodPair I x) (hy : padN I * padN I ≤ y) (hxy : redDirEdge I x y ∨ redDirEdge I y x) :
    y = padN I * padN I + x / padN I ∨ y = padN I * padN I + x % padN I ∨
      (padN I * padN I + padN I ≤ y ∧ y < padN I * padN I + padN I + redB I) := by
  rcases hxy with h | h
  · rcases h with ⟨_, hmem⟩ | ⟨hx_bad, _⟩
    · exact hmem
    · rcases hx_bad with ⟨_, hng⟩ | ⟨hge, _⟩
      · exact (hng hx).elim
      · exact (Nat.lt_le_asymm hx.1 hge).elim
  · exact (Nat.lt_asymm (hx.1.trans_le hy) (redDirEdge_lt h)).elim

private lemma redDirEdge_good_left {I : IndependentSetInstance} {x y : ℕ}
    (hx : goodPair I x)
    (hy : y = padN I * padN I + x / padN I ∨ y = padN I * padN I + x % padN I ∨
      (padN I * padN I + padN I ≤ y ∧ y < padN I * padN I + padN I + redB I)) :
    redDirEdge I x y :=
  Or.inl ⟨hx, hy⟩

/-- Simple graph on `Fin (redTotalVerts I)` constructed by the co-NP-hardness reduction. -/
def redGraph (I : IndependentSetInstance) : SimpleGraph (Fin (redTotalVerts I)) where
  Adj u v := redDirEdge I u.1 v.1 ∨ redDirEdge I v.1 u.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun hu ↦ Nat.lt_irrefl _ (redDirEdge_lt hu))
    (fun hu ↦ Nat.lt_irrefl _ (redDirEdge_lt hu))⟩

private lemma redGraph_adj_iff (I : IndependentSetInstance) (u v : Fin (redTotalVerts I)) :
    (redGraph I).Adj u v ↔ redDirEdge I u.1 v.1 ∨ redDirEdge I v.1 u.1 := Iff.rfl

/-- Polynomial-time Karp reduction mapping an Independent Set instance `(⟨n, G⟩, t)` to a
`KDefDomVerifyInstance` `(N, H, k, D)` such that `(⟨n, G⟩, t) ∈ independentSetLanguage` if and
only if `(N, H, k, D) ∉ kDefDomVerifyLanguage`. -/
def independentSetToKDefDomVerify (I : IndependentSetInstance) : KDefDomVerifyInstance where
  n := redTotalVerts I
  graph := redGraph I
  k := redK I
  defenders := Finset.univ.filter fun u : Fin (redTotalVerts I) ↦ padN I * padN I ≤ u.1

lemma independentSetToKDefDomVerify_n (I : IndependentSetInstance) :
    (independentSetToKDefDomVerify I).n = redTotalVerts I := rfl

lemma independentSetToKDefDomVerify_k (I : IndependentSetInstance) :
    (independentSetToKDefDomVerify I).k = redK I := rfl

@[simp, grind =]
lemma mem_defenders_independentSetToKDefDomVerify {I : IndependentSetInstance}
    {u : Fin (redTotalVerts I)} :
    u ∈ (independentSetToKDefDomVerify I).defenders ↔ padN I * padN I ≤ u.1 := by
  change u ∈ Finset.univ.filter (fun v : Fin (redTotalVerts I) ↦ padN I * padN I ≤ v.1) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma div_mul_add_lt {a b m : ℕ} (hb : b < m) : (a * m + b) / m = a := by
  have hm : 0 < m := Nat.zero_lt_of_lt hb
  rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, Nat.add_zero]

private lemma mod_mul_add_lt {a b m : ℕ} (hb : b < m) : (a * m + b) % m = b := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private def redW (I : IndependentSetInstance) : Finset (Fin (redTotalVerts I)) :=
  Finset.univ.filter fun w : Fin (redTotalVerts I) ↦
    padN I * padN I + padN I ≤ w.1 ∧ w.1 < padN I * padN I + padN I + redB I

private lemma card_redW (I : IndependentSetInstance) : (redW I).card = redB I := by
  rw [← Finset.card_range (redB I)]
  refine Finset.card_bij
    (fun (w : Fin (redTotalVerts I)) _ ↦ w.1 - (padN I * padN I + padN I)) ?_ ?_ ?_
  · intro w hw; obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hw).2; rw [Finset.mem_range]; omega
  · intro w₁ hw₁ w₂ hw₂ h
    have h1 := (Finset.mem_filter.mp hw₁).2.1; have h2 := (Finset.mem_filter.mp hw₂).2.1
    exact Fin.ext (by omega)
  · intro j hj; rw [Finset.mem_range] at hj
    refine ⟨⟨padN I * padN I + padN I + j, by dsimp only [redTotalVerts]; omega⟩, ?_, ?_⟩
    · simp [redW, hj]
    · dsimp only; omega

private def redVU (I : IndependentSetInstance) (U : Finset (Fin (padN I))) :
    Finset (Fin (redTotalVerts I)) :=
  U.image fun u ↦ ⟨padN I * padN I + u.1, by have hu := u.2; dsimp only [redTotalVerts]; omega⟩

private lemma card_redVU (I : IndependentSetInstance) (U : Finset (Fin (padN I))) :
    (redVU I U).card = U.card :=
  Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (add_left_cancel (congrArg Fin.val h))

private lemma disjoint_redVU_redW (I : IndependentSetInstance) (U : Finset (Fin (padN I))) :
    Disjoint (redVU I U) (redW I) := by
  rw [Finset.disjoint_left]; intro y hyV hyW
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hyV
  have hle := (Finset.mem_filter.mp hyW).2.1; dsimp only at hle; omega

private lemma card_upper_triangle_pairs {α : Type*} [LinearOrder α] (U : Finset α) :
    2 * ((U ×ˢ U).filter fun p : α × α ↦ p.1 < p.2).card + U.card = U.card * U.card := by
  classical
  let P1 := (U ×ˢ U).filter fun p : α × α ↦ p.1 < p.2
  let P2 := (U ×ˢ U).filter fun p : α × α ↦ p.2 < p.1
  let P0 := (U ×ˢ U).filter fun p : α × α ↦ p.1 = p.2
  have hpart : U ×ˢ U = P1 ∪ (P2 ∪ P0) := by
    ext ⟨a, b⟩
    simp only [P1, P2, P0, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    refine ⟨fun ⟨ha, hb⟩ ↦ ?_, fun h ↦ h.elim And.left (fun h ↦ h.elim And.left And.left)⟩
    rcases lt_trichotomy a b with h1 | h2 | h3
    · exact Or.inl ⟨⟨ha, hb⟩, h1⟩
    · exact Or.inr (Or.inr ⟨⟨ha, hb⟩, h2⟩)
    · exact Or.inr (Or.inl ⟨⟨ha, hb⟩, h3⟩)
  have hd120 : Disjoint P1 (P2 ∪ P0) := by
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h20
    have hlt := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h20 with h2 | h0
    · exact lt_asymm hlt (Finset.mem_filter.mp h2).2
    · exact hlt.ne (Finset.mem_filter.mp h0).2
  have hd20 : Disjoint P2 P0 := by
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h2 h0
    exact (Finset.mem_filter.mp h2).2.ne' (Finset.mem_filter.mp h0).2
  have hc12 : P1.card = P2.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        simp only [P1, P2, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ ⟨(p.2, p.1), by
        simp only [P1, P2, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, Prod.ext rfl rfl⟩)
  have hc0 : P0.card = U.card := by
    refine Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        simp only [P0, Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext h ((hp₁.2.symm.trans h).trans hp₂.2))
      (fun u hu ↦ ⟨(u, u), by simp [P0, hu], rfl⟩)
  have hsum : U.card * U.card = P1.card + (P1.card + U.card) := by
    rw [← Finset.card_product, hpart, Finset.card_union_of_disjoint hd120,
      Finset.card_union_of_disjoint hd20, hc12, hc0]
  change 2 * P1.card + U.card = U.card * U.card; omega

private lemma independentSetToKDefDomVerify_forward {I : IndependentSetInstance}
    (hI : I ∈ independentSetLanguage) :
    independentSetToKDefDomVerify I ∉ kDefDomVerifyLanguage := by
  classical
  rw [mem_independentSetLanguage_iff_exists_isIndepSet_le] at hI
  obtain ⟨U₀, hU₀_indep, hU₀_le⟩ := hI
  obtain ⟨U₀', hU₀'_sub, hU₀'_card⟩ := Finset.exists_subset_card_eq hU₀_le
  have hU₀'_indep : I.1.2.IsIndepSet (U₀' : Set (Fin I.1.1)) :=
    hU₀_indep.mono (Finset.coe_subset.mpr hU₀'_sub)
  let n' := padN I
  let injFn : Fin I.1.1 → Fin n' := fun u ↦ ⟨u.1, by dsimp only [n', padN]; omega⟩
  let injOrig : Fin I.1.1 ↪ Fin n' :=
    ⟨injFn, fun _ _ h ↦ Fin.ext (by simpa [injFn] using congrArg Fin.val h)⟩
  let padFin : Finset (Fin n') :=
    {⟨I.1.1, by dsimp only [n', padN]; omega⟩,
     ⟨I.1.1 + 1, by dsimp only [n', padN]; omega⟩,
     ⟨I.1.1 + 2, by dsimp only [n', padN]; omega⟩,
     ⟨I.1.1 + 3, by dsimp only [n', padN]; omega⟩}
  have hpad_card : padFin.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp [Fin.ext_iff]
  let U : Finset (Fin n') := U₀'.map injOrig ∪ padFin
  have hdisj : Disjoint (U₀'.map injOrig) padFin := by
    rw [Finset.disjoint_left]; intro x hx hxpad
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    have hu := u.2
    simp only [padFin, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hxpad
    change u.1 = I.1.1 ∨ u.1 = I.1.1 + 1 ∨ u.1 = I.1.1 + 2 ∨ u.1 = I.1.1 + 3 at hxpad
    omega
  have hU_card : U.card = padT I := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hU₀'_card, hpad_card]; rfl
  have hU_indep : ∀ u ∈ U, ∀ v ∈ U, ¬ adjPadded I u.1 v.1 := by
    rintro u hu v hv ⟨hun, hvn, hadj⟩
    have memU0 : ∀ x ∈ U, ∀ (hx : x.1 < I.1.1), (⟨x.1, hx⟩ : Fin I.1.1) ∈ U₀' := by
      intro x hx hxn
      rcases Finset.mem_union.mp hx with hx0 | hxp
      · obtain ⟨a, ha, ha_eq⟩ := Finset.mem_map.mp hx0
        have ha' := congrArg Fin.val ha_eq
        change a.1 = x.1 at ha'
        exact (Fin.ext ha' : a = ⟨x.1, hxn⟩) ▸ ha
      · simp only [padFin, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hxp; omega
    exact hU₀'_indep (memU0 u hu hun) (memU0 v hv hvn) hadj.ne hadj
  let P := (U ×ˢ U).filter fun p : Fin n' × Fin n' ↦ p.1 < p.2
  have hP_card : P.card = redK I := by
    have htri := card_upper_triangle_pairs U
    change 2 * P.card + U.card = U.card * U.card at htri
    rw [hU_card] at htri
    have h2k := two_mul_redK I
    have hpad1 : padT I * (padT I - 1) + padT I = padT I * padT I := by
      have hp := four_le_padT I
      calc padT I * (padT I - 1) + padT I = padT I * ((padT I - 1) + 1) := by ring
        _ = padT I * padT I := by rw [Nat.sub_add_cancel (by omega)]
    rw [← hpad1, ← h2k] at htri; omega
  let toVert : Fin n' × Fin n' → Fin (redTotalVerts I) := fun p ↦
    ⟨p.1.1 * n' + p.2.1, by
      have hp1 := p.1.2; have hp2 := p.2.2
      have hlt : p.1.1 * n' + p.2.1 < n' * n' := by nlinarith
      change p.1.1 * n' + p.2.1 < n' * n' + n' + redB I + redK I; omega⟩
  have htoVert_inj : Function.Injective toVert := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    have hval : a₁.1 * n' + b₁.1 = a₂.1 * n' + b₂.1 := congrArg Fin.val heq
    have ha : a₁.1 = a₂.1 := by
      rw [← div_mul_add_lt (a := a₁.1) b₁.2, ← div_mul_add_lt (a := a₂.1) b₂.2, hval]
    have hb : b₁.1 = b₂.1 := by
      rw [← mod_mul_add_lt (a := a₁.1) b₁.2, ← mod_mul_add_lt (a := a₂.1) b₂.2, hval]
    exact Prod.ext (Fin.ext ha) (Fin.ext hb)
  let S : Finset (Fin (redTotalVerts I)) := P.image toVert
  have hS_card : S.card = redK I := by rw [Finset.card_image_of_injective _ htoVert_inj, hP_card]
  have hS_good : ∀ x ∈ S, goodPair I x.1 := by
    intro x hx
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨huv, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    dsimp only [goodPair, toVert]
    rw [div_mul_add_lt v.2, mod_mul_add_lt v.2]
    exact ⟨by change u.1 * n' + v.1 < n' * n'; nlinarith [u.2, v.2], hlt, hU_indep u hu v hv⟩
  have hsub : (redGraph I).finsetClosedNeighborFinset S ∩
      (Finset.univ.filter fun u : Fin (redTotalVerts I) ↦ padN I * padN I ≤ u.1) ⊆
      redVU I U ∪ redW I := by
    intro d hd
    rw [Finset.mem_inter, SimpleGraph.mem_finsetClosedNeighborFinset, Finset.mem_filter] at hd
    rcases hd with ⟨hdS | ⟨x, hxS, hadj⟩, _, hd_ge⟩
    · exact False.elim (Nat.not_lt_of_ge hd_ge (hS_good d hdS).1)
    · have hadj' : redDirEdge I x.1 d.1 ∨ redDirEdge I d.1 x.1 := (redGraph_adj_iff I x d).mp hadj
      rcases redDirEdge_good_right (hS_good x hxS) hd_ge hadj' with hdiv | hmod | hw_rng
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
        obtain ⟨⟨u, v⟩, hp, hxu⟩ := Finset.mem_image.mp hxS
        have hmem := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hxdiv : x.1 / n' = u.1 := by rw [← hxu]; exact div_mul_add_lt v.2
        exact ⟨u, hmem, Fin.ext (by dsimp only; rw [hdiv, hxdiv])⟩
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
        obtain ⟨⟨u, v⟩, hp, hxv⟩ := Finset.mem_image.mp hxS
        have hmem := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        have hxmod : x.1 % n' = v.1 := by rw [← hxv]; exact mod_mul_add_lt v.2
        exact ⟨v, hmem, Fin.ext (by dsimp only; rw [hmod, hxmod])⟩
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_rng⟩)
  have hlt : ((redGraph I).finsetClosedNeighborFinset S ∩
      (Finset.univ.filter fun u : Fin (redTotalVerts I) ↦ padN I * padN I ≤ u.1)).card <
      S.card := by
    have h1 := (Finset.card_le_card hsub).trans_eq
      (Finset.card_union_of_disjoint (disjoint_redVU_redW I U))
    rw [card_redVU, hU_card, card_redW] at h1
    have hsum := padT_add_redB_add_one I
    rw [hS_card]; omega
  rw [not_mem_kDefDomVerifyLanguage_iff_exists_hallViolator]
  exact ⟨redK_le_redTotalVerts I, S, hS_card.le, hlt⟩

private lemma padT_sq_gap_contra {t' m : ℕ} (ht' : 4 ≤ t') (hm : m < t')
    (hineq : 2 * m + t' * (t' - 1) ≤ m * (m - 1) + 2 * t') : False := by
  by_cases hm0 : m = 0
  · subst hm0
    have h3 : t' * 3 ≤ t' * (t' - 1) := Nat.mul_le_mul_left t' (by omega)
    simp only [mul_zero, zero_add, Nat.zero_sub] at hineq; omega
  · let m1 := m - 1; let d := t' - m
    have hm_eq : m = m1 + 1 := by omega
    have ht'_eq : t' = m1 + 1 + d := by omega
    have hsub_t : t' - 1 = m1 + d := by omega
    rw [hsub_t] at hineq; rw [hm_eq, ht'_eq] at hineq
    simp only [Nat.add_sub_cancel] at hineq
    have hd : 1 ≤ d := by omega
    have hsum : 4 ≤ 2 * m1 + d + 1 := by omega
    nlinarith

private lemma backward_good_subset {I : IndependentSetInstance}
    {S : Finset (Fin (redTotalVerts I))} (hSk : S.card ≤ redK I)
    (hlt : ((redGraph I).finsetClosedNeighborFinset S ∩
      (Finset.univ.filter fun u : Fin (redTotalVerts I) ↦ padN I * padN I ≤ u.1)).card < S.card) :
    ∃ S_I : Finset (Fin (redTotalVerts I)), S_I.Nonempty ∧ S_I.card ≤ redK I ∧
      (∀ y ∈ S_I, goodPair I y.1) ∧
      ((redGraph I).finsetClosedNeighborFinset S_I ∩
        (Finset.univ.filter fun d : Fin (redTotalVerts I) ↦
          padN I * padN I ≤ d.1 ∧
          d.1 < padN I * padN I + padN I + redB I)).card < S_I.card := by
  classical
  let d0End := padN I * padN I + padN I + redB I
  let C : Finset (Fin (redTotalVerts I)) := Finset.univ.filter fun c ↦ d0End ≤ c.1
  have hC_card : C.card = redK I := by
    rw [← Finset.card_range (redK I)]
    refine Finset.card_bij (fun (c : Fin (redTotalVerts I)) _ ↦ c.1 - d0End) ?_ ?_ ?_
    · intro c hc; have := (Finset.mem_filter.mp hc).2; rw [Finset.mem_range]
      have hlt_c := c.2; dsimp only [redTotalVerts, d0End] at hlt_c ⊢; omega
    · intro c₁ hc₁ c₂ hc₂ h
      have h1 := (Finset.mem_filter.mp hc₁).2; have h2 := (Finset.mem_filter.mp hc₂).2
      exact Fin.ext (by omega)
    · intro j hj; rw [Finset.mem_range] at hj
      refine ⟨⟨d0End + j, by dsimp only [redTotalVerts, d0End]; omega⟩, ?_, ?_⟩
      · simp [C]
      · dsimp only; omega
  have hS_no_bad : ∀ y ∈ S, (y.1 < padN I * padN I ∧ goodPair I y.1) ∨ d0End ≤ y.1 := by
    intro y hyS; by_contra hbad
    have hy_lt : y.1 < d0End := by omega
    have hy_ng : ¬ goodPair I y.1 := fun hg ↦ hbad (Or.inl ⟨hg.1, hg⟩)
    have hC_sub : C ⊆ (redGraph I).finsetClosedNeighborFinset S ∩
        (Finset.univ.filter fun u : Fin (redTotalVerts I) ↦ padN I * padN I ≤ u.1) := by
      intro c hc; have hc_ge : d0End ≤ c.1 := (Finset.mem_filter.mp hc).2
      refine Finset.mem_inter.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp only [d0End] at hc_ge; omega⟩⟩
      rw [SimpleGraph.mem_finsetClosedNeighborFinset]
      refine Or.inr ⟨y, hyS, (redGraph_adj_iff I y c).mpr (Or.inl (Or.inr ⟨?_, hc_ge, c.2⟩))⟩
      by_cases hyn2 : y.1 < padN I * padN I
      · exact Or.inl ⟨hyn2, hy_ng⟩
      · exact Or.inr ⟨by omega, hy_lt⟩
    have hle := Finset.card_le_card hC_sub; rw [hC_card] at hle
    exact absurd hlt (not_lt_of_ge (hSk.trans hle))
  let S_I := S.filter fun y : Fin (redTotalVerts I) ↦ y.1 < padN I * padN I
  let S_C := S.filter fun y : Fin (redTotalVerts I) ↦ d0End ≤ y.1
  have hS_part : S = S_I ∪ S_C := by
    ext y; simp only [S_I, S_C, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hy ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases hS_no_bad y hy with ⟨h1, _⟩ | h2
    · exact Or.inl ⟨hy, h1⟩
    · exact Or.inr ⟨hy, h2⟩
  have hdisj_IC : Disjoint S_I S_C := by
    rw [Finset.disjoint_left]; intro y h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
    dsimp only [d0End] at *; omega
  have hS_card : S.card = S_I.card + S_C.card := by
    rw [hS_part, Finset.card_union_of_disjoint hdisj_IC]
  let D₀ : Finset (Fin (redTotalVerts I)) :=
    Finset.univ.filter fun d ↦ padN I * padN I ≤ d.1 ∧ d.1 < d0End
  have hNSD_sub : ((redGraph I).finsetClosedNeighborFinset S_I ∩ D₀) ∪ S_C ⊆
      (redGraph I).finsetClosedNeighborFinset S ∩
        (Finset.univ.filter fun u : Fin (redTotalVerts I) ↦ padN I * padN I ≤ u.1) := by
    intro d hd; rcases Finset.mem_union.mp hd with hd0 | hdC
    · obtain ⟨hdN, hdD0⟩ := Finset.mem_inter.mp hd0
      refine Finset.mem_inter.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hdD0).2.1⟩⟩
      rw [SimpleGraph.mem_finsetClosedNeighborFinset] at hdN ⊢
      rcases hdN with hdSI | ⟨y, hySI, hadj⟩
      · exact Or.inl (Finset.filter_subset _ S hdSI)
      · exact Or.inr ⟨y, Finset.filter_subset _ S hySI, hadj⟩
    · have hc_ge : d0End ≤ d.1 := (Finset.mem_filter.mp hdC).2
      refine Finset.mem_inter.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp only [d0End] at hc_ge; omega⟩⟩
      rw [SimpleGraph.mem_finsetClosedNeighborFinset]
      exact Or.inl (Finset.filter_subset _ S hdC)
  have hdisj_D0SC : Disjoint ((redGraph I).finsetClosedNeighborFinset S_I ∩ D₀) S_C := by
    rw [Finset.disjoint_left]; intro d hd1 hd2
    exact Nat.lt_le_asymm (Finset.mem_filter.mp (Finset.mem_inter.mp hd1).2).2.2
      (Finset.mem_filter.mp hd2).2
  have hSI_lt : ((redGraph I).finsetClosedNeighborFinset S_I ∩ D₀).card < S_I.card := by
    have h1 := Finset.card_le_card hNSD_sub
    rw [Finset.card_union_of_disjoint hdisj_D0SC] at h1
    omega
  refine ⟨S_I, Finset.card_pos.mp (by omega),
    (Finset.card_le_card (Finset.filter_subset _ S)).trans hSk, ?_, hSI_lt⟩
  intro y hy
  rcases hS_no_bad y (Finset.filter_subset _ S hy) with ⟨_, hg⟩ | hge
  · exact hg
  · exact absurd (Finset.mem_filter.mp hy).2 (by dsimp only [d0End] at hge; omega)

private lemma exists_origIndepSet_of_padded_indep {I : IndependentSetInstance}
    (U : Finset (Fin (padN I))) (hU_card : U.card = padT I)
    (hU_indep : ∀ u ∈ U, ∀ v ∈ U, ¬ adjPadded I u.1 v.1) :
    I ∈ independentSetLanguage := by
  let U_filt := U.filter fun u : Fin (padN I) ↦ u.1 < I.1.1
  have memUfilt : ∀ u ∈ U_filt, u.1 < I.1.1 := fun u hu ↦ (Finset.mem_filter.mp hu).2
  let U_orig : Finset (Fin I.1.1) :=
    U_filt.attach.image fun u ↦ ⟨u.1.1, memUfilt u.1 u.2⟩
  let U_pad := U.filter fun u : Fin (padN I) ↦ I.1.1 ≤ u.1
  have hUpad_le : U_pad.card ≤ 4 := by
    let padAll : Finset (Fin (padN I)) :=
      {⟨I.1.1, by dsimp only [padN]; omega⟩, ⟨I.1.1 + 1, by dsimp only [padN]; omega⟩,
       ⟨I.1.1 + 2, by dsimp only [padN]; omega⟩, ⟨I.1.1 + 3, by dsimp only [padN]; omega⟩}
    have hsub : U_pad ⊆ padAll := fun u hu ↦ by
      have hlo : I.1.1 ≤ u.1 := (Finset.mem_filter.mp hu).2
      have hhi : u.1 < I.1.1 + 4 := u.2
      dsimp only [padAll]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hcard_le : I.2 ≤ U_orig.card := by
    have hUorig_card : U_orig.card = U_filt.card := by
      dsimp only [U_orig]
      rw [Finset.card_image_of_injective, Finset.card_attach]
      intro a b h
      have hval : a.1.1 = b.1.1 := congrArg (Fin.val : Fin I.1.1 → ℕ) h
      exact Subtype.ext (Fin.ext hval)
    have hU_part : U = U_filt ∪ U_pad := by
      ext u; simp only [U_filt, U_pad, Finset.mem_union, Finset.mem_filter]
      rcases Nat.lt_or_ge u.1 I.1.1 with h | h
      · exact ⟨fun hu ↦ Or.inl ⟨hu, h⟩, fun hh ↦ hh.elim And.left And.left⟩
      · exact ⟨fun hu ↦ Or.inr ⟨hu, h⟩, fun hh ↦ hh.elim And.left And.left⟩
    have hU_disj : Disjoint U_filt U_pad := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hsum_U : U.card = U_filt.card + U_pad.card := by
      rw [hU_part, Finset.card_union_of_disjoint hU_disj]
    have hsum_t : I.2 + 4 = U_filt.card + U_pad.card := hU_card.symm.trans hsum_U
    omega
  have hUorig_indep : I.1.2.IsIndepSet (U_orig : Set (Fin I.1.1)) := by
    intro a ha b hb _ hadj
    obtain ⟨⟨ua, hua⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨⟨ub, hub⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact hU_indep ua (Finset.mem_filter.mp hua).1 ub (Finset.mem_filter.mp hub).1
      ⟨(Finset.mem_filter.mp hua).2, (Finset.mem_filter.mp hub).2, hadj⟩
  exact (mem_independentSetLanguage_iff_exists_isIndepSet_le I).mpr
    ⟨U_orig, hUorig_indep, hcard_le⟩

private lemma independentSetToKDefDomVerify_backward {I : IndependentSetInstance}
    (hnot : independentSetToKDefDomVerify I ∉ kDefDomVerifyLanguage) :
    I ∈ independentSetLanguage := by
  classical
  rw [not_mem_kDefDomVerifyLanguage_iff_exists_hallViolator] at hnot
  dsimp only [independentSetToKDefDomVerify] at hnot
  obtain ⟨_, S, hSk, hlt⟩ := hnot
  obtain ⟨S_I, hSI_ne, hSI_le_k, hSI_good, hSI_lt⟩ := backward_good_subset hSk hlt
  let D₀ : Finset (Fin (redTotalVerts I)) :=
    Finset.univ.filter fun d ↦
      padN I * padN I ≤ d.1 ∧ d.1 < padN I * padN I + padN I + redB I
  have hn_pos : 0 < padN I := by dsimp only [padN]; omega
  let fstV : Fin (redTotalVerts I) → Fin (padN I) := fun y ↦
    ⟨if y.1 < padN I * padN I then y.1 / padN I else 0, by
      split_ifs with h
      · exact Nat.div_lt_of_lt_mul h
      · exact hn_pos⟩
  let sndV : Fin (redTotalVerts I) → Fin (padN I) :=
    fun y ↦ ⟨y.1 % padN I, Nat.mod_lt _ hn_pos⟩
  let U : Finset (Fin (padN I)) := S_I.image fstV ∪ S_I.image sndV
  let m := U.card
  have hfst_eq : ∀ y ∈ S_I, (fstV y).1 = y.1 / padN I := fun y hy ↦ by
    dsimp only [fstV]; split_ifs with h
    · rfl
    · exact (h (hSI_good y hy).1).elim
  have hVUW_sub : redVU I U ∪ redW I ⊆ (redGraph I).finsetClosedNeighborFinset S_I ∩ D₀ := by
    intro d hd; rcases Finset.mem_union.mp hd with hdV | hdW
    · obtain ⟨u, huU, rfl⟩ := Finset.mem_image.mp hdV
      have hbp := one_le_redB I
      refine Finset.mem_inter.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp only; omega, by dsimp only; omega⟩⟩
      rw [SimpleGraph.mem_finsetClosedNeighborFinset]; refine Or.inr ?_
      rcases Finset.mem_union.mp huU with hu1 | hu2
      · obtain ⟨y, hySI, hyu⟩ := Finset.mem_image.mp hu1
        refine ⟨y, hySI, (redGraph_adj_iff I y _).mpr
          (Or.inl (redDirEdge_good_left (hSI_good y hySI) (Or.inl ?_)))⟩
        dsimp only; rw [← hyu, hfst_eq y hySI]
      · obtain ⟨y, hySI, hyu⟩ := Finset.mem_image.mp hu2
        refine ⟨y, hySI, (redGraph_adj_iff I y _).mpr
          (Or.inl (redDirEdge_good_left (hSI_good y hySI) (Or.inr (Or.inl ?_))))⟩
        dsimp only; rw [← hyu]
    · obtain ⟨y₀, hy₀⟩ := hSI_ne; obtain ⟨hw1, hw2⟩ := (Finset.mem_filter.mp hdW).2
      refine Finset.mem_inter.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hw2⟩⟩
      rw [SimpleGraph.mem_finsetClosedNeighborFinset]
      exact Or.inr ⟨y₀, hy₀, (redGraph_adj_iff I y₀ d).mpr
        (Or.inl (redDirEdge_good_left (hSI_good y₀ hy₀) (Or.inr (Or.inr ⟨hw1, hw2⟩))))⟩
  have hmB_lt : m + redB I < S_I.card := by
    have h1 := (Finset.card_le_card hVUW_sub).trans_lt hSI_lt
    rwa [Finset.card_union_of_disjoint (disjoint_redVU_redW I U), card_redVU, card_redW] at h1
  let φ : Fin (redTotalVerts I) → Fin (padN I) × Fin (padN I) := fun y ↦ (fstV y, sndV y)
  have hφ_inj : Set.InjOn φ (S_I : Set (Fin (redTotalVerts I))) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have h1 : y₁.1 / padN I = y₂.1 / padN I := by
      rw [← hfst_eq y₁ hy₁, ← hfst_eq y₂ hy₂]
      exact congrArg (fun p : Fin (padN I) × Fin (padN I) ↦ p.1.1) heq
    have h2 : y₁.1 % padN I = y₂.1 % padN I := by
      simpa [φ, sndV] using congrArg (fun p : Fin (padN I) × Fin (padN I) ↦ p.2.1) heq
    exact Fin.ext (by
      rw [← Nat.div_add_mod y₁.1 (padN I), ← Nat.div_add_mod y₂.1 (padN I), h1, h2])
  let P := (U ×ˢ U).filter fun p : Fin (padN I) × Fin (padN I) ↦ p.1 < p.2
  have hφ_img : S_I.image φ ⊆ P := by
    intro p hp; obtain ⟨y, hySI, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hySI),
       Finset.mem_union_right _ (Finset.mem_image_of_mem _ hySI)⟩, ?_⟩
    change (fstV y).1 < (sndV y).1
    rw [hfst_eq y hySI]
    exact (hSI_good y hySI).2.1
  have hSI_le_P : S_I.card ≤ P.card := by
    rw [← Finset.card_image_of_injOn hφ_inj]; exact Finset.card_le_card hφ_img
  have hP_2 : 2 * P.card + m = m * m := card_upper_triangle_pairs U
  have hP_mul : 2 * P.card = m * (m - 1) := by
    by_cases hm0 : m = 0
    · simp [hm0] at hP_2 ⊢; omega
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hsq : m * (m - 1) + m = m * m := by
        calc m * (m - 1) + m = m * ((m - 1) + 1) := by ring
          _ = m * m := by rw [Nat.sub_add_cancel hm1]
      omega
  have hm_eq_t' : m = padT I := by
    have hsum := padT_add_redB_add_one I; have h2k := two_mul_redK I
    by_contra hne
    exact padT_sq_gap_contra (four_le_padT I) (lt_of_le_of_ne (by omega) hne) (by omega)
  have hP_card_eq : P.card = redK I := by
    have h2k := two_mul_redK I; rw [hm_eq_t', h2k.symm] at hP_mul; omega
  have hSI_card_eq : S_I.card = redK I := by
    have hsum := padT_add_redB_add_one I; omega
  have himg_eq : S_I.image φ = P :=
    Finset.eq_of_subset_of_card_le hφ_img
      (by rw [Finset.card_image_of_injOn hφ_inj, hSI_card_eq, hP_card_eq])
  have hpair_good : ∀ u ∈ U, ∀ v ∈ U, u < v → ¬ adjPadded I u.1 v.1 := by
    intro u hu v hv huv hadj
    have hmemP : (u, v) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩
    rw [← himg_eq] at hmemP; obtain ⟨y, hySI, hyφ⟩ := Finset.mem_image.mp hmemP
    have hdiv : y.1 / padN I = u.1 := by
      rw [← hfst_eq y hySI]
      exact congrArg (fun p : Fin (padN I) × Fin (padN I) ↦ p.1.1) hyφ
    have hmod : y.1 % padN I = v.1 := by
      simpa [φ, sndV] using congrArg (fun p : Fin (padN I) × Fin (padN I) ↦ p.2.1) hyφ
    exact (hSI_good y hySI).2.2 (hdiv ▸ hmod ▸ hadj)
  have hU_indep : ∀ u ∈ U, ∀ v ∈ U, ¬ adjPadded I u.1 v.1 := by
    intro u hu v hv hadj
    have hne : u ≠ v := by
      rintro rfl; rcases hadj with ⟨_, _, hadj'⟩; exact I.1.2.loopless.irrefl _ hadj'
    rcases lt_or_gt_of_ne hne with huv | hvu
    · exact hpair_good u hu v hv huv hadj
    · exact hpair_good v hv u hu hvu ((adjPadded_symm I).mp hadj)
  exact exists_origIndepSet_of_padded_indep U hm_eq_t' hU_indep

/-- Exact reduction correctness: `(⟨n, G⟩, t)` has an independent set of size `t` if and only if
`independentSetToKDefDomVerify (⟨n, G⟩, t)` is not a `k`-defensive dominating set instance. -/
theorem independentSetToKDefDomVerify_mem_iff (I : IndependentSetInstance) :
    I ∈ independentSetLanguage ↔ independentSetToKDefDomVerify I ∉ kDefDomVerifyLanguage :=
  ⟨independentSetToKDefDomVerify_forward, independentSetToKDefDomVerify_backward⟩

end KarpReduction

/-! ### 5. Polynomial-Time Computability and Unconditional $\mathrm{coNP}$-Hardness -/

section PolyTimeAndCoNPHardness

private noncomputable def redAdjPadBool (I : IndependentSetInstance) (u v : ℕ) : Bool :=
  decide (u < I.1.1) && decide (v < I.1.1) &&
    (SimpleGraph.encodeFinGraph I.1).getD (u * I.1.1 + v) false

private lemma redAdjPadBool_eq_true_iff (I : IndependentSetInstance) (u v : ℕ) :
    redAdjPadBool I u v = true ↔ adjPadded I u v := by
  classical
  simp only [redAdjPadBool, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hu, hv⟩, hadj⟩
    rw [encodeFinGraph_getD_entry I.1 ⟨u, hu⟩ ⟨v, hv⟩, decide_eq_true_eq] at hadj
    exact ⟨hu, hv, hadj⟩
  · rintro ⟨hu, hv, hadj⟩
    refine ⟨⟨hu, hv⟩, ?_⟩
    rw [encodeFinGraph_getD_entry I.1 ⟨u, hu⟩ ⟨v, hv⟩, decide_eq_true_eq]
    exact hadj

private noncomputable def redGoodBool (I : IndependentSetInstance) (z : ℕ) : Bool :=
  let n' := padN I
  decide (z < n' * n') && decide (z / n' < z % n') && !(redAdjPadBool I (z / n') (z % n'))

private lemma redGoodBool_eq_true_iff (I : IndependentSetInstance) (z : ℕ) :
    redGoodBool I z = true ↔ goodPair I z := by
  simp only [redGoodBool, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    decide_eq_true_eq, goodPair]
  rw [redAdjPadBool_eq_true_iff]
  tauto

private noncomputable def redDirBool (q : (IndependentSetInstance × ℕ) × ℕ) : Bool :=
  let I := q.1.1; let a := q.1.2; let b := q.2
  let n' := padN I; let n2 := n' * n'; let d0End := n2 + n' + redB I; let N := d0End + redK I
  (redGoodBool I a &&
    (decide (b = n2 + a / n') || decide (b = n2 + a % n') ||
      (decide (n2 + n' ≤ b) && decide (b < d0End)))) ||
  (((decide (a < n2) && !(redGoodBool I a)) || (decide (n2 ≤ a) && decide (a < d0End))) &&
    decide (d0End ≤ b) && decide (b < N))

private lemma redDirBool_eq_true_iff (I : IndependentSetInstance) (a b : ℕ) :
    redDirBool ((I, a), b) = true ↔ redDirEdge I a b := by
  simp only [redDirBool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, decide_eq_true_eq, redDirEdge]
  simp only [redGoodBool_eq_true_iff]
  tauto

private noncomputable def redAdjBool (q : (IndependentSetInstance × ℕ) × ℕ) : Bool :=
  redDirBool q || redDirBool ((q.1.1, q.2), q.1.2)

private lemma redAdjBool_eq (I : IndependentSetInstance) (u v : Fin (redTotalVerts I)) :
    redAdjBool ((I, u.1), v.1) =
      let _ := Classical.decRel (redGraph I).Adj; decide ((redGraph I).Adj u v) := by
  classical
  rw [Bool.eq_iff_iff, decide_eq_true_eq, redGraph_adj_iff]
  dsimp only [redAdjBool]
  rw [Bool.or_eq_true, redDirBool_eq_true_iff, redDirBool_eq_true_iff]

private lemma computableInPolyTime_redDirBool :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeIndependentSet unaryUnit) unaryUnit)
      encodeBool redDirBool := by
  let enc := encodeProdList (encodeProdList encodeIndependentSet unaryUnit) unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1.1) :=
    ((pfst.comp pfst).comp computableInPolyTime_graph_independentSet).comp hbits0
  have hn : ComputableInPolyTime enc unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.1.1) :=
    (pfst.comp pfst).comp computableInPolyTime_numVertices_independentSet
  have ht : ComputableInPolyTime enc unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.2) :=
    (pfst.comp pfst).comp computableInPolyTime_target_independentSet
  have ha : ComputableInPolyTime enc unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hb : ComputableInPolyTime enc unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hn' := padd hn (pconst 4)
  have ht' := padd ht (pconst 4)
  have hk := pdiv (pmul ht' (psub ht' (pconst 1))) (pconst 2)
  have hB := psub (psub hk ht') (pconst 1)
  have hn2 := pmul hn' hn'
  have hd0End := padd (padd hn2 hn') hB
  have hN := padd hd0End hk
  have hu := pdiv ha hn'
  have hv := pmod ha hn'
  have hadj := ((plt hu hn).and (plt hv hn)).and (pgetD hbits (padd (pmul hu hn) hv))
  have hgood := ((plt ha hn2).and (plt hu hv)).and hadj.not
  have hc1 := hgood.and (((peq hb (padd hn2 hu)).or (peq hb (padd hn2 hv))).or
    ((ple (padd hn2 hn') hb).and (plt hb hd0End)))
  have hc2 := ((((plt ha hn2).and hgood.not).or ((ple hn2 ha).and (plt ha hd0End))).and
    (ple hd0End hb)).and (plt hb hN)
  exact (hc1.or hc2).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- The Karp reduction `independentSetToKDefDomVerify` is computable in polynomial time under
`(encodeIndependentSet, encodeKDefDomVerify)`. -/
theorem computableInPolyTime_independentSetToKDefDomVerify :
    ComputableInPolyTime encodeIndependentSet encodeKDefDomVerify
      independentSetToKDefDomVerify := by
  have hn := computableInPolyTime_numVertices_independentSet
  have ht := computableInPolyTime_target_independentSet
  have hn' : ComputableInPolyTime encodeIndependentSet unaryUnit padN := padd hn (pconst 4)
  have ht' : ComputableInPolyTime encodeIndependentSet unaryUnit padT := padd ht (pconst 4)
  have hk : ComputableInPolyTime encodeIndependentSet unaryUnit redK :=
    pdiv (pmul ht' (psub ht' (pconst 1))) (pconst 2)
  have hB : ComputableInPolyTime encodeIndependentSet unaryUnit redB :=
    psub (psub hk ht') (pconst 1)
  have hn2 : ComputableInPolyTime encodeIndependentSet unaryUnit (fun I ↦ padN I * padN I) :=
    pmul hn' hn'
  have hN : ComputableInPolyTime encodeIndependentSet unaryUnit redTotalVerts :=
    padd (padd (padd hn2 hn') hB) hk
  have hswap : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeIndependentSet unaryUnit) unaryUnit)
      (encodeProdList (encodeProdList encodeIndependentSet unaryUnit) unaryUnit)
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ ((q.1.1, q.2), q.1.2)) :=
    ((pfst.comp pfst).prodMk psnd).prodMk (pfst.comp psnd)
  have hadj := computableInPolyTime_redDirBool.or (hswap.comp computableInPolyTime_redDirBool)
  have hrow := (pfst.comp hN).build_bool_list hadj
  have hmat : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun I ↦ SimpleGraph.encodeFinGraph ⟨redTotalVerts I, redGraph I⟩) :=
    (hN.build_flatMap_bool hrow).of_eq fun I ↦
      (encodeFinGraph_eq_range (redTotalVerts I) (redGraph I)
        (fun u v ↦ redAdjBool ((I, u), v)) (redAdjBool_eq I)).symm
  have hmask : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun I ↦ (independentSetToKDefDomVerify I).defendersMask) := by
    refine (hN.build_bool_list (ple (pfst.comp hn2) psnd)).of_eq fun I ↦ ?_
    have hr : List.range (redTotalVerts I) = (List.finRange (redTotalVerts I)).map Fin.val :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp
    dsimp only [KDefDomVerifyInstance.defendersMask, independentSetToKDefDomVerify]
    rw [hr, List.map_map]
    exact List.map_congr_left fun u _ ↦ by simp
  rcases computableInPolyTime_iff.mp ((papp hmat hmask).prodMk hk) with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ by
         simpa only [encodeKDefDomVerify_def, independentSetToKDefDomVerify] using M.outputsFun I }⟩

/-- Polynomial-time many-one reduction from `independentSetLanguage` to
`kDefDomVerifyLanguageᶜ`. -/
theorem polyTimeManyOneReducible_independentSet_not_kDefDomVerify :
    PolyTimeManyOneReducible encodeIndependentSet encodeKDefDomVerify
      independentSetLanguage kDefDomVerifyLanguageᶜ :=
  polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToKDefDomVerify, computableInPolyTime_independentSetToKDefDomVerify,
      independentSetToKDefDomVerify_mem_iff⟩

/-- Unconditional $\mathrm{coNP}$-hardness of $k$-defensive dominating set verification:
`kDefDomVerifyLanguage` is $\mathrm{coNP}$-hard under `encodeKDefDomVerify`. -/
theorem kDefDomVerifyLanguage_isCoNPHard :
    IsCoNPHard encodeKDefDomVerify kDefDomVerifyLanguage :=
  isCoNPHard_iff_isNPHard_compl.mpr
    (IsNPHard.of_threeSAT_reducible
      (polyTimeManyOneReducible_threeSAT_independentSet.trans
        polyTimeManyOneReducible_independentSet_not_kDefDomVerify))

/-- Unconditional $\mathrm{coNP}$-completeness of $k$-defensive dominating set verification under
`encodeKDefDomVerify`. -/
theorem kDefDomVerifyLanguage_isCoNPComplete :
    IsCoNPComplete encodeKDefDomVerify kDefDomVerifyLanguage :=
  ⟨kDefDomVerifyLanguage_inCoNP, kDefDomVerifyLanguage_isCoNPHard⟩

/-- Non-vacuity reduction witness: the reduction maps `yesWitnessIndependentSet` outside
`kDefDomVerifyLanguage`. -/
theorem red_yesWitness_not_mem :
    independentSetToKDefDomVerify yesWitnessIndependentSet ∉ kDefDomVerifyLanguage :=
  (independentSetToKDefDomVerify_mem_iff yesWitnessIndependentSet).mp yesWitnessIndependentSet_mem

/-- Non-vacuity reduction witness: the reduction maps `noWitnessIndependentSet` inside
`kDefDomVerifyLanguage`. -/
theorem red_noWitness_mem :
    independentSetToKDefDomVerify noWitnessIndependentSet ∈ kDefDomVerifyLanguage := by
  by_contra h
  exact noWitnessIndependentSet_not_mem
    ((independentSetToKDefDomVerify_mem_iff noWitnessIndependentSet).mpr h)

end PolyTimeAndCoNPHardness

end Papers.arxiv_2605_17982
