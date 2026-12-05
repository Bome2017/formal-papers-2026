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

public import PaperLib.Computability.Complexity.HamiltonianCycle
public import PaperLib.Computability.Complexity.NotAllEqualSAT.Defs
public import PaperLib.Computability.Complexity.ThreePartition.Defs
public import Papers.arxiv_2607_15837.Defs

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Length-Constrained Prize-Collecting Cycle Problem: Strong NP-Hardness

Formalizes the decision formulation, prefix-free unary encoding, Hamiltonian-cycle Karp reduction,
and strong $\mathrm{NP}$-hardness proof (Theorem 1) for the
length-constrained prize-collecting cycle problem (LCPCCP) from Section 2 of Mohammed Ghannam,
Ambros Gleixner, Gioni Mexi, and Edward Lam, *"A Numerically-safe Branch-Price-and-Cut Algorithm
for the Length-Constrained Cycle Partition Problem"*, `arXiv:2607.15837v1`, unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Instances and languages**: `LCPCCPInstance`, `LCPCCPInstance.travelTimeReal`,
  `LCPCCPInstance.critTimeReal`, `LCPCCPInstance.nodeWeightReal`, `LCPCCPInstance.IsWellFormed`,
  `LCPCCPInstance.IsMetric`, `LCPCCPInstance.HasConstantCritTime`,
  `LCPCCPInstance.HasCycleOfWeightAtLeast`, `lcpccpLanguage`, `lcpccpMetricConstLanguage`.
- **Unary encoding**: `encodeUnaryInt`, `encodeUnaryLCPCCP`, `encodeUnaryLCPCCP_injective`.
- **Combinatorial core & $K_2$ boundary**: `travelTime_unitOffDiag_eq_const_one`,
  `isLengthFeasible_unitOffDiag_const_card`, `cycleWeight_const_one`, `reducedCost_const_one`,
  `isHamiltonian_iff_exists_feasibleCycle_unitOffDiag`, `k2_unitConstruction_boundary`.
- **Reduction & strong $\mathrm{NP}$-hardness (Theorem 1)**: `mkUnitLCPCCP`, `noLCPCCPInstance`,
  `hcToLCPCCP`, `hcToLCPCCP_isWellFormed`, `hcToLCPCCP_isMetric`, `hcToLCPCCP_triangle`,
  `hcToLCPCCP_hasConstantCritTime`, `hcToLCPCCP_mem_metricConst_iff`, `hcToLCPCCP_mem_lcpccp_iff`,
  `computableInPolyTime_hcToLCPCCP`, `polyTimeManyOneReducible_hamiltonianCycle_lcpccpMetricConst`,
  `polyTimeManyOneReducible_threeSAT_lcpccpMetricConst`,
  `lcpccpMetricConstLanguage_isStronglyNPHard`, `lcpccpLanguage_isStronglyNPHard`.
- **Non-vacuity witnesses**: `hcToLCPCCP_triangle_mem_metricConst`,
  `hcToLCPCCP_empty_not_mem_metricConst`, `exists_mem_and_not_mem_lcpccpMetricConstLanguage`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2607.15837v1`):
- Section 1 (lines 188–197) and Section 2 (lines 247–256):
  `LCPCCPInstance`, `lcpccpLanguage`, `lcpccpMetricConstLanguage`, `encodeUnaryLCPCCP`,
  `hcToLCPCCP`, `isHamiltonian_iff_exists_feasibleCycle_unitOffDiag`,
  `lcpccpMetricConstLanguage_isStronglyNPHard`, `lcpccpLanguage_isStronglyNPHard`.

## Formalization notes

None. Note that `k2_unitConstruction_boundary` explicitly records why the reduction restricts to
graphs with at least three vertices (`3 ≤ n`), as $K_2$ admits a length-feasible 2-cycle of weight
`2` while failing `SimpleGraph.IsHamiltonian`.
-/

public section

namespace Papers.arxiv_2607_15837

/-! ### 1. Decision Instances, Real-Valued Casts, and Structural Predicates -/

/-- Integer-data decision instance of the length-constrained prize-collecting cycle problem
(LCPCCP) on a finite simple graph `graph = ⟨n, G⟩`, with nonnegative integer travel times,
integer critical times, unrestricted-sign integer node weights, and integer target prize
`threshold`. -/
structure LCPCCPInstance where
  /-- Underlying finite simple graph `⟨n, G⟩`. -/
  graph : SimpleGraph.FinGraph
  /-- Nonnegative integer travel times `t u v`. -/
  travelTime : Fin graph.1 → Fin graph.1 → ℕ
  /-- Integer node critical times `q u`. -/
  critTime : Fin graph.1 → ℕ
  /-- Integer node weights `π u`, unrestricted in sign. -/
  nodeWeight : Fin graph.1 → ℤ
  /-- Target prize threshold `K`. -/
  threshold : ℤ

namespace LCPCCPInstance

/-- Real-valued travel-time matrix obtained by casting `I.travelTime` to `ℝ`. -/
def travelTimeReal (I : LCPCCPInstance) (u v : Fin I.graph.1) : ℝ :=
  (I.travelTime u v : ℝ)

lemma travelTimeReal_def (I : LCPCCPInstance) :
    I.travelTimeReal = fun u v ↦ (I.travelTime u v : ℝ) := by rfl

@[simp, grind =] lemma travelTimeReal_apply (I : LCPCCPInstance) (u v : Fin I.graph.1) :
    I.travelTimeReal u v = (I.travelTime u v : ℝ) := by rfl

/-- Real-valued critical-time vector obtained by casting `I.critTime` to `ℝ`. -/
def critTimeReal (I : LCPCCPInstance) (u : Fin I.graph.1) : ℝ :=
  (I.critTime u : ℝ)

lemma critTimeReal_def (I : LCPCCPInstance) :
    I.critTimeReal = fun u ↦ (I.critTime u : ℝ) := by rfl

@[simp, grind =] lemma critTimeReal_apply (I : LCPCCPInstance) (u : Fin I.graph.1) :
    I.critTimeReal u = (I.critTime u : ℝ) := by rfl

/-- Real-valued node-weight vector obtained by casting `I.nodeWeight` to `ℝ`. -/
def nodeWeightReal (I : LCPCCPInstance) (u : Fin I.graph.1) : ℝ :=
  (I.nodeWeight u : ℝ)

lemma nodeWeightReal_def (I : LCPCCPInstance) :
    I.nodeWeightReal = fun u ↦ (I.nodeWeight u : ℝ) := by rfl

@[simp, grind =] lemma nodeWeightReal_apply (I : LCPCCPInstance) (u : Fin I.graph.1) :
    I.nodeWeightReal u = (I.nodeWeight u : ℝ) := by rfl

/-- Row-major flattened list of travel times of `I`. -/
def travelTimeList (I : LCPCCPInstance) : List ℕ :=
  (List.finRange I.graph.1).flatMap fun u ↦ (List.finRange I.graph.1).map fun v ↦ I.travelTime u v

lemma travelTimeList_def (I : LCPCCPInstance) :
    I.travelTimeList =
      (List.finRange I.graph.1).flatMap fun u ↦
        (List.finRange I.graph.1).map fun v ↦ I.travelTime u v := by rfl

/-- Ordered list of node critical times of `I`. -/
def critTimeList (I : LCPCCPInstance) : List ℕ :=
  (List.finRange I.graph.1).map I.critTime

lemma critTimeList_def (I : LCPCCPInstance) :
    I.critTimeList = (List.finRange I.graph.1).map I.critTime := by rfl

/-- Ordered list of node weights of `I`. -/
def nodeWeightList (I : LCPCCPInstance) : List ℤ :=
  (List.finRange I.graph.1).map I.nodeWeight

lemma nodeWeightList_def (I : LCPCCPInstance) :
    I.nodeWeightList = (List.finRange I.graph.1).map I.nodeWeight := by rfl

/-- Well-formedness of an LCPCCP instance: symmetric travel times, zero diagonal, and strictly
positive node critical times. -/
def IsWellFormed (I : LCPCCPInstance) : Prop :=
  (∀ u v, I.travelTime u v = I.travelTime v u) ∧
    (∀ u, I.travelTime u u = 0) ∧
    (∀ u, 0 < I.critTime u)

lemma isWellFormed_def (I : LCPCCPInstance) :
    I.IsWellFormed =
      ((∀ u v, I.travelTime u v = I.travelTime v u) ∧
        (∀ u, I.travelTime u u = 0) ∧
        (∀ u, 0 < I.critTime u)) := by rfl

@[simp, grind =] lemma isWellFormed_iff {I : LCPCCPInstance} :
    I.IsWellFormed ↔
      (∀ u v, I.travelTime u v = I.travelTime v u) ∧
        (∀ u, I.travelTime u u = 0) ∧
        (∀ u, 0 < I.critTime u) := by rfl

/-- Metric travel-time predicate on adjacent triangles of `I.graph.2`. -/
def IsMetric (I : LCPCCPInstance) : Prop :=
  ∀ u v w, I.graph.2.Adj u v → I.graph.2.Adj v w → I.graph.2.Adj u w →
    I.travelTime u w ≤ I.travelTime u v + I.travelTime v w

lemma isMetric_def (I : LCPCCPInstance) :
    I.IsMetric =
      (∀ u v w, I.graph.2.Adj u v → I.graph.2.Adj v w → I.graph.2.Adj u w →
        I.travelTime u w ≤ I.travelTime u v + I.travelTime v w) := by rfl

@[simp, grind =] lemma isMetric_iff {I : LCPCCPInstance} :
    I.IsMetric ↔
      ∀ u v w, I.graph.2.Adj u v → I.graph.2.Adj v w → I.graph.2.Adj u w →
        I.travelTime u w ≤ I.travelTime u v + I.travelTime v w := by rfl

/-- Constant critical-time predicate across all nodes of `I`. -/
def HasConstantCritTime (I : LCPCCPInstance) : Prop :=
  ∀ u v, I.critTime u = I.critTime v

lemma hasConstantCritTime_def (I : LCPCCPInstance) :
    I.HasConstantCritTime = (∀ u v, I.critTime u = I.critTime v) := by rfl

@[simp, grind =] lemma hasConstantCritTime_iff {I : LCPCCPInstance} :
    I.HasConstantCritTime ↔ ∀ u v, I.critTime u = I.critTime v := by rfl

/-- Existence of a length-feasible elementary cycle in `I` achieving prize at least
`I.threshold`. -/
def HasCycleOfWeightAtLeast (I : LCPCCPInstance) : Prop :=
  ∃ C : FeasibleCycle I.graph.2 I.travelTimeReal I.critTimeReal,
    (I.threshold : ℝ) ≤ cycleWeight I.nodeWeightReal C.1

lemma hasCycleOfWeightAtLeast_def (I : LCPCCPInstance) :
    I.HasCycleOfWeightAtLeast =
      (∃ C : FeasibleCycle I.graph.2 I.travelTimeReal I.critTimeReal,
        (I.threshold : ℝ) ≤ cycleWeight I.nodeWeightReal C.1) := by rfl

@[simp, grind =] lemma hasCycleOfWeightAtLeast_iff {I : LCPCCPInstance} :
    I.HasCycleOfWeightAtLeast ↔
      ∃ C : FeasibleCycle I.graph.2 I.travelTimeReal I.critTimeReal,
        (I.threshold : ℝ) ≤ cycleWeight I.nodeWeightReal C.1 := by rfl

end LCPCCPInstance

/-- General LCPCCP decision language: well-formed instances admitting a length-feasible cycle
achieving at least the target prize threshold. -/
def lcpccpLanguage : Set LCPCCPInstance :=
  {I | I.IsWellFormed ∧ I.HasCycleOfWeightAtLeast}

lemma lcpccpLanguage_def :
    lcpccpLanguage = {I : LCPCCPInstance | I.IsWellFormed ∧ I.HasCycleOfWeightAtLeast} := by rfl

@[simp, grind =] lemma mem_lcpccpLanguage_iff {I : LCPCCPInstance} :
    I ∈ lcpccpLanguage ↔ I.IsWellFormed ∧ I.HasCycleOfWeightAtLeast := by rfl

/-- Restricted LCPCCP decision language with metric travel times and constant critical times. -/
def lcpccpMetricConstLanguage : Set LCPCCPInstance :=
  {I | I.IsWellFormed ∧ I.IsMetric ∧ I.HasConstantCritTime ∧ I.HasCycleOfWeightAtLeast}

lemma lcpccpMetricConstLanguage_def :
    lcpccpMetricConstLanguage =
      {I : LCPCCPInstance |
        I.IsWellFormed ∧ I.IsMetric ∧ I.HasConstantCritTime ∧ I.HasCycleOfWeightAtLeast} := by rfl

@[simp, grind =] lemma mem_lcpccpMetricConstLanguage_iff {I : LCPCCPInstance} :
    I ∈ lcpccpMetricConstLanguage ↔
      I.IsWellFormed ∧ I.IsMetric ∧ I.HasConstantCritTime ∧ I.HasCycleOfWeightAtLeast := by rfl

/-! ### 2. Prefix-Free Sign-Magnitude Unary Encoding and Injectivity -/

/-- Prefix-free sign-magnitude unary bit-string encoding of an integer `z : ℤ`, placing a sign bit
`decide (z < 0)` before the prefix-free unary encoding of `z.natAbs`. -/
def encodeUnaryInt (z : ℤ) : List Bool :=
  decide (z < 0) :: Computability.encodeUnaryNat z.natAbs

lemma encodeUnaryInt_def (z : ℤ) :
    encodeUnaryInt z = decide (z < 0) :: Computability.encodeUnaryNat z.natAbs := by rfl

private lemma encodeUnaryInt_append_inj {z₁ z₂ : ℤ} {r₁ r₂ : List Bool}
    (h : encodeUnaryInt z₁ ++ r₁ = encodeUnaryInt z₂ ++ r₂) :
    z₁ = z₂ ∧ r₁ = r₂ := by
  simp only [encodeUnaryInt_def, List.cons_append, List.cons.injEq] at h
  rcases h with ⟨hsign, hrest⟩
  have hdec := congrArg Computability.decodeUnaryNat hrest
  rw [Computability.decodeUnaryNat_encodeUnaryNat_append,
    Computability.decodeUnaryNat_encodeUnaryNat_append] at hdec
  simp only [Option.some.injEq, Prod.mk.injEq] at hdec
  rcases hdec with ⟨habs, hr⟩
  have hlt : z₁ < 0 ↔ z₂ < 0 := by
    have := congrArg (· = true) hsign
    simpa using this
  exact ⟨by omega, hr⟩

/-- Prefix-free unary bit-string encoding of an `LCPCCPInstance`: vertex count `n` in unary,
row-major adjacency matrix via `SimpleGraph.encodeFinGraph`, flattened travel times and critical
times via `Computability.encodeUnaryNatList`, and sign-magnitude unary node weights and
threshold. -/
noncomputable def encodeUnaryLCPCCP (I : LCPCCPInstance) : List Bool :=
  Computability.encodeUnaryNat I.graph.1 ++
    SimpleGraph.encodeFinGraph I.graph ++
    Computability.encodeUnaryNatList I.travelTimeList ++
    Computability.encodeUnaryNatList I.critTimeList ++
    I.nodeWeightList.flatMap encodeUnaryInt ++
    encodeUnaryInt I.threshold

lemma encodeUnaryLCPCCP_def (I : LCPCCPInstance) :
    encodeUnaryLCPCCP I =
      Computability.encodeUnaryNat I.graph.1 ++
        SimpleGraph.encodeFinGraph I.graph ++
        Computability.encodeUnaryNatList I.travelTimeList ++
        Computability.encodeUnaryNatList I.critTimeList ++
        I.nodeWeightList.flatMap encodeUnaryInt ++
        encodeUnaryInt I.threshold := by rfl

private lemma encodeUnaryNatList_append_inj :
    ∀ {l₁ l₂ : List ℕ} {r₁ r₂ : List Bool},
      l₁.length = l₂.length →
      Computability.encodeUnaryNatList l₁ ++ r₁ = Computability.encodeUnaryNatList l₂ ++ r₂ →
      l₁ = l₂ ∧ r₁ = r₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | a :: as, b :: bs, r₁, r₂, hlen, h => by
    simp only [Computability.encodeUnaryNatList_cons, List.append_assoc] at h
    have hdec := congrArg Computability.decodeUnaryNat h
    rw [Computability.decodeUnaryNat_encodeUnaryNat_append,
      Computability.decodeUnaryNat_encodeUnaryNat_append] at hdec
    simp only [Option.some.injEq, Prod.mk.injEq] at hdec
    rcases hdec with ⟨rfl, htail⟩
    rcases encodeUnaryNatList_append_inj (Nat.succ.inj hlen) htail with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

private lemma flatMap_encodeUnaryInt_append_inj :
    ∀ {l₁ l₂ : List ℤ} {r₁ r₂ : List Bool},
      l₁.length = l₂.length →
      l₁.flatMap encodeUnaryInt ++ r₁ = l₂.flatMap encodeUnaryInt ++ r₂ →
      l₁ = l₂ ∧ r₁ = r₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | a :: as, b :: bs, r₁, r₂, hlen, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    rcases encodeUnaryInt_append_inj h with ⟨rfl, htail⟩
    rcases flatMap_encodeUnaryInt_append_inj (Nat.succ.inj hlen) htail with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

private lemma flatMap_finRange_getElem_val {α : Type*} (n : ℕ) (f : Fin n → Fin n → α)
    (u v : Fin n) :
    ((List.finRange n).flatMap fun a ↦ (List.finRange n).map fun b ↦ f a b)[u.1 * n + v.1]'(by
      simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
        List.sum_replicate, smul_eq_mul]
      nlinarith [u.2, v.2]) = f u v := by
  let g : Fin n → List α := fun a ↦ (List.finRange n).map fun b ↦ f a b
  have hg_len : ∀ a, (g a).length = n := fun _ ↦ by simp [g]
  have haux : ∀ (L : List (Fin n)) (k : ℕ) (hk : k < L.length),
      (L.flatMap g)[k * n + v.1]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hg_len a), List.map_const',
            List.sum_replicate, smul_eq_mul]
          nlinarith [v.2]) =
        (g (L[k]'hk))[v.1]'(by rw [hg_len]; exact v.2) := by
    intro L
    induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hg_len]; exact v.2)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hg_len]; nlinarith)]
        have hsub : (k + 1) * n + v.1 - (g a).length = k * n + v.1 := by
          rw [hg_len, Nat.add_one_mul]; omega
        simp only [hsub]
        exact ih k (Nat.lt_of_succ_lt_succ hk)
  simpa [g] using haux (List.finRange n) u.1 (by simp)

private lemma travelTimeList_length (I : LCPCCPInstance) :
    I.travelTimeList.length = I.graph.1 * I.graph.1 := by
  simp [LCPCCPInstance.travelTimeList_def, List.length_flatMap, List.map_const',
    List.sum_replicate, smul_eq_mul]

/-- The unary encoding `encodeUnaryLCPCCP` is injective on `LCPCCPInstance`. -/
theorem encodeUnaryLCPCCP_injective : Function.Injective encodeUnaryLCPCCP := by
  rintro ⟨g₁, t₁, q₁, w₁, k₁⟩ ⟨g₂, t₂, q₂, w₂, k₂⟩ heq
  simp only [encodeUnaryLCPCCP_def, List.append_assoc] at heq
  have hdec0 := congrArg Computability.decodeUnaryNat heq
  rw [Computability.decodeUnaryNat_encodeUnaryNat_append,
    Computability.decodeUnaryNat_encodeUnaryNat_append] at hdec0
  simp only [Option.some.injEq, Prod.mk.injEq] at hdec0
  rcases hdec0 with ⟨hn, hrest1⟩
  have hglen : (SimpleGraph.encodeFinGraph g₁).length = (SimpleGraph.encodeFinGraph g₂).length := by
    rw [SimpleGraph.length_encodeFinGraph, SimpleGraph.length_encodeFinGraph, hn]
  rcases List.append_inj hrest1 hglen with ⟨hgraph_enc, hrest2⟩
  have hgraph : g₁ = g₂ := SimpleGraph.encodeFinGraph_injective hgraph_enc
  subst hgraph
  have htlen :
      (⟨g₁, t₁, q₁, w₁, k₁⟩ : LCPCCPInstance).travelTimeList.length =
      (⟨g₁, t₂, q₂, w₂, k₂⟩ : LCPCCPInstance).travelTimeList.length := by
    rw [travelTimeList_length, travelTimeList_length]
  rcases encodeUnaryNatList_append_inj htlen hrest2 with ⟨htlist, hrest3⟩
  have hqlen :
      (⟨g₁, t₁, q₁, w₁, k₁⟩ : LCPCCPInstance).critTimeList.length =
      (⟨g₁, t₂, q₂, w₂, k₂⟩ : LCPCCPInstance).critTimeList.length := by
    simp [LCPCCPInstance.critTimeList_def]
  rcases encodeUnaryNatList_append_inj hqlen hrest3 with ⟨hqlist, hrest4⟩
  have hwlen :
      (⟨g₁, t₁, q₁, w₁, k₁⟩ : LCPCCPInstance).nodeWeightList.length =
      (⟨g₁, t₂, q₂, w₂, k₂⟩ : LCPCCPInstance).nodeWeightList.length := by
    simp [LCPCCPInstance.nodeWeightList_def]
  rcases flatMap_encodeUnaryInt_append_inj hwlen hrest4 with ⟨hwlist, hthresh⟩
  have hk : k₁ = k₂ := by
    have h0 := encodeUnaryInt_append_inj (r₁ := []) (r₂ := []) (by simpa using hthresh)
    exact h0.1
  have ht : t₁ = t₂ := by
    funext u v
    rw [LCPCCPInstance.travelTimeList_def, LCPCCPInstance.travelTimeList_def] at htlist
    have h1 := flatMap_finRange_getElem_val g₁.1 t₁ u v
    have h2 := flatMap_finRange_getElem_val g₁.1 t₂ u v
    rw [← h1, ← h2]
    simp only [htlist]
  have hq : q₁ = q₂ := by
    funext u
    have hget := congrArg (fun l : List ℕ ↦ l.getD u.1 0) hqlist
    simpa [LCPCCPInstance.critTimeList_def, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp : u.1 < (List.finRange g₁.1).length)] using hget
  have hw : w₁ = w₂ := by
    funext u
    have hget := congrArg (fun l : List ℤ ↦ l.getD u.1 0) hwlist
    simpa [LCPCCPInstance.nodeWeightList_def, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp : u.1 < (List.finRange g₁.1).length)] using hget
  subst ht; subst hq; subst hw; subst hk; rfl

/-! ### 3. Combinatorial Core and $K_2$ Sharpness Boundary -/

/-- Unit off-diagonal travel times match constant `1` travel times on every elementary cycle `C`,
because adjacent vertices in a simple graph are distinct. -/
theorem travelTime_unitOffDiag_eq_const_one {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (C : ElementaryCycle G) :
    C.travelTime (fun u v ↦ if u = v then 0 else 1) = C.travelTime (fun _ _ ↦ 1) := by
  obtain ⟨c, rfl⟩ := C.exists_rep
  have hsymm : ∀ u v : V, (if u = v then (0 : ℝ) else 1) = if v = u then 0 else 1 := fun u v ↦ by
    by_cases h : u = v
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [ElementaryCycle.travelTime_mk_of_symm hsymm,
    ElementaryCycle.travelTime_mk_of_symm (fun _ _ ↦ rfl)]
  split_ifs with hl
  · rfl
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : c.verts[k.1] ≠
        c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos) :=
      G.ne_of_adj (c.adj_cyclic (by omega) k)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

/-- Under unit off-diagonal travel times, every elementary cycle of cardinality at least `2` has
travel time equal to its cardinality. -/
theorem travelTime_unitOffDiag_eq_card_of_two_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (C : ElementaryCycle G) (h2 : 2 ≤ C.nodes.card) :
    C.travelTime (fun u v ↦ if u = v then 0 else 1) = (C.nodes.card : ℝ) := by
  rw [travelTime_unitOffDiag_eq_const_one,
    ElementaryCycle.travelTime_const_one_eq_card_of_two_le C h2]

/-- Under unit off-diagonal travel times, every singleton cycle has travel time `0`. -/
theorem travelTime_unitOffDiag_eq_zero_of_card_eq_one {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (C : ElementaryCycle G) (h1 : C.nodes.card = 1) :
    C.travelTime (fun u v ↦ if u = v then 0 else 1) = 0 := by
  obtain ⟨c, rfl⟩ := C.exists_rep
  rw [ElementaryCycle.card_nodes_mk] at h1
  rw [travelTime_unitOffDiag_eq_const_one, ElementaryCycle.travelTime_mk,
    PreCycle.symmTravelTime_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h

/-- Under unit off-diagonal travel times, every elementary cycle satisfies
`travelTime ≤ C.nodes.card`. -/
theorem travelTime_unitOffDiag_le_card {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (C : ElementaryCycle G) :
    C.travelTime (fun u v ↦ if u = v then 0 else 1) ≤ (C.nodes.card : ℝ) := by
  rw [travelTime_unitOffDiag_eq_const_one]
  exact ElementaryCycle.travelTime_const_one_le_card C

/-- On a graph on `Fin n`, every elementary cycle is length-feasible under unit off-diagonal
travel times and constant critical time `n`. -/
theorem isLengthFeasible_unitOffDiag_const_card {n : ℕ} (G : SimpleGraph (Fin n))
    (C : ElementaryCycle G) :
    C.IsLengthFeasible (fun u v ↦ if u = v then 0 else 1) (fun _ ↦ (n : ℝ)) := by
  rw [ElementaryCycle.isLengthFeasible_iff_forall_mem]
  intro i _
  have hcard : C.nodes.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ C.nodes
  exact (travelTime_unitOffDiag_le_card G C).trans (Nat.cast_le.mpr hcard)

/-- Under constant unit node weights `π = 1`, `cycleWeight` equals `C.nodes.card`. -/
theorem cycleWeight_const_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (C : ElementaryCycle G) :
    cycleWeight (fun _ ↦ (1 : ℝ)) C = (C.nodes.card : ℝ) := by
  simp [cycleWeight_apply]

/-- Under constant unit node weights `π = 1`, `reducedCost` equals `1 - C.nodes.card`. -/
theorem reducedCost_const_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (C : ElementaryCycle G) :
    reducedCost (fun _ ↦ (1 : ℝ)) C = 1 - (C.nodes.card : ℝ) := by
  rw [reducedCost_eq_one_sub_cycleWeight, cycleWeight_const_one]

private lemma isHamiltonian_fin_iff_equiv {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) :
    G.IsHamiltonian ↔
      ∃ e : Fin n ≃ Fin n,
        ∀ k : Fin n, G.Adj (e k) (e ⟨(k.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
  rw [← SimpleGraph.isHamiltonian_toDigraph_iff (by rw [Fintype.card_fin]; exact hn),
    Digraph.isHamiltonian_iff_exists_equiv (by rw [Fintype.card_fin]; omega)]
  have htr : ∀ {r : ℕ} (hr : r = n),
      (∃ e : Fin r ≃ Fin n,
        ∀ k : Fin r,
          G.toDigraph.Adj (e k) (e ⟨(k.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩)) ↔
      (∃ e : Fin n ≃ Fin n,
        ∀ k : Fin n, G.Adj (e k) (e ⟨(k.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) := by
    rintro r rfl
    simp only [SimpleGraph.toDigraph_adj]
  exact htr (Fintype.card_fin n)

/-- Combinatorial core of the Hamiltonian-cycle reduction: for `3 ≤ n`, a graph `G` on `Fin n` is
Hamiltonian if and only if the unit-data LCPCCP instance `(G, t_unit, q ≡ n, π ≡ 1)` admits a
length-feasible cycle of total weight at least `n`. -/
theorem isHamiltonian_iff_exists_feasibleCycle_unitOffDiag {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) :
    G.IsHamiltonian ↔
      ∃ C : FeasibleCycle G (fun u v ↦ if u = v then 0 else 1) (fun _ ↦ (n : ℝ)),
        (n : ℝ) ≤ cycleWeight (fun _ ↦ (1 : ℝ)) C.1 := by
  rw [isHamiltonian_fin_iff_equiv hn G]
  constructor
  · rintro ⟨e, he⟩
    let c : PreCycle G :=
      { verts := List.ofFn e
        verts_ne_nil := by rw [← List.length_pos_iff, List.length_ofFn]; omega
        nodup := List.nodup_ofFn.mpr e.injective
        adj_cyclic := fun _ k ↦ by
          have hk : k.1 < n := by simpa using k.2
          have hmod : (k.1 + 1) % (List.ofFn e).length = (k.1 + 1) % n := by simp
          simp only [List.getElem_ofFn, hmod]
          exact he ⟨k.1, hk⟩ }
    let C : ElementaryCycle G := ElementaryCycle.mk c
    refine ⟨⟨C, isLengthFeasible_unitOffDiag_const_card G C⟩, ?_⟩
    rw [cycleWeight_const_one, ElementaryCycle.card_nodes_mk]
    simp [c]
  · rintro ⟨⟨C, _⟩, hwt⟩
    rw [cycleWeight_const_one] at hwt
    have hge : n ≤ C.nodes.card := Nat.cast_le.mp hwt
    have hle : C.nodes.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ C.nodes
    have hcard : C.nodes.card = n := le_antisymm hle hge
    obtain ⟨c, rfl⟩ := C.exists_rep
    rw [ElementaryCycle.card_nodes_mk] at hcard
    let f : Fin n → Fin n := fun k ↦ c.verts[k.1]'(by omega)
    have hfinj : Function.Injective f := fun i j hij ↦ by
      have hval : i.1 = j.1 := (List.Nodup.getElem_inj_iff c.nodup).mp hij
      exact Fin.ext hval
    let e : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨e, fun k ↦ ?_⟩
    have hadj := c.adj_cyclic (by omega) ⟨k.1, by omega⟩
    have hmod : (k.1 + 1) % c.verts.length = (k.1 + 1) % n := by rw [hcard]
    simpa only [e, Equiv.ofBijective_apply, f, hmod] using hadj

/-- Sharpness boundary on $K_2 = (\top : \mathrm{SimpleGraph}\,(\mathrm{Fin}\,2))$: $K_2$ is not
Hamiltonian, yet the naive `n = 2` unit-data construction admits the length-feasible 2-cycle
`(0, 1, 0)` of total weight `2 = n`. This justifies restricting the Karp reduction to `3 ≤ n`. -/
theorem k2_unitConstruction_boundary :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsHamiltonian ∧
      ∃ C : FeasibleCycle (⊤ : SimpleGraph (Fin 2)) (fun u v ↦ if u = v then 0 else 1)
          (fun _ ↦ (2 : ℝ)),
        (2 : ℝ) ≤ cycleWeight (fun _ ↦ (1 : ℝ)) C.1 := by
  constructor
  · change ¬ (SimpleGraph.completeGraph (Fin 2)).IsHamiltonian
    rw [SimpleGraph.isHamiltonian_top_iff]
    simp
  · let C : ElementaryCycle (⊤ : SimpleGraph (Fin 2)) :=
      ElementaryCycle.twoCycle (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
    refine ⟨⟨C, isLengthFeasible_unitOffDiag_const_card (⊤ : SimpleGraph (Fin 2)) C⟩, ?_⟩
    rw [cycleWeight_const_one]
    simp [C]

/-! ### 4. Unit-Data Karp Reduction `hcToLCPCCP` and Soundness -/

/-- Unit-data LCPCCP instance attached to a finite simple graph `I = ⟨n, G⟩`: unit off-diagonal
travel times, constant critical time `n`, constant node weight `1`, and threshold `n`. -/
def mkUnitLCPCCP (I : SimpleGraph.FinGraph) : LCPCCPInstance where
  graph := I
  travelTime u v := if u = v then 0 else 1
  critTime _ := I.1
  nodeWeight _ := 1
  threshold := (I.1 : ℤ)

lemma mkUnitLCPCCP_def (I : SimpleGraph.FinGraph) :
    mkUnitLCPCCP I =
      { graph := I
        travelTime := fun u v ↦ if u = v then 0 else 1
        critTime := fun _ ↦ I.1
        nodeWeight := fun _ ↦ 1
        threshold := (I.1 : ℤ) } := by rfl

/-- Fixed well-formed, metric, constant-critical-time NO-instance on the edgeless 3-vertex graph,
used as the target for graphs with fewer than `3` vertices. -/
def noLCPCCPInstance : LCPCCPInstance :=
  mkUnitLCPCCP ⟨3, ⊥⟩

lemma noLCPCCPInstance_def :
    noLCPCCPInstance = mkUnitLCPCCP ⟨3, ⊥⟩ := by rfl

/-- Karp reduction from undirected Hamiltonian Cycle (`Computability.hamiltonianCycleLanguage`) to
metric constant-critical-time LCPCCP (`lcpccpMetricConstLanguage`). -/
def hcToLCPCCP (I : SimpleGraph.FinGraph) : LCPCCPInstance :=
  if 3 ≤ I.1 then mkUnitLCPCCP I else noLCPCCPInstance

lemma hcToLCPCCP_def (I : SimpleGraph.FinGraph) :
    hcToLCPCCP I = if 3 ≤ I.1 then mkUnitLCPCCP I else noLCPCCPInstance := by rfl

private lemma mkUnitLCPCCP_travelTimeReal (I : SimpleGraph.FinGraph) :
    (mkUnitLCPCCP I).travelTimeReal = fun u v ↦ if u = v then 0 else 1 := by
  funext u v
  change ((if u = v then 0 else 1 : ℕ) : ℝ) = if u = v then 0 else 1
  split_ifs <;> simp

private lemma mkUnitLCPCCP_critTimeReal (I : SimpleGraph.FinGraph) :
    (mkUnitLCPCCP I).critTimeReal = fun _ ↦ (I.1 : ℝ) := by
  funext u
  rfl

private lemma mkUnitLCPCCP_nodeWeightReal (I : SimpleGraph.FinGraph) :
    (mkUnitLCPCCP I).nodeWeightReal = fun _ ↦ (1 : ℝ) := by
  funext u
  change ((1 : ℤ) : ℝ) = 1
  norm_num

private lemma mkUnitLCPCCP_isWellFormed {I : SimpleGraph.FinGraph} (hpos : 0 < I.1) :
    (mkUnitLCPCCP I).IsWellFormed := by
  rw [LCPCCPInstance.isWellFormed_iff, mkUnitLCPCCP_def]
  refine ⟨fun u v ↦ ?_, fun u ↦ by simp, fun _ ↦ hpos⟩
  by_cases h : u = v
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma mkUnitLCPCCP_triangle (I : SimpleGraph.FinGraph)
    (u v w : Fin (mkUnitLCPCCP I).graph.1) :
    (mkUnitLCPCCP I).travelTime u w ≤
      (mkUnitLCPCCP I).travelTime u v + (mkUnitLCPCCP I).travelTime v w := by
  change (if u = w then 0 else 1) ≤ (if u = v then 0 else 1) + (if v = w then 0 else 1)
  by_cases h1 : u = w <;> by_cases h2 : u = v <;> by_cases h3 : v = w <;> simp_all

private lemma mkUnitLCPCCP_isMetric (I : SimpleGraph.FinGraph) :
    (mkUnitLCPCCP I).IsMetric :=
  fun u v w _ _ _ ↦ mkUnitLCPCCP_triangle I u v w

private lemma mkUnitLCPCCP_hasConstantCritTime (I : SimpleGraph.FinGraph) :
    (mkUnitLCPCCP I).HasConstantCritTime := by
  rw [LCPCCPInstance.hasConstantCritTime_iff, mkUnitLCPCCP_def]
  intro _ _; rfl

private lemma mkUnitLCPCCP_hasCycle_iff {I : SimpleGraph.FinGraph} (h3 : 3 ≤ I.1) :
    (mkUnitLCPCCP I).HasCycleOfWeightAtLeast ↔ I.2.IsHamiltonian := by
  rw [LCPCCPInstance.hasCycleOfWeightAtLeast_iff, mkUnitLCPCCP_travelTimeReal,
    mkUnitLCPCCP_critTimeReal, mkUnitLCPCCP_nodeWeightReal]
  have hthresh : ((mkUnitLCPCCP I).threshold : ℝ) = (I.1 : ℝ) := by
    rw [mkUnitLCPCCP_def]; norm_cast
  rw [hthresh]
  exact (isHamiltonian_iff_exists_feasibleCycle_unitOffDiag h3 I.2).symm

/-- Every reduced instance `hcToLCPCCP I` is well-formed. -/
theorem hcToLCPCCP_isWellFormed (I : SimpleGraph.FinGraph) :
    (hcToLCPCCP I).IsWellFormed := by
  rw [hcToLCPCCP_def]
  split_ifs with h3
  · exact mkUnitLCPCCP_isWellFormed (by omega)
  · rw [noLCPCCPInstance_def]
    exact mkUnitLCPCCP_isWellFormed (by decide : 0 < (⟨3, ⊥⟩ : SimpleGraph.FinGraph).1)

/-- Every reduced instance `hcToLCPCCP I` satisfies the global triangle inequality on all vertex
triples. -/
theorem hcToLCPCCP_triangle (I : SimpleGraph.FinGraph) (u v w : Fin (hcToLCPCCP I).graph.1) :
    (hcToLCPCCP I).travelTime u w ≤
      (hcToLCPCCP I).travelTime u v + (hcToLCPCCP I).travelTime v w := by
  by_cases h3 : 3 ≤ I.1
  · have heq : hcToLCPCCP I = mkUnitLCPCCP I := by
      rw [hcToLCPCCP_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd h3 h
    revert u v w
    rw [heq]
    exact mkUnitLCPCCP_triangle I
  · have heq : hcToLCPCCP I = mkUnitLCPCCP ⟨3, ⊥⟩ := by
      rw [hcToLCPCCP_def, noLCPCCPInstance_def]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h h3
    revert u v w
    rw [heq]
    exact mkUnitLCPCCP_triangle ⟨3, ⊥⟩

/-- Every reduced instance `hcToLCPCCP I` is metric. -/
theorem hcToLCPCCP_isMetric (I : SimpleGraph.FinGraph) :
    (hcToLCPCCP I).IsMetric :=
  fun u v w _ _ _ ↦ hcToLCPCCP_triangle I u v w

/-- Every reduced instance `hcToLCPCCP I` has constant critical times. -/
theorem hcToLCPCCP_hasConstantCritTime (I : SimpleGraph.FinGraph) :
    (hcToLCPCCP I).HasConstantCritTime := by
  rw [hcToLCPCCP_def]
  split_ifs
  · exact mkUnitLCPCCP_hasConstantCritTime I
  · rw [noLCPCCPInstance_def]
    exact mkUnitLCPCCP_hasConstantCritTime ⟨3, ⊥⟩

/-- Exact Karp soundness for the metric, constant-critical-time LCPCCP language. -/
theorem hcToLCPCCP_mem_metricConst_iff (I : SimpleGraph.FinGraph) :
    hcToLCPCCP I ∈ lcpccpMetricConstLanguage ↔ I ∈ Computability.hamiltonianCycleLanguage := by
  rw [mem_lcpccpMetricConstLanguage_iff, Computability.mem_hamiltonianCycleLanguage_iff]
  have hwf := hcToLCPCCP_isWellFormed I
  have hmet := hcToLCPCCP_isMetric I
  have hconst := hcToLCPCCP_hasConstantCritTime I
  simp only [hwf, hmet, hconst, true_and]
  by_cases h3 : 3 ≤ I.1
  · rw [hcToLCPCCP_def, ite_eq_left_iff.mpr fun h ↦ absurd h3 h, mkUnitLCPCCP_hasCycle_iff h3]
    simp [h3]
  · rw [hcToLCPCCP_def, ite_eq_right_iff.mpr fun h ↦ absurd h h3, noLCPCCPInstance_def,
      mkUnitLCPCCP_hasCycle_iff (by decide : 3 ≤ (⟨3, ⊥⟩ : SimpleGraph.FinGraph).1)]
    have hno : ¬ (⊥ : SimpleGraph (Fin 3)).IsHamiltonian := fun hham ↦ by
      obtain ⟨e, he⟩ := (isHamiltonian_fin_iff_equiv le_rfl (⊥ : SimpleGraph (Fin 3))).mp hham
      exact he 0
    simp [h3, hno]

/-- Exact Karp soundness for the general LCPCCP language. -/
theorem hcToLCPCCP_mem_lcpccp_iff (I : SimpleGraph.FinGraph) :
    hcToLCPCCP I ∈ lcpccpLanguage ↔ I ∈ Computability.hamiltonianCycleLanguage := by
  rw [mem_lcpccpLanguage_iff, ← hcToLCPCCP_mem_metricConst_iff I,
    mem_lcpccpMetricConstLanguage_iff]
  exact ⟨fun ⟨hwf, hc⟩ ↦ ⟨hwf, hcToLCPCCP_isMetric I, hcToLCPCCP_hasConstantCritTime I, hc⟩,
    fun ⟨hwf, _, _, hc⟩ ↦ ⟨hwf, hc⟩⟩

/-! ### 5. Polynomial-Time Computability and Strong NP-Hardness (Theorem 1) -/

section PolyTimeCombinators
open Computability

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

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

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma computableInPolyTime_finGraph_card :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]
      rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma range_flatMap_unitTravel (n : ℕ) :
    ((List.range (n * n)).flatMap fun k ↦
        if decide (k / n = k % n) then [false] else [true, false]) =
      encodeUnaryNatList
        ((List.finRange n).flatMap fun u ↦
          (List.finRange n).map fun v ↦ if u = v then 0 else 1) := by
  have h1 :
      encodeUnaryNatList
        ((List.finRange n).flatMap fun u ↦
          (List.finRange n).map fun v ↦ if u = v then 0 else 1) =
      ((List.range n).flatMap fun u ↦
        (List.range n).flatMap fun v ↦
          if decide (u = v) then [false] else [true, false]) := by
    rw [encodeUnaryNatList_def, List.flatMap_assoc]
    have hrange : List.range n = (List.finRange n).map Fin.val := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
    conv_rhs => rw [hrange, List.flatMap_map]
    refine List.flatMap_congr fun u _ ↦ ?_
    rw [List.flatMap_map, List.flatMap_map]
    refine List.flatMap_congr fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp [encodeUnaryNat_def]
    · have hne : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
      simp [huv, hne, encodeUnaryNat_def]
  rw [h1]
  have hsplit : ∀ m : ℕ,
      (List.range (m * n)).flatMap (fun k ↦
          if decide (k / n = k % n) then [false] else [true, false]) =
      (List.range m).flatMap (fun u ↦
        (List.range n).flatMap fun v ↦
          if decide (u = v) then [false] else [true, false]) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_one_mul, List.range_add, List.flatMap_append, ih, List.range_succ,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 1
      rw [List.flatMap_map]
      refine List.flatMap_congr fun v hv ↦ ?_
      have hv_lt : v < n := List.mem_range.mp hv
      have hpos : 0 < n := Nat.zero_lt_of_lt hv_lt
      have hdiv : (m * n + v) / n = m := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hv_lt, zero_add]
      have hmod : (m * n + v) % n = v := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv_lt]
      simp [hdiv, hmod]
  exact hsplit n

private lemma flatMap_const_eq_of_length_eq {α β γ : Type*} {l₁ : List α} {l₂ : List β}
    (h : l₁.length = l₂.length) (c : List γ) :
    l₁.flatMap (fun _ ↦ c) = l₂.flatMap (fun _ ↦ c) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons _ _ ih =>
    cases l₂ with
    | nil => simp at h
    | cons _ _ => simp [ih (Nat.succ.inj h)]

private lemma range_flatMap_constCrit (n : ℕ) :
    ((List.range n).flatMap fun _ ↦ encodeUnaryNat n) =
      encodeUnaryNatList ((List.finRange n).map fun _ : Fin n ↦ n) := by
  rw [encodeUnaryNatList_def, List.flatMap_map]
  exact flatMap_const_eq_of_length_eq (by simp) _

private lemma range_flatMap_constWeight (n : ℕ) :
    ((List.range n).flatMap fun _ ↦ [false, true, false]) =
      ((List.finRange n).map fun _ : Fin n ↦ (1 : ℤ)).flatMap encodeUnaryInt := by
  have henc1 : encodeUnaryInt (1 : ℤ) = [false, true, false] := by
    simp [encodeUnaryInt_def, encodeUnaryNat_def]
  rw [List.flatMap_map]
  simp only [henc1]
  exact flatMap_const_eq_of_length_eq (by simp) _

private lemma computableInPolyTime_mkUnitLCPCCP :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeUnaryLCPCCP mkUnitLCPCCP := by
  let eid := (id : List Bool → List Bool)
  let enc := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  have hn0 : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
    computableInPolyTime_finGraph_card
  have hChunk1 : ComputableInPolyTime SimpleGraph.encodeFinGraph eid
      (fun I ↦ encodeUnaryNat I.1) :=
    hn0.comp computableInPolyTime_encodeUnaryNat
  have hChunk2 : ComputableInPolyTime SimpleGraph.encodeFinGraph eid
      (fun I ↦ SimpleGraph.encodeFinGraph I) :=
    (computableInPolyTime_id eid).reencode fun _ ↦ rfl
  have hn : ComputableInPolyTime enc unaryUnit (fun q : SimpleGraph.FinGraph × ℕ ↦ q.1.1) :=
    pfst.comp hn0
  have hk : ComputableInPolyTime enc unaryUnit (fun q : SimpleGraph.FinGraph × ℕ ↦ q.2) := psnd
  have hTravelStep : ComputableInPolyTime enc eid
      (fun q : SimpleGraph.FinGraph × ℕ ↦
        if decide (q.2 / q.1.1 = q.2 % q.1.1) then [false] else [true, false]) :=
    ComputableInPolyTime.ite (peq (pdiv hk hn) (pmod hk hn))
      (pconst (eb := eid) [false]) (pconst (eb := eid) [true, false])
  have hChunk3 := (pmul hn0 hn0).build_flatMap_bool hTravelStep
  have hChunk4 := hn0.build_flatMap_bool (pfst.comp hChunk1)
  have hChunk5 := hn0.build_flatMap_bool (pconst (ea := enc) (eb := eid) [false, true, false])
  have hChunk6 : ComputableInPolyTime SimpleGraph.encodeFinGraph eid
      (fun I ↦ false :: encodeUnaryNat I.1) :=
    ((pconst (eb := encodeBool) false).prodMk hChunk1).comp computableInPolyTime_list_cons
  have hAll := papp (papp (papp (papp (papp hChunk1 hChunk2) hChunk3) hChunk4) hChunk5) hChunk6
  refine hAll.of_encode_eq fun I ↦ ?_
  rw [encodeUnaryLCPCCP_def, mkUnitLCPCCP_def]
  simp only [LCPCCPInstance.travelTimeList_def, LCPCCPInstance.critTimeList_def,
    LCPCCPInstance.nodeWeightList_def, Function.comp_apply]
  rw [range_flatMap_unitTravel I.1, range_flatMap_constCrit I.1, range_flatMap_constWeight I.1]
  have hthresh : encodeUnaryInt (I.1 : ℤ) = false :: encodeUnaryNat I.1 := by
    simp [encodeUnaryInt_def]
  rw [hthresh]

end PolyTimeCombinators

/-- The Hamiltonian-cycle reduction `hcToLCPCCP` is computable in polynomial time from
`SimpleGraph.encodeFinGraph` to the unary encoding `encodeUnaryLCPCCP`. -/
theorem computableInPolyTime_hcToLCPCCP :
    Computability.ComputableInPolyTime SimpleGraph.encodeFinGraph encodeUnaryLCPCCP hcToLCPCCP := by
  refine (Computability.ComputableInPolyTime.ite
    (ple (pconst 3) computableInPolyTime_finGraph_card)
    computableInPolyTime_mkUnitLCPCCP
    (pconst (eb := encodeUnaryLCPCCP) noLCPCCPInstance)).of_eq fun I ↦ ?_
  rw [hcToLCPCCP_def]
  by_cases h3 : 3 ≤ I.1 <;> simp [h3]

/-- Polynomial-time many-one reduction from undirected Hamiltonian Cycle to metric,
constant-critical-time LCPCCP under the unary encoding `encodeUnaryLCPCCP`. -/
theorem polyTimeManyOneReducible_hamiltonianCycle_lcpccpMetricConst :
    Computability.PolyTimeManyOneReducible SimpleGraph.encodeFinGraph encodeUnaryLCPCCP
      Computability.hamiltonianCycleLanguage lcpccpMetricConstLanguage :=
  Computability.polyTimeManyOneReducible_iff.mpr
    ⟨hcToLCPCCP, computableInPolyTime_hcToLCPCCP, fun I ↦ (hcToLCPCCP_mem_metricConst_iff I).symm⟩

/-- Polynomial-time many-one reduction from canonical 3-SAT to metric, constant-critical-time LCPCCP
under the unary encoding `encodeUnaryLCPCCP`. -/
theorem polyTimeManyOneReducible_threeSAT_lcpccpMetricConst :
    Computability.PolyTimeManyOneReducible Computability.encodeThreeSAT encodeUnaryLCPCCP
      Computability.threeSATLanguage lcpccpMetricConstLanguage :=
  Computability.polyTimeManyOneReducible_threeSAT_hamiltonianCycle.trans
    polyTimeManyOneReducible_hamiltonianCycle_lcpccpMetricConst

/-- Metric, constant-critical-time LCPCCP is unconditionally strongly $\mathrm{NP}$-hard under the
unary encoding `encodeUnaryLCPCCP`. -/
theorem lcpccpMetricConstLanguage_isStronglyNPHard :
    Computability.IsStronglyNPHard encodeUnaryLCPCCP lcpccpMetricConstLanguage :=
  Computability.IsStronglyNPHard.of_threeSAT_reducible
    polyTimeManyOneReducible_threeSAT_lcpccpMetricConst

/-- General LCPCCP is unconditionally strongly $\mathrm{NP}$-hard under the unary encoding
`encodeUnaryLCPCCP`. -/
theorem lcpccpLanguage_isStronglyNPHard :
    Computability.IsStronglyNPHard encodeUnaryLCPCCP lcpccpLanguage := by
  have hred : Computability.PolyTimeManyOneReducible SimpleGraph.encodeFinGraph encodeUnaryLCPCCP
      Computability.hamiltonianCycleLanguage lcpccpLanguage :=
    Computability.polyTimeManyOneReducible_iff.mpr
      ⟨hcToLCPCCP, computableInPolyTime_hcToLCPCCP, fun I ↦ (hcToLCPCCP_mem_lcpccp_iff I).symm⟩
  exact Computability.IsStronglyNPHard.of_threeSAT_reducible
    (Computability.polyTimeManyOneReducible_threeSAT_hamiltonianCycle.trans hred)

/-! ### 6. Concrete Non-Vacuity Witnesses -/

/-- Concrete positive witness: reducing the triangle graph `K₃` produces a member of
`lcpccpMetricConstLanguage`. -/
theorem hcToLCPCCP_triangle_mem_metricConst :
    hcToLCPCCP Computability.hcTriangleFinGraph ∈ lcpccpMetricConstLanguage :=
  (hcToLCPCCP_mem_metricConst_iff Computability.hcTriangleFinGraph).mpr
    Computability.hcTriangleFinGraph_mem_hamiltonianCycleLanguage

/-- Concrete negative witness: reducing the edgeless 3-vertex graph produces a well-formed, metric,
constant-critical-time non-member of `lcpccpMetricConstLanguage`. -/
theorem hcToLCPCCP_empty_not_mem_metricConst :
    hcToLCPCCP Computability.emptyThreeFinGraph ∉ lcpccpMetricConstLanguage :=
  fun h ↦ Computability.emptyThreeFinGraph_not_mem_hamiltonianCycleLanguage
    ((hcToLCPCCP_mem_metricConst_iff Computability.emptyThreeFinGraph).mp h)

/-- Non-vacuity: `lcpccpMetricConstLanguage` admits explicit well-formed, metric,
constant-critical-time yes- and no-instances. -/
theorem exists_mem_and_not_mem_lcpccpMetricConstLanguage :
    ∃ I₁ I₂ : LCPCCPInstance,
      I₁.IsWellFormed ∧ I₁.IsMetric ∧ I₁.HasConstantCritTime ∧
      I₂.IsWellFormed ∧ I₂.IsMetric ∧ I₂.HasConstantCritTime ∧
      I₁ ∈ lcpccpMetricConstLanguage ∧ I₂ ∉ lcpccpMetricConstLanguage :=
  ⟨hcToLCPCCP Computability.hcTriangleFinGraph, hcToLCPCCP Computability.emptyThreeFinGraph,
    hcToLCPCCP_isWellFormed _, hcToLCPCCP_isMetric _, hcToLCPCCP_hasConstantCritTime _,
    hcToLCPCCP_isWellFormed _, hcToLCPCCP_isMetric _, hcToLCPCCP_hasConstantCritTime _,
    hcToLCPCCP_triangle_mem_metricConst, hcToLCPCCP_empty_not_mem_metricConst⟩

end Papers.arxiv_2607_15837
