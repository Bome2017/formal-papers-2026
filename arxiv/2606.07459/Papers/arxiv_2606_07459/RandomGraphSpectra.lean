module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Steier, "Adjacency Spectral Radius
   Under Laplacian Sparsification: Deterministic and Probabilistic Bounds",
   arXiv:2606.07459 (v1), https://arxiv.org/abs/2606.07459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Papers.arxiv_2606_07459.MatrixConcentration
public import Papers.arxiv_2606_07459.SparsifierDefs

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Inhomogeneous Random Graph Concentration, Balanced SBM Model, and Population Spectrum

This module defines the balanced `k`-community Stochastic Block Model (`balancedSBMMeasure`,
`balancedSBMFin`), population adjacency matrices and degrees (`popAdjMatrix`, `popDegree`,
`sbmPopLambda1`, `sbmPopLambda2`), product-Bernoulli coupling (`edgeBoolMeasure`, `graphOfBool`),
and Matrix/Scalar Bernstein concentration bounds on `SimpleGraph.inhomogeneousRandomMeasure`
together with deterministic connectivity and population spectral-gap transfer lemmas, supporting
`\label{cor:er}`, and `\label{cor:sbm}` in Joshua Steier, *Adjacency
Spectral Radius Under Laplacian Sparsification: Deterministic and Probabilistic Bounds*
(`arXiv:2606.07459v1`).

## Main declarations

- **Balanced SBM & population adjacency operators**: `balancedSBMEdgeProb`, `balancedSBMMeasure`,
  `IsBalancedPartition`, `balancedSBMFin`, `balancedSBMMeasure_unit_eq_binomialRandom`,
  `popAdjMatrix`, `popDegree`, `sbmPopLambda1`, `sbmPopLambda2`.
- **Inhomogeneous spectral & degree concentration**:
  `inhomogeneous_opNorm_sub_popAdjMatrix_probReal_le`,
  `inhomogeneous_degree_sub_popDegree_probReal_le`,
  `connected_of_min_degree_gt_opNorm`, `balanced_sbm_connected_of_intra_and_opNorm`,
  `maxEigenvalue_popAdjMatrix_sbm`, `adjSpectralRadius_and_gap_of_pop_bounds`.

## Source correspondence

- `\label{cor:er}` (properties (i)–(iii) in the proof), and
  `\label{cor:sbm}`: `balancedSBMEdgeProb`, `balancedSBMMeasure`, `IsBalancedPartition`,
  `balancedSBMFin`, `inhomogeneous_opNorm_sub_popAdjMatrix_probReal_le`,
  `inhomogeneous_degree_sub_popDegree_probReal_le`, `connected_of_min_degree_gt_opNorm`,
  `balanced_sbm_connected_of_intra_and_opNorm`, `sbm_popDegree_eq`,
  `maxEigenvalue_popAdjMatrix_sbm`, `adjSpectralRadius_and_gap_of_pop_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_07459

/-! ### 1. Balanced Stochastic Block Model and Population Adjacency Matrices -/

section BalancedSBMDefs

/-- Edge-probability kernel of a stochastic block model with vertex-community assignment
`comm : V → κ`, intra-community edge probability `p`, and inter-community edge probability `r`. -/
def balancedSBMEdgeProb {V κ : Type*} (comm : V → κ) (p r : unitInterval) :
    Sym2 V → unitInterval :=
  Sym2.lift ⟨fun u v ↦ let _ := Classical.decEq κ; if comm u = comm v then p else r, fun u v ↦ by
    classical
    change (if comm u = comm v then p else r) = if comm v = comm u then p else r
    simp only [eq_comm]⟩

theorem balancedSBMEdgeProb_def {V κ : Type*} [DecidableEq κ] (comm : V → κ)
    (p r : unitInterval) (u v : V) :
    balancedSBMEdgeProb comm p r s(u, v) = if comm u = comm v then p else r := by
  dsimp [balancedSBMEdgeProb]; split_ifs <;> rfl

@[simp, grind =] theorem balancedSBMEdgeProb_apply_of_eq {V κ : Type*} {comm : V → κ}
    (p r : unitInterval) {u v : V} (h : comm u = comm v) :
    balancedSBMEdgeProb comm p r s(u, v) = p := by
  classical rw [balancedSBMEdgeProb_def, ite_eq_left_iff.mpr fun hne ↦ absurd h hne]

@[simp, grind =] theorem balancedSBMEdgeProb_apply_of_ne {V κ : Type*} {comm : V → κ}
    (p r : unitInterval) {u v : V} (h : comm u ≠ comm v) :
    balancedSBMEdgeProb comm p r s(u, v) = r := by
  classical rw [balancedSBMEdgeProb_def, ite_eq_right_iff.mpr fun heq ↦ absurd heq h]

@[simp] theorem balancedSBMEdgeProb_unit (V : Type*) (p r : unitInterval) :
    balancedSBMEdgeProb (fun _ : V ↦ ()) p r = fun _ ↦ p := by
  ext e; induction e using Sym2.ind with | _ u v => simp

/-- Canonical probability measure on `SimpleGraph V` for a stochastic block model with community
assignment `comm : V → κ`, intra-community probability `p`, and inter-community probability `r`. -/
def balancedSBMMeasure (V : Type*) [Fintype V] {κ : Type*} (comm : V → κ)
    (p r : unitInterval) : Measure (SimpleGraph V) :=
  SimpleGraph.inhomogeneousRandomMeasure V (balancedSBMEdgeProb comm p r)

theorem balancedSBMMeasure_def (V : Type*) [Fintype V] {κ : Type*} (comm : V → κ)
    (p r : unitInterval) :
    balancedSBMMeasure V comm p r =
      SimpleGraph.inhomogeneousRandomMeasure V (balancedSBMEdgeProb comm p r) := by rfl

/-- `balancedSBMMeasure V comm p r` is a probability measure on `SimpleGraph V`. -/
instance instIsProbabilityMeasureBalancedSBMMeasure (V : Type*) [Fintype V] {κ : Type*}
    (comm : V → κ) (p r : unitInterval) :
    IsProbabilityMeasure (balancedSBMMeasure V comm p r) := by
  rw [balancedSBMMeasure_def]; infer_instance

/-- One-community (`κ = Unit`) reduction of `balancedSBMMeasure` to the homogeneous Erdős–Rényi
measure `SimpleGraph.binomialRandom V p`. -/
theorem balancedSBMMeasure_unit_eq_binomialRandom (V : Type*) [Fintype V] (p r : unitInterval) :
    balancedSBMMeasure V (fun _ : V ↦ ()) p r = SimpleGraph.binomialRandom V p := by
  rw [balancedSBMMeasure_def, balancedSBMEdgeProb_unit,
    SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom]

/-- A community assignment `comm : V → κ` forms a balanced partition of block size `m` if every
community fiber `{v : V | comm v = c}` has cardinality `m`. -/
def IsBalancedPartition {V κ : Type*} [Fintype V] (comm : V → κ) (m : ℕ) : Prop :=
  ∀ c : κ, (let _ := Classical.decEq κ; (Finset.univ.filter fun v : V ↦ comm v = c).card) = m

theorem isBalancedPartition_def {V κ : Type*} [Fintype V] (comm : V → κ) (m : ℕ) :
    IsBalancedPartition comm m ↔ ∀ c : κ,
      (let _ := Classical.decEq κ; (Finset.univ.filter fun v : V ↦ comm v = c).card) = m := Iff.rfl

@[simp, grind =] theorem isBalancedPartition_iff {V κ : Type*} [Fintype V] [DecidableEq κ]
    (comm : V → κ) (m : ℕ) :
    IsBalancedPartition comm m ↔ ∀ c : κ, (Finset.univ.filter fun v : V ↦ comm v = c).card = m := by
  rw [isBalancedPartition_def]; refine forall_congr' fun c ↦ ?_
  have hs : (@Finset.filter V (fun v ↦ comm v = c) (Classical.decPred _) Finset.univ).card =
      (Finset.univ.filter fun v : V ↦ comm v = c).card := by
    congr 1; ext v; simp
  rw [hs]

/-- Under `IsBalancedPartition comm m`, `Fintype.card V = Fintype.card κ * m`. -/
theorem card_eq_mul_of_isBalancedPartition {V κ : Type*} [Fintype V] [Fintype κ]
    {comm : V → κ} {m : ℕ} (hbal : IsBalancedPartition comm m) :
    Fintype.card V = Fintype.card κ * m := by
  classical
  rw [← Finset.card_univ]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := comm) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [hfib]
  simp_rw [(isBalancedPartition_iff comm m).mp hbal, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

/-- The trivial single-community map `fun _ : V ↦ ()` is balanced of block size `Fintype.card V`. -/
theorem isBalancedPartition_unit (V : Type*) [Fintype V] :
    IsBalancedPartition (fun _ : V ↦ ()) (Fintype.card V) := by
  rw [isBalancedPartition_iff]; intro ⟨⟩; simp

/-- The first projection `Prod.fst : Fin k × Fin m → Fin k` is balanced of block size `m`. -/
theorem isBalancedPartition_prod_fst (k m : ℕ) :
    IsBalancedPartition (Prod.fst : Fin k × Fin m → Fin k) m := by
  rw [isBalancedPartition_iff]; intro c
  have heq : (Finset.univ.filter fun v : Fin k × Fin m ↦ v.1 = c) =
      ({c} : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin m)) := by
    ext ⟨a, b⟩; simp [eq_comm]
  rw [heq, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ, Fintype.card_fin]

/-- Canonical balanced `k`-community Stochastic Block Model measure on `Fin k × Fin m`. -/
def balancedSBMFin (k m : ℕ) (p r : unitInterval) : Measure (SimpleGraph (Fin k × Fin m)) :=
  balancedSBMMeasure (Fin k × Fin m) Prod.fst p r

theorem balancedSBMFin_def (k m : ℕ) (p r : unitInterval) :
    balancedSBMFin k m p r = balancedSBMMeasure (Fin k × Fin m) Prod.fst p r := by rfl

/-- `balancedSBMFin k m p r` is a probability measure. -/
instance instIsProbabilityMeasureBalancedSBMFin (k m : ℕ) (p r : unitInterval) :
    IsProbabilityMeasure (balancedSBMFin k m p r) := by rw [balancedSBMFin_def]; infer_instance

/-- Population (expected) loopless adjacency matrix $\bar{A} = \mathbb{E}[A_G]$ associated to an
edge-probability kernel `p : Sym2 V → unitInterval`. -/
def popAdjMatrix {V : Type*} (p : Sym2 V → unitInterval) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ let _ := Classical.decEq V; if u = v then 0 else (p s(u, v) : ℝ)

theorem popAdjMatrix_def {V : Type*} [DecidableEq V] (p : Sym2 V → unitInterval) :
    popAdjMatrix p = Matrix.of fun u v ↦ if u = v then 0 else (p s(u, v) : ℝ) := by
  ext u v; dsimp [popAdjMatrix]; split_ifs <;> rfl

@[simp, grind =] theorem popAdjMatrix_apply_same {V : Type*} (p : Sym2 V → unitInterval) (v : V) :
    popAdjMatrix p v v = 0 := by classical rw [popAdjMatrix_def]; simp

@[simp, grind =] theorem popAdjMatrix_apply_of_ne {V : Type*} (p : Sym2 V → unitInterval)
    {u v : V} (h : u ≠ v) : popAdjMatrix p u v = (p s(u, v) : ℝ) := by
  classical rw [popAdjMatrix_def]; simp [h]

/-- `popAdjMatrix p` is symmetric for every `p : Sym2 V → unitInterval`. -/
theorem isSymm_popAdjMatrix {V : Type*} (p : Sym2 V → unitInterval) : (popAdjMatrix p).IsSymm := by
  classical
  ext u v; rw [Matrix.transpose_apply]; by_cases huv : u = v
  · subst huv; simp
  · rw [popAdjMatrix_apply_of_ne p huv, popAdjMatrix_apply_of_ne p (Ne.symm huv), Sym2.eq_swap]

/-- `popAdjMatrix p` is Hermitian for every `p : Sym2 V → unitInterval`. -/
theorem isHermitian_popAdjMatrix {V : Type*} (p : Sym2 V → unitInterval) :
    (popAdjMatrix p).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (isSymm_popAdjMatrix p)

/-- Population expected degree $\bar{d}_v = \sum_{u \neq v} p_{\{v, u\}}$ of vertex `v`. -/
def popDegree {V : Type*} [Fintype V] (p : Sym2 V → unitInterval) (v : V) : ℝ :=
  let _ := Classical.decEq V; ∑ u ∈ Finset.univ.erase v, (p s(v, u) : ℝ)

theorem popDegree_def {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (v : V) :
    popDegree p v = ∑ u ∈ Finset.univ.erase v, (p s(v, u) : ℝ) := by
  dsimp [popDegree]; congr 1; ext u; simp

@[simp, grind =] theorem popAdjMatrix_mulVec_one {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (v : V) :
    (popAdjMatrix p *ᵥ (1 : V → ℝ)) v = popDegree p v := by
  classical
  rw [popDegree_def, Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
  simp only [Pi.one_apply, mul_one, popAdjMatrix_apply_same, zero_add]
  exact Finset.sum_congr rfl fun u hu ↦
    popAdjMatrix_apply_of_ne p (Finset.ne_of_mem_erase hu).symm

end BalancedSBMDefs

/-! ### 2. Product-Bernoulli Coupling and Concentration on `inhomogeneousRandomMeasure` -/

section InhomogeneousConcentration

/-- Probability mass function on `Bool` with `true`-probability `q : unitInterval`. -/
@[expose] def bernoulliUnitPMF (q : unitInterval) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal (q : ℝ) else ENNReal.ofReal (1 - (q : ℝ)))
    (by
      rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add q.2.1 (sub_nonneg.mpr q.2.2), add_sub_cancel, ENNReal.ofReal_one])

theorem bernoulliUnitPMF_apply_true (q : unitInterval) :
    bernoulliUnitPMF q true = ENNReal.ofReal (q : ℝ) := by simp [bernoulliUnitPMF]

theorem bernoulliUnitPMF_apply_false (q : unitInterval) :
    bernoulliUnitPMF q false = ENNReal.ofReal (1 - (q : ℝ)) := by simp [bernoulliUnitPMF]

theorem integral_bernoulliUnitPMF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (q : unitInterval) (f : Bool → E) :
    ∫ b, f b ∂(bernoulliUnitPMF q).toMeasure = (q : ℝ) • f true + (1 - (q : ℝ)) • f false := by
  rw [PMF.integral_eq_sum, Fintype.sum_bool, bernoulliUnitPMF_apply_true,
    bernoulliUnitPMF_apply_false, ENNReal.toReal_ofReal q.2.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr q.2.2)]

theorem integral_centered_bernoulliUnitPMF (q : unitInterval) :
    ∫ b, ((if b then (1 : ℝ) else 0) - (q : ℝ)) ∂(bernoulliUnitPMF q).toMeasure = 0 := by
  rw [integral_bernoulliUnitPMF]; simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul]; ring

theorem integral_sq_centered_bernoulliUnitPMF_le (q : unitInterval) :
    ∫ b, ((if b then (1 : ℝ) else 0) - (q : ℝ)) ^ 2 ∂(bernoulliUnitPMF q).toMeasure ≤ (q : ℝ) := by
  rw [integral_bernoulliUnitPMF]; simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  nlinarith [q.2.1, q.2.2, sq_nonneg (q : ℝ)]

theorem abs_centered_bernoulli_le_one (q : unitInterval) (b : Bool) :
    |(if b then (1 : ℝ) else 0) - (q : ℝ)| ≤ 1 := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg q.2.1]; exact q.2.2
  · simp only [↓reduceIte, abs_of_nonneg (sub_nonneg.mpr q.2.2)]; linarith [q.2.1]

/-- Finite index subtype of unordered pairs of distinct vertices in `V`. -/
abbrev EdgeIdx (V : Type*) [Fintype V] [DecidableEq V] :=
  ↥(SimpleGraph.nonDiagSym2Finset V)

/-- Product Bernoulli probability measure on edge indicator configurations `EdgeIdx V → Bool`. -/
@[expose] def edgeBoolMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) : Measure (EdgeIdx V → Bool) :=
  Measure.pi fun e : EdgeIdx V ↦ (bernoulliUnitPMF (p e.1)).toMeasure

theorem edgeBoolMeasure_def {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    edgeBoolMeasure p = Measure.pi fun e : EdgeIdx V ↦ (bernoulliUnitPMF (p e.1)).toMeasure := by
  rfl

/-- `edgeBoolMeasure p` is a probability measure. -/
instance instIsProbabilityMeasureEdgeBoolMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) : IsProbabilityMeasure (edgeBoolMeasure p) := by
  dsimp [edgeBoolMeasure]; infer_instance

/-- Simple graph on `V` realized by a Boolean edge-indicator configuration `ω`. -/
@[expose] def graphOfBool {V : Type*} [Fintype V] [DecidableEq V]
    (ω : EdgeIdx V → Bool) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ h : e ∈ SimpleGraph.nonDiagSym2Finset V, ω ⟨e, h⟩ = true}

theorem graphOfBool_adj {V : Type*} [Fintype V] [DecidableEq V]
    (ω : EdgeIdx V → Bool) {u v : V} :
    (graphOfBool ω).Adj u v ↔
      ∃ h : s(u, v) ∈ SimpleGraph.nonDiagSym2Finset V, ω ⟨s(u, v), h⟩ = true := by
  rw [graphOfBool, SimpleGraph.fromEdgeSet_adj]; simp only [Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.1, fun ⟨h, hω⟩ ↦
    ⟨⟨h, hω⟩, Sym2.mk_isDiag_iff.not.mp (SimpleGraph.mem_nonDiagSym2Finset_iff.mp h)⟩⟩

private lemma mem_edgeSet_graphOfBool {V : Type*} [Fintype V] [DecidableEq V]
    (ω : EdgeIdx V → Bool) (e : EdgeIdx V) : e.1 ∈ (graphOfBool ω).edgeSet ↔ ω e = true := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with
  | _ u v => rw [SimpleGraph.mem_edgeSet, graphOfBool_adj]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨he, h⟩⟩

private lemma measurable_graphOfBool {V : Type*} [Fintype V] [DecidableEq V] :
    Measurable (graphOfBool (V := V)) := measurable_of_finite _

theorem map_edgeBoolMeasure_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    (edgeBoolMeasure p).map graphOfBool = SimpleGraph.inhomogeneousRandomMeasure V p := by
  ext A; have hfin : A.Finite := Set.toFinite A
  rw [(Set.Finite.coe_toFinset hfin).symm, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [Measure.map_apply measurable_graphOfBool (MeasurableSet.singleton G),
    SimpleGraph.inhomogeneousRandomMeasure_singleton]
  classical
  let ωG : EdgeIdx V → Bool := fun e ↦ decide (e.1 ∈ G.edgeSet)
  have hpre : graphOfBool ⁻¹' {G} = {ωG} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff]; constructor
    · rintro rfl; ext e; simp only [ωG, mem_edgeSet_graphOfBool]; cases ω e <;> simp
    · rintro rfl; ext u v; by_cases huv : u = v
      · subst huv; simp
      · have he : s(u, v) ∈ SimpleGraph.nonDiagSym2Finset V :=
          SimpleGraph.mem_nonDiagSym2Finset_iff.mpr (Sym2.mk_isDiag_iff.not.mpr huv)
        rw [graphOfBool_adj]; simp [he, ωG, SimpleGraph.mem_edgeSet]
  have hsing : ({ωG} : Set (EdgeIdx V → Bool)) = Set.univ.pi fun e ↦ {ωG e} := by
    ext ω; simp [funext_iff]
  rw [hpre, hsing, edgeBoolMeasure, Measure.pi_pi]
  have hfac : ∀ e : EdgeIdx V, (bernoulliUnitPMF (p e.1)).toMeasure {ωG e} =
      ENNReal.ofReal (if e.1 ∈ G.edgeSet then (p e.1 : ℝ) else 1 - (p e.1 : ℝ)) := fun e ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
    by_cases h : e.1 ∈ G.edgeSet
    · rw [show ωG e = true from decide_eq_true h, bernoulliUnitPMF_apply_true]
      exact congrArg ENNReal.ofReal (ite_eq_left_iff.mpr fun hn ↦ absurd h hn).symm
    · rw [show ωG e = false from decide_eq_false h, bernoulliUnitPMF_apply_false]
      exact congrArg ENNReal.ofReal (ite_eq_right_iff.mpr fun hp ↦ absurd hp h).symm
  simp_rw [hfac]
  rw [← ENNReal.ofReal_prod_of_nonneg fun e _ ↦ by
    split_ifs; exacts [(p e.1).2.1, sub_nonneg.mpr (p e.1).2.2]]
  congr 1; rw [SimpleGraph.inhomogeneousWeight_def]
  exact Finset.prod_coe_sort (SimpleGraph.nonDiagSym2Finset V)
    (fun e ↦ if e ∈ G.edgeSet then (p e : ℝ) else 1 - (p e : ℝ))

theorem inhomogeneousRandomMeasure_real_eq_edgeBoolMeasure {V : Type*} [Fintype V]
    [DecidableEq V] (p : Sym2 V → unitInterval) (A : Set (SimpleGraph V)) :
    (SimpleGraph.inhomogeneousRandomMeasure V p).real A =
      (edgeBoolMeasure p).real (graphOfBool ⁻¹' A) := by
  rw [← map_edgeBoolMeasure_eq p, measureReal_def, measureReal_def,
    Measure.map_apply measurable_graphOfBool (Set.toFinite A).measurableSet]

private lemma edgeAdjMatrix_eq_symmPairMatrix {V : Type*} [DecidableEq V] {u v : V} (huv : u ≠ v) :
    edgeAdjMatrix s(u, v) = symmPairMatrix u v := by
  rw [edgeAdjMatrix_eq_vecMulVec_add huv, symmPairMatrix_def,
    Matrix.single_eq_single_vecMulVec_single, Matrix.single_eq_single_vecMulVec_single]

private lemma adjMatrixReal_graphOfBool_sub_popAdjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (ω : EdgeIdx V → Bool) :
    adjMatrixReal (graphOfBool ω) - popAdjMatrix p =
      ∑ e : EdgeIdx V, (((if ω e then (1 : ℝ) else 0) - (p e.1 : ℝ)) • edgeAdjMatrix e.1) := by
  ext i j; rw [Matrix.sub_apply, Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul, edgeAdjMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have he : s(i, j) ∈ SimpleGraph.nonDiagSym2Finset V :=
      SimpleGraph.mem_nonDiagSym2Finset_iff.mpr (Sym2.mk_isDiag_iff.not.mpr hij)
    rw [popAdjMatrix_apply_of_ne p hij, Finset.sum_eq_single ⟨s(i, j), he⟩]
    · have h1 : (⟨s(i, j), he⟩ : EdgeIdx V).1 = s(i, j) := rfl
      have hind : (if i ≠ j ∧ s(i, j) = (⟨s(i, j), he⟩ : EdgeIdx V).1 then (1 : ℝ) else 0) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hij, rfl⟩ h
      rw [h1, hind, mul_one]
      cases hval : ω ⟨s(i, j), he⟩
      · have hnadj : ¬ (graphOfBool ω).Adj i j := fun hadj ↦ by
          obtain ⟨_, h2⟩ := (graphOfBool_adj ω).mp hadj; rw [hval] at h2; cases h2
        rw [adjMatrixReal_apply_of_not_adj hnadj]; simp
      · rw [adjMatrixReal_apply_of_adj ((graphOfBool_adj ω).mpr ⟨he, hval⟩)]; simp
    · intro e _ hne; simp [show s(i, j) ≠ e.1 from fun h ↦ hne (Subtype.ext h.symm)]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

theorem exp_bernstein_le_inv_cube {n_r σ_sq b : ℝ} (hn : 2 ≤ n_r) (hb_pos : 0 < b)
    (hσ_pos : 0 < σ_sq) (hbt : (b * (4 * Real.sqrt (σ_sq * Real.log n_r))) ^ 2 ≤ (2 * σ_sq) ^ 2) :
    Real.exp (-((4 * Real.sqrt (σ_sq * Real.log n_r)) ^ 2 / 2) /
      (σ_sq + b * (4 * Real.sqrt (σ_sq * Real.log n_r)) / 3)) ≤ (n_r ^ 3)⁻¹ := by
  have hn_pos : 0 < n_r := by linarith
  have hlog_nn : 0 ≤ Real.log n_r := Real.log_nonneg (by linarith)
  set t : ℝ := 4 * Real.sqrt (σ_sq * Real.log n_r)
  have hbt_le : b * t ≤ 2 * σ_sq :=
    (sq_le_sq₀ (mul_nonneg hb_pos.le (by positivity)) (by positivity)).mp hbt
  have hden_pos : 0 < σ_sq + b * t / 3 := by positivity
  have hden_le : σ_sq + b * t / 3 ≤ (5 / 3) * σ_sq := by linarith
  have ht_sq : t ^ 2 / 2 = 8 * σ_sq * Real.log n_r := by
    dsimp [t]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hσ_pos.le hlog_nn)]; ring
  have h3log : 3 * Real.log n_r ≤ (t ^ 2 / 2) / (σ_sq + b * t / 3) := by
    rw [le_div_iff₀ hden_pos, ht_sq]
    nlinarith [mul_le_mul_of_nonneg_left hden_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hlog_nn)]
  have hexp_le : -((t ^ 2 / 2) / (σ_sq + b * t / 3)) ≤ Real.log ((n_r ^ 3)⁻¹) := by
    rw [Real.log_inv, Real.log_pow]; push_cast; linarith
  rw [neg_div]
  exact (Real.exp_le_exp.mpr hexp_le).trans_eq (Real.exp_log (inv_pos.mpr (pow_pos hn_pos 3)))

private lemma integral_eval_pi_bernoulli {V : Type*} [Fintype V] [DecidableEq V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (p : Sym2 V → unitInterval) (e : EdgeIdx V) (g : Bool → E) :
    ∫ ω : EdgeIdx V → Bool, g (ω e) ∂(edgeBoolMeasure p) =
      ∫ b, g b ∂(bernoulliUnitPMF (p e.1)).toMeasure := by
  have hmp := measurePreserving_eval (fun i : EdgeIdx V ↦ (bernoulliUnitPMF (p i.1)).toMeasure) e
  change ∫ ω : EdgeIdx V → Bool, g (ω e) ∂(Measure.pi _) = _
  rw [← hmp.map_eq]
  exact (integral_map (measurable_pi_apply e).aemeasurable
    (measurable_of_finite g).aestronglyMeasurable).symm

theorem edgeBool_opNorm_probReal_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {p_hi : ℝ} (hcard : 2 ≤ Fintype.card V)
    (hp_hi : ∀ e, ¬ e.IsDiag → (p e : ℝ) ≤ p_hi)
    (hregime : 4 * Real.log (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * p_hi) :
    (edgeBoolMeasure p).real {ω : EdgeIdx V → Bool |
      4 * Real.sqrt ((Fintype.card V : ℝ) * p_hi * Real.log (Fintype.card V : ℝ)) ≤
        ‖adjMatrixReal (graphOfBool ω) - popAdjMatrix p‖} ≤ 2 / (Fintype.card V : ℝ) := by
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set n_r : ℝ := (Fintype.card V : ℝ)
  have hn2 : 2 ≤ n_r := by dsimp [n_r]; exact_mod_cast hcard
  have hn_pos : 0 < n_r := by linarith
  have hlog_pos : 0 < Real.log n_r := Real.log_pos (by linarith)
  set σ_sq : ℝ := n_r * p_hi
  have hσ_pos : 0 < σ_sq := by dsimp [σ_sq]; linarith
  have hp_hi_pos : 0 < p_hi := pos_of_mul_pos_right hσ_pos hn_pos.le
  set t : ℝ := 4 * Real.sqrt (σ_sq * Real.log n_r)
  let f_e : EdgeIdx V → Bool → Matrix V V ℝ := fun e b ↦
    ((if b then (1 : ℝ) else 0) - (p e.1 : ℝ)) • edgeAdjMatrix e.1
  let Z : EdgeIdx V → (EdgeIdx V → Bool) → Matrix V V ℝ := fun e ω ↦ f_e e (ω e)
  have hZ_ind : iIndepFun Z (edgeBoolMeasure p) :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp f_e fun _ ↦ measurable_of_finite _
  have hZ_meas : ∀ e, AEMeasurable (Z e) (edgeBoolMeasure p) := fun e ↦
    (measurable_of_finite (Z e)).aemeasurable
  have hZ_symm : ∀ e ∈ (Finset.univ : Finset (EdgeIdx V)),
      ∀ᵐ ω ∂(edgeBoolMeasure p), (Z e ω).IsSymm := fun e _ ↦ Filter.Eventually.of_forall fun _ ↦ by
    rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (SimpleGraph.mem_nonDiagSym2Finset_iff.mp he)
      dsimp [Z, f_e]; rw [edgeAdjMatrix_eq_symmPairMatrix huv]
      exact (isSymm_symmPairMatrix u v).smul _
  have hZ_mean : ∀ e ∈ (Finset.univ : Finset (EdgeIdx V)),
      ∫ ω, Z e ω ∂(edgeBoolMeasure p) = 0 := fun e _ ↦ by
    rw [integral_eval_pi_bernoulli p e (f_e e)]; dsimp [f_e]
    rw [integral_smul_const, integral_centered_bernoulliUnitPMF, zero_smul]
  have hZ_bdd : ∀ e ∈ (Finset.univ : Finset (EdgeIdx V)),
      ∀ᵐ ω ∂(edgeBoolMeasure p), ‖Z e ω‖ ≤ 1 := fun e _ ↦ Filter.Eventually.of_forall fun _ ↦ by
    rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (SimpleGraph.mem_nonDiagSym2Finset_iff.mp he)
      dsimp [Z, f_e]
      rw [edgeAdjMatrix_eq_symmPairMatrix huv, norm_smul, opNorm_symmPairMatrix huv, mul_one,
        Real.norm_eq_abs]
      exact abs_centered_bernoulli_le_one (p s(u, v)) _
  have hV_le : ∑ e ∈ (Finset.univ : Finset (EdgeIdx V)), ∫ ω, (Z e ω) ^ 2 ∂(edgeBoolMeasure p) ≤
      σ_sq • (1 : Matrix V V ℝ) := by
    have hterm : ∀ e : EdgeIdx V, ∫ ω, (Z e ω) ^ 2 ∂(edgeBoolMeasure p) =
        (∫ b, ((if b then (1 : ℝ) else 0) - (p e.1 : ℝ)) ^ 2
          ∂(bernoulliUnitPMF (p e.1)).toMeasure) • (edgeAdjMatrix e.1) ^ 2 := fun e ↦ by
      rw [integral_eval_pi_bernoulli p e fun b ↦ (f_e e b) ^ 2]
      simp_rw [show ∀ b : Bool, (f_e e b) ^ 2 = ((if b then (1 : ℝ) else 0) - (p e.1 : ℝ)) ^ 2 •
        (edgeAdjMatrix e.1) ^ 2 from fun _ ↦ smul_pow _ _ 2]
      exact integral_smul_const _ _
    simp_rw [hterm]
    set S_mat := ∑ e : EdgeIdx V, (∫ b, ((if b then (1 : ℝ) else 0) - (p e.1 : ℝ)) ^ 2
      ∂(bernoulliUnitPMF (p e.1)).toMeasure) • (edgeAdjMatrix e.1) ^ 2
    have hdiag_off : ∀ i j : V, i ≠ j → S_mat i j = 0 := fun i j hij ↦ by
      simp only [S_mat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (SimpleGraph.mem_nonDiagSym2Finset_iff.mp he)
        rw [edgeAdjMatrix_eq_symmPairMatrix huv, sq_symmPairMatrix huv, Matrix.add_apply,
          Matrix.single_apply, Matrix.single_apply]
        by_cases hiu : u = i
        · subst hiu
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hij,
            ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm huv, add_zero, mul_zero]
        · by_cases hiv : v = i
          · subst hiv
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 huv,
              ite_eq_right_iff.mpr fun h ↦ absurd h.2 hij, add_zero, mul_zero]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hiu,
              ite_eq_right_iff.mpr fun h ↦ absurd h.1 hiv, add_zero, mul_zero]
    have hdiag_le : ∀ i : V, S_mat i i ≤ σ_sq := fun i ↦ by
      simp only [S_mat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hle_each : ∀ e : EdgeIdx V,
          (∫ b, ((if b then (1 : ℝ) else 0) - (p e.1 : ℝ)) ^ 2
            ∂(bernoulliUnitPMF (p e.1)).toMeasure) * ((edgeAdjMatrix e.1) ^ 2) i i ≤
            if i ∈ e.1 then p_hi else 0 := fun e ↦ by
        rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
          have hnd : ¬ s(u, v).IsDiag := SimpleGraph.mem_nonDiagSym2Finset_iff.mp he
          have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
          have hvar_le : ∫ b, ((if b then (1 : ℝ) else 0) - (p s(u, v) : ℝ)) ^ 2
              ∂(bernoulliUnitPMF (p s(u, v))).toMeasure ≤ p_hi :=
            (integral_sq_centered_bernoulliUnitPMF_le (p s(u, v))).trans (hp_hi s(u, v) hnd)
          have hsq : ((edgeAdjMatrix s(u, v)) ^ 2) i i = if i ∈ s(u, v) then 1 else 0 := by
            rw [edgeAdjMatrix_eq_symmPairMatrix huv, sq_symmPairMatrix huv, Matrix.add_apply,
              Matrix.single_apply, Matrix.single_apply]
            by_cases hiu : u = i
            · subst hiu; simp [huv.symm]
            · by_cases hiv : v = i
              · subst hiv; simp [hiu]
              · have hnin : i ∉ s(u, v) := by
                  simp only [Sym2.mem_iff, not_or]; exact ⟨Ne.symm hiu, Ne.symm hiv⟩
                simp [hiu, hiv, hnin]
          rw [hsq]; split_ifs
          · simpa only [mul_one] using hvar_le
          · simp
      calc ∑ e : EdgeIdx V, (∫ b, ((if b then (1 : ℝ) else 0) - (p e.1 : ℝ)) ^ 2
              ∂(bernoulliUnitPMF (p e.1)).toMeasure) * ((edgeAdjMatrix e.1) ^ 2) i i
          ≤ ∑ e : EdgeIdx V, (if i ∈ e.1 then p_hi else 0) := Finset.sum_le_sum fun e _ ↦ hle_each e
        _ = ((Finset.univ.filter fun e : EdgeIdx V ↦ i ∈ e.1).card : ℝ) * p_hi := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        _ ≤ n_r * p_hi := by
            refine mul_le_mul_of_nonneg_right ?_ hp_hi_pos.le
            have hcard_le : (Finset.univ.filter fun e : EdgeIdx V ↦ i ∈ e.1).card ≤
                Fintype.card V := by
              let emb : {e : EdgeIdx V // i ∈ e.1} ↪ V :=
                ⟨fun e ↦ Sym2.Mem.other e.2, fun e₁ e₂ h ↦ Subtype.ext <| Subtype.ext <| by
                  have hsp1 := Sym2.other_spec e₁.2
                  have hsp2 := Sym2.other_spec e₂.2
                  dsimp only at h
                  rw [← hsp1, ← hsp2, h]⟩
              have hle1 : (Finset.univ.filter fun e : EdgeIdx V ↦ i ∈ e.1).card =
                  Fintype.card {e : EdgeIdx V // i ∈ e.1} := by
                rw [Fintype.card_subtype]
              exact hle1 ▸ Fintype.card_le_of_injective emb emb.injective
            change ((Finset.univ.filter fun e : EdgeIdx V ↦ i ∈ e.1).card : ℝ) ≤
              (Fintype.card V : ℝ)
            exact_mod_cast hcard_le
    have hdiag_eq : S_mat = Matrix.diagonal fun i ↦ S_mat i i := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · rw [Matrix.diagonal_apply_ne _ hij, hdiag_off i j hij]
    have hpsd : (σ_sq • (1 : Matrix V V ℝ) - S_mat).PosSemidef := by
      have hsub_eq : σ_sq • (1 : Matrix V V ℝ) - S_mat =
          Matrix.diagonal fun i ↦ σ_sq - S_mat i i := by
        conv_lhs => rw [hdiag_eq]
        ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hsub_eq]
      exact Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hdiag_le i)
    exact Matrix.le_iff.mpr hpsd
  have hmb := probReal_opNorm_sum_ge_le_two_mul_card_mul_exp (s_idx := Finset.univ)
    (σ_sq := σ_sq) (B := 1) (t := t) hZ_ind hZ_meas zero_le_one hσ_pos.le (by positivity)
    hZ_symm hZ_mean hZ_bdd hV_le
  have hset : {ω : EdgeIdx V → Bool | t ≤ ‖adjMatrixReal (graphOfBool ω) - popAdjMatrix p‖} =
      {ω | t ≤ ‖∑ e ∈ Finset.univ, Z e ω‖} := by
    ext ω; simp only [Set.mem_ofPred_eq, adjMatrixReal_graphOfBool_sub_popAdjMatrix]; rfl
  rw [hset]
  have hbt : (1 * t) ^ 2 ≤ (2 * σ_sq) ^ 2 := by
    dsimp [t, σ_sq]; rw [one_mul, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hregime (mul_nonneg hn_pos.le hp_hi_pos.le)]
  have hexp := exp_bernstein_le_inv_cube hn2 zero_lt_one hσ_pos hbt
  calc (edgeBoolMeasure p).real {ω | t ≤ ‖∑ e ∈ Finset.univ, Z e ω‖}
      ≤ 2 * n_r * (n_r ^ 3)⁻¹ := hmb.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    _ = 2 / n_r ^ 2 := by field_simp [hn_pos.ne']
    _ ≤ 2 / n_r := div_le_div_of_nonneg_left (by norm_num) hn_pos (by nlinarith)

/-- **Spectral-norm concentration of inhomogeneous random graphs around `popAdjMatrix p`**. -/
theorem inhomogeneous_opNorm_sub_popAdjMatrix_probReal_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {p_hi : ℝ} (hcard : 2 ≤ Fintype.card V)
    (hp_hi : ∀ e, ¬ e.IsDiag → (p e : ℝ) ≤ p_hi)
    (hregime : 4 * Real.log (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * p_hi) :
    (SimpleGraph.inhomogeneousRandomMeasure V p).real {G : SimpleGraph V |
      4 * Real.sqrt ((Fintype.card V : ℝ) * p_hi * Real.log (Fintype.card V : ℝ)) ≤
        ‖adjMatrixReal G - popAdjMatrix p‖} ≤ 2 / (Fintype.card V : ℝ) := by
  rw [inhomogeneousRandomMeasure_real_eq_edgeBoolMeasure]
  exact edgeBool_opNorm_probReal_le p hcard hp_hi hregime

private lemma edgeBool_subset_degree_single_probReal_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (hcard : 2 ≤ Fintype.card V) (v : V) {S : Finset V} (hvS : v ∉ S)
    {σ_sq : ℝ} (hsum_le : ∑ u ∈ S, (p s(v, u) : ℝ) ≤ σ_sq)
    (hregime : 4 * Real.log (Fintype.card V : ℝ) ≤ σ_sq) :
    (edgeBoolMeasure p).real {ω : EdgeIdx V → Bool |
      let _ := Classical.decRel (graphOfBool ω).Adj
      4 * Real.sqrt (σ_sq * Real.log (Fintype.card V : ℝ)) ≤
        |(∑ u ∈ S, if (graphOfBool ω).Adj v u then (1 : ℝ) else 0) -
          ∑ u ∈ S, (p s(v, u) : ℝ)|} ≤ 2 / (Fintype.card V : ℝ) ^ 2 := by
  set n_r : ℝ := (Fintype.card V : ℝ)
  have hn2 : 2 ≤ n_r := by dsimp [n_r]; exact_mod_cast hcard
  have hn_pos : 0 < n_r := by linarith
  have hlog_pos : 0 < Real.log n_r := Real.log_pos (by linarith)
  have hσ_pos : 0 < σ_sq := by linarith
  set t : ℝ := 4 * Real.sqrt (σ_sq * Real.log n_r)
  let incEmb : {u : V // u ∈ S} ↪ EdgeIdx V :=
    ⟨fun u ↦ ⟨s(v, u.1), SimpleGraph.mem_nonDiagSym2Finset_iff.mpr
      (Sym2.mk_isDiag_iff.not.mpr fun hvu ↦ hvS (hvu ▸ u.2))⟩,
      fun u₁ u₂ h ↦ Subtype.ext <| by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h12⟩ | ⟨hv2, _⟩
        · exact h12
        · exact absurd (hv2 ▸ u₂.2) hvS⟩
  let s_idx : Finset (EdgeIdx V) := S.attach.map incEmb
  let g_e : EdgeIdx V → Bool → ℝ := fun e b ↦ (if b then (1 : ℝ) else 0) - (p e.1 : ℝ)
  let X : EdgeIdx V → (EdgeIdx V → Bool) → ℝ := fun e ω ↦ g_e e (ω e)
  have hX_ind : iIndepFun X (edgeBoolMeasure p) :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp g_e fun _ ↦ measurable_of_finite _
  have hX_meas : ∀ e, AEMeasurable (X e) (edgeBoolMeasure p) := fun e ↦
    (measurable_of_finite (X e)).aemeasurable
  have hX_mean : ∀ e ∈ s_idx, ∫ ω, X e ω ∂(edgeBoolMeasure p) = 0 := fun e _ ↦
    (integral_eval_pi_bernoulli p e (g_e e)).trans (integral_centered_bernoulliUnitPMF (p e.1))
  have hX_bdd : ∀ e ∈ s_idx, ∀ᵐ ω ∂(edgeBoolMeasure p), |X e ω| ≤ 1 := fun e _ ↦
    Filter.Eventually.of_forall fun ω ↦ abs_centered_bernoulli_le_one (p e.1) (ω e)
  have hV_le : ∑ e ∈ s_idx, ∫ ω, (X e ω) ^ 2 ∂(edgeBoolMeasure p) ≤ σ_sq := by
    calc ∑ e ∈ s_idx, ∫ ω, (X e ω) ^ 2 ∂(edgeBoolMeasure p)
        ≤ ∑ e ∈ s_idx, (p e.1 : ℝ) := Finset.sum_le_sum fun e _ ↦ by
          rw [integral_eval_pi_bernoulli p e fun b ↦ (g_e e b) ^ 2]
          exact integral_sq_centered_bernoulliUnitPMF_le (p e.1)
      _ = ∑ u ∈ S, (p s(v, u) : ℝ) :=
          (Finset.sum_map _ _ _).trans (Finset.sum_attach S fun u ↦ (p s(v, u) : ℝ))
      _ ≤ σ_sq := hsum_le
  have hset : {ω : EdgeIdx V → Bool |
        let _ := Classical.decRel (graphOfBool ω).Adj
        t ≤ |(∑ u ∈ S, if (graphOfBool ω).Adj v u then (1 : ℝ) else 0) -
          ∑ u ∈ S, (p s(v, u) : ℝ)|} =
      {ω : EdgeIdx V → Bool | t ≤ |∑ e ∈ s_idx, X e ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    have hsum_eq : ∑ e ∈ s_idx, X e ω =
        (let _ := Classical.decRel (graphOfBool ω).Adj
          ∑ u ∈ S, if (graphOfBool ω).Adj v u then (1 : ℝ) else 0) -
          ∑ u ∈ S, (p s(v, u) : ℝ) := by
      rw [Finset.sum_map, ← Finset.sum_attach S fun u ↦ (p s(v, u) : ℝ)]
      have h1 : (let _ := Classical.decRel (graphOfBool ω).Adj
          ∑ u ∈ S, if (graphOfBool ω).Adj v u then (1 : ℝ) else 0) =
          ∑ u ∈ S.attach, if ω (incEmb u) then (1 : ℝ) else 0 := by
        rw [← Finset.sum_attach S]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hadj_iff : (graphOfBool ω).Adj v u.1 ↔ ω (incEmb u) = true := by
          rw [graphOfBool_adj]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(incEmb u).2, h⟩⟩
        by_cases h : ω (incEmb u) = true
        · simp [h, hadj_iff.mpr h]
        · simp [h, mt hadj_iff.mp h]
      rw [h1, ← Finset.sum_sub_distrib]; rfl
    rw [hsum_eq]
  rw [hset]
  have hsb := probReal_abs_sum_ge_le_two_mul_exp (t := t) hX_ind hX_meas zero_le_one hσ_pos.le
    (by positivity) hX_mean hX_bdd hV_le
  have hbt : (1 * t) ^ 2 ≤ (2 * σ_sq) ^ 2 := by
    dsimp [t]; rw [one_mul, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hregime hσ_pos.le]
  have hexp := exp_bernstein_le_inv_cube hn2 zero_lt_one hσ_pos hbt
  calc (edgeBoolMeasure p).real {ω | t ≤ |∑ e ∈ s_idx, X e ω|}
      ≤ 2 * (n_r ^ 3)⁻¹ := hsb.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))
    _ = 2 / n_r ^ 3 := by ring
    _ ≤ 2 / n_r ^ 2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hn_pos) (by nlinarith)

theorem edgeBool_degree_probReal_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {p_hi : ℝ} (hcard : 2 ≤ Fintype.card V)
    (hp_hi : ∀ e, ¬ e.IsDiag → (p e : ℝ) ≤ p_hi)
    (hregime : 4 * Real.log (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * p_hi) :
    (edgeBoolMeasure p).real {ω : EdgeIdx V → Bool |
      ∃ v : V, 4 * Real.sqrt ((Fintype.card V : ℝ) * p_hi * Real.log (Fintype.card V : ℝ)) ≤
        |(degreeNat (graphOfBool ω) v : ℝ) - popDegree p v|} ≤ 2 / (Fintype.card V : ℝ) := by
  set n_r : ℝ := (Fintype.card V : ℝ)
  have hn2 : 2 ≤ n_r := by dsimp [n_r]; exact_mod_cast hcard
  have hn_pos : 0 < n_r := by linarith
  have hlog_pos : 0 < Real.log n_r := Real.log_pos (by linarith)
  have hp_hi_nn : 0 ≤ p_hi := nonneg_of_mul_nonneg_right (by linarith) hn_pos
  set t : ℝ := 4 * Real.sqrt (n_r * p_hi * Real.log n_r)
  have hunion : {ω : EdgeIdx V → Bool |
        ∃ v : V, t ≤ |(degreeNat (graphOfBool ω) v : ℝ) - popDegree p v|} =
      ⋃ v ∈ (Finset.univ : Finset V),
        {ω | t ≤ |(degreeNat (graphOfBool ω) v : ℝ) - popDegree p v|} := by ext ω; simp
  rw [hunion]; refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
  have hsingle : ∀ v : V, (edgeBoolMeasure p).real
      {ω | t ≤ |(degreeNat (graphOfBool ω) v : ℝ) - popDegree p v|} ≤ 2 / n_r ^ 2 := fun v ↦ by
    have hsum_le : ∑ u ∈ Finset.univ.erase v, (p s(v, u) : ℝ) ≤ n_r * p_hi := by
      calc ∑ u ∈ Finset.univ.erase v, (p s(v, u) : ℝ)
          ≤ ∑ _u ∈ Finset.univ.erase v, p_hi := Finset.sum_le_sum fun u hu ↦
            hp_hi s(v, u) (Sym2.mk_isDiag_iff.not.mpr (Finset.ne_of_mem_erase hu).symm)
        _ ≤ n_r * p_hi := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) hp_hi_nn
    have hset_eq : {ω : EdgeIdx V → Bool |
          t ≤ |(degreeNat (graphOfBool ω) v : ℝ) - popDegree p v|} =
        {ω | let _ := Classical.decRel (graphOfBool ω).Adj
          t ≤ |(∑ u ∈ Finset.univ.erase v, if (graphOfBool ω).Adj v u then (1 : ℝ) else 0) -
            ∑ u ∈ Finset.univ.erase v, (p s(v, u) : ℝ)|} := by
      ext ω; simp only [Set.mem_ofPred_eq, popDegree_def]
      let _ := Classical.decRel (graphOfBool ω).Adj
      rw [degreeNat_eq, (graphOfBool ω).degree_eq_sum_if_adj]
      rw [← Finset.add_sum_erase Finset.univ
        (fun u ↦ if (graphOfBool ω).Adj v u then (1 : ℝ) else 0) (Finset.mem_univ v)]
      simp
    rw [hset_eq]
    exact edgeBool_subset_degree_single_probReal_le p hcard v (Finset.notMem_erase v _)
      hsum_le hregime
  calc ∑ v ∈ (Finset.univ : Finset V),
        (edgeBoolMeasure p).real {ω | t ≤ |(degreeNat (graphOfBool ω) v : ℝ) - popDegree p v|}
      ≤ ∑ _v ∈ (Finset.univ : Finset V), (2 / n_r ^ 2) := Finset.sum_le_sum fun v _ ↦ hsingle v
    _ = 2 / n_r := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change n_r * (2 / n_r ^ 2) = 2 / n_r
      field_simp [hn_pos.ne']

/-- **Uniform vertex-degree concentration around `popDegree p`**. -/
theorem inhomogeneous_degree_sub_popDegree_probReal_le {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {p_hi : ℝ} (hcard : 2 ≤ Fintype.card V)
    (hp_hi : ∀ e, ¬ e.IsDiag → (p e : ℝ) ≤ p_hi)
    (hregime : 4 * Real.log (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * p_hi) :
    (SimpleGraph.inhomogeneousRandomMeasure V p).real {G : SimpleGraph V |
      ∃ v : V, 4 * Real.sqrt ((Fintype.card V : ℝ) * p_hi * Real.log (Fintype.card V : ℝ)) ≤
        |(degreeNat G v : ℝ) - popDegree p v|} ≤ 2 / (Fintype.card V : ℝ) := by
  classical
  rw [inhomogeneousRandomMeasure_real_eq_edgeBoolMeasure]
  exact edgeBool_degree_probReal_le p hcard hp_hi hregime

/-- Number of neighbors `u` of `v` in `G` belonging to the same community (`comm u = comm v`). -/
def intraDegreeNat {V κ : Type*} [Fintype V] (comm : V → κ) (G : SimpleGraph V) (v : V) : ℕ :=
  let _ := Classical.decEq κ; let _ := Classical.decRel G.Adj
  (Finset.univ.filter fun u : V ↦ comm u = comm v ∧ G.Adj v u).card

theorem edgeBool_intraDegree_probReal_le {V κ : Type*} [Fintype V] [DecidableEq V]
    {comm : V → κ} {m : ℕ} (hbal : IsBalancedPartition comm m)
    (p r : unitInterval) (hcard : 2 ≤ Fintype.card V)
    (hregime : 4 * Real.log (Fintype.card V : ℝ) ≤ (m : ℝ) * (p : ℝ)) :
    (edgeBoolMeasure (balancedSBMEdgeProb comm p r)).real {ω : EdgeIdx V → Bool |
      ∃ v : V, 4 * Real.sqrt ((m : ℝ) * (p : ℝ) * Real.log (Fintype.card V : ℝ)) ≤
        |(intraDegreeNat comm (graphOfBool ω) v : ℝ) - ((m : ℝ) - 1) * (p : ℝ)|} ≤
      2 / (Fintype.card V : ℝ) := by
  classical
  set n_r : ℝ := (Fintype.card V : ℝ)
  have hn2 : 2 ≤ n_r := by dsimp [n_r]; exact_mod_cast hcard
  have hn_pos : 0 < n_r := by linarith
  have hm_pos : 1 ≤ m := by
    by_contra hm0; have hm_zero : m = 0 := by omega
    rw [hm_zero, Nat.cast_zero, zero_mul] at hregime
    linarith [Real.log_pos (by linarith : 1 < n_r)]
  set t : ℝ := 4 * Real.sqrt ((m : ℝ) * (p : ℝ) * Real.log n_r)
  have hunion : {ω : EdgeIdx V → Bool |
        ∃ v : V, t ≤ |(intraDegreeNat comm (graphOfBool ω) v : ℝ) - ((m : ℝ) - 1) * (p : ℝ)|} =
      ⋃ v ∈ (Finset.univ : Finset V),
        {ω | t ≤ |(intraDegreeNat comm (graphOfBool ω) v : ℝ) - ((m : ℝ) - 1) * (p : ℝ)|} := by
    ext ω; simp
  rw [hunion]; refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
  have hsingle : ∀ v : V, (edgeBoolMeasure (balancedSBMEdgeProb comm p r)).real
      {ω | t ≤ |(intraDegreeNat comm (graphOfBool ω) v : ℝ) - ((m : ℝ) - 1) * (p : ℝ)|} ≤
      2 / n_r ^ 2 := fun v ↦ by
    set Sv : Finset V := (Finset.univ.filter fun u : V ↦ comm u = comm v).erase v
    have hSv_card : Sv.card = m - 1 := by
      rw [Finset.card_erase_of_mem (by simp), (isBalancedPartition_iff comm m).mp hbal (comm v)]
    have hsum_Sv : ∑ u ∈ Sv, (balancedSBMEdgeProb comm p r s(v, u) : ℝ) =
        ((m : ℝ) - 1) * (p : ℝ) := by
      have hp_eq : ∀ u ∈ Sv, (balancedSBMEdgeProb comm p r s(v, u) : ℝ) = (p : ℝ) := fun u hu ↦
        congrArg Subtype.val (balancedSBMEdgeProb_apply_of_eq p r
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2.symm)
      rw [Finset.sum_congr rfl hp_eq, Finset.sum_const, hSv_card, nsmul_eq_mul,
        Nat.cast_sub hm_pos, Nat.cast_one]
    have hsum_le : ∑ u ∈ Sv, (balancedSBMEdgeProb comm p r s(v, u) : ℝ) ≤ (m : ℝ) * (p : ℝ) := by
      rw [hsum_Sv]; nlinarith [p.2.1]
    have hset_eq : {ω : EdgeIdx V → Bool |
          t ≤ |(intraDegreeNat comm (graphOfBool ω) v : ℝ) - ((m : ℝ) - 1) * (p : ℝ)|} =
        {ω | let _ := Classical.decRel (graphOfBool ω).Adj
          t ≤ |(∑ u ∈ Sv, if (graphOfBool ω).Adj v u then (1 : ℝ) else 0) -
            ∑ u ∈ Sv, (balancedSBMEdgeProb comm p r s(v, u) : ℝ)|} := by
      ext ω; simp only [Set.mem_ofPred_eq, hsum_Sv]
      let _ := Classical.decRel (graphOfBool ω).Adj
      have hfilt : @Finset.filter V (fun u ↦ comm u = comm v ∧ (graphOfBool ω).Adj v u)
          (Classical.decPred _) Finset.univ =
          @Finset.filter V (fun u ↦ (graphOfBool ω).Adj v u)
            (Classical.decPred _) Sv := by
        ext u; simp only [Sv, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hc, ha⟩ ↦ ⟨⟨(SimpleGraph.ne_of_adj (graphOfBool ω) ha).symm, hc⟩, ha⟩,
          fun ⟨⟨_, hc⟩, ha⟩ ↦ ⟨hc, ha⟩⟩
      have hintra : (intraDegreeNat comm (graphOfBool ω) v : ℝ) =
          ∑ u ∈ Sv, if (graphOfBool ω).Adj v u then (1 : ℝ) else 0 := by
        have hnat : intraDegreeNat comm (graphOfBool ω) v =
            (@Finset.filter V (fun u ↦ (graphOfBool ω).Adj v u)
              (Classical.decPred _) Sv).card := by
          dsimp [intraDegreeNat]; convert congrArg Finset.card hfilt
        rw [hnat, Finset.sum_boole]
      rw [hintra]
    rw [hset_eq]
    exact edgeBool_subset_degree_single_probReal_le (balancedSBMEdgeProb comm p r) hcard v
      (Finset.notMem_erase v _) hsum_le hregime
  calc ∑ v ∈ (Finset.univ : Finset V), (edgeBoolMeasure (balancedSBMEdgeProb comm p r)).real
        {ω | t ≤ |(intraDegreeNat comm (graphOfBool ω) v : ℝ) - ((m : ℝ) - 1) * (p : ℝ)|}
      ≤ ∑ _v ∈ (Finset.univ : Finset V), (2 / n_r ^ 2) := Finset.sum_le_sum fun v _ ↦ hsingle v
    _ = 2 / n_r := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change n_r * (2 / n_r ^ 2) = 2 / n_r
      field_simp [hn_pos.ne']

end InhomogeneousConcentration

/-! ### 3. Deterministic Spectral-Degree Connectivity and Balanced SBM Population Spectrum -/

section ConnectivityAndSpectrum

theorem norm_toLp_eq_sqrt_dot {U : Type*} [Fintype U] (z : U → ℝ) :
    ‖(WithLp.toLp 2 z : EuclideanSpace ℝ U)‖ = Real.sqrt (z ⬝ᵥ z) := by
  have hsq : ‖(WithLp.toLp 2 z : EuclideanSpace ℝ U)‖ ^ 2 = z ⬝ᵥ z := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

theorem abs_apply_le_norm_toLp {U : Type*} [Fintype U] (z : U → ℝ) (i : U) :
    |z i| ≤ ‖(WithLp.toLp 2 z : EuclideanSpace ℝ U)‖ := by
  rw [norm_toLp_eq_sqrt_dot, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by
    change z i ^ 2 ≤ ∑ j : U, z j * z j
    rw [sq]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (z j)) (Finset.mem_univ i))

theorem norm_toLp_mulVec_le_opNorm {U : Type*} [Fintype U] [DecidableEq U]
    (M : Matrix U U ℝ) (y : U → ℝ) :
    ‖(WithLp.toLp 2 (M *ᵥ y) : EuclideanSpace ℝ U)‖ ≤
      ‖M‖ * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ U)‖ := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 y)
  rwa [Matrix.l2_opNorm_toEuclideanCLM] at h

private lemma abs_dotProduct_mulVec_le_opNorm {U : Type*} [Fintype U] [DecidableEq U]
    (M : Matrix U U ℝ) (x y : U → ℝ) :
    |x ⬝ᵥ (M *ᵥ y)| ≤ ‖M‖ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  have hinner : ⟪WithLp.toLp 2 (M *ᵥ y), WithLp.toLp 2 x⟫_ℝ = x ⬝ᵥ (M *ᵥ y) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp
  calc |x ⬝ᵥ (M *ᵥ y)| = |⟪WithLp.toLp 2 (M *ᵥ y), WithLp.toLp 2 x⟫_ℝ| := by rw [hinner]
    _ ≤ ‖WithLp.toLp 2 (M *ᵥ y)‖ * ‖WithLp.toLp 2 x‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖M‖ * ‖WithLp.toLp 2 y‖) * ‖WithLp.toLp 2 x‖ :=
        mul_le_mul_of_nonneg_right (norm_toLp_mulVec_le_opNorm M y) (norm_nonneg _)
    _ = ‖M‖ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
        rw [norm_toLp_eq_sqrt_dot x, norm_toLp_eq_sqrt_dot y]; ring

private lemma abs_dotProduct_mulVec_self_le_opNorm {U : Type*} [Fintype U] [DecidableEq U]
    (M : Matrix U U ℝ) (x : U → ℝ) : |x ⬝ᵥ (M *ᵥ x)| ≤ ‖M‖ * (x ⬝ᵥ x) := by
  have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  calc |x ⬝ᵥ (M *ᵥ x)| ≤ ‖M‖ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (x ⬝ᵥ x) :=
        abs_dotProduct_mulVec_le_opNorm M x x
    _ = ‖M‖ * (x ⬝ᵥ x) := by rw [mul_assoc, Real.mul_self_sqrt hx_nn]

/-- **Deterministic spectral-degree connectivity criterion**:
for any graph `G` on a nonempty finite vertex set `U` and any homogeneous reference density
`q : unitInterval`, if every vertex has degree at least `d₀` and
`‖adjMatrixReal G - popAdjMatrix (fun _ ↦ q)‖ < d₀`, then `G` is connected. -/
theorem connected_of_min_degree_gt_opNorm {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    {G : SimpleGraph U} {q : unitInterval} {d₀ : ℝ}
    (hdeg : ∀ u : U, d₀ ≤ (degreeNat G u : ℝ))
    (hnorm : ‖adjMatrixReal G - popAdjMatrix (fun _ : Sym2 U ↦ q)‖ < d₀) :
    G.Connected := by
  classical
  by_contra hnot
  have hnpre : ¬ G.Preconnected := fun hpre ↦ hnot ⟨hpre⟩
  unfold SimpleGraph.Preconnected at hnpre; push Not at hnpre
  obtain ⟨u₀, v₀, hnot_reach⟩ := hnpre
  set S : Finset U := Finset.univ.filter (G.Reachable u₀ ·)
  set T : Finset U := Finset.univ.filter (¬ G.Reachable u₀ ·)
  have hu₀ : u₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u₀⟩
  have hv₀ : v₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_reach⟩
  have hT_pos : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v₀, hv₀⟩)
  let w : U → ℝ := fun z ↦ if z ∈ S then (T.card : ℝ) else -(S.card : ℝ)
  have hw_sum : ∑ z : U, w z = 0 := by
    have hSf : Finset.univ.filter (· ∈ S) = S := by ext z; simp
    have hTf : Finset.univ.filter (· ∉ S) = T := by ext z; simp [S, T]
    dsimp [w]; rw [Finset.sum_ite, hSf, hTf, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
      nsmul_eq_mul]; ring
  have hww_pos : 0 < w ⬝ᵥ w := by
    have hu0_sq : 0 < w u₀ * w u₀ := by
      dsimp [w]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu₀ h]; positivity
    exact hu0_sq.trans_le (Finset.single_le_sum (fun z _ ↦ mul_self_nonneg (w z))
      (Finset.mem_univ u₀))
  have hAw : ∀ z : U, (adjMatrixReal G *ᵥ w) z = (degreeNat G z : ℝ) * w z := fun z ↦ by
    rw [Matrix.mulVec, dotProduct]
    have hcomp : ∀ y : U, adjMatrixReal G z y * w y = adjMatrixReal G z y * w z := fun y ↦ by
      by_cases hadj : G.Adj z y
      · have hiff : z ∈ S ↔ y ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hz ↦ hz.trans hadj.reachable, fun hy ↦ hy.trans hadj.symm.reachable⟩
        have hw_eq : w y = w z := by
          dsimp [w]
          by_cases hz : z ∈ S
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h,
              ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mp hz) h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz,
              ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mpr h) hz]
        rw [hw_eq]
      · rw [adjMatrixReal_apply_of_not_adj hadj, zero_mul, zero_mul]
    simp_rw [hcomp, ← Finset.sum_mul]; congr 1
    rw [degreeNat_eq, G.degree_eq_sum_if_adj]
    exact Finset.sum_congr rfl fun y _ ↦ by by_cases h : G.Adj z y <;> simp [h]
  have hPw : ∀ z : U, (popAdjMatrix (fun _ : Sym2 U ↦ q) *ᵥ w) z = -(q : ℝ) * w z := fun z ↦ by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z),
      popAdjMatrix_apply_same, zero_mul, zero_add]
    have her : ∑ y ∈ Finset.univ.erase z, popAdjMatrix (fun _ : Sym2 U ↦ q) z y * w y =
        (q : ℝ) * ∑ y ∈ Finset.univ.erase z, w y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y hy ↦ by
        rw [popAdjMatrix_apply_of_ne _ (Finset.ne_of_mem_erase hy).symm]
    have hsum_er : ∑ y ∈ Finset.univ.erase z, w y = -w z := by
      linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ z)]
    rw [her, hsum_er]; ring
  set W : Matrix U U ℝ := adjMatrixReal G - popAdjMatrix (fun _ : Sym2 U ↦ q)
  have hlow : d₀ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (W *ᵥ w) := by
    have h1 : w ⬝ᵥ (W *ᵥ w) =
        (∑ z : U, (degreeNat G z : ℝ) * (w z * w z)) + (q : ℝ) * (w ⬝ᵥ w) := by
      simp only [W, Matrix.sub_mulVec, dotProduct]
      have hpt : ∀ z : U, w z * ((adjMatrixReal G *ᵥ w) z -
          (popAdjMatrix (fun _ : Sym2 U ↦ q) *ᵥ w) z) =
          (degreeNat G z : ℝ) * (w z * w z) + (q : ℝ) * (w z * w z) := fun z ↦ by
        rw [hAw z, hPw z]; ring
      change ∑ z : U, w z * ((adjMatrixReal G *ᵥ w) z -
          (popAdjMatrix (fun _ : Sym2 U ↦ q) *ᵥ w) z) = _
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : d₀ * (w ⬝ᵥ w) ≤ ∑ z : U, (degreeNat G z : ℝ) * (w z * w z) := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (hdeg z) (mul_self_nonneg _)
    linarith [mul_nonneg q.2.1 hww_pos.le]
  have hhigh : w ⬝ᵥ (W *ᵥ w) < d₀ * (w ⬝ᵥ w) :=
    ((le_abs_self _).trans (abs_dotProduct_mulVec_self_le_opNorm W w)).trans_lt
      (mul_lt_mul_of_pos_right hnorm hww_pos)
  linarith

private lemma opNorm_submatrix_le {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {f : U → V} (hf : Function.Injective f) (M : Matrix V V ℝ) :
    ‖M.submatrix f f‖ ≤ ‖M‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun xL ↦ ?_
  set x : U → ℝ := xL.ofLp
  let y : V → ℝ := fun v ↦ if h : ∃ u : U, f u = v then x h.choose else 0
  have hy_apply : ∀ u : U, y (f u) = x u := fun u ↦ by
    have hex : ∃ u' : U, f u' = f u := ⟨u, rfl⟩
    dsimp [y]; simp only [hex, ↓reduceDIte]
    exact congrArg x (hf hex.choose_spec)
  have hy_zero : ∀ v : V, v ∉ Finset.univ.map ⟨f, hf⟩ → y v = 0 := fun v hv ↦ by
    have hnot : ¬ ∃ u : U, f u = v := fun ⟨u, hu⟩ ↦
      hv (Finset.mem_map.mpr ⟨u, Finset.mem_univ _, hu⟩)
    dsimp [y]; exact dite_eq_right_iff.mpr fun hc ↦ absurd hc hnot
  have hy_norm : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ V)‖ = ‖xL‖ := by
    have hsum_eq : ∑ v : V, (y v) ^ 2 = ∑ u : U, (x u) ^ 2 := by
      have hmap : ∑ u ∈ (Finset.univ : Finset U), (x u) ^ 2 =
          ∑ v ∈ Finset.univ.map ⟨f, hf⟩, (y v) ^ 2 := by
        rw [Finset.sum_map]; exact Finset.sum_congr rfl fun u _ ↦ by
          rw [Function.Embedding.coeFn_mk, hy_apply]
      rw [hmap]
      exact (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ by rw [hy_zero v hv]; ring).symm
    have hsq : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ V)‖ ^ 2 = ‖xL‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simpa [x, Real.norm_eq_abs, sq] using hsum_eq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hsub_mul : ∀ u : U, (M.submatrix f f *ᵥ x) u = (M *ᵥ y) (f u) := fun u ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    have hmap : ∑ u' ∈ (Finset.univ : Finset U), M (f u) (f u') * x u' =
        ∑ v ∈ Finset.univ.map ⟨f, hf⟩, M (f u) v * y v := by
      rw [Finset.sum_map]; exact Finset.sum_congr rfl fun u' _ ↦ by
        rw [Function.Embedding.coeFn_mk, hy_apply]
    rw [hmap]
    exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ by rw [hy_zero v hv, mul_zero]
  have hle_sq : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (M.submatrix f f)) xL‖ ^ 2 ≤
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M) (WithLp.toLp 2 y)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hL1 : ∀ u : U, ((Matrix.toEuclideanCLM (𝕜 := ℝ) (M.submatrix f f)) xL).ofLp u =
        (M *ᵥ y) (f u) := fun u ↦ by
      change (M.submatrix f f *ᵥ x) u = _
      exact hsub_mul u
    have hL2 : ∀ v : V, ((Matrix.toEuclideanCLM (𝕜 := ℝ) M) (WithLp.toLp 2 y)).ofLp v =
        (M *ᵥ y) v := fun _ ↦ rfl
    have hs1 : (∑ u : U, ((Matrix.toEuclideanCLM (𝕜 := ℝ) (M.submatrix f f)) xL).ofLp u ^ 2) =
        ∑ u : U, ((M *ᵥ y) (f u)) ^ 2 := Finset.sum_congr rfl fun u _ ↦ by rw [hL1 u]
    have hs2 : (∑ v : V, ((Matrix.toEuclideanCLM (𝕜 := ℝ) M) (WithLp.toLp 2 y)).ofLp v ^ 2) =
        ∑ v : V, ((M *ᵥ y) v) ^ 2 := Finset.sum_congr rfl fun v _ ↦ by rw [hL2 v]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hs1, hs2]
    rw [show ∑ u : U, ((M *ᵥ y) (f u)) ^ 2 =
      ∑ v ∈ Finset.univ.map ⟨f, hf⟩, ((M *ᵥ y) v) ^ 2 by rw [Finset.sum_map]; rfl]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  calc ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (M.submatrix f f)) xL‖
      ≤ ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M) (WithLp.toLp 2 y)‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle_sq
    _ ≤ ‖M‖ * ‖xL‖ := by
        simpa only [Matrix.l2_opNorm_toEuclideanCLM, hy_norm] using
          (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 y)

theorem balanced_sbm_connected_of_intra_and_opNorm {V κ : Type*} [Fintype V] [DecidableEq V]
    [Nonempty κ] {comm : V → κ} {m : ℕ} (hbal : IsBalancedPartition comm m) (hm : 1 ≤ m)
    {G : SimpleGraph V} {p r : unitInterval} {d₀ : ℝ}
    (hintra : ∀ v : V, d₀ ≤ (intraDegreeNat comm G v : ℝ))
    (hnorm_intra : ‖adjMatrixReal G - popAdjMatrix (balancedSBMEdgeProb comm p r)‖ < d₀)
    (hinter : Subsingleton κ ∨
      ‖adjMatrixReal G - popAdjMatrix (balancedSBMEdgeProb comm p r)‖ < (m : ℝ) * (r : ℝ)) :
    G.Connected := by
  classical
  set W : Matrix V V ℝ := adjMatrixReal G - popAdjMatrix (balancedSBMEdgeProb comm p r)
  have hnonempty_fib : ∀ c : κ, Nonempty {v : V // comm v = c} := fun c ↦ by
    have hcard_fib : (Finset.univ.filter fun v : V ↦ comm v = c).card = m :=
      (isBalancedPartition_iff comm m).mp hbal c
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (hcard_fib ▸ hm)
    exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩⟩
  obtain ⟨c₀⟩ := ‹Nonempty κ›; obtain ⟨v₀, _⟩ := hnonempty_fib c₀; have _ : Nonempty V := ⟨v₀⟩
  have hconn_fib : ∀ c : κ, (G.induce {v : V | comm v = c}).Connected :=
    fun c ↦ by
      let C_c := {v : V // comm v = c}; have _ : Nonempty C_c := hnonempty_fib c
      let G_c : SimpleGraph C_c := G.induce {v : V | comm v = c}
      have hsub_eq : adjMatrixReal G_c - popAdjMatrix (fun _ : Sym2 C_c ↦ p) =
          W.submatrix Subtype.val Subtype.val := by
        ext x y
        change adjMatrixReal G_c x y - popAdjMatrix (fun _ : Sym2 C_c ↦ p) x y =
          (adjMatrixReal G - popAdjMatrix (balancedSBMEdgeProb comm p r)) x.1 y.1
        rw [Matrix.sub_apply]
        by_cases hxy : x = y
        · subst hxy
          rw [adjMatrixReal_apply_of_not_adj (G_c.loopless.irrefl x), popAdjMatrix_apply_same,
            sub_zero, adjMatrixReal_apply_of_not_adj (G.loopless.irrefl x.1),
            popAdjMatrix_apply_same, sub_zero]
        · have hxy_val : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
          rw [popAdjMatrix_apply_of_ne _ hxy, popAdjMatrix_apply_of_ne _ hxy_val,
            balancedSBMEdgeProb_apply_of_eq p r (x.2.trans y.2.symm)]; congr 1
          by_cases hadj : G.Adj x.1 y.1
          · rw [adjMatrixReal_apply_of_adj (show G_c.Adj x y from hadj),
              adjMatrixReal_apply_of_adj hadj]
          · rw [adjMatrixReal_apply_of_not_adj (show ¬ G_c.Adj x y from hadj),
              adjMatrixReal_apply_of_not_adj hadj]
      have hdeg_c : ∀ x : C_c, d₀ ≤ (degreeNat G_c x : ℝ) := fun x ↦ by
        suffices h_eq : degreeNat G_c x = intraDegreeNat comm G x.1 by rw [h_eq]; exact hintra x.1
        let _ := Classical.decRel G.Adj
        rw [degreeNat_eq, intraDegreeNat, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y _ ↦ y.1)
          (fun y hy ↦ by
            rw [SimpleGraph.mem_neighborFinset] at hy
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2.trans x.2.symm, hy⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun u hu ↦ by
            obtain ⟨_, hc, ha⟩ := Finset.mem_filter.mp hu
            exact ⟨⟨u, hc.trans x.2⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha, rfl⟩)
      refine connected_of_min_degree_gt_opNorm (q := p) hdeg_c ?_
      change ‖adjMatrixReal G_c - popAdjMatrix (fun _ : Sym2 C_c ↦ p)‖ < d₀
      rw [hsub_eq]; exact (opNorm_submatrix_le Subtype.val_injective W).trans_lt hnorm_intra
  have hreach_same : ∀ {u v : V}, comm u = comm v → G.Reachable u v := fun {u v} hc ↦ by
    obtain ⟨walk⟩ := hconn_fib (comm v) ⟨u, hc⟩ ⟨v, rfl⟩
    exact (walk.map (SimpleGraph.Embedding.induce _).toHom).reachable
  refine ⟨fun u v ↦ ?_⟩; by_cases hc : comm u = comm v
  · exact hreach_same hc
  · rcases hinter with hsub | hnorm_r
    · exact absurd (Subsingleton.elim (comm u) (comm v)) hc
    · have hedge_between : ∃ u₁ v₁ : V, comm u₁ = comm u ∧ comm v₁ = comm v ∧ G.Adj u₁ v₁ := by
        by_contra hno; push Not at hno
        let x₁ : V → ℝ := fun z ↦ if comm z = comm u then 1 else 0
        let x₂ : V → ℝ := fun z ↦ if comm z = comm v then 1 else 0
        have hx₁_sq : x₁ ⬝ᵥ x₁ = (m : ℝ) := by
          have hp1 : ∀ z, x₁ z * x₁ z = if comm z = comm u then 1 else 0 := fun z ↦ by
            dsimp [x₁]; split_ifs <;> ring
          simp_rw [dotProduct, hp1, Finset.sum_boole, (isBalancedPartition_iff comm m).mp hbal _]
        have hx₂_sq : x₂ ⬝ᵥ x₂ = (m : ℝ) := by
          have hp2 : ∀ z, x₂ z * x₂ z = if comm z = comm v then 1 else 0 := fun z ↦ by
            dsimp [x₂]; split_ifs <;> ring
          simp_rw [dotProduct, hp2, Finset.sum_boole, (isBalancedPartition_iff comm m).mp hbal _]
        have hWx : x₁ ⬝ᵥ (W *ᵥ x₂) = -((m : ℝ) * (m : ℝ) * (r : ℝ)) := by
          simp only [dotProduct, Matrix.mulVec]
          have hrow : ∀ z : V, x₁ z * (∑ y : V, W z y * x₂ y) =
              if comm z = comm u then -((m : ℝ) * (r : ℝ)) else 0 := fun z ↦ by
            by_cases hz : comm z = comm u
            · rw [show x₁ z = 1 by simp [x₁, hz], one_mul, ite_eq_left_iff.mpr fun h ↦ absurd hz h]
              have hcol : ∀ y : V, W z y * x₂ y =
                  if comm y = comm v then -(r : ℝ) else 0 := fun y ↦ by
                by_cases hy : comm y = comm v
                · have hzy : z ≠ y := fun h ↦ hc (hz ▸ h ▸ hy)
                  have hcz : comm z ≠ comm y := by rw [hz, hy]; exact hc
                  simp only [W, Matrix.sub_apply, adjMatrixReal_apply_of_not_adj (hno z y hz hy),
                    popAdjMatrix_apply_of_ne _ hzy, balancedSBMEdgeProb_apply_of_ne p r hcz, x₂,
                    hy, ↓reduceIte, mul_one, zero_sub]
                · simp [x₂, hy]
              simp_rw [hcol, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                (isBalancedPartition_iff comm m).mp hbal (comm v), nsmul_eq_mul]; ring
            · simp [x₁, hz]
          simp_rw [hrow, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            (isBalancedPartition_iff comm m).mp hbal (comm u), nsmul_eq_mul]; ring
        have habs := abs_dotProduct_mulVec_le_opNorm W x₁ x₂
        have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm
        have hmr_nn : 0 ≤ (m : ℝ) * (m : ℝ) * (r : ℝ) :=
          mul_nonneg (mul_nonneg hm_pos.le hm_pos.le) r.2.1
        rw [hWx, abs_neg, abs_of_nonneg hmr_nn, hx₁_sq, hx₂_sq] at habs
        have hsqrt_sq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
          Real.mul_self_sqrt hm_pos.le
        have hmr_le : (m : ℝ) * (r : ℝ) ≤ ‖W‖ := by
          have habs' : (m : ℝ) * ((m : ℝ) * (r : ℝ)) ≤ (m : ℝ) * ‖W‖ := by
            calc (m : ℝ) * ((m : ℝ) * (r : ℝ)) = (m : ℝ) * (m : ℝ) * (r : ℝ) := by ring
              _ ≤ ‖W‖ * Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := habs
              _ = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * ‖W‖ := by ring
              _ = (m : ℝ) * ‖W‖ := by rw [hsqrt_sq]
          exact le_of_mul_le_mul_left habs' hm_pos
        linarith
      obtain ⟨u₁, v₁, hu₁, hv₁, hadj⟩ := hedge_between
      exact (hreach_same hu₁.symm).trans (hadj.reachable.trans (hreach_same hv₁))

/-- Leading population eigenvalue $\bar{\lambda}_1 = (m - 1) p + (k - 1) m r$ of a balanced
`k`-community SBM with `m` vertices per community. -/
def sbmPopLambda1 (k m : ℕ) (p r : unitInterval) : ℝ :=
  ((m : ℝ) - 1) * (p : ℝ) + ((k : ℝ) - 1) * (m : ℝ) * (r : ℝ)

theorem sbmPopLambda1_def (k m : ℕ) (p r : unitInterval) :
    sbmPopLambda1 k m p r = ((m : ℝ) - 1) * (p : ℝ) + ((k : ℝ) - 1) * (m : ℝ) * (r : ℝ) := by rfl

/-- Second population eigenvalue upper bound $\bar{\lambda}_2 = \max(0, m(p - r)) - p$ on the
subspace orthogonal to the all-ones vector for a balanced SBM of block size `m`. -/
def sbmPopLambda2 (m : ℕ) (p r : unitInterval) : ℝ :=
  max 0 ((m : ℝ) * ((p : ℝ) - (r : ℝ))) - (p : ℝ)

theorem sbmPopLambda2_def (m : ℕ) (p r : unitInterval) :
    sbmPopLambda2 m p r = max 0 ((m : ℝ) * ((p : ℝ) - (r : ℝ))) - (p : ℝ) := by rfl

theorem sbm_popDegree_eq {V κ : Type*} [Fintype V] [Fintype κ]
    {comm : V → κ} {m : ℕ} (hbal : IsBalancedPartition comm m) (hm : 1 ≤ m)
    (p r : unitInterval) (v : V) :
    popDegree (balancedSBMEdgeProb comm p r) v = sbmPopLambda1 (Fintype.card κ) m p r := by
  classical
  have hk_pos : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr ⟨comm v⟩
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hn_eq : (Fintype.card V : ℝ) = (Fintype.card κ : ℝ) * (m : ℝ) := by
    exact_mod_cast card_eq_mul_of_isBalancedPartition hbal
  rw [popDegree_def, sbmPopLambda1_def]
  have hpoint : ∀ u ∈ Finset.univ.erase v,
      (balancedSBMEdgeProb comm p r s(v, u) : ℝ) =
        (r : ℝ) + if comm u = comm v then (p : ℝ) - (r : ℝ) else 0 := fun u _ ↦ by
    by_cases hc : comm u = comm v
    · rw [balancedSBMEdgeProb_apply_of_eq p r hc.symm, ite_eq_left_iff.mpr fun h ↦ absurd hc h]
      ring
    · rw [balancedSBMEdgeProb_apply_of_ne p r fun h ↦ hc h.symm,
        ite_eq_right_iff.mpr fun h ↦ absurd h hc, add_zero]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub hV_pos, Nat.cast_one]
  have hfib_er : ∑ u ∈ Finset.univ.erase v, (if comm u = comm v then (p : ℝ) - (r : ℝ) else 0) =
      ((m : ℝ) - 1) * ((p : ℝ) - (r : ℝ)) := by
    have hfilt : (Finset.univ.erase v).filter (fun u ↦ comm u = comm v) =
        (Finset.univ.filter fun u ↦ comm u = comm v).erase v := by ext u; simp [and_comm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const,
      Finset.card_erase_of_mem (by simp), (isBalancedPartition_iff comm m).mp hbal (comm v),
      nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
  rw [hfib_er, hn_eq]; ring

/-- Constant unit vector `v ↦ 1 / √|V|` on a finite vertex type `V`. -/
@[expose] def uniformUnitVec (V : Type*) [Fintype V] : V → ℝ :=
  fun _ ↦ 1 / Real.sqrt (Fintype.card V : ℝ)

theorem uniformUnitVec_apply {V : Type*} [Fintype V] (v : V) :
    uniformUnitVec V v = 1 / Real.sqrt (Fintype.card V : ℝ) := by rfl

theorem uniformUnitVec_dotProduct_self {V : Type*} [Fintype V] [Nonempty V] :
    uniformUnitVec V ⬝ᵥ uniformUnitVec V = 1 := by
  have hpos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [uniformUnitVec, dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
  rw [← mul_inv, Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']

theorem popAdjMatrix_sbm_mulVec_uniformUnitVec {V κ : Type*} [Fintype V] [Fintype κ]
    {comm : V → κ} {m : ℕ} (hbal : IsBalancedPartition comm m) (hm : 1 ≤ m) (p r : unitInterval) :
    popAdjMatrix (balancedSBMEdgeProb comm p r) *ᵥ uniformUnitVec V =
      sbmPopLambda1 (Fintype.card κ) m p r • uniformUnitVec V := by
  have heq : uniformUnitVec V = (1 / Real.sqrt (Fintype.card V : ℝ)) • (1 : V → ℝ) := by
    ext v; simp [uniformUnitVec]
  rw [heq, Matrix.mulVec_smul, smul_comm]; congr 1; ext v
  rw [popAdjMatrix_mulVec_one, sbm_popDegree_eq hbal hm p r v, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one]

theorem dotProduct_popAdjMatrix_sbm_orth_le {V κ : Type*} [Fintype V] [Finite κ]
    [Nonempty V] {comm : V → κ} {m : ℕ} (hbal : IsBalancedPartition comm m)
    (p r : unitInterval) {w : V → ℝ} (horth : uniformUnitVec V ⬝ᵥ w = 0) :
    w ⬝ᵥ (popAdjMatrix (balancedSBMEdgeProb comm p r) *ᵥ w) ≤ sbmPopLambda2 m p r * (w ⬝ᵥ w) := by
  classical
  let _ := Fintype.ofFinite κ
  have hpos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_ne : (1 : ℝ) / Real.sqrt (Fintype.card V : ℝ) ≠ 0 :=
    one_div_ne_zero (Real.sqrt_ne_zero'.mpr hpos)
  have hw_sum : ∑ v : V, w v = 0 := by
    have h1 : (1 / Real.sqrt (Fintype.card V : ℝ)) * ∑ v : V, w v = 0 := by
      simpa only [uniformUnitVec, dotProduct, Finset.mul_sum] using horth
    exact (mul_eq_zero.mp h1).resolve_left hc_ne
  let Ā := popAdjMatrix (balancedSBMEdgeProb comm p r)
  have hentry : ∀ u v : V, Ā u v =
      (if comm u = comm v then (p : ℝ) - (r : ℝ) else 0) + (r : ℝ) -
        (if u = v then (p : ℝ) else 0) := fun u v ↦ by
    change popAdjMatrix (balancedSBMEdgeProb comm p r) u v = _
    by_cases huv : u = v
    · subst huv; simp
    · rw [popAdjMatrix_apply_of_ne _ huv, ite_eq_right_iff.mpr fun h ↦ absurd h huv]
      by_cases hc : comm u = comm v
      · rw [balancedSBMEdgeProb_apply_of_eq p r hc, ite_eq_left_iff.mpr fun h ↦ absurd hc h]; ring
      · rw [balancedSBMEdgeProb_apply_of_ne p r hc, ite_eq_right_iff.mpr fun h ↦ absurd h hc]; ring
  set S : κ → ℝ := fun c ↦ ∑ v ∈ Finset.univ.filter (fun z ↦ comm z = c), w v
  have hquad : w ⬝ᵥ (Ā *ᵥ w) =
      ((p : ℝ) - (r : ℝ)) * (∑ c : κ, (S c) ^ 2) - (p : ℝ) * (w ⬝ᵥ w) := by
    have hAw : ∀ u : V, (Ā *ᵥ w) u = ((p : ℝ) - (r : ℝ)) * S (comm u) - (p : ℝ) * w u := fun u ↦ by
      simp only [Matrix.mulVec, dotProduct]
      have hexp : ∀ v : V, Ā u v * w v =
          (if comm v = comm u then ((p : ℝ) - (r : ℝ)) * w v else 0) + (r : ℝ) * w v -
            (if v = u then (p : ℝ) * w v else 0) := fun v ↦ by
        rw [hentry u v]
        by_cases hc : comm u = comm v
        · by_cases huv : u = v
          · subst huv; simp; ring
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h,
              ite_eq_right_iff.mpr fun h ↦ absurd h huv,
              ite_eq_left_iff.mpr fun h ↦ absurd hc.symm h,
              ite_eq_right_iff.mpr fun h ↦ absurd h.symm huv]; ring
        · have huv : u ≠ v := fun h ↦ hc (congrArg comm h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc,
            ite_eq_right_iff.mpr fun h ↦ absurd h huv,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hc,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm huv]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum,
        mul_zero, add_zero, Finset.sum_ite_eq' Finset.univ u, Finset.mem_univ]
      simp only [↓reduceIte]
      have hcomm_sum : (∑ x : V, if comm x = comm u then ((p : ℝ) - (r : ℝ)) * w x else 0) =
          ((p : ℝ) - (r : ℝ)) * S (comm u) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
      rw [hcomm_sum]
    simp only [dotProduct, hAw]
    have hpt : ∀ u : V, w u * (((p : ℝ) - (r : ℝ)) * S (comm u) - (p : ℝ) * w u) =
        ((p : ℝ) - (r : ℝ)) * (w u * S (comm u)) - (p : ℝ) * (w u * w u) := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hfib : ∑ u : V, w u * S (comm u) = ∑ c : κ, (S c) ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := comm) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have h1 : ∑ i ∈ Finset.univ with comm i = c, w i * S (comm i) =
          ∑ i ∈ Finset.univ with comm i = c, w i * S c :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [h1, ← Finset.sum_mul, sq]
    rw [hfib]
  have hcs_sum : ∑ c : κ, (S c) ^ 2 ≤ (m : ℝ) * (w ⬝ᵥ w) := by
    have hcs_c : ∀ c : κ, (S c) ^ 2 ≤
        (m : ℝ) * ∑ v ∈ Finset.univ.filter (fun z ↦ comm z = c), (w v) ^ 2 := fun c ↦ by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ.filter fun z : V ↦ comm z = c) (fun _ ↦ (1 : ℝ)) w
      simpa only [one_pow, Finset.sum_const, (isBalancedPartition_iff comm m).mp hbal c,
        nsmul_eq_mul, mul_one, one_mul] using h1
    calc ∑ c : κ, (S c) ^ 2
        ≤ ∑ c : κ, (m : ℝ) * ∑ v ∈ Finset.univ.filter (fun z ↦ comm z = c), (w v) ^ 2 :=
          Finset.sum_le_sum fun c _ ↦ hcs_c c
      _ = (m : ℝ) * ∑ v : V, (w v) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (g := comm) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)]
      _ = (m : ℝ) * (w ⬝ᵥ w) := by simp [dotProduct, sq]
  have hS_nn : 0 ≤ ∑ c : κ, (S c) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  change w ⬝ᵥ (Ā *ᵥ w) ≤ _
  rw [hquad, sbmPopLambda2_def]
  rcases le_or_gt (r : ℝ) (p : ℝ) with hrp | hpr
  · rw [max_eq_right (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hrp))]
    nlinarith [mul_le_mul_of_nonneg_left hcs_sum (sub_nonneg.mpr hrp)]
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (sub_nonpos.mpr hpr.le)),
      zero_sub, neg_mul]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpr.le) hS_nn]

theorem sbmPopLambda1_sub_sbmPopLambda2 {k m : ℕ} (hk : 1 ≤ k) (p r : unitInterval) :
    sbmPopLambda1 k m p r - sbmPopLambda2 m p r =
      min ((m : ℝ) * ((p : ℝ) + ((k : ℝ) - 1) * (r : ℝ))) (((k * m : ℕ) : ℝ) * (r : ℝ)) := by
  rw [sbmPopLambda1_def, sbmPopLambda2_def, Nat.cast_mul]
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rcases le_or_gt (r : ℝ) (p : ℝ) with hrp | hpr
  · rw [max_eq_right (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hrp)),
      min_eq_right (by nlinarith [Nat.cast_nonneg (α := ℝ) m])]; ring
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (sub_nonpos.mpr hpr.le)),
      min_eq_left (by nlinarith [Nat.cast_nonneg (α := ℝ) m])]; ring

theorem maxEigenvalue_popAdjMatrix_sbm {V κ : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype κ] {comm : V → κ} {m : ℕ} (hbal : IsBalancedPartition comm m)
    (hm : 1 ≤ m) (p r : unitInterval) :
    (isHermitian_popAdjMatrix (balancedSBMEdgeProb comm p r)).maxEigenvalue =
      sbmPopLambda1 (Fintype.card κ) m p r := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hk : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr ⟨comm v₀⟩
  let hĀ := isHermitian_popAdjMatrix (balancedSBMEdgeProb comm p r)
  set Ā := popAdjMatrix (balancedSBMEdgeProb comm p r)
  set lam₁ := sbmPopLambda1 (Fintype.card κ) m p r
  set lam₂ := sbmPopLambda2 m p r
  have hgap_nn : lam₂ ≤ lam₁ := by
    have hdiff := sbmPopLambda1_sub_sbmPopLambda2 (m := m) hk p r
    have hmin_nn : 0 ≤ min ((m : ℝ) * ((p : ℝ) + ((Fintype.card κ : ℝ) - 1) * (r : ℝ)))
        (((Fintype.card κ * m : ℕ) : ℝ) * (r : ℝ)) := by
      refine le_min ?_ (mul_nonneg (Nat.cast_nonneg _) r.2.1)
      have hk1 : (0 : ℝ) ≤ (Fintype.card κ : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hk
        linarith
      exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg p.2.1 (mul_nonneg hk1 r.2.1))
    linarith
  have hv1 : uniformUnitVec V ⬝ᵥ uniformUnitVec V = 1 := uniformUnitVec_dotProduct_self
  have heig : Ā *ᵥ uniformUnitVec V = lam₁ • uniformUnitVec V :=
    popAdjMatrix_sbm_mulVec_uniformUnitVec hbal hm p r
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu1, hĀu⟩ := exists_unit_maxEigenvector hĀ
    set α : ℝ := uniformUnitVec V ⬝ᵥ u
    set w : V → ℝ := u - α • uniformUnitVec V
    have hvw : uniformUnitVec V ⬝ᵥ w = 0 := by simp [w, dotProduct_sub, dotProduct_smul, hv1, α]
    have hu_eq : u = α • uniformUnitVec V + w := by simp [w]
    have hnorm_split : α ^ 2 + w ⬝ᵥ w = 1 := by
      have h1 : u ⬝ᵥ u = α ^ 2 * (uniformUnitVec V ⬝ᵥ uniformUnitVec V) +
          2 * α * (uniformUnitVec V ⬝ᵥ w) + w ⬝ᵥ w := by
        conv_lhs => rw [hu_eq]
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm w (uniformUnitVec V)]; ring
      rw [hu1, hv1, hvw] at h1; linarith
    have hquad_u : u ⬝ᵥ (Ā *ᵥ u) = lam₁ * α ^ 2 + w ⬝ᵥ (Ā *ᵥ w) := by
      conv_lhs => rw [hu_eq]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, heig, add_dotProduct, dotProduct_add,
        dotProduct_add]
      have hcross1 : (α • uniformUnitVec V) ⬝ᵥ (Ā *ᵥ w) = 0 := by
        rw [smul_dotProduct, (isSymm_popAdjMatrix _).dotProduct_mulVec_comm,
          dotProduct_comm w _, heig, smul_dotProduct, smul_eq_mul, smul_eq_mul, hvw, mul_zero,
          mul_zero]
      have hcross2 : w ⬝ᵥ (α • (lam₁ • uniformUnitVec V)) = 0 := by
        rw [dotProduct_smul, dotProduct_smul, dotProduct_comm w _, hvw, smul_zero, smul_zero]
      rw [hcross1, hcross2, add_zero, zero_add, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        hv1]; simp only [smul_eq_mul]; ring
    have hw_le : w ⬝ᵥ (Ā *ᵥ w) ≤ lam₁ * (w ⬝ᵥ w) :=
      (dotProduct_popAdjMatrix_sbm_orth_le hbal p r hvw).trans
        (mul_le_mul_of_nonneg_right hgap_nn (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _))
    have hu_ray : u ⬝ᵥ (Ā *ᵥ u) = hĀ.maxEigenvalue := by
      rw [hĀu, dotProduct_smul, smul_eq_mul, hu1, mul_one]
    have hfinal : hĀ.maxEigenvalue ≤ lam₁ * (α ^ 2 + w ⬝ᵥ w) := by linarith
    rwa [hnorm_split, mul_one] at hfinal
  · have hray := hĀ.dotProduct_le_maxEigenvalue_mul (uniformUnitVec V)
    change uniformUnitVec V ⬝ᵥ (Ā *ᵥ uniformUnitVec V) ≤ hĀ.maxEigenvalue * _ at hray
    rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at hray
    exact hray

theorem eigenvalues₀_one_le_add_opNorm {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hB : B.IsHermitian) (hcard : 2 ≤ Fintype.card V)
    {v_star : V → ℝ} {lam₂ : ℝ}
    (hlam₂ : ∀ w : V → ℝ, v_star ⬝ᵥ w = 0 → w ⬝ᵥ (A *ᵥ w) ≤ lam₂ * (w ⬝ᵥ w)) :
    hB.eigenvalues₀ ⟨1, by omega⟩ ≤ lam₂ + ‖B - A‖ := by
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  set b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V))
  set i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  set i₁ : Fin (Fintype.card V) := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  set b₀ : V → ℝ := (b i₀).ofLp
  set b₁ : V → ℝ := (b i₁).ofLp
  have hb0_unit : b₀ ⬝ᵥ b₀ = 1 := by
    have h1 : ‖b i₀‖ ^ 2 = 1 := by rw [b.orthonormal.1 i₀, one_pow]
    rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
  have hb1_unit : b₁ ⬝ᵥ b₁ = 1 := by
    have h1 : ‖b i₁‖ ^ 2 = 1 := by rw [b.orthonormal.1 i₁, one_pow]
    rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
  have hb01_orth : b₀ ⬝ᵥ b₁ = 0 := by
    have h1 : ⟪b i₁, b i₀⟫_ℝ = 0 := b.orthonormal.2 hi01.symm
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
  have hb0_eig : B *ᵥ b₀ = hB.eigenvalues₀ i₀ • b₀ := by
    rw [Matrix.IsHermitian.eigenvalues₀]
    exact congrArg WithLp.ofLp (hT.apply_eigenvectorBasis finrank_euclideanSpace i₀)
  have hb1_eig : B *ᵥ b₁ = hB.eigenvalues₀ i₁ • b₁ := by
    rw [Matrix.IsHermitian.eigenvalues₀]
    exact congrArg WithLp.ofLp (hT.apply_eigenvectorBasis finrank_euclideanSpace i₁)
  have heig_le : hB.eigenvalues₀ i₁ ≤ hB.eigenvalues₀ i₀ :=
    hB.eigenvalues₀_antitone (Fin.zero_le i₁)
  have hex_w : ∃ w : V → ℝ, v_star ⬝ᵥ w = 0 ∧ 0 < w ⬝ᵥ w ∧
      hB.eigenvalues₀ i₁ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (B *ᵥ w) := by
    by_cases hv1 : v_star ⬝ᵥ b₁ = 0
    · refine ⟨b₁, hv1, by rw [hb1_unit]; exact zero_lt_one, ?_⟩
      rw [hb1_eig, dotProduct_smul, smul_eq_mul]
    · set c₀ : ℝ := v_star ⬝ᵥ b₁; set c₁ : ℝ := -(v_star ⬝ᵥ b₀)
      let w : V → ℝ := c₀ • b₀ + c₁ • b₁
      have hw_orth : v_star ⬝ᵥ w = 0 := by
        simp only [w, dotProduct_add, dotProduct_smul, smul_eq_mul, c₀, c₁]; ring
      have hww : w ⬝ᵥ w = c₀ ^ 2 + c₁ ^ 2 := by
        simp only [w, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          hb0_unit, hb1_unit, hb01_orth, dotProduct_comm b₁ b₀]; ring
      have hww_pos : 0 < w ⬝ᵥ w :=
        hww ▸ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv1) (sq_nonneg _)
      have hBw : w ⬝ᵥ (B *ᵥ w) = hB.eigenvalues₀ i₀ * c₀ ^ 2 + hB.eigenvalues₀ i₁ * c₁ ^ 2 := by
        simp only [w, Matrix.mulVec_add, Matrix.mulVec_smul, hb0_eig, hb1_eig, add_dotProduct,
          dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hb0_unit, hb1_unit,
          hb01_orth, dotProduct_comm b₁ b₀]; ring
      exact ⟨w, hw_orth, hww_pos, by rw [hww, hBw]; nlinarith [sq_nonneg c₀]⟩
  obtain ⟨w, hw_orth, hww_pos, hBw_ge⟩ := hex_w
  have hBA : w ⬝ᵥ (B *ᵥ w) ≤ (lam₂ + ‖B - A‖) * (w ⬝ᵥ w) := by
    have hsplit : w ⬝ᵥ (B *ᵥ w) = w ⬝ᵥ (A *ᵥ w) + w ⬝ᵥ ((B - A) *ᵥ w) := by
      conv_lhs => rw [show B = A + (B - A) from (add_sub_cancel A B).symm]
      rw [Matrix.add_mulVec, dotProduct_add]
    have h2 : |w ⬝ᵥ ((B - A) *ᵥ w)| ≤ ‖B - A‖ * (w ⬝ᵥ w) :=
      abs_dotProduct_mulVec_self_le_opNorm (B - A) w
    linarith [hlam₂ w hw_orth, (le_abs_self _).trans h2]
  exact le_of_mul_le_mul_right (hBw_ge.trans hBA) hww_pos

theorem adjSpectralRadius_eq_hermitian_maxEigenvalue {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius = (isHermitian_adjMatrixReal G).maxEigenvalue := by
  rw [SimpleGraph.adjSpectralRadius_def, ← adjMatrixReal_eq G,
    (isSymm_adjMatrixReal G).realSpectralRadius_eq_maxEigenvalue_of_nonneg
      (adjMatrixReal_nonneg G),
    (isSymm_adjMatrixReal G).maxEigenvalue_eq_eigenvalues₀_zero,
    Matrix.IsHermitian.maxEigenvalue_def]

theorem adjSpectralRadius_and_gap_of_pop_bounds {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (hcard : 2 ≤ Fintype.card V) {G : SimpleGraph V} [DecidableRel G.Adj]
    {A_pop : Matrix V V ℝ} (hA_pop : A_pop.IsHermitian) {v_star : V → ℝ} {lam₁ lam₂ : ℝ}
    (hlam₁ : hA_pop.maxEigenvalue = lam₁)
    (hlam₂ : ∀ w : V → ℝ, v_star ⬝ᵥ w = 0 → w ⬝ᵥ (A_pop *ᵥ w) ≤ lam₂ * (w ⬝ᵥ w)) :
    |G.adjSpectralRadius - lam₁| ≤ ‖adjMatrixReal G - A_pop‖ ∧
      (lam₁ - lam₂) - 2 * ‖adjMatrixReal G - A_pop‖ ≤ adjSpectralGap G := by
  let hAG := isHermitian_adjMatrixReal G
  have hrad_eq := adjSpectralRadius_eq_hermitian_maxEigenvalue G
  have habs : |hAG.maxEigenvalue - lam₁| ≤ ‖adjMatrixReal G - A_pop‖ := by
    rw [← hlam₁]; exact hAG.abs_maxEigenvalue_sub_le_l2_opNorm hA_pop
  have h2_eq : secondAdjEigenvalue G = hAG.eigenvalues₀ ⟨1, by omega⟩ := by
    rw [secondAdjEigenvalue_def]
    change (if h : 2 ≤ Fintype.card V then G.adjEigenvalues ⟨1, by omega⟩ else 0) = _
    rw [dite_eq_left_iff.mpr fun h ↦ absurd hcard h, SimpleGraph.adjEigenvalues_def]
    congr 1; exact (adjMatrixReal_eq G).symm
  have h2_le : secondAdjEigenvalue G ≤ lam₂ + ‖adjMatrixReal G - A_pop‖ := by
    rw [h2_eq]; exact eigenvalues₀_one_le_add_opNorm hAG hcard hlam₂
  have hgap_eq : adjSpectralGap G = hAG.maxEigenvalue - secondAdjEigenvalue G := by
    rw [adjSpectralGap_def, hrad_eq]
  rw [hrad_eq, hgap_eq]
  exact ⟨habs, by linarith [(abs_le.mp habs).1]⟩

end ConnectivityAndSpectrum

end Papers.arxiv_2606_07459
