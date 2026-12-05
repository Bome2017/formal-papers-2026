module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "Edges of the uniform random
   forest of $K_n$ are pairwise negatively correlated for every $n$", arXiv:2609.26134 (v1),
   https://arxiv.org/abs/2609.26134. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Core Carriers, Moment Statistics, and Orbit Invariance on Complete Graphs

This module develops the foundational combinatorial and probabilistic carriers for the uniform
random forest of the complete simple graph $K_n$ on `Fin n` (`⊤ : SimpleGraph (Fin n)`), proved
entirely under standard Lean axioms:

* Finite sets of forests (`completeForestFinset n`) and spanning trees (`completeTreeFinset n`)
  on `Fin n`, with forest count $A(n)$ (`forestCount n`), uniform probability mass function
  (`uniformCompleteForestPMF n`), event probability (`forestProb`), expectation (`forestExpect`),
  and variance (`forestVar`), bridged directly to `MeasureTheory.Measure.uniformOfFinset` and
  Bochner integration against `(uniformCompleteForestPMF n).toMeasure`.
* Forest statistics: connected-component count $c(F)$ (`compCount`), edge count $m(F)$
  (`edgeCount`), degree-square sum $D(F)$ (`degSqSum`), Euler forest relation $m(F) + c(F) = n$,
  integer moment sums (`sumComp`, `sumCompFalling`, `sumDegSq`), and expectations (`meanComp`,
  `secondMomentComp`, `meanEdge`, `meanDegSq`).
* Automorphism-orbit transitivity under `Equiv.Perm (Fin n)` acting via `Equiv.simpleGraph` on
  single edges and unordered pairs of distinct edges (adjacent vs. vertex-disjoint dichotomy),
  identifying arbitrary edge and edge-pair forest counts (`forestsWithEdge`, `forestsWithPair`)
  with the canonical fixed-configuration counts $N_e(n)$, $N_{\mathrm{adj}}(n)$, and
  $N_{\mathrm{dis}}(n)$ (`edgeForestCount`, `adjForestCount`, `disForestCount`), together with
  the integer correlation inequalities `AdjOrbitIneq`, `StrictAdjOrbitIneq`, `DisOrbitIneq`, and
  `StrictDisOrbitIneq`.
* Tree-count formulas (`treeFormula`, `treeEdgeFormula`, `treeAdjFormula`, `treeDisFormula`),
  tree degree-square sum (`treeDegSqSum`, `treeDegSqFormula`), normalised forest count $a_n$
  (`normForestCount`, `normForestCountRat`), exact disjoint-orbit reduction $\Delta(n)$ and
  remainder $R(n, \mu)$ (`disjointDelta`, `deltaRem`), peeling and limiting Stirling kernels
  (`peelKernel`, `limitKernel`, `forestEgfTerm`, `kernelRatio`, `shiftedKernelRatio`),
  component-marking weights (`markTau`, `markSigma`), and degree-square decomposition functions
  (`degSqPhi`, `degSqParabola`).
-/

public section

namespace Papers.arxiv_2609_26134

open scoped BigOperators ENNReal NNReal
open MeasureTheory

/-! ### Forests, spanning trees, and uniform forest measure on $K_n$ -/

/-- The `Finset` of all forests of $K_n$ on `Fin n`, represented as acyclic simple graphs. -/
noncomputable def completeForestFinset (n : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical exact Finset.univ.filter fun F : SimpleGraph (Fin n) ↦ F.IsAcyclic

theorem completeForestFinset_def (n : ℕ)
    [DecidablePred fun F : SimpleGraph (Fin n) ↦ F.IsAcyclic] :
    completeForestFinset n = Finset.univ.filter fun F : SimpleGraph (Fin n) ↦ F.IsAcyclic := by
  unfold completeForestFinset
  exact Finset.filter_congr_decidable _ _ _

@[simp, grind =]
theorem mem_completeForestFinset_iff {n : ℕ} {F : SimpleGraph (Fin n)} :
    F ∈ completeForestFinset n ↔ F.IsAcyclic := by
  classical simp [completeForestFinset_def]

theorem bot_mem_completeForestFinset (n : ℕ) :
    (⊥ : SimpleGraph (Fin n)) ∈ completeForestFinset n :=
  mem_completeForestFinset_iff.mpr SimpleGraph.isAcyclic_bot

theorem completeForestFinset_nonempty (n : ℕ) : (completeForestFinset n).Nonempty :=
  ⟨⊥, bot_mem_completeForestFinset n⟩

/-- Total number $A(n)$ of forests of the complete graph $K_n$ on `Fin n`. -/
noncomputable def forestCount (n : ℕ) : ℕ := (completeForestFinset n).card

theorem forestCount_def (n : ℕ) : forestCount n = (completeForestFinset n).card := by rfl

theorem forestCount_pos (n : ℕ) : 0 < forestCount n :=
  Finset.card_pos.mpr (completeForestFinset_nonempty n)

theorem forestCount_ne_zero (n : ℕ) : forestCount n ≠ 0 := (forestCount_pos n).ne'

private theorem eq_bot_of_subsingleton {V : Type*} [Subsingleton V] (F : SimpleGraph V) :
    F = ⊥ := by
  ext u v; simp [Subsingleton.elim u v]

private theorem isAcyclic_of_edgeSet_subsingleton {V : Type*} {G : SimpleGraph V}
    (hG : G.edgeSet.Subsingleton) : G.IsAcyclic := by
  intro u c hc
  have hlen : 3 ≤ c.edges.length := c.length_edges ▸ hc.three_le_length
  rcases h : c.edges with _ | ⟨e₁, _ | ⟨e₂, rest⟩⟩
  · simp [h] at hlen
  · simp [h] at hlen
  · have hnodup : (e₁ :: e₂ :: rest).Nodup := h ▸ hc.edges_nodup
    have heq : e₁ = e₂ :=
      hG (c.edges_subset_edgeSet (by simp [h])) (c.edges_subset_edgeSet (by simp [h]))
    exact (List.nodup_cons.mp hnodup).1 (by simp [heq])

@[simp]
theorem forestCount_zero : forestCount 0 = 1 := by
  rw [forestCount_def]
  have h : completeForestFinset 0 = {⊥} := by
    ext F; simp [eq_bot_of_subsingleton F, SimpleGraph.isAcyclic_bot]
  rw [h, Finset.card_singleton]

@[simp]
theorem forestCount_one : forestCount 1 = 1 := by
  rw [forestCount_def]
  have h : completeForestFinset 1 = {⊥} := by
    ext F; simp [eq_bot_of_subsingleton F, SimpleGraph.isAcyclic_bot]
  rw [h, Finset.card_singleton]

private theorem fin_two_graph_eq_bot_or_top (F : SimpleGraph (Fin 2)) : F = ⊥ ∨ F = ⊤ := by
  by_cases h : F.Adj 0 1
  · right; ext u v; fin_cases u <;> fin_cases v <;> simp [h, h.symm]
  · left; ext u v; fin_cases u <;> fin_cases v <;> simp [h, SimpleGraph.adj_comm]

private theorem isAcyclic_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsAcyclic := by
  refine isAcyclic_of_edgeSet_subsingleton fun e₁ he₁ e₂ he₂ ↦ ?_
  rcases e₁ with ⟨u₁, v₁⟩; rcases e₂ with ⟨u₂, v₂⟩
  simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he₁ he₂
  fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;> simp_all

@[simp]
theorem forestCount_two : forestCount 2 = 2 := by
  classical
  rw [forestCount_def]
  have h : completeForestFinset 2 = {⊥, ⊤} := by
    ext F
    simp only [mem_completeForestFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun _ ↦ fin_two_graph_eq_bot_or_top F,
      by rintro (rfl | rfl); exacts [SimpleGraph.isAcyclic_bot, isAcyclic_top_fin_two]⟩
  have hne : (⊥ : SimpleGraph (Fin 2)) ≠ ⊤ := fun hbt ↦ by
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
    rw [← hbt] at hadj; exact hadj
  rw [h, Finset.card_pair hne]

/-- The `Finset` of all spanning trees of $K_n$ on `Fin n`. -/
noncomputable def completeTreeFinset (n : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical exact Finset.univ.filter fun T : SimpleGraph (Fin n) ↦ T.IsTree

theorem completeTreeFinset_def (n : ℕ) [DecidablePred fun T : SimpleGraph (Fin n) ↦ T.IsTree] :
    completeTreeFinset n = Finset.univ.filter fun T : SimpleGraph (Fin n) ↦ T.IsTree := by
  unfold completeTreeFinset
  exact Finset.filter_congr_decidable _ _ _

@[simp, grind =]
theorem mem_completeTreeFinset_iff {n : ℕ} {T : SimpleGraph (Fin n)} :
    T ∈ completeTreeFinset n ↔ T.IsTree := by
  classical simp [completeTreeFinset_def]

/-- The uniform probability mass function on all forests of $K_n$. -/
noncomputable def uniformCompleteForestPMF (n : ℕ) : PMF (SimpleGraph (Fin n)) := by
  classical
  refine PMF.ofFinset
    (fun F ↦ if F ∈ completeForestFinset n then ((forestCount n : ℝ≥0∞))⁻¹ else 0)
    (completeForestFinset n) ?_ (fun F hF ↦ by simp [hF])
  rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul, ← forestCount_def]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (forestCount_ne_zero n))
    (ENNReal.natCast_ne_top _)

theorem uniformCompleteForestPMF_def (n : ℕ) :
    (uniformCompleteForestPMF n : SimpleGraph (Fin n) → ℝ≥0∞) =
      fun F ↦ by classical exact if F.IsAcyclic then ((forestCount n : ℝ≥0∞))⁻¹ else 0 := by
  ext F; classical
  change (if F ∈ completeForestFinset n then ((forestCount n : ℝ≥0∞))⁻¹ else 0) = _
  simp

@[simp, grind =]
theorem uniformCompleteForestPMF_apply (n : ℕ) (F : SimpleGraph (Fin n))
    [Decidable F.IsAcyclic] :
    uniformCompleteForestPMF n F = if F.IsAcyclic then ((forestCount n : ℝ≥0∞))⁻¹ else 0 := by
  have h := congr_fun (uniformCompleteForestPMF_def n) F
  rw [h]
  split_ifs <;> rfl

@[simp]
theorem support_uniformCompleteForestPMF (n : ℕ) :
    (uniformCompleteForestPMF n).support = {F : SimpleGraph (Fin n) | F.IsAcyclic} := by
  classical ext F; simp [PMF.mem_support_iff]

theorem toMeasure_uniformCompleteForestPMF (n : ℕ)
    [MeasurableSpace (SimpleGraph (Fin n))] [MeasurableSingletonClass (SimpleGraph (Fin n))] :
    (uniformCompleteForestPMF n).toMeasure =
      MeasureTheory.Measure.uniformOfFinset (completeForestFinset n) := by
  classical
  ext s _
  rw [PMF.toMeasure_apply_fintype, MeasureTheory.Measure.uniformOfFinset_apply]
  have hsum :
      (∑ F : SimpleGraph (Fin n), s.indicator (uniformCompleteForestPMF n) F) =
        ∑ F ∈ (completeForestFinset n).filter (· ∈ s), ((forestCount n : ℝ≥0∞))⁻¹ := by
    rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ (completeForestFinset n))]
    · refine Finset.sum_congr rfl fun F hF ↦ ?_
      have hFa : F.IsAcyclic := mem_completeForestFinset_iff.mp hF
      by_cases hFs : F ∈ s <;> simp [hFs, hFa]
    · intro F _ hF
      have hFa : ¬ F.IsAcyclic := fun ha ↦ hF (mem_completeForestFinset_iff.mpr ha)
      simp [hFa]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, forestCount_def]

/-- Uniform forest probability $\mathbf{P}(P(F_n))$ of a graph property `P` on $K_n$. -/
noncomputable def forestProb (n : ℕ) (P : SimpleGraph (Fin n) → Prop) : ℝ := by
  classical exact (((completeForestFinset n).filter P).card : ℝ) / (forestCount n : ℝ)

theorem forestProb_def (n : ℕ) (P : SimpleGraph (Fin n) → Prop) [DecidablePred P] :
    forestProb n P = (((completeForestFinset n).filter P).card : ℝ) / (forestCount n : ℝ) := by
  unfold forestProb
  rw [Finset.filter_congr_decidable (completeForestFinset n) P _]

theorem forestProb_congr {n : ℕ} {P Q : SimpleGraph (Fin n) → Prop}
    (h : ∀ F, F.IsAcyclic → (P F ↔ Q F)) : forestProb n P = forestProb n Q := by
  classical
  rw [forestProb_def, forestProb_def]
  have hfilt : (completeForestFinset n).filter P = (completeForestFinset n).filter Q :=
    Finset.filter_congr fun F hF ↦ h F (mem_completeForestFinset_iff.mp hF)
  rw [hfilt]

theorem forestProb_nonneg (n : ℕ) (P : SimpleGraph (Fin n) → Prop) : 0 ≤ forestProb n P := by
  classical rw [forestProb_def]; positivity

theorem forestProb_le_one (n : ℕ) (P : SimpleGraph (Fin n) → Prop) : forestProb n P ≤ 1 := by
  classical
  rw [forestProb_def, div_le_one (Nat.cast_pos.mpr (forestCount_pos n)), forestCount_def]
  exact_mod_cast Finset.card_filter_le _ _

theorem forestProb_eq_measureReal (n : ℕ) (P : SimpleGraph (Fin n) → Prop)
    [MeasurableSpace (SimpleGraph (Fin n))] [MeasurableSingletonClass (SimpleGraph (Fin n))] :
    forestProb n P = ((uniformCompleteForestPMF n).toMeasure).real {F | P F} := by
  classical
  rw [toMeasure_uniformCompleteForestPMF, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.uniformOfFinset_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, forestProb_def, forestCount_def]
  rfl

/-- Expectation $\mathbf{E}[X(F_n)]$ with respect to the uniform measure on forests of $K_n$. -/
noncomputable def forestExpect (n : ℕ) (X : SimpleGraph (Fin n) → ℝ) : ℝ :=
  (∑ F ∈ completeForestFinset n, X F) / (forestCount n : ℝ)

theorem forestExpect_def (n : ℕ) (X : SimpleGraph (Fin n) → ℝ) :
    forestExpect n X = (∑ F ∈ completeForestFinset n, X F) / (forestCount n : ℝ) := by rfl

theorem forestExpect_eq_integral (n : ℕ) (X : SimpleGraph (Fin n) → ℝ)
    [MeasurableSpace (SimpleGraph (Fin n))] [MeasurableSingletonClass (SimpleGraph (Fin n))] :
    forestExpect n X = ∫ F, X F ∂(uniformCompleteForestPMF n).toMeasure := by
  classical
  rw [PMF.integral_eq_sum, forestExpect_def, div_eq_inv_mul, Finset.mul_sum,
    ← Finset.sum_subset (Finset.subset_univ (completeForestFinset n))]
  · refine Finset.sum_congr rfl fun F hF ↦ ?_
    have hFa : F.IsAcyclic := mem_completeForestFinset_iff.mp hF
    simp [hFa, smul_eq_mul, ENNReal.toReal_inv]
  · intro F _ hF
    have hFa : ¬ F.IsAcyclic := fun ha ↦ hF (mem_completeForestFinset_iff.mpr ha)
    simp [hFa]

theorem forestExpect_congr {n : ℕ} {X Y : SimpleGraph (Fin n) → ℝ}
    (h : ∀ F ∈ completeForestFinset n, X F = Y F) : forestExpect n X = forestExpect n Y := by
  rw [forestExpect_def, forestExpect_def, Finset.sum_congr rfl h]

theorem forestExpect_mul_forestCount (n : ℕ) (X : SimpleGraph (Fin n) → ℝ) :
    forestExpect n X * (forestCount n : ℝ) = ∑ F ∈ completeForestFinset n, X F := by
  rw [forestExpect_def]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (forestCount_ne_zero n))

@[simp]
theorem forestExpect_const (n : ℕ) (c : ℝ) : forestExpect n (fun _ ↦ c) = c := by
  rw [forestExpect_def, Finset.sum_const, nsmul_eq_mul, ← forestCount_def]
  exact mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr (forestCount_ne_zero n))

@[simp]
theorem forestExpect_zero (n : ℕ) : forestExpect n 0 = 0 := forestExpect_const n 0

theorem forestExpect_add (n : ℕ) (X Y : SimpleGraph (Fin n) → ℝ) :
    forestExpect n (fun F ↦ X F + Y F) = forestExpect n X + forestExpect n Y := by
  rw [forestExpect_def, forestExpect_def, forestExpect_def, Finset.sum_add_distrib, add_div]

theorem forestExpect_sub (n : ℕ) (X Y : SimpleGraph (Fin n) → ℝ) :
    forestExpect n (fun F ↦ X F - Y F) = forestExpect n X - forestExpect n Y := by
  rw [forestExpect_def, forestExpect_def, forestExpect_def, Finset.sum_sub_distrib, sub_div]

theorem forestExpect_neg (n : ℕ) (X : SimpleGraph (Fin n) → ℝ) :
    forestExpect n (fun F ↦ -X F) = -forestExpect n X := by
  rw [forestExpect_def, forestExpect_def, Finset.sum_neg_distrib, neg_div]

theorem forestExpect_const_mul (n : ℕ) (c : ℝ) (X : SimpleGraph (Fin n) → ℝ) :
    forestExpect n (fun F ↦ c * X F) = c * forestExpect n X := by
  rw [forestExpect_def, forestExpect_def, ← Finset.mul_sum, mul_div_assoc]

theorem forestExpect_mul_const (n : ℕ) (X : SimpleGraph (Fin n) → ℝ) (c : ℝ) :
    forestExpect n (fun F ↦ X F * c) = forestExpect n X * c := by
  rw [forestExpect_def, forestExpect_def, ← Finset.sum_mul, div_mul_eq_mul_div]

theorem forestExpect_mono {n : ℕ} {X Y : SimpleGraph (Fin n) → ℝ}
    (h : ∀ F ∈ completeForestFinset n, X F ≤ Y F) : forestExpect n X ≤ forestExpect n Y := by
  rw [forestExpect_def, forestExpect_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

theorem forestExpect_nonneg {n : ℕ} {X : SimpleGraph (Fin n) → ℝ}
    (h : ∀ F ∈ completeForestFinset n, 0 ≤ X F) : 0 ≤ forestExpect n X := by
  simpa using forestExpect_mono h

/-- Variance $\mathrm{Var}(X(F_n))$ with respect to the uniform measure on forests of $K_n$. -/
noncomputable def forestVar (n : ℕ) (X : SimpleGraph (Fin n) → ℝ) : ℝ :=
  forestExpect n (fun F ↦ (X F - forestExpect n X) ^ 2)

theorem forestVar_def (n : ℕ) (X : SimpleGraph (Fin n) → ℝ) :
    forestVar n X = forestExpect n (fun F ↦ (X F - forestExpect n X) ^ 2) := by rfl

theorem forestVar_congr {n : ℕ} {X Y : SimpleGraph (Fin n) → ℝ}
    (h : ∀ F ∈ completeForestFinset n, X F = Y F) : forestVar n X = forestVar n Y := by
  rw [forestVar_def, forestVar_def, forestExpect_congr h]
  exact forestExpect_congr fun F hF ↦ by rw [h F hF]

theorem forestVar_nonneg (n : ℕ) (X : SimpleGraph (Fin n) → ℝ) : 0 ≤ forestVar n X :=
  forestVar_def n X ▸ forestExpect_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem forestVar_const (n : ℕ) (c : ℝ) : forestVar n (fun _ ↦ c) = 0 := by
  rw [forestVar_def]; simp

theorem forestVar_eq_sub_sq (n : ℕ) (X : SimpleGraph (Fin n) → ℝ) :
    forestVar n X = forestExpect n (fun F ↦ (X F) ^ 2) - (forestExpect n X) ^ 2 := by
  rw [forestVar_def]
  have hexp :
      (fun F ↦ (X F - forestExpect n X) ^ 2) =
        fun F ↦ (X F) ^ 2 - (2 * forestExpect n X * X F - (forestExpect n X) ^ 2) := by
    ext F; ring
  rw [hexp, forestExpect_sub, forestExpect_sub, forestExpect_const, forestExpect_const_mul]
  ring

theorem forestVar_neg (n : ℕ) (X : SimpleGraph (Fin n) → ℝ) :
    forestVar n (fun F ↦ -X F) = forestVar n X := by
  rw [forestVar_def, forestVar_def, forestExpect_neg]
  exact forestExpect_congr fun _ _ ↦ by ring

theorem forestVar_add_const (n : ℕ) (X : SimpleGraph (Fin n) → ℝ) (c : ℝ) :
    forestVar n (fun F ↦ X F + c) = forestVar n X := by
  rw [forestVar_def, forestVar_def, forestExpect_add, forestExpect_const]
  exact forestExpect_congr fun _ _ ↦ by ring

theorem forestVar_const_sub (n : ℕ) (c : ℝ) (X : SimpleGraph (Fin n) → ℝ) :
    forestVar n (fun F ↦ c - X F) = forestVar n X := by
  have hfun : (fun F ↦ c - X F) = fun F ↦ -X F + c := by ext F; ring
  rw [hfun, forestVar_add_const, forestVar_neg]

/-! ### Forest statistics $c(F)$, $m(F)$, $D(F)$ and their moments on $K_n$ -/

/-- Number of connected components $c(F)$ of `F`, counting isolated vertices. -/
noncomputable def compCount {V : Type*} (F : SimpleGraph V) : ℕ :=
  Nat.card F.ConnectedComponent

theorem compCount_def {V : Type*} (F : SimpleGraph V) :
    compCount F = Nat.card F.ConnectedComponent := by rfl

theorem compCount_iso {V W : Type*} {F : SimpleGraph V} {G : SimpleGraph W} (φ : F ≃g G) :
    compCount F = compCount G :=
  Nat.card_congr φ.connectedComponentEquiv

theorem compCount_pos {V : Type*} [Finite V] [Nonempty V] (F : SimpleGraph V) :
    0 < compCount F := by
  rw [compCount_def]; exact Nat.card_pos

@[simp]
theorem compCount_bot {V : Type*} [Fintype V] :
    compCount (⊥ : SimpleGraph V) = Fintype.card V := by
  rw [compCount_def, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    (Equiv.ofBijective (SimpleGraph.connectedComponentMk (G := (⊥ : SimpleGraph V)))
      ⟨fun u v huv ↦ ?_, fun c ↦ c.exists_rep⟩).symm
  rcases SimpleGraph.ConnectedComponent.exact huv with ⟨w⟩
  cases w with
  | nil => rfl
  | cons hadj _ => cases hadj

/-- Number of edges $m(F) = |E(F)|$ of a simple graph `F`. -/
noncomputable def edgeCount {V : Type*} (F : SimpleGraph V) : ℕ :=
  F.edgeSet.ncard

theorem edgeCount_def {V : Type*} (F : SimpleGraph V) :
    edgeCount F = F.edgeSet.ncard := by rfl

theorem edgeCount_eq_card_edgeFinset {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] : edgeCount F = F.edgeFinset.card := by
  rw [edgeCount_def, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

theorem edgeCount_iso {V W : Type*} {F : SimpleGraph V} {G : SimpleGraph W} (φ : F ≃g G) :
    edgeCount F = edgeCount G := by
  rw [edgeCount_def, edgeCount_def, Set.ncard_def, Set.ncard_def]
  exact congrArg ENat.toNat (Cardinal.toENat_congr φ.mapEdgeSet)

@[simp]
theorem edgeCount_bot {V : Type*} : edgeCount (⊥ : SimpleGraph V) = 0 := by
  rw [edgeCount_def, SimpleGraph.edgeSet_bot, Set.ncard_empty]

theorem edgeCount_add_compCount_of_isAcyclic {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) : edgeCount F + compCount F = Fintype.card V := by
  rw [edgeCount_def, compCount_def, hF.ncard_edgeSet_add_card_connectedComponent,
    Nat.card_eq_fintype_card]

theorem edgeCount_add_compCount {n : ℕ} {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) :
    edgeCount F + compCount F = n := by
  simpa using edgeCount_add_compCount_of_isAcyclic hF

theorem card_edgeFinset_add_compCount {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj]
    (hF : F.IsAcyclic) : F.edgeFinset.card + compCount F = n := by
  rw [← edgeCount_eq_card_edgeFinset, edgeCount_add_compCount hF]

theorem compCount_le {n : ℕ} {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) :
    compCount F ≤ n := by
  have h := edgeCount_add_compCount hF; omega

theorem edgeCount_eq_sub_compCount {n : ℕ} {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) :
    edgeCount F = n - compCount F := by
  have h := edgeCount_add_compCount hF; omega

theorem cast_edgeCount_eq {n : ℕ} {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) :
    (edgeCount F : ℝ) = (n : ℝ) - (compCount F : ℝ) := by
  rw [edgeCount_eq_sub_compCount hF, Nat.cast_sub (compCount_le hF)]

/-- Sum of squared vertex degrees $D(F) = \sum_v \deg_F(v)^2$ of a finite simple graph `F`. -/
noncomputable def degSqSum {V : Type*} [Fintype V] (F : SimpleGraph V) : ℕ :=
  ∑ v : V, (Nat.card (F.neighborSet v)) ^ 2

theorem degSqSum_def {V : Type*} [Fintype V] (F : SimpleGraph V) :
    degSqSum F = ∑ v : V, (Nat.card (F.neighborSet v)) ^ 2 := by rfl

theorem degSqSum_eq_sum_degree_sq {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] : degSqSum F = ∑ v : V, (F.degree v) ^ 2 := by
  rw [degSqSum_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← SimpleGraph.card_neighborSet_eq_degree, Nat.card_eq_fintype_card]

theorem degSqSum_iso {V W : Type*} [Fintype V] [Fintype W] {F : SimpleGraph V}
    {G : SimpleGraph W} (φ : F ≃g G) : degSqSum F = degSqSum G := by
  rw [degSqSum_def, degSqSum_def]
  refine Fintype.sum_equiv φ.toEquiv _ _ fun v ↦ ?_
  rw [Nat.card_congr (φ.mapNeighborSet v)]
  rfl

@[simp]
theorem degSqSum_bot {V : Type*} [Fintype V] : degSqSum (⊥ : SimpleGraph V) = 0 := by
  rw [degSqSum_def]; simp

/-- Unnormalised integer sum $\sum_{F} c(F)$ of component counts over all forests of $K_n$. -/
noncomputable def sumComp (n : ℕ) : ℕ := ∑ F ∈ completeForestFinset n, compCount F

theorem sumComp_def (n : ℕ) : sumComp n = ∑ F ∈ completeForestFinset n, compCount F := by rfl

/-- Unnormalised integer sum $\sum_{F} c(F)(c(F) - 1)$ over all forests of $K_n$. -/
noncomputable def sumCompFalling (n : ℕ) : ℕ :=
  ∑ F ∈ completeForestFinset n, compCount F * (compCount F - 1)

theorem sumCompFalling_def (n : ℕ) :
    sumCompFalling n = ∑ F ∈ completeForestFinset n, compCount F * (compCount F - 1) := by rfl

/-- Unnormalised integer sum $\sum_{F} D(F)$ of degree-square sums over all forests of $K_n$. -/
noncomputable def sumDegSq (n : ℕ) : ℕ := ∑ F ∈ completeForestFinset n, degSqSum F

theorem sumDegSq_def (n : ℕ) : sumDegSq n = ∑ F ∈ completeForestFinset n, degSqSum F := by rfl

/-- Mean component count $\mu_n = \mathbf{E}[c(F_n)]$ of the uniform random forest of $K_n$. -/
noncomputable def meanComp (n : ℕ) : ℝ := forestExpect n (fun F ↦ (compCount F : ℝ))

theorem meanComp_def (n : ℕ) : meanComp n = forestExpect n (fun F ↦ (compCount F : ℝ)) := by rfl

theorem meanComp_eq_div (n : ℕ) : meanComp n = (sumComp n : ℝ) / (forestCount n : ℝ) := by
  rw [meanComp_def, forestExpect_def, sumComp_def, Nat.cast_sum]

@[simp]
theorem sumComp_div_forestCount (n : ℕ) : (sumComp n : ℝ) / (forestCount n : ℝ) = meanComp n :=
  (meanComp_eq_div n).symm

/-- Second moment $\mathbf{E}[c(F_n)^2]$ of the component count of the uniform random forest. -/
noncomputable def secondMomentComp (n : ℕ) : ℝ :=
  forestExpect n (fun F ↦ (compCount F : ℝ) ^ 2)

theorem secondMomentComp_def (n : ℕ) :
    secondMomentComp n = forestExpect n (fun F ↦ (compCount F : ℝ) ^ 2) := by rfl

private theorem nat_cast_falling_eq (c : ℕ) :
    ((c * (c - 1) : ℕ) : ℝ) = (c : ℝ) * ((c : ℝ) - 1) := by
  rcases c with _ | c <;> [simp; (push_cast; ring)]

theorem forestExpect_compFalling_eq_div (n : ℕ) :
    forestExpect n (fun F ↦ (compCount F : ℝ) * ((compCount F : ℝ) - 1)) =
      (sumCompFalling n : ℝ) / (forestCount n : ℝ) := by
  rw [forestExpect_def, sumCompFalling_def, Nat.cast_sum]
  congr 1
  exact Finset.sum_congr rfl fun F _ ↦ (nat_cast_falling_eq (compCount F)).symm

@[simp]
theorem sumCompFalling_div_forestCount (n : ℕ) :
    (sumCompFalling n : ℝ) / (forestCount n : ℝ) =
      forestExpect n (fun F ↦ (compCount F : ℝ) * ((compCount F : ℝ) - 1)) :=
  (forestExpect_compFalling_eq_div n).symm

theorem secondMomentComp_eq_falling_add_meanComp (n : ℕ) :
    secondMomentComp n =
      forestExpect n (fun F ↦ (compCount F : ℝ) * ((compCount F : ℝ) - 1)) + meanComp n := by
  rw [secondMomentComp_def, meanComp_def, ← forestExpect_add]
  exact forestExpect_congr fun _ _ ↦ by ring

theorem secondMomentComp_eq_div (n : ℕ) :
    secondMomentComp n = ((sumCompFalling n : ℝ) + (sumComp n : ℝ)) / (forestCount n : ℝ) := by
  rw [secondMomentComp_eq_falling_add_meanComp, forestExpect_compFalling_eq_div, meanComp_eq_div,
    add_div]

@[simp]
theorem sumCompFalling_add_sumComp_div_forestCount (n : ℕ) :
    ((sumCompFalling n : ℝ) + (sumComp n : ℝ)) / (forestCount n : ℝ) = secondMomentComp n :=
  (secondMomentComp_eq_div n).symm

/-- Mean edge count $\mathbf{E}[m(F_n)]$ of the uniform random forest of $K_n$. -/
noncomputable def meanEdge (n : ℕ) : ℝ := forestExpect n (fun F ↦ (edgeCount F : ℝ))

theorem meanEdge_def (n : ℕ) : meanEdge n = forestExpect n (fun F ↦ (edgeCount F : ℝ)) := by rfl

theorem meanEdge_eq (n : ℕ) : meanEdge n = (n : ℝ) - meanComp n := by
  rw [meanEdge_def, meanComp_def, ← forestExpect_const n (n : ℝ), ← forestExpect_sub]
  exact forestExpect_congr fun F hF ↦ cast_edgeCount_eq (mem_completeForestFinset_iff.mp hF)

theorem forestVar_edgeCount_eq (n : ℕ) :
    forestVar n (fun F ↦ (edgeCount F : ℝ)) = forestVar n (fun F ↦ (compCount F : ℝ)) := by
  rw [forestVar_congr fun F hF ↦ cast_edgeCount_eq (mem_completeForestFinset_iff.mp hF),
    forestVar_const_sub]

theorem forestVar_compCount_eq (n : ℕ) :
    forestVar n (fun F ↦ (compCount F : ℝ)) = secondMomentComp n - (meanComp n) ^ 2 := by
  rw [forestVar_eq_sub_sq, secondMomentComp_def, meanComp_def]

/-- Mean degree-square sum $\mathbf{E}[D(F_n)]$ of the uniform random forest of $K_n$. -/
noncomputable def meanDegSq (n : ℕ) : ℝ := forestExpect n (fun F ↦ (degSqSum F : ℝ))

theorem meanDegSq_def (n : ℕ) : meanDegSq n = forestExpect n (fun F ↦ (degSqSum F : ℝ)) := by rfl

theorem meanDegSq_eq_div (n : ℕ) : meanDegSq n = (sumDegSq n : ℝ) / (forestCount n : ℝ) := by
  rw [meanDegSq_def, forestExpect_def, sumDegSq_def, Nat.cast_sum]

@[simp]
theorem sumDegSq_div_forestCount (n : ℕ) : (sumDegSq n : ℝ) / (forestCount n : ℝ) = meanDegSq n :=
  (meanDegSq_eq_div n).symm

/-! ### Edge orbits of $K_n$, fixed-configuration counts, and $\mathrm{Aut}(K_n)$ invariance -/

theorem mem_edgeSet_top_iff {V : Type*} {e : Sym2 V} :
    e ∈ (⊤ : SimpleGraph V).edgeSet ↔ ¬ e.IsDiag := by
  rcases e with ⟨u, v⟩; simp [Sym2.mk_isDiag_iff]

/-- Canonical reference edge $\{0, 1\}$ in `Fin n` for $n \ge 2$. -/
def refEdge01 {n : ℕ} (hn : 2 ≤ n) : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨1, by omega⟩)

theorem refEdge01_def {n : ℕ} (hn : 2 ≤ n) :
    refEdge01 hn = s(⟨0, by omega⟩, ⟨1, by omega⟩) := by rfl

@[simp]
theorem not_isDiag_refEdge01 {n : ℕ} (hn : 2 ≤ n) : ¬ (refEdge01 hn).IsDiag := by
  rw [refEdge01_def, Sym2.mk_isDiag_iff]; simp [Fin.ext_iff]

theorem refEdge01_mem_edgeSet_top {n : ℕ} (hn : 2 ≤ n) :
    refEdge01 hn ∈ (⊤ : SimpleGraph (Fin n)).edgeSet :=
  mem_edgeSet_top_iff.mpr (not_isDiag_refEdge01 hn)

/-- Canonical reference edge $\{0, 2\}$ in `Fin n` for $n \ge 3$. -/
def refEdge02 {n : ℕ} (hn : 3 ≤ n) : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨2, by omega⟩)

theorem refEdge02_def {n : ℕ} (hn : 3 ≤ n) :
    refEdge02 hn = s(⟨0, by omega⟩, ⟨2, by omega⟩) := by rfl

@[simp]
theorem not_isDiag_refEdge02 {n : ℕ} (hn : 3 ≤ n) : ¬ (refEdge02 hn).IsDiag := by
  rw [refEdge02_def, Sym2.mk_isDiag_iff]; simp [Fin.ext_iff]

theorem refEdge02_mem_edgeSet_top {n : ℕ} (hn : 3 ≤ n) :
    refEdge02 hn ∈ (⊤ : SimpleGraph (Fin n)).edgeSet :=
  mem_edgeSet_top_iff.mpr (not_isDiag_refEdge02 hn)

/-- Canonical reference edge $\{2, 3\}$ in `Fin n` for $n \ge 4$. -/
def refEdge23 {n : ℕ} (hn : 4 ≤ n) : Sym2 (Fin n) := s(⟨2, by omega⟩, ⟨3, by omega⟩)

theorem refEdge23_def {n : ℕ} (hn : 4 ≤ n) :
    refEdge23 hn = s(⟨2, by omega⟩, ⟨3, by omega⟩) := by rfl

@[simp]
theorem not_isDiag_refEdge23 {n : ℕ} (hn : 4 ≤ n) : ¬ (refEdge23 hn).IsDiag := by
  rw [refEdge23_def, Sym2.mk_isDiag_iff]; simp [Fin.ext_iff]

theorem refEdge23_mem_edgeSet_top {n : ℕ} (hn : 4 ≤ n) :
    refEdge23 hn ∈ (⊤ : SimpleGraph (Fin n)).edgeSet :=
  mem_edgeSet_top_iff.mpr (not_isDiag_refEdge23 hn)

/-- Number of forests of $K_n$ containing a prescribed unordered vertex pair `e`. -/
noncomputable def forestsWithEdge (n : ℕ) (e : Sym2 (Fin n)) : ℕ := by
  classical exact ((completeForestFinset n).filter fun F ↦ e ∈ F.edgeSet).card

theorem forestsWithEdge_def (n : ℕ) (e : Sym2 (Fin n))
    [DecidablePred fun F : SimpleGraph (Fin n) ↦ e ∈ F.edgeSet] :
    forestsWithEdge n e = ((completeForestFinset n).filter fun F ↦ e ∈ F.edgeSet).card := by
  unfold forestsWithEdge
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

theorem forestProb_mem_edgeSet (n : ℕ) (e : Sym2 (Fin n)) :
    forestProb n (fun F ↦ e ∈ F.edgeSet) = (forestsWithEdge n e : ℝ) / (forestCount n : ℝ) := by
  classical rw [forestProb_def, forestsWithEdge_def]

theorem forestsWithEdge_eq_zero_of_isDiag {n : ℕ} {e : Sym2 (Fin n)} (he : e.IsDiag) :
    forestsWithEdge n e = 0 := by
  classical
  rw [forestsWithEdge_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun F _ hFe ↦ F.not_isDiag_of_mem_edgeSet hFe he

/-- Number of forests of $K_n$ containing two prescribed unordered vertex pairs `e` and `f`. -/
noncomputable def forestsWithPair (n : ℕ) (e f : Sym2 (Fin n)) : ℕ := by
  classical exact ((completeForestFinset n).filter fun F ↦ e ∈ F.edgeSet ∧ f ∈ F.edgeSet).card

theorem forestsWithPair_def (n : ℕ) (e f : Sym2 (Fin n))
    [DecidablePred fun F : SimpleGraph (Fin n) ↦ e ∈ F.edgeSet ∧ f ∈ F.edgeSet] :
    forestsWithPair n e f =
      ((completeForestFinset n).filter fun F ↦ e ∈ F.edgeSet ∧ f ∈ F.edgeSet).card := by
  unfold forestsWithPair
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

theorem forestProb_mem_edgeSet_pair (n : ℕ) (e f : Sym2 (Fin n)) :
    forestProb n (fun F ↦ e ∈ F.edgeSet ∧ f ∈ F.edgeSet) =
      (forestsWithPair n e f : ℝ) / (forestCount n : ℝ) := by
  classical rw [forestProb_def, forestsWithPair_def]

theorem forestsWithPair_comm (n : ℕ) (e f : Sym2 (Fin n)) :
    forestsWithPair n e f = forestsWithPair n f e := by
  classical
  rw [forestsWithPair_def, forestsWithPair_def]
  congr 1; ext F; simp [and_comm]

theorem forestsWithPair_self (n : ℕ) (e : Sym2 (Fin n)) :
    forestsWithPair n e e = forestsWithEdge n e := by
  classical
  rw [forestsWithPair_def, forestsWithEdge_def]
  congr 1; ext F; simp

/-- Canonical count $N_e(n)$ of forests of $K_n$ containing one fixed edge ($\{0, 1\}$ for
$n \ge 2$, and $0$ for $n < 2$). -/
noncomputable def edgeForestCount (n : ℕ) : ℕ :=
  if hn : 2 ≤ n then forestsWithEdge n (refEdge01 hn) else 0

theorem edgeForestCount_def (n : ℕ) :
    edgeForestCount n = if hn : 2 ≤ n then forestsWithEdge n (refEdge01 hn) else 0 := by rfl

theorem edgeForestCount_of_lt_two {n : ℕ} (hn : n < 2) : edgeForestCount n = 0 := by
  have h : ¬ 2 ≤ n := by omega
  rw [edgeForestCount_def]; simp [h]

theorem edgeForestCount_eq_of_le {n : ℕ} (hn : 2 ≤ n) :
    edgeForestCount n = forestsWithEdge n (refEdge01 hn) := by
  rw [edgeForestCount_def]; simp [hn]

@[simp] theorem edgeForestCount_zero : edgeForestCount 0 = 0 := edgeForestCount_of_lt_two (by omega)
@[simp] theorem edgeForestCount_one : edgeForestCount 1 = 0 := edgeForestCount_of_lt_two (by omega)

theorem edgeForestCount_pos {n : ℕ} (hn : 2 ≤ n) : 0 < edgeForestCount n := by
  classical
  rw [edgeForestCount_eq_of_le hn, forestsWithEdge_def, Finset.card_pos]
  refine ⟨SimpleGraph.fromEdgeSet {refEdge01 hn}, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · rw [mem_completeForestFinset_iff]
    refine isAcyclic_of_edgeSet_subsingleton ?_
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact Set.subsingleton_singleton.anti Set.sdiff_subset
  · rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Set.mem_singleton _, not_isDiag_refEdge01 hn⟩

@[simp]
theorem edgeForestCount_two : edgeForestCount 2 = 1 := by
  classical
  have hn : 2 ≤ 2 := le_rfl
  rw [edgeForestCount_eq_of_le hn, forestsWithEdge_def]
  have h : ((completeForestFinset 2).filter fun F ↦ refEdge01 hn ∈ F.edgeSet) = {⊤} := by
    ext F
    simp only [Finset.mem_filter, mem_completeForestFinset_iff, Finset.mem_singleton]
    refine ⟨fun ⟨_, hFe⟩ ↦ ?_, fun hF ↦ hF ▸ ⟨isAcyclic_top_fin_two, refEdge01_mem_edgeSet_top hn⟩⟩
    rcases fin_two_graph_eq_bot_or_top F with rfl | rfl
    · simp at hFe
    · rfl
  rw [h, Finset.card_singleton]

/-- Canonical count $N_{\mathrm{adj}}(n)$ of forests of $K_n$ containing a fixed pair of adjacent
edges ($\{0, 1\}$ and $\{0, 2\}$ for $n \ge 3$, and $0$ for $n < 3$). -/
noncomputable def adjForestCount (n : ℕ) : ℕ :=
  if hn : 3 ≤ n then forestsWithPair n (refEdge01 (by omega)) (refEdge02 hn) else 0

theorem adjForestCount_def (n : ℕ) :
    adjForestCount n =
      if hn : 3 ≤ n then forestsWithPair n (refEdge01 (by omega)) (refEdge02 hn) else 0 := by rfl

theorem adjForestCount_of_lt_three {n : ℕ} (hn : n < 3) : adjForestCount n = 0 := by
  have h : ¬ 3 ≤ n := by omega
  rw [adjForestCount_def]; simp [h]

theorem adjForestCount_eq_of_le {n : ℕ} (hn : 3 ≤ n) :
    adjForestCount n = forestsWithPair n (refEdge01 (by omega)) (refEdge02 hn) := by
  rw [adjForestCount_def]; simp [hn]

@[simp] theorem adjForestCount_zero : adjForestCount 0 = 0 := adjForestCount_of_lt_three (by omega)
@[simp] theorem adjForestCount_one : adjForestCount 1 = 0 := adjForestCount_of_lt_three (by omega)
@[simp] theorem adjForestCount_two : adjForestCount 2 = 0 := adjForestCount_of_lt_three (by omega)

/-- Canonical count $N_{\mathrm{dis}}(n)$ of forests of $K_n$ containing a fixed pair of disjoint
edges ($\{0, 1\}$ and $\{2, 3\}$ for $n \ge 4$, and $0$ for $n < 4$). -/
noncomputable def disForestCount (n : ℕ) : ℕ :=
  if hn : 4 ≤ n then forestsWithPair n (refEdge01 (by omega)) (refEdge23 hn) else 0

theorem disForestCount_def (n : ℕ) :
    disForestCount n =
      if hn : 4 ≤ n then forestsWithPair n (refEdge01 (by omega)) (refEdge23 hn) else 0 := by rfl

theorem disForestCount_of_lt_four {n : ℕ} (hn : n < 4) : disForestCount n = 0 := by
  have h : ¬ 4 ≤ n := by omega
  rw [disForestCount_def]; simp [h]

theorem disForestCount_eq_of_le {n : ℕ} (hn : 4 ≤ n) :
    disForestCount n = forestsWithPair n (refEdge01 (by omega)) (refEdge23 hn) := by
  rw [disForestCount_def]; simp [hn]

@[simp] theorem disForestCount_zero : disForestCount 0 = 0 := disForestCount_of_lt_four (by omega)
@[simp] theorem disForestCount_one : disForestCount 1 = 0 := disForestCount_of_lt_four (by omega)
@[simp] theorem disForestCount_two : disForestCount 2 = 0 := disForestCount_of_lt_four (by omega)
@[simp] theorem disForestCount_three : disForestCount 3 = 0 := disForestCount_of_lt_four (by omega)

/-- Predicate stating that `e` and `f` form a pair of distinct edges sharing one endpoint. -/
def IsAdjacentEdgePair {V : Type*} (e f : Sym2 V) : Prop :=
  ¬ e.IsDiag ∧ ¬ f.IsDiag ∧ e ≠ f ∧
    ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ e = s(u, v) ∧ f = s(u, w)

theorem isAdjacentEdgePair_def {V : Type*} (e f : Sym2 V) :
    IsAdjacentEdgePair e f =
      (¬ e.IsDiag ∧ ¬ f.IsDiag ∧ e ≠ f ∧
        ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ e = s(u, v) ∧ f = s(u, w)) := by rfl

@[simp, grind =]
theorem isAdjacentEdgePair_iff {V : Type*} {e f : Sym2 V} :
    IsAdjacentEdgePair e f ↔
      ¬ e.IsDiag ∧ ¬ f.IsDiag ∧ e ≠ f ∧
        ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ e = s(u, v) ∧ f = s(u, w) := by rfl

theorem IsAdjacentEdgePair.of_exists {V : Type*} {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : IsAdjacentEdgePair s(u, v) s(u, w) := by
  refine ⟨Sym2.mk_isDiag_iff.not.mpr huv, Sym2.mk_isDiag_iff.not.mpr huw, ?_,
    u, v, w, huv, huw, hvw, rfl, rfl⟩
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
  · exact hvw rfl
  · exact huw rfl

theorem IsAdjacentEdgePair.symm {V : Type*} {e f : Sym2 V} (h : IsAdjacentEdgePair e f) :
    IsAdjacentEdgePair f e := by
  rcases h with ⟨_, _, _, u, v, w, huv, huw, hvw, rfl, rfl⟩
  exact IsAdjacentEdgePair.of_exists huw huv hvw.symm

theorem isAdjacentEdgePair_ref {n : ℕ} (hn : 3 ≤ n) :
    IsAdjacentEdgePair (refEdge01 (by omega)) (refEdge02 hn) :=
  IsAdjacentEdgePair.of_exists (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff])

/-- Predicate stating that `e` and `f` form a pair of vertex-disjoint edges. -/
def IsDisjointEdgePair {V : Type*} (e f : Sym2 V) : Prop :=
  ¬ e.IsDiag ∧ ¬ f.IsDiag ∧ ∀ x ∈ e, x ∉ f

theorem isDisjointEdgePair_def {V : Type*} (e f : Sym2 V) :
    IsDisjointEdgePair e f = (¬ e.IsDiag ∧ ¬ f.IsDiag ∧ ∀ x ∈ e, x ∉ f) := by rfl

@[simp, grind =]
theorem isDisjointEdgePair_iff {V : Type*} {e f : Sym2 V} :
    IsDisjointEdgePair e f ↔ ¬ e.IsDiag ∧ ¬ f.IsDiag ∧ ∀ x ∈ e, x ∉ f := by rfl

theorem isDisjointEdgePair_iff_disjoint_toFinset {V : Type*} [DecidableEq V] {e f : Sym2 V} :
    IsDisjointEdgePair e f ↔ ¬ e.IsDiag ∧ ¬ f.IsDiag ∧ Disjoint e.toFinset f.toFinset := by
  rw [isDisjointEdgePair_iff, Finset.disjoint_left]; simp

theorem isDisjointEdgePair_iff_exists {V : Type*} {e f : Sym2 V} :
    IsDisjointEdgePair e f ↔
      ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        e = s(a, b) ∧ f = s(c, d) := by
  refine ⟨fun ⟨he, hf, hdis⟩ ↦ ?_, ?_⟩
  · rcases e with ⟨a, b⟩; rcases f with ⟨c, d⟩
    rw [Sym2.mk_isDiag_iff] at he hf
    have ha := hdis a (Sym2.mem_mk_left a b)
    have hb := hdis b (Sym2.mem_mk_right a b)
    rw [Sym2.mem_iff, not_or] at ha hb
    exact ⟨a, b, c, d, he, ha.1, ha.2, hb.1, hb.2, hf, rfl, rfl⟩
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl, rfl⟩
    refine ⟨Sym2.mk_isDiag_iff.not.mpr hab, Sym2.mk_isDiag_iff.not.mpr hcd, fun x hx hxf ↦ ?_⟩
    rw [Sym2.mem_iff] at hx hxf
    rcases hx with rfl | rfl <;> rcases hxf with rfl | rfl <;> contradiction

theorem IsDisjointEdgePair.symm {V : Type*} {e f : Sym2 V} (h : IsDisjointEdgePair e f) :
    IsDisjointEdgePair f e :=
  ⟨h.2.1, h.1, fun x hxf hxe ↦ h.2.2 x hxe hxf⟩

theorem IsDisjointEdgePair.ne {V : Type*} {e f : Sym2 V} (h : IsDisjointEdgePair e f) :
    e ≠ f := by
  rcases isDisjointEdgePair_iff_exists.mp h with ⟨a, b, c, d, _, hac, had, _, _, _, rfl, rfl⟩
  intro heq
  rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left a b) with rfl | rfl
  · exact hac rfl
  · exact had rfl

theorem isDisjointEdgePair_ref {n : ℕ} (hn : 4 ≤ n) :
    IsDisjointEdgePair (refEdge01 (by omega)) (refEdge23 hn) :=
  isDisjointEdgePair_iff_exists.mpr
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
      by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff],
      by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff], rfl, rfl⟩

theorem not_isAdjacentEdgePair_and_isDisjointEdgePair {V : Type*} (e f : Sym2 V) :
    ¬ (IsAdjacentEdgePair e f ∧ IsDisjointEdgePair e f) := by
  rintro ⟨⟨_, _, _, u, v, w, _, _, _, rfl, rfl⟩, ⟨_, _, hdis⟩⟩
  exact hdis u (Sym2.mem_mk_left u v) (Sym2.mem_mk_left u w)

theorem edgePair_dichotomy {V : Type*} {e f : Sym2 V}
    (he : e ∈ (⊤ : SimpleGraph V).edgeSet) (hf : f ∈ (⊤ : SimpleGraph V).edgeSet)
    (hef : e ≠ f) : IsAdjacentEdgePair e f ∨ IsDisjointEdgePair e f := by
  rw [mem_edgeSet_top_iff] at he hf
  by_cases hdis : ∀ x ∈ e, x ∉ f
  · exact Or.inr ⟨he, hf, hdis⟩
  · push Not at hdis
    rcases hdis with ⟨u, hue, huf⟩
    rcases Sym2.mem_iff_exists.mp hue with ⟨v, rfl⟩
    rcases Sym2.mem_iff_exists.mp huf with ⟨w, rfl⟩
    exact Or.inl (IsAdjacentEdgePair.of_exists (Sym2.mk_isDiag_iff.not.mp he)
      (Sym2.mk_isDiag_iff.not.mp hf) (fun h ↦ hef (h ▸ rfl)))

private theorem isAcyclic_perm_simpleGraph {n : ℕ} (σ : Equiv.Perm (Fin n))
    (F : SimpleGraph (Fin n)) : (σ.simpleGraph F).IsAcyclic ↔ F.IsAcyclic :=
  (SimpleGraph.Iso.comap σ.symm F).isAcyclic_iff

private theorem sym2_map_mem_perm_simpleGraph {n : ℕ} (σ : Equiv.Perm (Fin n))
    (F : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    Sym2.map σ e ∈ (σ.simpleGraph F).edgeSet ↔ e ∈ F.edgeSet := by
  rcases e with ⟨u, v⟩; simp [Equiv.simpleGraph_apply]

private theorem mem_symm_perm_simpleGraph {n : ℕ} (σ : Equiv.Perm (Fin n))
    (F : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ (σ.symm.simpleGraph F).edgeSet ↔ Sym2.map σ e ∈ F.edgeSet := by
  rcases e with ⟨u, v⟩; simp [Equiv.simpleGraph_apply]

theorem forestsWithEdge_map_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Sym2 (Fin n)) :
    forestsWithEdge n (Sym2.map σ e) = forestsWithEdge n e := by
  classical
  rw [forestsWithEdge_def, forestsWithEdge_def]
  refine Finset.card_bij (fun F _ ↦ σ.symm.simpleGraph F)
    (fun F hF ↦ ?_) (fun _ _ _ _ hEq ↦ σ.symm.simpleGraph.injective hEq) (fun F hF ↦ ?_)
  · rw [Finset.mem_filter, mem_completeForestFinset_iff] at hF ⊢
    exact ⟨(isAcyclic_perm_simpleGraph σ.symm F).mpr hF.1,
      (mem_symm_perm_simpleGraph σ F e).mpr hF.2⟩
  · rw [Finset.mem_filter, mem_completeForestFinset_iff] at hF
    refine ⟨σ.simpleGraph F, Finset.mem_filter.mpr ⟨mem_completeForestFinset_iff.mpr
      ((isAcyclic_perm_simpleGraph σ F).mpr hF.1),
      (sym2_map_mem_perm_simpleGraph σ F e).mpr hF.2⟩, by simp [Equiv.simpleGraph_apply]⟩

theorem forestsWithPair_map_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (e f : Sym2 (Fin n)) :
    forestsWithPair n (Sym2.map σ e) (Sym2.map σ f) = forestsWithPair n e f := by
  classical
  rw [forestsWithPair_def, forestsWithPair_def]
  refine Finset.card_bij (fun F _ ↦ σ.symm.simpleGraph F)
    (fun F hF ↦ ?_) (fun _ _ _ _ hEq ↦ σ.symm.simpleGraph.injective hEq) (fun F hF ↦ ?_)
  · rw [Finset.mem_filter, mem_completeForestFinset_iff] at hF ⊢
    exact ⟨(isAcyclic_perm_simpleGraph σ.symm F).mpr hF.1,
      (mem_symm_perm_simpleGraph σ F e).mpr hF.2.1,
      (mem_symm_perm_simpleGraph σ F f).mpr hF.2.2⟩
  · rw [Finset.mem_filter, mem_completeForestFinset_iff] at hF
    refine ⟨σ.simpleGraph F, Finset.mem_filter.mpr ⟨mem_completeForestFinset_iff.mpr
      ((isAcyclic_perm_simpleGraph σ F).mpr hF.1),
      (sym2_map_mem_perm_simpleGraph σ F e).mpr hF.2.1,
      (sym2_map_mem_perm_simpleGraph σ F f).mpr hF.2.2⟩, by simp [Equiv.simpleGraph_apply]⟩

private theorem exists_perm_two {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    ∃ (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)),
      σ u = ⟨0, by omega⟩ ∧ σ v = ⟨1, by omega⟩ := by
  have hn : 2 ≤ n := by
    have hcard := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
    simp only [Fintype.card_fin] at hcard; omega
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap u i0
  have hσ₁u : σ₁ u = i0 := Equiv.swap_apply_left u i0
  have hσ₁v : σ₁ v ≠ i0 := hσ₁u ▸ σ₁.injective.ne huv.symm
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ v) i1
  refine ⟨hn, σ₁.trans σ₂, ?_, by simp [σ₂, i1]⟩
  simp [σ₂, hσ₁u, Equiv.swap_apply_of_ne_of_ne hσ₁v.symm hi01, i0]

private theorem exists_perm_three {n : ℕ} {u v w : Fin n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)),
      σ u = ⟨0, by omega⟩ ∧ σ v = ⟨1, by omega⟩ ∧ σ w = ⟨2, by omega⟩ := by
  have hn : 3 ≤ n := by
    let emb : Fin 3 ↪ Fin n :=
      ⟨![u, v, w], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [huv.symm, huw.symm, hvw.symm]⟩
    simpa using Fintype.card_le_of_embedding emb
  rcases exists_perm_two huv with ⟨_, τ, hτu, hτv⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have hτu' : τ u = i0 := hτu
  have hτv' : τ v = i1 := hτv
  have hτw0 : τ w ≠ i0 := hτu' ▸ τ.injective.ne huw.symm
  have hτw1 : τ w ≠ i1 := hτv' ▸ τ.injective.ne hvw.symm
  have hi02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have hi12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  let σ₃ : Equiv.Perm (Fin n) := Equiv.swap (τ w) i2
  refine ⟨hn, τ.trans σ₃, ?_, ?_, by simp [σ₃, i2]⟩
  · simp [σ₃, hτu', Equiv.swap_apply_of_ne_of_ne hτw0.symm hi02, i0]
  · simp [σ₃, hτv', Equiv.swap_apply_of_ne_of_ne hτw1.symm hi12, i1]

private theorem exists_perm_four {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)),
      σ a = ⟨0, by omega⟩ ∧ σ b = ⟨1, by omega⟩ ∧
        σ c = ⟨2, by omega⟩ ∧ σ d = ⟨3, by omega⟩ := by
  have hn : 4 ≤ n := by
    let emb : Fin 4 ↪ Fin n :=
      ⟨![a, b, c, d], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          simp_all [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]⟩
    simpa using Fintype.card_le_of_embedding emb
  rcases exists_perm_three hab hac hbc with ⟨_, τ, hτa, hτb, hτc⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  have hτa' : τ a = i0 := hτa
  have hτb' : τ b = i1 := hτb
  have hτc' : τ c = i2 := hτc
  have hτd0 : τ d ≠ i0 := hτa' ▸ τ.injective.ne had.symm
  have hτd1 : τ d ≠ i1 := hτb' ▸ τ.injective.ne hbd.symm
  have hτd2 : τ d ≠ i2 := hτc' ▸ τ.injective.ne hcd.symm
  have hi03 : i0 ≠ i3 := by simp [i0, i3, Fin.ext_iff]
  have hi13 : i1 ≠ i3 := by simp [i1, i3, Fin.ext_iff]
  have hi23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
  let σ₄ : Equiv.Perm (Fin n) := Equiv.swap (τ d) i3
  refine ⟨hn, τ.trans σ₄, ?_, ?_, ?_, by simp [σ₄, i3]⟩
  · simp [σ₄, hτa', Equiv.swap_apply_of_ne_of_ne hτd0.symm hi03, i0]
  · simp [σ₄, hτb', Equiv.swap_apply_of_ne_of_ne hτd1.symm hi13, i1]
  · simp [σ₄, hτc', Equiv.swap_apply_of_ne_of_ne hτd2.symm hi23, i2]

theorem two_le_of_mem_edgeSet_top {n : ℕ} {e : Sym2 (Fin n)}
    (he : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet) : 2 ≤ n := by
  rcases e with ⟨u, v⟩
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
  exact (exists_perm_two he).1

theorem forestsWithEdge_eq_edgeForestCount {n : ℕ} {e : Sym2 (Fin n)}
    (he : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet) :
    forestsWithEdge n e = edgeForestCount n := by
  rcases e with ⟨u, v⟩
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
  rcases exists_perm_two he with ⟨hn, σ, hσu, hσv⟩
  rw [edgeForestCount_eq_of_le hn, ← forestsWithEdge_map_perm σ s(u, v)]
  simp [refEdge01_def, hσu, hσv]

theorem IsAdjacentEdgePair.three_le {n : ℕ} {e f : Sym2 (Fin n)}
    (h : IsAdjacentEdgePair e f) : 3 ≤ n := by
  rcases h with ⟨_, _, _, u, v, w, huv, huw, hvw, _, _⟩
  exact (exists_perm_three huv huw hvw).1

theorem IsAdjacentEdgePair.forestsWithPair_eq {n : ℕ} {e f : Sym2 (Fin n)}
    (h : IsAdjacentEdgePair e f) : forestsWithPair n e f = adjForestCount n := by
  rcases h with ⟨_, _, _, u, v, w, huv, huw, hvw, rfl, rfl⟩
  rcases exists_perm_three huv huw hvw with ⟨hn, σ, hσu, hσv, hσw⟩
  rw [adjForestCount_eq_of_le hn, ← forestsWithPair_map_perm σ s(u, v) s(u, w)]
  simp [refEdge01_def, refEdge02_def, hσu, hσv, hσw]

theorem IsDisjointEdgePair.four_le {n : ℕ} {e f : Sym2 (Fin n)}
    (h : IsDisjointEdgePair e f) : 4 ≤ n := by
  rcases isDisjointEdgePair_iff_exists.mp h with
    ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, _, _⟩
  exact (exists_perm_four hab hac had hbc hbd hcd).1

theorem IsDisjointEdgePair.forestsWithPair_eq {n : ℕ} {e f : Sym2 (Fin n)}
    (h : IsDisjointEdgePair e f) : forestsWithPair n e f = disForestCount n := by
  rcases isDisjointEdgePair_iff_exists.mp h with
    ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl, rfl⟩
  rcases exists_perm_four hab hac had hbc hbd hcd with ⟨hn, σ, hσa, hσb, hσc, hσd⟩
  rw [disForestCount_eq_of_le hn, ← forestsWithPair_map_perm σ s(a, b) s(c, d)]
  simp [refEdge01_def, refEdge23_def, hσa, hσb, hσc, hσd]

/-- Integer pairwise negative-correlation inequality $\mathrm{(ADJ}_n\mathrm{)}$ for the adjacent
edge orbit: $N_{\mathrm{adj}}(n) A(n) \le N_e(n)^2$. -/
def AdjOrbitIneq (n : ℕ) : Prop := adjForestCount n * forestCount n ≤ (edgeForestCount n) ^ 2

theorem adjOrbitIneq_def (n : ℕ) :
    AdjOrbitIneq n = (adjForestCount n * forestCount n ≤ (edgeForestCount n) ^ 2) := by rfl

@[simp, grind =]
theorem adjOrbitIneq_iff {n : ℕ} :
    AdjOrbitIneq n ↔ adjForestCount n * forestCount n ≤ (edgeForestCount n) ^ 2 := by rfl

/-- Strict integer pairwise negative-correlation inequality for the adjacent edge orbit. -/
def StrictAdjOrbitIneq (n : ℕ) : Prop := adjForestCount n * forestCount n < (edgeForestCount n) ^ 2

theorem strictAdjOrbitIneq_def (n : ℕ) :
    StrictAdjOrbitIneq n = (adjForestCount n * forestCount n < (edgeForestCount n) ^ 2) := by rfl

@[simp, grind =]
theorem strictAdjOrbitIneq_iff {n : ℕ} :
    StrictAdjOrbitIneq n ↔ adjForestCount n * forestCount n < (edgeForestCount n) ^ 2 := by rfl

theorem StrictAdjOrbitIneq.adjOrbitIneq {n : ℕ} (h : StrictAdjOrbitIneq n) : AdjOrbitIneq n :=
  Nat.le_of_lt h

/-- Integer pairwise negative-correlation inequality $\mathrm{(DIS}_n\mathrm{)}$ for the disjoint
edge orbit: $N_{\mathrm{dis}}(n) A(n) \le N_e(n)^2$. -/
def DisOrbitIneq (n : ℕ) : Prop := disForestCount n * forestCount n ≤ (edgeForestCount n) ^ 2

theorem disOrbitIneq_def (n : ℕ) :
    DisOrbitIneq n = (disForestCount n * forestCount n ≤ (edgeForestCount n) ^ 2) := by rfl

@[simp, grind =]
theorem disOrbitIneq_iff {n : ℕ} :
    DisOrbitIneq n ↔ disForestCount n * forestCount n ≤ (edgeForestCount n) ^ 2 := by rfl

/-- Strict integer pairwise negative-correlation inequality for the disjoint edge orbit. -/
def StrictDisOrbitIneq (n : ℕ) : Prop := disForestCount n * forestCount n < (edgeForestCount n) ^ 2

theorem strictDisOrbitIneq_def (n : ℕ) :
    StrictDisOrbitIneq n = (disForestCount n * forestCount n < (edgeForestCount n) ^ 2) := by rfl

@[simp, grind =]
theorem strictDisOrbitIneq_iff {n : ℕ} :
    StrictDisOrbitIneq n ↔ disForestCount n * forestCount n < (edgeForestCount n) ^ 2 := by rfl

theorem StrictDisOrbitIneq.disOrbitIneq {n : ℕ} (h : StrictDisOrbitIneq n) : DisOrbitIneq n :=
  Nat.le_of_lt h

private theorem div_le_mul_div_iff_nat {a b A : ℕ} (hA : 0 < A) :
    (a : ℝ) / (A : ℝ) ≤ ((b : ℝ) / (A : ℝ)) * ((b : ℝ) / (A : ℝ)) ↔ a * A ≤ b ^ 2 := by
  have hA2 : (0 : ℝ) < (A : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hA)
  rw [← mul_le_mul_iff_left₀ hA2]
  have lhs_eq : ((a : ℝ) / (A : ℝ)) * (A : ℝ) ^ 2 = ((a * A : ℕ) : ℝ) := by push_cast; field_simp
  have rhs_eq : (((b : ℝ) / (A : ℝ)) * ((b : ℝ) / (A : ℝ))) * (A : ℝ) ^ 2 = ((b ^ 2 : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [lhs_eq, rhs_eq]; exact_mod_cast Iff.rfl

private theorem div_lt_mul_div_iff_nat {a b A : ℕ} (hA : 0 < A) :
    (a : ℝ) / (A : ℝ) < ((b : ℝ) / (A : ℝ)) * ((b : ℝ) / (A : ℝ)) ↔ a * A < b ^ 2 := by
  have hA2 : (0 : ℝ) < (A : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hA)
  rw [← mul_lt_mul_iff_left₀ hA2]
  have lhs_eq : ((a : ℝ) / (A : ℝ)) * (A : ℝ) ^ 2 = ((a * A : ℕ) : ℝ) := by push_cast; field_simp
  have rhs_eq : (((b : ℝ) / (A : ℝ)) * ((b : ℝ) / (A : ℝ))) * (A : ℝ) ^ 2 = ((b ^ 2 : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [lhs_eq, rhs_eq]; exact_mod_cast Iff.rfl

theorem pairwiseNegCorr_complete_iff_orbits (n : ℕ) :
    (∀ ⦃e f : Sym2 (Fin n)⦄,
        e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet → f ∈ (⊤ : SimpleGraph (Fin n)).edgeSet → e ≠ f →
        forestProb n (fun F ↦ e ∈ F.edgeSet ∧ f ∈ F.edgeSet) ≤
          forestProb n (fun F ↦ e ∈ F.edgeSet) * forestProb n (fun F ↦ f ∈ F.edgeSet)) ↔
      (3 ≤ n → AdjOrbitIneq n) ∧ (4 ≤ n → DisOrbitIneq n) := by
  refine ⟨fun h ↦ ⟨fun hn3 ↦ ?_, fun hn4 ↦ ?_⟩, fun ⟨hadj, hdis⟩ e f he hf hef ↦ ?_⟩
  · have href := isAdjacentEdgePair_ref hn3
    have hineq := h (refEdge01_mem_edgeSet_top (by omega)) (refEdge02_mem_edgeSet_top hn3)
      href.2.2.1
    rwa [forestProb_mem_edgeSet_pair, forestProb_mem_edgeSet, forestProb_mem_edgeSet,
      href.forestsWithPair_eq, forestsWithEdge_eq_edgeForestCount (refEdge01_mem_edgeSet_top _),
      forestsWithEdge_eq_edgeForestCount (refEdge02_mem_edgeSet_top _),
      div_le_mul_div_iff_nat (forestCount_pos n), ← adjOrbitIneq_iff] at hineq
  · have href := isDisjointEdgePair_ref hn4
    have hineq := h (refEdge01_mem_edgeSet_top (by omega)) (refEdge23_mem_edgeSet_top hn4) href.ne
    rwa [forestProb_mem_edgeSet_pair, forestProb_mem_edgeSet, forestProb_mem_edgeSet,
      href.forestsWithPair_eq, forestsWithEdge_eq_edgeForestCount (refEdge01_mem_edgeSet_top _),
      forestsWithEdge_eq_edgeForestCount (refEdge23_mem_edgeSet_top _),
      div_le_mul_div_iff_nat (forestCount_pos n), ← disOrbitIneq_iff] at hineq
  · rw [forestProb_mem_edgeSet_pair, forestProb_mem_edgeSet, forestProb_mem_edgeSet,
      forestsWithEdge_eq_edgeForestCount he, forestsWithEdge_eq_edgeForestCount hf]
    rcases edgePair_dichotomy he hf hef with horb | horb
    · rw [horb.forestsWithPair_eq, div_le_mul_div_iff_nat (forestCount_pos n)]
      exact adjOrbitIneq_iff.mp (hadj horb.three_le)
    · rw [horb.forestsWithPair_eq, div_le_mul_div_iff_nat (forestCount_pos n)]
      exact disOrbitIneq_iff.mp (hdis horb.four_le)

theorem strictPairwiseNegCorr_complete_iff_orbits {n : ℕ} (hn : 3 ≤ n) :
    (∀ ⦃e f : Sym2 (Fin n)⦄,
        e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet → f ∈ (⊤ : SimpleGraph (Fin n)).edgeSet → e ≠ f →
        forestProb n (fun F ↦ e ∈ F.edgeSet ∧ f ∈ F.edgeSet) <
          forestProb n (fun F ↦ e ∈ F.edgeSet) * forestProb n (fun F ↦ f ∈ F.edgeSet)) ↔
      StrictAdjOrbitIneq n ∧ (4 ≤ n → StrictDisOrbitIneq n) := by
  refine ⟨fun h ↦ ⟨?_, fun hn4 ↦ ?_⟩, fun ⟨hadj, hdis⟩ e f he hf hef ↦ ?_⟩
  · have href := isAdjacentEdgePair_ref hn
    have hineq := h (refEdge01_mem_edgeSet_top (by omega)) (refEdge02_mem_edgeSet_top hn)
      href.2.2.1
    rwa [forestProb_mem_edgeSet_pair, forestProb_mem_edgeSet, forestProb_mem_edgeSet,
      href.forestsWithPair_eq, forestsWithEdge_eq_edgeForestCount (refEdge01_mem_edgeSet_top _),
      forestsWithEdge_eq_edgeForestCount (refEdge02_mem_edgeSet_top _),
      div_lt_mul_div_iff_nat (forestCount_pos n), ← strictAdjOrbitIneq_iff] at hineq
  · have href := isDisjointEdgePair_ref hn4
    have hineq := h (refEdge01_mem_edgeSet_top (by omega)) (refEdge23_mem_edgeSet_top hn4) href.ne
    rwa [forestProb_mem_edgeSet_pair, forestProb_mem_edgeSet, forestProb_mem_edgeSet,
      href.forestsWithPair_eq, forestsWithEdge_eq_edgeForestCount (refEdge01_mem_edgeSet_top _),
      forestsWithEdge_eq_edgeForestCount (refEdge23_mem_edgeSet_top _),
      div_lt_mul_div_iff_nat (forestCount_pos n), ← strictDisOrbitIneq_iff] at hineq
  · rw [forestProb_mem_edgeSet_pair, forestProb_mem_edgeSet, forestProb_mem_edgeSet,
      forestsWithEdge_eq_edgeForestCount he, forestsWithEdge_eq_edgeForestCount hf]
    rcases edgePair_dichotomy he hf hef with horb | horb
    · rw [horb.forestsWithPair_eq, div_lt_mul_div_iff_nat (forestCount_pos n)]
      exact strictAdjOrbitIneq_iff.mp hadj
    · rw [horb.forestsWithPair_eq, div_lt_mul_div_iff_nat (forestCount_pos n)]
      exact strictDisOrbitIneq_iff.mp (hdis horb.four_le)

/-! ### Tree-count formulas, normalised forest count, kernels, and $\Delta(n)$ -/

/-- Closed-form Cayley tree count $t(k) = k^{k-2}$ ($t(0) = 0$, $t(1) = t(2) = 1$). -/
def treeFormula (k : ℕ) : ℕ := if k = 0 then 0 else if k ≤ 2 then 1 else k ^ (k - 2)

theorem treeFormula_def (k : ℕ) :
    treeFormula k = if k = 0 then 0 else if k ≤ 2 then 1 else k ^ (k - 2) := by rfl

@[simp] theorem treeFormula_zero : treeFormula 0 = 0 := by rfl
@[simp] theorem treeFormula_one : treeFormula 1 = 1 := by rfl
@[simp] theorem treeFormula_two : treeFormula 2 = 1 := by rfl

theorem treeFormula_of_two_le {k : ℕ} (hk : 2 ≤ k) : treeFormula k = k ^ (k - 2) := by
  rw [treeFormula_def]
  rcases eq_or_lt_of_le hk with rfl | hk'
  · simp
  · have h1 : k ≠ 0 := by omega
    have h2 : ¬ k ≤ 2 := by omega
    simp [h1, h2]

theorem cast_treeFormula_eq_zpow {k : ℕ} (hk : 1 ≤ k) :
    (treeFormula k : ℝ) = (k : ℝ) ^ ((k : ℤ) - 2) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · norm_num
  · rw [treeFormula_of_two_le hk2]
    have hexp : ((k : ℤ) - 2) = ((k - 2 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast, Nat.cast_pow]

/-- Closed-form count $t_2(k) = 2 k^{k-3}$ of trees on a $k$-set containing a fixed edge. -/
def treeEdgeFormula (k : ℕ) : ℕ := if k < 2 then 0 else if k = 2 then 1 else 2 * k ^ (k - 3)

theorem treeEdgeFormula_def (k : ℕ) :
    treeEdgeFormula k = if k < 2 then 0 else if k = 2 then 1 else 2 * k ^ (k - 3) := by rfl

@[simp] theorem treeEdgeFormula_zero : treeEdgeFormula 0 = 0 := by rfl
@[simp] theorem treeEdgeFormula_one : treeEdgeFormula 1 = 0 := by rfl
@[simp] theorem treeEdgeFormula_two : treeEdgeFormula 2 = 1 := by rfl

theorem treeEdgeFormula_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    treeEdgeFormula k = 2 * k ^ (k - 3) := by
  rw [treeEdgeFormula_def]
  have h1 : ¬ k < 2 := by omega
  have h2 : k ≠ 2 := by omega
  simp [h1, h2]

theorem cast_treeEdgeFormula_eq_zpow {k : ℕ} (hk : 2 ≤ k) :
    (treeEdgeFormula k : ℝ) = 2 * (k : ℝ) ^ ((k : ℤ) - 3) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · norm_num
  · rw [treeEdgeFormula_of_three_le hk3]
    have hexp : ((k : ℤ) - 3) = ((k - 3 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]; push_cast; rfl

/-- Closed-form count $t_3(k) = 3 k^{k-4}$ of trees on a $k$-set containing two adjacent edges. -/
def treeAdjFormula (k : ℕ) : ℕ := if k < 3 then 0 else if k = 3 then 1 else 3 * k ^ (k - 4)

theorem treeAdjFormula_def (k : ℕ) :
    treeAdjFormula k = if k < 3 then 0 else if k = 3 then 1 else 3 * k ^ (k - 4) := by rfl

@[simp] theorem treeAdjFormula_zero : treeAdjFormula 0 = 0 := by rfl
@[simp] theorem treeAdjFormula_one : treeAdjFormula 1 = 0 := by rfl
@[simp] theorem treeAdjFormula_two : treeAdjFormula 2 = 0 := by rfl
@[simp] theorem treeAdjFormula_three : treeAdjFormula 3 = 1 := by rfl

theorem treeAdjFormula_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    treeAdjFormula k = 3 * k ^ (k - 4) := by
  rw [treeAdjFormula_def]
  have h1 : ¬ k < 3 := by omega
  have h2 : k ≠ 3 := by omega
  simp [h1, h2]

theorem cast_treeAdjFormula_eq_zpow {k : ℕ} (hk : 3 ≤ k) :
    (treeAdjFormula k : ℝ) = 3 * (k : ℝ) ^ ((k : ℤ) - 4) := by
  rcases eq_or_lt_of_le hk with rfl | hk4
  · norm_num
  · rw [treeAdjFormula_of_four_le hk4]
    have hexp : ((k : ℤ) - 4) = ((k - 4 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]; push_cast; rfl

/-- Closed-form count $t_4(k) = 4 k^{k-4}$ of trees on a $k$-set containing two disjoint edges. -/
def treeDisFormula (k : ℕ) : ℕ := if k < 4 then 0 else 4 * k ^ (k - 4)

theorem treeDisFormula_def (k : ℕ) :
    treeDisFormula k = if k < 4 then 0 else 4 * k ^ (k - 4) := by rfl

@[simp] theorem treeDisFormula_zero : treeDisFormula 0 = 0 := by rfl
@[simp] theorem treeDisFormula_one : treeDisFormula 1 = 0 := by rfl
@[simp] theorem treeDisFormula_two : treeDisFormula 2 = 0 := by rfl
@[simp] theorem treeDisFormula_three : treeDisFormula 3 = 0 := by rfl

theorem treeDisFormula_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    treeDisFormula k = 4 * k ^ (k - 4) := by
  rw [treeDisFormula_def]
  have h1 : ¬ k < 4 := by omega
  simp [h1]

theorem cast_treeDisFormula_eq_zpow {k : ℕ} (hk : 4 ≤ k) :
    (treeDisFormula k : ℝ) = 4 * (k : ℝ) ^ ((k : ℤ) - 4) := by
  rw [treeDisFormula_of_four_le hk]
  have hexp : ((k : ℤ) - 4) = ((k - 4 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast]; push_cast; rfl

/-- Normalised forest count $a_n = A(n) / n^{n-2}$ as a real number. -/
noncomputable def normForestCount (n : ℕ) : ℝ :=
  (forestCount n : ℝ) / (n : ℝ) ^ ((n : ℤ) - 2)

theorem normForestCount_def (n : ℕ) :
    normForestCount n = (forestCount n : ℝ) / (n : ℝ) ^ ((n : ℤ) - 2) := by rfl

/-- Exact rational counterpart of the normalised forest count $a_n = A(n) / n^{n-2}$. -/
noncomputable def normForestCountRat (n : ℕ) : ℚ :=
  (forestCount n : ℚ) / (n : ℚ) ^ ((n : ℤ) - 2)

theorem normForestCountRat_def (n : ℕ) :
    normForestCountRat n = (forestCount n : ℚ) / (n : ℚ) ^ ((n : ℤ) - 2) := by rfl

@[simp]
theorem cast_normForestCountRat (n : ℕ) :
    ((normForestCountRat n : ℚ) : ℝ) = normForestCount n := by
  rw [normForestCountRat_def, normForestCount_def]; push_cast; rfl

@[simp]
theorem normForestCount_one : normForestCount 1 = 1 := by
  rw [normForestCount_def, forestCount_one]; norm_num

@[simp]
theorem normForestCount_two : normForestCount 2 = 2 := by
  rw [normForestCount_def, forestCount_two]; norm_num

theorem normForestCount_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    normForestCount n = (forestCount n : ℝ) / (n : ℝ) ^ (n - 2) := by
  rw [normForestCount_def]
  have hexp : ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast]

theorem normForestCount_pos {n : ℕ} (hn : 1 ≤ n) : 0 < normForestCount n := by
  rw [normForestCount_def]
  exact div_pos (Nat.cast_pos.mpr (forestCount_pos n)) (zpow_pos (by positivity) _)

theorem forestCount_eq_normForestCount_mul {n : ℕ} (hn : 1 ≤ n) :
    (forestCount n : ℝ) = normForestCount n * (n : ℝ) ^ ((n : ℤ) - 2) := by
  rw [normForestCount_def]
  exact (div_mul_cancel₀ _ (zpow_pos (by positivity) _).ne').symm

/-- Combinatorial sum $g(k) = \sum_{T} \deg_T(0)^2$ over all spanning trees $T$ on `Fin k`. -/
noncomputable def treeDegSqSum (k : ℕ) : ℕ :=
  if hk : 1 ≤ k then
    ∑ T ∈ completeTreeFinset k, (Nat.card (T.neighborSet ⟨0, by omega⟩)) ^ 2
  else 0

theorem treeDegSqSum_def (k : ℕ) :
    treeDegSqSum k =
      if hk : 1 ≤ k then
        ∑ T ∈ completeTreeFinset k, (Nat.card (T.neighborSet ⟨0, by omega⟩)) ^ 2
      else 0 := by rfl

@[simp] theorem treeDegSqSum_zero : treeDegSqSum 0 = 0 := by rfl

theorem treeDegSqSum_eq_of_le {k : ℕ} (hk : 1 ≤ k) :
    treeDegSqSum k =
      ∑ T ∈ completeTreeFinset k, (Nat.card (T.neighborSet ⟨0, by omega⟩)) ^ 2 := by
  rw [treeDegSqSum_def]; simp [hk]

@[simp]
theorem treeDegSqSum_one : treeDegSqSum 1 = 0 := by
  rw [treeDegSqSum_eq_of_le le_rfl]
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  rw [eq_bot_of_subsingleton T]; simp

/-- Closed-form integer expression for the tree degree-square sum $g(k)$. -/
def treeDegSqFormula (k : ℕ) : ℕ :=
  if k ≤ 1 then 0
  else if k = 2 then 1
  else if k = 3 then 6
  else k ^ (k - 2) + 3 * (k - 2) * k ^ (k - 3) + (k - 2) * (k - 3) * k ^ (k - 4)

theorem treeDegSqFormula_def (k : ℕ) :
    treeDegSqFormula k =
      if k ≤ 1 then 0
      else if k = 2 then 1
      else if k = 3 then 6
      else k ^ (k - 2) + 3 * (k - 2) * k ^ (k - 3) + (k - 2) * (k - 3) * k ^ (k - 4) := by rfl

@[simp] theorem treeDegSqFormula_zero : treeDegSqFormula 0 = 0 := by rfl
@[simp] theorem treeDegSqFormula_one : treeDegSqFormula 1 = 0 := by rfl
@[simp] theorem treeDegSqFormula_two : treeDegSqFormula 2 = 1 := by rfl
@[simp] theorem treeDegSqFormula_three : treeDegSqFormula 3 = 6 := by rfl

theorem treeDegSqFormula_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    treeDegSqFormula k =
      k ^ (k - 2) + 3 * (k - 2) * k ^ (k - 3) + (k - 2) * (k - 3) * k ^ (k - 4) := by
  rw [treeDegSqFormula_def]
  have h1 : ¬ k ≤ 1 := by omega
  have h2 : k ≠ 2 := by omega
  have h3 : k ≠ 3 := by omega
  simp [h1, h2, h3]

theorem cast_treeDegSqFormula_eq_zpow {k : ℕ} (hk : 1 ≤ k) :
    (treeDegSqFormula k : ℝ) =
      (k : ℝ) ^ ((k : ℤ) - 2) + 3 * ((k : ℝ) - 2) * (k : ℝ) ^ ((k : ℤ) - 3) +
        ((k : ℝ) - 2) * ((k : ℝ) - 3) * (k : ℝ) ^ ((k : ℤ) - 4) := by
  by_cases hk4 : 4 ≤ k
  · rw [treeDegSqFormula_of_four_le hk4]
    have h2 : ((k : ℤ) - 2) = ((k - 2 : ℕ) : ℤ) := by omega
    have h3 : ((k : ℤ) - 3) = ((k - 3 : ℕ) : ℤ) := by omega
    have h4 : ((k : ℤ) - 4) = ((k - 4 : ℕ) : ℤ) := by omega
    have hk2 : 2 ≤ k := by omega
    have hk3 : 3 ≤ k := by omega
    rw [h2, h3, h4, zpow_natCast, zpow_natCast, zpow_natCast]
    push_cast [Nat.cast_sub hk2, Nat.cast_sub hk3]; rfl
  · interval_cases k <;> norm_num

theorem cast_treeDegSqFormula_eq_poly_zpow {k : ℕ} (hk : 1 ≤ k) :
    (treeDegSqFormula k : ℝ) =
      (k : ℝ) ^ ((k : ℤ) - 4) * (5 * (k : ℝ) ^ 2 - 11 * (k : ℝ) + 6) := by
  rw [cast_treeDegSqFormula_eq_zpow hk]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp2 : (k : ℝ) ^ ((k : ℤ) - 2) = (k : ℝ) ^ ((k : ℤ) - 4) * (k : ℝ) ^ 2 := by
    have he : ((k : ℤ) - 2) = ((k : ℤ) - 4) + (2 : ℕ) := by omega
    rw [he, zpow_add₀ hk0, zpow_natCast]
  have hp3 : (k : ℝ) ^ ((k : ℤ) - 3) = (k : ℝ) ^ ((k : ℤ) - 4) * (k : ℝ) := by
    have he : ((k : ℤ) - 3) = ((k : ℤ) - 4) + 1 := by omega
    rw [he, zpow_add_one₀ hk0]
  rw [hp2, hp3]; ring

/-- Disjoint-orbit exact gap quantity
$\Delta(n) = \mathbf{E}[D_n] - \mathbf{E}[m_n] - \mathrm{Var}(m_n)
- \frac{(4n - 6)\mathbf{E}[m_n]^2}{n(n - 1)}$. -/
noncomputable def disjointDelta (n : ℕ) : ℝ :=
  meanDegSq n - meanEdge n - forestVar n (fun F ↦ (edgeCount F : ℝ)) -
    ((4 * (n : ℝ) - 6) * (meanEdge n) ^ 2) / ((n : ℝ) * ((n : ℝ) - 1))

theorem disjointDelta_def (n : ℕ) :
    disjointDelta n =
      meanDegSq n - meanEdge n - forestVar n (fun F ↦ (edgeCount F : ℝ)) -
        ((4 * (n : ℝ) - 6) * (meanEdge n) ^ 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by rfl

/-- Rational remainder term $R(n, \mu) = \frac{(4\mu^2 + 4\mu - 2)n - 6\mu^2}{n(n - 1)}$. -/
noncomputable def deltaRem (n : ℕ) (μ : ℝ) : ℝ :=
  ((4 * μ ^ 2 + 4 * μ - 2) * (n : ℝ) - 6 * μ ^ 2) / ((n : ℝ) * ((n : ℝ) - 1))

theorem deltaRem_def (n : ℕ) (μ : ℝ) :
    deltaRem n μ =
      ((4 * μ ^ 2 + 4 * μ - 2) * (n : ℝ) - 6 * μ ^ 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by rfl

/-- Normalised peeling kernel $q_m(n) = \binom{n-1}{m} m^{m-2} (n - m)^{n-m-2} / n^{n-2}$. -/
noncomputable def peelKernel (m n : ℕ) : ℝ :=
  ((n - 1).choose m : ℝ) * (m : ℝ) ^ ((m : ℤ) - 2) *
    ((n - m : ℕ) : ℝ) ^ (((n - m : ℕ) : ℤ) - 2) / (n : ℝ) ^ ((n : ℤ) - 2)

theorem peelKernel_def (m n : ℕ) :
    peelKernel m n =
      ((n - 1).choose m : ℝ) * (m : ℝ) ^ ((m : ℤ) - 2) *
        ((n - m : ℕ) : ℝ) ^ (((n - m : ℕ) : ℤ) - 2) / (n : ℝ) ^ ((n : ℤ) - 2) := by rfl

/-- Asymptotic limiting kernel $w_m = m^{m-2} e^{-m} / m!$. -/
noncomputable def limitKernel (m : ℕ) : ℝ :=
  (m : ℝ) ^ ((m : ℤ) - 2) * Real.exp (-(m : ℝ)) / (m.factorial : ℝ)

theorem limitKernel_def (m : ℕ) :
    limitKernel m = (m : ℝ) ^ ((m : ℤ) - 2) * Real.exp (-(m : ℝ)) / (m.factorial : ℝ) := by rfl

theorem limitKernel_pos {m : ℕ} (hm : 1 ≤ m) : 0 < limitKernel m := by
  rw [limitKernel_def]
  exact div_pos (mul_pos (zpow_pos (Nat.cast_pos.mpr hm) _) (Real.exp_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos m))

/-- Exponential-generating-function term $v_m = A(m) e^{-m} / m!$ at $z = e^{-1}$. -/
noncomputable def forestEgfTerm (m : ℕ) : ℝ :=
  (forestCount m : ℝ) * Real.exp (-(m : ℝ)) / (m.factorial : ℝ)

theorem forestEgfTerm_def (m : ℕ) :
    forestEgfTerm m = (forestCount m : ℝ) * Real.exp (-(m : ℝ)) / (m.factorial : ℝ) := by rfl

@[simp]
theorem forestEgfTerm_zero : forestEgfTerm 0 = 1 := by
  rw [forestEgfTerm_def, forestCount_zero]; simp

theorem forestEgfTerm_pos (m : ℕ) : 0 < forestEgfTerm m := by
  rw [forestEgfTerm_def]
  exact div_pos (mul_pos (Nat.cast_pos.mpr (forestCount_pos m)) (Real.exp_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos m))

theorem limitKernel_mul_normForestCount {m : ℕ} (hm : 1 ≤ m) :
    limitKernel m * normForestCount m = forestEgfTerm m := by
  rw [limitKernel_def, normForestCount_def, forestEgfTerm_def]
  have hpow : (m : ℝ) ^ ((m : ℤ) - 2) ≠ 0 := (zpow_pos (Nat.cast_pos.mpr hm) _).ne'
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp

/-- Ratio $R_m(n) = q_m(n) / w_m$ comparing the finite-$n$ peeling kernel to its limit. -/
noncomputable def kernelRatio (m n : ℕ) : ℝ := peelKernel m n / limitKernel m

theorem kernelRatio_def (m n : ℕ) : kernelRatio m n = peelKernel m n / limitKernel m := by rfl

theorem peelKernel_mul_normForestCount {m n : ℕ} (hm : 1 ≤ m) :
    peelKernel m n * normForestCount m = forestEgfTerm m * kernelRatio m n := by
  rw [kernelRatio_def, ← limitKernel_mul_normForestCount hm]
  have hw : limitKernel m ≠ 0 := (limitKernel_pos hm).ne'
  field_simp

/-- Shifted kernel ratio $\rho_m(n) = R_m(n) / (1 - m / n)$. -/
noncomputable def shiftedKernelRatio (m n : ℕ) : ℝ :=
  kernelRatio m n / (1 - (m : ℝ) / (n : ℝ))

theorem shiftedKernelRatio_def (m n : ℕ) :
    shiftedKernelRatio m n = kernelRatio m n / (1 - (m : ℝ) / (n : ℝ)) := by rfl

/-- Component-marking weight $\tau_j(n) = \binom{n}{j} (n - j)^{n-j-2} A(j) / A(n)$. -/
noncomputable def markTau (j n : ℕ) : ℝ :=
  (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) ^ (((n - j : ℕ) : ℤ) - 2) *
    (forestCount j : ℝ) / (forestCount n : ℝ)

theorem markTau_def (j n : ℕ) :
    markTau j n =
      (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) ^ (((n - j : ℕ) : ℤ) - 2) *
        (forestCount j : ℝ) / (forestCount n : ℝ) := by rfl

theorem markTau_zero {n : ℕ} : markTau 0 n = 1 / normForestCount n := by
  rw [markTau_def, normForestCount_def, Nat.choose_zero_right, Nat.sub_zero, forestCount_zero]
  simp

/-- Vertex-complement component-marking weight
$\sigma_k(n) = \binom{n-1}{k} k^{k-2} A(n - k) / A(n)$. -/
noncomputable def markSigma (k n : ℕ) : ℝ :=
  ((n - 1).choose k : ℝ) * (k : ℝ) ^ ((k : ℤ) - 2) *
    (forestCount (n - k) : ℝ) / (forestCount n : ℝ)

theorem markSigma_def (k n : ℕ) :
    markSigma k n =
      ((n - 1).choose k : ℝ) * (k : ℝ) ^ ((k : ℤ) - 2) *
        (forestCount (n - k) : ℝ) / (forestCount n : ℝ) := by rfl

/-- Degree-square peeling summand $\varphi_k(n) = n g(k) - (5n - \tfrac{29}{2}) k^{k-2}$. -/
noncomputable def degSqPhi (n k : ℕ) : ℝ :=
  (n : ℝ) * (treeDegSqSum k : ℝ) - (5 * (n : ℝ) - 29 / 2) * (k : ℝ) ^ ((k : ℤ) - 2)

theorem degSqPhi_def (n k : ℕ) :
    degSqPhi n k =
      (n : ℝ) * (treeDegSqSum k : ℝ) - (5 * (n : ℝ) - 29 / 2) * (k : ℝ) ^ ((k : ℤ) - 2) := by rfl

/-- Upward quadratic factor $h_n(x) = \tfrac{29}{2} x^2 - 11 n x + 6 n$ in $\varphi_k$. -/
noncomputable def degSqParabola (n : ℕ) (x : ℝ) : ℝ :=
  (29 / 2 : ℝ) * x ^ 2 - 11 * (n : ℝ) * x + 6 * (n : ℝ)

theorem degSqParabola_def (n : ℕ) (x : ℝ) :
    degSqParabola n x = (29 / 2 : ℝ) * x ^ 2 - 11 * (n : ℝ) * x + 6 * (n : ℝ) := by rfl

end Papers.arxiv_2609_26134
