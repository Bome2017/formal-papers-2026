module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Raymond Jiang,
   Krishna Kalathur, "Multi-tier Flexible Graph Connectivity", arXiv:2608.28313,
   https://arxiv.org/abs/2608.28313. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28313.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Combinatorics.WeightedCut.Contraction
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Karger's Approximate Min-Cut Counting Theorem

Formalizes real-weighted global cuts and **Theorem 2.2** (`thm:kargercuts`, `main.tex`,
L204-210): Karger's `O(|V|^{2α})` upper bound on the number of `α`-approximate global minimum
cuts of a non-negatively weighted undirected graph with positive global min-cut `λ > 0`
(including the sharp constant-1 bound `|V|^m` for half-integer `α = m / 2`, `m ≥ 2`).
-/

public section

namespace Papers.arxiv_2608_28313

open Finset
open Cslib.WeightedCut

section RealCutWeights

/-- All nontrivial cuts `∅ ≠ R ⊂neq V` of a finite vertex set `V`. -/
def nonTrivialCuts (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  Finset.univ.filter fun R : Finset V ↦ R.Nonempty ∧ R ≠ Finset.univ

/-- Membership in `nonTrivialCuts V` is `IsNonTrivialCut R`. -/
@[simp]
lemma mem_nonTrivialCuts {V : Type*} [Fintype V] [DecidableEq V] {R : Finset V} :
    R ∈ nonTrivialCuts V ↔ IsNonTrivialCut R := by
  simp [nonTrivialCuts, IsNonTrivialCut]

/-- When `2 ≤ |V|`, `nonTrivialCuts V` is nonempty. -/
lemma nonTrivialCuts_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) : (nonTrivialCuts V).Nonempty := by
  obtain ⟨R, hR⟩ := exists_isNonTrivialCut hV
  exact ⟨R, mem_nonTrivialCuts.mpr hR⟩

/-- The number of nontrivial cuts on `V` is `2^|V| - 2` when `1 ≤ |V|`. -/
lemma card_nonTrivialCuts {V : Type*} [Fintype V] [DecidableEq V] (hV : 1 ≤ Fintype.card V) :
    (nonTrivialCuts V).card = 2 ^ Fintype.card V - 2 := by
  have hne : (∅ : Finset V) ≠ Finset.univ := by
    intro h
    have hcard := congrArg Finset.card h
    simp only [Finset.card_empty, Finset.card_univ] at hcard
    omega
  have hEq : nonTrivialCuts V = (Finset.univ : Finset (Finset V)) \ {∅, Finset.univ} := by
    ext R
    simp only [mem_nonTrivialCuts, IsNonTrivialCut, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, Finset.mem_singleton, true_and, not_or, Finset.nonempty_iff_ne_empty]
  rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_finset, Finset.card_pair hne]

/-- Symmetric pair-weight matrix induced by a simple graph `G` and edge weights `w`. -/
def pairWeight {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (u v : V) : ℝ :=
  if G.Adj u v then w s(u, v) else 0

/-- `pairWeight G w` has zero diagonal. -/
lemma pairWeight_diag {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (u : V) : pairWeight G w u u = 0 := by
  simp [pairWeight]

/-- `pairWeight G w` is symmetric. -/
lemma pairWeight_symm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (u v : V) : pairWeight G w u v = pairWeight G w v u := by
  simp only [pairWeight, Sym2.eq_swap]
  by_cases h : G.Adj u v
  · simp [h, h.symm]
  · have h' : ¬ G.Adj v u := fun hvu ↦ h hvu.symm
    simp [h, h']

/-- `pairWeight G w` is non-negative when `w ≥ 0` on `G.edgeFinset`. -/
lemma pairWeight_nonneg {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    [Fintype G.edgeSet] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (u v : V) :
    0 ≤ pairWeight G w u v := by
  unfold pairWeight
  split_ifs with h
  · exact hw s(u, v) (by simpa [SimpleGraph.mem_edgeFinset] using h)
  · exact le_rfl

/-- `Cslib.WeightedCut.cutWeight (pairWeight G w) R` equals
`edgeWeight w (cutEdges G.edgeFinset R)`. -/
lemma cutWeight_pairWeight_eq_edgeWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (R : Finset V) :
    cutWeight (pairWeight G w) R = edgeWeight w (cutEdges G.edgeFinset R) := by
  rw [edgeWeight_eq_sum]
  unfold cutWeight
  rw [← Finset.sum_product']
  have hzero :
      ∑ p ∈ R ×ˢ (Finset.univ \ R), pairWeight G w p.1 p.2 =
        ∑ p ∈ (R ×ˢ (Finset.univ \ R)).filter (fun p : V × V ↦ G.Adj p.1 p.2), w s(p.1, p.2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ rfl
  rw [hzero]
  refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpprod, hadj⟩
    rcases Finset.mem_product.mp hpprod with ⟨hu, hv⟩
    have hvnot : p.2 ∉ R := (Finset.mem_sdiff.mp hv).2
    rw [mem_cutEdges, SimpleGraph.mem_edgeFinset]
    exact ⟨hadj, (crossesCut_mk_iff R p.1 p.2).mpr (.inl ⟨hu, hvnot⟩)⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1 with ⟨hu₁, hv₁⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1 with ⟨hu₂, hv₂⟩
    have hv₂not : p₂.2 ∉ R := (Finset.mem_sdiff.mp hv₂).2
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hu₁) hv₂not
  · intro e he
    rw [mem_cutEdges, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rcases he with ⟨hadj, hcross⟩
      rcases (crossesCut_mk_iff R u v).mp hcross with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨(u, v), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩, hadj⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩, hadj.symm⟩,
          Sym2.eq_swap⟩
  · intro _ _
    rfl

/-- Global minimum cut value `λ = min_{∅ ≠ R ⊂neq V} w(δ(R))` for real edge weights `w`
(`main.tex`, L205). -/
def globalMinCut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (w : Sym2 V → ℝ) : ℝ :=
  if h : (nonTrivialCuts V).Nonempty then
    (nonTrivialCuts V).inf' h (fun R ↦ edgeWeight w (cutEdges G.edgeFinset R))
  else 0

/-- `globalMinCut G w` is at most the weight of every nontrivial cut `R`. -/
lemma globalMinCut_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (w : Sym2 V → ℝ) {R : Finset V} (hR : IsNonTrivialCut R) :
    globalMinCut G w ≤ edgeWeight w (cutEdges G.edgeFinset R) := by
  have hne : (nonTrivialCuts V).Nonempty := ⟨R, mem_nonTrivialCuts.mpr hR⟩
  unfold globalMinCut
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le _ (mem_nonTrivialCuts.mpr hR)

/-- When `2 ≤ |V|`, `globalMinCut G w` is attained by some nontrivial cut `R`. -/
lemma exists_cut_eq_globalMinCut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (w : Sym2 V → ℝ) (hV : 2 ≤ Fintype.card V) :
    ∃ R : Finset V, IsNonTrivialCut R ∧
      edgeWeight w (cutEdges G.edgeFinset R) = globalMinCut G w := by
  have hne := nonTrivialCuts_nonempty hV
  obtain ⟨R, hRmem, hRmin⟩ :=
    Finset.exists_min_image (nonTrivialCuts V) (fun R ↦ edgeWeight w (cutEdges G.edgeFinset R)) hne
  refine ⟨R, mem_nonTrivialCuts.mp hRmem,
    le_antisymm ?_ (globalMinCut_le G w (mem_nonTrivialCuts.mp hRmem))⟩
  unfold globalMinCut
  simp only [hne, ↓reduceDIte]
  exact Finset.le_inf' hne _ hRmin

/-- When `2 ≤ |V|`, `b ≤ globalMinCut G w` iff `b ≤ w(δ(R))` for all nontrivial cuts `R`. -/
lemma le_globalMinCut_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (w : Sym2 V → ℝ) (hV : 2 ≤ Fintype.card V) (b : ℝ) :
    b ≤ globalMinCut G w ↔ ∀ R : Finset V, IsNonTrivialCut R →
      b ≤ edgeWeight w (cutEdges G.edgeFinset R) := by
  have hne := nonTrivialCuts_nonempty hV
  constructor
  · intro h R hR
    exact h.trans (globalMinCut_le G w hR)
  · intro h
    unfold globalMinCut
    simp only [hne, ↓reduceDIte]
    exact Finset.le_inf' hne _ fun R hR ↦ h R (mem_nonTrivialCuts.mp hR)

/-- The finite set of nontrivial cuts of `(G, w)` of weight at most `B` (`main.tex`, L207). -/
noncomputable def approxMinCuts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (w : Sym2 V → ℝ) (B : ℝ) : Finset (Finset V) := by
  classical
  exact (nonTrivialCuts V).filter fun R ↦ edgeWeight w (cutEdges G.edgeFinset R) ≤ B

/-- Membership characterization for `approxMinCuts`. -/
lemma mem_approxMinCuts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {w : Sym2 V → ℝ} {B : ℝ} {R : Finset V} :
    R ∈ approxMinCuts G w B ↔
      IsNonTrivialCut R ∧ edgeWeight w (cutEdges G.edgeFinset R) ≤ B := by
  classical
  unfold approxMinCuts
  simp only [Finset.mem_filter, mem_nonTrivialCuts]

end RealCutWeights

section KargerCounting

/-- Symmetric, loopless, non-negative real weight matrix on `Fin r`. -/
private structure IsRealWeight {r : ℕ} (W : Fin r → Fin r → ℝ) : Prop where
  diag : ∀ u, W u u = 0
  symm : ∀ u v, W u v = W v u
  nonneg : ∀ u v, 0 ≤ W u v

private def realTotalDoubled {r : ℕ} (W : Fin r → Fin r → ℝ) : ℝ :=
  ∑ u : Fin r, ∑ v : Fin r, W u v

private lemma cutWeight_singleton_real {r : ℕ} {W : Fin r → Fin r → ℝ}
    (hW : IsRealWeight W) (a : Fin r) :
    cutWeight W ({a} : Finset (Fin r)) = ∑ v : Fin r, W a v := by
  unfold cutWeight
  rw [Finset.sum_singleton, ← Finset.sum_erase_add _ (fun v ↦ W a v) (Finset.mem_univ a),
    hW.diag a, add_zero]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v
  simp

private lemma mul_min_le_realTotalDoubled {r : ℕ} (hr : 2 ≤ r) {W : Fin r → Fin r → ℝ}
    (hW : IsRealWeight W) {lam : ℝ}
    (hmin : ∀ B : Finset (Fin r), IsNonTrivialCut B → lam ≤ cutWeight W B) :
    (r : ℝ) * lam ≤ realTotalDoubled W := by
  have hcard : 2 ≤ Fintype.card (Fin r) := by simpa using hr
  calc
    (r : ℝ) * lam = ∑ _a : Fin r, lam := by simp [Finset.sum_const]
    _ ≤ ∑ a : Fin r, cutWeight W ({a} : Finset (Fin r)) :=
      Finset.sum_le_sum fun a _ ↦ hmin {a} (isNonTrivialCut_singleton hcard a)
    _ = realTotalDoubled W := by
      unfold realTotalDoubled
      refine Finset.sum_congr rfl fun a _ ↦ cutWeight_singleton_real hW a

private lemma sum_sameSide_eq_realTotalDoubled_sub {r : ℕ} {W : Fin r → Fin r → ℝ}
    (hW : IsRealWeight W) (B : Finset (Fin r)) :
    (∑ u : Fin r, ∑ v : Fin r, if (u ∈ B ↔ v ∈ B) then W u v else 0) =
      realTotalDoubled W - 2 * cutWeight W B := by
  have hcompl : cutWeight W (Finset.univ \ B) = cutWeight W B :=
    cutWeight_univ_sdiff_of_symm hW.symm B
  have hsplit : realTotalDoubled W =
      (∑ u : Fin r, ∑ v : Fin r, if (u ∈ B ↔ v ∈ B) then W u v else 0) +
        (∑ u : Fin r, ∑ v : Fin r, if ¬(u ∈ B ↔ v ∈ B) then W u v else 0) := by
    unfold realTotalDoubled
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : (u ∈ B ↔ v ∈ B) <;> simp [h]
  have hcross : (∑ u : Fin r, ∑ v : Fin r, if ¬(u ∈ B ↔ v ∈ B) then W u v else 0) =
      2 * cutWeight W B := by
    have h1 : (∑ u : Fin r, ∑ v : Fin r, if ¬(u ∈ B ↔ v ∈ B) then W u v else 0) =
        (∑ u ∈ B, ∑ v ∈ Finset.univ \ B, W u v) +
          (∑ u ∈ Finset.univ \ B, ∑ v ∈ B, W u v) := by
      rw [← Finset.sum_add_sum_compl B (f := fun u ↦ ∑ v : Fin r,
        if ¬(u ∈ B ↔ v ∈ B) then W u v else 0)]
      have hcompl_eq : Bᶜ = Finset.univ \ B := by ext x; simp
      rw [hcompl_eq]
      congr 1
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext v; simp [hu]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hunot : u ∉ B := (Finset.mem_sdiff.mp hu).2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext v; simp [hunot]
    have h2 : (∑ u ∈ Finset.univ \ B, ∑ v ∈ B, W u v) = cutWeight W (Finset.univ \ B) := by
      unfold cutWeight
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v; simp
    rw [h1, h2, hcompl]
    unfold cutWeight
    ring
  linarith

private def mergePairReal {r : ℕ} (W : Fin r → Fin r → ℝ) (u v i j : Fin r) : ℝ :=
  if i = v ∨ j = v then 0
  else if i = u ∧ j = u then 0
  else if i = u then W u j + W v j
  else if j = u then W i u + W i v
  else W i j

private def contractMatrixReal {m : ℕ} (W : Fin (m + 1) → Fin (m + 1) → ℝ)
    (u v : Fin (m + 1)) (i j : Fin m) : ℝ :=
  mergePairReal W u v (embedCompact v i) (embedCompact v j)

private lemma isRealWeight_mergePairReal {r : ℕ} {W : Fin r → Fin r → ℝ}
    (hW : IsRealWeight W) (u v : Fin r) : IsRealWeight (mergePairReal W u v) := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · unfold mergePairReal
    by_cases hv : i = v
    · simp [hv]
    · by_cases hu : i = u
      · simp [hu]
      · simp [hv, hu, hW.diag]
  · unfold mergePairReal
    by_cases hiv : i = v <;> by_cases hjv : j = v <;>
      by_cases hiu : i = u <;> by_cases hju : j = u <;>
      simp [hiv, hjv, hiu, hju, hW.symm]
  · unfold mergePairReal
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact add_nonneg (hW.nonneg _ _) (hW.nonneg _ _)
    · exact add_nonneg (hW.nonneg _ _) (hW.nonneg _ _)
    · exact hW.nonneg _ _

private lemma isRealWeight_contractMatrixReal {m : ℕ} {W : Fin (m + 1) → Fin (m + 1) → ℝ}
    (hW : IsRealWeight W) (u v : Fin (m + 1)) : IsRealWeight (contractMatrixReal W u v) := by
  have hm := isRealWeight_mergePairReal hW u v
  exact ⟨fun i ↦ hm.diag _, fun i j ↦ hm.symm _ _, fun i j ↦ hm.nonneg _ _⟩

private lemma cutWeight_contractCut_real {m : ℕ} {W : Fin (m + 1) → Fin (m + 1) → ℝ}
    (hW : IsRealWeight W) {u v : Fin (m + 1)} (huv : u ≠ v)
    {B : Finset (Fin (m + 1))} (hsame : u ∈ B ↔ v ∈ B) :
    cutWeight (contractMatrixReal W u v) (contractCut v B) = cutWeight W B := by
  have haux : ∀ (S : Finset (Fin (m + 1))), (u ∈ S ↔ v ∈ S) → u ∈ S →
      cutWeight (contractMatrixReal W u v) (contractCut v S) = cutWeight W S := by
    intro S hS huS
    have hvS : v ∈ S := hS.mp huS
    have hbij : ∀ (A : Finset (Fin (m + 1))) (f : Fin (m + 1) → ℝ),
        (∑ i ∈ contractCut v A, f (embedCompact v i)) = ∑ a ∈ A.erase v, f a := by
      intro A f
      refine Finset.sum_bij (fun i _ ↦ embedCompact v i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [contractCut, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_erase.mpr ⟨embedCompact_ne v i, hi⟩
      · intro i _ j _ hij
        exact embedCompact_injective v hij
      · intro a ha
        rcases Finset.mem_erase.mp ha with ⟨hav, haA⟩
        exact ⟨compactIdx v a hav,
          by simp [contractCut, embedCompact_compactIdx v a hav, haA],
          embedCompact_compactIdx v a hav⟩
      · intro _ _
        rfl
    have hcompl_cut : Finset.univ \ contractCut v S = contractCut v (Finset.univ \ S) := by
      ext i
      simp [contractCut]
    unfold cutWeight contractMatrixReal
    rw [hcompl_cut]
    have hstep1 :
        ∑ i ∈ contractCut v S, ∑ j ∈ contractCut v (Finset.univ \ S),
          mergePairReal W u v (embedCompact v i) (embedCompact v j) =
        ∑ a ∈ S.erase v, ∑ b ∈ (Finset.univ \ S).erase v, mergePairReal W u v a b := by
      calc
        _ = ∑ i ∈ contractCut v S, ∑ b ∈ (Finset.univ \ S).erase v,
              mergePairReal W u v (embedCompact v i) b := by
            refine Finset.sum_congr rfl fun i _ ↦ hbij (Finset.univ \ S) _
        _ = ∑ a ∈ S.erase v, ∑ b ∈ (Finset.univ \ S).erase v, mergePairReal W u v a b :=
            hbij S (fun a ↦ ∑ b ∈ (Finset.univ \ S).erase v, mergePairReal W u v a b)
    rw [hstep1]
    have hvnot : v ∉ Finset.univ \ S := by simp [hvS]
    rw [Finset.erase_eq_of_notMem hvnot]
    have hu_mem : u ∈ S.erase v := Finset.mem_erase.mpr ⟨huv, huS⟩
    rw [← Finset.sum_erase_add _ _ hu_mem]
    have hS_decomp :
        ∑ a ∈ S, ∑ b ∈ Finset.univ \ S, W a b =
          (∑ a ∈ (S.erase v).erase u, ∑ b ∈ Finset.univ \ S, W a b) +
            (∑ b ∈ Finset.univ \ S, W u b) + (∑ b ∈ Finset.univ \ S, W v b) := by
      rw [← Finset.sum_erase_add S _ hvS, ← Finset.sum_erase_add (S.erase v) _ hu_mem]
    rw [hS_decomp]
    have hother :
        ∑ a ∈ (S.erase v).erase u, ∑ b ∈ Finset.univ \ S, mergePairReal W u v a b =
          ∑ a ∈ (S.erase v).erase u, ∑ b ∈ Finset.univ \ S, W a b := by
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      have hau : a ≠ u := (Finset.mem_erase.mp ha).1
      have hav : a ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      have hbu : b ≠ u := fun h ↦ (Finset.mem_sdiff.mp hb).2 (h ▸ huS)
      have hbv : b ≠ v := fun h ↦ (Finset.mem_sdiff.mp hb).2 (h ▸ hvS)
      simp [mergePairReal, hau, hav, hbu, hbv]
    have hu_term :
        ∑ b ∈ Finset.univ \ S, mergePairReal W u v u b =
          (∑ b ∈ Finset.univ \ S, W u b) + (∑ b ∈ Finset.univ \ S, W v b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hbu : b ≠ u := fun h ↦ (Finset.mem_sdiff.mp hb).2 (h ▸ huS)
      have hbv : b ≠ v := fun h ↦ (Finset.mem_sdiff.mp hb).2 (h ▸ hvS)
      simp [mergePairReal, huv, hbu, hbv]
    rw [hother, hu_term]
    ring
  by_cases huB : u ∈ B
  · exact haux B hsame huB
  · have hvB : v ∉ B := fun hv ↦ huB (hsame.mpr hv)
    have hcomp_same : u ∈ Finset.univ \ B ↔ v ∈ Finset.univ \ B := by simp [huB, hvB]
    have hu_comp : u ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huB⟩
    have hcut_comp : contractCut v (Finset.univ \ B) = Finset.univ \ contractCut v B := by
      ext i; simp [contractCut]
    have hc1 := cutWeight_univ_sdiff_of_symm (isRealWeight_contractMatrixReal hW u v).symm
      (contractCut v B)
    have hc2 := cutWeight_univ_sdiff_of_symm hW.symm B
    rw [← hc1, ← hcut_comp, haux (Finset.univ \ B) hcomp_same hu_comp, hc2]

private structure IsRealContraction {n r : ℕ} (W₀ : Fin n → Fin n → ℝ)
    (part : Fin n → Fin r) (W : Fin r → Fin r → ℝ) : Prop where
  surj : Function.Surjective part
  weight : IsRealWeight W
  cut_eq : ∀ B : Finset (Fin r), cutWeight W₀ (pullbackCut part B) = cutWeight W B

private lemma isRealContraction_id {n : ℕ} {W₀ : Fin n → Fin n → ℝ}
    (hW₀ : IsRealWeight W₀) : IsRealContraction W₀ id W₀ :=
  ⟨Function.surjective_id, hW₀, fun B ↦ by rw [pullbackCut_id]⟩

private lemma isRealContraction_contract {n m : ℕ} {W₀ : Fin n → Fin n → ℝ}
    {part : Fin n → Fin (m + 1)} {W : Fin (m + 1) → Fin (m + 1) → ℝ}
    (hC : IsRealContraction W₀ part W) {u v : Fin (m + 1)} (huv : u ≠ v) :
    IsRealContraction W₀ (contractPart part u v huv) (contractMatrixReal W u v) := by
  refine ⟨?_, isRealWeight_contractMatrixReal hC.weight u v, ?_⟩
  · intro i
    obtain ⟨x, hx⟩ := hC.surj (embedCompact v i)
    refine ⟨x, ?_⟩
    apply embedCompact_injective v
    simp [embedCompact_contractPart, hx, embedCompact_ne v i]
  · intro B'
    let B : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun a ↦
        if ha : a = v then compactIdx v u huv ∈ B'
        else compactIdx v a ha ∈ B'
    have hsame : u ∈ B ↔ v ∈ B := by simp [B, huv]
    have hB' : contractCut v B = B' := by
      ext i
      simp [B, contractCut, embedCompact_ne v i]
    rw [← hB', pullbackCut_contractCut part huv hsame, hC.cut_eq B,
      cutWeight_contractCut_real hC.weight huv hsame]

private noncomputable def survWeight {n t : ℕ} :
    ∀ (s : ℕ), (Fin (t + s) → Fin (t + s) → ℝ) → (Fin n → Fin (t + s)) →
      Finset (Fin n) → ℝ
  | 0, _, part, R => by
      classical
      exact if ∃ B : Finset (Fin t), pullbackCut part B = R then 1 else 0
  | s + 1, W, part, R =>
      let total := realTotalDoubled W
      if total = 0 then 0
      else (1 / total) *
        ∑ u : Fin (t + s + 1), ∑ v : Fin (t + s + 1),
          if h : u = v then 0
          else W u v *
            survWeight s (contractMatrixReal W u v) (contractPart part u v h) R

private lemma survWeight_nonneg {n t : ℕ} :
    ∀ (s : ℕ) {W : Fin (t + s) → Fin (t + s) → ℝ} (_hW : IsRealWeight W)
      (part : Fin n → Fin (t + s)) (R : Finset (Fin n)),
      0 ≤ survWeight s W part R
  | 0, _, _, _, _ => by
      classical
      unfold survWeight
      split_ifs <;> norm_num
  | s + 1, W, hW, part, R => by
      unfold survWeight
      dsimp only
      split_ifs with htot
      · exact le_rfl
      · have htot_nonneg : 0 ≤ realTotalDoubled W :=
          Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hW.nonneg u v
        refine mul_nonneg (div_nonneg zero_le_one htot_nonneg) ?_
        refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
        split_ifs with huv
        · exact le_rfl
        · exact mul_nonneg (hW.nonneg u v)
            (survWeight_nonneg s (isRealWeight_contractMatrixReal hW u v) _ R)

private lemma sum_survWeight_le {n t : ℕ} (ht : 2 ≤ t) (C₀ : Finset (Finset (Fin n)))
    (hC₀ : ∀ R ∈ C₀, IsNonTrivialCut R) :
    ∀ (s : ℕ) {W : Fin (t + s) → Fin (t + s) → ℝ} (_hW : IsRealWeight W)
      {part : Fin n → Fin (t + s)} (_hsurj : Function.Surjective part),
      ∑ R ∈ C₀, survWeight s W part R ≤ (2 ^ t - 2 : ℕ)
  | 0, W, _, part, hsurj => by
      classical
      unfold survWeight
      rw [Finset.sum_boole]
      have hsub :
          (C₀.filter fun R ↦ ∃ B : Finset (Fin t), pullbackCut part B = R) ⊆
            (nonTrivialCuts (Fin t)).image (pullbackCut part) := by
        intro R hR
        rcases Finset.mem_filter.mp hR with ⟨hRC₀, B, rfl⟩
        exact Finset.mem_image.mpr
          ⟨B, mem_nonTrivialCuts.mpr (isNonTrivialCut_of_pullbackCut part (hC₀ _ hRC₀)), rfl⟩
      have hcard_le :
          (C₀.filter fun R ↦ ∃ B : Finset (Fin t), pullbackCut part B = R).card ≤ 2 ^ t - 2 := by
        calc
          _ ≤ ((nonTrivialCuts (Fin t)).image (pullbackCut part)).card := Finset.card_le_card hsub
          _ ≤ (nonTrivialCuts (Fin t)).card := Finset.card_image_le
          _ = 2 ^ t - 2 := by
            simpa using card_nonTrivialCuts (V := Fin t) (by simp; omega)
      exact_mod_cast hcard_le
  | s + 1, W, hW, part, hsurj => by
      unfold survWeight
      dsimp only
      split_ifs with htot
      · simp
      · have htot_pos : 0 < realTotalDoubled W := by
          have hge : 0 ≤ realTotalDoubled W :=
            Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hW.nonneg u v
          exact lt_of_le_of_ne hge (Ne.symm htot)
        rw [← Finset.mul_sum]
        have hswap :
            (∑ R ∈ C₀, ∑ u : Fin (t + s + 1), ∑ v : Fin (t + s + 1),
              if h : u = v then 0
              else W u v *
                survWeight s (contractMatrixReal W u v) (contractPart part u v h) R) =
            ∑ u : Fin (t + s + 1), ∑ v : Fin (t + s + 1),
              if h : u = v then 0
              else W u v * ∑ R ∈ C₀,
                survWeight s (contractMatrixReal W u v) (contractPart part u v h) R := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs with huv
          · simp
          · rw [Finset.mul_sum]
        rw [hswap]
        have hbound :
            (∑ u : Fin (t + s + 1), ∑ v : Fin (t + s + 1),
              if h : u = v then 0
              else W u v * ∑ R ∈ C₀,
                survWeight s (contractMatrixReal W u v) (contractPart part u v h) R) ≤
            realTotalDoubled W * ((2 ^ t - 2 : ℕ) : ℝ) := by
          unfold realTotalDoubled
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun u _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun v _ ↦ ?_
          split_ifs with huv
          · subst huv
            simp [hW.diag]
          · have hsurj' : Function.Surjective (contractPart part u v huv) := by
              intro i
              obtain ⟨x, hx⟩ := hsurj (embedCompact v i)
              refine ⟨x, ?_⟩
              apply embedCompact_injective v
              simp [embedCompact_contractPart, hx, embedCompact_ne v i]
            exact mul_le_mul_of_nonneg_left
              (sum_survWeight_le ht C₀ hC₀ s (isRealWeight_contractMatrixReal hW u v) hsurj')
              (hW.nonneg u v)
        calc
          (1 / realTotalDoubled W) * _
              ≤ (1 / realTotalDoubled W) * (realTotalDoubled W * ((2 ^ t - 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
          _ = ((2 ^ t - 2 : ℕ) : ℝ) := by field_simp [htot]

private lemma prod_le_survWeight {n t : ℕ} (ht : 2 ≤ t) {W₀ : Fin n → Fin n → ℝ}
    {lam α : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hαt : 2 * α ≤ t)
    (hmin : ∀ R : Finset (Fin n), IsNonTrivialCut R → lam ≤ cutWeight W₀ R)
    {R : Finset (Fin n)} (hRcut : cutWeight W₀ R ≤ α * lam) :
    ∀ (s : ℕ) {W : Fin (t + s) → Fin (t + s) → ℝ} {part : Fin n → Fin (t + s)}
      (_hC : IsRealContraction W₀ part W)
      {B : Finset (Fin (t + s))} (_hB : pullbackCut part B = R),
      ∏ i ∈ Finset.range s, (1 - 2 * α / (t + i + 1 : ℝ)) ≤ survWeight s W part R
  | 0, W, part, _, B, hB => by
      classical
      unfold survWeight
      simp only [Finset.range_zero, Finset.prod_empty]
      have hex : ∃ B' : Finset (Fin t), pullbackCut part B' = R := ⟨B, hB⟩
      simp [hex]
  | s + 1, W, part, hC, B, hB => by
      have hminW : ∀ D : Finset (Fin (t + s + 1)), IsNonTrivialCut D → lam ≤ cutWeight W D := by
        intro D hD
        rw [← hC.cut_eq D]
        exact hmin _ (isNonTrivialCut_pullbackCut hC.surj hD)
      have htot_ge : ((t + s + 1 : ℕ) : ℝ) * lam ≤ realTotalDoubled W :=
        mul_min_le_realTotalDoubled (by omega) hC.weight hminW
      have htot_pos : 0 < realTotalDoubled W :=
        lt_of_lt_of_le (mul_pos (by positivity) hlam) htot_ge
      have htot_ne : realTotalDoubled W ≠ 0 := htot_pos.ne'
      have hP_nonneg : 0 ≤ ∏ i ∈ Finset.range s, (1 - 2 * α / (t + i + 1 : ℝ)) := by
        refine Finset.prod_nonneg fun i _ ↦ ?_
        have hden : (0 : ℝ) < (t + i + 1 : ℝ) := by positivity
        rw [sub_nonneg, div_le_one hden]
        have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        linarith
      have hinner :
          (∑ u : Fin (t + s + 1), ∑ v : Fin (t + s + 1),
            if (u ∈ B ↔ v ∈ B) then W u v else 0) *
              (∏ i ∈ Finset.range s, (1 - 2 * α / (t + i + 1 : ℝ))) ≤
          ∑ u : Fin (t + s + 1), ∑ v : Fin (t + s + 1),
            if h : u = v then 0
            else W u v *
              survWeight s (contractMatrixReal W u v) (contractPart part u v h) R := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        by_cases huv : u = v
        · subst huv
          simp [hC.weight.diag]
        · simp only [huv, ↓reduceDIte]
          by_cases hsame : (u ∈ B ↔ v ∈ B)
          · simp only [hsame, ↓reduceIte]
            refine mul_le_mul_of_nonneg_left ?_ (hC.weight.nonneg u v)
            have hC' := isRealContraction_contract hC huv
            have hB' : pullbackCut (contractPart part u v huv) (contractCut v B) = R := by
              rw [pullbackCut_contractCut part huv hsame, hB]
            exact prod_le_survWeight ht hlam hα0 hαt hmin hRcut s hC' hB'
          · simp only [hsame, ↓reduceIte, zero_mul]
            exact mul_nonneg (hC.weight.nonneg u v)
              (survWeight_nonneg s (isRealWeight_contractMatrixReal hC.weight u v) _ R)
      have hsame_ge :
          (1 - 2 * α / (t + s + 1 : ℝ)) * realTotalDoubled W ≤
            ∑ u : Fin (t + s + 1), ∑ v : Fin (t + s + 1),
              if (u ∈ B ↔ v ∈ B) then W u v else 0 := by
        have hsame_eq :
            (∑ u : Fin (t + s + 1), ∑ v : Fin (t + s + 1),
              if (u ∈ B ↔ v ∈ B) then W u v else 0) =
            realTotalDoubled W - 2 * cutWeight W B :=
          sum_sameSide_eq_realTotalDoubled_sub (r := t + s + 1) hC.weight B
        rw [hsame_eq]
        have hcutB : cutWeight W B ≤ α * lam := by
          rw [← hC.cut_eq B, hB]
          exact hRcut
        have hden : (0 : ℝ) < (t + s + 1 : ℝ) := by positivity
        have h2 : 2 * cutWeight W B ≤ (2 * α / (t + s + 1 : ℝ)) * realTotalDoubled W := by
          have htot_ge' : (t + s + 1 : ℝ) * lam ≤ realTotalDoubled W := by
            simpa [Nat.cast_add] using htot_ge
          rw [div_mul_eq_mul_div, le_div_iff₀ hden]
          calc
            2 * cutWeight W B * (t + s + 1 : ℝ)
                ≤ 2 * (α * lam) * (t + s + 1 : ℝ) := by
                  have h0 : 0 ≤ (t + s + 1 : ℝ) := hden.le
                  nlinarith
            _ = 2 * α * ((t + s + 1 : ℝ) * lam) := by ring
            _ ≤ 2 * α * realTotalDoubled W := by nlinarith
        linarith
      unfold survWeight
      dsimp only
      simp only [htot_ne, ↓reduceIte]
      rw [Finset.prod_range_succ, mul_comm _ (1 - 2 * α / (t + s + 1 : ℝ))]
      calc
        (1 - 2 * α / (t + s + 1 : ℝ)) * (∏ i ∈ Finset.range s, (1 - 2 * α / (t + i + 1 : ℝ)))
            = (1 / realTotalDoubled W) *
                (((1 - 2 * α / (t + s + 1 : ℝ)) * realTotalDoubled W) *
                  (∏ i ∈ Finset.range s, (1 - 2 * α / (t + i + 1 : ℝ)))) := by
              field_simp [htot_ne]
        _ ≤ (1 / realTotalDoubled W) *
              ((∑ u : Fin (t + s + 1), ∑ v : Fin (t + s + 1),
                if (u ∈ B ↔ v ∈ B) then W u v else 0) *
                (∏ i ∈ Finset.range s, (1 - 2 * α / (t + i + 1 : ℝ)))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsame_ge hP_nonneg)
                (by positivity)
        _ ≤ (1 / realTotalDoubled W) * _ :=
              mul_le_mul_of_nonneg_left hinner (by positivity)

private lemma prod_one_sub_div_eq_inv_choose (m s : ℕ) :
    ∏ i ∈ Finset.range s, (1 - (m : ℝ) / (m + i + 1 : ℝ)) =
      (1 : ℝ) / ((m + s).choose m : ℝ) := by
  induction s with
  | zero =>
    simp
  | succ s ih =>
    rw [Finset.prod_range_succ, ih]
    have hpos1 : (0 : ℝ) < (m + s + 1 : ℝ) := by positivity
    have hchoose : ((m + (s + 1)).choose m : ℝ) * ((s + 1 : ℕ) : ℝ) =
        ((m + s).choose m : ℝ) * ((m + s + 1 : ℕ) : ℝ) := by
      have hnat : (m + s + 1).choose m * (s + 1) = (m + s).choose m * (m + s + 1) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ m + s + 1 by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ m + s by omega)
        have hsub1 : m + s + 1 - m = s + 1 := by omega
        have hsub2 : m + s - m = s := by omega
        rw [hsub1, Nat.factorial_succ] at h1
        rw [hsub2] at h2
        have hfac : (m + s + 1).factorial = (m + s + 1) * (m + s).factorial :=
          Nat.factorial_succ (m + s)
        have hpos_m : 0 < m.factorial := Nat.factorial_pos m
        have hpos_s : 0 < s.factorial := Nat.factorial_pos s
        have hprod :
            ((m + s + 1).choose m * (s + 1)) * (m.factorial * s.factorial) =
              ((m + s).choose m * (m + s + 1)) * (m.factorial * s.factorial) := by
          calc
            ((m + s + 1).choose m * (s + 1)) * (m.factorial * s.factorial)
                = (m + s + 1).choose m * m.factorial * ((s + 1) * s.factorial) := by ring
            _ = (m + s + 1).factorial := h1
            _ = (m + s + 1) * (m + s).factorial := hfac
            _ = (m + s + 1) * ((m + s).choose m * m.factorial * s.factorial) := by rw [← h2]
            _ = ((m + s).choose m * (m + s + 1)) * (m.factorial * s.factorial) := by ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hpos_m hpos_s) hprod
      have hcast : (((m + s + 1).choose m * (s + 1) : ℕ) : ℝ) =
          (((m + s).choose m * (m + s + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Nat.add_assoc, Nat.cast_mul] using hcast
    have hc1 : ((m + s).choose m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show m ≤ m + s by omega)).ne'
    have hc2 : ((m + (s + 1)).choose m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show m ≤ m + (s + 1) by omega)).ne'
    have hsub :
        (1 : ℝ) - (m : ℝ) / (m + s + 1 : ℝ) = ((s + 1 : ℕ) : ℝ) / ((m + s + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hpos1.ne']
      ring
    rw [hsub]
    have hms_ne : ((m + s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hc1, hc2, hms_ne]
    linarith

private lemma two_pow_sub_two_le_factorial (m : ℕ) (hm : 2 ≤ m) :
    2 ^ m - 2 ≤ m.factorial := by
  match m with
  | 2 => norm_num
  | 3 => norm_num
  | k + 4 =>
    have h4 : ∀ j : ℕ, 2 ^ (j + 4) ≤ (j + 4).factorial := by
      intro j
      induction j with
      | zero => norm_num [Nat.factorial]
      | succ j ih =>
        have hstep : 2 ^ (j + 1 + 4) = 2 * 2 ^ (j + 4) := by ring
        rw [hstep, show j + 1 + 4 = (j + 4) + 1 by omega, Nat.factorial_succ]
        calc
          2 * 2 ^ (j + 4) ≤ 2 * (j + 4).factorial := Nat.mul_le_mul_left 2 ih
          _ ≤ (j + 4 + 1) * (j + 4).factorial := Nat.mul_le_mul_right _ (by omega)
    exact (Nat.sub_le _ _).trans (h4 k)

private lemma two_pow_sub_two_mul_choose_le_pow (n m : ℕ) (hm : 2 ≤ m) :
    (2 ^ m - 2) * n.choose m ≤ n ^ m := by
  have h1 : n.choose m * m.factorial ≤ n ^ m := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n m
  calc
    (2 ^ m - 2) * n.choose m = n.choose m * (2 ^ m - 2) := Nat.mul_comm _ _
    _ ≤ n.choose m * m.factorial := Nat.mul_le_mul_left _ (two_pow_sub_two_le_factorial m hm)
    _ ≤ n ^ m := h1

private lemma card_approxMinCuts_halfInt_fin {n m : ℕ} (hm : 2 ≤ m)
    {W₀ : Fin n → Fin n → ℝ} (hW₀ : IsRealWeight W₀) {lam : ℝ} (hlam : 0 < lam)
    (hmin : ∀ R : Finset (Fin n), IsNonTrivialCut R → lam ≤ cutWeight W₀ R)
    (C₀ : Finset (Finset (Fin n)))
    (hC₀ : ∀ R ∈ C₀, IsNonTrivialCut R ∧ cutWeight W₀ R ≤ ((m : ℝ) / 2) * lam) :
    C₀.card ≤ n ^ m := by
  by_cases hn : n ≤ m
  · rcases lt_or_ge n 2 with hn2 | hn2
    · have hC₀_empty : C₀ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro R hR
        have hnt := (isNonTrivialCut_iff_card R).mp (hC₀ R hR).1
        rw [Fintype.card_fin] at hnt
        omega
      rw [hC₀_empty, Finset.card_empty]
      exact Nat.zero_le _
    · have hsub : C₀ ⊆ nonTrivialCuts (Fin n) := fun R hR ↦
        mem_nonTrivialCuts.mpr (hC₀ R hR).1
      calc
        C₀.card ≤ (nonTrivialCuts (Fin n)).card := Finset.card_le_card hsub
        _ = 2 ^ n - 2 := by simpa using card_nonTrivialCuts (V := Fin n) (by simp; omega)
        _ ≤ 2 ^ n := Nat.sub_le _ _
        _ ≤ n ^ n := Nat.pow_le_pow_left hn2 n
        _ ≤ n ^ m := Nat.pow_le_pow_right (by omega) hn
  · push Not at hn
    obtain ⟨s, rfl⟩ : ∃ s, n = m + s := ⟨n - m, by omega⟩
    have hupper := sum_survWeight_le hm C₀ (fun R hR ↦ (hC₀ R hR).1)
      s hW₀ Function.surjective_id
    have hlower :
        (C₀.card : ℝ) * ((1 : ℝ) / ((m + s).choose m : ℝ)) ≤
          ∑ R ∈ C₀, survWeight (t := m) s W₀ id R := by
      have hterm : ∀ R ∈ C₀,
          (1 : ℝ) / ((m + s).choose m : ℝ) ≤ survWeight (t := m) s W₀ id R := by
        intro R hR
        have hcut : cutWeight W₀ R ≤ ((m : ℝ) / 2) * lam := (hC₀ R hR).2
        have h1 := prod_le_survWeight (t := m) hm hlam (by positivity)
          (show 2 * ((m : ℝ) / 2) ≤ (m : ℝ) by ring_nf; exact le_rfl)
          hmin hcut s (isRealContraction_id hW₀) (B := R) (pullbackCut_id R)
        have h2 : (∏ i ∈ Finset.range s, (1 - 2 * ((m : ℝ) / 2) / (m + i + 1 : ℝ))) =
            (1 : ℝ) / ((m + s).choose m : ℝ) := by
          have : ∀ i, 2 * ((m : ℝ) / 2) / (m + i + 1 : ℝ) = (m : ℝ) / (m + i + 1 : ℝ) := by
            intro i; ring
          simp only [this]
          exact prod_one_sub_div_eq_inv_choose m s
        linarith
      calc
        (C₀.card : ℝ) * ((1 : ℝ) / ((m + s).choose m : ℝ))
            = ∑ _R ∈ C₀, (1 : ℝ) / ((m + s).choose m : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ R ∈ C₀, survWeight (t := m) s W₀ id R := Finset.sum_le_sum hterm
    have hchoose_pos : (0 : ℝ) < ((m + s).choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (show m ≤ m + s by omega)
    have hle_real : (C₀.card : ℝ) ≤ ((2 ^ m - 2 : ℕ) : ℝ) * ((m + s).choose m : ℝ) := by
      have hcomb := hlower.trans hupper
      rw [mul_one_div, div_le_iff₀ hchoose_pos] at hcomb
      exact hcomb
    have hle_nat : C₀.card ≤ (2 ^ m - 2) * (m + s).choose m := by exact_mod_cast hle_real
    exact hle_nat.trans (two_pow_sub_two_mul_choose_le_pow (m + s) m hm)

private lemma neg_add_two_sq_le_log_one_sub {x : ℝ} (hx1 : x ≤ 1 / 2) :
    -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  have h1 : 1 - 1 / (1 - x) ≤ Real.log (1 - x) := by
    have := Real.one_sub_inv_le_log_of_pos h1x
    simpa [one_div] using this
  have h2 : -x - 2 * x ^ 2 ≤ 1 - 1 / (1 - x) := by
    have h3 : (1 : ℝ) / (1 - x) ≤ 1 + x + 2 * x ^ 2 := by
      rw [div_le_iff₀ h1x]
      have hsq : 0 ≤ x ^ 2 * (1 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
      nlinarith
    linarith
  exact h2.trans h1

private lemma sum_range_sub_real (f : ℕ → ℝ) (s : ℕ) :
    ∑ i ∈ Finset.range s, (f (i + 1) - f i) = f s - f 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma log_prod_one_sub_ge (α : ℝ) (hα : 1 ≤ α) (t s : ℕ)
    (ht : 8 * α ≤ t) (ht2 : 2 ≤ t) :
    Real.exp (-α) * ((t + s : ℕ) : ℝ) ^ (-(2 * α)) ≤
      ∏ i ∈ Finset.range s, (1 - 2 * α / (t + i + 1 : ℝ)) := by
  have hpos_fac : ∀ i ∈ Finset.range s, 0 < 1 - 2 * α / (t + i + 1 : ℝ) := by
    intro i _
    have hden : (0 : ℝ) < (t + i + 1 : ℝ) := by positivity
    have hle : 2 * α / (t + i + 1 : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    linarith
  have hsum_log :
      ∑ i ∈ Finset.range s, Real.log (1 - 2 * α / (t + i + 1 : ℝ)) ≥
        -α - 2 * α * Real.log (t + s : ℕ) := by
    have hstep : ∀ i ∈ Finset.range s,
        -(2 * α / (t + i + 1 : ℝ)) - 2 * (2 * α / (t + i + 1 : ℝ)) ^ 2 ≤
          Real.log (1 - 2 * α / (t + i + 1 : ℝ)) := by
      intro i _
      have hden : (0 : ℝ) < (t + i + 1 : ℝ) := by positivity
      refine neg_add_two_sq_le_log_one_sub ?_
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have hharm : ∑ i ∈ Finset.range s, (1 : ℝ) / (t + i + 1 : ℝ) ≤ Real.log (t + s : ℕ) := by
      have hterm : ∀ i ∈ Finset.range s,
          (1 : ℝ) / (t + i + 1 : ℝ) ≤
            Real.log ((t + i + 1 : ℕ) : ℝ) - Real.log ((t + i : ℕ) : ℝ) := by
        intro i _
        have hposA : (0 : ℝ) < ((t + i : ℕ) : ℝ) := by
          have : 0 < t + i := by omega
          exact_mod_cast this
        have hposB : (0 : ℝ) < ((t + i + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hposB.ne' hposA.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hposB hposA)
        have hinv : 1 - (((t + i + 1 : ℕ) : ℝ) / ((t + i : ℕ) : ℝ))⁻¹ =
            1 / (t + i + 1 : ℝ) := by
          push_cast
          field_simp [hposA.ne', hposB.ne']
          ring
        linarith
      have htele :
          ∑ i ∈ Finset.range s,
            (Real.log ((t + i + 1 : ℕ) : ℝ) - Real.log ((t + i : ℕ) : ℝ)) =
            Real.log ((t + s : ℕ) : ℝ) - Real.log (t : ℝ) := by
        simpa [Nat.add_assoc] using sum_range_sub_real (fun i ↦ Real.log ((t + i : ℕ) : ℝ)) s
      have hlogt : 0 ≤ Real.log (t : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
      calc
        ∑ i ∈ Finset.range s, (1 : ℝ) / (t + i + 1 : ℝ)
            ≤ ∑ i ∈ Finset.range s,
                (Real.log ((t + i + 1 : ℕ) : ℝ) - Real.log ((t + i : ℕ) : ℝ)) :=
              Finset.sum_le_sum hterm
        _ = Real.log ((t + s : ℕ) : ℝ) - Real.log (t : ℝ) := htele
        _ ≤ Real.log ((t + s : ℕ) : ℝ) := by linarith
    have hsq : ∑ i ∈ Finset.range s, (1 : ℝ) / (t + i + 1 : ℝ) ^ 2 ≤ 1 / (t : ℝ) := by
      have hterm : ∀ i ∈ Finset.range s,
          (1 : ℝ) / (t + i + 1 : ℝ) ^ 2 ≤
            1 / ((t + i : ℕ) : ℝ) - 1 / ((t + i + 1 : ℕ) : ℝ) := by
        intro i _
        have hposA : (0 : ℝ) < ((t + i : ℕ) : ℝ) := by
          have : 0 < t + i := by omega
          exact_mod_cast this
        have hposB : (0 : ℝ) < ((t + i + 1 : ℕ) : ℝ) := by positivity
        have hdiff : 1 / ((t + i : ℕ) : ℝ) - 1 / ((t + i + 1 : ℕ) : ℝ) =
            1 / (((t + i : ℕ) : ℝ) * ((t + i + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hposA.ne', hposB.ne']
          ring
        rw [hdiff]
        have hmul : ((t + i : ℕ) : ℝ) * ((t + i + 1 : ℕ) : ℝ) ≤ (t + i + 1 : ℝ) ^ 2 := by
          push_cast
          nlinarith
        exact one_div_le_one_div_of_le (mul_pos hposA hposB) hmul
      have htele :
          ∑ i ∈ Finset.range s,
            (1 / ((t + i : ℕ) : ℝ) - 1 / ((t + i + 1 : ℕ) : ℝ)) =
            1 / (t : ℝ) - 1 / ((t + s : ℕ) : ℝ) := by
        have hneg := sum_range_sub_real (fun i ↦ -(1 / ((t + i : ℕ) : ℝ))) s
        have hcongr :
            ∑ i ∈ Finset.range s, (1 / ((t + i : ℕ) : ℝ) - 1 / ((t + i + 1 : ℕ) : ℝ)) =
              ∑ i ∈ Finset.range s,
                (-(1 / ((t + (i + 1) : ℕ) : ℝ)) - -(1 / ((t + i : ℕ) : ℝ))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Nat.add_assoc]
          ring
        rw [hcongr, hneg]
        simp [sub_eq_add_neg, add_comm]
      calc
        ∑ i ∈ Finset.range s, (1 : ℝ) / (t + i + 1 : ℝ) ^ 2
            ≤ ∑ i ∈ Finset.range s,
                (1 / ((t + i : ℕ) : ℝ) - 1 / ((t + i + 1 : ℕ) : ℝ)) :=
              Finset.sum_le_sum hterm
        _ = 1 / (t : ℝ) - 1 / ((t + s : ℕ) : ℝ) := htele
        _ ≤ 1 / (t : ℝ) := by
              have : (0 : ℝ) ≤ 1 / ((t + s : ℕ) : ℝ) := by positivity
              linarith
    have hbound1 :
        ∑ i ∈ Finset.range s,
          (-(2 * α / (t + i + 1 : ℝ)) - 2 * (2 * α / (t + i + 1 : ℝ)) ^ 2) =
        -(2 * α) * (∑ i ∈ Finset.range s, (1 : ℝ) / (t + i + 1 : ℝ)) -
          (8 * α ^ 2) * (∑ i ∈ Finset.range s, (1 : ℝ) / (t + i + 1 : ℝ) ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [div_pow]
        ring
    have h8a : (8 * α ^ 2) * (1 / (t : ℝ)) ≤ α := by
      have htpos : (0 : ℝ) < (t : ℝ) := by positivity
      rw [mul_one_div, div_le_iff₀ htpos]
      nlinarith
    calc
      -α - 2 * α * Real.log (t + s : ℕ)
          ≤ -(2 * α) * (∑ i ∈ Finset.range s, (1 : ℝ) / (t + i + 1 : ℝ)) -
              (8 * α ^ 2) * (∑ i ∈ Finset.range s, (1 : ℝ) / (t + i + 1 : ℝ) ^ 2) := by
            have h1 : 2 * α * (∑ i ∈ Finset.range s, (1 : ℝ) / (t + i + 1 : ℝ)) ≤
                2 * α * Real.log (t + s : ℕ) :=
              mul_le_mul_of_nonneg_left hharm (by linarith)
            have h2 : (8 * α ^ 2) * (∑ i ∈ Finset.range s, (1 : ℝ) / (t + i + 1 : ℝ) ^ 2) ≤
                (8 * α ^ 2) * (1 / (t : ℝ)) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
            linarith
      _ = ∑ i ∈ Finset.range s,
            (-(2 * α / (t + i + 1 : ℝ)) - 2 * (2 * α / (t + i + 1 : ℝ)) ^ 2) := hbound1.symm
      _ ≤ ∑ i ∈ Finset.range s, Real.log (1 - 2 * α / (t + i + 1 : ℝ)) :=
            Finset.sum_le_sum hstep
  have hprod_eq :
      ∏ i ∈ Finset.range s, (1 - 2 * α / (t + i + 1 : ℝ)) =
        Real.exp (∑ i ∈ Finset.range s, Real.log (1 - 2 * α / (t + i + 1 : ℝ))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i hi ↦ (Real.exp_log (hpos_fac i hi)).symm
  have hts_pos : (0 : ℝ) < ((t + s : ℕ) : ℝ) := by positivity
  rw [hprod_eq, Real.rpow_def_of_pos hts_pos, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  linarith

/-- **Karger's approximate min-cut counting bound for half-integer `α = m / 2`**
(`thm:kargercuts`, `main.tex`, L204-210): for every integer `m ≥ 2` and positive global min-cut
lower bound `λ > 0`, the number of nontrivial cuts of weight at most `(m / 2) · λ` is at most
`|V|^m` (with explicit constant `1`). -/
theorem card_approxMinCuts_halfInt_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) {lam : ℝ} (hlam : 0 < lam)
    (hmin : ∀ R : Finset V, IsNonTrivialCut R → lam ≤ edgeWeight w (cutEdges G.edgeFinset R))
    {m : ℕ} (hm : 2 ≤ m) :
    (approxMinCuts G w (((m : ℝ) / 2) * lam)).card ≤ (Fintype.card V) ^ m := by
  classical
  set e := Fintype.equivFin V
  let W₀ : Fin (Fintype.card V) → Fin (Fintype.card V) → ℝ :=
    fun i j ↦ pairWeight G w (e.symm i) (e.symm j)
  have hW₀ : IsRealWeight W₀ :=
    ⟨fun i ↦ pairWeight_diag G w _, fun i j ↦ pairWeight_symm G w _ _,
      fun i j ↦ pairWeight_nonneg hw _ _⟩
  have hcut_map : ∀ R : Finset V,
      cutWeight W₀ (R.map e.toEmbedding) = edgeWeight w (cutEdges G.edgeFinset R) := by
    intro R
    rw [← cutWeight_pairWeight_eq_edgeWeight G w R]
    unfold cutWeight W₀
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcomp : Finset.univ \ R.map e.toEmbedding = (Finset.univ \ R).map e.toEmbedding := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, Equiv.coe_toEmbedding, true_and]
      constructor
      · intro hj
        exact ⟨e.symm j, fun hmem ↦ hj ⟨e.symm j, hmem, e.apply_symm_apply j⟩,
          e.apply_symm_apply j⟩
      · rintro ⟨v, hv, rfl⟩ ⟨v', hv', heq⟩
        exact hv (e.injective heq ▸ hv')
    rw [hcomp, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ ↦ by simp
  have hnt_map : ∀ R : Finset V, IsNonTrivialCut (R.map e.toEmbedding) ↔ IsNonTrivialCut R := by
    intro R
    rw [isNonTrivialCut_iff_card, isNonTrivialCut_iff_card, Finset.card_map, Fintype.card_fin]
  have hminW : ∀ B : Finset (Fin (Fintype.card V)), IsNonTrivialCut B → lam ≤ cutWeight W₀ B := by
    intro B hB
    let R := B.map e.symm.toEmbedding
    have hRB : R.map e.toEmbedding = B := by ext i; simp [R]
    rw [← hRB, hcut_map R]
    exact hmin R ((hnt_map R).mp (hRB.symm ▸ hB))
  let embSet : Finset V ↪ Finset (Fin (Fintype.card V)) :=
    ⟨fun R ↦ R.map e.toEmbedding, fun R₁ R₂ heq ↦ by
      ext v
      have := congrArg (fun S ↦ e v ∈ S) heq
      simpa using this⟩
  let C₀ : Finset (Finset (Fin (Fintype.card V))) :=
    (approxMinCuts G w (((m : ℝ) / 2) * lam)).map embSet
  have hcard_eq : (approxMinCuts G w (((m : ℝ) / 2) * lam)).card = C₀.card :=
    (Finset.card_map embSet).symm
  rw [hcard_eq]
  refine card_approxMinCuts_halfInt_fin hm hW₀ hlam hminW C₀ ?_
  intro B hB
  rcases Finset.mem_map.mp hB with ⟨R, hR, rfl⟩
  rcases mem_approxMinCuts.mp hR with ⟨hnt, hle⟩
  change IsNonTrivialCut (R.map e.toEmbedding) ∧ cutWeight W₀ (R.map e.toEmbedding) ≤ _
  rw [hnt_map R, hcut_map R]
  exact ⟨hnt, hle⟩

/-- **Theorem 2.2 (Karger's approximate min-cut counting bound)** (`thm:kargercuts`,
`main.tex`, L204-210): for any real `α ≥ 1` and positive global min-cut `λ > 0`, the number of
nontrivial cuts of weight at most `α · λ` is at most `C(α) · |V|^{2α}` where
`C(α) = 2^{max(2, ⌈8α⌉)} · exp(α)`. -/
theorem card_approxMinCuts_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) {lam α : ℝ}
    (hlam : 0 < lam) (hα : 1 ≤ α)
    (hmin : ∀ R : Finset V, IsNonTrivialCut R → lam ≤ edgeWeight w (cutEdges G.edgeFinset R)) :
    ((approxMinCuts G w (α * lam)).card : ℝ) ≤
      (2 ^ (max 2 ⌈8 * α⌉₊) * Real.exp α) * (Fintype.card V : ℝ) ^ (2 * α) := by
  classical
  set n := Fintype.card V
  set t := max 2 ⌈8 * α⌉₊
  have ht2 : 2 ≤ t := le_max_left _ _
  have ht8 : 8 * α ≤ (t : ℝ) :=
    (Nat.le_ceil (8 * α)).trans (by exact_mod_cast le_max_right 2 ⌈8 * α⌉₊)
  have h2αt : 2 * α ≤ (t : ℝ) := by linarith
  by_cases hn : n ≤ t
  · rcases lt_or_ge n 2 with hn2 | hn2
    · have hzero : (approxMinCuts G w (α * lam)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro R hR
        have hnt := (isNonTrivialCut_iff_card R).mp (mem_approxMinCuts.mp hR).1
        omega
      rw [hzero, Nat.cast_zero]
      positivity
    · have hsub : approxMinCuts G w (α * lam) ⊆ nonTrivialCuts V :=
        fun R hR ↦ mem_nonTrivialCuts.mpr (mem_approxMinCuts.mp hR).1
      have hcard_le : ((approxMinCuts G w (α * lam)).card : ℝ) ≤ (2 ^ t : ℝ) := by
        have hnat : (approxMinCuts G w (α * lam)).card ≤ 2 ^ t := by
          calc
            _ ≤ (nonTrivialCuts V).card := Finset.card_le_card hsub
            _ = 2 ^ n - 2 := card_nonTrivialCuts (by omega)
            _ ≤ 2 ^ n := Nat.sub_le _ _
            _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hn
        exact_mod_cast hnat
      have hexp : 1 ≤ Real.exp α := Real.one_le_exp (by linarith)
      have hpow : (1 : ℝ) ≤ (n : ℝ) ^ (2 * α) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
      calc
        _ ≤ (2 ^ t : ℝ) := hcard_le
        _ = (2 ^ t : ℝ) * 1 * 1 := by ring
        _ ≤ (2 ^ t : ℝ) * Real.exp α * (n : ℝ) ^ (2 * α) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hpow zero_le_one
            (by positivity)
  · push Not at hn
    set e := Fintype.equivFin V
    let W₀ : Fin n → Fin n → ℝ := fun i j ↦ pairWeight G w (e.symm i) (e.symm j)
    have hW₀ : IsRealWeight W₀ :=
      ⟨fun i ↦ pairWeight_diag G w _, fun i j ↦ pairWeight_symm G w _ _,
        fun i j ↦ pairWeight_nonneg hw _ _⟩
    have hcut_map : ∀ R : Finset V,
        cutWeight W₀ (R.map e.toEmbedding) = edgeWeight w (cutEdges G.edgeFinset R) := by
      intro R
      rw [← cutWeight_pairWeight_eq_edgeWeight G w R]
      unfold cutWeight W₀
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hcomp : Finset.univ \ R.map e.toEmbedding = (Finset.univ \ R).map e.toEmbedding := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, Equiv.coe_toEmbedding,
          true_and]
        constructor
        · intro hj
          exact ⟨e.symm j, fun hmem ↦ hj ⟨e.symm j, hmem, e.apply_symm_apply j⟩,
            e.apply_symm_apply j⟩
        · rintro ⟨v, hv, rfl⟩ ⟨v', hv', heq⟩
          exact hv (e.injective heq ▸ hv')
      rw [hcomp, Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ ↦ by simp
    have hnt_map : ∀ R : Finset V, IsNonTrivialCut (R.map e.toEmbedding) ↔ IsNonTrivialCut R := by
      intro R
      rw [isNonTrivialCut_iff_card, isNonTrivialCut_iff_card, Finset.card_map, Fintype.card_fin]
    have hminW : ∀ B : Finset (Fin n), IsNonTrivialCut B → lam ≤ cutWeight W₀ B := by
      intro B hB
      let R := B.map e.symm.toEmbedding
      have hRB : R.map e.toEmbedding = B := by ext i; simp [R]
      rw [← hRB, hcut_map R]
      exact hmin R ((hnt_map R).mp (hRB.symm ▸ hB))
    set s := n - t
    have hts : t + s = n := by omega
    let W₁ : Fin (t + s) → Fin (t + s) → ℝ := fun i j ↦ W₀ (i.cast hts) (j.cast hts)
    let emb1 : V ↪ Fin (t + s) :=
      e.toEmbedding.trans (Fin.castOrderIso hts.symm).toEquiv.toEmbedding
    let embSet : Finset V ↪ Finset (Fin (t + s)) :=
      ⟨fun R ↦ R.map emb1, fun R₁ R₂ heq ↦ by
        ext v
        have := congrArg (fun S ↦ emb1 v ∈ S) heq
        simpa using this⟩
    let C₁ : Finset (Finset (Fin (t + s))) := (approxMinCuts G w (α * lam)).map embSet
    have hW₁ : IsRealWeight W₁ :=
      ⟨fun i ↦ hW₀.diag _, fun i j ↦ hW₀.symm _ _, fun i j ↦ hW₀.nonneg _ _⟩
    have hcut_cast : ∀ B : Finset (Fin (t + s)),
        cutWeight W₁ B = cutWeight W₀ (B.map (Fin.castOrderIso hts).toEquiv.toEmbedding) := by
      intro B
      unfold cutWeight W₁
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hcomp : Finset.univ \ B.map (Fin.castOrderIso hts).toEquiv.toEmbedding =
          (Finset.univ \ B).map (Fin.castOrderIso hts).toEquiv.toEmbedding := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, true_and]
        constructor
        · intro hj
          refine ⟨j.cast hts.symm, fun hmem ↦ hj ⟨j.cast hts.symm, hmem, by simp⟩, by simp⟩
        · rintro ⟨v, hv, rfl⟩ ⟨v', hv', heq⟩
          have : v' = v := by
            apply Fin.ext
            simpa using congrArg Fin.val heq
          exact hv (this ▸ hv')
      rw [hcomp, Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ ↦ by simp
    have hminW₁ : ∀ B : Finset (Fin (t + s)), IsNonTrivialCut B → lam ≤ cutWeight W₁ B := by
      intro B hB
      rw [hcut_cast B]
      refine hminW _ ?_
      rw [isNonTrivialCut_iff_card, Finset.card_map, Fintype.card_fin]
      rw [isNonTrivialCut_iff_card, Fintype.card_fin] at hB
      omega
    have hC₁_nt : ∀ B ∈ C₁, IsNonTrivialCut B := by
      intro B hB
      rcases Finset.mem_map.mp hB with ⟨R, hR, rfl⟩
      have hnt := (isNonTrivialCut_iff_card R).mp (mem_approxMinCuts.mp hR).1
      change IsNonTrivialCut (R.map emb1)
      rw [isNonTrivialCut_iff_card, Finset.card_map, Fintype.card_fin]
      omega
    have hC₁_cut : ∀ B ∈ C₁, cutWeight W₁ B ≤ α * lam := by
      intro B hB
      rcases Finset.mem_map.mp hB with ⟨R, hR, rfl⟩
      change cutWeight W₁ (R.map emb1) ≤ α * lam
      rw [hcut_cast]
      have hmap_eq : (R.map emb1).map (Fin.castOrderIso hts).toEquiv.toEmbedding =
          R.map e.toEmbedding := by
        ext x
        simp only [Finset.mem_map]
        constructor
        · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨v, hv, by simp [emb1]⟩
        · rintro ⟨v, hv, rfl⟩
          exact ⟨emb1 v, ⟨v, hv, rfl⟩, by simp [emb1]⟩
      rw [hmap_eq, hcut_map R]
      exact (mem_approxMinCuts.mp hR).2
    have hupper := sum_survWeight_le ht2 C₁ hC₁_nt s hW₁ Function.surjective_id
    have hprod_ge := log_prod_one_sub_ge α hα t s ht8 ht2
    have hlower :
        (C₁.card : ℝ) * (Real.exp (-α) * ((t + s : ℕ) : ℝ) ^ (-(2 * α))) ≤
          ∑ B ∈ C₁, survWeight (t := t) s W₁ id B := by
      calc
        _ = ∑ _B ∈ C₁, Real.exp (-α) * ((t + s : ℕ) : ℝ) ^ (-(2 * α)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ B ∈ C₁, survWeight (t := t) s W₁ id B :=
            Finset.sum_le_sum fun B hB ↦ hprod_ge.trans
              (prod_le_survWeight (t := t) ht2 hlam (by linarith) h2αt hminW₁
                (hC₁_cut B hB) s (isRealContraction_id hW₁) (pullbackCut_id B))
    have hC₁_card : C₁.card = (approxMinCuts G w (α * lam)).card := Finset.card_map embSet
    rw [← hC₁_card]
    have hts_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hcomb : (C₁.card : ℝ) * (Real.exp (-α) * (n : ℝ) ^ (-(2 * α))) ≤ (2 ^ t : ℝ) := by
      rw [← hts]
      have h2t : ((2 ^ t - 2 : ℕ) : ℝ) ≤ (2 ^ t : ℝ) := by exact_mod_cast Nat.sub_le (2 ^ t) 2
      exact (hlower.trans hupper).trans h2t
    have hmul_pos : 0 < Real.exp α * (n : ℝ) ^ (2 * α) :=
      mul_pos (Real.exp_pos α) (Real.rpow_pos_of_pos hts_pos _)
    have hcancel : (Real.exp (-α) * (n : ℝ) ^ (-(2 * α))) *
        (Real.exp α * (n : ℝ) ^ (2 * α)) = 1 := by
      calc
        _ = (Real.exp (-α) * Real.exp α) * ((n : ℝ) ^ (-(2 * α)) * (n : ℝ) ^ (2 * α)) := by ring
        _ = Real.exp (-α + α) * (n : ℝ) ^ (-(2 * α) + 2 * α) := by
            rw [← Real.exp_add, ← Real.rpow_add hts_pos]
        _ = 1 := by simp
    have hfinal := mul_le_mul_of_nonneg_right hcomb hmul_pos.le
    rw [mul_assoc, hcancel, mul_one] at hfinal
    linarith

end KargerCounting

end Papers.arxiv_2608_28313
