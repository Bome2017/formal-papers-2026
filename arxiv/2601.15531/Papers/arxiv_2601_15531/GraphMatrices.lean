module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Minh N. Dao, Matthew K. Tam,
   "Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point
   Iterations", arXiv:2601.15531v2, https://arxiv.org/abs/2601.15531. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2601_15531.DistributedConvergence

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Ordered Digraphs, Incidence Matrices, Onto Laplacian Decompositions, and Standing Assumptions

Formalization of the graph-theoretic setup in Section 5.1 and Lemma 5.2
(`\label{l:construction}`, `final-arxiv.tex`) of Atenas, Dao, and Tam (`arXiv:2601.15531v2`,
*Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point
Iterations*):

1. **Ordered digraphs and degrees**: topologically ordered digraphs (`IsOrderedDigraph`,
   `\eqref{e:diG-a1}`), total vertex degrees (`digraphDegree`), half-degrees (`digraphHalfDegree`),
   and positivity of degrees under connectivity.
2. **Incidence, Laplacian, and onto decompositions**: `digraphIncMatrix`, kernel of transpose
   $\ker(\mathrm{Inc}(G')^\top) = \mathbb{R}\mathbf{1}$ (`ker_transpose_digraphIncMatrix_eq_span`),
   exact Laplacian identity $\mathrm{Inc}(G')\mathrm{Inc}(G')^\top = \mathrm{Lap}(G')$
   (`digraphIncMatrix_mul_transpose`), arbitrary onto Laplacian decompositions (`IsOntoLapDecomp`),
   general kernel characterization (`ker_transpose_eq_span_of_mul_transpose_eq_lapMatrix`),
   spectral existence (`exists_isOntoLapDecomp`), and spanning-tree incidence specialization
   (`digraphIncMatrix_isOntoLapDecomp`).
3. **Verification of Assumption `\label{a:stand}`**: incoming-adjacency matrix `digraphInAdjMatrix`,
   triangular selection matrices `graphMatrixP` and `graphMatrixR`, and full verification of
   `IsDistFBStand` for arbitrary connected spanning subgraphs `G' ≤ G` and arbitrary Laplacian
   decompositions (`graphFB_isDistFBStand_of_mul_transpose_eq_lapMatrix`,
   `graphFB_isDistFBStand_of_ontoDecomp`, and `graphFB_isDistFBStand`).

## Main declarations

- `IsOrderedDigraph`, `isOrderedDigraph_def`, `isOrderedDigraph_iff`
- `digraphDegree`, `digraphHalfDegree`, `digraphDegree_pos_of_connected`,
  `digraphHalfDegree_pos_of_connected`
- `digraphIncMatrix`, `ker_transpose_digraphIncMatrix_eq_span`, `digraphIncMatrix_mul_transpose`
- `IsOntoLapDecomp`, `isOntoLapDecomp_iff`,
  `ker_transpose_eq_span_of_mul_transpose_eq_lapMatrix`, `exists_isOntoLapDecomp`,
  `digraphIncMatrix_isOntoLapDecomp`
- `digraphInAdjMatrix`, `graphMatrixP`, `graphMatrixR`,
  `graphFB_isDistFBStand_of_mul_transpose_eq_lapMatrix`, `graphFB_isDistFBStand_of_ontoDecomp`,
  `graphFB_isDistFBStand`

## Source correspondence

- Section 5.1: `\eqref{e:diG-a1}` (`IsOrderedDigraph`),
  `\label{assump:1}` (`Connected`), incidence/Laplacian matrices (`digraphIncMatrix`,
  `digraphIncMatrix_mul_transpose`), onto Laplacian decompositions (`IsOntoLapDecomp`,
  `exists_isOntoLapDecomp`, `digraphIncMatrix_isOntoLapDecomp`), and Lemma 5.2
  (`\label{l:construction}`, `\eqref{e:graph-FB-operator}`–`\eqref{e:graph-resolvents}`,
  `graphFB_isDistFBStand_of_mul_transpose_eq_lapMatrix`, `graphFB_isDistFBStand_of_ontoDecomp`,
  `graphFB_isDistFBStand`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2601_15531

section OrderedDigraphs

/-- Topologically ordered digraph predicate (`\eqref{e:diG-a1}`): every arc $i \twoheadrightarrow j$
satisfies $i < j$. -/
@[expose] def IsOrderedDigraph {n : ℕ} (G : Digraph (Fin n)) : Prop :=
  ∀ i j : Fin n, G.Adj i j → i < j

/-- Definitional unfolding of `IsOrderedDigraph`. -/
theorem isOrderedDigraph_def {n : ℕ} (G : Digraph (Fin n)) :
    IsOrderedDigraph G = ∀ i j : Fin n, G.Adj i j → i < j :=
  rfl

/-- Characterization of `IsOrderedDigraph`. -/
theorem isOrderedDigraph_iff {n : ℕ} {G : Digraph (Fin n)} :
    IsOrderedDigraph G ↔ ∀ i j : Fin n, G.Adj i j → i < j :=
  Iff.rfl

theorem IsOrderedDigraph.lt {n : ℕ} {G : Digraph (Fin n)} (hG : IsOrderedDigraph G)
    {i j : Fin n} (hij : G.Adj i j) : i < j :=
  hG i j hij

theorem IsOrderedDigraph.isOriented {n : ℕ} {G : Digraph (Fin n)} (hG : IsOrderedDigraph G) :
    G.IsOriented :=
  fun _ _ hij hji ↦ lt_asymm (hG.lt hij) (hG.lt hji)

theorem IsOrderedDigraph.isLoopless {n : ℕ} {G : Digraph (Fin n)} (hG : IsOrderedDigraph G) :
    G.IsLoopless :=
  hG.isOriented.isLoopless

theorem IsOrderedDigraph.mono {n : ℕ} {G' G : Digraph (Fin n)} (hle : G' ≤ G)
    (hG : IsOrderedDigraph G) : IsOrderedDigraph G' :=
  fun _ _ hij ↦ hG.lt (hle hij)

theorem IsOrderedDigraph.lt_pred_of_adj {n : ℕ} {G : Digraph (Fin n)} (hG : IsOrderedDigraph G)
    {h : Fin n → Fin n} (hh : ∀ i : Fin n, 0 < (i : ℕ) → G.Adj (h i) i) :
    ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ) :=
  fun i hi ↦ Fin.lt_def.mp (hG.lt (hh i hi))

theorem IsOrderedDigraph.inDegree_zero {n : ℕ} [NeZero n] {G : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) : G.inDegree (0 : Fin n) = 0 := by
  rw [Digraph.inDegree_eq_zero_iff]
  intro u hu
  exact Nat.not_lt_zero (u : ℕ) (Fin.lt_def.mp (hG.lt hu))

/-- Total vertex degree $\kappa_i = \kappa_i^- + \kappa_i^+$ in `G` viewed as a real number. -/
@[expose] noncomputable def digraphDegree {n : ℕ} (G : Digraph (Fin n)) (i : Fin n) : ℝ :=
  (G.outDegree i + G.inDegree i : ℝ)

/-- Definitional unfolding of `digraphDegree`. -/
theorem digraphDegree_def {n : ℕ} (G : Digraph (Fin n)) (i : Fin n) :
    digraphDegree G i = (G.outDegree i + G.inDegree i : ℝ) :=
  rfl

/-- Half-degree vector $d_i = \kappa_i / 2$ for graph-based forward-backward splitting. -/
@[expose] noncomputable def digraphHalfDegree {n : ℕ} (G : Digraph (Fin n)) (i : Fin n) : ℝ :=
  digraphDegree G i / 2

/-- Definitional unfolding of `digraphHalfDegree`. -/
theorem digraphHalfDegree_def {n : ℕ} (G : Digraph (Fin n)) (i : Fin n) :
    digraphHalfDegree G i = digraphDegree G i / 2 :=
  rfl

theorem abs_digraphDegree_sub_two_inDegree_le {n : ℕ} (G : Digraph (Fin n)) (i : Fin n) :
    |digraphDegree G i - 2 * (G.inDegree i : ℝ)| ≤ digraphDegree G i := by
  rw [digraphDegree_def]
  have ho : (0 : ℝ) ≤ G.outDegree i := Nat.cast_nonneg _
  have hi : (0 : ℝ) ≤ G.inDegree i := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

theorem sum_digraphDegree_sub_two_inDegree {n : ℕ} (G : Digraph (Fin n)) :
    ∑ i : Fin n, (digraphDegree G i - 2 * (G.inDegree i : ℝ)) = 0 := by
  simp_rw [digraphDegree_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdeg : ∑ i : Fin n, (G.outDegree i : ℝ) = ∑ i : Fin n, (G.inDegree i : ℝ) := by
    exact_mod_cast Digraph.sum_outDegree_eq_sum_inDegree G
  linarith

theorem digraphDegree_pos_of_connected {n : ℕ} (hn : 2 ≤ n) {G : Digraph (Fin n)}
    (hconn : G.toSimpleGraphInclusive.Connected) (i : Fin n) : 0 < digraphDegree G i := by
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases hi : (i : ℕ) = 0
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
      have hv : (1 : ℕ) = (i : ℕ) := congrArg Fin.val h
      omega
    · exact ⟨⟨0, by omega⟩, fun h ↦ hi (congrArg Fin.val h).symm⟩
  obtain ⟨w⟩ := hconn.preconnected i j
  cases w with
  | nil => exact absurd rfl hj
  | @cons _ w' _ hadj _ =>
    have hstep : G.Adj i w' ∨ G.Adj w' i := hadj.2
    have hpos : 0 < G.outDegree i + G.inDegree i := by
      rcases hstep with h1 | h2
      · exact Nat.add_pos_left (Digraph.outDegree_pos_iff.mpr ⟨w', h1⟩) _
      · exact Nat.add_pos_right _ (Digraph.inDegree_pos_iff.mpr ⟨w', h2⟩)
    rw [digraphDegree_def]
    exact_mod_cast hpos

theorem digraphHalfDegree_pos_of_connected {n : ℕ} (hn : 2 ≤ n) {G : Digraph (Fin n)}
    (hconn : G.toSimpleGraphInclusive.Connected) (i : Fin n) :
    0 < digraphHalfDegree G i :=
  half_pos (digraphDegree_pos_of_connected hn hconn i)

private lemma digraphDegree_eq_simpleGraph_degree {n : ℕ} {G : Digraph (Fin n)}
    (hG : G.IsOriented) [DecidableRel G.toSimpleGraphInclusive.Adj] (i : Fin n) :
    digraphDegree G i = (G.toSimpleGraphInclusive.degree i : ℝ) := by
  have hor : G.IsOrientationOf G.toSimpleGraphInclusive :=
    Digraph.isOrientationOf_iff.mpr ⟨hG, rfl⟩
  rw [digraphDegree_def]
  exact_mod_cast hor.outDegree_add_inDegree i

end OrderedDigraphs

section IncidenceAndLaplacian

/-- Incidence matrix $\mathrm{Inc}(G') \in \mathbb{R}^{n \times m}$ with respect to an arc
enumeration `e : Fin m ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}`: entry `(i, j)` is `1` at the tail
and `-1` at the head of arc `e j`. -/
@[expose] def digraphIncMatrix {n m : ℕ} (G' : Digraph (Fin n))
    (e : Fin m ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if (e j).1.1 = i then 1 else if (e j).1.2 = i then -1 else 0

/-- Definitional unfolding of `digraphIncMatrix`. -/
theorem digraphIncMatrix_def {n m : ℕ} (G' : Digraph (Fin n))
    (e : Fin m ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) :
    digraphIncMatrix G' e = Matrix.of (fun (i : Fin n) (j : Fin m) ↦
      if (e j).1.1 = i then 1 else if (e j).1.2 = i then -1 else 0) :=
  rfl

/-- Entrywise evaluation of `digraphIncMatrix`. -/
@[simp, grind =]
theorem digraphIncMatrix_apply {n m : ℕ} (G' : Digraph (Fin n))
    (e : Fin m ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (i : Fin n) (j : Fin m) :
    digraphIncMatrix G' e i j =
      if (e j).1.1 = i then 1 else if (e j).1.2 = i then -1 else 0 :=
  rfl

theorem digraphIncMatrix_transpose_mulVec_apply {n m : ℕ} {G' : Digraph (Fin n)}
    (hloop : G'.IsLoopless) (e : Fin m ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2})
    (v : Fin n → ℝ) (j : Fin m) :
    ((digraphIncMatrix G' e)ᵀ *ᵥ v) j = v (e j).1.1 - v (e j).1.2 := by
  have hne : (e j).1.1 ≠ (e j).1.2 := hloop.ne_of_adj (e j).2
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, digraphIncMatrix_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e j).1.1)]
  have h2mem : (e j).1.2 ∈ Finset.univ.erase (e j).1.1 :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ h2mem]
  have hrest : ∑ x ∈ (Finset.univ.erase (e j).1.1).erase (e j).1.2,
      (if (e j).1.1 = x then (1 : ℝ) else if (e j).1.2 = x then -1 else 0) * v x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    simp [hx.1.symm, hx.2.1.symm]
  rw [hrest, add_zero]
  simp [hne]
  ring

theorem ker_transpose_digraphIncMatrix_eq_span {n m : ℕ} [NeZero n] {G' : Digraph (Fin n)}
    (hloop : G'.IsLoopless) (hconn : G'.toSimpleGraphInclusive.Connected)
    (e : Fin m ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) :
    LinearMap.ker (digraphIncMatrix G' e)ᵀ.mulVecLin =
      Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)} := by
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have hadj : ∀ a b : Fin n, G'.toSimpleGraphInclusive.Adj a b → v a = v b := by
      intro a b hab
      rcases hab.2 with ha | hb
      · have hj := congr_fun hv (e.symm ⟨(a, b), ha⟩)
        rw [digraphIncMatrix_transpose_mulVec_apply hloop] at hj
        simp only [Equiv.apply_symm_apply, Pi.zero_apply, sub_eq_zero] at hj
        exact hj
      · have hj := congr_fun hv (e.symm ⟨(b, a), hb⟩)
        rw [digraphIncMatrix_transpose_mulVec_apply hloop] at hj
        simp only [Equiv.apply_symm_apply, Pi.zero_apply, sub_eq_zero] at hj
        exact hj.symm
    have hreach : ∀ a b : Fin n, G'.toSimpleGraphInclusive.Reachable a b → v a = v b := by
      rintro a b ⟨w⟩
      induction w with
      | nil => rfl
      | cons ha _ ih => exact (hadj _ _ ha).trans ih
    refine ⟨v 0, funext fun i ↦ ?_⟩
    simp [(hreach 0 i (hconn.preconnected 0 i)).symm]
  · rintro ⟨c, rfl⟩
    ext j
    rw [digraphIncMatrix_transpose_mulVec_apply hloop]
    simp

private lemma digraphIncMatrix_mul_transpose_diag {n m : ℕ} {G' : Digraph (Fin n)}
    (hor : G'.IsOriented) (e : Fin m ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2})
    [DecidableRel G'.toSimpleGraphInclusive.Adj] (r : Fin n) :
    ((digraphIncMatrix G' e) * (digraphIncMatrix G' e)ᵀ) r r =
      (G'.toSimpleGraphInclusive.lapMatrix ℝ) r r := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_equiv e _ fun p : {p : Fin n × Fin n // G'.Adj p.1 p.2} ↦
      (if p.1.1 = r then (1 : ℝ) else if p.1.2 = r then -1 else 0) *
        (if p.1.1 = r then (1 : ℝ) else if p.1.2 = r then -1 else 0)]
  · have hterm : ∀ p : {p : Fin n × Fin n // G'.Adj p.1 p.2},
        (if p.1.1 = r then (1 : ℝ) else if p.1.2 = r then -1 else 0) *
          (if p.1.1 = r then (1 : ℝ) else if p.1.2 = r then -1 else 0) =
        (if p.1.1 = r then 1 else 0) + (if p.1.2 = r then 1 else 0) := fun p ↦ by
      by_cases h1 : p.1.1 = r
      · have h2 : p.1.2 ≠ r := by
          intro h2; subst h1; exact hor.isLoopless p.1.1 (h2 ▸ p.2)
        simp [h1, h2]
      · by_cases h2 : p.1.2 = r <;> simp [h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsum1 : ∑ p : {p : Fin n × Fin n // G'.Adj p.1 p.2}, (if p.1.1 = r then (1 : ℝ) else 0) =
        (G'.outDegree r : ℝ) := by
      rw [Digraph.outDegree_eq_card_filter, Finset.sum_boole]
      congr 1
      refine Finset.card_bij (fun p _ ↦ p.1.2)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp ▸ p.2)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Subtype.ext (Prod.ext (hp₁.trans hp₂.symm) h))
        (fun w hw ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact ⟨⟨(r, w), hw⟩, by simp, rfl⟩)
    have hsum2 : ∑ p : {p : Fin n × Fin n // G'.Adj p.1 p.2}, (if p.1.2 = r then (1 : ℝ) else 0) =
        (G'.inDegree r : ℝ) := by
      rw [Digraph.inDegree_eq_card_filter, Finset.sum_boole]
      congr 1
      refine Finset.card_bij (fun p _ ↦ p.1.1)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp ▸ p.2)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Subtype.ext (Prod.ext h (hp₁.trans hp₂.symm)))
        (fun u hu ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact ⟨⟨(u, r), hu⟩, by simp, rfl⟩)
    rw [hsum1, hsum2, ← digraphDegree_def, digraphDegree_eq_simpleGraph_degree hor r]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
  · intro j; rfl

private lemma digraphIncMatrix_mul_transpose_offdiag {n m : ℕ} {G' : Digraph (Fin n)}
    (hor : G'.IsOriented) (e : Fin m ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2})
    [DecidableRel G'.toSimpleGraphInclusive.Adj] {r c : Fin n} (hrc : r ≠ c) :
    ((digraphIncMatrix G' e) * (digraphIncMatrix G' e)ᵀ) r c =
      (G'.toSimpleGraphInclusive.lapMatrix ℝ) r c := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_equiv e _ fun p : {p : Fin n × Fin n // G'.Adj p.1 p.2} ↦
      (if p.1.1 = r then (1 : ℝ) else if p.1.2 = r then -1 else 0) *
        (if p.1.1 = c then (1 : ℝ) else if p.1.2 = c then -1 else 0)]
  · have hlap : (G'.toSimpleGraphInclusive.lapMatrix ℝ) r c =
        if G'.toSimpleGraphInclusive.Adj r c then (-1 : ℝ) else 0 := by
      simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.sub_apply, Matrix.diagonal_apply_ne _ hrc, Matrix.of_apply, zero_sub]
      split_ifs <;> norm_num
    rw [hlap]
    by_cases hadj : G'.toSimpleGraphInclusive.Adj r c
    · simp only [hadj, ↓reduceIte]
      rcases hadj.2 with h1 | h2
      · let p₀ : {p : Fin n × Fin n // G'.Adj p.1 p.2} := ⟨(r, c), h1⟩
        rw [Finset.sum_eq_single p₀]
        · simp [p₀, hrc]
        · intro p _ hp
          by_cases hr1 : p.1.1 = r
          · by_cases hc2 : p.1.2 = c
            · exact absurd (Subtype.ext (Prod.ext hr1 hc2)) hp
            · simp [hr1, hc2, hrc]
          · by_cases hr2 : p.1.2 = r
            · have hc2 : p.1.2 ≠ c := fun hc ↦ hrc (hr2.symm.trans hc)
              by_cases hc1 : p.1.1 = c
              · exact absurd (hc1 ▸ hr2 ▸ p.2) (hor.not_adj_symm h1)
              · simp [hr1, hr2, hc1, hrc]
            · simp [hr1, hr2]
        · intro habs; exact absurd (Finset.mem_univ p₀) habs
      · let p₀ : {p : Fin n × Fin n // G'.Adj p.1 p.2} := ⟨(c, r), h2⟩
        rw [Finset.sum_eq_single p₀]
        · simp [p₀, hrc.symm]
        · intro p _ hp
          by_cases hr1 : p.1.1 = r
          · by_cases hc2 : p.1.2 = c
            · exact absurd (hr1 ▸ hc2 ▸ p.2) (hor.not_adj_symm h2)
            · simp [hr1, hc2, hrc]
          · by_cases hr2 : p.1.2 = r
            · have hc2 : p.1.2 ≠ c := fun hc ↦ hrc (hr2.symm.trans hc)
              by_cases hc1 : p.1.1 = c
              · exact absurd (Subtype.ext (Prod.ext hc1 hr2)) hp
              · simp [hr1, hr2, hc1, hrc]
            · simp [hr1, hr2]
        · intro habs; exact absurd (Finset.mem_univ p₀) habs
    · simp only [hadj, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hnot : ¬ G'.Adj r c ∧ ¬ G'.Adj c r :=
        ⟨fun h ↦ hadj ⟨hrc, .inl h⟩, fun h ↦ hadj ⟨hrc, .inr h⟩⟩
      by_cases hr1 : p.1.1 = r
      · have hc2 : p.1.2 ≠ c := fun hc ↦ hnot.1 (hr1 ▸ hc ▸ p.2)
        simp [hr1, hrc, hc2]
      · by_cases hr2 : p.1.2 = r
        · have hc1 : p.1.1 ≠ c := fun hc ↦ hnot.2 (hr2 ▸ hc ▸ p.2)
          simp [hr1, hr2, hc1, hrc]
        · simp [hr1, hr2]
  · intro j; rfl

theorem digraphIncMatrix_mul_transpose {n m : ℕ} {G' : Digraph (Fin n)} (hor : G'.IsOriented)
    (e : Fin m ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2})
    [DecidableRel G'.toSimpleGraphInclusive.Adj] :
    (digraphIncMatrix G' e) * (digraphIncMatrix G' e)ᵀ =
      G'.toSimpleGraphInclusive.lapMatrix ℝ := by
  ext r c
  by_cases hrc : r = c
  · subst hrc; exact digraphIncMatrix_mul_transpose_diag hor e r
  · exact digraphIncMatrix_mul_transpose_offdiag hor e hrc

private lemma lapMatrix_congr_decidable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (inst₁ inst₂ : DecidableRel G.Adj) :
    (let _ := inst₁; G.lapMatrix ℝ) = (let _ := inst₂; G.lapMatrix ℝ) := by
  cases Subsingleton.elim inst₁ inst₂
  rfl

private lemma transpose_mulVec_eq_zero_iff_dotProduct {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (v : Fin n → ℝ) :
    Mᵀ *ᵥ v = 0 ↔ v ⬝ᵥ ((M * Mᵀ) *ᵥ v) = 0 := by
  have hdot : v ⬝ᵥ ((M * Mᵀ) *ᵥ v) = ∑ j : Fin m, (Mᵀ *ᵥ v) j * (Mᵀ *ᵥ v) j := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rfl
  rw [hdot, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg _)]
  simp [funext_iff]

private lemma surjective_transpose_of_ker_eq_span {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hker : LinearMap.ker Sᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)}) :
    Function.Surjective Sᵀ.mulVecLin := by
  have hone_ne : (fun _ : Fin n ↦ (1 : ℝ)) ≠ 0 := by
    intro h
    exact one_ne_zero (congr_fun h ⟨0, by omega⟩)
  have hker_rank : Module.finrank ℝ (LinearMap.ker Sᵀ.mulVecLin) = 1 := by
    rw [hker]
    exact finrank_span_singleton hone_ne
  have hrn := LinearMap.finrank_range_add_finrank_ker Sᵀ.mulVecLin
  rw [hker_rank, Module.finrank_fin_fun] at hrn
  have hrange_rank : Module.finrank ℝ (LinearMap.range Sᵀ.mulVecLin) =
      Module.finrank ℝ (Fin (n - 1) → ℝ) := by
    rw [Module.finrank_fin_fun]
    omega
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrange_rank)

/-- Onto Laplacian decomposition: a matrix
$S \in \mathbb{R}^{n \times (n - 1)}$ such that $S^\top$ is surjective and
$S S^\top = \mathrm{Lap}(G')$. -/
@[expose] def IsOntoLapDecomp {n : ℕ} (G' : Digraph (Fin n))
    (S : Matrix (Fin n) (Fin (n - 1)) ℝ) : Prop :=
  let _ : DecidableRel G'.toSimpleGraphInclusive.Adj := Classical.decRel _
  Function.Surjective Sᵀ.mulVecLin ∧ S * Sᵀ = G'.toSimpleGraphInclusive.lapMatrix ℝ

/-- Surjectivity of `Sᵀ` extracted from an onto Laplacian decomposition. -/
theorem IsOntoLapDecomp.surjective {n : ℕ} {G' : Digraph (Fin n)}
    {S : Matrix (Fin n) (Fin (n - 1)) ℝ} (hS : IsOntoLapDecomp G' S) :
    Function.Surjective Sᵀ.mulVecLin :=
  hS.1

/-- Laplacian factorization `S * Sᵀ = Lap(G')` extracted from an onto Laplacian decomposition. -/
theorem IsOntoLapDecomp.mul_transpose_eq_lapMatrix {n : ℕ} {G' : Digraph (Fin n)}
    [DecidableRel G'.toSimpleGraphInclusive.Adj] {S : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hS : IsOntoLapDecomp G' S) :
    S * Sᵀ = G'.toSimpleGraphInclusive.lapMatrix ℝ :=
  hS.2.trans (lapMatrix_congr_decidable G'.toSimpleGraphInclusive _ _)

/-- Characterization of `IsOntoLapDecomp` with respect to an arbitrary `DecidableRel` instance. -/
theorem isOntoLapDecomp_iff {n : ℕ} {G' : Digraph (Fin n)}
    [DecidableRel G'.toSimpleGraphInclusive.Adj] {S : Matrix (Fin n) (Fin (n - 1)) ℝ} :
    IsOntoLapDecomp G' S ↔
      Function.Surjective Sᵀ.mulVecLin ∧ S * Sᵀ = G'.toSimpleGraphInclusive.lapMatrix ℝ :=
  ⟨fun h ↦ ⟨h.surjective, h.mul_transpose_eq_lapMatrix⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (lapMatrix_congr_decidable G'.toSimpleGraphInclusive _ _)⟩⟩

/-- For any matrix `S` satisfying `S * Sᵀ = Lap(G')` on a connected oriented digraph `G'`, the
kernel of `Sᵀ` is the one-dimensional consensus line `ℝ · 1`. -/
theorem ker_transpose_eq_span_of_mul_transpose_eq_lapMatrix {n m : ℕ} [NeZero n]
    {G' : Digraph (Fin n)} [DecidableRel G'.toSimpleGraphInclusive.Adj] (hor : G'.IsOriented)
    (hconn : G'.toSimpleGraphInclusive.Connected) {S : Matrix (Fin n) (Fin m) ℝ}
    (hS : S * Sᵀ = G'.toSimpleGraphInclusive.lapMatrix ℝ) :
    LinearMap.ker Sᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)} := by
  have : Fintype {p : Fin n × Fin n // G'.Adj p.1 p.2} := by classical infer_instance
  let e := (Fintype.equivFin {p : Fin n × Fin n // G'.Adj p.1 p.2}).symm
  rw [← ker_transpose_digraphIncMatrix_eq_span hor.isLoopless hconn e]
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply,
    transpose_mulVec_eq_zero_iff_dotProduct, hS, digraphIncMatrix_mul_transpose hor e]

/-- Every connected oriented digraph on `n ≥ 2` vertices admits an onto Laplacian decomposition
`S ∈ ℝ^{n × (n - 1)}` (`IsOntoLapDecomp G' S`), constructed via the spectral decomposition of the
symmetric positive semidefinite Laplacian matrix. -/
theorem exists_isOntoLapDecomp {n : ℕ} (hn : 2 ≤ n) {G' : Digraph (Fin n)}
    (hor : G'.IsOriented) (hconn : G'.toSimpleGraphInclusive.Connected) :
    ∃ S : Matrix (Fin n) (Fin (n - 1)) ℝ, IsOntoLapDecomp G' S := by
  classical
  have : NeZero n := ⟨by omega⟩
  let L : Matrix (Fin n) (Fin n) ℝ := G'.toSimpleGraphInclusive.lapMatrix ℝ
  have hL_psd : L.PosSemidef := G'.toSimpleGraphInclusive.posSemidef_lapMatrix ℝ
  have hL_herm : L.IsHermitian := hL_psd.isHermitian
  have hzero : (0 : ℝ) ∈ Set.range hL_herm.eigenvalues := by
    rw [← hL_herm.spectrum_real_eq_range_eigenvalues]
    exact G'.toSimpleGraphInclusive.zero_mem_spectrum_lapMatrix ℝ
  obtain ⟨i₀, hi₀⟩ := hzero
  have hcard : Fintype.card {i : Fin n // i ≠ i₀} = n - 1 := by
    rw [Fintype.card_subtype_compl (fun i : Fin n ↦ i = i₀), Fintype.card_subtype_eq,
      Fintype.card_fin]
  let e : Fin (n - 1) ≃ {i : Fin n // i ≠ i₀} := (Fintype.equivFinOfCardEq hcard).symm
  let U : Matrix (Fin n) (Fin n) ℝ := (hL_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let S : Matrix (Fin n) (Fin (n - 1)) ℝ :=
    Matrix.of fun a k ↦ Real.sqrt (hL_herm.eigenvalues (e k).1) * U a (e k).1
  have hspec : L = U * Matrix.diagonal hL_herm.eigenvalues * Uᵀ := by
    have h := hL_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp] at h
    exact h
  have hSS : S * Sᵀ = L := by
    rw [hspec]
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hS_sum :
        ∑ k : Fin (n - 1), S a k * Sᵀ k b =
          ∑ k : Fin (n - 1), hL_herm.eigenvalues (e k).1 * (U a (e k).1 * U b (e k).1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [S, Matrix.transpose_apply, Matrix.of_apply]
      have hsq : Real.sqrt (hL_herm.eigenvalues (e k).1) *
          Real.sqrt (hL_herm.eigenvalues (e k).1) = hL_herm.eigenvalues (e k).1 :=
        Real.mul_self_sqrt (hL_psd.eigenvalues_nonneg _)
      calc
        Real.sqrt (hL_herm.eigenvalues (e k).1) * U a (e k).1 *
            (Real.sqrt (hL_herm.eigenvalues (e k).1) * U b (e k).1)
          = (Real.sqrt (hL_herm.eigenvalues (e k).1) * Real.sqrt (hL_herm.eigenvalues (e k).1)) *
              (U a (e k).1 * U b (e k).1) := by ring
        _ = hL_herm.eigenvalues (e k).1 * (U a (e k).1 * U b (e k).1) := by rw [hsq]
    rw [hS_sum]
    rw [Fintype.sum_equiv e _ (fun i : {i : Fin n // i ≠ i₀} ↦
        hL_herm.eigenvalues i.1 * (U a i.1 * U b i.1)) (fun _ ↦ rfl)]
    rw [← Finset.sum_subtype (p := fun i : Fin n ↦ i ≠ i₀) (Finset.univ.erase i₀)
        (fun i ↦ by simp only [Finset.mem_erase, Finset.mem_univ, and_true])
        (fun i : Fin n ↦ hL_herm.eigenvalues i * (U a i * U b i))]
    have hsum_full :
        ∑ i ∈ Finset.univ.erase i₀, hL_herm.eigenvalues i * (U a i * U b i) =
          ∑ i : Fin n, hL_herm.eigenvalues i * (U a i * U b i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, zero_mul, zero_add]
    rw [hsum_full]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have hker := ker_transpose_eq_span_of_mul_transpose_eq_lapMatrix hor hconn hSS
  exact ⟨S, isOntoLapDecomp_iff.mpr ⟨surjective_transpose_of_ker_eq_span (by omega) hker, hSS⟩⟩

/-- When a connected oriented digraph `G'` has `n - 1` arcs (a spanning tree), its incidence matrix
`digraphIncMatrix G' e` is an onto Laplacian decomposition of `G'`. -/
theorem digraphIncMatrix_isOntoLapDecomp {n : ℕ} (hn : 2 ≤ n) {G' : Digraph (Fin n)}
    (hor : G'.IsOriented) (hconn : G'.toSimpleGraphInclusive.Connected)
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) :
    IsOntoLapDecomp G' (digraphIncMatrix G' e) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hker := ker_transpose_digraphIncMatrix_eq_span hor.isLoopless hconn e
  exact isOntoLapDecomp_iff.mpr
    ⟨surjective_transpose_of_ker_eq_span (by omega) hker, digraphIncMatrix_mul_transpose hor e⟩

end IncidenceAndLaplacian

section StandingVerification

/-- Incoming-adjacency matrix $N \in \mathbb{R}^{n \times n}$ with $N_{ij} = 1$ if
$j \twoheadrightarrow i$ and $0$ otherwise. -/
@[expose]
noncomputable def digraphInAdjMatrix {n : ℕ} (G : Digraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ by classical exact if G.Adj j i then 1 else 0

/-- Definitional unfolding of `digraphInAdjMatrix`. -/
theorem digraphInAdjMatrix_def {n : ℕ} (G : Digraph (Fin n)) :
    digraphInAdjMatrix G =
      Matrix.of (fun (i j : Fin n) ↦ by classical exact if G.Adj j i then 1 else 0) :=
  rfl

/-- Entrywise evaluation of `digraphInAdjMatrix`. -/
@[simp, grind =]
theorem digraphInAdjMatrix_apply {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (i j : Fin n) :
    digraphInAdjMatrix G i j = if G.Adj j i then 1 else 0 := by
  classical simp only [digraphInAdjMatrix, Matrix.of_apply]; congr

/-- Matrix $P \in \mathbb{R}^{n \times (n-1)}$ given by $P^\top = [0_{(n-1) \times 1} \mid
I_{n-1}]$. -/
@[expose] def graphMatrixP (n : ℕ) : Matrix (Fin n) (Fin (n - 1)) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Definitional unfolding of `graphMatrixP`. -/
theorem graphMatrixP_def (n : ℕ) :
    graphMatrixP n = Matrix.of (fun (i : Fin n) (j : Fin (n - 1)) ↦
      if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) :=
  rfl

/-- Entrywise evaluation of `graphMatrixP`. -/
@[simp, grind =]
theorem graphMatrixP_apply (n : ℕ) (i : Fin n) (j : Fin (n - 1)) :
    graphMatrixP n i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 :=
  rfl

/-- Matrix $R \in \mathbb{R}^{(n-1) \times n}$ placing $1$ at column $h(j + 1)$ in row $j$. -/
@[expose] def graphMatrixR (n : ℕ) (h : Fin n → Fin n) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  Matrix.of fun j t ↦ if t = h ⟨(j : ℕ) + 1, by omega⟩ then 1 else 0

/-- Definitional unfolding of `graphMatrixR`. -/
theorem graphMatrixR_def (n : ℕ) (h : Fin n → Fin n) :
    graphMatrixR n h = Matrix.of (fun (j : Fin (n - 1)) (t : Fin n) ↦
      if t = h ⟨(j : ℕ) + 1, by omega⟩ then 1 else 0) :=
  rfl

/-- Entrywise evaluation of `graphMatrixR`. -/
@[simp, grind =]
theorem graphMatrixR_apply (n : ℕ) (h : Fin n → Fin n) (j : Fin (n - 1)) (t : Fin n) :
    graphMatrixR n h j t = if t = h ⟨(j : ℕ) + 1, by omega⟩ then 1 else 0 :=
  rfl

/-- Verification of Assumption `\label{a:stand}` (`IsDistFBStand`) for graph-based distributed
forward-backward splitting on a topologically ordered digraph `G`, arbitrary connected spanning
subdigraph `G' ≤ G`, arbitrary matrix `S` satisfying `S * Sᵀ = Lap(G')`, and causal map `h`
satisfying `0 < i → h i < i`. -/
theorem graphFB_isDistFBStand_of_mul_transpose_eq_lapMatrix {n m : ℕ} [NeZero n]
    {G G' : Digraph (Fin n)} [DecidableRel G'.toSimpleGraphInclusive.Adj]
    (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G) (hG'_conn : G'.toSimpleGraphInclusive.Connected)
    {S : Matrix (Fin n) (Fin m) ℝ} (hS : S * Sᵀ = G'.toSimpleGraphInclusive.lapMatrix ℝ)
    {h : Fin n → Fin n} (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ)) :
    IsDistFBStand (digraphHalfDegree G) S (digraphInAdjMatrix G) (graphMatrixP n)
      (graphMatrixR n h) := by
  classical
  have horG : G.IsOriented := hG.isOriented
  have hG'_ord : IsOrderedDigraph G' := hG.mono hG'_le
  have horG' : G'.IsOriented := hG'_ord.isOriented
  refine ⟨ker_transpose_eq_span_of_mul_transpose_eq_lapMatrix horG' hG'_conn hS, ?_, ?_, ?_, ?_, ?_⟩
  · ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, graphMatrixP_apply]
    have hj_lt : (j : ℕ) + 1 < n := by omega
    let i₀ : Fin n := ⟨(j : ℕ) + 1, hj_lt⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro i _ hi
      have hne : (i : ℕ) ≠ (j : ℕ) + 1 := fun hv ↦ hi (Fin.ext hv)
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ i₀) habs
  · ext j
    simp only [Matrix.mulVec, dotProduct, graphMatrixR_apply]
    let t₀ : Fin n := h ⟨(j : ℕ) + 1, by omega⟩
    rw [Finset.sum_eq_single t₀]
    · simp [t₀]
    · intro t _ ht; simp [t₀, ht]
    · intro habs; exact absurd (Finset.mem_univ t₀) habs
  · let H : SimpleGraph (Fin n) :=
      { Adj := fun u v ↦ G.toSimpleGraphInclusive.Adj u v ∧ ¬ G'.toSimpleGraphInclusive.Adj u v
        symm := ⟨fun _ _ huv ↦ ⟨huv.1.symm, fun h' ↦ huv.2 h'.symm⟩⟩
        loopless := ⟨fun u hu ↦ G.toSimpleGraphInclusive.loopless.irrefl u hu.1⟩ }
    have hH_mat : (2 : ℝ) • Matrix.diagonal (digraphHalfDegree G) - digraphInAdjMatrix G -
        (digraphInAdjMatrix G)ᵀ - S * Sᵀ = H.lapMatrix ℝ := by
      rw [hS]
      have hlapG : (2 : ℝ) • Matrix.diagonal (digraphHalfDegree G) - digraphInAdjMatrix G -
          (digraphInAdjMatrix G)ᵀ = G.toSimpleGraphInclusive.lapMatrix ℝ := by
        ext r c
        by_cases hrc : r = c
        · subst hrc
          have hirr : ¬ G.Adj r r := horG.isLoopless r
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
            Matrix.transpose_apply, digraphInAdjMatrix_apply, hirr, ↓reduceIte, smul_eq_mul,
            sub_zero, digraphHalfDegree_def]
          rw [show (2 : ℝ) * (digraphDegree G r / 2) = digraphDegree G r by ring,
            digraphDegree_eq_simpleGraph_degree horG r]
          simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
        · have hdiag0 : (Matrix.diagonal (digraphHalfDegree G)) r c = 0 :=
            Matrix.diagonal_apply_ne _ hrc
          have hsub : -digraphInAdjMatrix G r c - digraphInAdjMatrix G c r =
              if G.toSimpleGraphInclusive.Adj r c then (-1 : ℝ) else 0 := by
            simp only [digraphInAdjMatrix_apply, Digraph.toSimpleGraphInclusive,
              SimpleGraph.fromRel_adj, hrc, ne_eq, not_false_eq_true, true_and]
            by_cases h1 : G.Adj r c
            · have h2 : ¬ G.Adj c r := horG.not_adj_symm h1
              simp [h1, h2]
            · by_cases h2 : G.Adj c r <;> simp [h1, h2]
          simp only [Matrix.sub_apply, Matrix.smul_apply, hdiag0, smul_zero, zero_sub,
            Matrix.transpose_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix, Matrix.diagonal_apply_ne _ hrc, Matrix.of_apply]
          rw [hsub]
          split_ifs <;> simp
      rw [hlapG]
      ext r c
      by_cases hrc : r = c
      · subst hrc
        have hdeg : (G.toSimpleGraphInclusive.degree r : ℝ) =
            (G'.toSimpleGraphInclusive.degree r : ℝ) + (H.degree r : ℝ) := by
          have hGsub : G'.toSimpleGraphInclusive ≤ G.toSimpleGraphInclusive := fun u v huv ↦
            ⟨huv.1, huv.2.elim (fun h1 ↦ .inl (hG'_le h1)) (fun h2 ↦ .inr (hG'_le h2))⟩
          have hnat : G.toSimpleGraphInclusive.degree r =
              G'.toSimpleGraphInclusive.degree r + H.degree r := by
            simp_rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have hdisj : Disjoint (G'.toSimpleGraphInclusive.neighborFinset r)
                (H.neighborFinset r) := by
              rw [Finset.disjoint_left]
              intro w hw1 hw2
              rw [SimpleGraph.mem_neighborFinset] at hw1 hw2
              exact hw2.2 hw1
            rw [← Finset.card_union_of_disjoint hdisj]
            congr 1
            ext w
            simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, H]
            exact ⟨fun hw ↦ by
              by_cases hw' : G'.toSimpleGraphInclusive.Adj r w
              · exact .inl hw'
              · exact .inr ⟨hw, hw'⟩, fun hw ↦ hw.elim (fun h1 ↦ hGsub h1) fun h2 ↦ h2.1⟩
          exact_mod_cast hnat
        simp only [Matrix.sub_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          SimpleGraph.adjMatrix, Matrix.diagonal_apply_eq, Matrix.of_apply,
          SimpleGraph.irrefl, ↓reduceIte, sub_zero]
        linarith
      · simp only [Matrix.sub_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          SimpleGraph.adjMatrix, Matrix.diagonal_apply_ne _ hrc, Matrix.of_apply, zero_sub, H]
        by_cases hGadj : G.toSimpleGraphInclusive.Adj r c
        · by_cases hG'adj : G'.toSimpleGraphInclusive.Adj r c <;> simp [hGadj, hG'adj]
        · have hG'not : ¬ G'.toSimpleGraphInclusive.Adj r c := fun h' ↦
            hGadj ⟨h'.1, h'.2.elim (fun a ↦ .inl (hG'_le a)) (fun a ↦ .inr (hG'_le a))⟩
          simp [hGadj, hG'not]
    rw [hH_mat]
    exact H.posSemidef_lapMatrix ℝ
  · have hsumN : ∑ i : Fin n, ∑ j : Fin n, digraphInAdjMatrix G i j = (G.arcCount : ℝ) := by
      have h1 : ∀ i : Fin n, ∑ j : Fin n, digraphInAdjMatrix G i j = (G.inDegree i : ℝ) := by
        intro i
        rw [Digraph.inDegree_eq_card_filter, Finset.sum_congr rfl fun j _ ↦
          digraphInAdjMatrix_apply G i j, Finset.sum_boole]
      simp_rw [h1]
      exact_mod_cast Digraph.sum_inDegree_eq_arcCount G
    have hsumd : ∑ i : Fin n, digraphHalfDegree G i = (G.arcCount : ℝ) := by
      simp_rw [digraphHalfDegree_def, digraphDegree_def, ← Finset.sum_div, Finset.sum_add_distrib]
      have hnat1 : ∑ i : Fin n, (G.outDegree i : ℝ) = (G.arcCount : ℝ) := by
        exact_mod_cast Digraph.sum_outDegree_eq_arcCount G
      have hnat2 : ∑ i : Fin n, (G.inDegree i : ℝ) = (G.arcCount : ℝ) := by
        exact_mod_cast Digraph.sum_inDegree_eq_arcCount G
      rw [hnat1, hnat2]
      ring
    exact hsumN.trans hsumd.symm
  · refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun j t hjt ↦ ?_⟩
    · simp only [digraphInAdjMatrix_apply]
      rw [ite_eq_right_iff]
      intro hadj
      exact absurd (Fin.lt_def.mp (hG.lt hadj)) (not_lt.mpr hij)
    · simp only [graphMatrixP_apply]
      rw [ite_eq_right_iff]
      intro heq
      omega
    · simp only [graphMatrixR_apply]
      rw [ite_eq_right_iff]
      intro heq
      have hj_lt : (j : ℕ) + 1 < n := by omega
      have hhj : (h ⟨(j : ℕ) + 1, hj_lt⟩ : ℕ) < (j : ℕ) + 1 :=
        hh ⟨(j : ℕ) + 1, hj_lt⟩ (Nat.succ_pos _)
      have ht_val : (t : ℕ) = (h ⟨(j : ℕ) + 1, hj_lt⟩ : ℕ) := congrArg Fin.val heq
      have hjt' : (j : ℕ) < (t : ℕ) := hjt
      omega

/-- Verification of Assumption `\label{a:stand}` (`IsDistFBStand`) for an arbitrary connected
spanning subdigraph `G' ≤ G` and an arbitrary onto Laplacian decomposition `S` of `G'`. -/
theorem graphFB_isDistFBStand_of_ontoDecomp {n : ℕ} [NeZero n] {G G' : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G) (hG'_conn : G'.toSimpleGraphInclusive.Connected)
    {S : Matrix (Fin n) (Fin (n - 1)) ℝ} (hS : IsOntoLapDecomp G' S) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ)) :
    IsDistFBStand (digraphHalfDegree G) S (digraphInAdjMatrix G) (graphMatrixP n)
      (graphMatrixR n h) := by
  classical
  exact graphFB_isDistFBStand_of_mul_transpose_eq_lapMatrix hG hG'_le hG'_conn
    hS.mul_transpose_eq_lapMatrix hh

/-- Verification of Assumption `\label{a:stand}` (`IsDistFBStand`) for graph-based distributed
forward-backward splitting on a topologically ordered digraph `G`, spanning connected subdigraph
`G' ≤ G` with arc enumeration `e`, and causal map `h` satisfying `0 < i → h i < i` (which holds
in particular whenever `h i ↠ i` in `G`). -/
theorem graphFB_isDistFBStand {n m : ℕ} [NeZero n] {G G' : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G) (hG'_conn : G'.toSimpleGraphInclusive.Connected)
    (e : Fin m ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ)) :
    IsDistFBStand (digraphHalfDegree G) (digraphIncMatrix G' e) (digraphInAdjMatrix G)
      (graphMatrixP n) (graphMatrixR n h) := by
  classical
  exact graphFB_isDistFBStand_of_mul_transpose_eq_lapMatrix hG hG'_le hG'_conn
    (digraphIncMatrix_mul_transpose (hG.mono hG'_le).isOriented e) hh

end StandingVerification

end Papers.arxiv_2601_15531
