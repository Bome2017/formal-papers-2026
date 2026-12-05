module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Hiyoshi, "Continuity of the magnitude
   for finite metric spaces with nonnegative weightings", arXiv:2608.30365,
   https://arxiv.org/abs/2608.30365. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MetricMagnitude.PositiveDefinite
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2608_30365.Defs

/-!
# Independence of Nonnegative Weightings and Positive Definiteness

Concrete counterexample families for Yuki Hiyoshi, *Continuity of the magnitude for finite metric
spaces with nonnegative weightings* (`arXiv:2608.30365`), showing that admitting a nonnegative
unit-scale weighting (`FMetNonneg`) and being positive definite (`Metric.IsPosDef`) are independent
properties for finite metric spaces:

1. $X = (\log \frac{3}{2}) K_{3, 3}$ admits a constant positive unit-scale weighting
   $w \equiv 9 / 35$ (hence $X \in \mathrm{FMet}_{\ge 0}$ with $\mathrm{Mag}(X) = 54 / 35$), while
   its unit-scale similarity matrix $Z_X$ has negative eigenvalue $-1 / 9 < 0$ and therefore is
   not positive definite.
2. $Y = (\log \frac{3}{2}) K_{1, 3}$ has a positive definite unit-scale similarity matrix $Z_Y$
   (with eigenvalues $5 / 9$ of multiplicity $2$ and $(13 \pm 2\sqrt{31}) / 9 > 0$, hence
   $Y$ is positive definite), while its unique unit-scale weighting takes the negative value
   $-1 / 5 < 0$ at the apex vertex, so $Y \notin \mathrm{FMet}_{\ge 0}$.

## Main declarations

* `completeBipartiteGraph_connected`, `log_three_halves_pos`, `ScaledBipartite`,
  `completeBipartiteGraph_dist_inl_inr`, `completeBipartiteGraph_dist_inr_inl`,
  `completeBipartiteGraph_dist_inl_inl`, `completeBipartiteGraph_dist_inr_inr`,
  `scaledBipartite_similarityMatrix_inl_inl`, `scaledBipartite_similarityMatrix_inl_inr`,
  `scaledBipartite_similarityMatrix_inr_inl`, `scaledBipartite_similarityMatrix_inr_inr`,
  `scaledBipartite_similarityMatrix_apply`.
* `ScaledK33`, `k33Weight`, `k33Weight_pos`, `k33Weight_isWeighting`,
  `scaledK33_hasNonnegWeighting`, `scaledK33_mem_fMetNonneg`, `scaledK33FMet`, `scaledK33FMet_mag`,
  `k33NegEigvec`, `k33NegEigvec_ne_zero`, `k33_mulVec_negEigvec`,
  `k33_hasEigenvalue_neg_one_ninth`, `scaledK33_not_posDef_matrix`, `scaledK33_not_isPosDef`.
* `ScaledK13`, `scaledK13_quadForm_eq`, `scaledK13_posDef_matrix`, `scaledK13_isPosDef`,
  `k13EigvecFiveNinths₁`, `k13EigvecFiveNinths₂`, `k13_mulVec_eigvecFiveNinths₁`,
  `k13_mulVec_eigvecFiveNinths₂`, `k13_hasEigenvalue_five_ninths`,
  `k13_two_le_finrank_eigenspace_five_ninths`, `k13EigvecPlus`, `k13EigvecMinus`,
  `k13_mulVec_eigvecPlus`, `k13_mulVec_eigvecMinus`, `k13_hasEigenvalue_plus`,
  `k13_hasEigenvalue_minus`, `k13_eigenvalue_plus_pos`, `k13_eigenvalue_minus_pos`, `k13Weight`,
  `k13Weight_isWeighting`, `k13Weight_unique`, `scaledK13_not_hasNonnegWeighting`,
  `scaledK13_not_mem_fMetNonneg`.

## Source correspondence

* Formalizes the two scaled complete bipartite graph counterexamples $(\log(3/2)) K_{3, 3}$ and
  $(\log(3/2)) K_{1, 3}$ from `arXiv:2608.30365`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_30365

open PaperLib
open scoped Matrix

/-! ### Scaled complete bipartite graph carrier $(\log(3/2)) K_{n, m}$ -/

section ScaledBipartite

/-- Any complete bipartite graph `completeBipartiteGraph (Fin n) (Fin m)` with nonempty parts
`0 < n` and `0 < m` is connected. -/
theorem completeBipartiteGraph_connected (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (completeBipartiteGraph (Fin n) (Fin m)).Connected where
  preconnected u v := by
    rcases u with i | j <;> rcases v with i' | j'
    · exact (SimpleGraph.Adj.reachable (by simp)).trans
        (SimpleGraph.Adj.reachable (by simp :
          (completeBipartiteGraph (Fin n) (Fin m)).Adj (Sum.inr ⟨0, hm⟩) (Sum.inl i')))
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact (SimpleGraph.Adj.reachable (by simp)).trans
        (SimpleGraph.Adj.reachable (by simp :
          (completeBipartiteGraph (Fin n) (Fin m)).Adj (Sum.inl ⟨0, hn⟩) (Sum.inr j')))
  nonempty := ⟨Sum.inl ⟨0, hn⟩⟩

/-- Positivity of the scaling constant `Real.log (3 / 2)`. -/
theorem log_three_halves_pos : 0 < Real.log (3 / 2) :=
  Real.log_pos (by norm_num)

/-- The complete bipartite graph $K_{n, m}$ (`0 < n`, `0 < m`) equipped with the shortest-path
graph metric scaled by $\log(3 / 2)$. -/
abbrev ScaledBipartite (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : Type :=
  ScaledGraph (completeBipartiteGraph (Fin n) (Fin m)) (Real.log (3 / 2))
    log_three_halves_pos (completeBipartiteGraph_connected n m hn hm)

private lemma dist_eq_two_of_common_neighbor {V : Type*} (G : SimpleGraph V) {u v m : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (hum : G.Adj u m) (hmv : G.Adj m v) :
    G.dist u v = 2 := by
  let w : G.Walk u v := SimpleGraph.Walk.cons hum (SimpleGraph.Walk.cons hmv SimpleGraph.Walk.nil)
  have hle : G.dist u v ≤ 2 := SimpleGraph.dist_le w
  have hlt : 1 < G.dist u v := w.reachable.one_lt_dist_of_ne_of_not_adj hne hnadj
  omega

/-- In `completeBipartiteGraph (Fin n) (Fin m)`, every left vertex `Sum.inl i` and right vertex
`Sum.inr j` are at graph distance `1`. -/
theorem completeBipartiteGraph_dist_inl_inr (n m : ℕ) (i : Fin n) (j : Fin m) :
    (completeBipartiteGraph (Fin n) (Fin m)).dist (Sum.inl i) (Sum.inr j) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (by simp)

/-- In `completeBipartiteGraph (Fin n) (Fin m)`, every right vertex `Sum.inr j` and left vertex
`Sum.inl i` are at graph distance `1`. -/
theorem completeBipartiteGraph_dist_inr_inl (n m : ℕ) (j : Fin m) (i : Fin n) :
    (completeBipartiteGraph (Fin n) (Fin m)).dist (Sum.inr j) (Sum.inl i) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (by simp)

/-- In `completeBipartiteGraph (Fin n) (Fin m)` with `0 < m`, two left vertices `Sum.inl i` and
`Sum.inl i'` have graph distance `0` if `i = i'` and `2` otherwise. -/
theorem completeBipartiteGraph_dist_inl_inl (n m : ℕ) (hm : 0 < m) (i i' : Fin n) :
    (completeBipartiteGraph (Fin n) (Fin m)).dist (Sum.inl i) (Sum.inl i') =
      if i = i' then 0 else 2 := by
  by_cases hii' : i = i'
  · subst hii'
    simp
  · rw [ite_eq_right hii']
    exact dist_eq_two_of_common_neighbor (completeBipartiteGraph (Fin n) (Fin m))
      (Sum.inl_injective.ne hii') (by simp) (by simp :
        (completeBipartiteGraph (Fin n) (Fin m)).Adj (Sum.inl i) (Sum.inr ⟨0, hm⟩))
      (by simp)

/-- In `completeBipartiteGraph (Fin n) (Fin m)` with `0 < n`, two right vertices `Sum.inr j` and
`Sum.inr j'` have graph distance `0` if `j = j'` and `2` otherwise. -/
theorem completeBipartiteGraph_dist_inr_inr (n m : ℕ) (hn : 0 < n) (j j' : Fin m) :
    (completeBipartiteGraph (Fin n) (Fin m)).dist (Sum.inr j) (Sum.inr j') =
      if j = j' then 0 else 2 := by
  by_cases hjj' : j = j'
  · subst hjj'
    simp
  · rw [ite_eq_right hjj']
    exact dist_eq_two_of_common_neighbor (completeBipartiteGraph (Fin n) (Fin m))
      (Sum.inr_injective.ne hjj') (by simp) (by simp :
        (completeBipartiteGraph (Fin n) (Fin m)).Adj (Sum.inr j) (Sum.inl ⟨0, hn⟩))
      (by simp)

private lemma exp_neg_one_rpow_log_three_halves :
    (Real.exp (-1)) ^ Real.log (3 / 2) = 2 / 3 := by
  rw [Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp,
    show (-1 : ℝ) * Real.log (3 / 2) = -Real.log (3 / 2) by ring,
    Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

private lemma exp_neg_one_rpow_log_three_halves_mul_two :
    (Real.exp (-1)) ^ (Real.log (3 / 2) * 2) = 4 / 9 := by
  rw [show Real.log (3 / 2) * (2 : ℝ) = Real.log (3 / 2) * ((2 : ℕ) : ℝ) from rfl,
    Real.rpow_mul (Real.exp_pos (-1)).le, exp_neg_one_rpow_log_three_halves,
    Real.rpow_natCast]
  norm_num

/-- Unit-scale similarity matrix entry between two left vertices of `ScaledBipartite n m hn hm`. -/
theorem scaledBipartite_similarityMatrix_inl_inl (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (i i' : Fin n) :
    MagnitudeHomology.similarityMatrix (ScaledBipartite n m hn hm) (Real.exp (-1))
      ⟨Sum.inl i⟩ ⟨Sum.inl i'⟩ = if i = i' then 1 else 4 / 9 := by
  rw [MagnitudeHomology.similarityMatrix_apply, scaledGraph_dist_eq]
  change (Real.exp (-1)) ^
    (Real.log (3 / 2) * ((completeBipartiteGraph (Fin n) (Fin m)).dist
      (Sum.inl i) (Sum.inl i') : ℝ)) = _
  rw [completeBipartiteGraph_dist_inl_inl n m hm i i']
  by_cases hii' : i = i'
  · simp [hii']
  · simp [hii', exp_neg_one_rpow_log_three_halves_mul_two]

/-- Unit-scale similarity matrix entry between a left vertex and a right vertex of
`ScaledBipartite n m hn hm`. -/
theorem scaledBipartite_similarityMatrix_inl_inr (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (i : Fin n) (j : Fin m) :
    MagnitudeHomology.similarityMatrix (ScaledBipartite n m hn hm) (Real.exp (-1))
      ⟨Sum.inl i⟩ ⟨Sum.inr j⟩ = 2 / 3 := by
  rw [MagnitudeHomology.similarityMatrix_apply, scaledGraph_dist_eq]
  change (Real.exp (-1)) ^
    (Real.log (3 / 2) * ((completeBipartiteGraph (Fin n) (Fin m)).dist
      (Sum.inl i) (Sum.inr j) : ℝ)) = 2 / 3
  rw [completeBipartiteGraph_dist_inl_inr n m i j, Nat.cast_one, mul_one,
    exp_neg_one_rpow_log_three_halves]

/-- Unit-scale similarity matrix entry between a right vertex and a left vertex of
`ScaledBipartite n m hn hm`. -/
theorem scaledBipartite_similarityMatrix_inr_inl (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (j : Fin m) (i : Fin n) :
    MagnitudeHomology.similarityMatrix (ScaledBipartite n m hn hm) (Real.exp (-1))
      ⟨Sum.inr j⟩ ⟨Sum.inl i⟩ = 2 / 3 := by
  rw [MagnitudeHomology.similarityMatrix_apply, scaledGraph_dist_eq]
  change (Real.exp (-1)) ^
    (Real.log (3 / 2) * ((completeBipartiteGraph (Fin n) (Fin m)).dist
      (Sum.inr j) (Sum.inl i) : ℝ)) = 2 / 3
  rw [completeBipartiteGraph_dist_inr_inl n m j i, Nat.cast_one, mul_one,
    exp_neg_one_rpow_log_three_halves]

/-- Unit-scale similarity matrix entry between two right vertices of `ScaledBipartite n m hn hm`.
-/
theorem scaledBipartite_similarityMatrix_inr_inr (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (j j' : Fin m) :
    MagnitudeHomology.similarityMatrix (ScaledBipartite n m hn hm) (Real.exp (-1))
      ⟨Sum.inr j⟩ ⟨Sum.inr j'⟩ = if j = j' then 1 else 4 / 9 := by
  rw [MagnitudeHomology.similarityMatrix_apply, scaledGraph_dist_eq]
  change (Real.exp (-1)) ^
    (Real.log (3 / 2) * ((completeBipartiteGraph (Fin n) (Fin m)).dist
      (Sum.inr j) (Sum.inr j') : ℝ)) = _
  rw [completeBipartiteGraph_dist_inr_inr n m hn j j']
  by_cases hjj' : j = j'
  · simp [hjj']
  · simp [hjj', exp_neg_one_rpow_log_three_halves_mul_two]

/-- Complete entrywise formula for the unit-scale similarity matrix of `ScaledBipartite n m hn hm`.
-/
theorem scaledBipartite_similarityMatrix_apply (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (u v : ScaledBipartite n m hn hm) :
    MagnitudeHomology.similarityMatrix (ScaledBipartite n m hn hm) (Real.exp (-1)) u v =
      match u.vertex, v.vertex with
      | Sum.inl i, Sum.inl i' => if i = i' then 1 else 4 / 9
      | Sum.inl _, Sum.inr _ => 2 / 3
      | Sum.inr _, Sum.inl _ => 2 / 3
      | Sum.inr j, Sum.inr j' => if j = j' then 1 else 4 / 9 := by
  rcases u with ⟨i | j⟩ <;> rcases v with ⟨i' | j'⟩
  · exact scaledBipartite_similarityMatrix_inl_inl n m hn hm i i'
  · exact scaledBipartite_similarityMatrix_inl_inr n m hn hm i j'
  · exact scaledBipartite_similarityMatrix_inr_inl n m hn hm j i'
  · exact scaledBipartite_similarityMatrix_inr_inr n m hn hm j j'

private lemma sum_scaledBipartite {n m : ℕ} {hn : 0 < n} {hm : 0 < m}
    (f : ScaledBipartite n m hn hm → ℝ) :
    (∑ u : ScaledBipartite n m hn hm, f u) =
      (∑ i : Fin n, f ⟨Sum.inl i⟩) + (∑ j : Fin m, f ⟨Sum.inr j⟩) := by
  rw [← (scaledGraphEquiv _ _ _ _).symm.sum_comp f]
  exact Fintype.sum_sum_type _

end ScaledBipartite

/-! ### Counterexample 1: $X = (\log \frac{3}{2}) K_{3, 3}$ -/

section CounterexampleK33

/-- The scaled complete bipartite metric space $X = (\log(3/2)) K_{3, 3}$. -/
abbrev ScaledK33 : Type := ScaledBipartite 3 3 (by decide) (by decide)

/-- Constant unit-scale weighting $w \equiv 9 / 35$ on `ScaledK33`. -/
noncomputable def k33Weight : ScaledK33 → ℝ := fun _ ↦ 9 / 35

/-- Every component of `k33Weight` is strictly positive. -/
theorem k33Weight_pos (x : ScaledK33) : 0 < k33Weight x := by
  dsimp [k33Weight]
  norm_num

private lemma mulVec_scaledK33_inl (v : ScaledK33 → ℝ) (i : Fin 3) :
    (MagnitudeHomology.similarityMatrix ScaledK33 (Real.exp (-1)) *ᵥ v) ⟨Sum.inl i⟩ =
      (∑ i' : Fin 3, (if i = i' then (1 : ℝ) else 4 / 9) * v ⟨Sum.inl i'⟩) +
        (2 / 3 : ℝ) * (v ⟨Sum.inr 0⟩ + v ⟨Sum.inr 1⟩ + v ⟨Sum.inr 2⟩) := by
  change (∑ u : ScaledK33,
    MagnitudeHomology.similarityMatrix ScaledK33 (Real.exp (-1)) ⟨Sum.inl i⟩ u * v u) = _
  rw [sum_scaledBipartite]
  simp only [scaledBipartite_similarityMatrix_inl_inl, scaledBipartite_similarityMatrix_inl_inr,
    Fin.sum_univ_three]
  ring

private lemma mulVec_scaledK33_inr (v : ScaledK33 → ℝ) (j : Fin 3) :
    (MagnitudeHomology.similarityMatrix ScaledK33 (Real.exp (-1)) *ᵥ v) ⟨Sum.inr j⟩ =
      (2 / 3 : ℝ) * (v ⟨Sum.inl 0⟩ + v ⟨Sum.inl 1⟩ + v ⟨Sum.inl 2⟩) +
        ∑ j' : Fin 3, (if j = j' then (1 : ℝ) else 4 / 9) * v ⟨Sum.inr j'⟩ := by
  change (∑ u : ScaledK33,
    MagnitudeHomology.similarityMatrix ScaledK33 (Real.exp (-1)) ⟨Sum.inr j⟩ u * v u) = _
  rw [sum_scaledBipartite]
  simp only [scaledBipartite_similarityMatrix_inr_inl, scaledBipartite_similarityMatrix_inr_inr,
    Fin.sum_univ_three]
  ring

/-- The constant vector `k33Weight` is a unit-scale weighting on `ScaledK33`. -/
theorem k33Weight_isWeighting :
    MagnitudeHomology.IsWeightingVector (Real.exp (-1)) k33Weight := by
  rw [MagnitudeHomology.isWeightingVector_iff]
  ext u
  rcases u with ⟨i | j⟩
  · rw [mulVec_scaledK33_inl]
    fin_cases i <;> simp [k33Weight, Fin.sum_univ_three] <;> norm_num
  · rw [mulVec_scaledK33_inr]
    fin_cases j <;> simp [k33Weight, Fin.sum_univ_three] <;> norm_num

/-- `ScaledK33` admits a nonnegative unit-scale weighting. -/
theorem scaledK33_hasNonnegWeighting :
    Metric.HasNonnegWeighting (Finset.univ : Finset ScaledK33) :=
  (Metric.hasNonnegWeighting_univ_iff (X := ScaledK33)).mpr
    ⟨k33Weight, fun x ↦ (k33Weight_pos x).le, k33Weight_isWeighting⟩

/-- The Gromov--Hausdorff isometry class of `ScaledK33` belongs to $\mathrm{FMet}_{\ge 0}$. -/
theorem scaledK33_mem_fMetNonneg :
    IsFMetNonneg (GromovHausdorff.toGHSpace ScaledK33) :=
  (toFMetNonneg ScaledK33 scaledK33_hasNonnegWeighting).2

/-- `ScaledK33` as a point in `FMetNonneg`. -/
noncomputable def scaledK33FMet : FMetNonneg :=
  toFMetNonneg ScaledK33 scaledK33_hasNonnegWeighting

/-- The unit-scale magnitude of `scaledK33FMet` equals $54 / 35$. -/
theorem scaledK33FMet_mag : scaledK33FMet.mag = 54 / 35 := by
  rw [scaledK33FMet, mag_toFMetNonneg, Metric.finiteMag_univ_eq_sum k33Weight_isWeighting,
    sum_scaledBipartite]
  simp [k33Weight]
  norm_num

/-- Eigenvector of the unit-scale similarity matrix of `ScaledK33` with eigenvalue $-1 / 9$,
taking $+1$ on the left part and $-1$ on the right part. -/
def k33NegEigvec : ScaledK33 → ℝ := fun u ↦
  match u.vertex with
  | Sum.inl _ => 1
  | Sum.inr _ => -1

/-- `k33NegEigvec` is nonzero. -/
theorem k33NegEigvec_ne_zero : k33NegEigvec ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨Sum.inl 0⟩
  simp [k33NegEigvec] at h0

/-- Action of the unit-scale similarity matrix of `ScaledK33` on `k33NegEigvec`:
$Z_X v = (-1 / 9) v$. -/
theorem k33_mulVec_negEigvec :
    (MagnitudeHomology.similarityMatrix ScaledK33 (Real.exp (-1))) *ᵥ k33NegEigvec =
      (-1 / 9 : ℝ) • k33NegEigvec := by
  ext u
  rcases u with ⟨i | j⟩
  · rw [mulVec_scaledK33_inl]
    fin_cases i <;> simp [k33NegEigvec, Fin.sum_univ_three] <;> norm_num
  · rw [mulVec_scaledK33_inr]
    fin_cases j <;> simp [k33NegEigvec, Fin.sum_univ_three] <;> norm_num

/-- $-1 / 9$ is an eigenvalue of the unit-scale similarity matrix of `ScaledK33`. -/
theorem k33_hasEigenvalue_neg_one_ninth :
    Module.End.HasEigenvalue
      (Matrix.toLin' (MagnitudeHomology.similarityMatrix ScaledK33 (Real.exp (-1))))
      (-1 / 9 : ℝ) :=
  Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr k33_mulVec_negEigvec, k33NegEigvec_ne_zero⟩

/-- The unit-scale similarity matrix of `ScaledK33` is not positive definite. -/
theorem scaledK33_not_posDef_matrix :
    ¬ (MagnitudeHomology.similarityMatrix ScaledK33 (Real.exp (-1))).PosDef := by
  intro hpd
  have hpos := hpd.dotProduct_mulVec_pos k33NegEigvec_ne_zero
  rw [k33_mulVec_negEigvec, star_trivial, dotProduct_smul, smul_eq_mul] at hpos
  have hdot : k33NegEigvec ⬝ᵥ k33NegEigvec = 6 := by
    change (∑ u : ScaledK33, k33NegEigvec u * k33NegEigvec u) = 6
    rw [sum_scaledBipartite]
    simp [k33NegEigvec]
    norm_num
  rw [hdot] at hpos
  linarith

/-- `ScaledK33` is not positive definite (`¬ Metric.IsPosDef ScaledK33`). -/
theorem scaledK33_not_isPosDef : ¬ Metric.IsPosDef ScaledK33 := by
  intro hpd
  let e : ScaledK33 ≃ ↥(Finset.univ : Finset ScaledK33) :=
    ⟨fun x ↦ ⟨x, Finset.mem_univ x⟩, fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsub : MagnitudeHomology.similarityMatrix ScaledK33 (Real.exp (-1)) =
      (MagnitudeHomology.similarityMatrix (↥(Finset.univ : Finset ScaledK33))
        (Real.exp (-1))).submatrix e e := by
    ext u v
    simp [e, Subtype.dist_eq]
  apply scaledK33_not_posDef_matrix
  rw [hsub]
  exact (hpd Finset.univ).submatrix e.injective

end CounterexampleK33

/-! ### Counterexample 2: $Y = (\log \frac{3}{2}) K_{1, 3}$ -/

section CounterexampleK13

/-- The scaled complete bipartite metric space $Y = (\log(3/2)) K_{1, 3}$. -/
abbrev ScaledK13 : Type := ScaledBipartite 1 3 (by decide) (by decide)

private lemma mulVec_scaledK13_inl_zero (v : ScaledK13 → ℝ) :
    (MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1)) *ᵥ v) ⟨Sum.inl 0⟩ =
      v ⟨Sum.inl 0⟩ + 2 / 3 * (v ⟨Sum.inr 0⟩ + v ⟨Sum.inr 1⟩ + v ⟨Sum.inr 2⟩) := by
  change (∑ u : ScaledK13,
    MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1)) ⟨Sum.inl 0⟩ u * v u) = _
  rw [sum_scaledBipartite]
  simp only [scaledBipartite_similarityMatrix_inl_inl, scaledBipartite_similarityMatrix_inl_inr,
    Fin.sum_univ_one, Fin.sum_univ_three, ↓reduceIte, one_mul]
  ring

private lemma mulVec_scaledK13_inr_zero (v : ScaledK13 → ℝ) :
    (MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1)) *ᵥ v) ⟨Sum.inr 0⟩ =
      2 / 3 * v ⟨Sum.inl 0⟩ + v ⟨Sum.inr 0⟩ + 4 / 9 * v ⟨Sum.inr 1⟩ +
        4 / 9 * v ⟨Sum.inr 2⟩ := by
  change (∑ u : ScaledK13,
    MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1)) ⟨Sum.inr 0⟩ u * v u) = _
  rw [sum_scaledBipartite]
  simp only [scaledBipartite_similarityMatrix_inr_inl, scaledBipartite_similarityMatrix_inr_inr,
    Fin.sum_univ_one, Fin.sum_univ_three]
  norm_num
  ring

private lemma mulVec_scaledK13_inr_one (v : ScaledK13 → ℝ) :
    (MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1)) *ᵥ v) ⟨Sum.inr 1⟩ =
      2 / 3 * v ⟨Sum.inl 0⟩ + 4 / 9 * v ⟨Sum.inr 0⟩ + v ⟨Sum.inr 1⟩ +
        4 / 9 * v ⟨Sum.inr 2⟩ := by
  change (∑ u : ScaledK13,
    MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1)) ⟨Sum.inr 1⟩ u * v u) = _
  rw [sum_scaledBipartite]
  simp only [scaledBipartite_similarityMatrix_inr_inl, scaledBipartite_similarityMatrix_inr_inr,
    Fin.sum_univ_one, Fin.sum_univ_three]
  norm_num
  ring

private lemma mulVec_scaledK13_inr_two (v : ScaledK13 → ℝ) :
    (MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1)) *ᵥ v) ⟨Sum.inr 2⟩ =
      2 / 3 * v ⟨Sum.inl 0⟩ + 4 / 9 * v ⟨Sum.inr 0⟩ + 4 / 9 * v ⟨Sum.inr 1⟩ +
        v ⟨Sum.inr 2⟩ := by
  change (∑ u : ScaledK13,
    MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1)) ⟨Sum.inr 2⟩ u * v u) = _
  rw [sum_scaledBipartite]
  simp only [scaledBipartite_similarityMatrix_inr_inl, scaledBipartite_similarityMatrix_inr_inr,
    Fin.sum_univ_one, Fin.sum_univ_three]
  norm_num
  ring

/-- Sum-of-squares decomposition of the quadratic form of the unit-scale similarity matrix of
`ScaledK13`:
$v^{\mathsf{T}} Z_Y v = (x + \frac{2}{3}(y_0 + y_1 + y_2))^2 + \frac{5}{9}(y_0^2 + y_1^2 + y_2^2)$.
-/
theorem scaledK13_quadForm_eq (v : ScaledK13 → ℝ) :
    star v ⬝ᵥ (MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1)) *ᵥ v) =
      (v ⟨Sum.inl 0⟩ + 2 / 3 * (v ⟨Sum.inr 0⟩ + v ⟨Sum.inr 1⟩ + v ⟨Sum.inr 2⟩)) ^ 2 +
        5 / 9 * (v ⟨Sum.inr 0⟩ ^ 2 + v ⟨Sum.inr 1⟩ ^ 2 + v ⟨Sum.inr 2⟩ ^ 2) := by
  rw [star_trivial]
  change (∑ u : ScaledK13,
    v u * (MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1)) *ᵥ v) u) = _
  rw [sum_scaledBipartite, Fin.sum_univ_one, Fin.sum_univ_three,
    mulVec_scaledK13_inl_zero, mulVec_scaledK13_inr_zero,
    mulVec_scaledK13_inr_one, mulVec_scaledK13_inr_two]
  ring

/-- The unit-scale similarity matrix of `ScaledK13` is positive definite. -/
theorem scaledK13_posDef_matrix :
    (MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1))).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext u w
    simp [Matrix.conjTranspose_apply, dist_comm]
  · rw [scaledK13_quadForm_eq]
    set x := v ⟨Sum.inl 0⟩
    set y₀ := v ⟨Sum.inr 0⟩
    set y₁ := v ⟨Sum.inr 1⟩
    set y₂ := v ⟨Sum.inr 2⟩
    have hnonneg : 0 ≤ (x + 2 / 3 * (y₀ + y₁ + y₂)) ^ 2 +
        5 / 9 * (y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2) := by
      positivity
    refine lt_of_le_of_ne hnonneg fun heq ↦ hv (funext fun u ↦ ?_)
    have hs0 : 0 ≤ (x + 2 / 3 * (y₀ + y₁ + y₂)) ^ 2 := sq_nonneg _
    have hy0_sq : 0 ≤ y₀ ^ 2 := sq_nonneg y₀
    have hy1_sq : 0 ≤ y₁ ^ 2 := sq_nonneg y₁
    have hy2_sq : 0 ≤ y₂ ^ 2 := sq_nonneg y₂
    have hy0 : y₀ = 0 := sq_eq_zero_iff.mp (by linarith)
    have hy1 : y₁ = 0 := sq_eq_zero_iff.mp (by linarith)
    have hy2 : y₂ = 0 := sq_eq_zero_iff.mp (by linarith)
    have hx : x = 0 := by
      have hxsq : (x + 2 / 3 * (y₀ + y₁ + y₂)) ^ 2 = 0 := by linarith
      rw [hy0, hy1, hy2] at hxsq
      have hx0 : x + 2 / 3 * (0 + 0 + 0) = 0 := sq_eq_zero_iff.mp hxsq
      linarith
    rcases u with ⟨i | j⟩
    · fin_cases i
      exact hx
    · fin_cases j
      · exact hy0
      · exact hy1
      · exact hy2

/-- `ScaledK13` is a positive definite metric space (`Metric.IsPosDef ScaledK13`). -/
theorem scaledK13_isPosDef : Metric.IsPosDef ScaledK13 :=
  Metric.isPosDefAt_of_posDef scaledK13_posDef_matrix

/-- First eigenvector of the unit-scale similarity matrix of `ScaledK13` for eigenvalue $5 / 9$,
taking $(0, 1, -1, 0)$. -/
def k13EigvecFiveNinths₁ : ScaledK13 → ℝ := fun u ↦
  match u.vertex with
  | Sum.inl _ => 0
  | Sum.inr 0 => 1
  | Sum.inr 1 => -1
  | Sum.inr 2 => 0

/-- Second eigenvector of the unit-scale similarity matrix of `ScaledK13` for eigenvalue $5 / 9$,
taking $(0, 1, 0, -1)$. -/
def k13EigvecFiveNinths₂ : ScaledK13 → ℝ := fun u ↦
  match u.vertex with
  | Sum.inl _ => 0
  | Sum.inr 0 => 1
  | Sum.inr 1 => 0
  | Sum.inr 2 => -1

/-- Action of the unit-scale similarity matrix of `ScaledK13` on `k13EigvecFiveNinths₁`:
$Z_Y u_1 = (5 / 9) u_1$. -/
theorem k13_mulVec_eigvecFiveNinths₁ :
    (MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1))) *ᵥ k13EigvecFiveNinths₁ =
      (5 / 9 : ℝ) • k13EigvecFiveNinths₁ := by
  ext u
  rcases u with ⟨i | j⟩
  · fin_cases i
    simp [mulVec_scaledK13_inl_zero, k13EigvecFiveNinths₁]
  · fin_cases j
    · simp [mulVec_scaledK13_inr_zero, k13EigvecFiveNinths₁]; norm_num
    · simp [mulVec_scaledK13_inr_one, k13EigvecFiveNinths₁]; norm_num
    · simp [mulVec_scaledK13_inr_two, k13EigvecFiveNinths₁]

/-- Action of the unit-scale similarity matrix of `ScaledK13` on `k13EigvecFiveNinths₂`:
$Z_Y u_2 = (5 / 9) u_2$. -/
theorem k13_mulVec_eigvecFiveNinths₂ :
    (MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1))) *ᵥ k13EigvecFiveNinths₂ =
      (5 / 9 : ℝ) • k13EigvecFiveNinths₂ := by
  ext u
  rcases u with ⟨i | j⟩
  · fin_cases i
    simp [mulVec_scaledK13_inl_zero, k13EigvecFiveNinths₂]
  · fin_cases j
    · simp [mulVec_scaledK13_inr_zero, k13EigvecFiveNinths₂]; norm_num
    · simp [mulVec_scaledK13_inr_one, k13EigvecFiveNinths₂]
    · simp [mulVec_scaledK13_inr_two, k13EigvecFiveNinths₂]; norm_num

/-- $5 / 9$ is an eigenvalue of the unit-scale similarity matrix of `ScaledK13`. -/
theorem k13_hasEigenvalue_five_ninths :
    Module.End.HasEigenvalue
      (Matrix.toLin' (MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1))))
      (5 / 9 : ℝ) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr k13_mulVec_eigvecFiveNinths₁, ?_⟩
  intro h
  have h0 := congrFun h ⟨Sum.inr 0⟩
  simp [k13EigvecFiveNinths₁] at h0

/-- The $5 / 9$-eigenspace of the unit-scale similarity matrix of `ScaledK13` has dimension at least
$2$. -/
theorem k13_two_le_finrank_eigenspace_five_ninths :
    2 ≤ Module.finrank ℝ
      (Module.End.eigenspace
        (Matrix.toLin' (MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1))))
        (5 / 9 : ℝ)) := by
  let T : Module.End ℝ (ScaledK13 → ℝ) :=
    Matrix.toLin' (MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1)))
  let w₁ : T.eigenspace (5 / 9 : ℝ) :=
    ⟨k13EigvecFiveNinths₁, Module.End.mem_eigenspace_iff.mpr k13_mulVec_eigvecFiveNinths₁⟩
  let w₂ : T.eigenspace (5 / 9 : ℝ) :=
    ⟨k13EigvecFiveNinths₂, Module.End.mem_eigenspace_iff.mpr k13_mulVec_eigvecFiveNinths₂⟩
  let f : Fin 2 → T.eigenspace (5 / 9 : ℝ) := ![w₁, w₂]
  have hf : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hval : (g 0 • k13EigvecFiveNinths₁ + g 1 • k13EigvecFiveNinths₂ : ScaledK13 → ℝ) = 0 := by
      have hsub := congrArg Subtype.val hg
      simpa [f, Fin.sum_univ_two, w₁, w₂] using hsub
    have h1 := congrFun hval ⟨Sum.inr 1⟩
    have h2 := congrFun hval ⟨Sum.inr 2⟩
    simp [k13EigvecFiveNinths₁, k13EigvecFiveNinths₂] at h1 h2
    intro i
    fin_cases i <;> assumption
  have hrank : (2 : Cardinal) ≤ Module.rank ℝ (T.eigenspace (5 / 9 : ℝ)) := by
    simpa using hf.cardinal_le_rank
  rw [← Module.finrank_eq_rank] at hrank
  exact_mod_cast hrank

private lemma scaledK13_mulVec_eigvec_of_sq {lam : ℝ}
    (hquad : 9 * lam ^ 2 - 26 * lam + 5 = 0) :
    let v : ScaledK13 → ℝ := fun u ↦ match u.vertex with
      | Sum.inl _ => 2
      | Sum.inr _ => lam - 1
    MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1)) *ᵥ v = lam • v := by
  intro v
  ext u
  rcases u with ⟨i | j⟩
  · fin_cases i
    dsimp
    rw [mulVec_scaledK13_inl_zero]
    dsimp [v]
    ring
  · have hrow : 2 / 3 * 2 + (lam - 1) + 4 / 9 * (lam - 1) + 4 / 9 * (lam - 1) =
        lam * (lam - 1) := by
      linear_combination -1 / 9 * hquad
    fin_cases j <;> dsimp
    · rw [mulVec_scaledK13_inr_zero]
      dsimp [v]
      linear_combination hrow
    · rw [mulVec_scaledK13_inr_one]
      dsimp [v]
      linear_combination hrow
    · rw [mulVec_scaledK13_inr_two]
      dsimp [v]
      linear_combination hrow

/-- Eigenvector of the unit-scale similarity matrix of `ScaledK13` for the eigenvalue
$(13 + 2\sqrt{31}) / 9$, taking $2$ on the left vertex and $\lambda_+ - 1$ on each right vertex. -/
noncomputable def k13EigvecPlus : ScaledK13 → ℝ := fun u ↦
  match u.vertex with
  | Sum.inl _ => 2
  | Sum.inr _ => (13 + 2 * Real.sqrt 31) / 9 - 1

/-- Eigenvector of the unit-scale similarity matrix of `ScaledK13` for the eigenvalue
$(13 - 2\sqrt{31}) / 9$, taking $2$ on the left vertex and $\lambda_- - 1$ on each right vertex. -/
noncomputable def k13EigvecMinus : ScaledK13 → ℝ := fun u ↦
  match u.vertex with
  | Sum.inl _ => 2
  | Sum.inr _ => (13 - 2 * Real.sqrt 31) / 9 - 1

/-- Action of the unit-scale similarity matrix of `ScaledK13` on `k13EigvecPlus`. -/
theorem k13_mulVec_eigvecPlus :
    (MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1))) *ᵥ k13EigvecPlus =
      ((13 + 2 * Real.sqrt 31) / 9) • k13EigvecPlus := by
  refine scaledK13_mulVec_eigvec_of_sq ?_
  have hsq : Real.sqrt 31 ^ 2 = 31 := Real.sq_sqrt (by norm_num)
  calc
    9 * ((13 + 2 * Real.sqrt 31) / 9) ^ 2 - 26 * ((13 + 2 * Real.sqrt 31) / 9) + 5
        = (4 * Real.sqrt 31 ^ 2 - 124) / 9 := by ring
    _ = 0 := by rw [hsq]; norm_num

/-- Action of the unit-scale similarity matrix of `ScaledK13` on `k13EigvecMinus`. -/
theorem k13_mulVec_eigvecMinus :
    (MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1))) *ᵥ k13EigvecMinus =
      ((13 - 2 * Real.sqrt 31) / 9) • k13EigvecMinus := by
  refine scaledK13_mulVec_eigvec_of_sq ?_
  have hsq : Real.sqrt 31 ^ 2 = 31 := Real.sq_sqrt (by norm_num)
  calc
    9 * ((13 - 2 * Real.sqrt 31) / 9) ^ 2 - 26 * ((13 - 2 * Real.sqrt 31) / 9) + 5
        = (4 * Real.sqrt 31 ^ 2 - 124) / 9 := by ring
    _ = 0 := by rw [hsq]; norm_num

/-- $(13 + 2\sqrt{31}) / 9$ is an eigenvalue of the unit-scale similarity matrix of `ScaledK13`. -/
theorem k13_hasEigenvalue_plus :
    Module.End.HasEigenvalue
      (Matrix.toLin' (MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1))))
      ((13 + 2 * Real.sqrt 31) / 9) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr k13_mulVec_eigvecPlus, ?_⟩
  intro h
  have h0 := congrFun h ⟨Sum.inl 0⟩
  simp [k13EigvecPlus] at h0

/-- $(13 - 2\sqrt{31}) / 9$ is an eigenvalue of the unit-scale similarity matrix of `ScaledK13`. -/
theorem k13_hasEigenvalue_minus :
    Module.End.HasEigenvalue
      (Matrix.toLin' (MagnitudeHomology.similarityMatrix ScaledK13 (Real.exp (-1))))
      ((13 - 2 * Real.sqrt 31) / 9) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr k13_mulVec_eigvecMinus, ?_⟩
  intro h
  have h0 := congrFun h ⟨Sum.inl 0⟩
  simp [k13EigvecMinus] at h0

/-- The eigenvalue $(13 + 2\sqrt{31}) / 9$ is strictly positive. -/
theorem k13_eigenvalue_plus_pos : 0 < (13 + 2 * Real.sqrt 31) / 9 := by
  positivity

/-- The eigenvalue $(13 - 2\sqrt{31}) / 9$ is strictly positive. -/
theorem k13_eigenvalue_minus_pos : 0 < (13 - 2 * Real.sqrt 31) / 9 := by
  have hsq : Real.sqrt 31 ^ 2 = 31 := Real.sq_sqrt (by norm_num)
  have hprod : (13 - 2 * Real.sqrt 31) * (13 + 2 * Real.sqrt 31) = 45 := by
    calc
      (13 - 2 * Real.sqrt 31) * (13 + 2 * Real.sqrt 31)
          = 169 - 4 * Real.sqrt 31 ^ 2 := by ring
      _ = 45 := by rw [hsq]; norm_num
  have hsum_pos : 0 < 13 + 2 * Real.sqrt 31 := by positivity
  have hdiff_pos : 0 < 13 - 2 * Real.sqrt 31 :=
    pos_of_mul_pos_left (by linarith) hsum_pos.le
  positivity

/-- Unique unit-scale weighting on `ScaledK13`, taking $-1 / 5$ on the left vertex and $3 / 5$ on
each of the three right vertices. -/
noncomputable def k13Weight : ScaledK13 → ℝ := fun u ↦
  match u.vertex with
  | Sum.inl _ => -1 / 5
  | Sum.inr _ => 3 / 5

/-- `k13Weight` is a unit-scale weighting vector on `ScaledK13`. -/
theorem k13Weight_isWeighting :
    MagnitudeHomology.IsWeightingVector (Real.exp (-1)) k13Weight := by
  rw [MagnitudeHomology.isWeightingVector_iff]
  ext u
  rcases u with ⟨i | j⟩
  · fin_cases i
    simp [mulVec_scaledK13_inl_zero, k13Weight]
    norm_num
  · fin_cases j
    · simp [mulVec_scaledK13_inr_zero, k13Weight]; norm_num
    · simp [mulVec_scaledK13_inr_one, k13Weight]; norm_num
    · simp [mulVec_scaledK13_inr_two, k13Weight]; norm_num

/-- `k13Weight` is the unique unit-scale weighting vector on `ScaledK13`. -/
theorem k13Weight_unique :
    ∀ w : ScaledK13 → ℝ,
      MagnitudeHomology.IsWeightingVector (Real.exp (-1)) w → w = k13Weight := by
  intro w hw
  have hu := scaledK13_posDef_matrix.isUnit
  exact (hw.eq_inv_mulVec_one hu).trans (k13Weight_isWeighting.eq_inv_mulVec_one hu).symm

/-- `ScaledK13` does not admit a nonnegative unit-scale weighting. -/
theorem scaledK13_not_hasNonnegWeighting :
    ¬ Metric.HasNonnegWeighting (Finset.univ : Finset ScaledK13) := by
  intro h
  obtain ⟨w, hw0, hw⟩ := (Metric.hasNonnegWeighting_univ_iff (X := ScaledK13)).mp h
  have hweq := k13Weight_unique w hw
  have hnonneg := hw0 ⟨Sum.inl 0⟩
  rw [hweq] at hnonneg
  simp [k13Weight] at hnonneg
  norm_num at hnonneg

/-- The Gromov--Hausdorff isometry class of `ScaledK13` does not belong to $\mathrm{FMet}_{\ge 0}$.
-/
theorem scaledK13_not_mem_fMetNonneg :
    ¬ IsFMetNonneg (GromovHausdorff.toGHSpace ScaledK13) := by
  intro h
  obtain ⟨_, hweight⟩ := (isFMetNonneg_iff _).mp h
  obtain ⟨e⟩ := GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp
    (GromovHausdorff.GHSpace.toGHSpace_rep (GromovHausdorff.toGHSpace ScaledK13))
  let instFintype : Fintype (GromovHausdorff.toGHSpace ScaledK13).Rep := Fintype.ofFinite _
  have hrep : Metric.HasNonnegWeighting
      (Finset.univ : Finset (GromovHausdorff.toGHSpace ScaledK13).Rep) := hweight
  exact scaledK13_not_hasNonnegWeighting (e.hasNonnegWeighting_univ_iff.mp hrep)

end CounterexampleK13

end Papers.arxiv_2608_30365
