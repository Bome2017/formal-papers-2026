module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Alexander Lohse,
   "Design of Hierarchical Excitable Networks", arXiv:2603.06157 (v2),
   https://arxiv.org/abs/2603.06157v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06157.Examples
public import Papers.arxiv_2603_06157.SimplexMethodGlobal

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Source Discrepancy Counterexamples and Sharp Repaired Statements

Compiling genuine-carrier counterexamples and sharp positive repairs for two mathematical
discrepancies in `arXiv:2603.06157v2` (`paper1_revision.tex`):

1. **Disjointness threshold for `b^j_ε(X) = b_ε(‖X - Ξ^j‖^2)`
   (`paper1_revision.tex:282, 302, 321`)**:
   `thm:simplex_simplex` imposes `ε < √2 / 2` and claims that the supports of `b^j_ε` are pairwise
   disjoint. At the midpoint `X = (1 / 2) • (basisVec 0 + basisVec 1)` on `Fin 2`,
   `‖X - basisVec 0‖^2 = 1 / 2 = ‖X - basisVec 1‖^2`, so `0 < subBumpFn ε 0 X` and
   `0 < subBumpFn ε 1 X` whenever `1 / 2 < ε` (in particular for `1 / 2 < ε < √2 / 2`).
   Disjoint supports hold iff `0 < ε ≤ 1 / 2` (`subBumpFn_disjoint_iff_le_half`), while the
   hierarchical two-plane realization holds for all `0 < ε < 2`.
2. **Failure of global phase-space non-connection along length-2 paths (`0 → 1 → 2`)
   (`paper1_revision.tex:204-211, 215, 232, 243-250, 302, 351`)**:
   for the oriented `Fin 3` digraph `0 → 1 → 2` (`¬ G.Adj 0 2`), choosing `a` satisfying
   `IsSimplexCoeff G a` (`a 0 1 = 0.5, a 1 2 = 0.5` and `-0.5` on non-edges) produces trajectories
   in `(0, ∞)^3` starting arbitrarily close to `e₀` that converge to `e₂`, giving
   `HasExcitableConn (simplexVF a) δ {e₀} {e₂}` (and lifting to `HasExcitableConn
   (simplexSimplexVF a α ε) δ (subNetwork ... 0) (subNetwork ... 2)`), refuting global
   `IsExcitableRealization` and `IsExcitableHierarchicalRealization` outside the coordinate
   2-planes (`IsHierarchicalTwoPlaneRealization`).
-/

@[expose] public section

namespace Papers.arxiv_2603_06157

open Filter Metric Set Topology

section Erratum2BumpDisjointness

/-- **Bump support overlap counterexample (`paper1_revision.tex:282, 302, 321`)**:
at `ε = 0.6` (which satisfies `0 < ε < √2 / 2`), the supports of `subBumpFn ε 0` and
`subBumpFn ε 1` on `EuclideanSpace ℝ (Fin 2)` are NOT disjoint: at the midpoint
`X = (1 / 2) • (basisVec 0 + basisVec 1)`, both `0 < subBumpFn ε 0 X` and `0 < subBumpFn ε 1 X`. -/
theorem erratum2_bump_supports_overlap :
    let ε : ℝ := 0.6
    let X : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (basisVec 0 + basisVec 1)
    0 < ε ∧ ε < Real.sqrt 2 / 2 ∧
      0 < subBumpFn ε 0 X ∧ 0 < subBumpFn ε 1 X := by
  intro ε X
  have hsq : (1.2 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hε0 : 0 < ε := by norm_num [ε]
  have hε_lt : ε < Real.sqrt 2 / 2 := by dsimp only [ε]; linarith
  have hnorm0 : ‖X - basisVec 0‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [X, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    norm_num
  have hnorm1 : ‖X - basisVec 1‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [X, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    norm_num
  have hb0 : 0 < subBumpFn ε 0 X := by
    rw [subBumpFn_def, hnorm0]
    exact bumpFn_pos_of_lt hε0 (by norm_num [ε])
  have hb1 : 0 < subBumpFn ε 1 X := by
    rw [subBumpFn_def, hnorm1]
    exact bumpFn_pos_of_lt hε0 (by norm_num [ε])
  exact ⟨hε0, hε_lt, hb0, hb1⟩

/-- Sharp characterization of disjoint supports for `subBumpFn ε j` and `subBumpFn ε k` (`j ≠ k`,
`ε > 0`): disjointness holds everywhere if and only if `ε ≤ 1 / 2`
(`paper1_revision.tex:282, 302, 321`). -/
theorem subBumpFn_disjoint_iff_le_half {N : ℕ} {j k : Fin N} (hjk : j ≠ k) {ε : ℝ} (hε : 0 < ε) :
    (∀ X : EuclideanSpace ℝ (Fin N), subBumpFn ε j X = 0 ∨ subBumpFn ε k X = 0) ↔ ε ≤ 1 / 2 := by
  constructor
  · intro hdisj
    by_contra hlt
    push Not at hlt
    let X : EuclideanSpace ℝ (Fin N) := (1 / 2 : ℝ) • (basisVec j + basisVec k)
    have hnorm_sq : ∀ m, (m = j ∨ m = k) → ‖X - basisVec m‖ ^ 2 = 1 / 2 := by
      intro m hm
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ l : Fin N, ‖(X - basisVec m) l‖ ^ 2 =
          (if l = j then (1 / 4 : ℝ) else 0) + (if l = k then (1 / 4 : ℝ) else 0) := by
        intro l
        rcases hm with rfl | rfl
        · by_cases hlj : l = m
          · subst hlj
            simp only [X, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, basisVec_apply,
              smul_eq_mul, ↓reduceIte, hjk, add_zero, mul_one, Real.norm_eq_abs, sq_abs]
            norm_num
          · by_cases hlk : l = k
            · subst hlk
              simp only [X, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, basisVec_apply,
                smul_eq_mul, hlj, ↓reduceIte, zero_add, mul_one, sub_zero, Real.norm_eq_abs,
                sq_abs]
              norm_num
            · simp [X, hlj, hlk]
        · by_cases hlj : l = j
          · subst hlj
            simp only [X, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, basisVec_apply,
              smul_eq_mul, ↓reduceIte, hjk, add_zero, mul_one, sub_zero, Real.norm_eq_abs, sq_abs]
            norm_num
          · by_cases hlk : l = m
            · subst hlk
              simp only [X, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, basisVec_apply,
                smul_eq_mul, hlj, ↓reduceIte, zero_add, mul_one, Real.norm_eq_abs, sq_abs]
              norm_num
            · simp [X, hlj, hlk]
      rw [Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    have hb_j : 0 < subBumpFn ε j X := by
      rw [subBumpFn_def, hnorm_sq j (Or.inl rfl)]
      exact bumpFn_pos_of_lt hε hlt
    have hb_k : 0 < subBumpFn ε k X := by
      rw [subBumpFn_def, hnorm_sq k (Or.inr rfl)]
      exact bumpFn_pos_of_lt hε hlt
    rcases hdisj X with hj0 | hk0
    · linarith
    · linarith
  · intro hle X
    exact subBumpFn_disjoint_of_le_half hε hle hjk X

end Erratum2BumpDisjointness

section Erratum3GlobalTransitivity

/-- Oriented `2`-vertex digraph `0 → 1` on `Fin 2`. -/
def errataTwoEdgeDigraph : Digraph (Fin 2) where
  Adj i j := i = 0 ∧ j = 1

/-- Definitional unfolding of `errataTwoEdgeDigraph`. -/
lemma errataTwoEdgeDigraph_def :
    errataTwoEdgeDigraph = ⟨fun i j ↦ i = 0 ∧ j = 1⟩ :=
  rfl

/-- Adjacency in `errataTwoEdgeDigraph`. -/
@[simp]
theorem errataTwoEdgeDigraph_adj (i j : Fin 2) :
    errataTwoEdgeDigraph.Adj i j ↔ i = 0 ∧ j = 1 :=
  .rfl

/-- `errataTwoEdgeDigraph` is oriented. -/
theorem errataTwoEdgeDigraph_isOriented : errataTwoEdgeDigraph.IsOriented := by
  intro i j hij hji
  rw [errataTwoEdgeDigraph_adj] at hij hji
  rcases hij with ⟨rfl, rfl⟩
  rcases hji with ⟨h0, _⟩
  exact absurd h0 (by decide)

/-- Interaction matrix `a = [[0, 1], [-1, 0]]` satisfying
`IsSimplexCoeff errataTwoEdgeDigraph a`. -/
noncomputable def errataTwoEdgeMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 0 => -1
    | _, _ => 0

/-- Definitional unfolding of `errataTwoEdgeMat`. -/
lemma errataTwoEdgeMat_def :
    errataTwoEdgeMat =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 1 => (1 : ℝ)
        | 1, 0 => -1
        | _, _ => 0 :=
  rfl

/-- Entry evaluation of `errataTwoEdgeMat`. -/
@[simp]
theorem errataTwoEdgeMat_apply (i j : Fin 2) :
    errataTwoEdgeMat i j =
      match i, j with
      | 0, 1 => (1 : ℝ)
      | 1, 0 => -1
      | _, _ => 0 :=
  rfl

/-- `errataTwoEdgeMat` satisfies `IsSimplexCoeff errataTwoEdgeDigraph errataTwoEdgeMat`. -/
theorem errataTwoEdgeMat_isSimplexCoeff :
    IsSimplexCoeff errataTwoEdgeDigraph errataTwoEdgeMat := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Fin.forall_fin_succ]

/-- Oriented `3`-vertex path digraph `0 → 1 → 2` on `Fin 3` (`¬ Adj 0 2`). -/
def errataPath3Digraph : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

/-- Definitional unfolding of `errataPath3Digraph`. -/
lemma errataPath3Digraph_def :
    errataPath3Digraph = ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)⟩ :=
  rfl

/-- Adjacency in `errataPath3Digraph`. -/
@[simp]
theorem errataPath3Digraph_adj (i j : Fin 3) :
    errataPath3Digraph.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) :=
  .rfl

/-- `errataPath3Digraph` is oriented (`1`- and `2`-cycle-free). -/
theorem errataPath3Digraph_isOriented : errataPath3Digraph.IsOriented := by
  intro i j hij hji
  fin_cases i <;> fin_cases j <;> simp at hij hji

/-- Interaction matrix on `Fin 3` satisfying `IsSimplexCoeff errataPath3Digraph`:
off-diagonal entries are `+0.5` on `0 → 1` (`a 0 1 = 1/2`) and `1 → 2` (`a 1 2 = 1/2`), and
`-0.5` on all other off-diagonal pairs. -/
noncomputable def errataPath3Mat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 0.5
    | 1, 2 => 0.5
    | 1, 0 => -0.5
    | 0, 2 => -0.5
    | 2, 1 => -0.5
    | 2, 0 => -0.5
    | _, _ => 0

/-- Definitional unfolding of `errataPath3Mat`. -/
lemma errataPath3Mat_def :
    errataPath3Mat =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 1 => (0.5 : ℝ)
        | 1, 2 => 0.5
        | 1, 0 => -0.5
        | 0, 2 => -0.5
        | 2, 1 => -0.5
        | 2, 0 => -0.5
        | _, _ => 0 :=
  rfl

/-- Entry evaluation of `errataPath3Mat`. -/
@[simp]
theorem errataPath3Mat_apply (i j : Fin 3) :
    errataPath3Mat i j =
      match i, j with
      | 0, 1 => (0.5 : ℝ)
      | 1, 2 => 0.5
      | 1, 0 => -0.5
      | 0, 2 => -0.5
      | 2, 1 => -0.5
      | 2, 0 => -0.5
      | _, _ => 0 :=
  rfl

/-- `errataPath3Mat` satisfies `IsSimplexCoeff errataPath3Digraph errataPath3Mat`. -/
theorem errataPath3Mat_isSimplexCoeff :
    IsSimplexCoeff errataPath3Digraph errataPath3Mat := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Fin.forall_fin_succ] <;>
    norm_num

/-- Every entry of `errataPath3Mat` is at most `1 / 2`. -/
private lemma errataPath3Mat_le_half (i j : Fin 3) : errataPath3Mat i j ≤ 1 / 2 := by
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Global forward trapping in `closedBall 0 2`: if `‖X 0‖^2 ≤ 2`, then `‖X t‖^2 ≤ 2` along
any forward integral curve of `simplexVF errataPath3Mat`. -/
private lemma errataPath3_norm_sq_le_two {J : Set ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hX : IsIntegralCurve (simplexVF errataPath3Mat) J X)
    (h0_le : ‖X 0‖ ^ 2 ≤ 2) : ∀ t ∈ J, 0 ≤ t → ‖X t‖ ^ 2 ≤ 2 := by
  intro t ht ht0
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hX.1 t ht
  let T : ℝ := t + r / 2
  have htT : t < T := by dsimp only [T]; linarith
  have hTJ : T ∈ J := hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, show T - t = r / 2 by dsimp only [T]; ring,
      abs_of_pos (half_pos hr_pos)]
    linarith)
  have hIco_J : Ico 0 T ⊆ J := fun s hs ↦ hX.2.1.out hX.2.2.1 hTJ ⟨hs.1, hs.2.le⟩
  have hcont : ContinuousOn (fun s ↦ ‖X s‖ ^ 2) (Ico 0 T) := by
    refine ContinuousOn.congr (f := fun s ↦ inner ℝ (X s) (X s)) ?_
      (fun s _ ↦ (real_inner_self_eq_norm_sq (X s)).symm)
    intro s hs
    exact ((hX.2.2.2 s (hIco_J hs)).inner ℝ
      (hX.2.2.2 s (hIco_J hs))).continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun r ↦ ‖X r‖ ^ 2)
      (2 * inner ℝ (X s) (simplexVF errataPath3Mat (X s))) (Ici s) s := by
    intro s hs
    have hsJ : s ∈ J := hIco_J hs
    have hid := (hX.2.2.2 s hsJ).inner ℝ (hX.2.2.2 s hsJ)
    have hnorm : HasDerivAt (fun r ↦ ‖X r‖ ^ 2)
        (inner ℝ (X s) (simplexVF errataPath3Mat (X s)) +
          inner ℝ (simplexVF errataPath3Mat (X s)) (X s)) s :=
      hid.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦
        (real_inner_self_eq_norm_sq (X r)).symm)
    have hnorm' : HasDerivAt (fun r ↦ ‖X r‖ ^ 2)
        (2 * inner ℝ (X s) (simplexVF errataPath3Mat (X s))) s := by
      refine hnorm.congr_deriv ?_
      rw [real_inner_comm (simplexVF errataPath3Mat (X s)) (X s), two_mul]
    exact hnorm'.hasDerivWithinAt
  refine le_of_hasDerivWithinAt_nonpos_of_gt hcont hderiv h0_le (fun s _ hgt ↦ ?_) t ⟨ht0, htT⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, simplexVF_apply]
  have hbound : ∑ i : Fin 3,
      (X s i * (1 - ‖X s‖ ^ 2 + ∑ k : Fin 3, errataPath3Mat k i * (X s k) ^ 2)) * X s i ≤
      0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hsq : 0 ≤ (X s i) ^ 2 := sq_nonneg _
    have hsum : ∑ k : Fin 3, errataPath3Mat k i * (X s k) ^ 2 ≤ (1 / 2) * ‖X s‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 := mul_le_mul_of_nonneg_right (errataPath3Mat_le_half k i) (sq_nonneg (X s k))
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hneg : 1 - ‖X s‖ ^ 2 + ∑ k : Fin 3, errataPath3Mat k i * (X s k) ^ 2 ≤ 0 := by linarith
    have hmul :
        (X s i * (1 - ‖X s‖ ^ 2 + ∑ k : Fin 3, errataPath3Mat k i * (X s k) ^ 2)) * X s i =
        (X s i) ^ 2 * (1 - ‖X s‖ ^ 2 + ∑ k : Fin 3, errataPath3Mat k i * (X s k) ^ 2) := by
      ring
    rw [hmul]
    exact mul_nonpos_of_nonneg_of_nonpos hsq hneg
  linarith

/-- Global forward existence and `‖X t‖^2 ≤ 2` for `simplexVF errataPath3Mat` whenever
`‖x₀‖^2 ≤ 2`. -/
private lemma errataPath3_globalForward {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : ‖x₀‖ ^ 2 ≤ 2) :
    ∃ (J : Set ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsMaximalIntegralCurve (simplexVF errataPath3Mat) J X ∧ X 0 = x₀ ∧
      Ici (0 : ℝ) ⊆ J ∧ ∀ t ≥ 0, ‖X t‖ ^ 2 ≤ 2 := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 (Real.sqrt 2)
  have hK_compact : IsCompact K := isCompact_closedBall 0 (Real.sqrt 2)
  have hx₀K : x₀ ∈ K := by
    rw [mem_closedBall_zero_iff]
    exact le_of_sq_le_sq (by simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hx₀)
      (Real.sqrt_nonneg _)
  have hvf_cont : ContDiff ℝ 1 (simplexVF errataPath3Mat) := simplexVF_contDiff errataPath3Mat
  have htrap : ∀ (T : ℝ) (Y : ℝ → EuclideanSpace ℝ (Fin 3)), 0 < T → Y 0 = x₀ →
      (∀ t ∈ Ico 0 T,
        HasDerivWithinAt Y (simplexVF errataPath3Mat (Y t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, Y t ∈ K := by
    intro T Y hT hY0 hY_ic t ht
    obtain ⟨J, Z, hJ_open, hJ_ord, h0J, hZ0, hZ_sol, -, huniq_Ico, -⟩ :=
      exists_maximalSolution_univ hvf_cont x₀
    have hZ_ic : IsIntegralCurve (simplexVF errataPath3Mat) J Z :=
      ⟨hJ_open, hJ_ord, h0J, hZ_sol⟩
    obtain ⟨hsub, hEq⟩ := huniq_Ico T Y hT hY0 hY_ic
    have hZ_norm := errataPath3_norm_sq_le_two hZ_ic (by simpa [hZ0] using hx₀) t (hsub ht) ht.1
    rw [mem_closedBall_zero_iff, hEq ht]
    exact le_of_sq_le_sq (by simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hZ_norm)
      (Real.sqrt_nonneg _)
  obtain ⟨X_fwd, hXf0, hXf_sol, -⟩ :=
    existsUnique_globalForward_of_compactTrapping hvf_cont hK_compact htrap
  obtain ⟨J, X, hJ_open, hJ_ord, h0J, hX0, hX_sol, huniq_open, huniq_Ico, -⟩ :=
    exists_maximalSolution_univ hvf_cont x₀
  have hX_max : IsMaximalIntegralCurve (simplexVF errataPath3Mat) J X :=
    ⟨⟨hJ_open, hJ_ord, h0J, hX_sol⟩,
      fun J' Z hZ hZ0 ↦ (huniq_open J' Z hZ.1 hZ.2.1 hZ.2.2.1 (hZ0.trans hX0) hZ.2.2.2).1⟩
  have hIci : Ici (0 : ℝ) ⊆ J := fun t ht ↦ by
    have hsub := (huniq_Ico (t + 1) X_fwd (by linarith [show 0 ≤ t from ht]) hXf0
      (fun r hr ↦ (hXf_sol r hr.1).2.hasDerivWithinAt)).1
    exact hsub ⟨ht, by linarith⟩
  have hnorm : ∀ t ≥ 0, ‖X t‖ ^ 2 ≤ 2 := fun t ht ↦
    errataPath3_norm_sq_le_two hX_max.1 (by simpa [hX0] using hx₀) t (hIci ht) ht
  exact ⟨J, X, hX_max, hX0, hIci, hnorm⟩

/-- Convergence to `basisVec 2` inside the positive orthant `(0, ∞)^3`: if `X` is a maximal
integral curve of `simplexVF errataPath3Mat` with `Ici 0 ⊆ J`, `0 < X 0 i` for all `i : Fin 3`,
and `‖X t‖^2 ≤ 2` for all `t ≥ 0`, then `Tendsto X atTop (𝓝 (basisVec 2))`. -/
private lemma errataPath3_tendsto_basisVec2 {J : Set ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hX : IsIntegralCurve (simplexVF errataPath3Mat) J X) (hIci : Ici (0 : ℝ) ⊆ J)
    (hpos0 : ∀ i : Fin 3, 0 < X 0 i) (hnorm : ∀ t ≥ 0, ‖X t‖ ^ 2 ≤ 2) :
    Tendsto X atTop (𝓝 (basisVec 2)) := by
  have hpos : ∀ t ∈ J, ∀ i : Fin 3, 0 < X t i := fun t ht i ↦
    simplexVF_coord_pos hX (hpos0 i) t ht
  let u : Fin 3 → ℝ → ℝ := fun i t ↦ (X t i) ^ 2
  have hu_pos : ∀ t ≥ 0, ∀ i : Fin 3, 0 < u i t := fun t ht i ↦
    sq_pos_of_pos (hpos t (hIci ht) i)
  have hu_deriv0 : ∀ t ≥ 0,
      HasDerivAt (u 0) (2 * u 0 t * (1 - ‖X t‖ ^ 2 - 0.5 * u 1 t - 0.5 * u 2 t)) t := by
    intro t ht
    have hd := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt.comp_hasDerivAt t
      (hX.2.2.2 t (hIci ht))).pow 2
    refine hd.congr_deriv ?_
    change (2 : ℕ) * (X t 0) ^ (2 - 1) * simplexVF errataPath3Mat (X t) 0 =
      2 * u 0 t * (1 - ‖X t‖ ^ 2 - 0.5 * u 1 t - 0.5 * u 2 t)
    simp only [simplexVF_apply, Fin.sum_univ_three, errataPath3Mat_apply, u]
    ring
  have hu_deriv1 : ∀ t ≥ 0,
      HasDerivAt (u 1) (2 * u 1 t * (1 - ‖X t‖ ^ 2 + 0.5 * u 0 t - 0.5 * u 2 t)) t := by
    intro t ht
    have hd := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt.comp_hasDerivAt t
      (hX.2.2.2 t (hIci ht))).pow 2
    refine hd.congr_deriv ?_
    change (2 : ℕ) * (X t 1) ^ (2 - 1) * simplexVF errataPath3Mat (X t) 1 =
      2 * u 1 t * (1 - ‖X t‖ ^ 2 + 0.5 * u 0 t - 0.5 * u 2 t)
    simp only [simplexVF_apply, Fin.sum_univ_three, errataPath3Mat_apply, u]
    ring
  have hu_deriv2 : ∀ t ≥ 0,
      HasDerivAt (u 2) (2 * u 2 t * (1 - ‖X t‖ ^ 2 - 0.5 * u 0 t + 0.5 * u 1 t)) t := by
    intro t ht
    have hd := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt.comp_hasDerivAt t
      (hX.2.2.2 t (hIci ht))).pow 2
    refine hd.congr_deriv ?_
    change (2 : ℕ) * (X t 2) ^ (2 - 1) * simplexVF errataPath3Mat (X t) 2 =
      2 * u 2 t * (1 - ‖X t‖ ^ 2 - 0.5 * u 0 t + 0.5 * u 1 t)
    simp only [simplexVF_apply, Fin.sum_univ_three, errataPath3Mat_apply, u]
    ring
  have hnorm_sum : ∀ t : ℝ, ‖X t‖ ^ 2 = u 0 t + u 1 t + u 2 t := fun t ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [u, Real.norm_eq_abs, sq_abs, add_assoc]
  let m₀ : ℝ := min (‖X 0‖ ^ 2) (1 / 2)
  have hm₀_pos : 0 < m₀ := lt_min (by
    rw [hnorm_sum]
    have h0 := hu_pos 0 le_rfl 0
    have h1 := hu_pos 0 le_rfl 1
    have h2 := hu_pos 0 le_rfl 2
    linarith) (by norm_num)
  have hnorm_ge : ∀ t ≥ 0, m₀ ≤ ‖X t‖ ^ 2 := by
    intro t ht
    by_contra hlt
    push Not at hlt
    let S : Set ℝ := {s ∈ Icc 0 t | m₀ ≤ ‖X s‖ ^ 2}
    have hcont_norm : ContinuousOn (fun s ↦ ‖X s‖ ^ 2) (Icc 0 t) :=
      (continuous_norm.pow 2).comp_continuousOn fun s hs ↦
        (hX.2.2.2 s (hIci hs.1)).continuousAt.continuousWithinAt
    have hS_closed : IsClosed S :=
      hcont_norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tstar := sSup S
    have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht⟩, min_le_left _ _⟩
      ⟨t, fun _ h ↦ h.1.2⟩
    have hlt_s : tstar < t := lt_of_le_of_ne hmem.1.2 fun heq ↦ by
      have := heq ▸ hmem.2
      linarith
    have hns_eq : ‖X tstar‖ ^ 2 = m₀ := by
      refine le_antisymm ?_ hmem.2
      have hcont_at : ContinuousWithinAt (fun s ↦ ‖X s‖ ^ 2) (Ioc tstar t) tstar :=
        (hcont_norm tstar ⟨hmem.1.1, hmem.1.2⟩).mono (fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩)
      have _ : (𝓝[Ioc tstar t] tstar).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT hlt_s]
        infer_instance
      refine le_of_tendsto hcont_at (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
      by_contra hge
      push Not at hge
      exact not_le_of_gt hs.1
        (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, hge.le⟩)
    have hm₀_half : m₀ ≤ 1 / 2 := min_le_right _ _
    have hderiv_ns : HasDerivAt (fun r ↦ ‖X r‖ ^ 2)
        (2 * inner ℝ (X tstar) (simplexVF errataPath3Mat (X tstar))) tstar := by
      have hid := (hX.2.2.2 tstar (hIci hmem.1.1)).inner ℝ (hX.2.2.2 tstar (hIci hmem.1.1))
      have hn : HasDerivAt (fun r ↦ ‖X r‖ ^ 2)
          (inner ℝ (X tstar) (simplexVF errataPath3Mat (X tstar)) +
            inner ℝ (simplexVF errataPath3Mat (X tstar)) (X tstar)) tstar :=
        hid.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦
          (real_inner_self_eq_norm_sq (X r)).symm)
      refine hn.congr_deriv ?_
      rw [real_inner_comm (simplexVF errataPath3Mat (X tstar)) (X tstar), two_mul]
    have hd_pos : 0 < 2 * inner ℝ (X tstar) (simplexVF errataPath3Mat (X tstar)) := by
      have hsum_nn : ∀ i : Fin 3, 0 < u i tstar := fun i ↦ hu_pos tstar hmem.1.1 i
      have hfac0 : 0 < 1 - ‖X tstar‖ ^ 2 - 0.5 * u 1 tstar - 0.5 * u 2 tstar := by
        have := hsum_nn 0; have := hsum_nn 1; have := hsum_nn 2
        linarith [hnorm_sum tstar]
      have hfac1 : 0 < 1 - ‖X tstar‖ ^ 2 + 0.5 * u 0 tstar - 0.5 * u 2 tstar := by
        have := hsum_nn 0; have := hsum_nn 1; have := hsum_nn 2
        linarith [hnorm_sum tstar]
      have hfac2 : 0 < 1 - ‖X tstar‖ ^ 2 - 0.5 * u 0 tstar + 0.5 * u 1 tstar := by
        have := hsum_nn 0; have := hsum_nn 1; have := hsum_nn 2
        linarith [hnorm_sum tstar]
      have h0 : 0 < u 0 tstar * (1 - ‖X tstar‖ ^ 2 - 0.5 * u 1 tstar - 0.5 * u 2 tstar) +
          u 1 tstar * (1 - ‖X tstar‖ ^ 2 + 0.5 * u 0 tstar - 0.5 * u 2 tstar) +
          u 2 tstar * (1 - ‖X tstar‖ ^ 2 - 0.5 * u 0 tstar + 0.5 * u 1 tstar) := by
        have := hsum_nn 0; have := hsum_nn 1; have := hsum_nn 2
        nlinarith
      have heq_in : inner ℝ (X tstar) (simplexVF errataPath3Mat (X tstar)) =
          u 0 tstar * (1 - ‖X tstar‖ ^ 2 - 0.5 * u 1 tstar - 0.5 * u 2 tstar) +
          u 1 tstar * (1 - ‖X tstar‖ ^ 2 + 0.5 * u 0 tstar - 0.5 * u 2 tstar) +
          u 2 tstar * (1 - ‖X tstar‖ ^ 2 - 0.5 * u 0 tstar + 0.5 * u 1 tstar) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, Fin.sum_univ_three, simplexVF_apply,
          errataPath3Mat_apply, u]
        ring
      linarith
    have hev_gt : ∃ s ∈ Ioc tstar t, m₀ < ‖X s‖ ^ 2 := by
      have htend : Tendsto (fun s ↦ (‖X s‖ ^ 2 - ‖X tstar‖ ^ 2) / (s - tstar))
          (𝓝[>] tstar) (𝓝 (2 * inner ℝ (X tstar) (simplexVF errataPath3Mat (X tstar)))) := by
        have hwithin : Tendsto (slope (fun r ↦ ‖X r‖ ^ 2) tstar) (𝓝[>] tstar)
            (𝓝 (2 * inner ℝ (X tstar) (simplexVF errataPath3Mat (X tstar)))) :=
          (hasDerivAt_iff_tendsto_slope.mp hderiv_ns).mono_left
            (nhdsWithin_mono tstar (fun _ h ↦ ne_of_gt h))
        refine hwithin.congr fun s ↦ ?_
        rw [slope_def_field]
      have hev1 := htend.eventually (Ioi_mem_nhds (by positivity : (0 : ℝ) <
        2 * inner ℝ (X tstar) (simplexVF errataPath3Mat (X tstar))))
      have hev2 : Ioo tstar t ∈ 𝓝[>] tstar := Ioo_mem_nhdsGT hlt_s
      obtain ⟨s, hs_pos, hs_in⟩ := (hev1.and hev2).exists
      have hst : 0 < s - tstar := sub_pos.mpr hs_in.1
      have hdiff : 0 < ‖X s‖ ^ 2 - ‖X tstar‖ ^ 2 := (div_pos_iff_of_pos_right hst).mp hs_pos
      exact ⟨s, ⟨hs_in.1, hs_in.2.le⟩, by linarith⟩
    obtain ⟨s, hs, hs_gt⟩ := hev_gt
    exact not_le_of_gt hs.1
      (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, hs_gt.le⟩)
  have hu_le2 : ∀ t ≥ 0, ∀ i : Fin 3, u i t ≤ 2 := fun t ht i ↦ by
    have hu0 := (hu_pos t ht 0).le
    have hu1 := (hu_pos t ht 1).le
    have hu2 := (hu_pos t ht 2).le
    have hns := hnorm t ht
    rw [hnorm_sum] at hns
    fin_cases i
    · dsimp; linarith
    · dsimp; linarith
    · dsimp; linarith
  let L₀ : ℝ → ℝ := fun t ↦ 2 * Real.log (u 1 t) + Real.log (u 2 t) - 3 * Real.log (u 0 t)
  have hL₀_deriv : ∀ t ≥ 0, HasDerivAt L₀ (u 0 t + 4 * u 1 t + u 2 t) t := by
    intro t ht
    have hd0 := (Real.hasDerivAt_log (hu_pos t ht 0).ne').comp t (hu_deriv0 t ht)
    have hd1 := (Real.hasDerivAt_log (hu_pos t ht 1).ne').comp t (hu_deriv1 t ht)
    have hd2 := (Real.hasDerivAt_log (hu_pos t ht 2).ne').comp t (hu_deriv2 t ht)
    have hd := ((hd1.const_mul 2).add hd2).sub (hd0.const_mul 3)
    refine hd.congr_deriv ?_
    have h0ne := (hu_pos t ht 0).ne'
    have h1ne := (hu_pos t ht 1).ne'
    have h2ne := (hu_pos t ht 2).ne'
    rw [hnorm_sum t]
    field_simp [h0ne, h1ne, h2ne]
    ring
  have hL₀_ge : ∀ t ≥ 0, L₀ 0 + m₀ * t ≤ L₀ t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · have hcont : ContinuousOn L₀ (Icc 0 t) := fun s hs ↦
        (hL₀_deriv s hs.1).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope L₀ _ ht_pos hcont fun s hs ↦
        hL₀_deriv s hs.1.le
      have hge_m₀ : m₀ ≤ u 0 ξ + 4 * u 1 ξ + u 2 ξ := by
        have hns := hnorm_ge ξ hξ.1.le
        rw [hnorm_sum] at hns
        have := (hu_pos ξ hξ.1.le 1).le
        linarith
      have hslope : m₀ ≤ (L₀ t - L₀ 0) / (t - 0) := hmv ▸ hge_m₀
      rw [sub_zero] at hslope
      have := (le_div_iff₀ ht_pos).mp hslope
      linarith
  have hu0_lim : Tendsto (u 0) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlin : Tendsto (fun t : ℝ ↦ L₀ 0 + m₀ * t) atTop atTop :=
      tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop hm₀_pos tendsto_id)
    have hbig := hlin.eventually (eventually_gt_atTop (Real.log 8 - 3 * Real.log ε))
    rw [eventually_atTop] at hbig ⊢
    obtain ⟨T₀, hT₀⟩ := hbig
    refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    have hT0 : T₀ ≤ t := (le_max_left _ _).trans ht
    have hL_gt : Real.log 8 - 3 * Real.log ε < L₀ t := (hT₀ t hT0).trans_le (hL₀_ge t ht0)
    have hlog_u1 : Real.log (u 1 t) ≤ Real.log 2 :=
      Real.log_le_log (hu_pos t ht0 1) (hu_le2 t ht0 1)
    have hlog_u2 : Real.log (u 2 t) ≤ Real.log 2 :=
      Real.log_le_log (hu_pos t ht0 2) (hu_le2 t ht0 2)
    have h8 : 2 * Real.log 2 + Real.log 2 = Real.log 8 := by
      have h23 : (8 : ℝ) = 2 ^ 3 := by norm_num
      rw [h23, Real.log_pow]
      ring
    have h3log : 3 * Real.log (u 0 t) < 3 * Real.log ε := by
      dsimp only [L₀] at hL_gt
      linarith
    have hlog_lt : Real.log (u 0 t) < Real.log ε := by linarith
    have hu0_lt : u 0 t < ε := (Real.log_lt_log_iff (hu_pos t ht0 0) hε).mp hlog_lt
    rw [Real.dist_eq, sub_zero, abs_of_pos (hu_pos t ht0 0)]
    exact hu0_lt
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hu0_lim (m₀ / 4) (by positivity))
  let Tstar : ℝ := max T₁ 0
  have hTstar_nn : 0 ≤ Tstar := le_max_right _ _
  let L₁ : ℝ → ℝ := fun t ↦ Real.log (u 2 t) - Real.log (u 1 t)
  have hL₁_deriv : ∀ t ≥ 0, HasDerivAt L₁ (-2 * u 0 t + u 1 t + u 2 t) t := by
    intro t ht
    have hd1 := (Real.hasDerivAt_log (hu_pos t ht 1).ne').comp t (hu_deriv1 t ht)
    have hd2 := (Real.hasDerivAt_log (hu_pos t ht 2).ne').comp t (hu_deriv2 t ht)
    have hd := hd2.sub hd1
    refine hd.congr_deriv ?_
    have h1ne := (hu_pos t ht 1).ne'
    have h2ne := (hu_pos t ht 2).ne'
    rw [hnorm_sum t]
    field_simp [h1ne, h2ne]
    ring
  have hL₁_ge : ∀ t ≥ Tstar, L₁ Tstar + (m₀ / 4) * (t - Tstar) ≤ L₁ t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_gt
    · simp
    · have hcont : ContinuousOn L₁ (Icc Tstar t) := fun s hs ↦
        (hL₁_deriv s (hTstar_nn.trans hs.1)).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope L₁ _ ht_gt hcont fun s hs ↦
        hL₁_deriv s (hTstar_nn.trans hs.1.le)
      have hξ_ge : T₁ ≤ ξ := (le_max_left _ _).trans hξ.1.le
      have hξ0 : 0 ≤ ξ := hTstar_nn.trans hξ.1.le
      have hu0_lt : u 0 ξ < m₀ / 4 := by
        have hd := hT₁ ξ hξ_ge
        rwa [Real.dist_eq, sub_zero, abs_of_pos (hu_pos ξ hξ0 0)] at hd
      have hns := hnorm_ge ξ hξ0
      rw [hnorm_sum] at hns
      have hderiv_ge : m₀ / 4 ≤ -2 * u 0 ξ + u 1 ξ + u 2 ξ := by linarith
      have hslope : m₀ / 4 ≤ (L₁ t - L₁ Tstar) / (t - Tstar) := hmv ▸ hderiv_ge
      have := (le_div_iff₀ (sub_pos.mpr ht_gt)).mp hslope
      linarith
  have hu1_lim : Tendsto (u 1) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlin : Tendsto (fun t : ℝ ↦ L₁ Tstar + (m₀ / 4) * (t - Tstar)) atTop atTop := by
      have hsub : Tendsto (fun t : ℝ ↦ t - Tstar) atTop atTop := by
        simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-Tstar) tendsto_id
      exact tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop (by positivity) hsub)
    have hbig := hlin.eventually (eventually_gt_atTop (Real.log 2 - Real.log ε))
    rw [eventually_atTop] at hbig ⊢
    obtain ⟨T₂, hT₂⟩ := hbig
    refine ⟨max T₂ Tstar, fun t ht ↦ ?_⟩
    have ht_Tstar : Tstar ≤ t := (le_max_right _ _).trans ht
    have ht_nn : 0 ≤ t := hTstar_nn.trans ht_Tstar
    have ht_T2 : T₂ ≤ t := (le_max_left _ _).trans ht
    have hL_gt : Real.log 2 - Real.log ε < L₁ t := (hT₂ t ht_T2).trans_le (hL₁_ge t ht_Tstar)
    have hlog_u2 : Real.log (u 2 t) ≤ Real.log 2 :=
      Real.log_le_log (hu_pos t ht_nn 2) (hu_le2 t ht_nn 2)
    have hlog_lt : Real.log (u 1 t) < Real.log ε := by
      dsimp only [L₁] at hL_gt
      linarith
    have hu1_lt : u 1 t < ε := (Real.log_lt_log_iff (hu_pos t ht_nn 1) hε).mp hlog_lt
    rw [Real.dist_eq, sub_zero, abs_of_pos (hu_pos t ht_nn 1)]
    exact hu1_lt
  have hu2_lim : Tendsto (u 2) atTop (𝓝 1) := by
    have hsum_lim : Tendsto (fun t ↦ 3 / 2 * u 0 t + 1 / 2 * u 1 t) atTop (𝓝 0) := by
      simpa using (hu0_lim.const_mul (3 / 2 : ℝ)).add (hu1_lim.const_mul (1 / 2 : ℝ))
    have hdu2 : ∀ t ≥ 0,
        HasDerivAt (u 2) (2 * u 2 t * (1 - u 2 t - (3 / 2 * u 0 t + 1 / 2 * u 1 t))) t := by
      intro t ht
      refine (hu_deriv2 t ht).congr_deriv ?_
      rw [hnorm_sum t]
      ring
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η : ℝ := min (ε / 2) (1 / 4)
    have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
    have hη_le : η ≤ 1 / 4 := min_le_right _ _
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hsum_lim (η / 2) (half_pos hη))
    have hadd_lim : Tendsto (fun t ↦ u 0 t + u 1 t) atTop (𝓝 0) := by
      simpa using hu0_lim.add hu1_lim
    obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp hadd_lim (min (1 / 4) (m₀ / 2)) (by positivity))
    let T4 : ℝ := max (max T₂ T₃) 0
    have hT4_nn : 0 ≤ T4 := le_max_right _ _
    have hsum_small : ∀ t ≥ T4, 3 / 2 * u 0 t + 1 / 2 * u 1 t < η / 2 := fun t ht ↦ by
      have hd := hT₂ t ((le_max_left _ _).trans ((le_max_left _ _).trans ht))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by
        have := (hu_pos t (hT4_nn.trans ht) 0).le
        have := (hu_pos t (hT4_nn.trans ht) 1).le
        positivity)] at hd
    have hu2_lb : ∀ t ≥ T4, min (1 / 4) (m₀ / 2) ≤ u 2 t := fun t ht ↦ by
      have ht_nn : 0 ≤ t := hT4_nn.trans ht
      have h01 : u 0 t + u 1 t < min (1 / 4) (m₀ / 2) := by
        have hd := hT₃ t ((le_max_right _ _).trans ((le_max_left _ _).trans ht))
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (hu_pos t ht_nn 0).le
          (hu_pos t ht_nn 1).le)] at hd
      have hns := hnorm_ge t ht_nn
      rw [hnorm_sum] at hns
      have := min_le_right (1 / 4 : ℝ) (m₀ / 2)
      linarith
    have hhi_stay : ∀ s ≥ T4, u 2 s ≤ 1 + η → ∀ t ≥ s, u 2 t ≤ 1 + η := by
      intro s hs hus t hts
      let w : ℝ → ℝ := fun r ↦ u 2 (s + r)
      have hw_cont : ContinuousOn w (Ico 0 (t - s + 1)) := fun r hr ↦
        (hdu2 (s + r) (by linarith [hT4_nn, hs, hr.1])).continuousAt.comp_continuousWithinAt
          (continuous_const.add continuous_id).continuousWithinAt
      have hw_deriv : ∀ r ∈ Ico 0 (t - s + 1),
          HasDerivWithinAt w (2 * w r * (1 - w r - (3 / 2 * u 0 (s + r) + 1 / 2 * u 1 (s + r))))
            (Ici r) r := by
        intro r hr
        have hd := (hdu2 (s + r) (by linarith [hT4_nn, hs, hr.1])).comp r
          ((hasDerivAt_id' r).const_add s)
        simpa [w, Function.comp_def, mul_one] using hd.hasDerivWithinAt
      have hnonpos : ∀ r ∈ Ico 0 (t - s + 1), 1 + η < w r →
          2 * w r * (1 - w r - (3 / 2 * u 0 (s + r) + 1 / 2 * u 1 (s + r))) ≤ 0 := by
        intro r hr hgt
        have hs0 := (hu_pos (s + r) (by linarith [hT4_nn, hs, hr.1]) 0).le
        have hs1 := (hu_pos (s + r) (by linarith [hT4_nn, hs, hr.1]) 1).le
        have hsum_nn : 0 ≤ 3 / 2 * u 0 (s + r) + 1 / 2 * u 1 (s + r) := by positivity
        have hfac : 1 - w r - (3 / 2 * u 0 (s + r) + 1 / 2 * u 1 (s + r)) ≤ 0 := by linarith
        have hw_pos : 0 ≤ w r := by linarith
        nlinarith
      have hres := le_of_hasDerivWithinAt_nonpos_of_gt hw_cont hw_deriv (by simpa [w] using hus)
        hnonpos (t - s) ⟨sub_nonneg.mpr hts, by linarith⟩
      simpa [w, add_sub_cancel] using hres
    have hlo_stay : ∀ s ≥ T4, 1 - η ≤ u 2 s → ∀ t ≥ s, 1 - η ≤ u 2 t := by
      intro s hs hus t hts
      let w : ℝ → ℝ := fun r ↦ -u 2 (s + r)
      have hw_cont : ContinuousOn w (Ico 0 (t - s + 1)) := fun r hr ↦
        (hdu2 (s + r) (by linarith [hT4_nn, hs, hr.1])).continuousAt.comp_continuousWithinAt
          (continuous_const.add continuous_id).continuousWithinAt |>.neg
      have hw_deriv : ∀ r ∈ Ico 0 (t - s + 1),
          HasDerivWithinAt w
            (-(2 * u 2 (s + r) *
              (1 - u 2 (s + r) - (3 / 2 * u 0 (s + r) + 1 / 2 * u 1 (s + r)))))
            (Ici r) r := by
        intro r hr
        have hd := (hdu2 (s + r) (by linarith [hT4_nn, hs, hr.1])).comp r
          ((hasDerivAt_id' r).const_add s)
        have hd' : HasDerivAt (fun q ↦ u 2 (s + q))
            (2 * u 2 (s + r) * (1 - u 2 (s + r) -
              (3 / 2 * u 0 (s + r) + 1 / 2 * u 1 (s + r)))) r := by
          simpa [Function.comp_def, mul_one] using hd
        exact hd'.neg.hasDerivWithinAt
      have hnonpos : ∀ r ∈ Ico 0 (t - s + 1), -(1 - η) < w r →
          -(2 * u 2 (s + r) * (1 - u 2 (s + r) -
            (3 / 2 * u 0 (s + r) + 1 / 2 * u 1 (s + r)))) ≤ 0 := by
        intro r hr hgt
        have hur : u 2 (s + r) < 1 - η := by dsimp only [w] at hgt; linarith
        have hsr : T4 ≤ s + r := by linarith [hs, hr.1]
        have hsm := hsum_small (s + r) hsr
        have hfac : 0 < 1 - u 2 (s + r) - (3 / 2 * u 0 (s + r) + 1 / 2 * u 1 (s + r)) := by
          linarith
        have hup : 0 < u 2 (s + r) := hu_pos (s + r) (hT4_nn.trans hsr) 2
        nlinarith
      have hres := le_of_hasDerivWithinAt_nonpos_of_gt hw_cont hw_deriv
        (by simpa [w] using neg_le_neg hus) hnonpos (t - s) ⟨sub_nonneg.mpr hts, by linarith⟩
      have hres' : -u 2 t ≤ -(1 - η) := by simpa [w, add_sub_cancel] using hres
      linarith
    have hex_hi : ∃ s₁ ≥ T4, u 2 s₁ ≤ 1 + η := by
      by_contra hnone
      push Not at hnone
      have hneg_slope : ∀ r ≥ T4,
          2 * η < -2 * u 2 r * (1 - u 2 r - (3 / 2 * u 0 r + 1 / 2 * u 1 r)) := by
        intro r hr
        have hur := hnone r hr
        have hs0 := (hu_pos r (hT4_nn.trans hr) 0).le
        have hs1 := (hu_pos r (hT4_nn.trans hr) 1).le
        have hsum_nn : 0 ≤ 3 / 2 * u 0 r + 1 / 2 * u 1 r := by positivity
        nlinarith
      let t_big := T4 + (u 2 T4 + 1) / (2 * η)
      have ht_gt : T4 < t_big := by
        have := hu_pos T4 hT4_nn 2
        have : 0 < (u 2 T4 + 1) / (2 * η) := by positivity
        linarith
      have hcont : ContinuousOn (u 2) (Icc T4 t_big) := fun r hr ↦
        (hdu2 r (hT4_nn.trans hr.1)).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (u 2) _ ht_gt hcont fun r hr ↦
        hdu2 r (hT4_nn.trans hr.1.le)
      have hlt_slope := hneg_slope ξ hξ.1.le
      have hslope : (u 2 t_big - u 2 T4) / (t_big - T4) < -(2 * η) := by
        rw [← hmv]
        linarith
      have hdiff_lt : u 2 t_big - u 2 T4 < -(2 * η) * (t_big - T4) :=
        (div_lt_iff₀ (sub_pos.mpr ht_gt)).mp hslope
      have hprod : -(2 * η) * (t_big - T4) = -(u 2 T4 + 1) := by
        dsimp only [t_big]
        field_simp [hη.ne']
        ring
      have := hnone t_big ht_gt.le
      linarith
    obtain ⟨s₁, hs₁_ge, hs₁_hi⟩ := hex_hi
    have hlo_exists : ∃ s₂ ≥ s₁, 1 - η ≤ u 2 s₂ := by
      by_contra hnone
      push Not at hnone
      let m2 : ℝ := min (1 / 4) (m₀ / 2)
      have hm2_pos : 0 < m2 := lt_min (by norm_num) (half_pos hm₀_pos)
      have hpos_slope : ∀ r ≥ s₁, m2 * η <
          2 * u 2 r * (1 - u 2 r - (3 / 2 * u 0 r + 1 / 2 * u 1 r)) := by
        intro r hr
        have hur := hnone r hr
        have hlb := hu2_lb r (hs₁_ge.trans hr)
        have hsm := hsum_small r (hs₁_ge.trans hr)
        have hfac : η / 2 < 1 - u 2 r - (3 / 2 * u 0 r + 1 / 2 * u 1 r) := by linarith
        have hu2r_pos : 0 < u 2 r := hu_pos r (hT4_nn.trans (hs₁_ge.trans hr)) 2
        have hprod : m2 * (η / 2) < u 2 r * (1 - u 2 r - (3 / 2 * u 0 r + 1 / 2 * u 1 r)) :=
          mul_lt_mul' hlb hfac (by positivity) hu2r_pos
        linarith
      let t_big := s₁ + 2 / (m2 * η)
      have ht_gt : s₁ < t_big := by
        have : 0 < 2 / (m2 * η) := by positivity
        linarith
      have hcont : ContinuousOn (u 2) (Icc s₁ t_big) := fun r hr ↦
        (hdu2 r (hT4_nn.trans (hs₁_ge.trans hr.1))).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (u 2) _ ht_gt hcont fun r hr ↦
        hdu2 r (hT4_nn.trans (hs₁_ge.trans hr.1.le))
      have hgt_slope := hpos_slope ξ hξ.1.le
      have hslope : m2 * η < (u 2 t_big - u 2 s₁) / (t_big - s₁) := by rw [← hmv]; exact hgt_slope
      have hdiff_gt : m2 * η * (t_big - s₁) < u 2 t_big - u 2 s₁ :=
        (lt_div_iff₀ (sub_pos.mpr ht_gt)).mp hslope
      have hprod : m2 * η * (t_big - s₁) = 2 := by
        dsimp only [t_big]
        field_simp [hm2_pos.ne', hη.ne']
        ring
      have hu2_s1_pos : 0 < u 2 s₁ := hu_pos s₁ (hT4_nn.trans hs₁_ge) 2
      have := hnone t_big ht_gt.le
      linarith
    obtain ⟨s₂, hs₂_ge, hs₂_lo⟩ := hlo_exists
    rw [eventually_atTop]
    refine ⟨s₂, fun t ht ↦ ?_⟩
    have hhi : u 2 t ≤ 1 + η := hhi_stay s₁ hs₁_ge hs₁_hi t (hs₂_ge.trans ht)
    have hlo : 1 - η ≤ u 2 t := hlo_stay s₂ (hs₁_ge.trans hs₂_ge) hs₂_lo t ht
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left (ε / 2) (1 / 4)]
  have hpi : Tendsto (fun t i ↦ X t i) atTop (𝓝 (fun i : Fin 3 ↦ basisVec 2 i)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · have hsq : Tendsto (fun t ↦ Real.sqrt (u 0 t)) atTop (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hu0_lim
      rw [Real.sqrt_zero] at hsq
      have hsim : (fun t ↦ Real.sqrt (u 0 t)) =ᶠ[atTop] (fun t ↦ X t 0) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact Real.sqrt_sq (hpos t (hIci ht) 0).le
      simpa using hsq.congr' hsim
    · have hsq : Tendsto (fun t ↦ Real.sqrt (u 1 t)) atTop (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hu1_lim
      rw [Real.sqrt_zero] at hsq
      have hsim : (fun t ↦ Real.sqrt (u 1 t)) =ᶠ[atTop] (fun t ↦ X t 1) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact Real.sqrt_sq (hpos t (hIci ht) 1).le
      simpa using hsq.congr' hsim
    · have hsq : Tendsto (fun t ↦ Real.sqrt (u 2 t)) atTop (𝓝 (Real.sqrt 1)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hu2_lim
      rw [Real.sqrt_one] at hsq
      have hsim : (fun t ↦ Real.sqrt (u 2 t)) =ᶠ[atTop] (fun t ↦ X t 2) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact Real.sqrt_sq (hpos t (hIci ht) 2).le
      simpa using hsq.congr' hsim
  exact (@PiLp.continuous_toLp 2 (Fin 3) (fun _ ↦ ℝ) _).continuousAt.tendsto.comp hpi

/-- **Global transitivity along length-2 paths (`paper1_revision.tex:204-211, 232, 302, 351`)**:
for the oriented `Fin 3` path digraph `errataPath3Digraph` (`0 → 1 → 2`, `¬ Adj 0 2`) and
`errataPath3Mat` (which satisfies `IsSimplexCoeff`), every `δ > 0` admits a point
`x₀ ∈ B_δ(basisVec 0) ∩ (0, ∞)^3` whose maximal trajectory converges to `basisVec 2` as
`t → +∞`, yielding `HasExcitableConn (simplexVF errataPath3Mat) δ {basisVec 0} {basisVec 2}` and
refuting global `IsExcitableRealization`. -/
theorem erratum3_simplexVF_global_transitivity {δ : ℝ} (hδ : 0 < δ) :
    errataPath3Digraph.IsOriented ∧
      IsSimplexCoeff errataPath3Digraph errataPath3Mat ∧
      ¬ errataPath3Digraph.Adj 0 2 ∧
      HasExcitableConn (simplexVF errataPath3Mat) δ {basisVec 0} {basisVec 2} ∧
      ¬ IsExcitableRealization (simplexVF errataPath3Mat) δ errataPath3Digraph
          (fun i ↦ {basisVec i}) := by
  let η : ℝ := min (δ / 4) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ 1 / 4 := min_le_right _ _
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, η, η]
  have hx₀_dist : dist x₀ (basisVec 0) < δ := by
    have hsq : dist x₀ (basisVec 0) ^ 2 = 2 * η ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [x₀, Real.norm_eq_abs, sq_abs]
      ring
    have hlt : dist x₀ (basisVec 0) ^ 2 < δ ^ 2 := by
      rw [hsq]
      have hη_sq : η ^ 2 ≤ (δ / 4) ^ 2 := sq_le_sq' (by linarith) (min_le_left _ _)
      nlinarith [sq_pos_of_pos hδ]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le hlt
  have hx₀_norm : ‖x₀‖ ^ 2 ≤ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [x₀, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    nlinarith
  obtain ⟨J, X, hX_max, hX0, hIci, hnorm⟩ := errataPath3_globalForward hx₀_norm
  have hpos0 : ∀ i : Fin 3, 0 < X 0 i := fun i ↦ by
    rw [hX0]
    fin_cases i <;> simp [x₀, hη]
  have hX_top : Tendsto X atTop (𝓝 (basisVec 2)) :=
    errataPath3_tendsto_basisVec2 hX_max.1 hIci hpos0 hnorm
  have hconn : HasExcitableConn (simplexVF errataPath3Mat) δ {basisVec 0} {basisVec 2} := by
    refine ⟨J, X, hX_max, ?_, ⟨basisVec 2, ?_⟩, ?_⟩
    · simpa [Metric.mem_thickening_iff, hX0] using hx₀_dist
    · rw [trajOmegaLimit_of_Ici_subset hIci, mem_omegaLimit_singleton_iff_mapClusterPt]
      exact hX_top.mapClusterPt
    · rw [trajOmegaLimit_of_Ici_subset hIci]
      intro z hz
      rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hz
      rw [mem_singleton_iff]
      by_contra hne
      obtain ⟨U, V, hUo, hVo, hzU, h2V, hdisj⟩ := t2_separation hne
      have hfreq := (mapClusterPt_iff_frequently.mp hz) U (hUo.mem_nhds hzU)
      have hev := hX_top.eventually (hVo.mem_nhds h2V)
      obtain ⟨t, htV, htU⟩ := (hev.and_frequently hfreq).exists
      exact hdisj.notMem_of_mem_left htU htV
  refine ⟨errataPath3Digraph_isOriented, errataPath3Mat_isSimplexCoeff,
    by simp, hconn, fun hreal ↦ ?_⟩
  have hadj : errataPath3Digraph.Adj 0 2 := (hreal.2.2 0 2 (by decide)).mp hconn
  simp at hadj

/-- **Global transitivity lifted to the hierarchical system
(`paper1_revision.tex:243-250, 302, 351`)**:
taking `Γ = errataPath3Digraph` and `a = errataPath3Mat`, every `δ > 0` admits a trajectory of
`simplexSimplexVF errataPath3Mat α ε` in `HierSpace 3 n` realizing `[Nset 0 → Nset 2]_δ`
despite `¬ Γ.Adj 0 2`, refuting global `IsExcitableHierarchicalRealization`. -/
theorem erratum3_hierarchical_global_transitivity
    {n : Fin 3 → ℕ} (hn : ∀ j, 0 < n j)
    {α : ∀ j : Fin 3, Matrix (Fin (n j)) (Fin (n j)) ℝ} (hα : ∀ j i, α j i i = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (G : ∀ j : Fin 3, Digraph (Fin (n j))) (S : ∀ j : Fin 3, Fin (n j) → Set (HierSpace 3 n))
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ IsExcitableHierarchicalRealization (simplexSimplexVF errataPath3Mat α ε) δ
        G errataPath3Digraph S (subNetwork errataPath3Mat α ε 1 1 1) := by
  intro hhier
  let j : Fin 3 := 0
  let k : Fin 3 := 2
  let i₀ : Fin (n 0) := ⟨0, hn 0⟩
  let m₀ : Fin (n 2) := ⟨0, hn 2⟩
  let η : ℝ := min (δ / 4) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  let x₀_sup : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, η, η]
  have hx₀_sup_norm : ‖x₀_sup‖ ^ 2 ≤ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [x₀_sup, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hη_le : η ≤ 1 / 4 := min_le_right _ _
    nlinarith
  obtain ⟨J₀, X, hX_max, hX0, hIci_X, hnorm_X⟩ := errataPath3_globalForward hx₀_sup_norm
  have hpos0 : ∀ l : Fin 3, 0 < X 0 l := fun l ↦ by
    rw [hX0]
    fin_cases l <;> simp [x₀_sup, hη]
  have hX_top : Tendsto X atTop (𝓝 (basisVec 2)) :=
    errataPath3_tendsto_basisVec2 hX_max.1 hIci_X hpos0 hnorm_X
  have hX0_dist : dist (X 0) (basisVec 0) < δ / 2 := by
    have hsq : dist (X 0) (basisVec 0) ^ 2 = 2 * η ^ 2 := by
      rw [hX0, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [x₀_sup, Real.norm_eq_abs, sq_abs]
      ring
    have hlt : dist (X 0) (basisVec 0) ^ 2 < (δ / 2) ^ 2 := by
      rw [hsq]
      have hη_sq : η ^ 2 ≤ (δ / 4) ^ 2 := sq_le_sq' (by linarith) (min_le_left _ _)
      nlinarith [sq_pos_of_pos hδ]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt
  have hX_deriv : ∀ t ≥ 0, HasDerivAt X ((1 : ℝ) • simplexVF errataPath3Mat (X t)) t := by
    intro t ht
    simpa using hX_max.1.2.2.2 t (hIci_X ht)
  have hconn : HasExcitableConn (simplexSimplexVF errataPath3Mat α ε) δ
      (subNetwork errataPath3Mat α ε 1 1 1 0)
      (subNetwork errataPath3Mat α ε 1 1 1 2) := by
    change HasExcitableConn (simplexSimplexAdaptedVF errataPath3Mat α ε 1 1 1) δ
      (subNetwork errataPath3Mat α ε 1 1 1 0)
      (subNetwork errataPath3Mat α ε 1 1 1 2)
    exact simplexSimplexAdaptedVF_excitableConn_of_super hα hε0 hε2 one_pos one_pos
      (by decide) i₀ m₀ hδ hX_deriv hX_top hX0_dist
  have hadj : errataPath3Digraph.Adj 0 2 := (hhier.2.2.2 0 2 (by decide)).mp hconn
  simp at hadj

/-- Global `IsHeteroclinicRealization` does not imply global `IsExcitableRealization`:
on `errataPath3Digraph` (`0 → 1 → 2`) and `errataPath3Mat`, `simplexVF errataPath3Mat` realizes
`errataPath3Digraph` globally as a heteroclinic network on `{basisVec i}`, whereas global
`IsExcitableRealization` fails for every `δ > 0`. -/
theorem erratum3_heteroclinic_not_implies_excitable {δ : ℝ} (hδ : 0 < δ) :
    IsHeteroclinicRealization (simplexVF errataPath3Mat) errataPath3Digraph
        (fun i ↦ {basisVec i}) ∧
      ¬ IsExcitableRealization (simplexVF errataPath3Mat) δ errataPath3Digraph
          (fun i ↦ {basisVec i}) :=
  ⟨simplexVF_realizes_heteroclinic_of_isSimplexCoeff errataPath3Digraph_isOriented
      errataPath3Mat_isSimplexCoeff,
    (erratum3_simplexVF_global_transitivity hδ).2.2.2.2⟩

/-- Joint non-vacuity and two-plane realization vs. global non-realization witness for
`erratum3_hierarchical_global_transitivity`: on `N = 3`, `n = ![2, 2, 2]`, `Γ = errataPath3Digraph`,
`G = fun _ ↦ errataTwoEdgeDigraph`, `a = errataPath3Mat`, `α = fun _ ↦ errataTwoEdgeMat`,
and `ε = 0.2`, all standing hypotheses of `thm:simplex_simplex` hold (including
`0 < 0.2 < √2 / 2 < 2`), two-plane hierarchical realization (`IsHierarchicalTwoPlaneRealization`)
holds, and global `IsExcitableHierarchicalRealization` fails for every `δ > 0`. -/
theorem erratum3_hierarchical_nonvacuous_witness :
    let n : Fin 3 → ℕ := fun _ ↦ 2
    let G : ∀ _ : Fin 3, Digraph (Fin 2) := fun _ ↦ errataTwoEdgeDigraph
    let α : ∀ _ : Fin 3, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ errataTwoEdgeMat
    (∀ j, 0 < n j) ∧
      errataPath3Digraph.IsOriented ∧
      (∀ j, (G j).IsOriented) ∧
      IsSimplexCoeff errataPath3Digraph errataPath3Mat ∧
      (∀ j, IsSimplexCoeff (G j) (α j)) ∧
      (0 : ℝ) < 0.2 ∧ (0.2 : ℝ) < Real.sqrt 2 / 2 ∧ (0.2 : ℝ) < 2 ∧
      IsHierarchicalTwoPlaneRealization (simplexSimplexVF errataPath3Mat α 0.2)
        errataPath3Digraph G (subEqSet (N := 3) (n := n))
        (subNetwork errataPath3Mat α 0.2 1 1 1) ∧
      ∀ {δ : ℝ}, 0 < δ →
        ¬ IsExcitableHierarchicalRealization (simplexSimplexVF errataPath3Mat α 0.2) δ
            G errataPath3Digraph (subEqSet (N := 3) (n := n))
            (subNetwork errataPath3Mat α 0.2 1 1 1) := by
  intro n G α
  have hα : ∀ j, IsSimplexCoeff (G j) (α j) := fun _ ↦ errataTwoEdgeMat_isSimplexCoeff
  refine ⟨fun _ ↦ by norm_num, errataPath3Digraph_isOriented,
    fun _ ↦ errataTwoEdgeDigraph_isOriented, errataPath3Mat_isSimplexCoeff, hα,
    ex1_eps_bounds.1, ex1_eps_bounds.2.2.1, ex1_eps_bounds.2.2.2, ?_, ?_⟩
  · exact simplexSimplexVF_realizes_hierarchical (fun _ ↦ by norm_num)
      errataPath3Digraph_isOriented (fun _ ↦ errataTwoEdgeDigraph_isOriented)
      errataPath3Mat_isSimplexCoeff hα ex1_eps_bounds.1 ex1_eps_bounds.2.2.2
  · intro δ hδ
    exact erratum3_hierarchical_global_transitivity (n := n) (fun _ ↦ by norm_num)
      (fun j ↦ (hα j).1) ex1_eps_bounds.1 ex1_eps_bounds.2.2.2 G
      (subEqSet (N := 3) (n := n)) hδ

end Erratum3GlobalTransitivity

end Papers.arxiv_2603_06157
