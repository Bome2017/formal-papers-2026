module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Draisma, Linda Hoyer, Irem Portakal,
   "On the dimensions of correlated equilibrium polytopes of generic games", arXiv:2608.04924,
   https://arxiv.org/abs/2608.04924. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04924.Basic
public import Papers.arxiv_2608_04924.Subgames
public import Papers.arxiv_2608_04924.Genericity
public import Papers.arxiv_2608_04924.Balancing
public import Papers.arxiv_2608_04924.SliceRank
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked `3 × 3` Examples (`Example 3.4` and `Example 3.14`)

Formalizes the `3 × 3` worked examples from Section 3 of Jan Draisma, Linda Hoyer, and Irem
Portakal, *"On the dimensions of correlated equilibrium polytopes of generic games"*
(`arXiv:2608.04924`, CC BY 4.0), including the full-dimensionality witness, unique totally mixed
Nash equilibrium and interior vertex, rank-4 balanced boundary point, and the `3 × 3` balancing
and strict-interior example.

## Main declarations

- `Papers.arxiv_2608_04924.ex33Game`, `Papers.arxiv_2608_04924.ex33StrictInterior`,
  `Papers.arxiv_2608_04924.isFullDimCorrelatedPolytope_ex33Game`:
  the `3 × 3` game and strict interior correlated equilibrium witnessing `dim = 8`.
- `Papers.arxiv_2608_04924.ex33NashSimplex`, `Papers.arxiv_2608_04924.ex33Nash`,
  `Papers.arxiv_2608_04924.ex33Nash_pos`, `Papers.arxiv_2608_04924.ex33Nash_mem_extremePoints`,
  `Papers.arxiv_2608_04924.ex33Nash_isMixedNashEquilibrium`,
  `Papers.arxiv_2608_04924.ex33Nash_unique_totallyMixed`,
  `Papers.arxiv_2608_04924.ex33Nash_isBalanced`:
  the unique totally mixed Nash equilibrium and interior vertex of `ex33Game`.
- `Papers.arxiv_2608_04924.ex33BalancedPoint`,
  `Papers.arxiv_2608_04924.ex33EdgePt₁`, `Papers.arxiv_2608_04924.ex33EdgePt₂`,
  `Papers.arxiv_2608_04924.ex33BalancedPoint_eq_convex_comb`,
  `Papers.arxiv_2608_04924.ex33BalancedPoint_sliceCond_mem_bestResponseRegion_iff`,
  `Papers.arxiv_2608_04924.ex33BalancedPoint_sliceRank_eq_4`,
  `Papers.arxiv_2608_04924.ex33BalancedPoint_isBalanced`:
  the rank-4 balanced boundary correlated equilibrium of `ex33Game` and its best-response
  characterization.
- `Papers.arxiv_2608_04924.ex314_q`, `Papers.arxiv_2608_04924.ex314Hyperplane`,
  `Papers.arxiv_2608_04924.ex314PerturbedGame`, `Papers.arxiv_2608_04924.ex314_p_prime`,
  `Papers.arxiv_2608_04924.ex314_q_eq_convex_comb`,
  `Papers.arxiv_2608_04924.ex314_q_bestResponseRegion_mem_and_notMem`,
  `Papers.arxiv_2608_04924.ex314_q_sliceRank_eq_6`,
  `Papers.arxiv_2608_04924.not_isBalanced_ex33Game_ex314_q`,
  `Papers.arxiv_2608_04924.ex314Hyperplane_separates`,
  `Papers.arxiv_2608_04924.isBalanced_ex314Perturbed_q`,
  `Papers.arxiv_2608_04924.ex314_p_prime_eq_convex_comb`,
  `Papers.arxiv_2608_04924.isFullDimCorrelatedPolytope_ex314Perturbed`:
  subgame decompositions, balancing perturbation, and strict-interior witness for `Example 3.14`.

## Source correspondence

In `arXiv_version.tex`:
- Section 3 (`Example 3.4` / `\label{ex: 3x3 game balanced point}`, lines 317–338): `ex33Game`,
  `ex33StrictInterior`, `ex33NashSimplex`, `ex33Nash`, `ex33Nash_pos`,
  `ex33Nash_mem_extremePoints`, `ex33Nash_unique_totallyMixed`, `ex33BalancedPoint`,
  `ex33EdgePt₁`, `ex33EdgePt₂`, `ex33BalancedPoint_eq_convex_comb`,
  `ex33BalancedPoint_sliceCond_mem_bestResponseRegion_iff`.
- Section 3 (`Example 3.14` & `FigBalancing`, lines 752–877): `ex314Subgame12`, `ex314Nash12`,
  `ex314Subgame21`, `ex314Nash21`, `ex314_q`, `ex314_q_eq_convex_comb`,
  `ex314_q_bestResponseRegion_mem_and_notMem`, `ex314_q_sliceRank_eq_6`,
  `not_isBalanced_ex33Game_ex314_q`, `ex314Hyperplane`, `ex314Hyperplane_separates`,
  `ex314PerturbedGame`, `isBalanced_ex314Perturbed_q`, `ex314Subgame10`, `ex314Nash10`,
  `ex314Subgame22`, `ex314Nash22`, `ex314_p_prime`, `ex314_p_prime_eq_convex_comb`,
  `isFullDimCorrelatedPolytope_ex314Perturbed`.

## Formalization Notes

- In `arXiv_version.tex` line 336 (`Example 3.4`), `p_{-1,k} \in \mathcal{C}^{X^{(1)}}_\ell`
  and `p_{-2,k} \in \mathcal{C}^{X^{(1)}}_\ell` are minor typos for normalized conditional slices
  `\pi_{-1,k}(p) \in \mathcal{C}^{X^{(1)}}_\ell` and `\pi_{-2,k}(p) \in \mathcal{C}^{X^{(2)}}_\ell`
  (`k, \ell \in \{2, 3\}`), formalized precisely in
  `ex33BalancedPoint_sliceCond_mem_bestResponseRegion_iff`.
- In `arXiv_version.tex` line 859 (`Example 3.14`), the perturbed game `ex314PerturbedGame` does
  not preserve all maximal minor signs of `ex33Game`; see
  `not_sameSignPattern_ex33Game_ex314PerturbedGame` in `ErrataCounterexamples.lean` and
  `README.md#formalization-notes`. Full-dimensionality of `correlatedPolytope ex33Game` holds
  directly via `isFullDimCorrelatedPolytope_ex33Game`.
-/

public section

namespace Papers.arxiv_2608_04924

open scoped BigOperators Matrix

section ThreeByThreeHelpers

private def otherFinEquiv3 (i : Fin 2) :
    Fin 3 ≃ OtherStrategies (fun _ : Fin 2 ↦ Fin 3) i where
  toFun c _ := c
  invFun a := if hi : i = 0 then a ⟨1, by simp [hi]⟩ else a ⟨0, fun h ↦ hi h.symm⟩
  left_inv c := by split_ifs <;> rfl
  right_inv a := by
    ext ⟨j, hj⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hj
    · rfl
    · rfl
    · exact absurd rfl hj

private lemma combineAction_otherFinEquiv3 (k c : Fin 3) :
    combineAction (0 : Fin 2) k (otherFinEquiv3 0 c) = ![k, c] ∧
      combineAction (1 : Fin 2) k (otherFinEquiv3 1 c) = ![c, k] := by
  constructor <;> ext j <;> fin_cases j <;> simp [otherFinEquiv3]

private lemma sum_otherStrategies_fin3 (i : Fin 2)
    (f : OtherStrategies (fun _ : Fin 2 ↦ Fin 3) i → ℝ) :
    ∑ a, f a = ∑ c : Fin 3, f (otherFinEquiv3 i c) :=
  (Fintype.sum_equiv (otherFinEquiv3 i) _ f (fun _ ↦ rfl)).symm

private lemma sum_fin2_3 (f : (Fin 2 → Fin 3) → ℝ) :
    ∑ a : Fin 2 → Fin 3, f a = ∑ i : Fin 3, ∑ j : Fin 3, f ![i, j] := by
  let e : Fin 3 × Fin 3 ≃ (Fin 2 → Fin 3) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun a ↦ (a 0, a 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun a ↦ by ext j; fin_cases j <;> rfl }
  rw [← Fintype.sum_equiv e (fun p ↦ f ![p.1, p.2]) f (fun _ ↦ rfl), Fintype.sum_prod_type]

private lemma incentiveForm_fin2_zero3 (X : Fin 2 → (Fin 2 → Fin 3) → ℝ)
    (p : (Fin 2 → Fin 3) → ℝ) (k l : Fin 3) :
    incentiveForm X 0 k l (tensorSlice p 0 k) =
      ∑ c : Fin 3, (X 0 ![k, c] - X 0 ![l, c]) * p ![k, c] := by
  rw [incentiveForm_apply, sum_otherStrategies_fin3]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [tensorSlice_apply, (combineAction_otherFinEquiv3 k c).1, (combineAction_otherFinEquiv3 l c).1]

private lemma incentiveForm_fin2_one3 (X : Fin 2 → (Fin 2 → Fin 3) → ℝ)
    (p : (Fin 2 → Fin 3) → ℝ) (k l : Fin 3) :
    incentiveForm X 1 k l (tensorSlice p 1 k) =
      ∑ c : Fin 3, (X 1 ![c, k] - X 1 ![c, l]) * p ![c, k] := by
  rw [incentiveForm_apply, sum_otherStrategies_fin3]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [tensorSlice_apply, (combineAction_otherFinEquiv3 k c).2, (combineAction_otherFinEquiv3 l c).2]

private lemma tensorSlice_fin2_apply3 (p : (Fin 2 → Fin 3) → ℝ) (k c : Fin 3) :
    tensorSlice p 0 k (otherFinEquiv3 0 c) = p ![k, c] ∧
      tensorSlice p 1 k (otherFinEquiv3 1 c) = p ![c, k] := by
  rw [tensorSlice_apply, tensorSlice_apply, (combineAction_otherFinEquiv3 k c).1,
    (combineAction_otherFinEquiv3 k c).2]
  exact ⟨rfl, rfl⟩

private lemma sliceCond_fin2_eval3 (p : (Fin 2 → Fin 3) → ℝ) (i : Fin 2) (k c : Fin 3) :
    sliceCond p i k (otherFinEquiv3 i c) =
      if (∑ b : Fin 3, tensorSlice p i k (otherFinEquiv3 i b)) = 0 then 0
      else tensorSlice p i k (otherFinEquiv3 i c) /
        ∑ b : Fin 3, tensorSlice p i k (otherFinEquiv3 i b) := by
  rw [sliceCond_apply, sum_otherStrategies_fin3]

private noncomputable def mkSimplex3 (v : Fin 3 → ℝ) (hnn : ∀ i, 0 ≤ v i)
    (htot : ∑ i : Fin 3, v i = 1) : Convexity.StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm v
  nonneg i := by simpa using hnn i
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simpa [Fin.sum_univ_three] using htot

private lemma mkSimplex3_apply (v : Fin 3 → ℝ) (hnn : ∀ i, 0 ≤ v i)
    (htot : ∑ i : Fin 3, v i = 1) (i : Fin 3) :
    (mkSimplex3 v hnn htot).weights i = v i := by
  simp [mkSimplex3]

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  fin_cases i <;> [exact h0; exact h1; exact h2]

private lemma forall_fin3_2 {P : Fin 3 → Fin 3 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2)
    (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2)
    (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) (i j : Fin 3) : P i j := by
  fin_cases i <;> fin_cases j <;> assumption

private lemma forall_fin3_vec {P : (Fin 2 → Fin 3) → Prop}
    (h00 : P ![0, 0]) (h01 : P ![0, 1]) (h02 : P ![0, 2])
    (h10 : P ![1, 0]) (h11 : P ![1, 1]) (h12 : P ![1, 2])
    (h20 : P ![2, 0]) (h21 : P ![2, 1]) (h22 : P ![2, 2])
    (a : Fin 2 → Fin 3) : P a := by
  have ha : a = ![a 0, a 1] := by ext j; fin_cases j <;> rfl
  rw [ha]
  exact forall_fin3_2 (P := fun x y ↦ P ![x, y]) h00 h01 h02 h10 h11 h12 h20 h21 h22 (a 0) (a 1)

private lemma forall_fin2_fin3 {P : Fin 2 → Fin 3 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2)
    (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2) (i : Fin 2) (k : Fin 3) : P i k := by
  fin_cases i <;> fin_cases k <;> assumption

private lemma forall_fin2_fin3_offdiag {P : Fin 2 → Fin 3 → Fin 3 → Prop}
    (hdiag : ∀ i k, P i k k)
    (h001 : P 0 0 1) (h002 : P 0 0 2) (h010 : P 0 1 0)
    (h012 : P 0 1 2) (h020 : P 0 2 0) (h021 : P 0 2 1)
    (h101 : P 1 0 1) (h102 : P 1 0 2) (h110 : P 1 1 0)
    (h112 : P 1 1 2) (h120 : P 1 2 0) (h121 : P 1 2 1)
    (i : Fin 2) (k l : Fin 3) : P i k l := by
  fin_cases i <;> fin_cases k <;> fin_cases l
  · exact hdiag 0 0
  · exact h001
  · exact h002
  · exact h010
  · exact hdiag 0 1
  · exact h012
  · exact h020
  · exact h021
  · exact hdiag 0 2
  · exact hdiag 1 0
  · exact h101
  · exact h102
  · exact h110
  · exact hdiag 1 1
  · exact h112
  · exact h120
  · exact h121
  · exact hdiag 1 2

end ThreeByThreeHelpers

/-! ### 1. `Example 3.4`: The `3 × 3` Game, Totally Mixed Nash Equilibrium, and Balanced Point -/

section Example34

/-- The `3 × 3` bimatrix payoff tensor of `Example 3.4`. -/
def ex33Game : Fin 2 → (Fin 2 → Fin 3) → ℝ
  | 0, a => ![![10, 15, 11], ![5, 4, 19], ![18, 9, 13]] (a 0) (a 1)
  | 1, a => ![![12, 10, 13], ![9, 15, 8], ![18, 17, 10]] (a 0) (a 1)

@[simp]
theorem ex33Game_zero (a : Fin 2 → Fin 3) :
    ex33Game 0 a = ![![10, 15, 11], ![5, 4, 19], ![18, 9, 13]] (a 0) (a 1) := by
  rfl

@[simp]
theorem ex33Game_one (a : Fin 2 → Fin 3) :
    ex33Game 1 a = ![![12, 10, 13], ![9, 15, 8], ![18, 17, 10]] (a 0) (a 1) := by
  rfl

/-- Strict-interior correlated equilibrium `(1/197) * [[16,47,74],[4,17,27],[4,4,4]]` for
`ex33Game`. -/
noncomputable def ex33StrictInterior : (Fin 2 → Fin 3) → ℝ :=
  fun a ↦ (1 / 197 : ℝ) * ![![16, 47, 74], ![4, 17, 27], ![4, 4, 4]] (a 0) (a 1)

private lemma ex33StrictInterior_pos : ∀ a, 0 < ex33StrictInterior a := by
  refine forall_fin3_vec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [ex33StrictInterior, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]; norm_num)

/-- The correlated equilibrium polytope of `ex33Game` is full-dimensional (`dim = 8`). -/
theorem isFullDimCorrelatedPolytope_ex33Game : IsFullDimCorrelatedPolytope ex33Game := by
  refine isFullDim_of_strict_interior (p := ex33StrictInterior) ?_ ex33StrictInterior_pos ?_
  · rw [mem_correlatedPolytope_iff, mem_simplexWeights_iff]
    refine ⟨⟨fun a ↦ (ex33StrictInterior_pos a).le, ?_⟩, ?_⟩
    · rw [sum_fin2_3]; simp [ex33StrictInterior, Fin.sum_univ_three]; norm_num
    · refine forall_fin2_fin3_offdiag (fun i k ↦ by rw [incentiveForm_self])
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals first
        | (rw [incentiveForm_fin2_zero3]; simp only [Fin.sum_univ_three, ex33Game,
            ex33StrictInterior, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two]; norm_num)
        | (rw [incentiveForm_fin2_one3]; simp only [Fin.sum_univ_three, ex33Game,
            ex33StrictInterior, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two]; norm_num)
  · refine forall_fin2_fin3_offdiag (fun _ _ h ↦ absurd rfl h)
        (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
        (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
    all_goals first
      | (rw [incentiveForm_fin2_zero3]; simp only [Fin.sum_univ_three, ex33Game,
          ex33StrictInterior, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]; norm_num)
      | (rw [incentiveForm_fin2_one3]; simp only [Fin.sum_univ_three, ex33Game,
          ex33StrictInterior, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]; norm_num)

/-- The mixed-strategy profile `(7/10, 17/70, 2/35)` and `(13/109, 37/109, 59/109)` on
`Fin 2 → Convexity.StdSimplex ℝ (Fin 3)`. -/
noncomputable def ex33NashSimplex : Fin 2 → Convexity.StdSimplex ℝ (Fin 3)
  | 0 => mkSimplex3 ![7 / 10, 17 / 70, 2 / 35]
      (forall_fin3 (by norm_num) (by norm_num) (by norm_num))
      (by simp [Fin.sum_univ_three]; norm_num)
  | 1 => mkSimplex3 ![13 / 109, 37 / 109, 59 / 109]
      (forall_fin3 (by norm_num) (by norm_num) (by norm_num))
      (by simp [Fin.sum_univ_three]; norm_num)

/-- Rank-one product distribution of the totally mixed Nash equilibrium `ex33NashSimplex`. -/
noncomputable def ex33Nash : (Fin 2 → Fin 3) → ℝ :=
  productTensor fun i ↦ (⇑(ex33NashSimplex i).weights : Fin 3 → ℝ)

/-- Every entry of `ex33Nash` is strictly positive (`ex33Nash` lies in the interior of
$\Delta_8$). -/
theorem ex33Nash_pos : ∀ a, 0 < ex33Nash a := by
  refine forall_fin3_vec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [ex33Nash, productTensor_apply, Fin.prod_univ_two, ex33NashSimplex,
      mkSimplex3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)

/-- `ex33NashSimplex` is a mixed-strategy Nash equilibrium of `ex33Game`. -/
theorem ex33Nash_isMixedNashEquilibrium :
    GameTheory.IsMixedNashEquilibrium ex33Game ex33NashSimplex := by
  rw [isMixedNashEquilibrium_iff_productTensor_mem_correlatedPolytope, mem_correlatedPolytope_iff]
  refine ⟨productTensor_mem_simplexWeights fun i ↦
      simplexWeights_def (Fin 3) ▸ ⟨ex33NashSimplex i, rfl⟩, ?_⟩
  refine forall_fin2_fin3_offdiag (fun i k ↦ by rw [incentiveForm_self])
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (rw [incentiveForm_fin2_zero3]; simp only [Fin.sum_univ_three, ex33Game, productTensor_apply,
        Fin.prod_univ_two, ex33NashSimplex, mkSimplex3_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)
    | (rw [incentiveForm_fin2_one3]; simp only [Fin.sum_univ_three, ex33Game, productTensor_apply,
        Fin.prod_univ_two, ex33NashSimplex, mkSimplex3_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)

private lemma stdSimplex_mem_simplexWeights {X : Type*} (μ : Convexity.StdSimplex ℝ X) :
    (⇑μ.weights : X → ℝ) ∈ simplexWeights X :=
  simplexWeights_def X ▸ ⟨μ, rfl⟩

private lemma ex33_eq_ex33Nash_of_incentiveForm_eq_zero {x : (Fin 2 → Fin 3) → ℝ}
    (hsum : ∑ a : Fin 2 → Fin 3, x a = 1)
    (h001 : incentiveForm ex33Game 0 0 1 (tensorSlice x 0 0) = 0)
    (h002 : incentiveForm ex33Game 0 0 2 (tensorSlice x 0 0) = 0)
    (h010 : incentiveForm ex33Game 0 1 0 (tensorSlice x 0 1) = 0)
    (h012 : incentiveForm ex33Game 0 1 2 (tensorSlice x 0 1) = 0)
    (h020 : incentiveForm ex33Game 0 2 0 (tensorSlice x 0 2) = 0)
    (h021 : incentiveForm ex33Game 0 2 1 (tensorSlice x 0 2) = 0)
    (h101 : incentiveForm ex33Game 1 0 1 (tensorSlice x 1 0) = 0)
    (h102 : incentiveForm ex33Game 1 0 2 (tensorSlice x 1 0) = 0) :
    x = ex33Nash := by
  rw [sum_fin2_3] at hsum
  rw [incentiveForm_fin2_zero3] at h001 h002 h010 h012 h020 h021
  rw [incentiveForm_fin2_one3] at h101 h102
  simp [Fin.sum_univ_three, ex33Game] at hsum h001 h002 h010 h012 h020 h021 h101 h102
  refine funext (forall_fin3_vec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    (simp [ex33Nash, productTensor_apply, Fin.prod_univ_two, ex33NashSimplex, mkSimplex3_apply]
     linarith)

/-- `ex33Nash` is a vertex (extreme point) of `correlatedPolytope ex33Game`. -/
theorem ex33Nash_mem_extremePoints :
    ex33Nash ∈ (correlatedPolytope ex33Game).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨isMixedNashEquilibrium_iff_productTensor_mem_correlatedPolytope.mp
      ex33Nash_isMixedNashEquilibrium, ?_⟩
  rintro x hx y hy ⟨a, b, ha, hb, _, hxy⟩
  have hnash_zero : ∀ i (k l : Fin 3),
      incentiveForm ex33Game i k l (tensorSlice ex33Nash i k) = 0 := by
    refine forall_fin2_fin3_offdiag (fun i k ↦ by rw [incentiveForm_self])
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [incentiveForm_fin2_zero3]; simp only [Fin.sum_univ_three, ex33Game, ex33Nash,
          productTensor_apply, Fin.prod_univ_two, ex33NashSimplex, mkSimplex3_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)
      | (rw [incentiveForm_fin2_one3]; simp only [Fin.sum_univ_three, ex33Game, ex33Nash,
          productTensor_apply, Fin.prod_univ_two, ex33NashSimplex, mkSimplex3_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)
  have hx_zero : ∀ i (k l : Fin 3),
      incentiveForm ex33Game i k l (tensorSlice x i k) = 0 := by
    intro i k l
    have hnx := (mem_correlatedPolytope_iff.mp hx).2 i k l
    have hny := (mem_correlatedPolytope_iff.mp hy).2 i k l
    have hcomb : a * incentiveForm ex33Game i k l (tensorSlice x i k) +
        b * incentiveForm ex33Game i k l (tensorSlice y i k) = 0 := by
      have hc :=
        congr_arg (incentiveForm ex33Game i k l) (congr_arg (fun p ↦ tensorSlice p i k) hxy)
      simpa [tensorSlice_add, tensorSlice_smul, map_add, map_smul, smul_eq_mul,
        hnash_zero i k l] using hc
    nlinarith
  exact ex33_eq_ex33Nash_of_incentiveForm_eq_zero
    (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hx).1).2
    (hx_zero 0 0 1) (hx_zero 0 0 2) (hx_zero 0 1 0) (hx_zero 0 1 2)
    (hx_zero 0 2 0) (hx_zero 0 2 1) (hx_zero 1 0 1) (hx_zero 1 0 2)

/-- `ex33NashSimplex` is the unique totally mixed Nash equilibrium of `ex33Game`. -/
theorem ex33Nash_unique_totallyMixed (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 3))
    (hσ : GameTheory.IsMixedNashEquilibrium ex33Game σ)
    (hmix : ∀ (i : Fin 2) (k : Fin 3), 0 < (σ i).weights k) :
    σ = ex33NashSimplex := by
  let p : (Fin 2 → Fin 3) → ℝ := productTensor fun i ↦ (⇑(σ i).weights : Fin 3 → ℝ)
  have hp : p ∈ correlatedPolytope ex33Game :=
    isMixedNashEquilibrium_iff_productTensor_mem_correlatedPolytope.mp hσ
  have hslice_ne : ∀ (i : Fin 2) (k : Fin 3), tensorSlice p i k ≠ 0 := by
    intro i k h0
    have hsum := sum_tensorSlice_productTensor
      (fun j ↦ (mem_simplexWeights_iff.mp (stdSimplex_mem_simplexWeights (σ j))).2) i k
    change ∑ a, tensorSlice p i k a = (σ i).weights k at hsum
    rw [h0] at hsum
    simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum
    linarith [hmix i k]
  have hp_zero : ∀ (i : Fin 2) (k l : Fin 3),
      incentiveForm ex33Game i k l (tensorSlice p i k) = 0 := by
    intro i k l
    refine (remark_incConsEq hp (hslice_ne i k) (hslice_ne i l)
      ⟨(σ i).weights k / (σ i).weights l, funext fun a ↦ ?_⟩).1
    rw [Pi.smul_apply, smul_eq_mul, ← (otherFinEquiv3 i).apply_symm_apply a]
    generalize (otherFinEquiv3 i).symm a = c
    rcases i with ⟨n, hn⟩
    interval_cases n
    · have hi0 : (⟨0, hn⟩ : Fin 2) = 0 := rfl
      have hk_ne : (σ 0).weights l ≠ 0 := (hmix 0 l).ne'
      rw [hi0, (tensorSlice_fin2_apply3 p k c).1, (tensorSlice_fin2_apply3 p l c).1]
      simp only [p, productTensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      field_simp [hk_ne]
    · have hi1 : (⟨1, hn⟩ : Fin 2) = 1 := rfl
      have hk_ne : (σ 1).weights l ≠ 0 := (hmix 1 l).ne'
      rw [hi1, (tensorSlice_fin2_apply3 p k c).2, (tensorSlice_fin2_apply3 p l c).2]
      simp only [p, productTensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      field_simp [hk_ne]
  have hpeq : p = ex33Nash :=
    ex33_eq_ex33Nash_of_incentiveForm_eq_zero
      (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hp).1).2
      (hp_zero 0 0 1) (hp_zero 0 0 2) (hp_zero 0 1 0) (hp_zero 0 1 2)
      (hp_zero 0 2 0) (hp_zero 0 2 1) (hp_zero 1 0 1) (hp_zero 1 0 2)
  have hrow (k : Fin 3) : (σ 0).weights k = (ex33NashSimplex 0).weights k := by
    have h1 := sum_tensorSlice_productTensor
      (fun j ↦ (mem_simplexWeights_iff.mp (stdSimplex_mem_simplexWeights (σ j))).2) 0 k
    have h2 := sum_tensorSlice_productTensor
      (fun j ↦ (mem_simplexWeights_iff.mp
        (stdSimplex_mem_simplexWeights (ex33NashSimplex j))).2) 0 k
    change ∑ a, tensorSlice p 0 k a = (σ 0).weights k at h1
    change ∑ a, tensorSlice ex33Nash 0 k a = (ex33NashSimplex 0).weights k at h2
    rw [hpeq, h2] at h1
    exact h1.symm
  have hcol (c : Fin 3) : (σ 1).weights c = (ex33NashSimplex 1).weights c := by
    have h1 := sum_tensorSlice_productTensor
      (fun j ↦ (mem_simplexWeights_iff.mp (stdSimplex_mem_simplexWeights (σ j))).2) 1 c
    have h2 := sum_tensorSlice_productTensor
      (fun j ↦ (mem_simplexWeights_iff.mp
        (stdSimplex_mem_simplexWeights (ex33NashSimplex j))).2) 1 c
    change ∑ a, tensorSlice p 1 c a = (σ 1).weights c at h1
    change ∑ a, tensorSlice ex33Nash 1 c a = (ex33NashSimplex 1).weights c at h2
    rw [hpeq, h2] at h1
    exact h1.symm
  funext i
  rcases i with ⟨n, hn⟩
  interval_cases n
  · exact Convexity.StdSimplex.ext (Finsupp.ext (forall_fin3 (hrow 0) (hrow 1) (hrow 2)))
  · exact Convexity.StdSimplex.ext (Finsupp.ext (forall_fin3 (hcol 0) (hcol 1) (hcol 2)))

/-- `ex33Nash` is balanced for `ex33Game`. -/
theorem ex33Nash_isBalanced : IsBalanced ex33Game ex33Nash := by
  refine totallyMixedNash_isBalanced ex33Nash_isMixedNashEquilibrium fun i k ↦ ?_
  fin_cases i <;> fin_cases k <;> simp [ex33NashSimplex, mkSimplex3_apply]

/-- First edge endpoint `(1/190) * [[0,56,77],[0,24,33],[0,0,0]]` in the convex decomposition
of `ex33BalancedPoint`. -/
noncomputable def ex33EdgePt₁ : (Fin 2 → Fin 3) → ℝ :=
  fun a ↦ (1 / 190 : ℝ) * ![![0, 56, 77], ![0, 24, 33], ![0, 0, 0]] (a 0) (a 1)

/-- Second edge endpoint (pure strategy profile `![2, 0]`) in the convex decomposition of
`ex33BalancedPoint`. -/
noncomputable def ex33EdgePt₂ : (Fin 2 → Fin 3) → ℝ :=
  fun a ↦ ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]] (a 0) (a 1)

/-- `ex33EdgePt₁` belongs to `correlatedPolytope ex33Game`. -/
theorem ex33EdgePt₁_mem_correlatedPolytope : ex33EdgePt₁ ∈ correlatedPolytope ex33Game := by
  rw [mem_correlatedPolytope_iff, mem_simplexWeights_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine forall_fin3_vec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [ex33EdgePt₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]; norm_num)
  · rw [sum_fin2_3]; simp [ex33EdgePt₁, Fin.sum_univ_three]; norm_num
  · refine forall_fin2_fin3_offdiag (fun i k ↦ by rw [incentiveForm_self])
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [incentiveForm_fin2_zero3]; simp only [Fin.sum_univ_three, ex33Game, ex33EdgePt₁,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)
      | (rw [incentiveForm_fin2_one3]; simp only [Fin.sum_univ_three, ex33Game, ex33EdgePt₁,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)

/-- `ex33EdgePt₂` belongs to `correlatedPolytope ex33Game`. -/
theorem ex33EdgePt₂_mem_correlatedPolytope : ex33EdgePt₂ ∈ correlatedPolytope ex33Game := by
  rw [mem_correlatedPolytope_iff, mem_simplexWeights_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine forall_fin3_vec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [ex33EdgePt₂]
  · rw [sum_fin2_3]; simp [ex33EdgePt₂, Fin.sum_univ_three]
  · refine forall_fin2_fin3_offdiag (fun i k ↦ by rw [incentiveForm_self])
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [incentiveForm_fin2_zero3]; simp only [Fin.sum_univ_three, ex33Game, ex33EdgePt₂,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)
      | (rw [incentiveForm_fin2_one3]; simp only [Fin.sum_univ_three, ex33Game, ex33EdgePt₂,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)

/-- Rank-4 balanced correlated equilibrium `(1/200) * [[0,56,77],[0,24,33],[10,0,0]]` of
`ex33Game`. -/
noncomputable def ex33BalancedPoint : (Fin 2 → Fin 3) → ℝ :=
  fun a ↦ (1 / 200 : ℝ) * ![![0, 56, 77], ![0, 24, 33], ![10, 0, 0]] (a 0) (a 1)

/-- Convex decomposition of `ex33BalancedPoint` as `(19/20) • ex33EdgePt₁ + (1/20) • ex33EdgePt₂`
(`Example 3.4`). -/
theorem ex33BalancedPoint_eq_convex_comb :
    ex33BalancedPoint = (19 / 20 : ℝ) • ex33EdgePt₁ + (1 / 20 : ℝ) • ex33EdgePt₂ := by
  refine funext (forall_fin3_vec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ex33BalancedPoint, ex33EdgePt₁,
      ex33EdgePt₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)

@[simp]
theorem ex33BalancedPoint_apply (a : Fin 2 → Fin 3) :
    ex33BalancedPoint a =
      (1 / 200 : ℝ) * ![![0, 56, 77], ![0, 24, 33], ![10, 0, 0]] (a 0) (a 1) := by
  rfl

/-- `ex33BalancedPoint` has nonnegative entries. -/
theorem ex33BalancedPoint_nonneg : ∀ a, 0 ≤ ex33BalancedPoint a := by
  refine forall_fin3_vec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [ex33BalancedPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]; norm_num)

/-- `ex33BalancedPoint` belongs to `correlatedPolytope ex33Game`. -/
theorem ex33BalancedPoint_mem_correlatedPolytope :
    ex33BalancedPoint ∈ correlatedPolytope ex33Game := by
  rw [mem_correlatedPolytope_iff, mem_simplexWeights_iff]
  refine ⟨⟨ex33BalancedPoint_nonneg, ?_⟩, ?_⟩
  · rw [sum_fin2_3]; simp [ex33BalancedPoint, Fin.sum_univ_three]; norm_num
  · refine forall_fin2_fin3_offdiag (fun i k ↦ by rw [incentiveForm_self])
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [incentiveForm_fin2_zero3]; simp only [Fin.sum_univ_three, ex33Game,
          ex33BalancedPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]; norm_num)
      | (rw [incentiveForm_fin2_one3]; simp only [Fin.sum_univ_three, ex33Game,
          ex33BalancedPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]; norm_num)

/-- Every slice of `ex33BalancedPoint` is nonzero. -/
theorem ex33BalancedPoint_all_slices_ne_zero :
    ∀ (i : Fin 2) (k : Fin 3), tensorSlice ex33BalancedPoint i k ≠ 0 := by
  have hit {i : Fin 2} {k : Fin 3} (c : Fin 3)
      (hc : tensorSlice ex33BalancedPoint i k (otherFinEquiv3 i c) ≠ 0) :
      tensorSlice ex33BalancedPoint i k ≠ 0 :=
    fun h ↦ hc (by rw [h]; rfl)
  refine forall_fin2_fin3 ?_ ?_ ?_ ?_ ?_ ?_
  · exact hit 1 (by rw [(tensorSlice_fin2_apply3 _ 0 1).1]; simp [ex33BalancedPoint])
  · exact hit 1 (by rw [(tensorSlice_fin2_apply3 _ 1 1).1]; simp [ex33BalancedPoint])
  · exact hit 0 (by rw [(tensorSlice_fin2_apply3 _ 2 0).1]; simp [ex33BalancedPoint])
  · exact hit 2 (by rw [(tensorSlice_fin2_apply3 _ 0 2).2]; simp [ex33BalancedPoint])
  · exact hit 0 (by rw [(tensorSlice_fin2_apply3 _ 1 0).2]; simp [ex33BalancedPoint])
  · exact hit 0 (by rw [(tensorSlice_fin2_apply3 _ 2 0).2]; simp [ex33BalancedPoint])

/-- The first two row conditional slices of `ex33BalancedPoint` coincide. -/
theorem ex33BalancedPoint_sliceCond_zero :
    sliceCond ex33BalancedPoint 0 0 = sliceCond ex33BalancedPoint 0 1 := by
  rw [sliceCond_eq_iff_exists_pos_smul ex33BalancedPoint_nonneg
      (ex33BalancedPoint_all_slices_ne_zero 0 0)
      (ex33BalancedPoint_all_slices_ne_zero 0 1)]
  refine ⟨7 / 3, by norm_num, funext fun a ↦ ?_⟩
  rw [← (otherFinEquiv3 0).apply_symm_apply a]
  generalize (otherFinEquiv3 0).symm a = c
  fin_cases c <;>
    simp only [Pi.smul_apply, smul_eq_mul, (tensorSlice_fin2_apply3 _ _ _).1, ex33BalancedPoint,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num

/-- The last two column conditional slices of `ex33BalancedPoint` coincide. -/
theorem ex33BalancedPoint_sliceCond_one :
    sliceCond ex33BalancedPoint 1 1 = sliceCond ex33BalancedPoint 1 2 := by
  rw [sliceCond_eq_iff_exists_pos_smul ex33BalancedPoint_nonneg
      (ex33BalancedPoint_all_slices_ne_zero 1 1)
      (ex33BalancedPoint_all_slices_ne_zero 1 2)]
  refine ⟨8 / 11, by norm_num, funext fun a ↦ ?_⟩
  rw [← (otherFinEquiv3 1).apply_symm_apply a]
  generalize (otherFinEquiv3 1).symm a = c
  fin_cases c <;>
    simp only [Pi.smul_apply, smul_eq_mul, (tensorSlice_fin2_apply3 _ _ _).2, ex33BalancedPoint,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num

private lemma ex33BalancedPoint_sliceCond_ne_zero :
    sliceCond ex33BalancedPoint 0 0 ≠ sliceCond ex33BalancedPoint 0 2 := by
  intro h
  have h0 := congr_fun h (otherFinEquiv3 0 0)
  simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).1,
    ex33BalancedPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0
  norm_num at h0

private lemma ex33BalancedPoint_sliceCond_ne_one :
    sliceCond ex33BalancedPoint 1 0 ≠ sliceCond ex33BalancedPoint 1 1 := by
  intro h
  have h0 := congr_fun h (otherFinEquiv3 1 2)
  simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).2,
    ex33BalancedPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0
  norm_num at h0

/-- The slice rank of `ex33BalancedPoint` is `4`. -/
theorem ex33BalancedPoint_sliceRank_eq_4 : sliceRank ex33BalancedPoint = 4 := by
  have h0 : nonzeroSliceRange ex33BalancedPoint 0 =
      {sliceCond ex33BalancedPoint 0 0, sliceCond ex33BalancedPoint 0 2} := by
    ext w
    rw [mem_nonzeroSliceRange_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, _, rfl⟩
      rcases k with ⟨n, hn⟩
      interval_cases n
      · exact Or.inl rfl
      · exact Or.inl ex33BalancedPoint_sliceCond_zero.symm
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, ex33BalancedPoint_all_slices_ne_zero 0 0, rfl⟩
      · exact ⟨2, ex33BalancedPoint_all_slices_ne_zero 0 2, rfl⟩
  have h1 : nonzeroSliceRange ex33BalancedPoint 1 =
      {sliceCond ex33BalancedPoint 1 0, sliceCond ex33BalancedPoint 1 1} := by
    ext w
    rw [mem_nonzeroSliceRange_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, _, rfl⟩
      rcases k with ⟨n, hn⟩
      interval_cases n
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr ex33BalancedPoint_sliceCond_one.symm
    · rintro (rfl | rfl)
      · exact ⟨0, ex33BalancedPoint_all_slices_ne_zero 1 0, rfl⟩
      · exact ⟨1, ex33BalancedPoint_all_slices_ne_zero 1 1, rfl⟩
  rw [sliceRank_def, Fin.sum_univ_two, h0, h1,
    Finset.card_pair ex33BalancedPoint_sliceCond_ne_zero,
    Finset.card_pair ex33BalancedPoint_sliceCond_ne_one]

/-- `ex33BalancedPoint` is balanced for `ex33Game`. -/
theorem ex33BalancedPoint_isBalanced : IsBalanced ex33Game ex33BalancedPoint := by
  rw [isBalanced_iff_incentive_pos ex33BalancedPoint_mem_correlatedPolytope]
  refine forall_fin2_fin3_offdiag (fun _ _ _ hneq ↦ absurd rfl hneq)
      (fun _ hneq ↦ absurd ex33BalancedPoint_sliceCond_zero hneq) (fun _ _ ↦ ?_)
      (fun _ hneq ↦ absurd ex33BalancedPoint_sliceCond_zero.symm hneq) (fun _ _ ↦ ?_)
      (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_)
      (fun _ hneq ↦ absurd ex33BalancedPoint_sliceCond_one hneq) (fun _ _ ↦ ?_)
      (fun _ hneq ↦ absurd ex33BalancedPoint_sliceCond_one.symm hneq)
  all_goals first
    | (rw [incentiveForm_fin2_zero3]; simp only [Fin.sum_univ_three, ex33Game, ex33BalancedPoint,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)
    | (rw [incentiveForm_fin2_one3]; simp only [Fin.sum_univ_three, ex33Game, ex33BalancedPoint,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)

/-- Exact classification of best-response region memberships of conditional slices of
`ex33BalancedPoint` (`Example 3.4`, line 336). -/
theorem ex33BalancedPoint_sliceCond_mem_bestResponseRegion_iff
    (i : Fin 2) (k l : Fin 3) :
    sliceCond ex33BalancedPoint i k ∈ bestResponseRegion ex33Game i l ↔
      k = l ∨ (i = 0 ∧ (k = 0 ∨ k = 1) ∧ (l = 0 ∨ l = 1)) ∨
        (i = 1 ∧ (k = 1 ∨ k = 2) ∧ (l = 1 ∨ l = 2)) := by
  constructor
  · intro hmem
    have hb := (isBalanced_def ex33Game ex33BalancedPoint).mp ex33BalancedPoint_isBalanced
    have heq : sliceCond ex33BalancedPoint i k = sliceCond ex33BalancedPoint i l :=
      hb.2 i k l hmem
    fin_cases i
    · fin_cases k <;> fin_cases l <;>
        first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl ⟨rfl, Or.inl rfl, Or.inr rfl⟩)
        | exact Or.inr (Or.inl ⟨rfl, Or.inr rfl, Or.inl rfl⟩)
        | exact absurd heq ex33BalancedPoint_sliceCond_ne_zero
        | exact absurd (ex33BalancedPoint_sliceCond_zero.trans heq)
            ex33BalancedPoint_sliceCond_ne_zero
        | exact absurd heq.symm ex33BalancedPoint_sliceCond_ne_zero
        | exact absurd (ex33BalancedPoint_sliceCond_zero.trans heq.symm)
            ex33BalancedPoint_sliceCond_ne_zero
    · fin_cases k <;> fin_cases l <;>
        first
        | exact Or.inl rfl
        | exact Or.inr (Or.inr ⟨rfl, Or.inl rfl, Or.inr rfl⟩)
        | exact Or.inr (Or.inr ⟨rfl, Or.inr rfl, Or.inl rfl⟩)
        | exact absurd heq ex33BalancedPoint_sliceCond_ne_one
        | exact absurd (heq.trans ex33BalancedPoint_sliceCond_one.symm)
            ex33BalancedPoint_sliceCond_ne_one
        | exact absurd heq.symm ex33BalancedPoint_sliceCond_ne_one
        | exact absurd (ex33BalancedPoint_sliceCond_one.trans heq).symm
            ex33BalancedPoint_sliceCond_ne_one
  · rintro (rfl | ⟨rfl, hk, hl⟩ | ⟨rfl, hk, hl⟩)
    · exact sliceCond_mem_bestResponseRegion_of_mem_correlatedPolytope
        ex33BalancedPoint_mem_correlatedPolytope (ex33BalancedPoint_all_slices_ne_zero i k)
    · have hbase : sliceCond ex33BalancedPoint 0 l ∈ bestResponseRegion ex33Game 0 l :=
        sliceCond_mem_bestResponseRegion_of_mem_correlatedPolytope
          ex33BalancedPoint_mem_correlatedPolytope (ex33BalancedPoint_all_slices_ne_zero 0 l)
      rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
      · exact hbase
      · rwa [ex33BalancedPoint_sliceCond_zero]
      · rwa [← ex33BalancedPoint_sliceCond_zero]
      · exact hbase
    · have hbase : sliceCond ex33BalancedPoint 1 l ∈ bestResponseRegion ex33Game 1 l :=
        sliceCond_mem_bestResponseRegion_of_mem_correlatedPolytope
          ex33BalancedPoint_mem_correlatedPolytope (ex33BalancedPoint_all_slices_ne_zero 1 l)
      rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
      · exact hbase
      · rwa [ex33BalancedPoint_sliceCond_one]
      · rwa [← ex33BalancedPoint_sliceCond_one]
      · exact hbase

end Example34

/-! ### 2. `Example 3.14`: `3 × 3` Balancing and Strict Interior Witness -/

section Example314

private lemma extendSubgameWeights_pure_apply {T : Fin 2 → Finset (Fin 3)}
    {k₀ l₀ : Fin 3} (hk₀ : k₀ ∈ T 0) (hl₀ : l₀ ∈ T 1)
    {σ : ∀ i : Fin 2, Convexity.StdSimplex ℝ ↥(T i)}
    (h0 : σ 0 = Convexity.StdSimplex.single ⟨k₀, hk₀⟩)
    (h1 : σ 1 = Convexity.StdSimplex.single ⟨l₀, hl₀⟩) (a : Fin 2 → Fin 3) :
    extendSubgameWeights T
        (productTensor fun i ↦ (⇑(σ i).weights : ↥(T i) → ℝ)) a =
      if a = ![k₀, l₀] then 1 else 0 := by
  by_cases ha : ∀ j, a j ∈ T j
  · rw [extendSubgameWeights_apply_mem T _ ha, productTensor_apply, Fin.prod_univ_two, h0, h1]
    simp only [Convexity.StdSimplex.weights_single, Finsupp.single_apply]
    by_cases ha0 : k₀ = a 0 <;> by_cases ha1 : l₀ = a 1
    · have ha_eq : a = ![k₀, l₀] := by ext j; fin_cases j <;> simp [ha0.symm, ha1.symm]
      simp [ha_eq]
    · have ha_ne : a ≠ ![k₀, l₀] := fun h ↦ ha1 (congr_fun h 1).symm
      simp [ha_ne, Subtype.ext_iff, ha1]
    · have ha_ne : a ≠ ![k₀, l₀] := fun h ↦ ha0 (congr_fun h 0).symm
      simp [ha_ne, Subtype.ext_iff, ha0]
    · have ha_ne : a ≠ ![k₀, l₀] := fun h ↦ ha0 (congr_fun h 0).symm
      simp [ha_ne, Subtype.ext_iff, ha0]
  · rw [extendSubgameWeights_apply_not_mem T _ ha]
    have ha_ne : a ≠ ![k₀, l₀] := fun h ↦ ha fun j ↦ by fin_cases j <;> simp [h, hk₀, hl₀]
    simp [ha_ne]

/-- The `1 × 2` subgame `M^{(1)}_2 × M^{(2)}_2 = {2} × {1, 2}` from `Example 3.14`. -/
def ex314Subgame12 : Fin 2 → Finset (Fin 3)
  | 0 => {2}
  | 1 => {1, 2}

/-- Verification that `ex314Subgame12` matches the partition blocks `M^{(1)}_2` and `M^{(2)}_2`
of `ex33BalancedPoint`. -/
theorem ex314Subgame12_eq_sliceFiber :
    ex314Subgame12 0 = sliceFiber ex33BalancedPoint 0 (sliceCond ex33BalancedPoint 0 2) ∧
      ex314Subgame12 1 = sliceFiber ex33BalancedPoint 1 (sliceCond ex33BalancedPoint 1 1) := by
  constructor <;> ext k <;> fin_cases k
  · simp [ex314Subgame12, ex33BalancedPoint_sliceCond_ne_zero]
  · simp [ex314Subgame12, ← ex33BalancedPoint_sliceCond_zero, ex33BalancedPoint_sliceCond_ne_zero]
  · simp [ex314Subgame12]
  · simp [ex314Subgame12, ex33BalancedPoint_sliceCond_ne_one]
  · simp [ex314Subgame12]
  · simp [ex314Subgame12, ex33BalancedPoint_sliceCond_one]

/-- Nash equilibrium `(1) × (1, 0)` on the `1 × 2` subgame `ex314Subgame12`. -/
noncomputable def ex314Nash12 : ∀ i : Fin 2, Convexity.StdSimplex ℝ ↥(ex314Subgame12 i)
  | 0 => Convexity.StdSimplex.single ⟨2, by simp [ex314Subgame12]⟩
  | 1 => Convexity.StdSimplex.single ⟨1, by simp [ex314Subgame12]⟩

/-- `ex314Nash12` is a mixed Nash equilibrium of `subgamePayoff ex314Subgame12 ex33Game`. -/
theorem ex314Nash12_isMixedNashEquilibrium :
    GameTheory.IsMixedNashEquilibrium (subgamePayoff ex314Subgame12 ex33Game) ex314Nash12 := by
  rw [isMixedNashEquilibrium_iff_productTensor_mem_correlatedPolytope, mem_correlatedPolytope_iff]
  refine ⟨productTensor_mem_simplexWeights fun i ↦
      stdSimplex_mem_simplexWeights (ex314Nash12 i), ?_⟩
  intro i k l
  rw [incentiveForm_apply]
  rcases i with ⟨ni, hi⟩
  interval_cases ni
  · rcases k with ⟨k, hk⟩; rcases l with ⟨l, hl⟩
    simp only [ex314Subgame12, Finset.mem_singleton] at hk hl
    subst hk; subst hl
    simp
  · have hi1 : (⟨1, hi⟩ : Fin 2) = 1 := rfl
    revert k l
    rw [hi1]
    intro k l
    refine Finset.sum_nonneg fun a _ ↦ ?_
    rcases k with ⟨k, hk⟩; rcases l with ⟨l, hl⟩
    by_cases h1 : k = 1
    · subst h1
      have ha0 : (a ⟨0, by decide⟩).1 = 2 := by
        simpa [ex314Subgame12] using (a ⟨0, by decide⟩).2
      simp only [subgamePayoff_apply, tensorSlice_apply, productTensor_apply, Fin.prod_univ_two]
      rcases (by simpa [ex314Subgame12] using hl : l = 1 ∨ l = 2) with rfl | rfl
      · simp
      · have hc1 : (fun j : Fin 2 ↦ (combineAction (1 : Fin 2) ⟨1, hk⟩ a j).1) = ![2, 1] := by
          ext j; fin_cases j <;> simp [combineAction_ne, ha0]
        have hc2 : (fun j : Fin 2 ↦ (combineAction (1 : Fin 2) ⟨2, hl⟩ a j).1) = ![2, 2] := by
          ext j; fin_cases j <;> simp [combineAction_ne, ha0]
        rw [hc1, hc2, ex33Game_one, ex33Game_one]
        have hpos : (0 : ℝ) ≤ ![![12, 10, 13], ![9, 15, 8], ![18, 17, 10]] 2 1 -
            ![![12, 10, 13], ![9, 15, 8], ![18, 17, 10]] 2 2 := by norm_num
        exact mul_nonneg hpos (mul_nonneg ((ex314Nash12 0).nonneg _) ((ex314Nash12 1).nonneg _))
    · have hk2 : k = 2 := (by simpa [ex314Subgame12] using hk : k = 1 ∨ k = 2).resolve_left h1
      subst hk2
      simp [tensorSlice_apply, productTensor_apply, Fin.prod_univ_two, ex314Nash12,
        Convexity.StdSimplex.weights_single, Finsupp.single_apply, Subtype.ext_iff]

/-- The `2 × 1` subgame `M^{(1)}_1 × M^{(2)}_1 = {0, 1} × {0}` from `Example 3.14`. -/
def ex314Subgame21 : Fin 2 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {0}

/-- Verification that `ex314Subgame21` matches the partition blocks `M^{(1)}_1` and `M^{(2)}_1`
of `ex33BalancedPoint`. -/
theorem ex314Subgame21_eq_sliceFiber :
    ex314Subgame21 0 = sliceFiber ex33BalancedPoint 0 (sliceCond ex33BalancedPoint 0 0) ∧
      ex314Subgame21 1 = sliceFiber ex33BalancedPoint 1 (sliceCond ex33BalancedPoint 1 0) := by
  constructor <;> ext k <;> fin_cases k
  · simp [ex314Subgame21]
  · simp [ex314Subgame21, ex33BalancedPoint_sliceCond_zero]
  · simp [ex314Subgame21, ex33BalancedPoint_sliceCond_ne_zero.symm]
  · simp [ex314Subgame21]
  · simp [ex314Subgame21, ex33BalancedPoint_sliceCond_ne_one.symm]
  · simp [ex314Subgame21, ← ex33BalancedPoint_sliceCond_one,
      ex33BalancedPoint_sliceCond_ne_one.symm]

/-- Nash equilibrium `(1, 0) × (1)` on the `2 × 1` subgame `ex314Subgame21`. -/
noncomputable def ex314Nash21 : ∀ i : Fin 2, Convexity.StdSimplex ℝ ↥(ex314Subgame21 i)
  | 0 => Convexity.StdSimplex.single ⟨0, by simp [ex314Subgame21]⟩
  | 1 => Convexity.StdSimplex.single ⟨0, by simp [ex314Subgame21]⟩

/-- `ex314Nash21` is a mixed Nash equilibrium of `subgamePayoff ex314Subgame21 ex33Game`. -/
theorem ex314Nash21_isMixedNashEquilibrium :
    GameTheory.IsMixedNashEquilibrium (subgamePayoff ex314Subgame21 ex33Game) ex314Nash21 := by
  rw [isMixedNashEquilibrium_iff_productTensor_mem_correlatedPolytope, mem_correlatedPolytope_iff]
  refine ⟨productTensor_mem_simplexWeights fun i ↦
      stdSimplex_mem_simplexWeights (ex314Nash21 i), ?_⟩
  intro i k l
  rw [incentiveForm_apply]
  rcases i with ⟨ni, hi⟩
  interval_cases ni
  · have hi0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl
    revert k l
    rw [hi0]
    intro k l
    refine Finset.sum_nonneg fun a _ ↦ ?_
    rcases k with ⟨k, hk⟩; rcases l with ⟨l, hl⟩
    by_cases h0 : k = 0
    · subst h0
      have ha1 : (a ⟨1, by decide⟩).1 = 0 := by
        simpa [ex314Subgame21] using (a ⟨1, by decide⟩).2
      simp only [subgamePayoff_apply, tensorSlice_apply, productTensor_apply, Fin.prod_univ_two]
      rcases (by simpa [ex314Subgame21] using hl : l = 0 ∨ l = 1) with rfl | rfl
      · simp
      · have hc0 : (fun j : Fin 2 ↦ (combineAction (0 : Fin 2) ⟨0, hk⟩ a j).1) = ![0, 0] := by
          ext j; fin_cases j <;> simp [combineAction_ne, ha1]
        have hc1 : (fun j : Fin 2 ↦ (combineAction (0 : Fin 2) ⟨1, hl⟩ a j).1) = ![1, 0] := by
          ext j; fin_cases j <;> simp [combineAction_ne, ha1]
        rw [hc0, hc1, ex33Game_zero, ex33Game_zero]
        have hpos : (0 : ℝ) ≤ ![![10, 15, 11], ![5, 4, 19], ![18, 9, 13]] 0 0 -
            ![![10, 15, 11], ![5, 4, 19], ![18, 9, 13]] 1 0 := by norm_num
        exact mul_nonneg hpos (mul_nonneg ((ex314Nash21 0).nonneg _) ((ex314Nash21 1).nonneg _))
    · have hk1 : k = 1 := (by simpa [ex314Subgame21] using hk : k = 0 ∨ k = 1).resolve_left h0
      subst hk1
      simp [tensorSlice_apply, productTensor_apply, Fin.prod_univ_two, ex314Nash21,
        Convexity.StdSimplex.weights_single, Finsupp.single_apply, Subtype.ext_iff]
  · rcases k with ⟨k, hk⟩; rcases l with ⟨l, hl⟩
    simp only [ex314Subgame21, Finset.mem_singleton] at hk hl
    subst hk; subst hl
    simp

/-- Correlated equilibrium `(1/220) * [[10,56,77],[0,24,33],[10,10,0]]` of `ex33Game`. -/
noncomputable def ex314_q : (Fin 2 → Fin 3) → ℝ :=
  fun a ↦ (1 / 220 : ℝ) * ![![10, 56, 77], ![0, 24, 33], ![10, 10, 0]] (a 0) (a 1)

/-- Explicit convex decomposition of `ex314_q` from `ex314Nash12`, `ex314Nash21`, and
`ex33BalancedPoint` (`Example 3.14`). -/
theorem ex314_q_eq_convex_comb :
    ex314_q =
      (1 / 22 : ℝ) • extendSubgameWeights ex314Subgame12
          (productTensor fun i ↦ (⇑(ex314Nash12 i).weights : ↥(ex314Subgame12 i) → ℝ)) +
        (1 / 22 : ℝ) • extendSubgameWeights ex314Subgame21
          (productTensor fun i ↦ (⇑(ex314Nash21 i).weights : ↥(ex314Subgame21 i) → ℝ)) +
        (20 / 22 : ℝ) • ex33BalancedPoint := by
  refine funext (forall_fin3_vec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ex314_q, ex33BalancedPoint,
      extendSubgameWeights_pure_apply (T := ex314Subgame12) (k₀ := 2) (l₀ := 1)
        (by simp [ex314Subgame12]) (by simp [ex314Subgame12]) (σ := ex314Nash12) rfl rfl,
      extendSubgameWeights_pure_apply (T := ex314Subgame21) (k₀ := 0) (l₀ := 0)
        (by simp [ex314Subgame21]) (by simp [ex314Subgame21]) (σ := ex314Nash21) rfl rfl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
     norm_num)

/-- Separating linear functional `h(t) = -15 t₀ + t₁ + t₂` on `OtherStrategies _ 0`. -/
def ex314Hyperplane : (OtherStrategies (fun _ : Fin 2 ↦ Fin 3) 0 → ℝ) →ₗ[ℝ] ℝ where
  toFun t :=
    -15 * t (otherFinEquiv3 0 0) + t (otherFinEquiv3 0 1) + t (otherFinEquiv3 0 2)
  map_add' t₁ t₂ := by simp only [Pi.add_apply]; ring
  map_smul' c t := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Perturbed `3 × 3` game `Y` from `Example 3.14` with `ε = 1/100`. -/
noncomputable def ex314PerturbedGame : Fin 2 → (Fin 2 → Fin 3) → ℝ
  | 0, a => ![![10, 15, 11], ![485 / 100, 401 / 100, 1901 / 100], ![18, 9, 13]] (a 0) (a 1)
  | 1, a => ![![12, 10, 1301 / 100], ![9, 15, 801 / 100], ![18, 17, 99 / 10]] (a 0) (a 1)

@[simp]
theorem ex314PerturbedGame_zero (a : Fin 2 → Fin 3) :
    ex314PerturbedGame 0 a =
      ![![10, 15, 11], ![485 / 100, 401 / 100, 1901 / 100], ![18, 9, 13]] (a 0) (a 1) := by
  rfl

@[simp]
theorem ex314PerturbedGame_one (a : Fin 2 → Fin 3) :
    ex314PerturbedGame 1 a =
      ![![12, 10, 1301 / 100], ![9, 15, 801 / 100], ![18, 17, 99 / 10]] (a 0) (a 1) := by
  rfl

/-- Strictly positive interior point `(1/2202) * [[100,560,770],[1,240,330],[100,100,1]]` of
`correlatedPolytope ex314PerturbedGame`. -/
noncomputable def ex314_p_prime : (Fin 2 → Fin 3) → ℝ :=
  fun a ↦ (1 / 2202 : ℝ) * ![![100, 560, 770], ![1, 240, 330], ![100, 100, 1]] (a 0) (a 1)

private lemma ex314_q_nonneg : ∀ a, 0 ≤ ex314_q a := by
  refine forall_fin3_vec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [ex314_q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)

/-- `ex314_q` belongs to `correlatedPolytope ex33Game`. -/
theorem ex314_q_mem_correlatedPolytope : ex314_q ∈ correlatedPolytope ex33Game := by
  rw [mem_correlatedPolytope_iff, mem_simplexWeights_iff]
  refine ⟨⟨ex314_q_nonneg, ?_⟩, ?_⟩
  · rw [sum_fin2_3]; simp [ex314_q, Fin.sum_univ_three]; norm_num
  · refine forall_fin2_fin3_offdiag (fun i k ↦ by rw [incentiveForm_self])
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [incentiveForm_fin2_zero3]; simp only [Fin.sum_univ_three, ex33Game, ex314_q,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)
      | (rw [incentiveForm_fin2_one3]; simp only [Fin.sum_univ_three, ex33Game, ex314_q,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)

private lemma ex314_q_all_slices_ne_zero :
    ∀ (i : Fin 2) (k : Fin 3), tensorSlice ex314_q i k ≠ 0 := by
  have hit {i : Fin 2} {k : Fin 3} (c : Fin 3)
      (hc : tensorSlice ex314_q i k (otherFinEquiv3 i c) ≠ 0) :
      tensorSlice ex314_q i k ≠ 0 :=
    fun h ↦ hc (by rw [h]; rfl)
  refine forall_fin2_fin3 ?_ ?_ ?_ ?_ ?_ ?_
  · exact hit 0 (by rw [(tensorSlice_fin2_apply3 _ 0 0).1]; simp [ex314_q])
  · exact hit 1 (by rw [(tensorSlice_fin2_apply3 _ 1 1).1]; simp [ex314_q])
  · exact hit 0 (by rw [(tensorSlice_fin2_apply3 _ 2 0).1]; simp [ex314_q])
  · exact hit 0 (by rw [(tensorSlice_fin2_apply3 _ 0 0).2]; simp [ex314_q])
  · exact hit 0 (by rw [(tensorSlice_fin2_apply3 _ 1 0).2]; simp [ex314_q])
  · exact hit 0 (by rw [(tensorSlice_fin2_apply3 _ 2 0).2]; simp [ex314_q])

/-- `ex314_q` attains the maximal slice rank `6`. -/
theorem ex314_q_sliceRank_eq_6 : sliceRank ex314_q = 6 := by
  have hrange (i : Fin 2) :
      nonzeroSliceRange ex314_q i = Finset.univ.image (sliceCond ex314_q i) := by
    ext w
    rw [mem_nonzeroSliceRange_iff, Finset.mem_image]
    exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, Finset.mem_univ k, hk⟩,
      fun ⟨k, _, hk⟩ ↦ ⟨k, ex314_q_all_slices_ne_zero i k, hk⟩⟩
  have hinj0 : Function.Injective (sliceCond ex314_q 0) := by
    refine forall_fin3_2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun _ ↦ rfl
    · intro h; exfalso; have hev := congr_fun h (otherFinEquiv3 0 0)
      simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).1,
        ex314_q, Matrix.cons_val_zero, Matrix.cons_val_one] at hev; norm_num at hev
    · intro h; exfalso; have hev := congr_fun h (otherFinEquiv3 0 0)
      simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).1,
        ex314_q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hev
      norm_num at hev
    · intro h; exfalso; have hev := congr_fun h (otherFinEquiv3 0 0)
      simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).1,
        ex314_q, Matrix.cons_val_zero, Matrix.cons_val_one] at hev; norm_num at hev
    · exact fun _ ↦ rfl
    · intro h; exfalso; have hev := congr_fun h (otherFinEquiv3 0 0)
      simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).1,
        ex314_q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hev
      norm_num at hev
    · intro h; exfalso; have hev := congr_fun h (otherFinEquiv3 0 0)
      simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).1,
        ex314_q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hev
      norm_num at hev
    · intro h; exfalso; have hev := congr_fun h (otherFinEquiv3 0 0)
      simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).1,
        ex314_q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hev
      norm_num at hev
    · exact fun _ ↦ rfl
  have hinj1 : Function.Injective (sliceCond ex314_q 1) := by
    refine forall_fin3_2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun _ ↦ rfl
    · intro h; exfalso; have hev := congr_fun h (otherFinEquiv3 1 2)
      simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).2,
        ex314_q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hev
      norm_num at hev
    · intro h; exfalso; have hev := congr_fun h (otherFinEquiv3 1 2)
      simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).2,
        ex314_q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hev
      norm_num at hev
    · intro h; exfalso; have hev := congr_fun h (otherFinEquiv3 1 2)
      simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).2,
        ex314_q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hev
      norm_num at hev
    · exact fun _ ↦ rfl
    · intro h; exfalso; have hev := congr_fun h (otherFinEquiv3 1 2)
      simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).2,
        ex314_q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hev
      norm_num at hev
    · intro h; exfalso; have hev := congr_fun h (otherFinEquiv3 1 2)
      simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).2,
        ex314_q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hev
      norm_num at hev
    · intro h; exfalso; have hev := congr_fun h (otherFinEquiv3 1 2)
      simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).2,
        ex314_q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hev
      norm_num at hev
    · exact fun _ ↦ rfl
  rw [sliceRank_def, Fin.sum_univ_two, hrange 0, hrange 1,
    Finset.card_image_of_injective _ hinj0, Finset.card_image_of_injective _ hinj1,
    Finset.card_fin]

/-- Exact best-response region memberships and non-memberships witnessing why `ex314_q` is
unbalanced for `ex33Game` (`Example 3.14`, lines 804–809). -/
theorem ex314_q_bestResponseRegion_mem_and_notMem :
    sliceCond ex314_q 0 1 ∈ bestResponseRegion ex33Game 0 0 ∩ bestResponseRegion ex33Game 0 1 ∧
      sliceCond ex314_q 1 2 ∈ bestResponseRegion ex33Game 1 1 ∩ bestResponseRegion ex33Game 1 2 ∧
      sliceCond ex314_q 0 0 ∉ bestResponseRegion ex33Game 0 1 ∧
      sliceCond ex314_q 1 1 ∉ bestResponseRegion ex33Game 1 2 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [mem_bestResponseRegion_iff]
    refine ⟨sliceCond_mem_simplexWeights ex314_q_nonneg (ex314_q_all_slices_ne_zero 0 1),
      fun l ↦ ?_⟩
    rw [incentiveForm_apply, sum_otherStrategies_fin3, Fin.sum_univ_three]
    fin_cases l <;>
      simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).1,
        (combineAction_otherFinEquiv3 _ _).1, ex33Game, ex314_q, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two] <;>
      norm_num
  · exact sliceCond_mem_bestResponseRegion_of_mem_correlatedPolytope
      ex314_q_mem_correlatedPolytope (ex314_q_all_slices_ne_zero 0 1)
  · rw [mem_bestResponseRegion_iff]
    refine ⟨sliceCond_mem_simplexWeights ex314_q_nonneg (ex314_q_all_slices_ne_zero 1 2),
      fun l ↦ ?_⟩
    rw [incentiveForm_apply, sum_otherStrategies_fin3, Fin.sum_univ_three]
    fin_cases l <;>
      simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).2,
        (combineAction_otherFinEquiv3 _ _).2, ex33Game, ex314_q, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two] <;>
      norm_num
  · exact sliceCond_mem_bestResponseRegion_of_mem_correlatedPolytope
      ex314_q_mem_correlatedPolytope (ex314_q_all_slices_ne_zero 1 2)
  · intro h
    have h0 := (mem_bestResponseRegion_iff.mp h).2 0
    rw [incentiveForm_apply, sum_otherStrategies_fin3, Fin.sum_univ_three] at h0
    simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).1,
      (combineAction_otherFinEquiv3 _ _).1, ex33Game, ex314_q, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at h0
    norm_num at h0
  · intro h
    have h1 := (mem_bestResponseRegion_iff.mp h).2 1
    rw [incentiveForm_apply, sum_otherStrategies_fin3, Fin.sum_univ_three] at h1
    simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).2,
      (combineAction_otherFinEquiv3 _ _).2, ex33Game, ex314_q, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at h1
    norm_num at h1

/-- `ex314_q` is not balanced for `ex33Game`. -/
theorem not_isBalanced_ex33Game_ex314_q : ¬ IsBalanced ex33Game ex314_q := by
  rw [isBalanced_iff_incentive_pos ex314_q_mem_correlatedPolytope]
  push Not
  have hcond : sliceCond ex314_q 0 1 ≠ sliceCond ex314_q 0 0 := fun h ↦ by
    have hev := congr_fun h (otherFinEquiv3 0 0)
    simp only [sliceCond_fin2_eval3, Fin.sum_univ_three, (tensorSlice_fin2_apply3 _ _ _).1,
      ex314_q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hev
    norm_num at hev
  refine ⟨0, 1, 0, ex314_q_all_slices_ne_zero 0 1, hcond, ?_⟩
  rw [incentiveForm_fin2_zero3]
  simp only [Fin.sum_univ_three, ex33Game, ex314_q, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num

/-- `ex314Hyperplane` strictly separates `tensorSlice ex314_q 0 1` from `tensorSlice ex314_q 0 0`
and `tensorSlice ex314_q 0 2`. -/
theorem ex314Hyperplane_separates :
    0 < ex314Hyperplane (tensorSlice ex314_q 0 1) ∧
      ex314Hyperplane (tensorSlice ex314_q 0 0) < 0 ∧
      ex314Hyperplane (tensorSlice ex314_q 0 2) < 0 := by
  simp only [ex314Hyperplane, LinearMap.coe_mk, AddHom.coe_mk, (tensorSlice_fin2_apply3 _ _ _).1,
    ex314_q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

/-- `ex314_q` belongs to `correlatedPolytope ex314PerturbedGame`. -/
theorem ex314_q_mem_correlatedPolytope_perturbed :
    ex314_q ∈ correlatedPolytope ex314PerturbedGame := by
  rw [mem_correlatedPolytope_iff, mem_simplexWeights_iff]
  refine ⟨⟨ex314_q_nonneg, ?_⟩, ?_⟩
  · rw [sum_fin2_3]; simp [ex314_q, Fin.sum_univ_three]; norm_num
  · refine forall_fin2_fin3_offdiag (fun i k ↦ by rw [incentiveForm_self])
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [incentiveForm_fin2_zero3]; simp only [Fin.sum_univ_three, ex314PerturbedGame, ex314_q,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)
      | (rw [incentiveForm_fin2_one3]; simp only [Fin.sum_univ_three, ex314PerturbedGame, ex314_q,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)

/-- `ex314_q` is balanced for the perturbed game `ex314PerturbedGame`. -/
theorem isBalanced_ex314Perturbed_q : IsBalanced ex314PerturbedGame ex314_q := by
  rw [isBalanced_iff_incentive_pos ex314_q_mem_correlatedPolytope_perturbed]
  refine forall_fin2_fin3_offdiag (fun _ _ _ hneq ↦ absurd rfl hneq)
      (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_)
      (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_)
      (fun _ _ ↦ ?_) (fun _ _ ↦ ?_)
  all_goals first
    | (rw [incentiveForm_fin2_zero3]; simp only [Fin.sum_univ_three, ex314PerturbedGame, ex314_q,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)
    | (rw [incentiveForm_fin2_one3]; simp only [Fin.sum_univ_three, ex314PerturbedGame, ex314_q,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num)

/-- First `1 × 1` subgame `{1} × {0}` of `ex314PerturbedGame` with payoffs `(4.85, 9)`. -/
def ex314Subgame10 : Fin 2 → Finset (Fin 3)
  | 0 => {1}
  | 1 => {0}

/-- Pure profile `(1)` on the `1 × 1` subgame `ex314Subgame10`. -/
noncomputable def ex314Nash10 : ∀ i : Fin 2, Convexity.StdSimplex ℝ ↥(ex314Subgame10 i)
  | 0 => Convexity.StdSimplex.single ⟨1, by simp [ex314Subgame10]⟩
  | 1 => Convexity.StdSimplex.single ⟨0, by simp [ex314Subgame10]⟩

private lemma singleton_subgame_nash_and_unique {T : Fin 2 → Finset (Fin 3)}
    {k₀ l₀ : Fin 3} (hk₀ : T 0 = {k₀}) (hl₀ : T 1 = {l₀})
    (Y : Fin 2 → (Fin 2 → Fin 3) → ℝ)
    (σ₀ : ∀ i : Fin 2, Convexity.StdSimplex ℝ ↥(T i)) :
    GameTheory.IsMixedNashEquilibrium (subgamePayoff T Y) σ₀ ∧
      (∀ σ : ∀ i : Fin 2, Convexity.StdSimplex ℝ ↥(T i), σ = σ₀) := by
  have hsub0 : Subsingleton ↥(T 0) := ⟨fun x y ↦ Subtype.ext <| by
    have hx : x.1 ∈ ({k₀} : Finset (Fin 3)) := hk₀ ▸ x.2
    have hy : y.1 ∈ ({k₀} : Finset (Fin 3)) := hk₀ ▸ y.2
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]⟩
  have hsub1 : Subsingleton ↥(T 1) := ⟨fun x y ↦ Subtype.ext <| by
    have hx : x.1 ∈ ({l₀} : Finset (Fin 3)) := hl₀ ▸ x.2
    have hy : y.1 ∈ ({l₀} : Finset (Fin 3)) := hl₀ ▸ y.2
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]⟩
  have hsub (i : Fin 2) : Subsingleton ↥(T i) := by
    fin_cases i
    · exact hsub0
    · exact hsub1
  refine ⟨?_, fun σ ↦ funext fun i ↦ ?_⟩
  · rw [isMixedNashEquilibrium_iff_productTensor_mem_correlatedPolytope, mem_correlatedPolytope_iff]
    refine ⟨productTensor_mem_simplexWeights fun i ↦ stdSimplex_mem_simplexWeights (σ₀ i),
      fun i k l ↦ ?_⟩
    have := hsub i
    rw [Subsingleton.elim k l, incentiveForm_self]
  · have := hsub i
    ext x
    have h1 := (σ i).total
    have h2 := (σ₀ i).total
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finset.sum_eq_single x
      (fun y _ hy ↦ absurd (Subsingleton.elim y x) hy)
      (fun hx ↦ absurd (Finset.mem_univ _) hx)] at h1 h2
    exact h1.trans h2.symm

/-- `ex314Nash10` is a mixed Nash equilibrium of
`subgamePayoff ex314Subgame10 ex314PerturbedGame`. -/
theorem ex314Nash10_isMixedNashEquilibrium :
    GameTheory.IsMixedNashEquilibrium (subgamePayoff ex314Subgame10 ex314PerturbedGame)
      ex314Nash10 :=
  (singleton_subgame_nash_and_unique (T := ex314Subgame10) rfl rfl ex314PerturbedGame
    ex314Nash10).1

/-- `ex314Nash10` is the unique mixed strategy profile (hence unique Nash equilibrium) on
`ex314Subgame10`. -/
theorem ex314Nash10_unique (σ : ∀ i : Fin 2, Convexity.StdSimplex ℝ ↥(ex314Subgame10 i)) :
    σ = ex314Nash10 :=
  (singleton_subgame_nash_and_unique (T := ex314Subgame10) rfl rfl ex314PerturbedGame
    ex314Nash10).2 σ

/-- Second `1 × 1` subgame `{2} × {2}` of `ex314PerturbedGame` with payoffs `(13, 9.9)`. -/
def ex314Subgame22 : Fin 2 → Finset (Fin 3)
  | 0 => {2}
  | 1 => {2}

/-- Pure profile `(1)` on the `1 × 1` subgame `ex314Subgame22`. -/
noncomputable def ex314Nash22 : ∀ i : Fin 2, Convexity.StdSimplex ℝ ↥(ex314Subgame22 i)
  | 0 => Convexity.StdSimplex.single ⟨2, by simp [ex314Subgame22]⟩
  | 1 => Convexity.StdSimplex.single ⟨2, by simp [ex314Subgame22]⟩

/-- `ex314Nash22` is a mixed Nash equilibrium of
`subgamePayoff ex314Subgame22 ex314PerturbedGame`. -/
theorem ex314Nash22_isMixedNashEquilibrium :
    GameTheory.IsMixedNashEquilibrium (subgamePayoff ex314Subgame22 ex314PerturbedGame)
      ex314Nash22 :=
  (singleton_subgame_nash_and_unique (T := ex314Subgame22) rfl rfl ex314PerturbedGame
    ex314Nash22).1

/-- `ex314Nash22` is the unique mixed strategy profile (hence unique Nash equilibrium) on
`ex314Subgame22`. -/
theorem ex314Nash22_unique (σ : ∀ i : Fin 2, Convexity.StdSimplex ℝ ↥(ex314Subgame22 i)) :
    σ = ex314Nash22 :=
  (singleton_subgame_nash_and_unique (T := ex314Subgame22) rfl rfl ex314PerturbedGame
    ex314Nash22).2 σ

/-- Explicit convex decomposition of `ex314_p_prime` from `ex314Nash10`, `ex314Nash22`, and
`ex314_q` (`Example 3.14`). -/
theorem ex314_p_prime_eq_convex_comb :
    ex314_p_prime =
      (1 / 2202 : ℝ) • extendSubgameWeights ex314Subgame10
          (productTensor fun i ↦ (⇑(ex314Nash10 i).weights : ↥(ex314Subgame10 i) → ℝ)) +
        (1 / 2202 : ℝ) • extendSubgameWeights ex314Subgame22
          (productTensor fun i ↦ (⇑(ex314Nash22 i).weights : ↥(ex314Subgame22 i) → ℝ)) +
        (2200 / 2202 : ℝ) • ex314_q := by
  refine funext (forall_fin3_vec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ex314_p_prime, ex314_q,
      extendSubgameWeights_pure_apply (T := ex314Subgame10) (k₀ := 1) (l₀ := 0)
        (by simp [ex314Subgame10]) (by simp [ex314Subgame10]) (σ := ex314Nash10) rfl rfl,
      extendSubgameWeights_pure_apply (T := ex314Subgame22) (k₀ := 2) (l₀ := 2)
        (by simp [ex314Subgame22]) (by simp [ex314Subgame22]) (σ := ex314Nash22) rfl rfl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
     norm_num)

private lemma ex314_p_prime_pos : ∀ a, 0 < ex314_p_prime a := by
  refine forall_fin3_vec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [ex314_p_prime, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]; norm_num)

/-- `ex314_p_prime` lies in the strict interior of `correlatedPolytope ex314PerturbedGame`. -/
theorem ex314_p_prime_strict_interior :
    ex314_p_prime ∈ correlatedPolytope ex314PerturbedGame ∧
      (∀ a, 0 < ex314_p_prime a) ∧
      (∀ i (k l : Fin 3), k ≠ l →
        0 < incentiveForm ex314PerturbedGame i k l (tensorSlice ex314_p_prime i k)) := by
  refine ⟨?_, ex314_p_prime_pos, ?_⟩
  · rw [mem_correlatedPolytope_iff, mem_simplexWeights_iff]
    refine ⟨⟨fun a ↦ (ex314_p_prime_pos a).le, ?_⟩, ?_⟩
    · rw [sum_fin2_3]; simp [ex314_p_prime, Fin.sum_univ_three]; norm_num
    · refine forall_fin2_fin3_offdiag (fun i k ↦ by rw [incentiveForm_self])
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals first
        | (rw [incentiveForm_fin2_zero3]; simp only [Fin.sum_univ_three, ex314PerturbedGame,
            ex314_p_prime, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two]; norm_num)
        | (rw [incentiveForm_fin2_one3]; simp only [Fin.sum_univ_three, ex314PerturbedGame,
            ex314_p_prime, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two]; norm_num)
  · refine forall_fin2_fin3_offdiag (fun _ _ h ↦ absurd rfl h)
        (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
        (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
    all_goals first
      | (rw [incentiveForm_fin2_zero3]; simp only [Fin.sum_univ_three, ex314PerturbedGame,
          ex314_p_prime, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]; norm_num)
      | (rw [incentiveForm_fin2_one3]; simp only [Fin.sum_univ_three, ex314PerturbedGame,
          ex314_p_prime, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]; norm_num)

/-- The correlated equilibrium polytope of `ex314PerturbedGame` is full-dimensional (`dim = 8`). -/
theorem isFullDimCorrelatedPolytope_ex314Perturbed :
    IsFullDimCorrelatedPolytope ex314PerturbedGame :=
  isFullDim_of_strict_interior ex314_p_prime_strict_interior.1 ex314_p_prime_strict_interior.2.1
    ex314_p_prime_strict_interior.2.2

end Example314

end Papers.arxiv_2608_04924

end
