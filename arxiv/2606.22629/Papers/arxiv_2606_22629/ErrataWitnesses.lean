module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumyadip Ghosh, Lior Horesh, Vasileios
   Kalantzis, Yingdong Lu, Tomasz Nowicki, Shashanka Ubaru, "Counting Triangles of Graphs via
   Randomized Trace Estimation with Incomplete Matrix-Vector Products", arXiv:2606.22629 (v1),
   https://arxiv.org/abs/2606.22629. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_22629/README.md.
-/

public import Papers.arxiv_2606_22629.SecondMoment

import Mathlib.Probability.Independence.Integration

/-!
# Source Statement Discrepancy Witnesses

Formalizes the verbatim second-moment expression, parameterized triangle-plus-isolated-vertices
graph family, and concrete counterexample witnesses for the four compiled-source statement
discrepancies in Soumyadip Ghosh, Lior Horesh, Vasileios Kalantzis, Yingdong Lu, Tomasz Nowicki,
and Shashanka Ubaru, *Counting Triangles of Graphs via Randomized Trace Estimation with Incomplete
Matrix-Vector Products* (`arXiv:2606.22629v1`, compiled text of
`Triangle_Counting_submission.tex` strictly before
`\end{document}`):

1. **Classical Hutchinson normalization**:
   on `⊤ : SimpleGraph (Fin 3)`, `classicalTriangleTraceEst` has Rademacher expectation `6` for
   every sample count `n > 0`, whereas `(cliqueFinset 3).card = 1` equals the expectation of
   `(1 / 6) * classicalTriangleTraceEst`.
2. **Gaussian fourth-moment covariance-trace term**:
   for positive-definite `Λ = diagonal ![2, 1]` and symmetric `Z = diagonal ![1, 0]`, the fourth
   moment `E[(y yᵀ) Z (y yᵀ)]` under `multivariateGaussian 0 Λ` has `(0, 0)` entry `12`, strictly
   differing from `10` in `Λ (Z + Zᵀ) Λ + Tr(Z) Λ`.
3. **Second-moment trace identity and normalization**:
   defines `paperSecondMomentFormula`, proves its exact algebraic difference from
   `unscaledSecondMomentFormula`, and verifies on `⊤ : SimpleGraph (Fin 3)` under uniform
   `2`-subset selection (`p₁ = 2 / 3`, `p₂ = 1 / 3`) that `paperSecondMomentFormula = 50 / 3`
   differs from the unscaled single-sample second moment (`142 / 9`) as well as the normalized
   estimator second moments at `n = 1` (`5751 / 32`) and `n = 2` (`6903 / 64`).
4. **Sample-complexity exponent and small-`log(δ⁻¹)` threshold**:
   defines `k3PlusIsolated N` (`K₃` plus `N - 3` isolated vertices, with `1` triangle and
   `Tr(A ^ 3) = 6` for `3 ≤ N`) and proves three counterexamples to the threshold
   `n₀ = C p₁ ^ 6 ε ^ (-2) log(δ⁻¹)` at `n = 1`:
   - independent Bernoulli masks on `⊤ : SimpleGraph (Fin 3)` as `p₁ → 0⁺`,
   - uniform fixed-cardinality `1`-subsets (`T = 1`) on `k3PlusIsolated N` for large `N ≥ 7`,
   - fixed `⊤ : SimpleGraph (Fin 3)` (`N = 3`) and `T = 1` (`p₁ = 1 / 3`) for `δ ∈ (0, 1)` near `1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_22629.paperSecondMomentFormula`,
  `Papers.arxiv_2606_22629.paperSecondMomentFormula_def`,
  `Papers.arxiv_2606_22629.paperSecondMomentFormula_zero_matrix`,
  `Papers.arxiv_2606_22629.paperSecondMomentFormula_sub_unscaledSecondMomentFormula`.
- `Papers.arxiv_2606_22629.k3PlusIsolated`, `Papers.arxiv_2606_22629.k3PlusIsolated_def`,
  `Papers.arxiv_2606_22629.k3PlusIsolated_adj`,
  `Papers.arxiv_2606_22629.instDecidableRelK3PlusIsolatedAdj`,
  `Papers.arxiv_2606_22629.card_cliqueFinset_three_k3PlusIsolated`,
  `Papers.arxiv_2606_22629.trace_adjMatrix_cube_k3PlusIsolated`.
- `Papers.arxiv_2606_22629.classicalTriangleTraceEst_vs_cliqueFinset_card_erratum_witness`.
- `Papers.arxiv_2606_22629.gaussian_outer_sandwich_cov_trace_erratum_witness`.
- `Papers.arxiv_2606_22629.second_moment_formula_erratum_witness`.
- `Papers.arxiv_2606_22629.sample_complexity_bernoulli_inverted_exponent_erratum`,
  `Papers.arxiv_2606_22629.sample_complexity_fixed_card_inverted_exponent_erratum`,
  `Papers.arxiv_2606_22629.sample_complexity_delta_near_one_erratum`.

## Source correspondence

Corresponds to `Triangle_Counting_submission.tex`
(`arXiv:2606.22629v1`):
- Section 2 (`lines 410–413`), classical estimator $K_n$ vs $\Delta(\mathcal{G})$:
  `Papers.arxiv_2606_22629.classicalTriangleTraceEst_vs_cliqueFinset_card_erratum_witness`.
- Section 3.1, Remark 1 (`lines 487–496`), Gaussian outer-product fourth moment:
  `Papers.arxiv_2606_22629.gaussian_outer_sandwich_cov_trace_erratum_witness`.
- Section 3.2.2 (`lines 655–658`) and Proposition 1 (`\label{eqn:2nd_moment}`, `lines 699–705`):
  `Papers.arxiv_2606_22629.paperSecondMomentFormula`,
  `Papers.arxiv_2606_22629.paperSecondMomentFormula_sub_unscaledSecondMomentFormula`,
  `Papers.arxiv_2606_22629.second_moment_formula_erratum_witness`.
- Section 3.3, Proposition 2 (`\label{pro:sample_complexity}`, `lines 715–723`):
  `Papers.arxiv_2606_22629.k3PlusIsolated`,
  `Papers.arxiv_2606_22629.sample_complexity_bernoulli_inverted_exponent_erratum`,
  `Papers.arxiv_2606_22629.sample_complexity_fixed_card_inverted_exponent_erratum`,
  `Papers.arxiv_2606_22629.sample_complexity_delta_near_one_erratum`.

## Formalization Notes

Documents four statement discrepancies in `arXiv:2606.22629v1`:
1. Section 2 (`lines 410–413`) states that $K_n = \frac{1}{n}\sum_{k=1}^n \mathbf{x}_k^\top
   \mathbf{A}^3 \mathbf{x}_k$ is unbiased for $\Delta(\mathcal{G})$; since
   $\mathbb{E}[K_n] = \mathrm{Tr}(\mathbf{A}^3) = 6\Delta(\mathcal{G})$, the unbiased triangle-count
   estimator is $\frac{1}{6} K_n$
   (`integral_one_sixth_classicalTriangleTraceEst_eq_card_cliqueFinset`).
2. Section 3.1, Remark 1 (`lines 487–496`) writes $\mathrm{Tr}(\mathbf{Z}) \mathbf{\Lambda}$ in
   place of $\mathrm{Tr}(\mathbf{Z}\mathbf{\Lambda})\mathbf{\Lambda}$ for
   $\mathbf{y} \sim \mathcal{N}(\mathbf{0}, \mathbf{\Lambda})$ when
   $\mathbf{\Lambda} \neq \mathbf{I}$ (`Matrix.matrixExpectation_gaussian_outer_sandwich`).
3. Section 3.2.2 (`lines 655–658`) and Proposition 1 (`\label{eqn:2nd_moment}`, `lines 699–705`)
   replace $\mathrm{Tr}(\mathrm{Diag}(\mathbf{A}\mathrm{Diag}(\mathbf{A}^2)\mathbf{A})\mathbf{A}^2)$
   by $\mathrm{Tr}(\mathbf{A}^2\mathrm{Diag}(\mathbf{A}^4))$ and omit the $(n p_1^6)^{-1}$ and
   $(1 - n^{-1})\mathrm{Tr}(\mathbf{A}^3)^2$ normalization terms for $L_n$
   (`integral_sq_partialTraceSample_eq`, `integral_sq_partialTraceEstByProb_eq`).
4. Section 3.3, Proposition 2 (`\label{pro:sample_complexity}`, `lines 715–723`) writes the sample
   threshold with $p_1^6$ in the numerator ($n_0 = C p_1^6 \varepsilon^{-2}\log(\delta^{-1})$) and
   allows $n_0 \le 1$ when $p_1$ is small or $\delta$ is close to $1$, whereas single-sample
   estimates have scale $p_1^{-3}$ (`measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta`,
   `measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta_bernstein`).
-/

public section

namespace Papers.arxiv_2606_22629

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped BigOperators Matrix unitInterval

/-! ### 1. Verbatim Second-Moment Expression and Algebraic Comparison -/

section PaperSecondMoment

/-- Unscaled six-term trace combination combining the two diagonal fourth-degree trace terms under
the single coefficient `p₁ * (p₁ ^ 2 - p₂ ^ 2)`. -/
noncomputable def paperSecondMomentFormula {V : Type*} [Fintype V] [DecidableEq V]
    (p₁ p₂ : ℝ) (A : Matrix V V ℝ) : ℝ :=
  (p₁ + p₂) * p₂ ^ 2 * (A ^ 6).trace +
    p₁ * (p₁ ^ 2 - p₂ ^ 2) * (A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace +
    (4 * p₂ ^ 2 * (p₁ - p₂) - 2 * p₂ ^ 3) * (A ^ 3 * Matrix.diagonal (A ^ 3).diag).trace +
    p₂ ^ 3 * ((A ^ 3).trace) ^ 2 +
    2 * p₂ * (p₁ - p₂) * (p₁ - 3 * p₂) * ((A ⊙ (A ^ 2)) ^ 2).trace -
    2 * p₂ * (p₁ - p₂) ^ 2 * ((A ⊙ A) ^ 3).trace

/-- Definitional expansion of `paperSecondMomentFormula`. -/
theorem paperSecondMomentFormula_def {V : Type*} [Fintype V] [DecidableEq V]
    (p₁ p₂ : ℝ) (A : Matrix V V ℝ) :
    paperSecondMomentFormula p₁ p₂ A =
      (p₁ + p₂) * p₂ ^ 2 * (A ^ 6).trace +
        p₁ * (p₁ ^ 2 - p₂ ^ 2) * (A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace +
        (4 * p₂ ^ 2 * (p₁ - p₂) - 2 * p₂ ^ 3) * (A ^ 3 * Matrix.diagonal (A ^ 3).diag).trace +
        p₂ ^ 3 * ((A ^ 3).trace) ^ 2 +
        2 * p₂ * (p₁ - p₂) * (p₁ - 3 * p₂) * ((A ⊙ (A ^ 2)) ^ 2).trace -
        2 * p₂ * (p₁ - p₂) ^ 2 * ((A ⊙ A) ^ 3).trace := by
  rfl

/-- `paperSecondMomentFormula` vanishes on the zero matrix. -/
@[simp, grind =]
theorem paperSecondMomentFormula_zero_matrix {V : Type*} [Fintype V] [DecidableEq V]
    (p₁ p₂ : ℝ) :
    paperSecondMomentFormula p₁ p₂ (0 : Matrix V V ℝ) = 0 := by
  simp [paperSecondMomentFormula_def]

/-- Exact algebraic difference between `paperSecondMomentFormula` and
`unscaledSecondMomentFormula`. -/
theorem paperSecondMomentFormula_sub_unscaledSecondMomentFormula
    {V : Type*} [Fintype V] [DecidableEq V] (p₁ p₂ : ℝ) (A : Matrix V V ℝ) :
    paperSecondMomentFormula p₁ p₂ A - unscaledSecondMomentFormula p₁ p₂ A =
      p₁ * (p₁ - p₂) ^ 2 *
        ((A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace -
          (Matrix.diagonal (A * Matrix.diagonal (A ^ 2).diag * A).diag * A ^ 2).trace) := by
  rw [paperSecondMomentFormula_def, unscaledSecondMomentFormula_def]
  ring

end PaperSecondMoment

/-! ### 2. Gaussian Fourth-Moment Covariance-Trace Witness -/

section GaussianCovTraceWitness

/-- Concrete positive-definite covariance and symmetric matrix witness on `Fin 2` (`Λ = diagonal
![2, 1]`, `Z = diagonal ![1, 0]`): under `multivariateGaussian 0 Λ`, the fourth-moment matrix
expectation `E[(y yᵀ) Z (y yᵀ)]` has `(0, 0)` entry `12`, whereas `Λ * (Z + Zᵀ) * Λ + Z.trace • Λ`
has `(0, 0)` entry `10`, so the two matrices are not equal. -/
theorem gaussian_outer_sandwich_cov_trace_erratum_witness :
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 Λ
    Λ.PosDef ∧
      Z.IsSymm ∧
      HasLaw y (multivariateGaussian 0 Λ) μ ∧
      (Matrix.matrixExpectation μ
        (fun ω ↦ Matrix.vecMulVec (fun i ↦ y ω i) (fun i ↦ y ω i) * Z *
          Matrix.vecMulVec (fun i ↦ y ω i) (fun i ↦ y ω i))) 0 0 = 12 ∧
      (Λ * (Z + Zᵀ) * Λ + Z.trace • Λ) 0 0 = 10 ∧
      Matrix.matrixExpectation μ
        (fun ω ↦ Matrix.vecMulVec (fun i ↦ y ω i) (fun i ↦ y ω i) * Z *
          Matrix.vecMulVec (fun i ↦ y ω i) (fun i ↦ y ω i)) ≠
        Λ * (Z + Zᵀ) * Λ + Z.trace • Λ := by
  intro Λ Z y μ
  have hΛ : Λ.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> norm_num
  have hZ : Z.IsSymm := Matrix.isSymm_diagonal ![1, 0]
  have hy : HasLaw y (multivariateGaussian 0 Λ) μ := ⟨aemeasurable_id, by simp [μ, y]⟩
  obtain ⟨_, h12, h10, hne⟩ :=
    Matrix.exists_not_isPairwiseSymmSubset_and_gaussian_cov_trace_witness_fin_two.2
  exact ⟨hΛ, hZ, hy, h12, h10, hne⟩

end GaussianCovTraceWitness

/-! ### 3. Triangle-Plus-Isolated-Vertices Family and Graph Counterexamples -/

section K3PlusIsolated

/-- The simple graph on `Fin N` consisting of a complete triangle on vertices with value `< 3`
together with isolated vertices on all remaining coordinates. -/
def k3PlusIsolated (N : ℕ) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ u.val < 3 ∧ v.val < 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of adjacency in `k3PlusIsolated`. -/
theorem k3PlusIsolated_def (N : ℕ) (u v : Fin N) :
    (k3PlusIsolated N).Adj u v ↔ u ≠ v ∧ u.val < 3 ∧ v.val < 3 := by
  rfl

/-- Characterization of adjacency in `k3PlusIsolated`. -/
@[simp, grind =]
theorem k3PlusIsolated_adj (N : ℕ) (u v : Fin N) :
    (k3PlusIsolated N).Adj u v ↔ u ≠ v ∧ u.val < 3 ∧ v.val < 3 := by
  rfl

/-- Decidable adjacency instance for `k3PlusIsolated`. -/
instance instDecidableRelK3PlusIsolatedAdj (N : ℕ) : DecidableRel (k3PlusIsolated N).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ u.val < 3 ∧ v.val < 3) (k3PlusIsolated_adj N u v).symm

/-- For every `3 ≤ N`, `k3PlusIsolated N` has exactly one triangle (`{0, 1, 2}`). -/
theorem card_cliqueFinset_three_k3PlusIsolated {N : ℕ} (hN : 3 ≤ N) :
    ((k3PlusIsolated N).cliqueFinset 3).card = 1 := by
  let v₀ : Fin N := ⟨0, by omega⟩
  let v₁ : Fin N := ⟨1, by omega⟩
  let v₂ : Fin N := ⟨2, by omega⟩
  have hclq : (k3PlusIsolated N).cliqueFinset 3 = {({v₀, v₁, v₂} : Finset (Fin N))} := by
    ext s
    simp only [mem_cliqueFinset_iff, Finset.mem_singleton]
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · have hsub : s ⊆ ({v₀, v₁, v₂} : Finset (Fin N)) := fun u hu ↦ by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by rw [hs.card_eq]; decide)
        obtain ⟨w, hw, huw⟩ : ∃ w ∈ s, u ≠ w := by
          rcases eq_or_ne u a with rfl | hua
          · exact ⟨b, hb, hab⟩
          · exact ⟨a, ha, hua⟩
        have hadj : (k3PlusIsolated N).Adj u w := hs.isClique hu hw huw
        have hu_lt : u.val < 3 := (k3PlusIsolated_adj N u w).mp hadj |>.2.1
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v₀, v₁, v₂]
        omega
      have hcard_le : ({v₀, v₁, v₂} : Finset (Fin N)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (by simp)))
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hs.card_eq]; exact hcard_le)
    · rw [hs]
      refine is3Clique_triple_iff.mpr ⟨?_, ?_, ?_⟩ <;>
        simp [Fin.ext_iff, v₀, v₁, v₂]
  rw [hclq, Finset.card_singleton]

/-- For every `3 ≤ N`, the adjacency cube trace of `k3PlusIsolated N` over `ℝ` equals `6`. -/
theorem trace_adjMatrix_cube_k3PlusIsolated {N : ℕ} (hN : 3 ≤ N) :
    (((k3PlusIsolated N).adjMatrix ℝ) ^ 3).trace = 6 := by
  rw [trace_adjMatrix_cube_eq_six_mul_card_cliqueFinset (k3PlusIsolated N),
    card_cliqueFinset_three_k3PlusIsolated hN]
  norm_num

end K3PlusIsolated

section ClassicalAndSecondMomentErrata

/-- On `⊤ : SimpleGraph (Fin 3)` (`(cliqueFinset 3).card = 1`), for every positive sample count
`n > 0` under product Rademacher probing, `classicalTriangleTraceEst` has expectation `6`, which
strictly differs from `(cliqueFinset 3).card = 1` (whereas `(1 / 6) * classicalTriangleTraceEst`
has expectation `1`). -/
theorem classicalTriangleTraceEst_vs_cliqueFinset_card_erratum_witness :
    let G := (⊤ : SimpleGraph (Fin 3))
    (G.cliqueFinset 3).card = 1 ∧
      ∀ n : ℕ, 0 < n →
        let P : Measure (Fin n × Fin 3 → ℝ) :=
          Measure.pi fun _ : Fin n × Fin 3 ↦ TauCeti.Probability.rademacherMeasure
        (∫ ω, classicalTriangleTraceEst (G.adjMatrix ℝ) n (fun k i ω ↦ ω (k, i)) ω ∂P = 6) ∧
          (∫ ω, (1 / 6 : ℝ) *
              classicalTriangleTraceEst (G.adjMatrix ℝ) n (fun k i ω ↦ ω (k, i)) ω ∂P =
            ((G.cliqueFinset 3).card : ℝ)) ∧
          (∫ ω, classicalTriangleTraceEst (G.adjMatrix ℝ) n (fun k i ω ↦ ω (k, i)) ω ∂P ≠
            ((G.cliqueFinset 3).card : ℝ)) := by
  intro G
  have hcard : (G.cliqueFinset 3).card = 1 := completeGraph_fin_three_triangle_trace_witness.1
  have htr : ((G.adjMatrix ℝ) ^ 3).trace = 6 :=
    completeGraph_fin_three_triangle_trace_witness.2.2.1
  refine ⟨hcard, fun n hn ↦ ?_⟩
  intro P
  let x : Fin n → Fin 3 → (Fin n × Fin 3 → ℝ) → ℝ := fun k i ω ↦ ω (k, i)
  have hindep : iIndepFun (fun p : Fin n × Fin 3 ↦ x p.1 p.2) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hx (k : Fin n) (i : Fin 3) : HasLaw (x k i) TauCeti.Probability.rademacherMeasure P :=
    ⟨(measurable_pi_apply (k, i)).aemeasurable, (measurePreserving_eval _ (k, i)).map_eq⟩
  have h6 : ∫ ω, classicalTriangleTraceEst (G.adjMatrix ℝ) n x ω ∂P = 6 := by
    rw [integral_classicalTriangleTraceEst_eq_trace_rademacher (G.adjMatrix ℝ) hn hindep hx, htr]
  have h1 : ∫ ω, (1 / 6 : ℝ) * classicalTriangleTraceEst (G.adjMatrix ℝ) n x ω ∂P =
      ((G.cliqueFinset 3).card : ℝ) :=
    integral_one_sixth_classicalTriangleTraceEst_eq_card_cliqueFinset G hn hindep hx
  refine ⟨h6, h1, ?_⟩
  rw [h6, hcard]
  norm_num

private lemma completeGraph_fin_three_diag_four_traces :
    let A := ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ)
    (A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace = 36 ∧
      (Matrix.diagonal (A * Matrix.diagonal (A ^ 2).diag * A).diag * A ^ 2).trace = 24 := by
  intro A
  have hA (i j : Fin 3) : A i j = if i = j then 0 else 1 := by
    fin_cases i <;> fin_cases j <;> simp [A]
  have hA2 (i j : Fin 3) : (A ^ 2) i j = if i = j then 2 else 1 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [hA]
    fin_cases i <;> fin_cases j <;> norm_num
  have hA4 (i j : Fin 3) : (A ^ 4) i j = if i = j then 6 else 5 := by
    rw [show A ^ 4 = A ^ 2 * A ^ 2 from by rw [← pow_add], Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [hA2]
    fin_cases i <;> fin_cases j <;> norm_num
  have hdiag2 : Matrix.diagonal (A ^ 2).diag = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    rw [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    simp_rw [Matrix.diag_apply, hA2]
    split_ifs <;> norm_num
  refine ⟨?_, ?_⟩
  · simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diag_apply,
      Fin.sum_univ_three, hA2, hA4]
    norm_num
  · rw [hdiag2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← sq]
    simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.diag_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, hA2]
    norm_num

/-- On `⊤ : SimpleGraph (Fin 3)` with `uniformBoolSubsetMeasure (Fin 3) 2` (`p₁ = 2 / 3`,
`p₂ = 1 / 3`), `paperSecondMomentFormula (2 / 3) (1 / 3) A` evaluates to `50 / 3`, which strictly
differs from the unscaled single-sample second moment (`142 / 9`) and from the normalized estimator
second moments at `n = 1` (`5751 / 32`) and `n = 2` (`6903 / 64`). -/
theorem second_moment_formula_erratum_witness :
    let G := (⊤ : SimpleGraph (Fin 3))
    let A := G.adjMatrix ℝ
    let ν := uniformBoolSubsetMeasure (Fin 3) 2 (by decide)
    IsPairwiseSymmSubset ν boolSubset (2 / 3 : ℝ) (1 / 3 : ℝ) ∧
      paperSecondMomentFormula (2 / 3 : ℝ) (1 / 3 : ℝ) A = 50 / 3 ∧
      (∫ ω, (partialTraceSample A (partialTraceProdSubset 0 0)
            (partialTraceProdSubset 0 1) (partialTraceProdSubset 0 2)
            (partialTraceProdProbe 0) ω) ^ 2
          ∂(partialTraceProdMeasure (Fin 3) 1 ν) = 142 / 9) ∧
      (∫ ω, (partialTraceSample A (partialTraceProdSubset 0 0)
            (partialTraceProdSubset 0 1) (partialTraceProdSubset 0 2)
            (partialTraceProdProbe 0) ω) ^ 2
          ∂(partialTraceProdMeasure (Fin 3) 1 ν) ≠
        paperSecondMomentFormula (2 / 3 : ℝ) (1 / 3 : ℝ) A) ∧
      (∫ ω, (partialTraceEst 3 2 1 A partialTraceProdSubset partialTraceProdProbe ω) ^ 2
          ∂(partialTraceProdMeasure (Fin 3) 1 ν) = 5751 / 32) ∧
      (∫ ω, (partialTraceEst 3 2 1 A partialTraceProdSubset partialTraceProdProbe ω) ^ 2
          ∂(partialTraceProdMeasure (Fin 3) 1 ν) ≠
        paperSecondMomentFormula (2 / 3 : ℝ) (1 / 3 : ℝ) A) ∧
      (∫ ω, (partialTraceEst 3 2 2 A partialTraceProdSubset partialTraceProdProbe ω) ^ 2
          ∂(partialTraceProdMeasure (Fin 3) 2 ν) = 6903 / 64) ∧
      (∫ ω, (partialTraceEst 3 2 2 A partialTraceProdSubset partialTraceProdProbe ω) ^ 2
          ∂(partialTraceProdMeasure (Fin 3) 2 ν) ≠
        paperSecondMomentFormula (2 / 3 : ℝ) (1 / 3 : ℝ) A) := by
  intro G A ν
  have hν : IsPairwiseSymmSubset ν boolSubset (2 / 3 : ℝ) (1 / 3 : ℝ) := by
    simpa [Fintype.card_fin,
      show (2 : ℝ) * ((2 : ℝ) - 1) / ((3 : ℝ) * ((3 : ℝ) - 1)) = 1 / 3 by norm_num,
      show (2 : ℝ) / (3 : ℕ) = 2 / 3 by norm_num] using
      isPairwiseSymmSubset_uniformBoolSubsetMeasure (Fin 3) 2 (by decide)
  obtain ⟨ht36, ht24⟩ := completeGraph_fin_three_diag_four_traces
  obtain ⟨hunscaled, hest1, _, hest2, _⟩ := completeGraph_fin_three_secondMoment_witness
  have hsub := paperSecondMomentFormula_sub_unscaledSecondMomentFormula (2 / 3 : ℝ) (1 / 3 : ℝ) A
  have hpaper : paperSecondMomentFormula (2 / 3 : ℝ) (1 / 3 : ℝ) A = 50 / 3 := by
    rw [hunscaled, ht36, ht24] at hsub
    linarith
  have hsamp :
      ∫ ω, (partialTraceSample A (partialTraceProdSubset 0 0)
          (partialTraceProdSubset 0 1) (partialTraceProdSubset 0 2)
          (partialTraceProdProbe 0) ω) ^ 2
        ∂(partialTraceProdMeasure (Fin 3) 1 ν) = 142 / 9 := by
    rw [integral_sq_partialTraceSample_eq G.isSymm_adjMatrix
      (fun a ↦ isPairwiseSymmSubset_partialTraceProdSubset hν 0 a)
      (iIndepFun_partialTraceProdSubset ν 0)
      (indepFun_partialTraceProdProbe_subset ν 0)
      (iIndepFun_partialTraceProdProbe ν 0)
      (fun i ↦ hasLaw_partialTraceProdProbe ν 0 i), hunscaled]
  exact ⟨hν, hpaper, hsamp, by rw [hsamp, hpaper]; norm_num,
    hest1, by rw [hest1, hpaper]; norm_num,
    hest2, by rw [hest2, hpaper]; norm_num⟩

end ClassicalAndSecondMomentErrata

/-! ### 4. Sample-Complexity Counterexamples -/

section SampleComplexityErrata

private lemma exists_int_partialTraceQuadForm_adjMatrix {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S₁ S₂ S₃ : Finset V) {v : V → ℝ} (hv : ∀ i : V, v i = 1 ∨ v i = -1) :
    ∃ z : ℤ, partialTraceQuadForm (G.adjMatrix ℝ) S₁ S₂ S₃ v = (z : ℝ) := by
  have hv_int (i : V) : ∃ b : ℤ, v i = (b : ℝ) := by
    rcases hv i with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  choose b hb using hv_int
  refine ⟨∑ i : V, ∑ j : V, ∑ k : V, ∑ l : V,
    (if i ∈ S₃ then (1 : ℤ) else 0) * (if j ∈ S₂ then (1 : ℤ) else 0) *
      (if k ∈ S₁ then (1 : ℤ) else 0) *
      ((G.adjMatrix ℤ) i j * (G.adjMatrix ℤ) j k * (G.adjMatrix ℤ) k l) * (b i * b l), ?_⟩
  rw [partialTraceQuadForm_eq_sum_four]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hadj (u w : V) : (G.adjMatrix ℝ) u w = ((G.adjMatrix ℤ) u w : ℝ) := by
    by_cases h : G.Adj u w <;> simp [SimpleGraph.adjMatrix_apply, h]
  rw [hadj i j, hadj j k, hadj k l, hb i, hb l]

private lemma not_abs_mul_int_sub_six_le_one {M : ℝ} (hM : 8 ≤ M) (z : ℤ) :
    ¬ |M * (z : ℝ) - 6| ≤ 1 := by
  intro hle
  rw [abs_le] at hle
  rcases le_or_gt z 0 with hz | hz
  · have hz_r : (z : ℝ) ≤ 0 := Int.cast_nonpos.mpr hz
    have hprod : M * (z : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hz_r
    linarith
  · have hz1 : 1 ≤ z := hz
    have hz_r : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    have hprod : 8 ≤ M * (z : ℝ) := by nlinarith
    linarith

private lemma measureReal_abs_scaled_partialTraceSample_sub_six_le_one_eq_zero
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] {M : ℝ} (hM : 8 ≤ M) :
    (partialTraceProdMeasure V 1 ν).real
      {ω | |M * ∑ k : Fin 1, partialTraceSample (G.adjMatrix ℝ)
          (partialTraceProdSubset k 0) (partialTraceProdSubset k 1)
          (partialTraceProdSubset k 2) (partialTraceProdProbe k) ω - 6| ≤ 1} = 0 := by
  let P := partialTraceProdMeasure V 1 ν
  have hae_pm : ∀ᵐ ω ∂P, ∀ i : V,
      partialTraceProdProbe 0 i ω = 1 ∨ partialTraceProdProbe 0 i ω = -1 :=
    ae_all_iff.mpr fun i ↦
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (hasLaw_partialTraceProdProbe ν 0 i).map_eq
  have hnull : P {ω | |M * ∑ k : Fin 1, partialTraceSample (G.adjMatrix ℝ)
      (partialTraceProdSubset k 0) (partialTraceProdSubset k 1)
      (partialTraceProdSubset k 2) (partialTraceProdProbe k) ω - 6| ≤ 1} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_pm)
    intro hpm
    simp only [Fin.sum_univ_one, partialTraceSample_apply, Set.mem_ofPred_eq] at hω
    obtain ⟨z, hz⟩ := exists_int_partialTraceQuadForm_adjMatrix G
      (partialTraceProdSubset 0 0 ω) (partialTraceProdSubset 0 1 ω)
      (partialTraceProdSubset 0 2 ω) hpm
    rw [hz] at hω
    exact not_abs_mul_int_sub_six_le_one hM z hω
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- **Bernoulli sample-complexity exponent counterexample**: on `G = (⊤ : SimpleGraph (Fin 3))`
(`(G.cliqueFinset 3).card = 1`, `((G.adjMatrix ℝ) ^ 3).trace = 6`), with `ε = 1` and `δ = 1 / 2`,
for every `C > 0` there exists `p : Set.Icc (0 : ℝ) 1` with `0 < (p : ℝ)` such that
`C * (p : ℝ) ^ 6 * (1 : ℝ) ^ (-2 : ℤ) * Real.log ((1 / 2 : ℝ)⁻¹) ≤ 1` (so `n = 1` meets the
threshold), yet under `partialTraceProdMeasure (Fin 3) 1 (bernoulliSubsetMeasure (Fin 3) p)` the
concentration event `|partialTraceEstByProb (p : ℝ) 1 ... - 6| ≤ 1` has probability strictly below
`1 - 1 / 2`. -/
theorem sample_complexity_bernoulli_inverted_exponent_erratum :
    let G := (⊤ : SimpleGraph (Fin 3))
    (G.cliqueFinset 3).card = 1 ∧
      ((G.adjMatrix ℝ) ^ 3).trace = 6 ∧
      ∀ C : ℝ, 0 < C →
        ∃ p : I, 0 < (p : ℝ) ∧
          let ν := bernoulliSubsetMeasure (Fin 3) p
          let P := partialTraceProdMeasure (Fin 3) 1 ν
          IsPairwiseSymmSubset ν boolSubset (p : ℝ) ((p : ℝ) ^ 2) ∧
            C * (p : ℝ) ^ 6 * (1 : ℝ) ^ (-2 : ℤ) * Real.log ((1 / 2 : ℝ)⁻¹) ≤ 1 ∧
            P.real {ω | |partialTraceEstByProb (p : ℝ) 1 (G.adjMatrix ℝ)
                partialTraceProdSubset partialTraceProdProbe ω - 6| ≤ 1} <
              1 - (1 / 2 : ℝ) := by
  intro G
  have hcard : (G.cliqueFinset 3).card = 1 := completeGraph_fin_three_triangle_trace_witness.1
  have htr : ((G.adjMatrix ℝ) ^ 3).trace = 6 :=
    completeGraph_fin_three_triangle_trace_witness.2.2.1
  refine ⟨hcard, htr, fun C hC ↦ ?_⟩
  let B : ℝ := max 1 (C * Real.log ((1 / 2 : ℝ)⁻¹))
  have hB_ge : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := by linarith
  let pval : ℝ := 1 / (2 * B)
  have hp_pos : 0 < pval := by positivity
  have hp_half : pval ≤ 1 / 2 := by
    dsimp only [pval]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  let p : I := ⟨pval, hp_pos.le, hp_half.trans (by norm_num)⟩
  refine ⟨p, hp_pos, isPairwiseSymmSubset_bernoulliSubsetMeasure (Fin 3) p, ?_, ?_⟩
  · have hlog_nonneg : 0 ≤ Real.log ((1 / 2 : ℝ)⁻¹) :=
      Real.log_nonneg (by norm_num)
    have hCB_le : C * Real.log ((1 / 2 : ℝ)⁻¹) ≤ B := le_max_right _ _
    have hp6_le : pval ^ 6 ≤ pval := by
      have hp1 : pval ≤ 1 := hp_half.trans (by norm_num)
      calc
        pval ^ 6 = pval * pval ^ 5 := by ring
        _ ≤ pval * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hp_pos.le hp1) hp_pos.le
        _ = pval := mul_one _
    have hmul : C * pval ^ 6 * (1 : ℝ) ^ (-2 : ℤ) * Real.log ((1 / 2 : ℝ)⁻¹) ≤ B * pval := by
      calc
        C * pval ^ 6 * (1 : ℝ) ^ (-2 : ℤ) * Real.log ((1 / 2 : ℝ)⁻¹)
            = (C * Real.log ((1 / 2 : ℝ)⁻¹)) * pval ^ 6 := by norm_num; ring
        _ ≤ B * pval := mul_le_mul hCB_le hp6_le (by positivity) hB_pos.le
    have hBp : B * pval = 1 / 2 := by
      dsimp only [pval]
      field_simp [hB_pos.ne']
    exact hmul.trans (by linarith)
  · have hM : 8 ≤ ((1 : ℝ) * (p : ℝ) ^ 3)⁻¹ := by
      rw [one_mul, le_inv_comm₀ (by norm_num) (pow_pos hp_pos 3)]
      calc
        (p : ℝ) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hp_pos.le hp_half 3
        _ = (8 : ℝ)⁻¹ := by norm_num
    simp_rw [partialTraceEstByProb_apply, Nat.cast_one]
    rw [measureReal_abs_scaled_partialTraceSample_sub_six_le_one_eq_zero G _ hM]
    norm_num

/-- **Fixed-cardinality sample-complexity exponent counterexample**: under deterministic subset
cardinality `T = 1` (`uniformBoolSubsetMeasure (Fin N) 1`) on `k3PlusIsolated N`, for every `C > 0`
there exists `N : ℕ` with `7 ≤ N` such that `k3PlusIsolated N` has `1` triangle and
`((k3PlusIsolated N).adjMatrix ℝ ^ 3).trace = 6`, `n = 1` satisfies
`C * ((1 / N : ℝ) ^ 6) * (1 : ℝ) ^ (-2 : ℤ) * Real.log ((1 / 2 : ℝ)⁻¹) ≤ 1`, yet the concentration
event `|partialTraceEst N 1 1 ... - 6| ≤ 1` has probability strictly below `1 - 1 / 2`. -/
theorem sample_complexity_fixed_card_inverted_exponent_erratum :
    ∀ C : ℝ, 0 < C →
      ∃ (N : ℕ) (hN : 7 ≤ N),
        let G := k3PlusIsolated N
        let ν := uniformBoolSubsetMeasure (Fin N) 1 (by rw [Fintype.card_fin]; omega)
        let P := partialTraceProdMeasure (Fin N) 1 ν
        (G.cliqueFinset 3).card = 1 ∧
          ((G.adjMatrix ℝ) ^ 3).trace = 6 ∧
          IsPairwiseSymmSubset ν boolSubset (1 / (N : ℝ)) 0 ∧
          C * ((1 / (N : ℝ)) ^ 6) * (1 : ℝ) ^ (-2 : ℤ) * Real.log ((1 / 2 : ℝ)⁻¹) ≤ 1 ∧
          P.real {ω | |partialTraceEst N 1 1 (G.adjMatrix ℝ)
              partialTraceProdSubset partialTraceProdProbe ω - 6| ≤ 1} <
            1 - (1 / 2 : ℝ) := by
  intro C hC
  let N : ℕ := max 7 ⌈C * Real.log ((1 / 2 : ℝ)⁻¹)⌉₊
  have hN : 7 ≤ N := le_max_left _ _
  have hN3 : 3 ≤ N := by omega
  have hNr_ge7 : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by linarith
  refine ⟨N, hN, card_cliqueFinset_three_k3PlusIsolated hN3,
    trace_adjMatrix_cube_k3PlusIsolated hN3, ?_, ?_, ?_⟩
  · simpa [Fintype.card_fin] using
      isPairwiseSymmSubset_uniformBoolSubsetMeasure (Fin N) 1 (by rw [Fintype.card_fin]; omega)
  · have hCB_le_N : C * Real.log ((1 / 2 : ℝ)⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 7 _)
    have hN_le_N6 : (N : ℝ) ≤ (N : ℝ) ^ 6 := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
      calc
        (N : ℝ) = (N : ℝ) * 1 := (mul_one _).symm
        _ ≤ (N : ℝ) * (N : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ h1) hNr_pos.le
        _ = (N : ℝ) ^ 6 := by ring
    have hCB_le_N6 : C * Real.log ((1 / 2 : ℝ)⁻¹) ≤ (N : ℝ) ^ 6 := hCB_le_N.trans hN_le_N6
    calc
      C * ((1 / (N : ℝ)) ^ 6) * (1 : ℝ) ^ (-2 : ℤ) * Real.log ((1 / 2 : ℝ)⁻¹)
          = (C * Real.log ((1 / 2 : ℝ)⁻¹)) / (N : ℝ) ^ 6 := by
              rw [one_div, inv_pow, zpow_neg, zpow_ofNat]
              norm_num
              ring
      _ ≤ 1 := (div_le_one (pow_pos hNr_pos 6)).mpr hCB_le_N6
  · have hM : 8 ≤ (N : ℝ) ^ 3 / ((1 : ℝ) * (1 : ℝ) ^ 3) := by
      have h7 : (7 : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hNr_ge7 3
      linarith
    simp_rw [partialTraceEst_apply, Nat.cast_one]
    rw [measureReal_abs_scaled_partialTraceSample_sub_six_le_one_eq_zero (k3PlusIsolated N) _ hM]
    norm_num

/-- **Small-`log(δ⁻¹)` sample-complexity counterexample**: on fixed `G = (⊤ : SimpleGraph (Fin 3))`
(`N = 3`) with fixed deterministic subset cardinality `T = 1` (`p₁ = 1 / 3`), the single-sample
concentration event `|partialTraceEst 3 1 1 (G.adjMatrix ℝ) ... - 6| ≤ 1` has probability `0`;
consequently, for every `C > 0` there exists `δ ∈ (0, 1)` such that
`C * (1 / 3 : ℝ) ^ 6 * (1 : ℝ) ^ (-2 : ℤ) * Real.log (δ⁻¹) ≤ 1` (so `n = 1` meets the threshold)
while the concentration probability `0` is strictly below `1 - δ`. -/
theorem sample_complexity_delta_near_one_erratum :
    let G := (⊤ : SimpleGraph (Fin 3))
    let ν := uniformBoolSubsetMeasure (Fin 3) 1 (by decide)
    let P := partialTraceProdMeasure (Fin 3) 1 ν
    (G.cliqueFinset 3).card = 1 ∧
      ((G.adjMatrix ℝ) ^ 3).trace = 6 ∧
      IsPairwiseSymmSubset ν boolSubset (1 / 3 : ℝ) 0 ∧
      P.real {ω | |partialTraceEst 3 1 1 (G.adjMatrix ℝ)
          partialTraceProdSubset partialTraceProdProbe ω - 6| ≤ 1} = 0 ∧
      ∀ C : ℝ, 0 < C →
        ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
          C * (1 / 3 : ℝ) ^ 6 * (1 : ℝ) ^ (-2 : ℤ) * Real.log (δ⁻¹) ≤ 1 ∧
          P.real {ω | |partialTraceEst 3 1 1 (G.adjMatrix ℝ)
              partialTraceProdSubset partialTraceProdProbe ω - 6| ≤ 1} < 1 - δ := by
  intro G ν P
  have hcard : (G.cliqueFinset 3).card = 1 := completeGraph_fin_three_triangle_trace_witness.1
  have htr : ((G.adjMatrix ℝ) ^ 3).trace = 6 :=
    completeGraph_fin_three_triangle_trace_witness.2.2.1
  have hν : IsPairwiseSymmSubset ν boolSubset (1 / 3 : ℝ) 0 := by
    simpa [Fintype.card_fin, show (1 : ℝ) / (3 : ℕ) = 1 / 3 by norm_num] using
      isPairwiseSymmSubset_uniformBoolSubsetMeasure (Fin 3) 1 (by decide)
  have hprob0 : P.real {ω | |partialTraceEst 3 1 1 (G.adjMatrix ℝ)
      partialTraceProdSubset partialTraceProdProbe ω - 6| ≤ 1} = 0 := by
    have hM : 8 ≤ (3 : ℝ) ^ 3 / ((1 : ℝ) * (1 : ℝ) ^ 3) := by norm_num
    simp_rw [partialTraceEst_apply, Nat.cast_ofNat, Nat.cast_one]
    exact measureReal_abs_scaled_partialTraceSample_sub_six_le_one_eq_zero G ν hM
  refine ⟨hcard, htr, hν, hprob0, fun C hC ↦ ?_⟩
  let u : ℝ := min 1 (729 / C)
  have hu_pos : 0 < u := lt_min zero_lt_one (div_pos (by norm_num) hC)
  let δ : ℝ := (1 + u / 2)⁻¹
  have h1u_gt1 : 1 < 1 + u / 2 := by linarith
  have h1u_pos : 0 < 1 + u / 2 := by linarith
  have hδ_pos : 0 < δ := inv_pos.mpr h1u_pos
  have hδ_lt1 : δ < 1 := inv_lt_one_of_one_lt₀ h1u_gt1
  refine ⟨δ, hδ_pos, hδ_lt1, ?_, by rw [hprob0]; linarith⟩
  have hlog : Real.log (δ⁻¹) ≤ 729 / C := by
    have hinv : δ⁻¹ = 1 + u / 2 := inv_inv (1 + u / 2)
    rw [hinv]
    calc
      Real.log (1 + u / 2) ≤ (1 + u / 2) - 1 := Real.log_le_sub_one_of_pos h1u_pos
      _ = u / 2 := by ring
      _ ≤ u := by linarith
      _ ≤ 729 / C := min_le_right 1 (729 / C)
  calc
    C * (1 / 3 : ℝ) ^ 6 * (1 : ℝ) ^ (-2 : ℤ) * Real.log (δ⁻¹)
        = (C / 729) * Real.log (δ⁻¹) := by
            rw [show (1 : ℝ) ^ (-2 : ℤ) = 1 by norm_num,
              show (1 / 3 : ℝ) ^ 6 = 1 / 729 by norm_num]
            ring
    _ ≤ (C / 729) * (729 / C) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 1 := by field_simp [hC.ne']

end SampleComplexityErrata

end Papers.arxiv_2606_22629
