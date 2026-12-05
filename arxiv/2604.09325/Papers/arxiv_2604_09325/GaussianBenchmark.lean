module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elise Bonnet-Weill, Virginie Ehrlacher,
   and Luca Nenna, "A reduced-order model for parametrized Optimal Transport problems",
   arXiv:2604.09325v1, https://arxiv.org/abs/2604.09325v1. Original paper copyright (c) 2026
   Elise Bonnet-Weill, Virginie Ehrlacher, Luca Nenna, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09325.ErrorEstimation
public import Papers.arxiv_2604_09325.ExistenceRank

/-!
# 1D Discretized Gaussian Benchmark and Section 4.1 Standing-Assumption Counterexamples

Formalization of the 1D numerical benchmark setting from Section 5.1 of Elise Bonnet-Weill,
Virginie Ehrlacher, and Luca Nenna, *A reduced-order model for parametrized Optimal Transport
problems* (`arXiv:2604.09325v1`), an end-to-end joint intended-domain witness on the paper's exact
$\mathcal{N}_x = \mathcal{N}_y = 100$ discretized Gaussian configuration, and standing-assumption
counterexamples for the two mathematical discrepancies in Section 4.1.

## Main declarations (in `namespace Papers.arxiv_2604_09325`)

- **Section 5.1 1D grid, quadratic cost, and normalized Gaussian marginals**:
  `grid1DPoint`, `grid1DPoint_def`,
  `strictMono_grid1DPoint`, `neg_one_lt_grid1DPoint`,
  `grid1DPoint_le_one`, `quadCost1D`,
  `quadCost1D_def`, `quadCost1D_apply`,
  `quadCost1D_nonneg`, `quadCost1D_self`,
  `quadCost1D_eq_zero_iff`, `discreteGaussianWeight`,
  `discreteGaussianWeight_def`, `discreteGaussianWeight_pos`,
  `discreteGaussianMarginal`, `discreteGaussianMarginal_def`,
  `discreteGaussianMarginal_apply`,
  `discreteGaussianMarginal_pos`,
  `isProbDist_discreteGaussianMarginal`,
  `linearIndependent_pair_discreteGaussianMarginal`.
- **End-to-end joint witness on the exact $\mathcal{N}_x = \mathcal{N}_y = 100$ benchmark**:
  `gaussian1D_benchmark_N100_joint_witness`.
- **Section 4.1 standing-assumption counterexamples**:
  `erratum_cTransform_sign_gramSchmidt_counterexample`,
  `erratum_alg_EIM_step11_counterexample`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2604.09325v1`):
- Section 5.1, "The setting" (lines 1442–1458):
  `grid1DPoint`, `quadCost1D`,
  `discreteGaussianWeight`, `discreteGaussianMarginal`,
  `isProbDist_discreteGaussianMarginal`,
  `linearIndependent_pair_discreteGaussianMarginal`,
  `gaussian1D_benchmark_N100_joint_witness`.
- Section 4.1, combined $c$-transform estimator display (line 1295):
  `erratum_cTransform_sign_gramSchmidt_counterexample`.
- Section 4.1, `\label{alg: EIM}` offline greedy step 11 (lines 1350–1378):
  `erratum_alg_EIM_step11_counterexample`.

## Formalization Notes

1. Section 4.1 combined $c$-transform estimator display (`main.tex` line 1295 of
   `arXiv:2604.09325v1`): `erratum_cTransform_sign_gramSchmidt_counterexample`
   refutes the reversed-sign combined bound on `Fin 3` under all standing and algorithmic
   assumptions (`quadCost1D 3 3`, linearly independent probability marginals, all four extreme
   points in the snapshot training set with high-fidelity optimal transport plans, Gram–Schmidt
   dual bases, and an interior parameter).
2. Section 4.1 `\label{alg: EIM}` step 11 (`main.tex` line 1363 of `arXiv:2604.09325v1`):
   `erratum_alg_EIM_step11_counterexample` exhibits two linearly independent
   discrete $c$-transforms of high-fidelity dual-optimal Kantorovich potentials on `Fin 2` for
   which maximizing $|\mathbf{g}^2_j|$ selects the already-interpolated index $j_1$ where the
   normalization denominator $(\mathbf{g}^2 - \mathcal{I}_1[\mathbf{g}^2])_{j_2}$ in step 12
   vanishes, whereas maximizing the residual norm
   $|(\mathbf{g}^2 - \mathcal{I}_1[\mathbf{g}^2])_j|$ (`eimGreedyStep`) selects a distinct
   index with nonzero denominator and produces a unit lower-triangular EIM basis.
3. Section 5.1 discrete Gaussian marginals (`main.tex` lines 1446–1458 of `arXiv:2604.09325v1`):
   the displayed denominators index from $0$ while grid points are $1$-indexed, the denominator
   exponent of $\boldsymbol{\nu}_0^j$ omits the leading minus sign, and line 1458 prints
   $m^\nu_0 = 1/2$ in place of $m^\nu_1 = 1/2$ (`discreteGaussianMarginal`
   normalizes over the $N$ grid points so `ProbabilityTheory.IsProbDist` holds).
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2604_09325

open ProbabilityTheory (IsProbDist isProbDist_iff)

/-! ### 1. Section 5.1 1D Discretized Grid, Quadratic Cost, and Normalized Gaussian Marginals -/

section GridAndQuadCost

/-- Discretized 1D grid point $x_i = -1 + \frac{2(i + 1)}{N}$ on $(-1, 1]$ for `0`-indexed
`i : Fin N` corresponding to the $1$-indexed grid $\{x_1, \dots, x_N\}$. -/
def grid1DPoint (N : ℕ) (i : Fin N) : ℝ := -1 + 2 * (i.val + 1 : ℝ) / (N : ℝ)
theorem grid1DPoint_def (N : ℕ) (i : Fin N) :
    grid1DPoint N i = -1 + 2 * (i.val + 1 : ℝ) / (N : ℝ) := rfl

/-- The 1D grid map `grid1DPoint N` is strictly increasing when `N ≥ 1`. -/
theorem strictMono_grid1DPoint (N : ℕ) [NeZero N] : StrictMono (grid1DPoint N) := by
  intro i j hij
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hij' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
  have hdiv : 2 * (i.val + 1 : ℝ) / (N : ℝ) < 2 * (j.val + 1 : ℝ) / (N : ℝ) :=
    div_lt_div_of_pos_right (by linarith) hN
  rw [grid1DPoint_def, grid1DPoint_def]; linarith

/-- Every 1D grid point `grid1DPoint N i` is strictly greater than `-1` when `N ≥ 1`. -/
theorem neg_one_lt_grid1DPoint (N : ℕ) [NeZero N] (i : Fin N) : -1 < grid1DPoint N i := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hpos : 0 < 2 * (i.val + 1 : ℝ) / (N : ℝ) := by positivity
  rw [grid1DPoint_def]; linarith

/-- Every 1D grid point `grid1DPoint N i` is at most `1` when `N ≥ 1`. -/
theorem grid1DPoint_le_one (N : ℕ) [NeZero N] (i : Fin N) : grid1DPoint N i ≤ 1 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hi : (i.val + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hdiv : 2 * (i.val + 1 : ℝ) / (N : ℝ) ≤ 2 := (div_le_iff₀ hN).mpr (by linarith)
  rw [grid1DPoint_def]; linarith

/-- Squared Euclidean 1D optimal transport cost matrix $\mathbf{C}_{ij} = (y_j - x_i)^2$ on
`Fin Nx × Fin Ny`. -/
def quadCost1D (Nx Ny : ℕ) : Matrix (Fin Nx) (Fin Ny) ℝ :=
  Matrix.of fun i j ↦ (grid1DPoint Ny j - grid1DPoint Nx i) ^ 2
theorem quadCost1D_def (Nx Ny : ℕ) :
    quadCost1D Nx Ny = Matrix.of fun i j ↦ (grid1DPoint Ny j - grid1DPoint Nx i) ^ 2 := rfl
@[simp, grind =] theorem quadCost1D_apply (Nx Ny : ℕ) (i : Fin Nx) (j : Fin Ny) :
    quadCost1D Nx Ny i j = (grid1DPoint Ny j - grid1DPoint Nx i) ^ 2 := rfl

/-- Every entry of `quadCost1D Nx Ny` is nonnegative. -/
theorem quadCost1D_nonneg (Nx Ny : ℕ) (i : Fin Nx) (j : Fin Ny) : 0 ≤ quadCost1D Nx Ny i j := by
  rw [quadCost1D_apply]; exact sq_nonneg _

/-- Diagonal entries of `quadCost1D N N` vanish identically. -/
theorem quadCost1D_self (N : ℕ) (i : Fin N) : quadCost1D N N i i = 0 := by simp

/-- On an equal-resolution 1D grid (`N ≥ 1`), `quadCost1D N N i j = 0` holds iff `i = j`. -/
theorem quadCost1D_eq_zero_iff {N : ℕ} [NeZero N] {i j : Fin N} :
    quadCost1D N N i j = 0 ↔ i = j := by
  rw [quadCost1D_apply, sq_eq_zero_iff, sub_eq_zero,
    (strictMono_grid1DPoint N).injective.eq_iff, eq_comm]

end GridAndQuadCost

section GaussianMarginals

/-- Unnormalized 1D Gaussian kernel weight $\exp\big(-\frac{(x - m)^2}{2 \sigma^2}\big)$. -/
def discreteGaussianWeight (x m σ : ℝ) : ℝ := Real.exp (-((x - m) ^ 2 / (2 * σ ^ 2)))
theorem discreteGaussianWeight_def (x m σ : ℝ) :
    discreteGaussianWeight x m σ = Real.exp (-((x - m) ^ 2 / (2 * σ ^ 2))) := rfl

/-- Unnormalized Gaussian kernel weights are strictly positive for all real arguments. -/
theorem discreteGaussianWeight_pos (x m σ : ℝ) : 0 < discreteGaussianWeight x m σ := Real.exp_pos _

/-- Normalized discrete Gaussian marginal on the $N$-point 1D grid `grid1DPoint N` with mean
parameter `m` and scale parameter `σ`. -/
def discreteGaussianMarginal (N : ℕ) (m σ : ℝ) : Fin N → ℝ :=
  fun i ↦ discreteGaussianWeight (grid1DPoint N i) m σ /
    ∑ i' : Fin N, discreteGaussianWeight (grid1DPoint N i') m σ
theorem discreteGaussianMarginal_def (N : ℕ) (m σ : ℝ) :
    discreteGaussianMarginal N m σ = fun i ↦ discreteGaussianWeight (grid1DPoint N i) m σ /
      ∑ i' : Fin N, discreteGaussianWeight (grid1DPoint N i') m σ := rfl
@[simp, grind =] theorem discreteGaussianMarginal_apply (N : ℕ) (m σ : ℝ) (i : Fin N) :
    discreteGaussianMarginal N m σ i = discreteGaussianWeight (grid1DPoint N i) m σ /
      ∑ i' : Fin N, discreteGaussianWeight (grid1DPoint N i') m σ := rfl

private lemma sum_discreteGaussianWeight_pos {N : ℕ} [NeZero N] (m σ : ℝ) :
    0 < ∑ i' : Fin N, discreteGaussianWeight (grid1DPoint N i') m σ :=
  Finset.sum_pos (fun i' _ ↦ discreteGaussianWeight_pos (grid1DPoint N i') m σ)
    Finset.univ_nonempty

/-- Every entry of `discreteGaussianMarginal N m σ` is strictly positive when `N ≥ 1`. -/
theorem discreteGaussianMarginal_pos {N : ℕ} [NeZero N] (m σ : ℝ) (i : Fin N) :
    0 < discreteGaussianMarginal N m σ i :=
  div_pos (discreteGaussianWeight_pos (grid1DPoint N i) m σ) (sum_discreteGaussianWeight_pos m σ)

/-- For `N ≥ 1`, `discreteGaussianMarginal N m σ` is a probability distribution (`IsProbDist`). -/
theorem isProbDist_discreteGaussianMarginal {N : ℕ} [NeZero N] (m σ : ℝ) :
    IsProbDist (discreteGaussianMarginal N m σ) := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ (discreteGaussianMarginal_pos m σ i).le, ?_⟩
  simp only [discreteGaussianMarginal_apply, ← Finset.sum_div]
  exact div_self (sum_discreteGaussianWeight_pos (N := N) m σ).ne'

/-- Any pair of normalized discrete Gaussian marginals on `grid1DPoint N` (`2 ≤ N`) with distinct
means `m₀ ≠ m₁` and nonzero scale `σ ≠ 0` is linearly independent over `ℝ`. -/
theorem linearIndependent_pair_discreteGaussianMarginal {N : ℕ} (hN : 2 ≤ N)
    {m₀ m₁ σ : ℝ} (hm : m₀ ≠ m₁) (hσ : σ ≠ 0) :
    LinearIndependent ℝ ![discreteGaussianMarginal N m₀ σ, discreteGaussianMarginal N m₁ σ] := by
  have : NeZero N := ⟨by omega⟩
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hx : grid1DPoint N i₀ < grid1DPoint N i₁ :=
    strictMono_grid1DPoint N (Fin.lt_def.mpr Nat.zero_lt_one)
  let g₀ := discreteGaussianMarginal N m₀ σ
  let g₁ := discreteGaussianMarginal N m₁ σ
  have hdet : g₀ i₀ * g₁ i₁ ≠ g₀ i₁ * g₁ i₀ := by
    intro hEq
    have hZ₀ := (sum_discreteGaussianWeight_pos (N := N) m₀ σ).ne'
    have hZ₁ := (sum_discreteGaussianWeight_pos (N := N) m₁ σ).ne'
    simp only [g₀, g₁, discreteGaussianMarginal_apply, div_mul_div_comm] at hEq
    have hwEq := (div_left_inj₀ (mul_ne_zero hZ₀ hZ₁)).mp hEq
    simp only [discreteGaussianWeight_def, ← Real.exp_add] at hwEq
    have hexp := Real.exp_injective hwEq
    have h2σ : (2 * σ ^ 2 : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hσ)
    have hdiv : -(((grid1DPoint N i₀ - m₀) ^ 2 + (grid1DPoint N i₁ - m₁) ^ 2) / (2 * σ ^ 2)) =
        -(((grid1DPoint N i₁ - m₀) ^ 2 + (grid1DPoint N i₀ - m₁) ^ 2) / (2 * σ ^ 2)) := by
      linear_combination hexp
    have hnum := (div_left_inj₀ h2σ).mp (neg_inj.mp hdiv)
    have hprod : 2 * (grid1DPoint N i₁ - grid1DPoint N i₀) * (m₀ - m₁) = 0 := by
      linear_combination hnum
    rcases mul_eq_zero.mp hprod with h2x | hm0
    · rcases mul_eq_zero.mp h2x with h2 | hx0
      · norm_num at h2
      · linarith
    · exact hm (sub_eq_zero.mp hm0)
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h0 := congrFun hc i₀; have h1 := congrFun hc i₁
  simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  change c 0 * g₀ i₀ + c 1 * g₁ i₀ = 0 at h0
  change c 0 * g₀ i₁ + c 1 * g₁ i₁ = 0 at h1
  have hc0_mul : c 0 * (g₀ i₀ * g₁ i₁ - g₀ i₁ * g₁ i₀) = 0 := by
    linear_combination g₁ i₁ * h0 - g₁ i₀ * h1
  have hc0 : c 0 = 0 := (mul_eq_zero.mp hc0_mul).resolve_right (sub_ne_zero.mpr hdet)
  have hc1 : c 1 = 0 := by
    rw [hc0, zero_mul, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_right (discreteGaussianMarginal_pos m₁ σ i₀).ne'
  fin_cases k
  · exact hc0
  · exact hc1

end GaussianMarginals

/-! ### 2. End-to-End Joint Witness on the Exact $\mathcal{N}_x = \mathcal{N}_y = 100$ Benchmark -/

section BenchmarkN100

private lemma isProbDist_fin2_of_coords {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbDist (![a, b] : Fin 2 → ℝ) := by
  rw [isProbDist_iff]
  refine ⟨fun k ↦ by fin_cases k <;> assumption, ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; exact hab

private lemma sumElim_notMem_extremePoints_fin2 {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : a₀ ≠ 1) (ha₁ : a₁ ≠ 1) :
    Sum.elim (![a₀, a₁] : Fin 2 → ℝ) (![b₀, b₁] : Fin 2 → ℝ) ∉
      (paramSet (Fin 2) (Fin 2)).extremePoints ℝ := by
  rw [extremePoints_paramSet]
  rintro ⟨⟨k, l⟩, hkl⟩
  have hk := congrFun hkl (.inl k)
  simp only [paramExtremePt_inl, ↓reduceIte, Sum.elim_inl] at hk
  fin_cases k
  · exact ha₀ hk.symm
  · exact ha₁ hk.symm

/-- End-to-end joint intended-domain witness on the $\mathcal{N}_x = \mathcal{N}_y = 100$ 1D
Gaussian benchmark (`quadCost1D 100 100`, normalized Gaussian marginals with means $\pm 1/2$ and
$\sigma = 1/2$, Gram–Schmidt dual bases, extreme-parameter training set, and interior parameter
$\boldsymbol{\alpha} = (1/3, 2/3;\, 1/4, 3/4)$) simultaneously verifying all hypotheses and
conclusions of the reduced-order model, low-rank equivalence, matrix-free assembly, $c$-transform
error estimator, and continuity-based error estimator. -/
theorem gaussian1D_benchmark_N100_joint_witness :
    let C : Matrix (Fin 100) (Fin 100) ℝ := quadCost1D 100 100
    let μ : Fin 2 → Fin 100 → ℝ :=
      ![discreteGaussianMarginal 100 (-1 / 2) (1 / 2),
        discreteGaussianMarginal 100 (1 / 2) (1 / 2)]
    let ν : Fin 2 → Fin 100 → ℝ := μ
    let αs : Fin 2 × Fin 2 → Fin 2 ⊕ Fin 2 → ℝ := fun r ↦ paramExtremePt r.1 r.2
    let α : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1 / 3, 2 / 3] ![1 / 4, 3 / 4]
    let U : Matrix (Fin 100) (Fin 2) ℝ := gramSchmidtMatrix μ
    let V : Matrix (Fin 100) (Fin 2) ℝ := gramSchmidtMatrix ν
    let A_train : Finset (Fin 2 ⊕ Fin 2 → ℝ) := paramExtremeFinset (Fin 2) (Fin 2)
    ∃ (πs : Fin 2 × Fin 2 → Fin 100 × Fin 100 → ℝ)
      (p : Fin 2 × Fin 2 → ℝ) (a b : Fin 2 → ℝ) (hA : A_train.Nonempty),
      (∀ k, IsProbDist (μ k)) ∧ (∀ l, IsProbDist (ν l)) ∧
      LinearIndependent ℝ μ ∧ LinearIndependent ℝ ν ∧
      α ∈ paramSet (Fin 2) (Fin 2) ∧ α ∉ (paramSet (Fin 2) (Fin 2)).extremePoints ℝ ∧
      (∀ r, IsHFPrimalOptimal C μ ν (αs r) (πs r)) ∧
      IsCompact {p' | IsReducedPrimalFeasible U V (primalSnapshotMatrix πs) μ ν α p'} ∧
      IsReducedPrimalOptimal C U V (primalSnapshotMatrix πs) μ ν α p ∧
      IsSemiPrimalOptimal C (primalSnapshotMatrix πs) μ ν α p ∧
      IsReducedDualOptimal C U V (primalSnapshotMatrix πs) μ ν α a b ∧
      reducedPrimalVal C U V (primalSnapshotMatrix πs) μ ν α =
        reducedDualVal C U V (primalSnapshotMatrix πs) μ ν α ∧
      reducedPrimalVal C U V (primalSnapshotMatrix πs) μ ν α =
        semiPrimalVal C (primalSnapshotMatrix πs) μ ν α ∧
      0 ≤ reducedPrimalVal C U V (primalSnapshotMatrix πs) μ ν α - hfPrimalVal C μ ν α ∧
      |hfPrimalVal C μ ν α - reducedPrimalVal C U V (primalSnapshotMatrix πs) μ ν α| ≤
        cTransformErrorEst C U V μ ν α a b ∧
      |hfPrimalVal C μ ν α - reducedPrimalVal C U V (primalSnapshotMatrix πs) μ ν α| ≤
        continuityTrainErrorEst C μ ν A_train hA
          (reducedPrimalVal C U V (primalSnapshotMatrix πs) μ ν α) α ∧
      (primalSnapshotMatrix πs)ᵀ *ᵥ Matrix.vecCol C = (fun r ↦ hfPrimalVal C μ ν (αs r)) ∧
      otConstraintMatrix (Fin 100) (Fin 100) * primalSnapshotMatrix πs =
        colMatrix (fun r ↦ paramMarginals μ ν (αs r)) := by
  intro C μ ν αs α U V A_train
  have hμ : ∀ k, IsProbDist (μ k) := fun k ↦ by
    fin_cases k <;> exact isProbDist_discreteGaussianMarginal _ _
  have hν : ∀ l, IsProbDist (ν l) := hμ
  have hμ_indep : LinearIndependent ℝ μ :=
    linearIndependent_pair_discreteGaussianMarginal (by decide) (by norm_num) (by norm_num)
  have hν_indep : LinearIndependent ℝ ν := hμ_indep
  have hα : α ∈ paramSet (Fin 2) (Fin 2) :=
    sumElim_mem_paramSet_iff.mpr
      ⟨isProbDist_fin2_of_coords (by norm_num) (by norm_num) (by norm_num),
       isProbDist_fin2_of_coords (by norm_num) (by norm_num) (by norm_num)⟩
  have hα_int : α ∉ (paramSet (Fin 2) (Fin 2)).extremePoints ℝ :=
    sumElim_notMem_extremePoints_fin2 (by norm_num) (by norm_num)
  have hαs : ∀ r, αs r ∈ paramSet (Fin 2) (Fin 2) := fun r ↦ paramExtremePt_mem_paramSet r.1 r.2
  choose πs hπs_opt using fun r ↦ exists_isHFPrimalOptimal C hμ hν (hαs r)
  have hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r) := fun r ↦ (hπs_opt r).isHFPrimalFeasible
  have htrain : Set.range (fun p : Fin 2 × Fin 2 ↦ paramExtremePt p.1 p.2) ⊆ Set.range αs :=
    Set.Subset.rfl
  have hfeas := exists_isSemiPrimalFeasible_primalSnapshotMatrix_of_subset_range hα hsnap htrain
  have hK := isCompact_reducedPrimalFeasible_gramSchmidt hμ hμ_indep hν_indep hαs hsnap hfeas
  obtain ⟨⟨p, hp, hp_semi⟩, ⟨a, b, hd⟩, hPD, hPS⟩ :=
    exists_isReducedPrimalOptimal_and_dual_gramSchmidt_of_subset_range
      C hμ_indep hν_indep hα hsnap htrain
  have hW : ∀ q r, 0 ≤ primalSnapshotMatrix πs q r := fun q r ↦ by
    rw [primalSnapshotMatrix_apply]; exact (hsnap r).nonneg q
  have hgap := sub_hfPrimalVal_nonneg_of_eq_semiPrimalVal C hW μ ν α hfeas hPS
  have hcEst := abs_hfPrimalVal_sub_reducedPrimalVal_le_cTransformErrorEst
    hW hμ hν hα hfeas hPS hd hPD
  have hA : A_train.Nonempty := ⟨paramExtremePt 0 0, mem_paramExtremeFinset_iff.mpr ⟨(0, 0), rfl⟩⟩
  have hA_sub : (↑A_train : Set (Fin 2 ⊕ Fin 2 → ℝ)) ⊆ paramSet (Fin 2) (Fin 2) := by
    rw [coe_paramExtremeFinset]; rintro _ ⟨r, rfl⟩; exact paramExtremePt_mem_paramSet r.1 r.2
  have hcontEst := abs_hfPrimalVal_sub_reducedPrimalVal_le_continuityTrainErrorEst
    C U V (primalSnapshotMatrix πs) hμ hν hA hA_sub hα
  exact ⟨πs, p, a, b, hA, hμ, hν, hμ_indep, hν_indep, hα, hα_int, hπs_opt, hK, hp, hp_semi, hd,
    hPD, hPS, hgap, hcEst, hcontEst,
    transpose_primalSnapshotMatrix_mulVec_eq_hfPrimalVal hπs_opt,
    otConstraintMatrix_mul_primalSnapshotMatrix hsnap⟩

end BenchmarkN100

/-! ### 3. Full Standing-Assumption Counterexamples for Section 4.1 -/

section ErrataSection41

private lemma isHFPrimalOptimal_indepPlan_of_dirac
    {κx κy ιx ιy : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
    (C : Matrix ιx ιy ℝ) {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ}
    (hq : IsProbDist (paramTarget ν α)) {i₀ : ιx}
    (hi₀ : paramSource μ α i₀ = 1) (hzero : ∀ i ≠ i₀, paramSource μ α i = 0) :
    IsHFPrimalOptimal C μ ν α
      (Matrix.vecCol (indepPlan (paramSource μ α) (paramTarget ν α))) := by
  have hp : IsProbDist (paramSource μ α) := isProbDist_iff.mpr ⟨fun i ↦ by
    by_cases h : i = i₀
    · rw [h, hi₀]; exact zero_le_one
    · rw [hzero i h], by
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ hzero i hi)
      (fun h ↦ False.elim (h (Finset.mem_univ i₀))), hi₀]⟩
  have hfeas : IsHFPrimalFeasible μ ν α
      (Matrix.vecCol (indepPlan (paramSource μ α) (paramTarget ν α))) :=
    isHFPrimalFeasible_vecCol_iff.mpr (isMatrixTransportPlan_indepPlan hp hq)
  refine ⟨hfeas, fun π hπ ↦ ?_⟩
  obtain ⟨hnn, hrow, hcol⟩ := isHFPrimalFeasible_iff.mp hπ
  have hoff : ∀ j i, i ≠ i₀ → π (j, i) = 0 := fun j i hi ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hnn (j', i)).mp
      ((hrow i).trans (hzero i hi)) j (Finset.mem_univ j)
  have heq : π = Matrix.vecCol (indepPlan (paramSource μ α) (paramTarget ν α)) := by
    ext ⟨j, i⟩; rw [Matrix.vecCol_apply, indepPlan_apply]
    by_cases h : i = i₀
    · subst h
      have hcj := (hcol j).symm.trans (Finset.sum_eq_single i
        (fun i' _ hi' ↦ hoff j i' hi') (fun h ↦ False.elim (h (Finset.mem_univ i))))
      rw [hi₀, one_mul, hcj]
    · rw [hoff j i h, hzero i h, zero_mul]
  rw [heq]

/-- Full standing-assumption counterexample on `Fin 3` (`quadCost1D 3 3`, linearly independent
probability marginals, all four extreme points in the snapshot training set with high-fidelity
optimal transport plans, Gram–Schmidt dual bases, and interior parameter
$\boldsymbol{\alpha} = (1/2, 1/2;\, 1/2, 1/2)$) showing that `literalEq41ErrorEst < 0` while
`0 < reducedPrimalVal - hfPrimalVal` and `cTransformErrorEst` certifies the two-sided bound. -/
theorem erratum_cTransform_sign_gramSchmidt_counterexample :
    let C : Matrix (Fin 3) (Fin 3) ℝ := quadCost1D 3 3
    let μ : Fin 2 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 0, 1]]
    let ν : Fin 2 → Fin 3 → ℝ := ![![0, 1, 0], ![1 / 2, 0, 1 / 2]]
    let αs : Fin 2 × Fin 2 → Fin 2 ⊕ Fin 2 → ℝ := fun r ↦ paramExtremePt r.1 r.2
    let U : Matrix (Fin 3) (Fin 2) ℝ := gramSchmidtMatrix μ
    let V : Matrix (Fin 3) (Fin 2) ℝ := gramSchmidtMatrix ν
    let α : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1 / 2, 1 / 2] ![1 / 2, 1 / 2]
    ∃ (πs : Fin 2 × Fin 2 → Fin 3 × Fin 3 → ℝ)
      (p : Fin 2 × Fin 2 → ℝ) (a b : Fin 2 → ℝ),
      (∀ k, IsProbDist (μ k)) ∧ (∀ l, IsProbDist (ν l)) ∧
      LinearIndependent ℝ μ ∧ LinearIndependent ℝ ν ∧
      α ∈ paramSet (Fin 2) (Fin 2) ∧ α ∉ (paramSet (Fin 2) (Fin 2)).extremePoints ℝ ∧
      Set.range (fun p : Fin 2 × Fin 2 ↦ paramExtremePt p.1 p.2) = Set.range αs ∧
      (∀ r, IsHFPrimalOptimal C μ ν (αs r) (πs r)) ∧
      IsReducedPrimalOptimal C U V (primalSnapshotMatrix πs) μ ν α p ∧
      IsReducedDualOptimal C U V (primalSnapshotMatrix πs) μ ν α a b ∧
      reducedPrimalVal C U V (primalSnapshotMatrix πs) μ ν α =
        semiPrimalVal C (primalSnapshotMatrix πs) μ ν α ∧
      reducedPrimalVal C U V (primalSnapshotMatrix πs) μ ν α =
        reducedDualVal C U V (primalSnapshotMatrix πs) μ ν α ∧
      hfPrimalVal C μ ν α < reducedPrimalVal C U V (primalSnapshotMatrix πs) μ ν α ∧
      literalEq41ErrorEst C U V μ ν α a b < 0 ∧
      0 < reducedPrimalVal C U V (primalSnapshotMatrix πs) μ ν α - hfPrimalVal C μ ν α ∧
      |hfPrimalVal C μ ν α - reducedPrimalVal C U V (primalSnapshotMatrix πs) μ ν α| ≤
        cTransformErrorEst C U V μ ν α a b := by
  intro C μ ν αs U V α
  let πs : Fin 2 × Fin 2 → Fin 3 × Fin 3 → ℝ :=
    fun r ↦ Matrix.vecCol (indepPlan (μ r.1) (ν r.2))
  have hμ : ∀ k, IsProbDist (μ k) := fun k ↦ by
    rw [isProbDist_iff]
    fin_cases k <;> exact ⟨fun i ↦ by fin_cases i <;> norm_num [μ], by simp [Fin.sum_univ_three, μ]⟩
  have hν : ∀ l, IsProbDist (ν l) := fun l ↦ by
    rw [isProbDist_iff]
    fin_cases l <;> exact ⟨fun j ↦ by fin_cases j <;> norm_num [ν],
      by norm_num [Fin.sum_univ_three, ν]⟩
  have hμ_indep : LinearIndependent ℝ μ := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have h0 := congrFun hc 0; have h2 := congrFun hc 2
    norm_num [Fin.sum_univ_two, μ] at h0 h2
    fin_cases k <;> dsimp <;> linarith
  have hν_indep : LinearIndependent ℝ ν := by
    rw [Fintype.linearIndependent_iff]; intro c hc l
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    norm_num [Fin.sum_univ_two, ν] at h0 h1
    fin_cases l <;> dsimp <;> linarith
  have hα : α ∈ paramSet (Fin 2) (Fin 2) :=
    sumElim_mem_paramSet_iff.mpr
      ⟨isProbDist_fin2_of_coords (by norm_num) (by norm_num) (by norm_num),
       isProbDist_fin2_of_coords (by norm_num) (by norm_num) (by norm_num)⟩
  have hα_int : α ∉ (paramSet (Fin 2) (Fin 2)).extremePoints ℝ :=
    sumElim_notMem_extremePoints_fin2 (by norm_num) (by norm_num)
  have hπs_opt : ∀ r, IsHFPrimalOptimal C μ ν (αs r) (πs r) := fun ⟨k, l⟩ ↦ by
    have hsrc : paramSource μ (αs (k, l)) = μ k := paramSource_paramExtremePt μ k l
    have htgt : paramTarget ν (αs (k, l)) = ν l := paramTarget_paramExtremePt ν k l
    have hq : IsProbDist (paramTarget ν (αs (k, l))) := htgt ▸ hν l
    dsimp only [πs]; rw [← hsrc, ← htgt]
    fin_cases k
    · exact isHFPrimalOptimal_indepPlan_of_dirac C hq (i₀ := 0)
        (by rw [hsrc]; rfl) (fun i hi ↦ by rw [hsrc]; fin_cases i <;> simp_all [μ])
    · exact isHFPrimalOptimal_indepPlan_of_dirac C hq (i₀ := 2)
        (by rw [hsrc]; rfl) (fun i hi ↦ by rw [hsrc]; fin_cases i <;> simp_all [μ])
  have hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r) := fun r ↦ (hπs_opt r).isHFPrimalFeasible
  have htrain : Set.range (fun p : Fin 2 × Fin 2 ↦ paramExtremePt p.1 p.2) ⊆ Set.range αs :=
    Set.Subset.rfl
  have hfeas := exists_isSemiPrimalFeasible_primalSnapshotMatrix_of_subset_range hα hsnap htrain
  obtain ⟨⟨p, hp, hp_semi⟩, ⟨a, b, hd⟩, hPD, hPS⟩ :=
    exists_isReducedPrimalOptimal_and_dual_gramSchmidt_of_subset_range
      C hμ_indep hν_indep hα hsnap htrain
  have hRP_eq : reducedPrimalVal C U V (primalSnapshotMatrix πs) μ ν α = 2 / 3 := by
    rw [hPS, ← hp_semi.dotProduct_eq_semiPrimalVal]
    obtain ⟨_, hmul⟩ := (isSemiPrimalFeasible_primalSnapshotMatrix_iff hsnap α p).mp hp_semi.1
    have hi0 := congrFun hmul (.inl 0)
    have hi2 := congrFun hmul (.inl 2)
    have hj1 := congrFun hmul (.inr 1)
    norm_num [colMatrix_mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      αs, α, μ, ν, paramSource_apply, paramTarget_apply] at hi0 hi2 hj1
    have hcost_r : ∀ r : Fin 2 × Fin 2,
        reducedCost (primalSnapshotMatrix πs) C r =
          if r.2 = 0 then 4 / 9 else 8 / 9 := fun ⟨k, l⟩ ↦ by
      rw [reducedCost_def, transpose_primalSnapshotMatrix_mulVec_vecCol]; dsimp only [πs]
      rw [← frobeniusInner_eq_vecCol_dotProduct, frobeniusInner_def]
      fin_cases k <;> fin_cases l <;> norm_num [Fin.sum_univ_three, C, grid1DPoint_def, μ, ν]
    have hdot : reducedCost (primalSnapshotMatrix πs) C ⬝ᵥ p =
        4 / 9 * p (0, 0) + 8 / 9 * p (0, 1) + 4 / 9 * p (1, 0) + 8 / 9 * p (1, 1) := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hcost_r]; norm_num; ring
    linarith
  have hHF_le : hfPrimalVal C μ ν α ≤ 2 / 9 := by
    let P_hf : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1 / 4, 1 / 4, 0], ![0, 0, 0], ![0, 1 / 4, 1 / 4]]
    have hP_hf : IsHFPrimalFeasible μ ν α (Matrix.vecCol P_hf) := by
      rw [isHFPrimalFeasible_vecCol_iff, isMatrixTransportPlan_iff]
      refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P_hf],
        fun i ↦ by
          fin_cases i <;> norm_num [Fin.sum_univ_three, Fin.sum_univ_two, P_hf,
            paramSource_apply, μ, α],
        fun j ↦ by
          fin_cases j <;> norm_num [Fin.sum_univ_three, Fin.sum_univ_two, P_hf,
            paramTarget_apply, ν, α]⟩
    have hCost_hf : Matrix.vecCol C ⬝ᵥ Matrix.vecCol P_hf = 2 / 9 := by
      rw [← frobeniusInner_eq_vecCol_dotProduct, frobeniusInner_def]
      norm_num [Fin.sum_univ_three, C, grid1DPoint_def, P_hf]
    rw [hfPrimalVal_def, ← hCost_hf]
    exact csInf_le (bddBelow_hfPrimalObj_image C μ ν α) ⟨Matrix.vecCol P_hf, hP_hf, rfl⟩
  have hlt : hfPrimalVal C μ ν α < reducedPrimalVal C U V (primalSnapshotMatrix πs) μ ν α := by
    linarith
  have hW : ∀ q r, 0 ≤ primalSnapshotMatrix πs q r := fun q r ↦ by
    rw [primalSnapshotMatrix_apply]; exact (hsnap r).nonneg q
  exact ⟨πs, p, a, b, hμ, hν, hμ_indep, hν_indep, hα, hα_int, rfl, hπs_opt, hp, hd, hPS, hPD,
    hlt, (literalEq41ErrorEst_lt_zero_of_hfPrimalVal_lt hμ hν hα hd hPD hlt).1, sub_pos.mpr hlt,
    abs_hfPrimalVal_sub_reducedPrimalVal_le_cTransformErrorEst hW hμ hν hα hfeas hPS hd hPD⟩

private lemma fin2_univ_inf'_eq_min (f : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := by
  refine le_antisymm (le_min (Finset.inf'_le f (Finset.mem_univ 0))
    (Finset.inf'_le f (Finset.mem_univ 1)))
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

private lemma isHFDualOptimal_of_primal_dual_eq {κx κy ιx ιy : Type*}
    [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
    {C : Matrix ιx ιy ℝ} {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ}
    {π : ιy × ιx → ℝ} {φ : ιx → ℝ} {ψ : ιy → ℝ}
    (hpf : IsHFPrimalFeasible μ ν α π) (hdf : IsHFDualFeasible C φ ψ)
    (heq : Matrix.vecCol C ⬝ᵥ π = φ ⬝ᵥ paramSource μ α + ψ ⬝ᵥ paramTarget ν α) :
    IsHFDualOptimal C μ ν α φ ψ :=
  ⟨hdf, fun _ _ hd' ↦ (hf_weak_duality hpf hd').trans_eq heq⟩

/-- Standing-assumption counterexample on `Fin 2` for greedy EIM magic-point selection: two
linearly independent discrete $c$-transforms `g₁, g₂` of high-fidelity dual-optimal Kantorovich
potentials with `‖g₁‖ < ‖g₂‖` for which maximizing `|g₁ j|` at the second step selects the
already-interpolated magic point `0 = s₁.2 0` where `eimResidual s₁.1 s₁.2 g₁ 0 = 0`,
whereas `eimGreedyStep` selects index `1` with nonzero residual and yields a unit
lower-triangular EIM basis. -/
theorem erratum_alg_EIM_step11_counterexample :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let μ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let ν : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let α₁ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![0, 1] ![1, 0]
    let α₂ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 0] ![1, 0]
    let φ₁ : Fin 2 → ℝ := ![-3, -2]
    let ψ₁ : Fin 2 → ℝ := ![3, 2]
    let φ₂ : Fin 2 → ℝ := ![-4, -3]
    let ψ₂ : Fin 2 → ℝ := ![4, 2]
    let g₁ : Fin 2 → ℝ := discreteCTransform C φ₁
    let g₂ : Fin 2 → ℝ := discreteCTransform C φ₂
    let s₁ := eimGreedyStep (Fin.elim0 : Fin 0 → Fin 2 → ℝ) Fin.elim0 g₂
    (∀ k, IsProbDist (μ k)) ∧ (∀ l, IsProbDist (ν l)) ∧ (∀ i j, 0 ≤ C i j) ∧
      α₁ ∈ paramSet (Fin 2) (Fin 2) ∧ α₂ ∈ paramSet (Fin 2) (Fin 2) ∧
      IsHFDualOptimal C μ ν α₁ φ₁ ψ₁ ∧ IsHFDualOptimal C μ ν α₂ φ₂ ψ₂ ∧
      LinearIndependent ℝ ![g₁, g₂] ∧ ‖g₁‖ < ‖g₂‖ ∧ |g₂ 1| < |g₂ 0| ∧
      s₁.2 0 = 0 ∧ eimResidual s₁.1 s₁.2 g₁ ≠ 0 ∧
      |g₁ 1| < |g₁ 0| ∧ eimResidual s₁.1 s₁.2 g₁ 0 = 0 ∧
      (eimGreedyStep s₁.1 s₁.2 g₁).2 1 = 1 ∧
      IsEIMTriangularBasis (eimGreedyStep s₁.1 s₁.2 g₁).1
        (eimGreedyStep s₁.1 s₁.2 g₁).2 := by
  intro C μ ν α₁ α₂ φ₁ ψ₁ φ₂ ψ₂ g₁ g₂ s₁
  have hp10 := isProbDist_fin2_of_coords (a := 1) (b := 0) (by norm_num) (by norm_num)
    (by norm_num)
  have hp01 := isProbDist_fin2_of_coords (a := 0) (b := 1) (by norm_num) (by norm_num)
    (by norm_num)
  have hμ : ∀ k, IsProbDist (μ k) := fun k ↦ by fin_cases k; exacts [hp10, hp01]
  have hν : ∀ l, IsProbDist (ν l) := fun l ↦ by fin_cases l; exacts [hp10, hp01]
  have hC : ∀ i j, 0 ≤ C i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [C]
  have hα₁ : α₁ ∈ paramSet (Fin 2) (Fin 2) := sumElim_mem_paramSet_iff.mpr ⟨hp01, hp10⟩
  have hα₂ : α₂ ∈ paramSet (Fin 2) (Fin 2) := sumElim_mem_paramSet_iff.mpr ⟨hp10, hp10⟩
  have hsrc₁ : paramSource μ α₁ = ![0, 1] := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_two, μ, α₁]
  have htgt₁ : paramTarget ν α₁ = ![1, 0] := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_two, ν, α₁]
  have hsrc₂ : paramSource μ α₂ = ![1, 0] := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_two, μ, α₂]
  have htgt₂ : paramTarget ν α₂ = ![1, 0] := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_two, ν, α₂]
  have hD₁ : IsHFDualOptimal C μ ν α₁ φ₁ ψ₁ :=
    isHFDualOptimal_of_primal_dual_eq
      (isHFPrimalFeasible_vecCol_iff.mpr
        (by rw [hsrc₁, htgt₁]; exact isMatrixTransportPlan_indepPlan hp01 hp10))
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [C, φ₁, ψ₁])
      (by
        rw [← frobeniusInner_eq_vecCol_dotProduct, frobeniusInner_def, hsrc₁, htgt₁]
        norm_num [Fin.sum_univ_two, dotProduct, C, φ₁, ψ₁])
  have hD₂ : IsHFDualOptimal C μ ν α₂ φ₂ ψ₂ :=
    isHFDualOptimal_of_primal_dual_eq
      (isHFPrimalFeasible_vecCol_iff.mpr
        (by rw [hsrc₂, htgt₂]; exact isMatrixTransportPlan_indepPlan hp10 hp10))
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [C, φ₂, ψ₂])
      (by
        rw [← frobeniusInner_eq_vecCol_dotProduct, frobeniusInner_def, hsrc₂, htgt₂]
        norm_num [Fin.sum_univ_two, dotProduct, C, φ₂, ψ₂])
  have hg₁ : g₁ = ![3, 2] := by
    ext j; dsimp only [g₁]; rw [discreteCTransform_apply, fin2_univ_inf'_eq_min]
    fin_cases j <;> norm_num [C, φ₁]
  have hg₂ : g₂ = ![4, 3] := by
    ext j; dsimp only [g₂]; rw [discreteCTransform_apply, fin2_univ_inf'_eq_min]
    fin_cases j <;> norm_num [C, φ₂]
  have hli : LinearIndependent ℝ ![g₁, g₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      hg₁, hg₂, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    fin_cases k <;> dsimp <;> linarith
  have hnorm_lt : ‖g₁‖ < ‖g₂‖ := by
    have hn₁ : ‖g₁‖ ≤ 3 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ by
      rw [hg₁]; fin_cases j <;> norm_num
    have hn₂ : 4 ≤ ‖g₂‖ :=
      calc (4 : ℝ) = ‖g₂ 0‖ := by rw [hg₂]; norm_num
        _ ≤ ‖g₂‖ := norm_le_pi_norm g₂ 0
    linarith
  have hr₀_eq : eimResidual (Fin.elim0 : Fin 0 → Fin 2 → ℝ) Fin.elim0 g₂ = g₂ := by
    ext j; simp [eimResidual_apply]
  have hr₀_ne : eimResidual (Fin.elim0 : Fin 0 → Fin 2 → ℝ) Fin.elim0 g₂ ≠ 0 := by
    rw [hr₀_eq, hg₂]; intro h0; have := congrFun h0 0; norm_num at this
  have hq₁ : IsEIMTriangularBasis s₁.1 s₁.2 :=
    isEIMTriangularBasis_eimGreedyStep isEIMTriangularBasis_fin_zero hr₀_ne
  have hs₁_idx : s₁.2 0 = 0 := by
    have hs_eq : s₁.2 0 = Matrix.deimArgmax g₂ := by
      dsimp only [s₁]
      rw [show (0 : Fin 1) = Fin.last 0 from rfl, eimGreedyStep_def]
      dsimp only; rw [Fin.snoc_last, hr₀_eq]
    have hmax := Matrix.le_abs_deimArgmax g₂ 0
    rw [← hs_eq] at hmax
    match h : s₁.2 0 with
    | 0 => rfl
    | 1 => rw [h, hg₂] at hmax; norm_num at hmax
  have hr₁_zero : eimResidual s₁.1 s₁.2 g₁ 0 = 0 :=
    hs₁_idx ▸ eimResidual_apply_magic hq₁ g₁ 0
  have hr₁_ne : eimResidual s₁.1 s₁.2 g₁ ≠ 0 := by
    intro h0
    have hmem := (eimResidual_eq_zero_iff_mem_span hq₁ g₁).mp h0
    have hsing : insert g₂ (Set.range (Fin.elim0 : Fin 0 → Fin 2 → ℝ)) = {g₂} := by ext x; simp
    rw [span_eimGreedyStep_eq _ _ hr₀_ne, hsing, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hlin : (-1 : ℝ) • ![g₁, g₂] 0 + c • ![g₁, g₂] 1 = 0 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc, neg_one_smul, neg_add_cancel]
    have hc_fn : ∑ k : Fin 2, (![-1, c] k) • ![g₁, g₂] k = 0 := by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hlin
    have hneg1 := Fintype.linearIndependent_iff.mp hli ![-1, c] hc_fn 0
    norm_num at hneg1
  let s₂ := eimGreedyStep s₁.1 s₁.2 g₁
  have hq₂ : IsEIMTriangularBasis s₂.1 s₂.2 :=
    isEIMTriangularBasis_eimGreedyStep hq₁ hr₁_ne
  have hs₂_0 : s₂.2 0 = 0 := by
    dsimp only [s₂]
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, eimGreedyStep_def]
    dsimp only; rw [Fin.snoc_castSucc]; exact hs₁_idx
  have hs₂_1 : s₂.2 1 = 1 := by
    have hne : s₂.2 1 ≠ s₂.2 0 := hq₂.injective_indices.ne (by decide)
    rw [hs₂_0] at hne
    match h : s₂.2 1 with
    | 0 => exact absurd h hne
    | 1 => rfl
  exact ⟨hμ, hν, hC, hα₁, hα₂, hD₁, hD₂, hli, hnorm_lt, by rw [hg₂]; norm_num, hs₁_idx, hr₁_ne,
    by rw [hg₁]; norm_num, hr₁_zero, hs₂_1, hq₂⟩

end ErrataSection41

end Papers.arxiv_2604_09325
