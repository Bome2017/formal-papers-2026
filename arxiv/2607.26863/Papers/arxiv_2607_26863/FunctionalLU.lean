module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Aurèle Gilles, "Convergence rates for
   pivoted QR and LU", arXiv:2607.26863, https://arxiv.org/abs/2607.26863. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UnitInterval

/-!
# Functional Pivoted LU Iteration on Compact Product Domains

Formalization of Section 3.1 ("Pivoted LU for functions: Notation") of Marc Aurèle Gilles,
*Convergence rates for pivoted QR and LU* (`arXiv:2607.26863`).

## Main declarations

* `Papers.arxiv_2607_26863.funcLUResidual`, `Papers.arxiv_2607_26863.funcLUApprox`,
  `Papers.arxiv_2607_26863.funcLUApprox_add_funcLUResidual`: functional Gaussian elimination
  residual and low-rank approximation iterates on `X × Y` and their exact sum identity.
* `Papers.arxiv_2607_26863.funcLUPivot`, `Papers.arxiv_2607_26863.funcSupNorm`,
  `Papers.arxiv_2607_26863.IsApproxGreedyFuncLU`, `Papers.arxiv_2607_26863.sampleMatrix`:
  pivot values, $L^\infty(X \times Y)$ supremum norm, $\gamma$-approximate greedy pivoting
  condition, and sampled $n \times n$ kernel matrices.
* `Papers.arxiv_2607_26863.continuous_funcLUResidual`,
  `Papers.arxiv_2607_26863.bddAbove_range_abs_funcLUResidual`,
  `Papers.arxiv_2607_26863.exists_approxGreedy_pivot`: continuity of residuals under nonzero
  pivots, boundedness on compact domains, and attainment of approximate greedy pivots.
* `Papers.arxiv_2607_26863.func_lu_det_eq_prod`,
  `Papers.arxiv_2607_26863.func_lu_min_norm_le_det`: functional pivot-product determinant
  identity and geometric-mean bound for the minimum residual norm.
* `Papers.arxiv_2607_26863.subspaceLUResidual`, `Papers.arxiv_2607_26863.maxDetRpow`,
  `Papers.arxiv_2607_26863.bddAbove_sampleDetRpow`,
  `Papers.arxiv_2607_26863.maxDetRpow_mono`,
  `Papers.arxiv_2607_26863.func_lu_min_norm_restriction_le`: restriction of functional LU to
  nonempty compact subsets `S ⊆ X` and `T ⊆ Y` and monotonicity of the extremal sampled
  determinant root.

## Source correspondence

* `lu.tex`, Section 3.1:
  * Iteration definitions and approximate greedy pivoting (`\eqref{eq:weak-pivot}`):
    `funcLUResidual`, `funcLUApprox`, `funcLUApprox_add_funcLUResidual`, `funcLUPivot`,
    `funcSupNorm`, `IsApproxGreedyFuncLU`, `sampleMatrix`.
  * Continuity and pivot existence: `continuous_funcLUResidual`,
    `bddAbove_range_abs_funcLUResidual`, `exists_approxGreedy_pivot`.
  * Pivot-product identity and geometric-mean bound (`\eqref{eq:best-residual-from-determinant}`):
    `func_lu_det_eq_prod`, `func_lu_min_norm_le_det`.
  * Domain restriction determinant monotonicity: `subspaceLUResidual`, `maxDetRpow`,
    `bddAbove_sampleDetRpow`, `maxDetRpow_mono`, `func_lu_min_norm_restriction_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_26863

section Iteration

/-- Functional pivoted LU residual after `k` steps on `X × Y` with pivot sequences `x` and
`y`. -/
noncomputable def funcLUResidual {X Y : Type*} (f : X → Y → ℝ) (x : ℕ → X) (y : ℕ → Y) :
    ℕ → X → Y → ℝ
  | 0 => f
  | k + 1 => fun u v ↦
      funcLUResidual f x y k u v -
        (funcLUResidual f x y k u (y k) * funcLUResidual f x y k (x k) v) /
          funcLUResidual f x y k (x k) (y k)

@[simp, grind =]
theorem funcLUResidual_zero {X Y : Type*} (f : X → Y → ℝ) (x : ℕ → X) (y : ℕ → Y) :
    funcLUResidual f x y 0 = f :=
  rfl

@[simp, grind =]
theorem funcLUResidual_succ {X Y : Type*} (f : X → Y → ℝ) (x : ℕ → X) (y : ℕ → Y)
    (k : ℕ) (u : X) (v : Y) :
    funcLUResidual f x y (k + 1) u v =
      funcLUResidual f x y k u v -
        (funcLUResidual f x y k u (y k) * funcLUResidual f x y k (x k) v) /
          funcLUResidual f x y k (x k) (y k) :=
  rfl

/-- Functional pivoted LU rank-`k` approximation on `X × Y` with pivot sequences `x` and
`y`. -/
noncomputable def funcLUApprox {X Y : Type*} (f : X → Y → ℝ) (x : ℕ → X) (y : ℕ → Y) :
    ℕ → X → Y → ℝ
  | 0 => fun _ _ ↦ 0
  | k + 1 => fun u v ↦
      funcLUApprox f x y k u v +
        (funcLUResidual f x y k u (y k) * funcLUResidual f x y k (x k) v) /
          funcLUResidual f x y k (x k) (y k)

@[simp, grind =]
theorem funcLUApprox_zero {X Y : Type*} (f : X → Y → ℝ) (x : ℕ → X) (y : ℕ → Y)
    (u : X) (v : Y) :
    funcLUApprox f x y 0 u v = 0 :=
  rfl

@[simp, grind =]
theorem funcLUApprox_succ {X Y : Type*} (f : X → Y → ℝ) (x : ℕ → X) (y : ℕ → Y)
    (k : ℕ) (u : X) (v : Y) :
    funcLUApprox f x y (k + 1) u v =
      funcLUApprox f x y k u v +
        (funcLUResidual f x y k u (y k) * funcLUResidual f x y k (x k) v) /
          funcLUResidual f x y k (x k) (y k) :=
  rfl

/-- At every step `k`, the functional LU approximation and residual sum to `f`. -/
@[simp, grind =]
theorem funcLUApprox_add_funcLUResidual {X Y : Type*} (f : X → Y → ℝ)
    (x : ℕ → X) (y : ℕ → Y) (k : ℕ) (u : X) (v : Y) :
    funcLUApprox f x y k u v + funcLUResidual f x y k u v = f u v := by
  induction k with
  | zero => simp
  | succ k ih =>
      simp only [funcLUApprox_succ, funcLUResidual_succ]
      ring_nf
      exact ih

/-- The `k`-th pivot value `e_k(x_k, y_k)` of functional pivoted LU (0-indexed). -/
noncomputable def funcLUPivot {X Y : Type*} (f : X → Y → ℝ)
    (x : ℕ → X) (y : ℕ → Y) (k : ℕ) : ℝ :=
  funcLUResidual f x y k (x k) (y k)

theorem funcLUPivot_def {X Y : Type*} (f : X → Y → ℝ) (x : ℕ → X) (y : ℕ → Y) (k : ℕ) :
    funcLUPivot f x y k = funcLUResidual f x y k (x k) (y k) :=
  rfl

/-- Supremum norm `‖g‖_{L^∞(X × Y)} = sup_{(u, v) ∈ X × Y} |g(u, v)|`. -/
noncomputable def funcSupNorm {X Y : Type*} (g : X → Y → ℝ) : ℝ :=
  sSup (Set.range fun p : X × Y ↦ |g p.1 p.2|)

theorem funcSupNorm_def {X Y : Type*} (g : X → Y → ℝ) :
    funcSupNorm g = sSup (Set.range fun p : X × Y ↦ |g p.1 p.2|) :=
  rfl

/-- The supremum norm is always nonnegative. -/
theorem funcSupNorm_nonneg {X Y : Type*} (g : X → Y → ℝ) : 0 ≤ funcSupNorm g := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨p, rfl⟩
  exact abs_nonneg _

/-- Pointwise bound by `funcSupNorm` when the range of `|g|` is bounded above. -/
theorem abs_apply_le_funcSupNorm {X Y : Type*} {g : X → Y → ℝ}
    (hg : BddAbove (Set.range fun p : X × Y ↦ |g p.1 p.2|)) (u : X) (v : Y) :
    |g u v| ≤ funcSupNorm g :=
  le_csSup hg (Set.mem_range_self (u, v))

/-- Characterization of `funcSupNorm g ≤ c` on nonempty domains with bounded `|g|`. -/
theorem funcSupNorm_le_iff {X Y : Type*} [Nonempty X] [Nonempty Y] {g : X → Y → ℝ}
    (hg : BddAbove (Set.range fun p : X × Y ↦ |g p.1 p.2|)) {c : ℝ} :
    funcSupNorm g ≤ c ↔ ∀ u v, |g u v| ≤ c := by
  constructor
  · intro hc u v
    exact (abs_apply_le_funcSupNorm hg u v).trans hc
  · intro hc
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨⟨u, v⟩, rfl⟩
    exact hc u v

/-- Approximate greedy pivoting condition for `n` steps of functional LU with parameter
`γ ∈ (0, 1]`: `|p_k| ≥ γ ‖e_k‖_{L^∞(X × Y)}` for all `k < n`. -/
def IsApproxGreedyFuncLU {X Y : Type*} (f : X → Y → ℝ) (x : ℕ → X) (y : ℕ → Y)
    (γ : ℝ) (n : ℕ) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ ∀ k < n, γ * funcSupNorm (funcLUResidual f x y k) ≤ |funcLUPivot f x y k|

theorem isApproxGreedyFuncLU_def {X Y : Type*} (f : X → Y → ℝ) (x : ℕ → X) (y : ℕ → Y)
    (γ : ℝ) (n : ℕ) :
    IsApproxGreedyFuncLU f x y γ n ↔
      0 < γ ∧ γ ≤ 1 ∧ ∀ k < n, γ * funcSupNorm (funcLUResidual f x y k) ≤ |funcLUPivot f x y k| :=
  Iff.rfl

/-- The `n × n` sampled kernel matrix `[f(x_i, y_j)]_{i,j=0}^{n-1}`. -/
def sampleMatrix {X Y : Type*} (f : X → Y → ℝ) {n : ℕ}
    (x : Fin n → X) (y : Fin n → Y) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ f (x i) (y j)

@[simp, grind =]
theorem sampleMatrix_apply {X Y : Type*} (f : X → Y → ℝ) {n : ℕ}
    (x : Fin n → X) (y : Fin n → Y) (i j : Fin n) :
    sampleMatrix f x y i j = f (x i) (y j) :=
  rfl

end Iteration

section ContinuityAndExistence

/-- If `f` is continuous on `X × Y` and the first `k` pivots are nonzero, then the `k`-th
functional LU residual is continuous on `X × Y`. -/
theorem continuous_funcLUResidual {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y → ℝ} (hf : Continuous (Function.uncurry f))
    (x : ℕ → X) (y : ℕ → Y) (k : ℕ)
    (hpiv : ∀ m < k, funcLUPivot f x y m ≠ 0) :
    Continuous (Function.uncurry (funcLUResidual f x y k)) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
      have hk : Continuous (Function.uncurry (funcLUResidual f x y k)) :=
        ih fun m hm ↦ hpiv m (Nat.lt_succ_of_lt hm)
      have hpiv_k : funcLUResidual f x y k (x k) (y k) ≠ 0 :=
        hpiv k (Nat.lt_succ_self k)
      have hcol : Continuous fun p : X × Y ↦ funcLUResidual f x y k p.1 (y k) :=
        hk.comp (continuous_fst.prodMk continuous_const)
      have hrow : Continuous fun p : X × Y ↦ funcLUResidual f x y k (x k) p.2 :=
        hk.comp (continuous_const.prodMk continuous_snd)
      exact hk.sub ((hcol.mul hrow).div continuous_const fun _ ↦ hpiv_k)

private lemma bddAbove_range_abs_of_continuous {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {g : X → Y → ℝ} (hg : Continuous (Function.uncurry g)) :
    BddAbove (Set.range fun p : X × Y ↦ |g p.1 p.2|) :=
  (isCompact_range hg.abs).bddAbove

/-- On compact `X` and `Y`, the magnitude of the `k`-th functional LU residual is bounded above
whenever `f` is continuous and the first `k` pivots are nonzero. -/
theorem bddAbove_range_abs_funcLUResidual {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {f : X → Y → ℝ} (hf : Continuous (Function.uncurry f))
    (x : ℕ → X) (y : ℕ → Y) (k : ℕ)
    (hpiv : ∀ m < k, funcLUPivot f x y m ≠ 0) :
    BddAbove (Set.range fun p : X × Y ↦ |funcLUResidual f x y k p.1 p.2|) :=
  bddAbove_range_abs_of_continuous (continuous_funcLUResidual hf x y k hpiv)

/-- On nonempty compact `X` and `Y`, if `g` is continuous and `funcSupNorm g ≠ 0`, then for any
`0 < γ ≤ 1` there exists a nonzero pivot satisfying the approximate greedy condition. -/
theorem exists_approxGreedy_pivot {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {g : X → Y → ℝ} (hg : Continuous (Function.uncurry g))
    (hsup : funcSupNorm g ≠ 0) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ u : X, ∃ v : Y, g u v ≠ 0 ∧ γ * funcSupNorm g ≤ |g u v| := by
  obtain ⟨⟨u, v⟩, _, hmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.abs.continuousOn
  have hbdd : BddAbove (Set.range fun p : X × Y ↦ |g p.1 p.2|) :=
    bddAbove_range_abs_of_continuous hg
  have hle : funcSupNorm g ≤ |g u v| :=
    (funcSupNorm_le_iff hbdd).2 fun a b ↦ hmax (Set.mem_univ (a, b))
  have heq : |g u v| = funcSupNorm g :=
    le_antisymm (abs_apply_le_funcSupNorm hbdd u v) hle
  have hpos : 0 < funcSupNorm g :=
    lt_of_le_of_ne (funcSupNorm_nonneg g) hsup.symm
  have hgreedy : γ * funcSupNorm g ≤ |g u v| := by
    calc
      γ * funcSupNorm g ≤ 1 * funcSupNorm g :=
        mul_le_mul_of_nonneg_right hγ1 (funcSupNorm_nonneg g)
      _ = |g u v| := by rw [one_mul, heq]
  have habs_pos : 0 < |g u v| :=
    lt_of_lt_of_le (mul_pos hγ0 hpos) hgreedy
  exact ⟨u, v, abs_pos.mp habs_pos, hgreedy⟩

/-- Existence of an approximate greedy pivot at step `k` of functional LU when the `k`-th
residual has nonzero supremum norm. -/
theorem exists_approxGreedy_pivot_funcLUResidual {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {f : X → Y → ℝ} (hf : Continuous (Function.uncurry f))
    (x : ℕ → X) (y : ℕ → Y) (k : ℕ)
    (hpiv : ∀ m < k, funcLUPivot f x y m ≠ 0)
    (hsup : funcSupNorm (funcLUResidual f x y k) ≠ 0)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ u : X, ∃ v : Y,
      funcLUResidual f x y k u v ≠ 0 ∧
        γ * funcSupNorm (funcLUResidual f x y k) ≤ |funcLUResidual f x y k u v| :=
  exists_approxGreedy_pivot (continuous_funcLUResidual hf x y k hpiv) hsup hγ0 hγ1

end ContinuityAndExistence

section DeterminantAndConvergence

private def finOneSumEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv s := by
    rcases s with i | j
    · fin_cases i
      rfl
    · rfl
  right_inv k := by
    refine Fin.cases ?_ ?_ k
    · rfl
    · intro i
      rfl

private lemma funcLUResidual_succ_eq {X Y : Type*} (f : X → Y → ℝ)
    (x : ℕ → X) (y : ℕ → Y) (k : ℕ) :
    funcLUResidual f x y (k + 1) =
      funcLUResidual (funcLUResidual f x y 1) (fun m ↦ x (m + 1)) (fun m ↦ y (m + 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      ext u v
      rw [funcLUResidual_succ, ih, funcLUResidual_succ]

private lemma funcLUPivot_succ_eq {X Y : Type*} (f : X → Y → ℝ)
    (x : ℕ → X) (y : ℕ → Y) (k : ℕ) :
    funcLUPivot f x y (k + 1) =
      funcLUPivot (funcLUResidual f x y 1) (fun m ↦ x (m + 1)) (fun m ↦ y (m + 1)) k := by
  rw [funcLUPivot_def, funcLUResidual_succ_eq]
  rfl

/-- **Functional pivot-product identity**: if the first `n` pivots of functional LU are nonzero,
then the determinant of the `n × n` sampled matrix `[f(x_i, y_j)]_{i,j=0}^{n-1}` equals the
product of the first `n` pivots. -/
theorem func_lu_det_eq_prod {X Y : Type*} (f : X → Y → ℝ)
    (x : ℕ → X) (y : ℕ → Y) (n : ℕ)
    (hpiv : ∀ k < n, funcLUPivot f x y k ≠ 0) :
    (sampleMatrix f (fun k : Fin n ↦ x k) (fun k : Fin n ↦ y k)).det =
      ∏ k ∈ Finset.range n, funcLUPivot f x y k := by
  induction n generalizing f x y with
  | zero => simp [Matrix.det_fin_zero]
  | succ n ih =>
      have hpiv0 : funcLUPivot f x y 0 ≠ 0 := hpiv 0 (Nat.zero_lt_succ n)
      have hpiv0' : f (x 0) (y 0) ≠ 0 := hpiv0
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        sampleMatrix f (fun k : Fin (n + 1) ↦ x k) (fun k : Fin (n + 1) ↦ y k)
      let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ f (x 0) (y 0)
      let B : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ f (x 0) (y j.succ)
      let C : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ f (x i.succ) (y 0)
      let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ f (x i.succ) (y j.succ)
      let Ainv : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (f (x 0) (y 0))⁻¹
      have hM_blocks :
          M.submatrix (finOneSumEquiv n) (finOneSumEquiv n) = Matrix.fromBlocks A B C D := by
        ext i j
        rcases i with i | i <;> rcases j with j | j
        · fin_cases i
          fin_cases j
          rfl
        · fin_cases i
          rfl
        · fin_cases j
          rfl
        · rfl
      have hA_left : Ainv * A = 1 := by
        ext i j
        fin_cases i
        fin_cases j
        simp [A, Ainv, Matrix.mul_apply, inv_mul_cancel₀ hpiv0']
      have hA_right : A * Ainv = 1 := by
        ext i j
        fin_cases i
        fin_cases j
        simp [A, Ainv, Matrix.mul_apply, mul_inv_cancel₀ hpiv0']
      let invA : Invertible A := ⟨Ainv, hA_left, hA_right⟩
      have hschur :
          D - C * ⅟A * B =
            sampleMatrix (funcLUResidual f x y 1)
              (fun k : Fin n ↦ x (k + 1)) (fun k : Fin n ↦ y (k + 1)) := by
        ext i j
        change
          D i j - ∑ k : Fin 1, (∑ l : Fin 1, C i l * Ainv l k) * B k j =
            funcLUResidual f x y 1 (x (i + 1)) (y (j + 1))
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          funcLUResidual_succ, funcLUResidual_zero]
        dsimp [Ainv, B, C, D]
        ring
      have hdetM : M.det = A.det * (D - C * ⅟A * B).det := by
        rw [← Matrix.det_submatrix_equiv_self (finOneSumEquiv n) M, hM_blocks,
          Matrix.det_fromBlocks₁₁]
      have hdetA : A.det = funcLUPivot f x y 0 := by
        rw [Matrix.det_unique]
        rfl
      have hpiv_tail :
          ∀ k < n,
            funcLUPivot (funcLUResidual f x y 1)
              (fun m ↦ x (m + 1)) (fun m ↦ y (m + 1)) k ≠ 0 := by
        intro k hk
        rw [← funcLUPivot_succ_eq]
        exact hpiv (k + 1) (Nat.succ_lt_succ hk)
      have hdet_tail :=
        ih (funcLUResidual f x y 1) (fun m ↦ x (m + 1)) (fun m ↦ y (m + 1)) hpiv_tail
      rw [hdetM, hdetA, hschur, hdet_tail, mul_comm,
        Finset.prod_range_succ' (funcLUPivot f x y) n]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      exact (funcLUPivot_succ_eq f x y k).symm

/-- **Functional geometric-mean bound** (`\eqref{eq:best-residual-from-determinant}`): under
approximate greedy pivoting with parameter `γ ∈ (0, 1]` and `1 ≤ n` nonzero pivots, the minimum
supremum norm among the first `n` residuals is bounded by `γ⁻¹ |det A_n|^{1/n}`. -/
theorem func_lu_min_norm_le_det {X Y : Type*}
    (f : X → Y → ℝ) (x : ℕ → X) (y : ℕ → Y) (γ : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hpiv : ∀ k < n, funcLUPivot f x y k ≠ 0)
    (hgreedy : IsApproxGreedyFuncLU f x y γ n) :
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦ funcSupNorm (funcLUResidual f x y k)) ≤
      γ⁻¹ * |(sampleMatrix f (fun k : Fin n ↦ x k) (fun k : Fin n ↦ y k)).det| ^
        (1 / (n : ℝ)) := by
  have ⟨hγ0, _, hgreedy'⟩ := hgreedy
  set m : ℝ :=
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun k : Fin n ↦ funcSupNorm (funcLUResidual f x y k))
  have hm_nonneg : 0 ≤ m :=
    Finset.le_inf' _ _ fun k _ ↦ funcSupNorm_nonneg _
  have hγm_nonneg : 0 ≤ γ * m := mul_nonneg hγ0.le hm_nonneg
  have hterm : ∀ k : Fin n, γ * m ≤ |funcLUPivot f x y k| := by
    intro k
    have hk_le : m ≤ funcSupNorm (funcLUResidual f x y k) :=
      Finset.inf'_le _ (Finset.mem_univ k)
    calc
      γ * m ≤ γ * funcSupNorm (funcLUResidual f x y k) :=
        mul_le_mul_of_nonneg_left hk_le hγ0.le
      _ ≤ |funcLUPivot f x y k| := hgreedy' k.val k.isLt
  have hprod_s : ∀ s : Finset (Fin n),
      ∏ k ∈ s, (γ * m) ≤ ∏ k ∈ s, |funcLUPivot f x y k| := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ihs =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hterm a) ihs (Finset.prod_nonneg fun k _ ↦ hγm_nonneg)
          (abs_nonneg _)
  have hprod_le :
      (γ * m) ^ n ≤
        |(sampleMatrix f (fun k : Fin n ↦ x k) (fun k : Fin n ↦ y k)).det| := by
    calc
      (γ * m) ^ n = ∏ k : Fin n, (γ * m) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ k : Fin n, |funcLUPivot f x y k| := hprod_s Finset.univ
      _ = |∏ k : Fin n, funcLUPivot f x y k| := (Finset.abs_prod _ _).symm
      _ = |∏ k ∈ Finset.range n, funcLUPivot f x y k| := by
        rw [Fin.prod_univ_eq_prod_range]
      _ = |(sampleMatrix f (fun k : Fin n ↦ x k) (fun k : Fin n ↦ y k)).det| := by
        rw [func_lu_det_eq_prod f x y n hpiv]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hγm_le_rpow :
      γ * m ≤
        |(sampleMatrix f (fun k : Fin n ↦ x k) (fun k : Fin n ↦ y k)).det| ^
          (1 / (n : ℝ)) := by
    have h1 :
        ((γ * m) ^ (n : ℝ)) ^ (1 / (n : ℝ)) ≤
          |(sampleMatrix f (fun k : Fin n ↦ x k) (fun k : Fin n ↦ y k)).det| ^
            (1 / (n : ℝ)) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [Real.rpow_natCast]
      exact hprod_le
    rwa [← Real.rpow_mul hγm_nonneg, mul_one_div_cancel hn_ne, Real.rpow_one] at h1
  calc
    m = γ⁻¹ * (γ * m) := by
      rw [← mul_assoc, inv_mul_cancel₀ hγ0.ne', one_mul]
    _ ≤ γ⁻¹ *
          |(sampleMatrix f (fun k : Fin n ↦ x k) (fun k : Fin n ↦ y k)).det| ^
            (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hγm_le_rpow (inv_pos.mpr hγ0).le

end DeterminantAndConvergence

section RestrictionMonotonicity

/-- Functional LU residual of the restriction of `f` to `S × T`. -/
noncomputable def subspaceLUResidual {X Y : Type*} (f : X → Y → ℝ) (S : Set X) (T : Set Y)
    (x : ℕ → S) (y : ℕ → T) : ℕ → S → T → ℝ :=
  funcLUResidual (fun (u : S) (v : T) ↦ f u.1 v.1) x y

@[simp, grind =]
theorem subspaceLUResidual_def {X Y : Type*} (f : X → Y → ℝ) (S : Set X) (T : Set Y)
    (x : ℕ → S) (y : ℕ → T) (k : ℕ) :
    subspaceLUResidual f S T x y k =
      funcLUResidual (fun (u : S) (v : T) ↦ f u.1 v.1) x y k :=
  rfl

/-- Supremum of `|det [f(x_i, y_j)]_{i,j=0}^{n-1}|^{1/n}` over `x_i ∈ S` and `y_j ∈ T`. -/
noncomputable def maxDetRpow {X Y : Type*} (f : X → Y → ℝ)
    (S : Set X) (T : Set Y) (n : ℕ) : ℝ :=
  sSup {r | ∃ (x : Fin n → X) (y : Fin n → Y),
    (∀ i, x i ∈ S) ∧ (∀ j, y j ∈ T) ∧ r = |(sampleMatrix f x y).det| ^ (1 / (n : ℝ))}

theorem maxDetRpow_def {X Y : Type*} (f : X → Y → ℝ)
    (S : Set X) (T : Set Y) (n : ℕ) :
    maxDetRpow f S T n =
      sSup {r | ∃ (x : Fin n → X) (y : Fin n → Y),
        (∀ i, x i ∈ S) ∧ (∀ j, y j ∈ T) ∧ r = |(sampleMatrix f x y).det| ^ (1 / (n : ℝ))} :=
  rfl

/-- For compact subsets `S ⊆ X`, `T ⊆ Y` and continuous `f`, the set of sampled determinant
`n`-th roots over `S^n × T^n` is bounded above. -/
theorem bddAbove_sampleDetRpow {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y → ℝ} {S : Set X} {T : Set Y}
    (hS : IsCompact S) (hT : IsCompact T) (hf : Continuous (Function.uncurry f)) (n : ℕ) :
    BddAbove {r | ∃ (x : Fin n → X) (y : Fin n → Y),
      (∀ i, x i ∈ S) ∧ (∀ j, y j ∈ T) ∧ r = |(sampleMatrix f x y).det| ^ (1 / (n : ℝ))} := by
  let KS : Set (Fin n → X) := Set.pi Set.univ fun _ ↦ S
  let KT : Set (Fin n → Y) := Set.pi Set.univ fun _ ↦ T
  have hK : IsCompact (KS ×ˢ KT) :=
    (isCompact_univ_pi fun _ ↦ hS).prod (isCompact_univ_pi fun _ ↦ hT)
  let Φ : (Fin n → X) × (Fin n → Y) → ℝ :=
    fun p ↦ |(sampleMatrix f p.1 p.2).det| ^ (1 / (n : ℝ))
  have hmat : Continuous fun p : (Fin n → X) × (Fin n → Y) ↦ sampleMatrix f p.1 p.2 := by
    refine continuous_matrix fun i j ↦ ?_
    have hpair : Continuous fun p : (Fin n → X) × (Fin n → Y) ↦ (p.1 i, p.2 j) :=
      Continuous.prodMk ((continuous_apply i).comp continuous_fst)
        ((continuous_apply j).comp continuous_snd)
    exact hf.comp hpair
  have hΦ : Continuous Φ :=
    hmat.matrix_det.abs.rpow_const fun _ ↦ Or.inr (by positivity)
  have himg_eq :
      Φ '' (KS ×ˢ KT) =
        {r | ∃ (x : Fin n → X) (y : Fin n → Y),
          (∀ i, x i ∈ S) ∧ (∀ j, y j ∈ T) ∧ r = |(sampleMatrix f x y).det| ^ (1 / (n : ℝ))} := by
    ext r
    simp only [Set.mem_image, Set.mem_prod, Prod.exists, Set.mem_ofPred_eq, KS, KT, Φ,
      Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      exact ⟨x, y, hx, hy, rfl⟩
    · rintro ⟨x, y, hx, hy, rfl⟩
      exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
  rw [← himg_eq]
  exact (hK.image hΦ).bddAbove

/-- Monotonicity of `maxDetRpow` with respect to domain inclusion on nonempty compact sets. -/
theorem maxDetRpow_mono {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y → ℝ} {S' S : Set X} {T' T : Set Y}
    (hSS' : S' ⊆ S) (hTT' : T' ⊆ T)
    (hS' : S'.Nonempty) (hT' : T'.Nonempty)
    (hS : IsCompact S) (hT : IsCompact T)
    (hf : Continuous (Function.uncurry f)) (n : ℕ) :
    maxDetRpow f S' T' n ≤ maxDetRpow f S T n := by
  obtain ⟨u₀, hu₀⟩ := hS'
  obtain ⟨v₀, hv₀⟩ := hT'
  refine csSup_le_csSup (bddAbove_sampleDetRpow hS hT hf n) ?_ ?_
  · refine ⟨_, ⟨fun _ ↦ u₀, fun _ ↦ v₀, fun _ ↦ hu₀, fun _ ↦ hv₀, rfl⟩⟩
  · rintro r ⟨x, y, hx, hy, rfl⟩
    exact ⟨x, y, fun i ↦ hSS' (hx i), fun j ↦ hTT' (hy j), rfl⟩

/-- **Domain restriction residual bound**: running approximate greedy functional LU on the
restriction of `f` to nonempty compact subsets `S ⊆ X` and `T ⊆ Y` yields a minimum residual
norm controlled by `γ⁻¹ * maxDetRpow f S T n` and hence by `γ⁻¹ * maxDetRpow f univ univ n`. -/
theorem func_lu_min_norm_restriction_le {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    (f : X → Y → ℝ) (hf : Continuous (Function.uncurry f))
    {S : Set X} {T : Set Y}
    (hSc : IsCompact S) (hSne : S.Nonempty)
    (hTc : IsCompact T) (hTne : T.Nonempty)
    (x : ℕ → S) (y : ℕ → T) (γ : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hpiv : ∀ k < n, funcLUPivot (fun (u : S) (v : T) ↦ f u.1 v.1) x y k ≠ 0)
    (hgreedy : IsApproxGreedyFuncLU (fun (u : S) (v : T) ↦ f u.1 v.1) x y γ n) :
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦ funcSupNorm (subspaceLUResidual f S T x y k)) ≤
      γ⁻¹ * maxDetRpow f S T n ∧
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦ funcSupNorm (subspaceLUResidual f S T x y k)) ≤
      γ⁻¹ * maxDetRpow f Set.univ Set.univ n := by
  have hγ0 : 0 < γ := hgreedy.1
  have hdet_bound :=
    func_lu_min_norm_le_det (fun (u : S) (v : T) ↦ f u.1 v.1) x y γ n hn hpiv hgreedy
  have hmat_eq :
      sampleMatrix (fun (u : S) (v : T) ↦ f u.1 v.1)
          (fun k : Fin n ↦ x k) (fun k : Fin n ↦ y k) =
        sampleMatrix f (fun k : Fin n ↦ (x k).1) (fun k : Fin n ↦ (y k).1) :=
    rfl
  have hmem_ST :
      |(sampleMatrix f (fun k : Fin n ↦ (x k).1) (fun k : Fin n ↦ (y k).1)).det| ^
          (1 / (n : ℝ)) ∈
        {r | ∃ (x' : Fin n → X) (y' : Fin n → Y),
          (∀ i, x' i ∈ S) ∧ (∀ j, y' j ∈ T) ∧
            r = |(sampleMatrix f x' y').det| ^ (1 / (n : ℝ))} :=
    ⟨fun k ↦ (x k).1, fun k ↦ (y k).1, fun k ↦ (x k).2, fun k ↦ (y k).2, rfl⟩
  have hle_ST :
      |(sampleMatrix (fun (u : S) (v : T) ↦ f u.1 v.1)
          (fun k : Fin n ↦ x k) (fun k : Fin n ↦ y k)).det| ^ (1 / (n : ℝ)) ≤
        maxDetRpow f S T n := by
    rw [hmat_eq]
    exact le_csSup (bddAbove_sampleDetRpow hSc hTc hf n) hmem_ST
  have hinv_nonneg : 0 ≤ γ⁻¹ := (inv_pos.mpr hγ0).le
  have hbound_ST :
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun k : Fin n ↦ funcSupNorm (subspaceLUResidual f S T x y k)) ≤
        γ⁻¹ * maxDetRpow f S T n :=
    hdet_bound.trans (mul_le_mul_of_nonneg_left hle_ST hinv_nonneg)
  have hmono_univ : maxDetRpow f S T n ≤ maxDetRpow f Set.univ Set.univ n :=
    maxDetRpow_mono (Set.subset_univ S) (Set.subset_univ T) hSne hTne
      isCompact_univ isCompact_univ hf n
  have hbound_univ :
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun k : Fin n ↦ funcSupNorm (subspaceLUResidual f S T x y k)) ≤
        γ⁻¹ * maxDetRpow f Set.univ Set.univ n :=
    hbound_ST.trans (mul_le_mul_of_nonneg_left hmono_univ hinv_nonneg)
  exact ⟨hbound_ST, hbound_univ⟩

end RestrictionMonotonicity

section NonVacuityWitness

/-- Concrete benchmark witness on `unitInterval × unitInterval` verifying joint satisfiability
of approximate greedy pivoting, nonzero pivots, and the determinant identity for `n = 2`. -/
theorem exists_unitInterval_funcLU_witness :
    ∃ (f : unitInterval → unitInterval → ℝ)
      (x : ℕ → unitInterval) (y : ℕ → unitInterval),
      Continuous (Function.uncurry f) ∧
      (∀ k < 2, funcLUPivot f x y k ≠ 0) ∧
      IsApproxGreedyFuncLU f x y (1 / 3) 2 ∧
      (sampleMatrix f (fun k : Fin 2 ↦ x k) (fun k : Fin 2 ↦ y k)).det = -1 := by
  let f : unitInterval → unitInterval → ℝ := fun u v ↦ (u : ℝ) + (v : ℝ) + 1
  let x : ℕ → unitInterval := fun k ↦ if k = 0 then 0 else 1
  let y : ℕ → unitInterval := fun k ↦ if k = 0 then 0 else 1
  have hf : Continuous (Function.uncurry f) := by
    refine Continuous.add (Continuous.add ?_ ?_) continuous_const
    · exact continuous_subtype_val.comp continuous_fst
    · exact continuous_subtype_val.comp continuous_snd
  have hpiv0 : funcLUPivot f x y 0 = 1 := by
    simp [funcLUPivot, f, x, y]
  have hres1 : ∀ u v : unitInterval, funcLUResidual f x y 1 u v = -((u : ℝ) * (v : ℝ)) := by
    intro u v
    simp only [funcLUResidual_succ, funcLUResidual_zero, f, x, y]
    norm_num
    ring
  have hpiv1 : funcLUPivot f x y 1 = -1 := by
    rw [funcLUPivot_def, hres1]
    simp [x, y]
  have hpiv : ∀ k < 2, funcLUPivot f x y k ≠ 0 := by
    intro k hk
    rcases k with _ | _ | k
    · rw [hpiv0]
      norm_num
    · rw [hpiv1]
      norm_num
    · omega
  have hbdd0 : BddAbove (Set.range fun p : unitInterval × unitInterval ↦
      |funcLUResidual f x y 0 p.1 p.2|) :=
    bddAbove_range_abs_funcLUResidual hf x y 0 (fun m hm ↦ absurd hm (Nat.not_lt_zero m))
  have hsup0 : funcSupNorm (funcLUResidual f x y 0) ≤ 3 := by
    refine (funcSupNorm_le_iff hbdd0).2 fun u v ↦ ?_
    simp only [funcLUResidual_zero, f]
    have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    have hv0 : (0 : ℝ) ≤ v := v.2.1
    have hv1 : (v : ℝ) ≤ 1 := v.2.2
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hbdd1 : BddAbove (Set.range fun p : unitInterval × unitInterval ↦
      |funcLUResidual f x y 1 p.1 p.2|) :=
    bddAbove_range_abs_funcLUResidual hf x y 1 (fun m hm ↦ hpiv m (Nat.lt_succ_of_lt hm))
  have hsup1 : funcSupNorm (funcLUResidual f x y 1) ≤ 1 := by
    refine (funcSupNorm_le_iff hbdd1).2 fun u v ↦ ?_
    rw [hres1, abs_neg, abs_mul, abs_of_nonneg u.2.1, abs_of_nonneg v.2.1]
    nlinarith [u.2.1, u.2.2, v.2.1, v.2.2]
  have hgreedy : IsApproxGreedyFuncLU f x y (1 / 3) 2 := by
    refine ⟨by norm_num, by norm_num, fun k hk ↦ ?_⟩
    rcases k with _ | _ | k
    · rw [hpiv0, funcLUResidual_zero]
      rw [funcLUResidual_zero] at hsup0
      norm_num
      linarith
    · rw [hpiv1]
      norm_num
      linarith
    · omega
  have hdet :
      (sampleMatrix f (fun k : Fin 2 ↦ x k) (fun k : Fin 2 ↦ y k)).det = -1 := by
    rw [func_lu_det_eq_prod f x y 2 hpiv, Finset.prod_range_succ, Finset.prod_range_one,
      hpiv0, hpiv1]
    norm_num
  exact ⟨f, x, y, hf, hpiv, hgreedy, hdet⟩

end NonVacuityWitness

end Papers.arxiv_2607_26863
