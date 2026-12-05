module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Cheng, Qichen Liao, Hao Wu, Shuai
   Yang, "FINOM: Fast Sinkhorn on Non-uniform Meshes", arXiv:2605.26659v1,
   https://arxiv.org/abs/2605.26659v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26659.FastMatVec1D
public import TauCeti.Data.Matrix.EntropicTransport
public import TauCeti.Data.Matrix.Sinkhorn.Basic
public import TauCeti.Data.Matrix.Sinkhorn.Log
public import TauCeti.Data.Matrix.Sinkhorn.Rate

/-!
# 1D FINOM Algorithm, Entropic Optimal Transport, and Convergence

Formalizes Section 1, Section 2.1, and Algorithm 1 (`alg:FINOM`) of Qihao Cheng, Qichen Liao, Hao
Wu, and Shuai Yang, *FINOM: Fast Sinkhorn on Non-uniform Meshes* (`arXiv:2605.26659`), in
rectangular generality `N M : ℕ` and connects them to `TauCeti`'s entropic optimal transport and
Sinkhorn convergence modules.

We define the 1D Wasserstein-1 cost matrix `costMatrix1D`, the primal objective `primalW1Obj1D`,
and the entropy-regularized objective `entropicObj1D`, prove that `entropicObj1D` agrees with
`Matrix.entropicTransportObjective` on `Matrix.transportPolytope u v` up to a marginal-dependent
constant, and deduce existence and uniqueness of the positive diagonal scaling minimizer. We then
formalize standard 1D Sinkhorn updates and the bounded `while`-loop of 1D FINOM, prove exact
step-by-step and loop-level equivalence on ascending meshes, establish convergence to the unique
entropic minimizer, derive the Franklin--Lorenz exponential decay rate for the column marginal
residual and finite-step termination for every positive tolerance, connect the stabilized 1D kernel
to `TauCeti`'s log-domain Sinkhorn iteration, and instantiate all hypotheses on a 5-point
non-uniform benchmark.

## Main declarations

* `costMatrix1D`, `primalW1Obj1D`, `entropicObj1D`: 1D `W_1` cost, primal transport objective, and
  entropy-regularized objective, with equivalence to `Matrix.entropicTransportObjective` and
  existence/uniqueness of the Gibbs diagonal scaling minimizer (`existsUnique_entropicObj1D_min`).
* `sinkhornHalfCol`, `sinkhornHalfRow`, `sinkhornPairStep1D`, `sinkhornState1D`, `marginalErr1D`,
  `sinkhornLoop1D`, `sinkhornAlg1D`: standard 1D Sinkhorn iteration and bounded loop via
  `Matrix.sinkhornUpdate`.
* `finomInit1D`, `finomHalfCol`, `finomHalfRow`, `finomStep1D`, `finomPairStep1D`, `finomPlan1D`,
  `finomState1D`, `finomMarginalErr1D`, `finomLoop1D`, `finomAlg1D`: 1D FINOM updates and bounded
  `while`-loop using `fastMulVec1D`, with exact equivalence to standard Sinkhorn
  (`finomStep1D_eq_sinkhornStep`, `finomLoop1D_eq_sinkhornLoop`).
* `finomPlan1D_tendsto`, `finomMarginalErr1D_le`, `finomLoop1D_terminates_within_tol`: convergence
  of 1D FINOM plans to the unique entropic minimizer, exponential `ℓ¹` residual decay, and
  finite-step termination within arbitrary positive tolerance.
* `logKernel1D`, `stabFinomStep1D`, `exp_logSinkhornStep_eq_finomStep1D`: log-domain correspondence
  with `TauCeti.Data.Matrix.Sinkhorn.Log`.
* `exU`, `exV`, `ex_finom_witness`: concrete 5-point non-uniform mesh witness.

## Source correspondence

* Primal 1D `W_1` problem and transport polytope: Section 1, Equation (1.1) of `FINOM.tex`.
* Entropy-regularized objective and Gibbs scaling: Section 2.1, Equation (2.1) of `FINOM.tex`.
* Standard Sinkhorn updates: Section 2.1, Equation (2.2) of `FINOM.tex`.
* 1D FINOM `while`-loop algorithm: Section 2.3, Algorithm 1 (`alg:FINOM`) of `FINOM.tex`.
* Log-domain connection: Remark 2.1 (`rem:log-domain-stabilization`) of `FINOM.tex`.
-/

@[expose] public section

open Filter Finset Topology
open scoped Matrix

namespace Papers.arxiv_2605_26659

/-! ### 1D `W_1` Cost Matrix, Primal Problem, and Entropic Regularization -/

section PrimalAndEntropic

/-- The 1D Wasserstein-1 ground cost matrix `C i j = |x i - y j|`. -/
noncomputable def costMatrix1D {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) :
    Matrix (Fin N) (Fin M) ℝ := Matrix.of fun i j ↦ |x i - y j|

/-- Definitional formula for `costMatrix1D`. -/
theorem costMatrix1D_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) :
    costMatrix1D x y = Matrix.of fun i j ↦ |x i - y j| := rfl

/-- Entrywise evaluation of `costMatrix1D`. -/
@[simp] theorem costMatrix1D_apply {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ)
    (i : Fin N) (j : Fin M) : costMatrix1D x y i j = |x i - y j| := rfl

/-- Every entry of `costMatrix1D` is nonnegative. -/
theorem costMatrix1D_nonneg {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (i : Fin N) (j : Fin M) :
    0 ≤ costMatrix1D x y i j := abs_nonneg _

/-- Transposing `costMatrix1D` swaps the meshes `x` and `y`. -/
@[simp] theorem costMatrix1D_transpose {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) :
    (costMatrix1D x y)ᵀ = costMatrix1D y x := by ext i j; simp [abs_sub_comm]

/-- The 1D Gibbs kernel `kernel1D x y ε` is entrywise `exp (-C i j / ε)`. -/
theorem kernel1D_eq_exp_neg_cost_div {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) :
    kernel1D x y ε = (costMatrix1D x y).map fun c ↦ Real.exp (-c / ε) := by
  ext i j; simp [kernel1D_apply, costMatrix1D_apply]

/-- Characterization of `Matrix.transportPolytope u v` via multiplication by all-ones vectors:
`P ∈ Π(u, v)` iff `P` has nonnegative entries, `P *ᵥ 1 = u`, and `Pᵀ *ᵥ 1 = v`. -/
theorem mem_transportPolytope_iff_mulVec_ones {N M : ℕ} {u : Fin N → ℝ} {v : Fin M → ℝ}
    {P : Matrix (Fin N) (Fin M) ℝ} :
    P ∈ Matrix.transportPolytope u v ↔
      (∀ i j, 0 ≤ P i j) ∧ P *ᵥ (fun _ ↦ 1) = u ∧ Pᵀ *ᵥ (fun _ ↦ 1) = v := by
  rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
  simp only [funext_iff, Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, mul_one]

/-- Primal 1D Wasserstein-1 transport cost objective `∑ i, ∑ j, |x i - y j| * P i j`. -/
noncomputable def primalW1Obj1D {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ)
    (P : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin M, costMatrix1D x y i j * P i j

/-- Definitional formula for `primalW1Obj1D`. -/
theorem primalW1Obj1D_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ)
    (P : Matrix (Fin N) (Fin M) ℝ) :
    primalW1Obj1D x y P = ∑ i : Fin N, ∑ j : Fin M, costMatrix1D x y i j * P i j := rfl

/-- Nonnegativity of `primalW1Obj1D` for entrywise nonnegative matrices. -/
theorem primalW1Obj1D_nonneg {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ)
    {P : Matrix (Fin N) (Fin M) ℝ} (hP : ∀ i j, 0 ≤ P i j) : 0 ≤ primalW1Obj1D x y P :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (costMatrix1D_nonneg x y i j) (hP i j)

/-- Existence of a minimizer for the primal 1D `W_1` transport problem over
`Matrix.transportPolytope u v` for nonnegative marginals of equal total mass. -/
theorem exists_isMinOn_primalW1Obj1D {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ)
    {u : Fin N → ℝ} {v : Fin M → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hmass : ∑ i, u i = ∑ j, v j) :
    ∃ P ∈ Matrix.transportPolytope u v,
      IsMinOn (primalW1Obj1D x y) (Matrix.transportPolytope u v) P := by
  obtain ⟨P, hP0, hPm, _⟩ :=
    Matrix.exists_relEntropy_minOn_of_nonneg (costMatrix1D x y) u v hu hv hmass
  have hcont : Continuous (primalW1Obj1D x y) := by rw [funext (primalW1Obj1D_def x y)]; fun_prop
  obtain ⟨Q, hQmem, hQmin⟩ := (Matrix.isCompact_setOf_nonneg_hasMarginals u v).exists_isMinOn
    ⟨P, ⟨hP0, hPm⟩⟩ hcont.continuousOn
  exact ⟨Q, Matrix.mem_transportPolytope.mpr hQmem,
    fun R hR ↦ hQmin (Matrix.mem_transportPolytope.mp hR)⟩

/-- Entropy-regularized 1D transport objective with unnormalized relative entropy:
`∑ i, ∑ j, C i j * P i j + ε * ∑ i, ∑ j, P i j * (log (P i j) - 1)`. -/
noncomputable def entropicObj1D {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (P : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin M, costMatrix1D x y i j * P i j +
    ε * ∑ i : Fin N, ∑ j : Fin M, P i j * (Real.log (P i j) - 1)

/-- Definitional formula for `entropicObj1D`. -/
theorem entropicObj1D_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (P : Matrix (Fin N) (Fin M) ℝ) :
    entropicObj1D x y ε P = ∑ i : Fin N, ∑ j : Fin M, costMatrix1D x y i j * P i j +
      ε * ∑ i : Fin N, ∑ j : Fin M, P i j * (Real.log (P i j) - 1) := rfl

/-- On `Matrix.transportPolytope u v`, `entropicObj1D` equals
`(costMatrix1D x y).entropicTransportObjective ε u v` plus a constant depending only on
`(u, v, ε)`. -/
theorem entropicObj1D_eq_entropicTransportObjective_add_const {N M : ℕ} (x : Fin N → ℝ)
    (y : Fin M → ℝ) (ε : ℝ) {u : Fin N → ℝ} {v : Fin M → ℝ} {P : Matrix (Fin N) (Fin M) ℝ}
    (hP : P ∈ Matrix.transportPolytope u v) :
    entropicObj1D x y ε P = (costMatrix1D x y).entropicTransportObjective ε u v P +
      ε * (∑ i, u i * Real.log (u i) + ∑ j, v j * Real.log (v j) - ∑ i, u i) := by
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.mp hP
  have hcell (i : Fin N) (j : Fin M) :
      P i j * Real.log (Matrix.vecMulVec u v i j) =
        P i j * (Real.log (u i) + Real.log (v j)) := by
    rcases (hP0 i j).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hui := hpos.trans_le (hPm.apply_le hP0 i j).1
      have hvj := hpos.trans_le (hPm.apply_le hP0 i j).2
      rw [Matrix.vecMulVec_apply, Real.log_mul hui.ne' hvj.ne']
  have hlog := hPm.sum_sum_mul_add (fun i ↦ Real.log (u i)) (fun j ↦ Real.log (v j))
  have hmass : ∑ i : Fin N, ∑ j : Fin M, P i j = ∑ i, u i := hPm.sum_sum_eq
  rw [entropicObj1D_def, Matrix.entropicTransportObjective_def, Matrix.relEntropy_def]
  simp only [mul_sub, mul_one, hcell, Finset.sum_sub_distrib]
  rw [hmass, hlog]; ring

/-- A plan in `Matrix.transportPolytope u v` minimizes `entropicObj1D x y ε` iff it minimizes
`(costMatrix1D x y).entropicTransportObjective ε u v`. -/
theorem isMinOn_entropicObj1D_iff {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    {u : Fin N → ℝ} {v : Fin M → ℝ} {P : Matrix (Fin N) (Fin M) ℝ}
    (hP : P ∈ Matrix.transportPolytope u v) :
    IsMinOn (entropicObj1D x y ε) (Matrix.transportPolytope u v) P ↔
      IsMinOn ((costMatrix1D x y).entropicTransportObjective ε u v)
        (Matrix.transportPolytope u v) P := by
  simp only [isMinOn_iff]; constructor
  · intro h Q hQ; have hPQ := h Q hQ
    rw [entropicObj1D_eq_entropicTransportObjective_add_const x y ε hP,
      entropicObj1D_eq_entropicTransportObjective_add_const x y ε hQ] at hPQ; linarith
  · intro h Q hQ; have hPQ := h Q hQ
    rw [entropicObj1D_eq_entropicTransportObjective_add_const x y ε hP,
      entropicObj1D_eq_entropicTransportObjective_add_const x y ε hQ]; linarith

/-- Entrywise evaluation of `Matrix.diagonal φ * kernel1D x y ε * Matrix.diagonal ψ`. -/
theorem diagonal_mul_kernel1D_mul_diagonal_apply {N M : ℕ} (x : Fin N → ℝ)
    (y : Fin M → ℝ) (ε : ℝ) (φ : Fin N → ℝ) (ψ : Fin M → ℝ) (i : Fin N) (j : Fin M) :
    (Matrix.diagonal φ * kernel1D x y ε * Matrix.diagonal ψ) i j =
      φ i * kernel1D x y ε i j * ψ j := by rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The matrix `Matrix.diagonal φ * kernel1D x y ε * Matrix.diagonal ψ` is a diagonal scaling of
`kernel1D x y ε` by `φ` and `ψ`. -/
theorem isDiagonalScaling_diagonal_mul {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (φ : Fin N → ℝ) (ψ : Fin M → ℝ) :
    Matrix.IsDiagonalScaling (Matrix.diagonal φ * kernel1D x y ε * Matrix.diagonal ψ)
      (kernel1D x y ε) φ ψ :=
  (Matrix.isDiagonalScaling_def _ _ _ _).mpr fun i j ↦
    diagonal_mul_kernel1D_mul_diagonal_apply x y ε φ ψ i j

/-- Characterization of optimal plans for `entropicObj1D`: for `0 < ε` and strictly positive
marginals `u, v`, a plan `P ∈ Matrix.transportPolytope u v` minimizes `entropicObj1D x y ε` iff
it is a diagonal scaling of `kernel1D x y ε` by strictly positive scaling vectors. -/
theorem isMinOn_entropicObj1D_iff_isDiagonalScaling {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ)
    {ε : ℝ} (hε : 0 < ε) {u : Fin N → ℝ} {v : Fin M → ℝ} (hu : ∀ i, 0 < u i)
    (hv : ∀ j, 0 < v j) {P : Matrix (Fin N) (Fin M) ℝ} (hP : P ∈ Matrix.transportPolytope u v) :
    IsMinOn (entropicObj1D x y ε) (Matrix.transportPolytope u v) P ↔
      ∃ (φ : Fin N → ℝ) (ψ : Fin M → ℝ), (∀ i, 0 < φ i) ∧ (∀ j, 0 < ψ j) ∧
        Matrix.IsDiagonalScaling P (kernel1D x y ε) φ ψ := by
  rw [isMinOn_entropicObj1D_iff x y ε hP, Matrix.isMinOn_entropicTransportObjective_iff hε hu hv hP]
  constructor
  · rintro ⟨f, g, hfg⟩
    refine ⟨fun i ↦ u i * Real.exp (f i / ε), fun j ↦ v j * Real.exp (g j / ε),
      fun i ↦ mul_pos (hu i) (Real.exp_pos _), fun j ↦ mul_pos (hv j) (Real.exp_pos _),
      (Matrix.isDiagonalScaling_def _ _ _ _).mpr fun i j ↦ ?_⟩
    rw [hfg i j, kernel1D_apply, costMatrix1D_apply]
    have hexp : (f i + g j - |x i - y j|) / ε = f i / ε + (-|x i - y j| / ε) + g j / ε := by
      ring
    rw [hexp, Real.exp_add, Real.exp_add]; ring
  · rintro ⟨φ, ψ, hφ, hψ, hdiag⟩
    refine ⟨fun i ↦ ε * Real.log (φ i / u i), fun j ↦ ε * Real.log (ψ j / v j), fun i j ↦ ?_⟩
    have hexp : (ε * Real.log (φ i / u i) + ε * Real.log (ψ j / v j) -
        costMatrix1D x y i j) / ε =
        Real.log (φ i / u i) + Real.log (ψ j / v j) + (-|x i - y j| / ε) := by
      rw [costMatrix1D_apply]; field_simp [hε.ne']; ring
    rw [hexp, Real.exp_add, Real.exp_add, Real.exp_log (div_pos (hφ i) (hu i)),
      Real.exp_log (div_pos (hψ j) (hv j))]
    have hPij := (Matrix.isDiagonalScaling_def _ _ _ _).mp hdiag i j
    rw [kernel1D_apply] at hPij; rw [hPij]
    have hui : u i ≠ 0 := (hu i).ne'; have hvj : v j ≠ 0 := (hv j).ne'; field_simp

/-- Existence and uniqueness of the minimizer of `entropicObj1D` on `Matrix.transportPolytope u v`
for `0 < ε` and strictly positive marginals `u, v` of equal total mass. -/
theorem existsUnique_entropicObj1D_min {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) {ε : ℝ}
    (hε : 0 < ε) {u : Fin N → ℝ} {v : Fin M → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hmass : ∑ i, u i = ∑ j, v j) :
    ∃! P : Matrix (Fin N) (Fin M) ℝ, P ∈ Matrix.transportPolytope u v ∧
      IsMinOn (entropicObj1D x y ε) (Matrix.transportPolytope u v) P := by
  obtain ⟨φ, ψ, hφ, hψ, hrow, hcol⟩ :=
    Matrix.exists_sinkhorn_scaling (kernel1D_pos x y ε) hu hv hmass
  let P : Matrix (Fin N) (Fin M) ℝ := Matrix.diagonal φ * kernel1D x y ε * Matrix.diagonal ψ
  have hdiag := isDiagonalScaling_diagonal_mul x y ε φ ψ
  have hPmem : P ∈ Matrix.transportPolytope u v := (Matrix.mem_transportPolytope).mpr
    ⟨fun i j ↦ (hdiag.pos (kernel1D_pos x y ε) hφ hψ i j).le,
      hdiag.hasMarginals u v (fun i ↦ by simpa [mul_assoc] using hrow i)
        (fun j ↦ by simpa [mul_assoc] using hcol j)⟩
  have hmin : IsMinOn (entropicObj1D x y ε) (Matrix.transportPolytope u v) P :=
    (isMinOn_entropicObj1D_iff_isDiagonalScaling x y hε hu hv hPmem).mpr ⟨φ, ψ, hφ, hψ, hdiag⟩
  exact ⟨P, ⟨hPmem, hmin⟩, fun Q ⟨hQmem, hQmin⟩ ↦
    Matrix.eq_of_isMinOn_entropicTransportObjective hε hu hv hQmem
      ((isMinOn_entropicObj1D_iff x y ε hQmem).mp hQmin) hPmem
      ((isMinOn_entropicObj1D_iff x y ε hPmem).mp hmin)⟩

/-- Every minimizer of `entropicObj1D` on `Matrix.transportPolytope u v` has the diagonal scaling
form `diag(φ) * kernel1D x y ε * diag(ψ)` with strictly positive scaling vectors `φ, ψ`. -/
theorem entropicObj1D_min_eq_diagonalScaling {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) {ε : ℝ}
    (hε : 0 < ε) {u : Fin N → ℝ} {v : Fin M → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    {P : Matrix (Fin N) (Fin M) ℝ} (hP : P ∈ Matrix.transportPolytope u v)
    (hmin : IsMinOn (entropicObj1D x y ε) (Matrix.transportPolytope u v) P) :
    ∃ (φ : Fin N → ℝ) (ψ : Fin M → ℝ), (∀ i, 0 < φ i) ∧ (∀ j, 0 < ψ j) ∧
      P = Matrix.diagonal φ * kernel1D x y ε * Matrix.diagonal ψ ∧
      Matrix.IsDiagonalScaling P (kernel1D x y ε) φ ψ := by
  obtain ⟨φ, ψ, hφ, hψ, hdiag⟩ :=
    (isMinOn_entropicObj1D_iff_isDiagonalScaling x y hε hu hv hP).mp hmin
  refine ⟨φ, ψ, hφ, hψ, ?_, hdiag⟩
  ext i j; rw [(Matrix.isDiagonalScaling_def _ _ _ _).mp hdiag i j,
    diagonal_mul_kernel1D_mul_diagonal_apply]

end PrimalAndEntropic

/-! ### Standard Sinkhorn Iteration vs 1D FINOM Algorithm -/

section FinomVsSinkhorn

/-- Standard Sinkhorn column update `v ⊘ ((kernel1D x y ε)ᵀ *ᵥ φ)` via `Matrix.sinkhornUpdate`. -/
noncomputable def sinkhornHalfCol {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (v : Fin M → ℝ) (φ : Fin N → ℝ) : Fin M → ℝ := (kernel1D x y ε)ᵀ.sinkhornUpdate v φ

/-- Definitional formula for `sinkhornHalfCol`. -/
theorem sinkhornHalfCol_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) (v : Fin M → ℝ)
    (φ : Fin N → ℝ) : sinkhornHalfCol x y ε v φ = (kernel1D x y ε)ᵀ.sinkhornUpdate v φ := rfl

/-- Entrywise evaluation of `sinkhornHalfCol`. -/
@[simp] theorem sinkhornHalfCol_apply {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (v : Fin M → ℝ) (φ : Fin N → ℝ) (j : Fin M) :
    sinkhornHalfCol x y ε v φ j = v j / ((kernel1D x y ε)ᵀ *ᵥ φ) j :=
  Matrix.sinkhornUpdate_apply (kernel1D x y ε)ᵀ v φ j

/-- Standard Sinkhorn row update `u ⊘ (kernel1D x y ε *ᵥ ψ)` via `Matrix.sinkhornUpdate`. -/
noncomputable def sinkhornHalfRow {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (u : Fin N → ℝ) (ψ : Fin M → ℝ) : Fin N → ℝ := (kernel1D x y ε).sinkhornUpdate u ψ

/-- Definitional formula for `sinkhornHalfRow`. -/
theorem sinkhornHalfRow_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) (u : Fin N → ℝ)
    (ψ : Fin M → ℝ) : sinkhornHalfRow x y ε u ψ = (kernel1D x y ε).sinkhornUpdate u ψ := rfl

/-- Entrywise evaluation of `sinkhornHalfRow`. -/
@[simp] theorem sinkhornHalfRow_apply {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (u : Fin N → ℝ) (ψ : Fin M → ℝ) (i : Fin N) :
    sinkhornHalfRow x y ε u ψ i = u i / (kernel1D x y ε *ᵥ ψ) i :=
  Matrix.sinkhornUpdate_apply (kernel1D x y ε) u ψ i

/-- One full standard Sinkhorn step returning the updated scaling pair `(φ', ψ')`. -/
noncomputable def sinkhornPairStep1D {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (u : Fin N → ℝ) (v : Fin M → ℝ) (φ : Fin N → ℝ) : (Fin N → ℝ) × (Fin M → ℝ) :=
  let ψ' := sinkhornHalfCol x y ε v φ; (sinkhornHalfRow x y ε u ψ', ψ')

/-- Definitional formula for `sinkhornPairStep1D`. -/
theorem sinkhornPairStep1D_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (u : Fin N → ℝ) (v : Fin M → ℝ) (φ : Fin N → ℝ) : sinkhornPairStep1D x y ε u v φ =
      ((kernel1D x y ε).sinkhornStep u v φ, sinkhornHalfCol x y ε v φ) := by
  rw [sinkhornPairStep1D, sinkhornHalfRow_def, sinkhornHalfCol_def, Matrix.sinkhornStep_def]

/-- Unbounded standard 1D Sinkhorn scaling state sequence `(φ^(l), ψ^(l))` from `(φ₀, ψ₀)`. -/
noncomputable def sinkhornState1D {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (u : Fin N → ℝ) (v : Fin M → ℝ) (φ₀ : Fin N → ℝ) (ψ₀ : Fin M → ℝ) :
    ℕ → (Fin N → ℝ) × (Fin M → ℝ)
  | 0 => (φ₀, ψ₀)
  | l + 1 => sinkhornPairStep1D x y ε u v (sinkhornState1D x y ε u v φ₀ ψ₀ l).1

/-- Initial value of `sinkhornState1D`. -/
@[simp] theorem sinkhornState1D_zero {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (u : Fin N → ℝ) (v : Fin M → ℝ) (φ₀ : Fin N → ℝ) (ψ₀ : Fin M → ℝ) :
    sinkhornState1D x y ε u v φ₀ ψ₀ 0 = (φ₀, ψ₀) := rfl

/-- Recurrence step of `sinkhornState1D`. -/
@[simp] theorem sinkhornState1D_succ {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (u : Fin N → ℝ) (v : Fin M → ℝ) (φ₀ : Fin N → ℝ) (ψ₀ : Fin M → ℝ) (l : ℕ) :
    sinkhornState1D x y ε u v φ₀ ψ₀ (l + 1) =
      sinkhornPairStep1D x y ε u v (sinkhornState1D x y ε u v φ₀ ψ₀ l).1 := rfl

/-- The first component of `sinkhornState1D` at step `l` is
`((kernel1D x y ε).sinkhornStep u v)^[l] φ₀`. -/
theorem sinkhornState1D_fst_eq_iterate {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (u : Fin N → ℝ) (v : Fin M → ℝ) (φ₀ : Fin N → ℝ) (ψ₀ : Fin M → ℝ) (l : ℕ) :
    (sinkhornState1D x y ε u v φ₀ ψ₀ l).1 = ((kernel1D x y ε).sinkhornStep u v)^[l] φ₀ :=
  Nat.rec rfl (fun l ih ↦ by
    rw [sinkhornState1D_succ, sinkhornPairStep1D_def, Function.iterate_succ_apply', ih]) l

/-- The `ℓ¹` column marginal residual `‖diag(ψ) Kᵀ φ - v‖₁` using the explicit kernel `K`. -/
noncomputable def marginalErr1D {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (v : Fin M → ℝ) (φ : Fin N → ℝ) (ψ : Fin M → ℝ) : ℝ :=
  ∑ j : Fin M, |ψ j * ((kernel1D x y ε)ᵀ *ᵥ φ) j - v j|

/-- Definitional formula for `marginalErr1D`. -/
theorem marginalErr1D_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) (v : Fin M → ℝ)
    (φ : Fin N → ℝ) (ψ : Fin M → ℝ) :
    marginalErr1D x y ε v φ ψ = ∑ j : Fin M, |ψ j * ((kernel1D x y ε)ᵀ *ᵥ φ) j - v j| := rfl

/-- `marginalErr1D` in diagonal-matrix-vector notation `∑ j, |(diag(ψ) *ᵥ (Kᵀ *ᵥ φ) - v) j|`. -/
theorem marginalErr1D_eq_sum_abs_diag_mulVec {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (v : Fin M → ℝ) (φ : Fin N → ℝ) (ψ : Fin M → ℝ) : marginalErr1D x y ε v φ ψ =
      ∑ j : Fin M, |(Matrix.diagonal ψ *ᵥ ((kernel1D x y ε)ᵀ *ᵥ φ) - v) j| := by
  rw [marginalErr1D_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.sub_apply, Matrix.mulVec_diagonal]

/-- `marginalErr1D` equals the `ℓ¹` column-sum error of `diag(φ) * K * diag(ψ)` against `v`. -/
theorem marginalErr1D_eq_sum_abs_colSum_sub {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (v : Fin M → ℝ) (φ : Fin N → ℝ) (ψ : Fin M → ℝ) : marginalErr1D x y ε v φ ψ = ∑ j : Fin M,
      |∑ i : Fin N, (Matrix.diagonal φ * kernel1D x y ε * Matrix.diagonal ψ) i j - v j| := by
  rw [marginalErr1D_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : ∑ i : Fin N, (Matrix.diagonal φ * kernel1D x y ε * Matrix.diagonal ψ) i j =
      ψ j * ((kernel1D x y ε)ᵀ *ᵥ φ) j := by
    simp_rw [diagonal_mul_kernel1D_mul_diagonal_apply, Matrix.mulVec_apply_eq_sum,
      Matrix.transpose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcol]

/-- Bounded `while`-loop of standard 1D Sinkhorn: executes at most `itr_max` iterations while
`tol < marginalErr1D x y ε v φ ψ`, returning the final scaling vector pair `(φ, ψ)`. -/
noncomputable def sinkhornLoop1D {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (u : Fin N → ℝ) (v : Fin M → ℝ) (tol : ℝ) :
    ℕ → (Fin N → ℝ) × (Fin M → ℝ) → (Fin N → ℝ) × (Fin M → ℝ)
  | 0, state => state
  | rem + 1, state => if tol < marginalErr1D x y ε v state.1 state.2 then
      sinkhornLoop1D x y ε u v tol rem (sinkhornPairStep1D x y ε u v state.1) else state

/-- Base case `itr_max = 0` of `sinkhornLoop1D`. -/
@[simp] theorem sinkhornLoop1D_zero {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (u : Fin N → ℝ) (v : Fin M → ℝ) (tol : ℝ) (state : (Fin N → ℝ) × (Fin M → ℝ)) :
    sinkhornLoop1D x y ε u v tol 0 state = state := rfl

/-- Inductive step of `sinkhornLoop1D`. -/
theorem sinkhornLoop1D_succ {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) (u : Fin N → ℝ)
    (v : Fin M → ℝ) (tol : ℝ) (rem : ℕ) (state : (Fin N → ℝ) × (Fin M → ℝ)) :
    sinkhornLoop1D x y ε u v tol (rem + 1) state = if tol < marginalErr1D x y ε v state.1 state.2
      then sinkhornLoop1D x y ε u v tol rem (sinkhornPairStep1D x y ε u v state.1) else state := rfl

/-- Transport plan `diag(φ) * K * diag(ψ)` returned by the bounded standard 1D Sinkhorn loop. -/
noncomputable def sinkhornAlg1D {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (u : Fin N → ℝ) (v : Fin M → ℝ) (itr_max : ℕ) (tol : ℝ) (φ₀ : Fin N → ℝ)
    (ψ₀ : Fin M → ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  let res := sinkhornLoop1D x y ε u v tol itr_max (φ₀, ψ₀)
  Matrix.diagonal res.1 * kernel1D x y ε * Matrix.diagonal res.2

/-- Definitional formula for `sinkhornAlg1D`. -/
theorem sinkhornAlg1D_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) (u : Fin N → ℝ)
    (v : Fin M → ℝ) (itr_max : ℕ) (tol : ℝ) (φ₀ : Fin N → ℝ) (ψ₀ : Fin M → ℝ) :
    sinkhornAlg1D x y ε u v itr_max tol φ₀ ψ₀ =
      let res := sinkhornLoop1D x y ε u v tol itr_max (φ₀, ψ₀)
      Matrix.diagonal res.1 * kernel1D x y ε * Matrix.diagonal res.2 := rfl

/-- Default uniform initial scaling vector `(1 / N) · 1_N`. -/
noncomputable def finomInit1D (N : ℕ) : Fin N → ℝ := fun _ ↦ (1 : ℝ) / N

/-- Definitional formula for `finomInit1D`. -/
theorem finomInit1D_def (N : ℕ) : finomInit1D N = fun _ ↦ (1 : ℝ) / N := rfl

/-- Positivity of `finomInit1D N` when `N ≠ 0`. -/
theorem finomInit1D_pos {N : ℕ} [NeZero N] (i : Fin N) : 0 < finomInit1D N i :=
  div_pos one_pos (Nat.cast_pos.mpr (NeZero.pos N))

/-- Fast 1D FINOM column-scaling half-step `v ⊘ fastMulVec1D y x ε φ`. -/
noncomputable def finomHalfCol {N M : ℕ} [NeZero N] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (v : Fin M → ℝ) (φ : Fin N → ℝ) : Fin M → ℝ := fun j ↦ v j / fastMulVec1D y x ε φ j

/-- Definitional formula for `finomHalfCol`. -/
theorem finomHalfCol_def {N M : ℕ} [NeZero N] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (v : Fin M → ℝ) (φ : Fin N → ℝ) :
    finomHalfCol x y ε v φ = fun j ↦ v j / fastMulVec1D y x ε φ j := rfl

/-- Entrywise evaluation of `finomHalfCol`. -/
@[simp] theorem finomHalfCol_apply {N M : ℕ} [NeZero N] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (v : Fin M → ℝ) (φ : Fin N → ℝ) (j : Fin M) :
    finomHalfCol x y ε v φ j = v j / fastMulVec1D y x ε φ j := rfl

/-- Fast 1D FINOM row-scaling half-step `u ⊘ fastMulVec1D x y ε ψ`. -/
noncomputable def finomHalfRow {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (u : Fin N → ℝ) (ψ : Fin M → ℝ) : Fin N → ℝ := fun i ↦ u i / fastMulVec1D x y ε ψ i

/-- Definitional formula for `finomHalfRow`. -/
theorem finomHalfRow_def {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (u : Fin N → ℝ) (ψ : Fin M → ℝ) :
    finomHalfRow x y ε u ψ = fun i ↦ u i / fastMulVec1D x y ε ψ i := rfl

/-- Entrywise evaluation of `finomHalfRow`. -/
@[simp] theorem finomHalfRow_apply {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (u : Fin N → ℝ) (ψ : Fin M → ℝ) (i : Fin N) :
    finomHalfRow x y ε u ψ i = u i / fastMulVec1D x y ε ψ i := rfl

/-- One full 1D FINOM update on the row scaling vector `φ`. -/
noncomputable def finomStep1D {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (φ : Fin N → ℝ) : Fin N → ℝ :=
  finomHalfRow x y ε u (finomHalfCol x y ε v φ)

/-- Definitional formula for `finomStep1D`. -/
theorem finomStep1D_def {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (φ : Fin N → ℝ) : finomStep1D x y ε u v φ =
      fun i ↦ u i / fastMulVec1D x y ε (fun j ↦ v j / fastMulVec1D y x ε φ j) i := rfl

/-- One full 1D FINOM step returning the updated scaling vector pair `(φ', ψ')`. -/
noncomputable def finomPairStep1D {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ)
    (y : Fin M → ℝ) (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (φ : Fin N → ℝ) :
    (Fin N → ℝ) × (Fin M → ℝ) := let ψ' := finomHalfCol x y ε v φ; (finomHalfRow x y ε u ψ', ψ')

/-- Definitional formula for `finomPairStep1D`. -/
theorem finomPairStep1D_def {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (φ : Fin N → ℝ) :
    finomPairStep1D x y ε u v φ = (finomStep1D x y ε u v φ, finomHalfCol x y ε v φ) := rfl

/-- Transport plan produced by one full 1D FINOM step from `φ`. -/
noncomputable def finomPlan1D {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (φ : Fin N → ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.diagonal (finomStep1D x y ε u v φ) * kernel1D x y ε *
    Matrix.diagonal (finomHalfCol x y ε v φ)

/-- Definitional formula for `finomPlan1D`. -/
theorem finomPlan1D_def {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (φ : Fin N → ℝ) : finomPlan1D x y ε u v φ =
      Matrix.diagonal (finomStep1D x y ε u v φ) * kernel1D x y ε *
        Matrix.diagonal (finomHalfCol x y ε v φ) := rfl

/-- Entrywise evaluation of `finomPlan1D`. -/
@[simp] theorem finomPlan1D_apply {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (φ : Fin N → ℝ) (i : Fin N) (j : Fin M) :
    finomPlan1D x y ε u v φ i j =
      finomStep1D x y ε u v φ i * kernel1D x y ε i j * finomHalfCol x y ε v φ j :=
  diagonal_mul_kernel1D_mul_diagonal_apply x y ε _ _ i j

/-- Unbounded 1D FINOM scaling state sequence `(φ^(l), ψ^(l))` from `(φ₀, ψ₀)`. -/
noncomputable def finomState1D {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (φ₀ : Fin N → ℝ) (ψ₀ : Fin M → ℝ) :
    ℕ → (Fin N → ℝ) × (Fin M → ℝ)
  | 0 => (φ₀, ψ₀)
  | l + 1 => finomPairStep1D x y ε u v (finomState1D x y ε u v φ₀ ψ₀ l).1

/-- Initial value of `finomState1D`. -/
@[simp] theorem finomState1D_zero {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (φ₀ : Fin N → ℝ) (ψ₀ : Fin M → ℝ) :
    finomState1D x y ε u v φ₀ ψ₀ 0 = (φ₀, ψ₀) := rfl

/-- Recurrence step of `finomState1D`. -/
@[simp] theorem finomState1D_succ {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (φ₀ : Fin N → ℝ) (ψ₀ : Fin M → ℝ) (l : ℕ) :
    finomState1D x y ε u v φ₀ ψ₀ (l + 1) =
      finomPairStep1D x y ε u v (finomState1D x y ε u v φ₀ ψ₀ l).1 := rfl

/-- The first component of `finomState1D` at step `l` is `(finomStep1D x y ε u v)^[l] φ₀`. -/
theorem finomState1D_fst_eq_iterate {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ)
    (y : Fin M → ℝ) (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (φ₀ : Fin N → ℝ) (ψ₀ : Fin M → ℝ)
    (l : ℕ) : (finomState1D x y ε u v φ₀ ψ₀ l).1 = (finomStep1D x y ε u v)^[l] φ₀ :=
  Nat.rec rfl (fun l ih ↦ by
    rw [finomState1D_succ, finomPairStep1D_def, Function.iterate_succ_apply', ih]) l

/-- The scaled transport plan formed from `finomState1D` at step `n + 1` equals `finomPlan1D`
evaluated at `(finomStep1D x y ε u v)^[n] φ₀`. -/
theorem finomState1D_plan_succ {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (φ₀ : Fin N → ℝ) (ψ₀ : Fin M → ℝ) (n : ℕ) :
    let s := finomState1D x y ε u v φ₀ ψ₀ (n + 1)
    Matrix.diagonal s.1 * kernel1D x y ε * Matrix.diagonal s.2 =
      finomPlan1D x y ε u v ((finomStep1D x y ε u v)^[n] φ₀) := by
  simp only [finomState1D_succ, finomPairStep1D_def, finomState1D_fst_eq_iterate, finomPlan1D_def]

/-- The `ℓ¹` column marginal residual computed via `fastMulVec1D y x ε φ`. -/
noncomputable def finomMarginalErr1D {N M : ℕ} [NeZero N] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (v : Fin M → ℝ) (φ : Fin N → ℝ) (ψ : Fin M → ℝ) : ℝ :=
  ∑ j : Fin M, |ψ j * fastMulVec1D y x ε φ j - v j|

/-- Definitional formula for `finomMarginalErr1D`. -/
theorem finomMarginalErr1D_def {N M : ℕ} [NeZero N] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (v : Fin M → ℝ) (φ : Fin N → ℝ) (ψ : Fin M → ℝ) :
    finomMarginalErr1D x y ε v φ ψ = ∑ j : Fin M, |ψ j * fastMulVec1D y x ε φ j - v j| := rfl

/-- Bounded `while`-loop of 1D FINOM: executes at most `itr_max` iterations while
`tol < finomMarginalErr1D x y ε v φ ψ`, returning the final scaling vector pair `(φ, ψ)`. -/
noncomputable def finomLoop1D {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (tol : ℝ) :
    ℕ → (Fin N → ℝ) × (Fin M → ℝ) → (Fin N → ℝ) × (Fin M → ℝ)
  | 0, state => state
  | rem + 1, state => if tol < finomMarginalErr1D x y ε v state.1 state.2 then
      finomLoop1D x y ε u v tol rem (finomPairStep1D x y ε u v state.1) else state

/-- Base case `itr_max = 0` of `finomLoop1D`. -/
@[simp] theorem finomLoop1D_zero {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (tol : ℝ) (state : (Fin N → ℝ) × (Fin M → ℝ)) :
    finomLoop1D x y ε u v tol 0 state = state := rfl

/-- Inductive step of `finomLoop1D`. -/
theorem finomLoop1D_succ {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (tol : ℝ) (rem : ℕ)
    (state : (Fin N → ℝ) × (Fin M → ℝ)) : finomLoop1D x y ε u v tol (rem + 1) state =
      if tol < finomMarginalErr1D x y ε v state.1 state.2 then
        finomLoop1D x y ε u v tol rem (finomPairStep1D x y ε u v state.1) else state := rfl

/-- Transport plan `diag(φ) * K * diag(ψ)` returned by the bounded 1D FINOM algorithm. -/
noncomputable def finomAlg1D {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (itr_max : ℕ) (tol : ℝ) (φ₀ : Fin N → ℝ)
    (ψ₀ : Fin M → ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  let res := finomLoop1D x y ε u v tol itr_max (φ₀, ψ₀)
  Matrix.diagonal res.1 * kernel1D x y ε * Matrix.diagonal res.2

/-- Definitional formula for `finomAlg1D`. -/
theorem finomAlg1D_def {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (itr_max : ℕ) (tol : ℝ) (φ₀ : Fin N → ℝ)
    (ψ₀ : Fin M → ℝ) : finomAlg1D x y ε u v itr_max tol φ₀ ψ₀ =
      let res := finomLoop1D x y ε u v tol itr_max (φ₀, ψ₀)
      Matrix.diagonal res.1 * kernel1D x y ε * Matrix.diagonal res.2 := rfl

/-- Exact algebraic equivalence of the 1D FINOM column half-step and `sinkhornHalfCol`. -/
theorem finomHalfCol_eq_sinkhornHalfCol {N M : ℕ} [NeZero N] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : StrictMono x) (hy : Monotone y) (ε : ℝ) (v : Fin M → ℝ) (φ : Fin N → ℝ) :
    finomHalfCol x y ε v φ = sinkhornHalfCol x y ε v φ := by
  ext j; rw [finomHalfCol_apply, sinkhornHalfCol_apply, fastMulVec1D_transpose_eq_mulVec hx hy]

/-- Exact algebraic equivalence of the 1D FINOM row half-step and `sinkhornHalfRow`. -/
theorem finomHalfRow_eq_sinkhornHalfRow {N M : ℕ} [NeZero M] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : Monotone x) (hy : StrictMono y) (ε : ℝ) (u : Fin N → ℝ) (ψ : Fin M → ℝ) :
    finomHalfRow x y ε u ψ = sinkhornHalfRow x y ε u ψ := by
  ext i; rw [finomHalfRow_apply, sinkhornHalfRow_apply, fastMulVec1D_eq_mulVec hx hy]

/-- Exact algebraic equivalence of one full 1D FINOM step and `Matrix.sinkhornStep`. -/
theorem finomStep1D_eq_sinkhornStep {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ}
    {y : Fin M → ℝ} (hx : StrictMono x) (hy : StrictMono y) (ε : ℝ) (u : Fin N → ℝ)
    (v : Fin M → ℝ) (φ : Fin N → ℝ) :
    finomStep1D x y ε u v φ = (kernel1D x y ε).sinkhornStep u v φ := by
  rw [finomStep1D, finomHalfCol_eq_sinkhornHalfCol hx hy.monotone,
    finomHalfRow_eq_sinkhornHalfRow hx.monotone hy, sinkhornHalfCol_def, sinkhornHalfRow_def,
    Matrix.sinkhornStep_def]

/-- Exact algebraic equivalence of `finomPairStep1D` and `sinkhornPairStep1D`. -/
theorem finomPairStep1D_eq_sinkhornPairStep1D {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ}
    {y : Fin M → ℝ} (hx : StrictMono x) (hy : StrictMono y) (ε : ℝ) (u : Fin N → ℝ)
    (v : Fin M → ℝ) (φ : Fin N → ℝ) :
    finomPairStep1D x y ε u v φ = sinkhornPairStep1D x y ε u v φ := by
  rw [finomPairStep1D_def, sinkhornPairStep1D_def, finomStep1D_eq_sinkhornStep hx hy,
    finomHalfCol_eq_sinkhornHalfCol hx hy.monotone, sinkhornHalfCol_def]

/-- Exact algebraic equivalence of `l` iterates of `finomStep1D` and `Matrix.sinkhornStep`. -/
theorem finomIterate1D_eq_sinkhornStep_iterate {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ}
    {y : Fin M → ℝ} (hx : StrictMono x) (hy : StrictMono y) (ε : ℝ) (u : Fin N → ℝ)
    (v : Fin M → ℝ) (φ₀ : Fin N → ℝ) (l : ℕ) :
    (finomStep1D x y ε u v)^[l] φ₀ = ((kernel1D x y ε).sinkhornStep u v)^[l] φ₀ :=
  Nat.rec rfl (fun l ih ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      finomStep1D_eq_sinkhornStep hx hy]) l

/-- Exact equivalence between `finomPlan1D` and `(kernel1D x y ε).sinkhornPlan`. -/
theorem finomPlan1D_eq_sinkhornPlan {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ}
    {y : Fin M → ℝ} (hx : StrictMono x) (hy : StrictMono y) (ε : ℝ) (u : Fin N → ℝ)
    (v : Fin M → ℝ) (φ : Fin N → ℝ) :
    finomPlan1D x y ε u v φ = (kernel1D x y ε).sinkhornPlan u v φ := by
  ext i j; rw [finomPlan1D_apply, Matrix.sinkhornPlan_apply, finomStep1D_eq_sinkhornStep hx hy,
    finomHalfCol_eq_sinkhornHalfCol hx hy.monotone, sinkhornHalfCol_def]

/-- Exact equivalence of the unbounded state sequences `finomState1D` and `sinkhornState1D`. -/
theorem finomState1D_eq_sinkhornState1D {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ}
    {y : Fin M → ℝ} (hx : StrictMono x) (hy : StrictMono y) (ε : ℝ) (u : Fin N → ℝ)
    (v : Fin M → ℝ) (φ₀ : Fin N → ℝ) (ψ₀ : Fin M → ℝ) (l : ℕ) :
    finomState1D x y ε u v φ₀ ψ₀ l = sinkhornState1D x y ε u v φ₀ ψ₀ l :=
  Nat.rec rfl (fun l ih ↦ by
    rw [finomState1D_succ, sinkhornState1D_succ, ih,
      finomPairStep1D_eq_sinkhornPairStep1D hx hy]) l

/-- Exact equivalence between the fast residual `finomMarginalErr1D` and `marginalErr1D`. -/
theorem finomMarginalErr1D_eq {N M : ℕ} [NeZero N] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : StrictMono x) (hy : Monotone y) (ε : ℝ) (v : Fin M → ℝ) (φ : Fin N → ℝ)
    (ψ : Fin M → ℝ) : finomMarginalErr1D x y ε v φ ψ = marginalErr1D x y ε v φ ψ := by
  simp only [finomMarginalErr1D_def, marginalErr1D_def, fastMulVec1D_transpose_eq_mulVec hx hy]

/-- Exact equivalence of the bounded `while`-loops `finomLoop1D` and `sinkhornLoop1D`. -/
theorem finomLoop1D_eq_sinkhornLoop {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ}
    {y : Fin M → ℝ} (hx : StrictMono x) (hy : StrictMono y) (ε : ℝ) (u : Fin N → ℝ)
    (v : Fin M → ℝ) (tol : ℝ) (itr_max : ℕ) (state : (Fin N → ℝ) × (Fin M → ℝ)) :
    finomLoop1D x y ε u v tol itr_max state = sinkhornLoop1D x y ε u v tol itr_max state := by
  induction itr_max generalizing state with
  | zero => rfl
  | succ rem ih =>
      rw [finomLoop1D_succ, sinkhornLoop1D_succ, finomMarginalErr1D_eq hx hy.monotone,
        finomPairStep1D_eq_sinkhornPairStep1D hx hy]
      split_ifs with hcond
      · exact ih _
      · rfl

/-- Exact equivalence of the transport plans produced by `finomAlg1D` and `sinkhornAlg1D`. -/
theorem finomAlg1D_eq_sinkhornAlg1D {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ}
    {y : Fin M → ℝ} (hx : StrictMono x) (hy : StrictMono y) (ε : ℝ) (u : Fin N → ℝ)
    (v : Fin M → ℝ) (itr_max : ℕ) (tol : ℝ) (φ₀ : Fin N → ℝ) (ψ₀ : Fin M → ℝ) :
    finomAlg1D x y ε u v itr_max tol φ₀ ψ₀ = sinkhornAlg1D x y ε u v itr_max tol φ₀ ψ₀ := by
  rw [finomAlg1D_def, sinkhornAlg1D_def, finomLoop1D_eq_sinkhornLoop hx hy]

end FinomVsSinkhorn

/-! ### Convergence, Exponential Residual Rate, Termination, and Log-Domain Link -/

section Convergence

/-- Every 1D FINOM plan `finomPlan1D x y ε u v φ` from a strictly positive `φ` has exact row sums
equal to `u`. -/
theorem finomPlan1D_row_sum {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (ε : ℝ) (u : Fin N → ℝ) {v : Fin M → ℝ}
    (hv : ∀ j, 0 < v j) {φ : Fin N → ℝ} (hφ : ∀ i, 0 < φ i) (i : Fin N) :
    ∑ j : Fin M, finomPlan1D x y ε u v φ i j = u i := by
  rw [finomPlan1D_eq_sinkhornPlan hx hy]
  exact Matrix.sum_sinkhornPlan_apply (kernel1D_pos x y ε) u hv hφ i

/-- **Convergence of 1D FINOM**: for `0 < ε`, strictly increasing meshes `x, y`, strictly positive
marginals `u, v`, and a strictly positive initial scaling vector `φ₀`, the sequence of 1D FINOM
plans converges entrywise to any minimizer `P` of `entropicObj1D x y ε` on
`Matrix.transportPolytope u v`. -/
theorem finomPlan1D_tendsto {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) {ε : ℝ} (hε : 0 < ε) {u : Fin N → ℝ}
    {v : Fin M → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) {φ₀ : Fin N → ℝ}
    (hφ₀ : ∀ i, 0 < φ₀ i) {P : Matrix (Fin N) (Fin M) ℝ}
    (hPmem : P ∈ Matrix.transportPolytope u v)
    (hPmin : IsMinOn (entropicObj1D x y ε) (Matrix.transportPolytope u v) P) :
    Tendsto (fun n ↦ finomPlan1D x y ε u v ((finomStep1D x y ε u v)^[n] φ₀)) atTop (𝓝 P) := by
  obtain ⟨φ, ψ, hφ, hψ, _, hdiag⟩ :=
    entropicObj1D_min_eq_diagonalScaling x y hε hu hv hPmem hPmin
  have hPm := (Matrix.mem_transportPolytope.mp hPmem).2
  have hfun : (fun n ↦ finomPlan1D x y ε u v ((finomStep1D x y ε u v)^[n] φ₀)) =
      fun n ↦ (kernel1D x y ε).sinkhornPlan u v
        (((kernel1D x y ε).sinkhornStep u v)^[n] φ₀) := by
    funext n
    rw [finomIterate1D_eq_sinkhornStep_iterate hx hy, finomPlan1D_eq_sinkhornPlan hx hy]
  rw [hfun]
  exact Matrix.tendsto_sinkhornPlan_iterate (kernel1D_pos x y ε) hu hdiag hPm hψ hφ₀

/-- Convergence of the scaling plans formed from `finomState1D` to the unique entropic minimizer. -/
theorem finomState1D_plan_tendsto {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) {ε : ℝ} (hε : 0 < ε) {u : Fin N → ℝ}
    {v : Fin M → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) {φ₀ : Fin N → ℝ}
    (hφ₀ : ∀ i, 0 < φ₀ i) (ψ₀ : Fin M → ℝ) {P : Matrix (Fin N) (Fin M) ℝ}
    (hPmem : P ∈ Matrix.transportPolytope u v)
    (hPmin : IsMinOn (entropicObj1D x y ε) (Matrix.transportPolytope u v) P) :
    Tendsto (fun l ↦ let s := finomState1D x y ε u v φ₀ ψ₀ l
      Matrix.diagonal s.1 * kernel1D x y ε * Matrix.diagonal s.2) atTop (𝓝 P) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  exact (finomPlan1D_tendsto hx hy hε hu hv hφ₀ hPmem hPmin).congr fun n ↦
    (finomState1D_plan_succ x y ε u v φ₀ ψ₀ n).symm

/-- Convergence of 1D FINOM from the default uniform initialization `finomInit1D N`. -/
theorem finomPlan1D_tendsto_default {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ}
    {y : Fin M → ℝ} (hx : StrictMono x) (hy : StrictMono y) {ε : ℝ} (hε : 0 < ε)
    {u : Fin N → ℝ} {v : Fin M → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    {P : Matrix (Fin N) (Fin M) ℝ} (hPmem : P ∈ Matrix.transportPolytope u v)
    (hPmin : IsMinOn (entropicObj1D x y ε) (Matrix.transportPolytope u v) P) :
    Tendsto (fun n ↦ finomPlan1D x y ε u v ((finomStep1D x y ε u v)^[n] (finomInit1D N)))
      atTop (𝓝 P) := finomPlan1D_tendsto hx hy hε hu hv finomInit1D_pos hPmem hPmin

/-- **Franklin--Lorenz exponential residual decay for 1D FINOM**: after `n + 1` steps from a
strictly positive initial `φ₀`, the `ℓ¹` column marginal residual is bounded by
`(exp (tanh (Δ(K) / 4) ^ (2 * n) * Δ(K)) - 1) * ∑ j, v j`. -/
theorem finomMarginalErr1D_le {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ} {y : Fin M → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (ε : ℝ) {u : Fin N → ℝ} {v : Fin M → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hmass : ∑ i, u i = ∑ j, v j)
    {φ₀ : Fin N → ℝ} (hφ₀ : ∀ i, 0 < φ₀ i) (ψ₀ : Fin M → ℝ) (n : ℕ) :
    let s := finomState1D x y ε u v φ₀ ψ₀ (n + 1)
    finomMarginalErr1D x y ε v s.1 s.2 ≤
      (Real.exp (Real.tanh ((kernel1D x y ε).projectiveDiameter / 4) ^ (2 * n) *
        (kernel1D x y ε).projectiveDiameter) - 1) * ∑ j, v j := by
  intro s
  obtain ⟨φ, ψ, hφ, hψ, hrow, hcol⟩ :=
    Matrix.exists_sinkhorn_scaling (kernel1D_pos x y ε) hu hv hmass
  let P : Matrix (Fin N) (Fin M) ℝ := Matrix.diagonal φ * kernel1D x y ε * Matrix.diagonal ψ
  have hdiag := isDiagonalScaling_diagonal_mul x y ε φ ψ
  have hPm : Matrix.HasMarginals P u v := hdiag.hasMarginals u v
    (fun i ↦ by simpa [mul_assoc] using hrow i) (fun j ↦ by simpa [mul_assoc] using hcol j)
  have hbound := Matrix.sum_abs_sum_sinkhornPlan_iterate_apply_sub_le (kernel1D_pos x y ε) hu
    hdiag hPm hψ hφ₀ n
  have herr : finomMarginalErr1D x y ε v s.1 s.2 = ∑ j : Fin M, |∑ i : Fin N,
      (kernel1D x y ε).sinkhornPlan u v (((kernel1D x y ε).sinkhornStep u v)^[n] φ₀) i j -
        v j| := by
    rw [finomMarginalErr1D_eq hx hy.monotone, marginalErr1D_eq_sum_abs_colSum_sub]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hplan : Matrix.diagonal s.1 * kernel1D x y ε * Matrix.diagonal s.2 =
        (kernel1D x y ε).sinkhornPlan u v (((kernel1D x y ε).sinkhornStep u v)^[n] φ₀) := by
      dsimp only [s]; rw [finomState1D_plan_succ, finomIterate1D_eq_sinkhornStep_iterate hx hy,
        finomPlan1D_eq_sinkhornPlan hx hy]
    rw [hplan]
  rw [herr]; exact hbound

/-- The `ℓ¹` column marginal residual of `finomState1D` converges to `0` as `n → ∞`. -/
theorem finomMarginalErr1D_tendsto_zero {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ}
    {y : Fin M → ℝ} (hx : StrictMono x) (hy : StrictMono y) (ε : ℝ) {u : Fin N → ℝ}
    {v : Fin M → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hmass : ∑ i, u i = ∑ j, v j)
    {φ₀ : Fin N → ℝ} (hφ₀ : ∀ i, 0 < φ₀ i) (ψ₀ : Fin M → ℝ) :
    Tendsto (fun n ↦ let s := finomState1D x y ε u v φ₀ ψ₀ (n + 1)
      finomMarginalErr1D x y ε v s.1 s.2) atTop (𝓝 0) := by
  have ht0 := Matrix.tanh_projectiveDiameter_div_four_nonneg (kernel1D x y ε)
  have hpow : Tendsto (fun n : ℕ ↦
      Real.tanh ((kernel1D x y ε).projectiveDiameter / 4) ^ (2 * n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
      (pow_lt_one₀ ht0 (Real.tanh_lt_one _) two_ne_zero)).congr fun n ↦ by ring
  have hmul : Tendsto (fun n : ℕ ↦
      Real.tanh ((kernel1D x y ε).projectiveDiameter / 4) ^ (2 * n) *
        (kernel1D x y ε).projectiveDiameter) atTop (𝓝 0) := by
    simpa only [zero_mul] using hpow.mul_const (kernel1D x y ε).projectiveDiameter
  have hrhs : Tendsto (fun n ↦
      (Real.exp (Real.tanh ((kernel1D x y ε).projectiveDiameter / 4) ^ (2 * n) *
        (kernel1D x y ε).projectiveDiameter) - 1) * ∑ j, v j) atTop (𝓝 0) := by
    simpa [sub_self, zero_mul] using
      (((Real.continuous_exp.tendsto' 0 1 Real.exp_zero).comp hmul).sub_const (1 : ℝ)).mul_const
        (∑ j, v j)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun n ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
    (fun n ↦ finomMarginalErr1D_le hx hy ε hu hv hmass hφ₀ ψ₀ n)

/-- For every `tol > 0`, there exists a step index `n` where the `ℓ¹` column marginal residual of
`finomState1D` falls strictly below `tol`. -/
theorem exists_finomMarginalErr1D_lt {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ}
    {y : Fin M → ℝ} (hx : StrictMono x) (hy : StrictMono y) (ε : ℝ) {u : Fin N → ℝ}
    {v : Fin M → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hmass : ∑ i, u i = ∑ j, v j)
    {φ₀ : Fin N → ℝ} (hφ₀ : ∀ i, 0 < φ₀ i) (ψ₀ : Fin M → ℝ) {tol : ℝ} (htol : 0 < tol) :
    ∃ n : ℕ, let s := finomState1D x y ε u v φ₀ ψ₀ (n + 1)
      finomMarginalErr1D x y ε v s.1 s.2 < tol :=
  ((finomMarginalErr1D_tendsto_zero hx hy ε hu hv hmass hφ₀ ψ₀).eventually
    (gt_mem_nhds htol)).exists

private theorem finomState1D_shift_succ {N M : ℕ} [NeZero N] [NeZero M]
    (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ)
    (φ₀ : Fin N → ℝ) (ψ₀ : Fin M → ℝ) (k : ℕ) :
    finomState1D x y ε u v (finomPairStep1D x y ε u v φ₀).1
      (finomPairStep1D x y ε u v φ₀).2 k = finomState1D x y ε u v φ₀ ψ₀ (k + 1) :=
  Nat.rec rfl (fun k ih ↦ by rw [finomState1D_succ, finomState1D_succ, ih]) k

private theorem finomLoop1D_not_cond_of_exists_le {N M : ℕ} [NeZero N] [NeZero M]
    (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (tol : ℝ) :
    ∀ (itr_max : ℕ) (φ₀ : Fin N → ℝ) (ψ₀ : Fin M → ℝ) (L : ℕ), L ≤ itr_max →
      (let s := finomState1D x y ε u v φ₀ ψ₀ L; finomMarginalErr1D x y ε v s.1 s.2 ≤ tol) →
      let res := finomLoop1D x y ε u v tol itr_max (φ₀, ψ₀)
      finomMarginalErr1D x y ε v res.1 res.2 ≤ tol
  | 0, _, _, L, hL, hLe => by obtain rfl : L = 0 := Nat.le_zero.mp hL; exact hLe
  | rem + 1, φ₀, ψ₀, L, hL, hLe => by
      rw [finomLoop1D_succ]; split_ifs with hcond
      · rcases L with _ | L'
        · exact absurd hLe (not_le.mpr hcond)
        · refine finomLoop1D_not_cond_of_exists_le x y ε u v tol rem
            (finomPairStep1D x y ε u v φ₀).1 (finomPairStep1D x y ε u v φ₀).2 L'
            (Nat.succ_le_succ_iff.mp hL) ?_
          dsimp only; rw [finomState1D_shift_succ]; exact hLe
      · exact not_lt.mp hcond

/-- **Finite-step termination of 1D FINOM**: for every `tol > 0`, there exists an iteration budget
`L` such that for all `itr_max ≥ L`, the output `(φ, ψ)` of `finomLoop1D` satisfies
`finomMarginalErr1D x y ε v φ ψ ≤ tol` (and equivalently `marginalErr1D x y ε v φ ψ ≤ tol`). -/
theorem finomLoop1D_terminates_within_tol {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ}
    {y : Fin M → ℝ} (hx : StrictMono x) (hy : StrictMono y) (ε : ℝ) {u : Fin N → ℝ}
    {v : Fin M → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hmass : ∑ i, u i = ∑ j, v j)
    {φ₀ : Fin N → ℝ} (hφ₀ : ∀ i, 0 < φ₀ i) (ψ₀ : Fin M → ℝ) {tol : ℝ} (htol : 0 < tol) :
    ∃ L : ℕ, ∀ itr_max : ℕ, L ≤ itr_max →
      let res := finomLoop1D x y ε u v tol itr_max (φ₀, ψ₀)
      finomMarginalErr1D x y ε v res.1 res.2 ≤ tol ∧
        marginalErr1D x y ε v res.1 res.2 ≤ tol := by
  obtain ⟨n, hn⟩ := exists_finomMarginalErr1D_lt hx hy ε hu hv hmass hφ₀ ψ₀ htol
  refine ⟨n + 1, fun itr_max hitr ↦ ?_⟩
  have hn' : (let s := finomState1D x y ε u v φ₀ ψ₀ (n + 1);
      finomMarginalErr1D x y ε v s.1 s.2 ≤ tol) := hn.le
  have hle := finomLoop1D_not_cond_of_exists_le x y ε u v tol itr_max φ₀ ψ₀ (n + 1) hitr hn'
  exact ⟨hle, by rwa [← finomMarginalErr1D_eq hx hy.monotone]⟩

private theorem finomLoop1D_row_sum_inv {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ}
    {y : Fin M → ℝ} (hx : StrictMono x) (hy : StrictMono y) (ε : ℝ) {u : Fin N → ℝ}
    {v : Fin M → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (tol : ℝ) :
    ∀ (rem : ℕ) (φ : Fin N → ℝ) (ψ : Fin M → ℝ), (∀ i, 0 < φ i) →
      ((∀ i, ∑ j : Fin M, (Matrix.diagonal φ * kernel1D x y ε * Matrix.diagonal ψ) i j = u i) ∨
        (1 ≤ rem ∧ tol < finomMarginalErr1D x y ε v φ ψ)) →
      let res := finomLoop1D x y ε u v tol rem (φ, ψ)
      ∀ i, ∑ j : Fin M, (Matrix.diagonal res.1 * kernel1D x y ε * Matrix.diagonal res.2) i j = u i
  | 0, _, _, _, hinv => hinv.elim id fun h ↦ absurd h.1 (by omega)
  | rem + 1, φ, ψ, hφ, hinv => by
      rw [finomLoop1D_succ]; split_ifs with hcond
      · let s := finomPairStep1D x y ε u v φ
        have hs1 : ∀ i, 0 < s.1 i := fun i ↦ by
          dsimp only [s]; rw [finomPairStep1D_def, finomStep1D_eq_sinkhornStep hx hy]
          exact Matrix.sinkhornStep_pos (kernel1D_pos x y ε) hu hv hφ i
        have hrow : ∀ i, ∑ j : Fin M,
            (Matrix.diagonal s.1 * kernel1D x y ε * Matrix.diagonal s.2) i j = u i := fun i ↦ by
          dsimp only [s]; rw [finomPairStep1D_def, ← finomPlan1D_def]
          exact finomPlan1D_row_sum hx hy ε u hv hφ i
        exact finomLoop1D_row_sum_inv hx hy ε hu hv tol rem s.1 s.2 hs1 (Or.inl hrow)
      · exact hinv.elim id fun h ↦ absurd h.2 hcond

/-- Whenever `tol < finomMarginalErr1D x y ε v φ₀ ψ₀` and `1 ≤ itr_max`, the transport plan
returned by `finomAlg1D` executes at least one iteration and therefore satisfies exact row sums
equal to `u`. -/
theorem finomAlg1D_row_sum_of_lt_err_init {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ}
    {y : Fin M → ℝ} (hx : StrictMono x) (hy : StrictMono y) (ε : ℝ) {u : Fin N → ℝ}
    {v : Fin M → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) {itr_max : ℕ}
    (hitr : 1 ≤ itr_max) {tol : ℝ} {φ₀ : Fin N → ℝ} (hφ₀ : ∀ i, 0 < φ₀ i) (ψ₀ : Fin M → ℝ)
    (herr : tol < finomMarginalErr1D x y ε v φ₀ ψ₀) (i : Fin N) :
    ∑ j : Fin M, finomAlg1D x y ε u v itr_max tol φ₀ ψ₀ i j = u i := by
  rw [finomAlg1D_def]
  exact finomLoop1D_row_sum_inv hx hy ε hu hv tol itr_max φ₀ ψ₀ hφ₀ (Or.inr ⟨hitr, herr⟩) i

/-! ### Log-Domain Connection -/

/-- Log-domain 1D kernel matrix `L i j = -|x i - y j| / ε`. -/
noncomputable def logKernel1D {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) :
    Matrix (Fin N) (Fin M) ℝ := Matrix.of fun i j ↦ -costMatrix1D x y i j / ε

/-- Definitional formula for `logKernel1D`. -/
theorem logKernel1D_def {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) :
    logKernel1D x y ε = Matrix.of fun i j ↦ -costMatrix1D x y i j / ε := rfl

/-- Entrywise evaluation of `logKernel1D`. -/
@[simp] theorem logKernel1D_apply {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (i : Fin N) (j : Fin M) : logKernel1D x y ε i j = -costMatrix1D x y i j / ε := rfl

/-- Exponentiating `logKernel1D` entrywise recovers `kernel1D`. -/
@[simp] theorem logKernel1D_map_exp {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ) :
    (logKernel1D x y ε).map Real.exp = kernel1D x y ε := by
  ext i j; simp [kernel1D_apply, costMatrix1D_apply]

/-- Stabilized fast 1D FINOM column-scaling half-step against `stabilizedKernel1D`. -/
noncomputable def stabFinomHalfCol {N M : ℕ} [NeZero N] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) (v : Fin M → ℝ) (φ : Fin N → ℝ) : Fin M → ℝ :=
  fun j ↦ v j / stabFastMulVec1D y x ε b a φ j

/-- Stabilized fast 1D FINOM row-scaling half-step against `stabilizedKernel1D`. -/
noncomputable def stabFinomHalfRow {N M : ℕ} [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ) (ε : ℝ)
    (a : Fin N → ℝ) (b : Fin M → ℝ) (u : Fin N → ℝ) (ψ : Fin M → ℝ) : Fin N → ℝ :=
  fun i ↦ u i / stabFastMulVec1D x y ε a b ψ i

/-- One full stabilized fast 1D FINOM scaling update against `stabilizedKernel1D`. -/
noncomputable def stabFinomStep1D {N M : ℕ} [NeZero N] [NeZero M] (x : Fin N → ℝ) (y : Fin M → ℝ)
    (ε : ℝ) (a : Fin N → ℝ) (b : Fin M → ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (φ : Fin N → ℝ) :
    Fin N → ℝ := stabFinomHalfRow x y ε a b u (stabFinomHalfCol x y ε a b v φ)

/-- Exact equivalence of `stabFinomStep1D` and `(stabilizedKernel1D x y ε a b).sinkhornStep`. -/
theorem stabFinomStep1D_eq_sinkhornStep {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ}
    {y : Fin M → ℝ} (hx : StrictMono x) (hy : StrictMono y) (ε : ℝ) (a : Fin N → ℝ)
    (b : Fin M → ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ) (φ : Fin N → ℝ) :
    stabFinomStep1D x y ε a b u v φ = (stabilizedKernel1D x y ε a b).sinkhornStep u v φ := by
  have hcol : stabFinomHalfCol x y ε a b v φ =
      (stabilizedKernel1D x y ε a b)ᵀ.sinkhornUpdate v φ := by
    ext j; rw [stabFinomHalfCol, Matrix.sinkhornUpdate_apply,
      stabFastMulVec1D_transpose_eq_mulVec hx hy.monotone]
  rw [stabFinomStep1D, hcol]; ext i
  rw [stabFinomHalfRow, Matrix.sinkhornStep_def, Matrix.sinkhornUpdate_apply,
    stabFastMulVec1D_eq_mulVec hx.monotone hy]

/-- Exponentiating `Matrix.logSinkhornUpdate` of `logKernel1D` recovers `finomHalfRow`. -/
theorem exp_logSinkhornUpdate_eq_finomHalfRow {N M : ℕ} [NeZero M] {x : Fin N → ℝ}
    {y : Fin M → ℝ} (hx : Monotone x) (hy : StrictMono y) {u : Fin N → ℝ} (hu : ∀ i, 0 < u i)
    (ε : ℝ) (f : Fin M → ℝ) : Real.exp ∘ (logKernel1D x y ε).logSinkhornUpdate u f =
      finomHalfRow x y ε u (Real.exp ∘ f) := by
  rw [Matrix.exp_logSinkhornUpdate _ hu, logKernel1D_map_exp, ← sinkhornHalfRow_def,
    finomHalfRow_eq_sinkhornHalfRow hx hy]

/-- Exponentiating `Matrix.logSinkhornStep` of `logKernel1D` recovers `finomStep1D`. -/
theorem exp_logSinkhornStep_eq_finomStep1D {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ}
    {y : Fin M → ℝ} (hx : StrictMono x) (hy : StrictMono y) {u : Fin N → ℝ} {v : Fin M → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (ε : ℝ) (f : Fin N → ℝ) :
    Real.exp ∘ (logKernel1D x y ε).logSinkhornStep u v f =
      finomStep1D x y ε u v (Real.exp ∘ f) := by
  rw [Matrix.exp_logSinkhornStep _ hu hv, logKernel1D_map_exp, finomStep1D_eq_sinkhornStep hx hy]

/-- Exponentiating the `n`-th log-domain Sinkhorn plan of `logKernel1D` yields `finomPlan1D`. -/
theorem exp_logSinkhornPlan_eq_finomPlan1D {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ}
    {y : Fin M → ℝ} (hx : StrictMono x) (hy : StrictMono y) {u : Fin N → ℝ} {v : Fin M → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (ε : ℝ) (f₀ : Fin N → ℝ) (n : ℕ) :
    ((logKernel1D x y ε).logSinkhornPlan u v
        (((logKernel1D x y ε).logSinkhornStep u v)^[n] f₀)).map Real.exp =
      finomPlan1D x y ε u v ((finomStep1D x y ε u v)^[n] (Real.exp ∘ f₀)) := by
  rw [Matrix.exp_logSinkhornPlan _ hu hv, Matrix.exp_logSinkhornStep_iterate _ hu hv,
    logKernel1D_map_exp, finomIterate1D_eq_sinkhornStep_iterate hx hy,
    finomPlan1D_eq_sinkhornPlan hx hy]

/-- Convergence of the exponentiated log-domain plans of `logKernel1D` to the unique minimizer
of `entropicObj1D`. -/
theorem tendsto_exp_logSinkhornPlan_1D {N M : ℕ} [NeZero N] [NeZero M] {x : Fin N → ℝ}
    {y : Fin M → ℝ} (hx : StrictMono x) (hy : StrictMono y) {ε : ℝ} (hε : 0 < ε)
    {u : Fin N → ℝ} {v : Fin M → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (f₀ : Fin N → ℝ)
    {P : Matrix (Fin N) (Fin M) ℝ} (hPmem : P ∈ Matrix.transportPolytope u v)
    (hPmin : IsMinOn (entropicObj1D x y ε) (Matrix.transportPolytope u v) P) :
    Tendsto (fun n ↦ ((logKernel1D x y ε).logSinkhornPlan u v
        (((logKernel1D x y ε).logSinkhornStep u v)^[n] f₀)).map Real.exp) atTop (𝓝 P) :=
  (finomPlan1D_tendsto hx hy hε hu hv (fun i ↦ Real.exp_pos (f₀ i)) hPmem hPmin).congr fun n ↦
    (exp_logSinkhornPlan_eq_finomPlan1D hx hy hu hv ε f₀ n).symm

end Convergence

/-! ### Concrete 5 × 5 Benchmark Witness -/

section Example

/-- Uniform 5-point probability marginal `exU = (1/5, ..., 1/5)`. -/
noncomputable def exU : Fin 5 → ℝ := fun _ ↦ (1 : ℝ) / 5

/-- Non-uniform 5-point probability marginal `exV = (1/10, 2/10, 3/10, 2/10, 2/10)`. -/
noncomputable def exV : Fin 5 → ℝ := ![1 / 10, 2 / 10, 3 / 10, 2 / 10, 2 / 10]

/-- Strict positivity of `exU`. -/
theorem exU_pos (i : Fin 5) : 0 < exU i := by norm_num [exU]

/-- Strict positivity of `exV`. -/
theorem exV_pos (j : Fin 5) : 0 < exV j := by fin_cases j <;> simp [exV]

/-- Total mass of `exU` equals `1`. -/
theorem sum_exU_eq_one : ∑ i : Fin 5, exU i = 1 := by simp [exU]

/-- Total mass of `exV` equals `1`. -/
theorem sum_exV_eq_one : ∑ j : Fin 5, exV j = 1 := by
  simp only [exV, Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  norm_num

/-- `exU` and `exV` have equal total mass `1`. -/
theorem sum_exU_eq_sum_exV : ∑ i : Fin 5, exU i = ∑ j : Fin 5, exV j := by
  rw [sum_exU_eq_one, sum_exV_eq_one]

/-- Joint intended-domain non-vacuity witness on `(exX, exY)` at `ε = 1` with marginals
`(exU, exV)` and default initialization `finomInit1D 5`: all standing hypotheses hold jointly,
a unique optimal entropic transport plan `P` exists, 1D FINOM converges to `P`, `finomAlg1D`
agrees with `sinkhornAlg1D`, and `finomLoop1D` terminates within any tolerance `tol > 0`. -/
theorem ex_finom_witness :
    StrictMono exX ∧ StrictMono exY ∧ (0 < (1 : ℝ)) ∧ (∀ i, 0 < exU i) ∧
      (∀ j, 0 < exV j) ∧ ∑ i, exU i = 1 ∧ ∑ j, exV j = 1 ∧
      ∃ P : Matrix (Fin 5) (Fin 5) ℝ, P ∈ Matrix.transportPolytope exU exV ∧
        IsMinOn (entropicObj1D exX exY 1) (Matrix.transportPolytope exU exV) P ∧
        (∀ Q ∈ Matrix.transportPolytope exU exV,
          IsMinOn (entropicObj1D exX exY 1) (Matrix.transportPolytope exU exV) Q → Q = P) ∧
        Tendsto (fun n ↦ finomPlan1D exX exY 1 exU exV
          ((finomStep1D exX exY 1 exU exV)^[n] (finomInit1D 5))) atTop (𝓝 P) ∧
        (∀ (itr_max : ℕ) (tol : ℝ),
          finomAlg1D exX exY 1 exU exV itr_max tol (finomInit1D 5) (finomInit1D 5) =
            sinkhornAlg1D exX exY 1 exU exV itr_max tol (finomInit1D 5) (finomInit1D 5)) ∧
        (∀ tol : ℝ, 0 < tol → ∃ L : ℕ, ∀ itr_max : ℕ, L ≤ itr_max →
          let res := finomLoop1D exX exY 1 exU exV tol itr_max (finomInit1D 5, finomInit1D 5)
          finomMarginalErr1D exX exY 1 exV res.1 res.2 ≤ tol) := by
  obtain ⟨P, ⟨hPmem, hPmin⟩, hPuniq⟩ :=
    existsUnique_entropicObj1D_min exX exY one_pos exU_pos exV_pos sum_exU_eq_sum_exV
  refine ⟨exX_strictMono, exY_strictMono, one_pos, exU_pos, exV_pos, sum_exU_eq_one,
    sum_exV_eq_one, P, hPmem, hPmin, fun Q hQmem hQmin ↦ hPuniq Q ⟨hQmem, hQmin⟩,
    finomPlan1D_tendsto_default exX_strictMono exY_strictMono one_pos exU_pos exV_pos hPmem hPmin,
    fun itr_max tol ↦ finomAlg1D_eq_sinkhornAlg1D exX_strictMono exY_strictMono 1 exU exV
      itr_max tol (finomInit1D 5) (finomInit1D 5),
    fun tol htol ↦ ?_⟩
  obtain ⟨L, hL⟩ := finomLoop1D_terminates_within_tol exX_strictMono exY_strictMono 1
    exU_pos exV_pos sum_exU_eq_sum_exV finomInit1D_pos (finomInit1D 5) htol
  exact ⟨L, fun itr_max hitr ↦ (hL itr_max hitr).1⟩

end Example

end Papers.arxiv_2605_26659
