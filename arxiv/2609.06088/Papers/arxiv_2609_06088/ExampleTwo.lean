module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Nang Thieu, "Dynamical Systems and Nonconvex Quadratic Programs", arXiv:2609.06088
(2026-09-05), https://arxiv.org/abs/2609.06088. Original paper copyright (c) 2026 Nguyen Nang
Thieu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_06088.Preliminaries

/-!
# Algorithm 1 (`ContIQP`), Discrete DCA Comparison, and Example 2

Formalization of Section 4.2 (`\ref{ContIQP}`, `\ref{eg3.1}`, and the concluding remark comparing
discrete DCA and the continuous dynamical system) of Nguyen Nang Thieu's *Dynamical Systems and
Nonconvex Quadratic Programs* (`arXiv:2609.06088`, 2026-09-05).

## Main declarations

* `Papers.arxiv_2609_06088.dcaStep`, `Papers.arxiv_2609_06088.dcaIter`: discrete DCA map
  $T_{\mathrm{DCA}}(x) = P_C(x - \rho^{-1}(Q x + q))$ (`\eqref{Iteration_A}`) and its iterates.
* `Papers.arxiv_2609_06088.contIQPStep`: single step of Algorithm 1 (`\ref{ContIQP}`).
* `Papers.arxiv_2609_06088.iqpFlowField_eq_zero_iff_mem_iqpKKTSet`,
  `Papers.arxiv_2609_06088.dcaStep_eq_self_iff_mem_iqpKKTSet`: coincidence of continuous-flow
  equilibria, discrete DCA fixed points, and KKT points $C_*$.
* `Papers.arxiv_2609_06088.ex2Q`, `Papers.arxiv_2609_06088.ex2q`,
  `Papers.arxiv_2609_06088.ex2A`, `Papers.arxiv_2609_06088.ex2b`: problem data for Example 2
  (`\ref{eg3.1}`).
* `Papers.arxiv_2609_06088.ex2KKTSet_eq`, `Papers.arxiv_2609_06088.ex2_global_minimizers`:
  exact 4-point KKT set $C_* = \{(\tfrac{2}{3}, 2), (2, 2), (2, -2), (-2, 2)\}$ and global
  minimizers $(-2, 2)$ and $(2, -2)$ with minimum value $-16$.
* `Papers.arxiv_2609_06088.ex2_dca_iter_trajectory`: from $x^0 = (-1, -\tfrac{3}{2})$ with
  $\rho = 1$, discrete DCA reaches and remains at the non-global KKT point $(2, 2)$ from step
  $k = 2$ onward.

## Source correspondence

* `Thieu_p3_260828_arxiv.tex` (`arXiv:2609.06088`, 2026-09-05),
  Section 4.2, Algorithm `\ref{ContIQP}`, Example `\ref{eg3.1}`, and the remark on lines
  909--922.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2609_06088

section AlgorithmAndEquilibria

variable {m n : ℕ}

/-- Single discrete DCA iteration map $x \mapsto P_C(x - \rho^{-1}(Q x + q))$ from
`\eqref{Iteration_A}`. -/
noncomputable def dcaStep (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  iqpProj A b hC (x - ρ⁻¹ • (Q.toEuclideanLin x + q))

lemma dcaStep_def (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    dcaStep Q q A b hC ρ x = iqpProj A b hC (x - ρ⁻¹ • (Q.toEuclideanLin x + q)) := rfl

/-- Iterated discrete DCA sequence $x^{k+1} = P_C(x^k - \rho^{-1}(Q x^k + q))$ starting at `x₀`. -/
noncomputable def dcaIter (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => dcaStep Q q A b hC ρ (dcaIter Q q A b hC ρ x₀ k)

@[simp] lemma dcaIter_zero (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    dcaIter Q q A b hC ρ x₀ 0 = x₀ := rfl

@[simp] lemma dcaIter_succ (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    dcaIter Q q A b hC ρ x₀ (k + 1) = dcaStep Q q A b hC ρ (dcaIter Q q A b hC ρ x₀ k) := rfl

/-- Single step of Algorithm 1 (`ContIQP`, `\ref{ContIQP}`): if $\|\dot{x}(t)\| \ge \mathrm{Tol}$,
integrate the autonomous ODE `\eqref{dynamic_sys_A}` over $[t, t + \Delta t]$ starting from $x$
(which equals `iqpTrajectory ... x Δt` by time-translation invariance); otherwise terminate at $x$.
-/
noncomputable def contIQPStep (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (η ρ Δt tol : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if tol ≤ ‖iqpFlowField Q q A b hC η ρ x‖ then
    iqpTrajectory Q q A b hC η ρ x Δt
  else
    x

/-- Fixed points of the discrete DCA map (`dcaStep Q q A b hC ρ x = x`) coincide with KKT points
$C_*$ whenever $\rho > 0$. -/
theorem dcaStep_eq_self_iff_mem_iqpKKTSet {Q : Matrix (Fin n) (Fin n) ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {hC : (iqpFeasible A b).Nonempty} {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} :
    dcaStep Q q A b hC ρ x = x ↔ x ∈ iqpKKTSet Q q A b := by
  rw [dcaStep_def, eq_comm, eq_iqpProj_iff, mem_iqpKKTSet_iff_isVariationalInequalitySol,
    GameTheory.isVariationalInequalitySol_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  have hvec : (x - ρ⁻¹ • (Q.toEuclideanLin x + q)) - x =
      -(ρ⁻¹ • (Q.toEuclideanLin x + q)) := by abel
  rw [hvec, inner_neg_left, real_inner_smul_left, neg_nonpos]
  exact ⟨fun h ↦ nonneg_of_mul_nonneg_right h (inv_pos.mpr hρ),
    fun h ↦ mul_nonneg (inv_nonneg.mpr hρ.le) h⟩

/-- Equilibria of the continuous projected dynamical system (`iqpFlowField Q q A b hC η ρ x = 0`)
coincide with KKT points $C_*$ whenever $\eta \neq 0$ and $\rho > 0$. -/
theorem iqpFlowField_eq_zero_iff_mem_iqpKKTSet {Q : Matrix (Fin n) (Fin n) ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {hC : (iqpFeasible A b).Nonempty} {η ρ : ℝ} (hη : η ≠ 0) (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} :
    iqpFlowField Q q A b hC η ρ x = 0 ↔ x ∈ iqpKKTSet Q q A b := by
  rw [iqpFlowField_def, smul_eq_zero, inv_eq_zero, or_iff_right hη, sub_eq_zero,
    ← dcaStep_def, dcaStep_eq_self_iff_mem_iqpKKTSet hρ]

end AlgorithmAndEquilibria

section ExampleTwoData

/-- Symmetric indefinite Hessian $Q = \begin{bmatrix} -3 & 2 \\ 2 & -1 \end{bmatrix}$ for
Example 2 (`\ref{eg3.1}`). -/
def ex2Q : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -3
    else if i = 1 ∧ j = 1 then -1
    else 2

/-- Linear vector $q = (-2, -2)^\top$ for Example 2 (`\ref{eg3.1}`). -/
def ex2q : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-2, -2]

/-- Constraint matrix $A$ encoding $-2 \le x_1 \le 2$ and $-2 \le x_2 \le 2$ for Example 2
(`\ref{eg3.1}`). -/
def ex2A : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 0 then -1
    else if i = 2 ∧ j = 1 then 1
    else if i = 3 ∧ j = 1 then -1
    else 0

/-- Right-hand side vector $b = (-2, -2, -2, -2)^\top$ for Example 2 (`\ref{eg3.1}`). -/
def ex2b : Fin 4 → ℝ := fun _ ↦ -2

lemma ex2Q_isSymm : ex2Q.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex2Q]

/-- `ex2Q` is indefinite (neither positive semidefinite nor negative semidefinite). -/
theorem not_ex2Q_posSemidef : ¬ ex2Q.PosSemidef ∧ ¬ (-ex2Q).PosSemidef := by
  refine ⟨fun hpsd ↦ ?_, fun hnsd ↦ ?_⟩
  · have hnn := hpsd.dotProduct_mulVec_nonneg ![1, 0]
    simp [ex2Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hnn
    norm_num at hnn
  · have hnn := hnsd.dotProduct_mulVec_nonneg ![1, 2]
    simp [ex2Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hnn
    norm_num at hnn

lemma ex2Feasible_nonempty : (iqpFeasible ex2A ex2b).Nonempty :=
  ⟨0, fun i ↦ by fin_cases i <;> simp [ex2A, ex2b]⟩

/-- The feasible set of Example 2 is the square $[-2, 2] \times [-2, 2]$. -/
lemma mem_ex2Feasible_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ iqpFeasible ex2A ex2b ↔ -2 ≤ x 0 ∧ x 0 ≤ 2 ∧ -2 ≤ x 1 ∧ x 1 ≤ 2 := by
  rw [mem_iqpFeasible_iff]
  have hr0 : (ex2A *ᵥ x.ofLp) 0 = x 0 := by
    simp [ex2A, Matrix.mulVec, dotProduct]
  have hr1 : (ex2A *ᵥ x.ofLp) 1 = -x 0 := by
    simp [ex2A, Matrix.mulVec, dotProduct]
  have hr2 : (ex2A *ᵥ x.ofLp) 2 = x 1 := by
    simp [ex2A, Matrix.mulVec, dotProduct]
  have hr3 : (ex2A *ᵥ x.ofLp) 3 = -x 1 := by
    simp [ex2A, Matrix.mulVec, dotProduct]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [ex2b, hr0, hr1, hr2, hr3] at h0 h1 h2 h3
    exact ⟨h0, by linarith, h2, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i
    · change (ex2A *ᵥ x.ofLp) 0 ≥ ex2b 0; rw [hr0]; simp [ex2b]; linarith
    · change (ex2A *ᵥ x.ofLp) 1 ≥ ex2b 1; rw [hr1]; simp [ex2b]; linarith
    · change (ex2A *ᵥ x.ofLp) 2 ≥ ex2b 2; rw [hr2]; simp [ex2b]; linarith
    · change (ex2A *ᵥ x.ofLp) 3 ≥ ex2b 3; rw [hr3]; simp [ex2b]; linarith

/-- Explicit quadratic objective $f(x_1, x_2) = -\frac{3}{2}x_1^2 + 2x_1x_2 - \frac{1}{2}x_2^2 -
2x_1 - 2x_2$ for Example 2 (`\ref{eg3.1}`). -/
lemma ex2Obj_eq (x : EuclideanSpace ℝ (Fin 2)) :
    iqpObj ex2Q ex2q x =
      -(3 / 2 : ℝ) * (x 0) ^ 2 + 2 * x 0 * x 1 - (1 / 2 : ℝ) * (x 1) ^ 2 - 2 * x 0 - 2 * x 1 := by
  have hQ : ⟪x, ex2Q.toEuclideanLin x⟫_ℝ =
      -3 * (x 0) ^ 2 + 4 * x 0 * x 1 - (x 1) ^ 2 := by
    change ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) ex2Q x⟫_ℝ = _
    rw [Matrix.inner_toEuclideanCLM]
    simp [ex2Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  have hq : ⟪ex2q, x⟫_ℝ = -2 * x 0 - 2 * x 1 := by
    rw [PiLp.inner_apply]
    simp only [ex2q, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  rw [iqpObj_def, hQ, hq]
  ring

private lemma ex2_grad_coords (x : EuclideanSpace ℝ (Fin 2)) :
    (ex2Q.toEuclideanLin x + ex2q) 0 = -3 * x 0 + 2 * x 1 - 2 ∧
    (ex2Q.toEuclideanLin x + ex2q) 1 = 2 * x 0 - x 1 - 2 := by
  have h0 : (ex2Q.toEuclideanLin x) 0 = -3 * x 0 + 2 * x 1 := by
    change (ex2Q *ᵥ x.ofLp) 0 = _; simp [ex2Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (ex2Q.toEuclideanLin x) 1 = 2 * x 0 - x 1 := by
    change (ex2Q *ᵥ x.ofLp) 1 = _; simp [ex2Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  simp only [PiLp.add_apply, ex2q, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
  constructor <;> ring

private lemma ex2_inner_coords (g v : EuclideanSpace ℝ (Fin 2)) :
    ⟪g, v⟫_ℝ = g 0 * v 0 + g 1 * v 1 := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  ring

/-- Exact characterization of the four KKT points in Example 2 (`\ref{eg3.1}`):
$C_* = \{(\tfrac{2}{3}, 2), (2, 2), (2, -2), (-2, 2)\}$. -/
theorem ex2KKTSet_eq :
    iqpKKTSet ex2Q ex2q ex2A ex2b =
      {WithLp.toLp 2 ![2 / 3, 2], WithLp.toLp 2 ![2, 2],
        WithLp.toLp 2 ![2, -2], WithLp.toLp 2 ![-2, 2]} := by
  ext x
  rw [mem_iqpKKTSet_iff_isVariationalInequalitySol, GameTheory.isVariationalInequalitySol_iff,
    mem_ex2Feasible_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hg0 := (ex2_grad_coords x).1
  have hg1 := (ex2_grad_coords x).2
  constructor
  · rintro ⟨⟨hx0_lb, hx0_ub, hx1_lb, hx1_ub⟩, hvi⟩
    have hvi' : ∀ u₀ u₁ : ℝ, -2 ≤ u₀ → u₀ ≤ 2 → -2 ≤ u₁ → u₁ ≤ 2 →
        0 ≤ (-3 * x 0 + 2 * x 1 - 2) * (u₀ - x 0) + (2 * x 0 - x 1 - 2) * (u₁ - x 1) := by
      intro u₀ u₁ hu₀l hu₀u hu₁l hu₁u
      have hu : WithLp.toLp 2 ![u₀, u₁] ∈ iqpFeasible ex2A ex2b :=
        (mem_ex2Feasible_iff _).mpr ⟨hu₀l, hu₀u, hu₁l, hu₁u⟩
      have h := hvi _ hu
      rw [ex2_inner_coords, hg0, hg1] at h
      simpa using h
    have h_l0 := hvi' (-2) (x 1) (by norm_num) (by norm_num) hx1_lb hx1_ub
    have h_u0 := hvi' 2 (x 1) (by norm_num) (by norm_num) hx1_lb hx1_ub
    have h_l1 := hvi' (x 0) (-2) hx0_lb hx0_ub (by norm_num) (by norm_num)
    have h_u1 := hvi' (x 0) 2 hx0_lb hx0_ub (by norm_num) (by norm_num)
    simp only [sub_self, mul_zero, add_zero, zero_add] at h_l0 h_u0 h_l1 h_u1
    have hcase0 : x 0 = -2 ∨ x 0 = 2 ∨ -3 * x 0 + 2 * x 1 - 2 = 0 := by
      rcases lt_or_eq_of_le hx0_lb with hgt_l | heq_l
      · rcases lt_or_eq_of_le hx0_ub with hlt_u | heq_u
        · right; right
          have h1 : -3 * x 0 + 2 * x 1 - 2 ≤ 0 := by nlinarith
          have h2 : 0 ≤ -3 * x 0 + 2 * x 1 - 2 := by nlinarith
          linarith
        · right; left; exact heq_u
      · left; exact heq_l.symm
    have hcase1 : x 1 = -2 ∨ x 1 = 2 ∨ 2 * x 0 - x 1 - 2 = 0 := by
      rcases lt_or_eq_of_le hx1_lb with hgt_l | heq_l
      · rcases lt_or_eq_of_le hx1_ub with hlt_u | heq_u
        · right; right
          have h1 : 2 * x 0 - x 1 - 2 ≤ 0 := by nlinarith
          have h2 : 0 ≤ 2 * x 0 - x 1 - 2 := by nlinarith
          linarith
        · right; left; exact heq_u
      · left; exact heq_l.symm
    have hvec : ∀ a b : ℝ, x 0 = a → x 1 = b → x = WithLp.toLp 2 ![a, b] := by
      intro a b h0 h1; ext i; fin_cases i <;> simp [h0, h1]
    rcases hcase0 with hx0 | hx0 | hgrad0 <;> rcases hcase1 with hx1 | hx1 | hgrad1
    · exfalso; nlinarith
    · right; right; right; exact hvec (-2) 2 hx0 hx1
    · exfalso; nlinarith
    · right; right; left; exact hvec 2 (-2) hx0 hx1
    · right; left; exact hvec 2 2 hx0 hx1
    · right; left; exact hvec 2 2 hx0 (by linarith)
    · exfalso; nlinarith
    · left; exact hvec (2 / 3) 2 (by linarith) hx1
    · exfalso; nlinarith
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨by norm_num, fun u hu ↦ ?_⟩
      obtain ⟨_, _, _, hu1⟩ := (mem_ex2Feasible_iff u).mp hu
      rw [ex2_inner_coords, hg0, hg1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
      nlinarith
    · refine ⟨by norm_num, fun u hu ↦ ?_⟩
      obtain ⟨_, hu0, _, hu1⟩ := (mem_ex2Feasible_iff u).mp hu
      rw [ex2_inner_coords, hg0, hg1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
      nlinarith
    · refine ⟨by norm_num, fun u hu ↦ ?_⟩
      obtain ⟨_, hu0, hu1, _⟩ := (mem_ex2Feasible_iff u).mp hu
      rw [ex2_inner_coords, hg0, hg1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
      nlinarith
    · refine ⟨by norm_num, fun u hu ↦ ?_⟩
      obtain ⟨hu0, _, _, hu1⟩ := (mem_ex2Feasible_iff u).mp hu
      rw [ex2_inner_coords, hg0, hg1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
      nlinarith

/-- Global optimality in Example 2 (`\ref{eg3.1}`): $(-2, 2)$ and $(2, -2)$ achieve the global
minimum value $-16$ on $[-2, 2]^2$, whereas the other two KKT points $(2, 2)$ and
$(\tfrac{2}{3}, 2)$ have strictly larger objective values $-8$ and $-\tfrac{16}{3}$. -/
theorem ex2_global_minimizers :
    IsMinOn (iqpObj ex2Q ex2q) (iqpFeasible ex2A ex2b) (WithLp.toLp 2 ![-2, 2]) ∧
    IsMinOn (iqpObj ex2Q ex2q) (iqpFeasible ex2A ex2b) (WithLp.toLp 2 ![2, -2]) ∧
    iqpObj ex2Q ex2q (WithLp.toLp 2 ![-2, 2]) = -16 ∧
    iqpObj ex2Q ex2q (WithLp.toLp 2 ![2, -2]) = -16 ∧
    iqpObj ex2Q ex2q (WithLp.toLp 2 ![2, 2]) = -8 ∧
    iqpObj ex2Q ex2q (WithLp.toLp 2 ![2 / 3, 2]) = -16 / 3 := by
  have hval_m2_2 : iqpObj ex2Q ex2q (WithLp.toLp 2 ![-2, 2]) = -16 := by
    rw [ex2Obj_eq]; norm_num
  have hval_2_m2 : iqpObj ex2Q ex2q (WithLp.toLp 2 ![2, -2]) = -16 := by
    rw [ex2Obj_eq]; norm_num
  have hval_2_2 : iqpObj ex2Q ex2q (WithLp.toLp 2 ![2, 2]) = -8 := by
    rw [ex2Obj_eq]; norm_num
  have hval_23_2 : iqpObj ex2Q ex2q (WithLp.toLp 2 ![2 / 3, 2]) = -16 / 3 := by
    rw [ex2Obj_eq]
    change -(3 / 2 : ℝ) * (2 / 3 : ℝ) ^ 2 + 2 * (2 / 3 : ℝ) * 2 - (1 / 2 : ℝ) * 2 ^ 2 -
      2 * (2 / 3 : ℝ) - 2 * 2 = -16 / 3
    norm_num
  have hlb : ∀ y ∈ iqpFeasible ex2A ex2b, -16 ≤ iqpObj ex2Q ex2q y := by
    intro y hy
    obtain ⟨hy0l, hy0u, hy1l, hy1u⟩ := (mem_ex2Feasible_iff y).mp hy
    rw [ex2Obj_eq]
    have hid : -(3 / 2 : ℝ) * (y 0) ^ 2 + 2 * y 0 * y 1 - (1 / 2 : ℝ) * (y 1) ^ 2 -
        2 * y 0 - 2 * y 1 + 16 =
        (1 / 2 : ℝ) * (16 - (y 0 - y 1) ^ 2) + (3 / 2 : ℝ) * (4 - (y 0) ^ 2) +
          (1 / 2 : ℝ) * (4 - (y 1) ^ 2) + (1 / 2 : ℝ) * (y 0 + y 1) ^ 2 -
          2 * (y 0 + y 1) := by ring
    have h4_0 : 0 ≤ 4 - (y 0) ^ 2 := by nlinarith
    have h4_1 : 0 ≤ 4 - (y 1) ^ 2 := by nlinarith
    rcases le_or_gt (y 0 + y 1) 0 with hs_le | hs_gt
    · have h16 : 0 ≤ 16 - (y 0 - y 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (y 0 + y 1)]
    · have hdiff_le : (y 0 - y 1) ^ 2 ≤ (4 - (y 0 + y 1)) ^ 2 := by
        have h1 : -(4 - (y 0 + y 1)) ≤ y 0 - y 1 := by linarith
        have h2 : y 0 - y 1 ≤ 4 - (y 0 + y 1) := by linarith
        nlinarith
      have h16_ge : 4 * (y 0 + y 1) ≤ 16 - (y 0 - y 1) ^ 2 := by
        nlinarith [sq_nonneg (y 0 + y 1)]
      nlinarith [sq_nonneg (y 0 + y 1)]
  exact ⟨fun y hy ↦ by
      change iqpObj ex2Q ex2q _ ≤ iqpObj ex2Q ex2q y; rw [hval_m2_2]; exact hlb y hy,
    fun y hy ↦ by
      change iqpObj ex2Q ex2q _ ≤ iqpObj ex2Q ex2q y; rw [hval_2_m2]; exact hlb y hy,
    hval_m2_2, hval_2_m2, hval_2_2, hval_23_2⟩

/-- Closed-form box projection onto $[-2, 2]^2$ in Example 2. -/
theorem ex2Proj_eq (u : EuclideanSpace ℝ (Fin 2)) :
    iqpProj ex2A ex2b ex2Feasible_nonempty u =
      WithLp.toLp 2 ![max (-2) (min 2 (u 0)), max (-2) (min 2 (u 1))] := by
  symm
  rw [eq_iqpProj_iff, mem_ex2Feasible_iff]
  have hclamp_mem : ∀ a : ℝ, -2 ≤ max (-2) (min 2 a) ∧ max (-2) (min 2 a) ≤ 2 := fun a ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨⟨(hclamp_mem (u 0)).1, (hclamp_mem (u 0)).2,
    (hclamp_mem (u 1)).1, (hclamp_mem (u 1)).2⟩, fun y hy ↦ ?_⟩
  obtain ⟨hy0l, hy0u, hy1l, hy1u⟩ := (mem_ex2Feasible_iff y).mp hy
  rw [ex2_inner_coords]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcoord : ∀ a z : ℝ, -2 ≤ z → z ≤ 2 →
      (a - max (-2) (min 2 a)) * (z - max (-2) (min 2 a)) ≤ 0 := by
    intro a z hzl hzu
    rcases le_total a (-2) with ha_l | ha_ge
    · have hm : max (-2) (min 2 a) = -2 :=
        max_eq_left ((min_le_right 2 a).trans ha_l)
      rw [hm]
      nlinarith
    · rcases le_total 2 a with ha_u | ha_le
      · have hm : max (-2) (min 2 a) = 2 := by
          rw [min_eq_left ha_u]; exact max_eq_right (by norm_num)
        rw [hm]
        nlinarith
      · have hm : max (-2) (min 2 a) = a := by
          rw [min_eq_right ha_le]; exact max_eq_right ha_ge
        rw [hm]
        simp
  linarith [hcoord (u 0) (y 0) hy0l hy0u, hcoord (u 1) (y 1) hy1l hy1u]

/-- Discrete DCA trajectory for Example 2 (`\ref{eg3.1}`) with $\rho = 1$ from initial point
$x^0 = (-1, -\tfrac{3}{2})$: $x^1 = (1, 1)$ and $x^k = (2, 2)$ for all $k \ge 2$, converging to
the non-global KKT point $(2, 2)$ rather than the global minimizers $(-2, 2)$ or $(2, -2)$. -/
theorem ex2_dca_iter_trajectory :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -(3 / 2 : ℝ)]
    dcaIter ex2Q ex2q ex2A ex2b ex2Feasible_nonempty 1 x₀ 1 = WithLp.toLp 2 ![1, 1] ∧
    (∀ k ≥ 2,
      dcaIter ex2Q ex2q ex2A ex2b ex2Feasible_nonempty 1 x₀ k = WithLp.toLp 2 ![2, 2]) ∧
    WithLp.toLp 2 ![2, 2] ∈ iqpKKTSet ex2Q ex2q ex2A ex2b ∧
    ¬ IsMinOn (iqpObj ex2Q ex2q) (iqpFeasible ex2A ex2b) (WithLp.toLp 2 ![2, 2]) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -(3 / 2 : ℝ)]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hx1 : dcaIter ex2Q ex2q ex2A ex2b ex2Feasible_nonempty 1 x₀ 1 = x₁ := by
    rw [dcaIter_succ, dcaIter_zero, dcaStep_def, ex2Proj_eq]
    have hg0 := (ex2_grad_coords x₀).1
    have hg1 := (ex2_grad_coords x₀).2
    ext i; fin_cases i
    · change max (-2) (min 2 ((x₀ - (1 : ℝ)⁻¹ • (ex2Q.toEuclideanLin x₀ + ex2q)) 0)) = 1
      simp only [PiLp.sub_apply, inv_one, one_smul, hg0]
      simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · change max (-2) (min 2 ((x₀ - (1 : ℝ)⁻¹ • (ex2Q.toEuclideanLin x₀ + ex2q)) 1)) = 1
      simp only [PiLp.sub_apply, inv_one, one_smul, hg1]
      simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have hx1' : dcaStep ex2Q ex2q ex2A ex2b ex2Feasible_nonempty 1 x₀ = x₁ := by
    simpa [dcaIter_succ, dcaIter_zero] using hx1
  have hx2 : dcaStep ex2Q ex2q ex2A ex2b ex2Feasible_nonempty 1 x₁ =
      WithLp.toLp 2 ![2, 2] := by
    rw [dcaStep_def, ex2Proj_eq]
    have hg0 := (ex2_grad_coords x₁).1
    have hg1 := (ex2_grad_coords x₁).2
    ext i; fin_cases i
    · change max (-2) (min 2 ((x₁ - (1 : ℝ)⁻¹ • (ex2Q.toEuclideanLin x₁ + ex2q)) 0)) = 2
      simp only [PiLp.sub_apply, inv_one, one_smul, hg0]
      simp only [x₁, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · change max (-2) (min 2 ((x₁ - (1 : ℝ)⁻¹ • (ex2Q.toEuclideanLin x₁ + ex2q)) 1)) = 2
      simp only [PiLp.sub_apply, inv_one, one_smul, hg1]
      simp only [x₁, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have hkkt_2_2 : WithLp.toLp 2 ![2, 2] ∈ iqpKKTSet ex2Q ex2q ex2A ex2b := by
    rw [ex2KKTSet_eq]; simp
  have hfix : dcaStep ex2Q ex2q ex2A ex2b ex2Feasible_nonempty 1 (WithLp.toLp 2 ![2, 2]) =
      WithLp.toLp 2 ![2, 2] :=
    (dcaStep_eq_self_iff_mem_iqpKKTSet zero_lt_one).mpr hkkt_2_2
  have hk_ge2 : ∀ k ≥ 2,
      dcaIter ex2Q ex2q ex2A ex2b ex2Feasible_nonempty 1 x₀ k = WithLp.toLp 2 ![2, 2] := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero =>
      simpa [dcaIter_succ, dcaIter_zero, hx1'] using hx2
    | succ m ih =>
      rw [show 2 + (m + 1) = (2 + m) + 1 by omega, dcaIter_succ, ih (by omega), hfix]
  have hnot_min : ¬ IsMinOn (iqpObj ex2Q ex2q) (iqpFeasible ex2A ex2b) (WithLp.toLp 2 ![2, 2]) := by
    intro hmin
    have hle := hmin ((mem_ex2Feasible_iff (WithLp.toLp 2 ![-2, 2])).mpr (by norm_num))
    change iqpObj ex2Q ex2q (WithLp.toLp 2 ![2, 2]) ≤
      iqpObj ex2Q ex2q (WithLp.toLp 2 ![-2, 2]) at hle
    linarith [ex2_global_minimizers.2.2.1, ex2_global_minimizers.2.2.2.2.1]
  exact ⟨hx1, hk_ge2, hkkt_2_2, hnot_min⟩

end ExampleTwoData

end Papers.arxiv_2609_06088
