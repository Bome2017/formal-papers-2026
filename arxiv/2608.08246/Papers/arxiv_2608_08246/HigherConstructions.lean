module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Pellegrino, Anselmo Raposo,
   "Hilbertian Kahane--Salem--Zygmund Inequalities: Extremizers and Quantitative Gaps",
   arXiv:2608.08246, https://arxiv.org/abs/2608.08246. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08246.HigherOrderDefect
public import Papers.arxiv_2608_08246.ExactAndSubcritical

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Higher-Order Exact Tensor-Product and Subcritical Asymptotic Constructions

This module formalizes the higher-order exact and asymptotic constructions for the $k$-linear
Hilbertian Kahane--Salem--Zygmund extremal problem ($k = q + 2$) from orthogonal multiplications:

1. **Exact tensor-product construction**: Given Hadamard orders $N_1, \dots, N_q$, mode dimensions
   $0 < r_\nu \le \rho(N_\nu)$, and $1 \le m \le N := \prod_{\nu=1}^q N_\nu$, taking iterated
   Kronecker products of square Hurwitz--Radon sign-matrix families and projecting onto the first
   $m$ rows yields an explicit unimodular $(q + 2)$-linear form attaining norm $\sqrt{N}$, proving
   $\Lambda_{q+2}(r_1, \dots, r_q, m, N) = \sqrt{N}$.
2. **Higher-order asymptotic construction**: Whenever positive integer sequences $r_{\nu, n}$ and
   $1 \le m_n \le n$ satisfy the additive subcritical growth condition
   $\limsup_{n \to \infty} (\sum_{\nu=1}^q r_{\nu, n}) / \log_2 n < 2$, splitting exponents of $2$
   across the $q$ modes and approximating $n / 2^{\sum_\nu \lceil r_{\nu,n}/2 \rceil}$ from above
   by Hadamard orders yields unimodular $(q + 2)$-linear forms $A_n$ satisfying
   $\|A_n\| / \sqrt{n} \to 1$, proving
   $\Lambda_{q+2}(r_{1, n}, \dots, r_{q, n}, m_n, n) / \sqrt{n} \to 1$.
3. **Logarithmic floor specialization**: For nonnegative slopes $\alpha_1, \dots, \alpha_q \ge 0$
   with $\sum_{\nu=1}^q \alpha_\nu < 2$ and $1 \le m_n \le n$, one has
   $\Lambda_{q+2}(\max(1, \lfloor \alpha_1 \log_2 n \rfloor), \dots,
   \max(1, \lfloor \alpha_q \log_2 n \rfloor), m_n, n) / \sqrt{n} \to 1$.

All declarations are proved in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2608_08246.exists_isUnimodularForm_higherDims_norm_eq_sqrt_prod`,
  `Papers.arxiv_2608_08246.kszLambdaMulti_higherDims_eq_sqrt_prod`,
  `Papers.arxiv_2608_08246.kszKMulti_prod_eq_one`,
  `Papers.arxiv_2608_08246.kszLambdaMulti_quadrilinear_two_two_four_four`: exact higher-order
  tensor-product unimodular extremizer construction, exact evaluation of $\Lambda_{q+2}$ and
  $K_{q+2}$ on products of Hadamard orders, and the $2 \times 2 \times 4 \times 4$ quadrilinear
  benchmark.
* `Papers.arxiv_2608_08246.higher_order_asymptotic_construction`,
  `Papers.arxiv_2608_08246.tendsto_kszKMulti_of_limsup_lt_two`: $(1 + o(1)) \sqrt{n}$ asymptotic
  optimality under the additive subcritical condition
  $\limsup_{n \to \infty} (\sum_{\nu=1}^q r_{\nu, n}) / \log_2 n < 2$.
* `Papers.arxiv_2608_08246.tendsto_kszLambdaMulti_floor_logb_div_sqrt`,
  `Papers.arxiv_2608_08246.tendsto_kszKMulti_floor_logb`: specialization to logarithmic floor
  dimensions $\max(1, \lfloor \alpha_\nu \log_2 n \rfloor)$ when $\sum_{\nu=1}^q \alpha_\nu < 2$.

## Source correspondence

* Section 7: exact higher-order tensor-product construction from square sign-matrix families,
  first quadrilinear benchmark ($q = 2$, $N_1 = N_2 = 2$), higher-order subcritical asymptotic
  construction under $\limsup (\sum_\nu r_{\nu, n}) / \log_2 n < 2$, and the logarithmic floor
  corollary.

## Formalization Notes

None.
-/

public section

open scoped Matrix Kronecker InnerProductSpace Topology

namespace Papers.arxiv_2608_08246

/-! ### 1. Iterated Kronecker products and exact tensor-product construction -/

section ExactTensorProductConstruction

private theorem fin_add_two_cases {q : ℕ} (l : Fin (q + 2)) :
    (∃ ν : Fin q, l = Fin.castAdd 2 ν) ∨
      l = Fin.castSucc (Fin.last q) ∨ l = Fin.last (q + 1) := by
  refine Fin.lastCases (Or.inr (Or.inr rfl)) (fun l₁ ↦ Fin.lastCases (Or.inr (Or.inl rfl))
    (fun ν ↦ Or.inl ⟨ν, by ext; rfl⟩) l₁) l

private theorem higherDims_pos {q m n : ℕ} {r : Fin q → ℕ}
    (hr : ∀ ν, 0 < r ν) (hm : 0 < m) (hn : 0 < n) (l : Fin (q + 2)) :
    0 < higherDims r m n l := by
  rcases fin_add_two_cases l with ⟨ν, rfl⟩ | rfl | rfl
  · rw [higherDims_castAdd_two]; exact hr ν
  · rw [higherDims_penultimate]; exact hm
  · rw [higherDims_last]; exact hn

private def kronReindex {a b c : ℕ} (h : a * b = c)
    (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin c) (Fin c) ℝ :=
  (A ⊗ₖ B).reindex (finProdFinEquiv.trans (finCongr h)) (finProdFinEquiv.trans (finCongr h))

private theorem isSignMatrix_kronReindex {a b c : ℕ} (h : a * b = c)
    {A : Matrix (Fin a) (Fin a) ℝ} {B : Matrix (Fin b) (Fin b) ℝ}
    (hA : IsSignMatrix A) (hB : IsSignMatrix B) :
    IsSignMatrix (kronReindex h A B) := by
  rw [isSignMatrix_iff] at hA hB ⊢
  intro i j
  let e := finProdFinEquiv.trans (finCongr h)
  change A (e.symm i).1 (e.symm j).1 * B (e.symm i).2 (e.symm j).2 = 1 ∨
    A (e.symm i).1 (e.symm j).1 * B (e.symm i).2 (e.symm j).2 = -1
  rcases hA (e.symm i).1 (e.symm j).1 with h₁ | h₁ <;>
    rcases hB (e.symm i).2 (e.symm j).2 with h₂ | h₂ <;> simp [h₁, h₂]

private theorem kronReindex_mul {a b c : ℕ} (h : a * b = c)
    (A₁ A₂ : Matrix (Fin a) (Fin a) ℝ) (B₁ B₂ : Matrix (Fin b) (Fin b) ℝ) :
    kronReindex h A₁ B₁ * kronReindex h A₂ B₂ = kronReindex h (A₁ * A₂) (B₁ * B₂) := by
  rw [kronReindex, kronReindex, kronReindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

private theorem kronReindex_transpose {a b c : ℕ} (h : a * b = c)
    (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin b) (Fin b) ℝ) :
    (kronReindex h A B)ᵀ = kronReindex h Aᵀ Bᵀ := by
  ext i j; simp [kronReindex]

private theorem kronReindex_smul_smul {a b c : ℕ} (h : a * b = c)
    (x y : ℝ) (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin b) (Fin b) ℝ) :
    kronReindex h (x • A) (y • B) = (x * y) • kronReindex h A B := by
  ext i j; simp [kronReindex]; ring

private theorem kronReindex_one_one {a b c : ℕ} (h : a * b = c) :
    kronReindex h (1 : Matrix (Fin a) (Fin a) ℝ) (1 : Matrix (Fin b) (Fin b) ℝ) = 1 := by
  ext i j
  let e := finProdFinEquiv.trans (finCongr h)
  change ((1 : Matrix (Fin a) (Fin a) ℝ) ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℝ))
      (e.symm i) (e.symm j) = (1 : Matrix (Fin c) (Fin c) ℝ) i j
  rw [Matrix.one_kronecker_one]
  simp [Matrix.one_apply, e.symm.injective.eq_iff]

private theorem kronReindex_sum_sum {α β : Type*} [Fintype α] [Fintype β]
    {a b c : ℕ} (h : a * b = c)
    (u : α → ℝ) (A : α → Matrix (Fin a) (Fin a) ℝ)
    (v : β → ℝ) (B : β → Matrix (Fin b) (Fin b) ℝ) :
    kronReindex h (∑ i : α, u i • A i) (∑ j : β, v j • B j) =
      ∑ i : α, ∑ j : β, (u i * v j) • kronReindex h (A i) (B j) := by
  ext p q
  simp only [kronReindex, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private def iteratedKronecker :
    ∀ {q : ℕ} {N : Fin q → ℕ},
      (∀ ν : Fin q, Matrix (Fin (N ν)) (Fin (N ν)) ℝ) →
        Matrix (Fin (∏ ν : Fin q, N ν)) (Fin (∏ ν : Fin q, N ν)) ℝ
  | 0, _, _ => 1
  | _ + 1, N, M =>
    kronReindex (Fin.prod_univ_succ N).symm (M 0)
      (iteratedKronecker (fun ν ↦ M ν.succ))

private theorem isSignMatrix_iteratedKronecker :
    ∀ {q : ℕ} {N : Fin q → ℕ} {M : ∀ ν : Fin q, Matrix (Fin (N ν)) (Fin (N ν)) ℝ},
      (∀ ν, IsSignMatrix (M ν)) → IsSignMatrix (iteratedKronecker M)
  | 0, N, _, _ => by
    rw [isSignMatrix_iff]
    intro i j
    have hprod : (∏ ν : Fin 0, N ν) = 1 := Fin.prod_univ_zero N
    have hi : i.val < 1 := i.isLt.trans_eq hprod
    have hj : j.val < 1 := j.isLt.trans_eq hprod
    have hij : i = j := Fin.ext (by omega)
    subst hij
    left; simp [iteratedKronecker]
  | _ + 1, _, _, hM =>
    isSignMatrix_kronReindex _ (hM 0) (isSignMatrix_iteratedKronecker fun ν ↦ hM ν.succ)

private theorem sum_prod_smul_iteratedKronecker :
    ∀ {q : ℕ} {N r : Fin q → ℕ}
      (S : ∀ ν : Fin q, Fin (r ν) → Matrix (Fin (N ν)) (Fin (N ν)) ℝ)
      (x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν))),
      (∑ α : ∀ ν : Fin q, Fin (r ν),
          (∏ ν : Fin q, (x ν).ofLp (α ν)) • iteratedKronecker (fun ν ↦ S ν (α ν))) =
        iteratedKronecker (fun ν ↦ ∑ i : Fin (r ν), (x ν).ofLp i • S ν i)
  | 0, _, r, _, x => by
    rw [@Finset.univ_unique (∀ ν : Fin 0, Fin (r ν)), Finset.sum_singleton]
    have hp : (∏ ν : Fin 0, (x ν).ofLp ((default : ∀ ν : Fin 0, Fin (r ν)) ν)) = 1 :=
      Fin.prod_univ_zero _
    rw [hp, one_smul]
    rfl
  | q + 1, N, r, S, x => by
    let e : (Fin (r 0) × (∀ ν : Fin q, Fin (r ν.succ))) ≃ (∀ ν : Fin (q + 1), Fin (r ν)) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun α ↦ (α 0, fun ν ↦ α ν.succ)
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun α ↦ Fin.cons_self_tail α }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ (i₀ : Fin (r 0)) (α' : ∀ ν : Fin q, Fin (r ν.succ)),
        (∏ ν : Fin (q + 1), (x ν).ofLp (e (i₀, α') ν)) •
            iteratedKronecker (fun ν ↦ S ν (e (i₀, α') ν)) =
          ((x 0).ofLp i₀ * ∏ ν : Fin q, (x ν.succ).ofLp (α' ν)) •
            kronReindex (Fin.prod_univ_succ N).symm (S 0 i₀)
              (iteratedKronecker (fun ν ↦ S ν.succ (α' ν))) := fun i₀ α' ↦ by
      have hp : (∏ ν : Fin (q + 1), (x ν).ofLp (e (i₀, α') ν)) =
          (x 0).ofLp i₀ * ∏ ν : Fin q, (x ν.succ).ofLp (α' ν) := Fin.prod_univ_succ _
      rw [hp]
      rfl
    simp_rw [hterm]
    rw [← kronReindex_sum_sum, sum_prod_smul_iteratedKronecker]
    rfl

private theorem iteratedKronecker_mul_transpose :
    ∀ {q : ℕ} {N : Fin q → ℕ} (P : ∀ ν : Fin q, Matrix (Fin (N ν)) (Fin (N ν)) ℝ),
      iteratedKronecker P * (iteratedKronecker P)ᵀ =
        iteratedKronecker (fun ν ↦ P ν * (P ν)ᵀ)
  | 0, _, _ => by simp [iteratedKronecker]
  | _ + 1, N, P => by
    change kronReindex (Fin.prod_univ_succ N).symm (P 0) (iteratedKronecker (fun ν ↦ P ν.succ)) *
        (kronReindex (Fin.prod_univ_succ N).symm (P 0) (iteratedKronecker (fun ν ↦ P ν.succ)))ᵀ =
      kronReindex (Fin.prod_univ_succ N).symm (P 0 * (P 0)ᵀ)
        (iteratedKronecker (fun ν ↦ P ν.succ * (P ν.succ)ᵀ))
    rw [kronReindex_transpose, kronReindex_mul, iteratedKronecker_mul_transpose]

private theorem iteratedKronecker_smul_one :
    ∀ {q : ℕ} {N : Fin q → ℕ} (c : Fin q → ℝ),
      iteratedKronecker (fun ν : Fin q ↦ (c ν) • (1 : Matrix (Fin (N ν)) (Fin (N ν)) ℝ)) =
        (∏ ν : Fin q, c ν) • (1 : Matrix (Fin (∏ ν : Fin q, N ν)) (Fin (∏ ν : Fin q, N ν)) ℝ)
  | 0, _, c => by
    have hp : (∏ ν : Fin 0, c ν) = 1 := Fin.prod_univ_zero c
    rw [hp, one_smul]
    rfl
  | q + 1, N, c => by
    change kronReindex (Fin.prod_univ_succ N).symm (c 0 • 1)
        (iteratedKronecker (fun ν ↦ c ν.succ • 1)) = _
    have hp : (∏ ν : Fin (q + 1), c ν) = c 0 * ∏ ν : Fin q, c ν.succ := Fin.prod_univ_succ c
    rw [iteratedKronecker_smul_one (fun ν ↦ c ν.succ), kronReindex_smul_smul, kronReindex_one_one,
      hp]

private theorem pencil_mul_transpose_of_anticomm {r n : ℕ}
    {M : Fin r → Matrix (Fin n) (Fin n) ℝ}
    (hrel : ∀ i j : Fin r,
      M i * (M j)ᵀ + M j * (M i)ᵀ =
        (if i = j then 2 * (n : ℝ) else 0) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (x : EuclideanSpace ℝ (Fin r)) :
    (∑ i : Fin r, x.ofLp i • M i) * (∑ i : Fin r, x.ofLp i • M i)ᵀ =
      ((n : ℝ) * ‖x‖ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  set P := ∑ i : Fin r, x.ofLp i • M i
  have htwo : P * Pᵀ + P * Pᵀ =
      (2 * ((n : ℝ) * ‖x‖ ^ 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hexp : P * Pᵀ =
        ∑ i : Fin r, ∑ j : Fin r, (x.ofLp i * x.ofLp j) • (M i * (M j)ᵀ) := by
      dsimp only [P]
      rw [Matrix.transpose_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    conv_lhs => rw [hexp]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ i : Fin r,
        (∑ j : Fin r, (x.ofLp i * x.ofLp j) • (M i * (M j)ᵀ) +
          ∑ j : Fin r, (x.ofLp j * x.ofLp i) • (M j * (M i)ᵀ)) =
          (x.ofLp i ^ 2 * (2 * (n : ℝ))) • (1 : Matrix (Fin n) (Fin n) ℝ) := fun i ↦ by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin r,
          (x.ofLp i * x.ofLp j) • (M i * (M j)ᵀ) + (x.ofLp j * x.ofLp i) • (M j * (M i)ᵀ) =
            (if i = j then x.ofLp i ^ 2 * (2 * (n : ℝ)) else 0) •
              (1 : Matrix (Fin n) (Fin n) ℝ) := fun j ↦ by
        rw [mul_comm (x.ofLp j) (x.ofLp i), ← smul_add, hrel i j, smul_smul]
        split_ifs with hij
        · subst hij; ring_nf
        · simp
      simp_rw [hterm, ← Finset.sum_smul]
      simp
    simp_rw [hinner, ← Finset.sum_smul, ← Finset.sum_mul]
    have hnorm : (∑ i : Fin r, x.ofLp i ^ 2) = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    congr 1; ring
  ext a b
  have hab := congrFun (congrFun htwo a) b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hab ⊢
  linarith

/-- Exact higher-order tensor-product extremizer construction: given Hadamard orders
$N_1, \dots, N_q$, positive dimensions $r_\nu \le \rho(N_\nu)$, and $1 \le m \le \prod_\nu N_\nu$,
there exists a unimodular $(q + 2)$-linear form $A$ on
$\ell_2^{r_1} \times \cdots \times \ell_2^{r_q} \times \ell_2^m \times \ell_2^{\prod_\nu N_\nu}$
with $\|A\| = \sqrt{\prod_\nu N_\nu}$. -/
theorem exists_isUnimodularForm_higherDims_norm_eq_sqrt_prod {q : ℕ} {N r : Fin q → ℕ} {m : ℕ}
    (hN : ∀ ν, IsHadamardOrder (N ν)) (hr_pos : ∀ ν, 0 < r ν)
    (hr_le : ∀ ν, r ν ≤ TauCeti.radonHurwitz (N ν)) (hm_pos : 1 ≤ m)
    (hm_le : m ≤ ∏ ν : Fin q, N ν) :
    ∃ A : MultilinearForm (q + 2) (higherDims r m (∏ ν : Fin q, N ν)),
      IsUnimodularForm A ∧ ‖A‖ = √((∏ ν : Fin q, N ν : ℕ) : ℝ) := by
  have hexS : ∀ ν : Fin q, ∃ M : Fin (r ν) → Matrix (Fin (N ν)) (Fin (N ν)) ℝ,
      (∀ i, IsSignMatrix (M i)) ∧
        ∀ i j : Fin (r ν),
          M i * (M j)ᵀ + M j * (M i)ᵀ =
            (if i = j then 2 * (N ν : ℝ) else 0) • (1 : Matrix (Fin (N ν)) (Fin (N ν)) ℝ) :=
    fun ν ↦ (exists_square_signMatrices_iff_isHadamardOrder_and_le_hurwitzRadon
      (hr_pos ν) (hN ν).pos).mpr ⟨hN ν, hr_le ν⟩
  choose S hSsign hSrel using hexS
  let Tsq : (∀ ν : Fin q, Fin (r ν)) →
      Matrix (Fin (∏ ν : Fin q, N ν)) (Fin (∏ ν : Fin q, N ν)) ℝ :=
    fun α ↦ iteratedKronecker (fun ν ↦ S ν (α ν))
  let T : (∀ ν : Fin q, Fin (r ν)) → Matrix (Fin m) (Fin (∏ ν : Fin q, N ν)) ℝ :=
    fun α ↦ (Tsq α).submatrix (Fin.castLE hm_le) id
  let A : MultilinearForm (q + 2) (higherDims r m (∏ ν : Fin q, N ν)) := higherFormOfSlices T
  have hA_uni : IsUnimodularForm A :=
    isUnimodularForm_higherFormOfSlices.mpr fun α ↦
      (isSignMatrix_iteratedKronecker fun ν ↦ hSsign ν (α ν)).submatrix (Fin.castLE hm_le) id
  refine ⟨A, hA_uni, (higher_norm_eq_sqrt_iff_gram hr_pos hm_pos hA_uni).mpr fun x ↦ ?_⟩
  let Q : Matrix (Fin (∏ ν : Fin q, N ν)) (Fin (∏ ν : Fin q, N ν)) ℝ :=
    iteratedKronecker (fun ν ↦ ∑ i : Fin (r ν), (x ν).ofLp i • S ν i)
  have hcoeff : higherCoeffMap A x = Q.submatrix (Fin.castLE hm_le) id := by
    dsimp only [A, T, Tsq, Q]
    rw [higherCoeffMap_higherFormOfSlices, ← sum_prod_smul_iteratedKronecker S x]
    ext a b
    simp [Matrix.sum_apply]
  have hQ_gram : Q * Qᵀ =
      (((∏ ν : Fin q, N ν : ℕ) : ℝ) * ∏ ν : Fin q, ‖x ν‖ ^ 2) •
        (1 : Matrix (Fin (∏ ν : Fin q, N ν)) (Fin (∏ ν : Fin q, N ν)) ℝ) := by
    dsimp only [Q]
    rw [iteratedKronecker_mul_transpose]
    have hfactor : (fun ν : Fin q ↦
        (∑ i : Fin (r ν), (x ν).ofLp i • S ν i) * (∑ i : Fin (r ν), (x ν).ofLp i • S ν i)ᵀ) =
        fun ν : Fin q ↦ ((N ν : ℝ) * ‖x ν‖ ^ 2) • (1 : Matrix (Fin (N ν)) (Fin (N ν)) ℝ) :=
      funext fun ν ↦ pencil_mul_transpose_of_anticomm (hSrel ν) (x ν)
    rw [hfactor, iteratedKronecker_smul_one, Finset.prod_mul_distrib, Nat.cast_prod]
  rw [hcoeff]
  ext a b
  have hab := congrFun (congrFun hQ_gram (Fin.castLE hm_le a)) (Fin.castLE hm_le b)
  have hinj : Fin.castLE hm_le a = Fin.castLE hm_le b ↔ a = b :=
    (Fin.castLE_injective hm_le).eq_iff
  simpa [Matrix.mul_apply, Matrix.one_apply, hinj] using hab

/-- Exact higher-order tensor-product evaluation: for Hadamard orders $N_1, \dots, N_q$, positive
dimensions $r_\nu \le \rho(N_\nu)$, and $1 \le m \le \prod_{\nu=1}^q N_\nu$,
$\Lambda_{q+2}(r_1, \dots, r_q, m, \prod_{\nu=1}^q N_\nu) = \sqrt{\prod_{\nu=1}^q N_\nu}$. -/
theorem kszLambdaMulti_higherDims_eq_sqrt_prod {q : ℕ} {N r : Fin q → ℕ} {m : ℕ}
    (hN : ∀ ν, IsHadamardOrder (N ν)) (hr_pos : ∀ ν, 0 < r ν)
    (hr_le : ∀ ν, r ν ≤ TauCeti.radonHurwitz (N ν)) (hm_pos : 1 ≤ m)
    (hm_le : m ≤ ∏ ν : Fin q, N ν) :
    kszLambdaMulti (higherDims r m (∏ ν : Fin q, N ν)) = √((∏ ν : Fin q, N ν : ℕ) : ℝ) := by
  obtain ⟨A, hA_uni, hA_norm⟩ :=
    exists_isUnimodularForm_higherDims_norm_eq_sqrt_prod hN hr_pos hr_le hm_pos hm_le
  have hprod_pos : 0 < ∏ ν : Fin q, N ν := Finset.prod_pos fun ν _ ↦ (hN ν).pos
  have hlo : √((∏ ν : Fin q, N ν : ℕ) : ℝ) ≤
      kszLambdaMulti (higherDims r m (∏ ν : Fin q, N ν)) := by
    simpa [higherDims_last] using
      sqrt_le_kszLambdaMulti (higherDims_pos hr_pos hm_pos hprod_pos) (Fin.last (q + 1))
  exact le_antisymm (hA_norm ▸ kszLambdaMulti_le_norm hA_uni) hlo

/-- Square-case consequence of the exact tensor-product construction: when each $N_\nu$ is a
Hadamard order and $0 < r_\nu \le \rho(N_\nu)$, the normalized higher-order KSZ constant satisfies
$K_{q+2}(r_1, \dots, r_q; \prod_{\nu=1}^q N_\nu) = 1$. -/
theorem kszKMulti_prod_eq_one {q : ℕ} {N r : Fin q → ℕ}
    (hN : ∀ ν, IsHadamardOrder (N ν)) (hr_pos : ∀ ν, 0 < r ν)
    (hr_le : ∀ ν, r ν ≤ TauCeti.radonHurwitz (N ν)) :
    kszKMulti r (∏ ν : Fin q, N ν) = 1 := by
  have hprod_pos : 0 < ∏ ν : Fin q, N ν := Finset.prod_pos fun ν _ ↦ (hN ν).pos
  rw [kszKMulti_def, kszLambdaMulti_higherDims_eq_sqrt_prod hN hr_pos hr_le hprod_pos le_rfl,
    div_self (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hprod_pos))]

/-- First quadrilinear benchmark ($q = 2$, $N_1 = N_2 = 2$):
$\Lambda_4(2, 2, 4, 4) = 2$ and $K_4(2, 2; 4) = 1$. -/
theorem kszLambdaMulti_quadrilinear_two_two_four_four :
    kszLambdaMulti (higherDims ![2, 2] 4 4) = 2 ∧ kszKMulti ![2, 2] 4 = 1 := by
  have hN : ∀ ν : Fin 2, IsHadamardOrder ((![2, 2] : Fin 2 → ℕ) ν) := fun ν ↦ by
    fin_cases ν <;> exact isHadamardOrder_two
  have hr_pos : ∀ ν : Fin 2, 0 < ((![2, 2] : Fin 2 → ℕ) ν) := fun ν ↦ by
    fin_cases ν <;> decide
  have hr_le : ∀ ν : Fin 2,
      ((![2, 2] : Fin 2 → ℕ) ν) ≤ TauCeti.radonHurwitz ((![2, 2] : Fin 2 → ℕ) ν) := fun ν ↦ by
    fin_cases ν <;> simp
  have hprod : (∏ ν : Fin 2, ((![2, 2] : Fin 2 → ℕ) ν)) = 4 := by decide
  have hsqrt4 : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_⟩
  · have h := kszLambdaMulti_higherDims_eq_sqrt_prod (N := ![2, 2]) (r := ![2, 2]) (m := 4)
      hN hr_pos hr_le (by decide) (by rw [hprod])
    rwa [hprod, hsqrt4] at h
  · have h := kszKMulti_prod_eq_one (N := ![2, 2]) (r := ![2, 2]) hN hr_pos hr_le
    rwa [hprod] at h

end ExactTensorProductConstruction

/-! ### 2. Higher-order subcritical asymptotic construction and logarithmic floor corollary -/

section HigherAsymptoticConstruction

private theorem sum_fin_eq_sum_castLE {n t : ℕ} (hnt : n ≤ t) (f : Fin t → ℝ)
    (hf : ∀ k : Fin t, ¬ k.val < n → f k = 0) :
    (∑ k : Fin t, f k) = ∑ l : Fin n, f (Fin.castLE hnt l) := by
  have hsub : (∑ k : Fin t, f k) = ∑ k ∈ Finset.univ.image (Fin.castLE hnt), f k :=
    (Finset.sum_subset (Finset.subset_univ _) fun k _ hnot ↦
      hf k fun hk_lt ↦ hnot (Finset.mem_image.mpr ⟨⟨k.val, hk_lt⟩, Finset.mem_univ _, rfl⟩)).symm
  rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hnt h)]

private theorem matrixOpNorm_submatrix_castLE_le {m n t : ℕ} (hnt : n ≤ t)
    (M : Matrix (Fin m) (Fin t) ℝ) :
    matrixOpNorm (M.submatrix id (Fin.castLE hnt)) ≤ matrixOpNorm M := by
  rw [matrixOpNorm_le_iff (matrixOpNorm_nonneg M)]
  intro z
  let z' : EuclideanSpace ℝ (Fin t) :=
    WithLp.toLp 2 (fun k : Fin t ↦ if hk : k.val < n then z.ofLp ⟨k.val, hk⟩ else 0)
  have hz'_norm : ‖z'‖ = ‖z‖ := by
    have hsq : ‖z'‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        sum_fin_eq_sum_castLE hnt _ (fun k hk ↦ by simp [z', hk])]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [z', l.isLt]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have heq : Matrix.toEuclideanLin (M.submatrix id (Fin.castLE hnt)) z =
      Matrix.toEuclideanLin M z' := by
    ext j
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, id_eq]
    rw [sum_fin_eq_sum_castLE hnt _ (fun k hk ↦ by simp [z', hk])]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [z', l.isLt]
  rw [heq, ← hz'_norm]
  exact norm_toEuclideanLin_le_matrixOpNorm M z'

private theorem exists_isUnimodularForm_higherDims_restrict_last
    {q m n t : ℕ} {r : Fin q → ℕ} (hr : ∀ ν, 0 < r ν) (hm : 1 ≤ m) (hn : 1 ≤ n) (hnt : n ≤ t)
    {B : MultilinearForm (q + 2) (higherDims r m t)} (hB : IsUnimodularForm B) :
    ∃ A : MultilinearForm (q + 2) (higherDims r m n),
      IsUnimodularForm A ∧ √(n : ℝ) ≤ ‖A‖ ∧ ‖A‖ ≤ ‖B‖ := by
  let A : MultilinearForm (q + 2) (higherDims r m n) :=
    higherFormOfSlices fun α ↦ (higherSliceMatrix B α).submatrix id (Fin.castLE hnt)
  have hA_uni : IsUnimodularForm A :=
    isUnimodularForm_higherFormOfSlices.mpr fun α ↦
      (isSignMatrix_higherSliceMatrix hB α).submatrix id (Fin.castLE hnt)
  have hlo : √(n : ℝ) ≤ ‖A‖ := by
    simpa [higherDims_last] using
      sqrt_le_norm_of_isUnimodularForm (higherDims_pos hr hm hn) hA_uni (Fin.last (q + 1))
  refine ⟨A, hA_uni, hlo, ?_⟩
  rw [higher_norm_eq_sSup_sphereProd hr A]
  let u₀ : ∀ ν : Fin q, Metric.sphere (0 : EuclideanSpace ℝ (Fin (r ν))) 1 :=
    fun ν ↦ ⟨EuclideanSpace.single ⟨0, hr ν⟩ (1 : ℝ), by simp⟩
  refine csSup_le ⟨_, u₀, Set.mem_univ u₀, rfl⟩ ?_
  rintro _ ⟨u, _, rfl⟩
  have hcoeff : higherCoeffMap A (fun ν ↦ (u ν : EuclideanSpace ℝ (Fin (r ν)))) =
      (higherCoeffMap B (fun ν ↦ (u ν : EuclideanSpace ℝ (Fin (r ν))))).submatrix
        id (Fin.castLE hnt) := by
    dsimp only [A]
    rw [higherCoeffMap_higherFormOfSlices, higherCoeffMap_def]
    ext a b
    simp [Matrix.sum_apply]
  have hprod_one : (∏ ν : Fin q, ‖(u ν : EuclideanSpace ℝ (Fin (r ν)))‖) = 1 :=
    Finset.prod_eq_one fun ν _ ↦ norm_eq_of_mem_sphere (u ν)
  calc
    matrixOpNorm (higherCoeffMap A (fun ν ↦ (u ν : EuclideanSpace ℝ (Fin (r ν)))))
      ≤ matrixOpNorm (higherCoeffMap B (fun ν ↦ (u ν : EuclideanSpace ℝ (Fin (r ν))))) := by
          rw [hcoeff]; exact matrixOpNorm_submatrix_castLE_le hnt _
    _ ≤ ‖B‖ := by
          simpa [hprod_one] using
            matrixOpNorm_higherCoeffMap_le B (fun ν ↦ (u ν : EuclideanSpace ℝ (Fin (r ν))))

private theorem exists_between_limsup_two {u : ℕ → ℝ}
    (hlim : Filter.limsup (fun n : ℕ ↦ (u n : EReal)) Filter.atTop < 2) :
    ∃ c : ℝ, 0 < c ∧ c < 2 ∧ ∀ᶠ n : ℕ in Filter.atTop, u n < c := by
  have hchoose : ∀ L : EReal, L < 2 → ∃ c : ℝ, 0 < c ∧ c < 2 ∧ L < (c : EReal) := by
    intro L hL; cases L using EReal.rec with
    | bot => exact ⟨1, zero_lt_one, by norm_num, EReal.bot_lt_coe 1⟩
    | coe l =>
      have hl2 : l < 2 := EReal.coe_lt_coe_iff.mp hL
      refine ⟨max 1 ((l + 2) / 2), by positivity, max_lt (by norm_num) (by linarith), ?_⟩
      exact EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le (by linarith) (le_max_right 1 _))
    | top => exact absurd hL not_top_lt
  obtain ⟨c, hc0, hc2, hLc⟩ := hchoose _ hlim
  refine ⟨c, hc0, hc2, ?_⟩
  filter_upwards [Filter.eventually_lt_of_limsup_lt hLc] with n hn
  exact EReal.coe_lt_coe_iff.mp hn

private theorem two_mul_le_hurwitzRadon_two_pow_mul {a k₀ : ℕ} (hk₀ : 0 < k₀) :
    2 * a ≤ TauCeti.radonHurwitz (2 ^ a * k₀) := by
  obtain ⟨k, u, hu, hhu⟩ := Nat.exists_eq_two_pow_mul_odd hk₀.ne'
  let v := a + k
  have heq : 2 ^ a * k₀ = 2 ^ (4 * (v / 4) + v % 4) * u := by
    dsimp only [v]; rw [Nat.div_add_mod, pow_add, mul_assoc, hhu]
  have hmod : v % 4 < 4 := Nat.mod_lt v (by decide)
  rw [heq, radonHurwitz_eq_of_two_pow_mul_odd hmod hu]
  have hdiv : v = 4 * (v / 4) + v % 4 := (Nat.div_add_mod v 4).symm
  have hpow : 2 * (v % 4) ≤ 2 ^ (v % 4) := by interval_cases v % 4 <;> decide
  have hv_ge : a ≤ v := Nat.le_add_right _ _
  omega

/-- Higher-order subcritical asymptotic construction ($q \ge 1$): if $r_{\nu, n} > 0$ and
$1 \le m_n \le n$ for all $n \ge 1$, and
$\limsup_{n \to \infty} (\sum_{\nu=1}^q r_{\nu, n}) / \log_2 n < 2$ in $\overline{\mathbb{R}}$,
then $\Lambda_{q+2}(r_{1, n}, \dots, r_{q, n}, m_n, n) / \sqrt{n} \to 1$, witnessed by a sequence
of unimodular $(q + 2)$-linear forms $A_n$ satisfying $\sqrt{n} \le \|A_n\|$ ($n \ge 1$) and
$\|A_n\| / \sqrt{n} \to 1$. -/
theorem higher_order_asymptotic_construction {q : ℕ} (hq : 0 < q)
    {r : Fin q → ℕ → ℕ} {m : ℕ → ℕ}
    (hr : ∀ ν n, 1 ≤ n → 0 < r ν n)
    (hm : ∀ n, 1 ≤ n → 1 ≤ m n ∧ m n ≤ n)
    (hlim : Filter.limsup
      (fun n : ℕ ↦ (((∑ ν : Fin q, (r ν n : ℝ)) / Real.logb 2 (n : ℝ)) : EReal))
      Filter.atTop < 2) :
    Filter.Tendsto
      (fun n : ℕ ↦ kszLambdaMulti (higherDims (fun ν ↦ r ν n) (m n) n) / √(n : ℝ))
      Filter.atTop (nhds 1) ∧
    ∃ A : ∀ n : ℕ, MultilinearForm (q + 2) (higherDims (fun ν ↦ r ν n) (m n) n),
      (∀ n : ℕ, IsUnimodularForm (A n)) ∧
      (∀ n : ℕ, 1 ≤ n → √(n : ℝ) ≤ ‖A n‖) ∧
      Filter.Tendsto (fun n : ℕ ↦ ‖A n‖ / √(n : ℝ)) Filter.atTop (nhds 1) := by
  classical
  obtain ⟨c, _, hc2, hev_c⟩ := exists_between_limsup_two hlim
  let a : Fin q → ℕ → ℕ := fun ν n ↦ (r ν n + 1) / 2
  let b : ℕ → ℕ := fun n ↦ ∑ ν : Fin q, a ν n
  have hb_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (b n : ℝ) ≤ (c / 2) * Real.logb 2 (n : ℝ) + (q : ℝ) := by
    filter_upwards [hev_c, Filter.eventually_ge_atTop 2] with n hrc hn2
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hsum_lt : (∑ ν : Fin q, (r ν n : ℝ)) < c * Real.logb 2 (n : ℝ) :=
      (div_lt_iff₀ hlog_pos).mp hrc
    have ha_le : ∀ ν : Fin q, (a ν n : ℝ) ≤ (r ν n : ℝ) / 2 + 1 := fun ν ↦ by
      have h2 : 2 * (a ν n : ℝ) ≤ (r ν n : ℝ) + 1 :=
        by exact_mod_cast Nat.mul_div_le (r ν n + 1) 2
      linarith
    have hb_sum : (b n : ℝ) ≤ (∑ ν : Fin q, (r ν n : ℝ)) / 2 + (q : ℝ) := by
      dsimp only [b]
      push_cast
      calc (∑ ν : Fin q, (a ν n : ℝ))
          ≤ ∑ ν : Fin q, ((r ν n : ℝ) / 2 + 1) := Finset.sum_le_sum fun ν _ ↦ ha_le ν
        _ = (∑ ν : Fin q, (r ν n : ℝ)) / 2 + (q : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div]; simp
    linarith
  let x : ℕ → ℝ := fun n ↦ if n = 0 then 1 else (n : ℝ) / (2 : ℝ) ^ (b n)
  have hx_pos : ∀ n, 0 < x n := fun n ↦ by
    dsimp only [x]; split_ifs with hn
    · exact zero_lt_one
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn); positivity
  have hx_atTop : Filter.Tendsto x Filter.atTop Filter.atTop := by
    have hrpow_lim : Filter.Tendsto
        (fun n : ℕ ↦ ((2 : ℝ) ^ q)⁻¹ * (n : ℝ) ^ (1 - c / 2)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity)
        ((tendsto_rpow_atTop (by linarith : 0 < 1 - c / 2)).comp tendsto_natCast_atTop_atTop)
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hrpow_lim
    filter_upwards [hb_ev, Filter.eventually_ge_atTop 1] with n hbn hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn_ne : n ≠ 0 := by omega
    have h2pow_le : (2 : ℝ) ^ (b n) ≤ (2 : ℝ) ^ q * (n : ℝ) ^ (c / 2) := by
      calc (2 : ℝ) ^ (b n) = (2 : ℝ) ^ (b n : ℝ) := (Real.rpow_natCast 2 (b n)).symm
        _ ≤ (2 : ℝ) ^ ((c / 2) * Real.logb 2 (n : ℝ) + (q : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hbn
        _ = (2 : ℝ) ^ q * ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (c / 2) := by
            rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm (c / 2),
              Real.rpow_mul two_pos.le, mul_comm]
        _ = (2 : ℝ) ^ q * (n : ℝ) ^ (c / 2) := by rw [Real.rpow_logb two_pos (by norm_num) hn_pos]
    dsimp only [x]; simp only [hn_ne, ↓reduceIte]
    calc ((2 : ℝ) ^ q)⁻¹ * (n : ℝ) ^ (1 - c / 2)
        = (n : ℝ) / ((2 : ℝ) ^ q * (n : ℝ) ^ (c / 2)) := by
            rw [Real.rpow_sub hn_pos, Real.rpow_one]
            field_simp [(Real.rpow_pos_of_pos hn_pos (c / 2)).ne']
      _ ≤ (n : ℝ) / (2 : ℝ) ^ (b n) :=
          div_le_div_of_nonneg_left hn_pos.le (by positivity) h2pow_le
  obtain ⟨h, hh_had, hh_ge, hh_lim⟩ := exists_isHadamardOrder_tendsto_div_one hx_pos hx_atTop
  let ν₀ : Fin q := ⟨0, hq⟩
  let N : Fin q → ℕ → ℕ := fun ν n ↦ 2 ^ (a ν n) * if ν = ν₀ then h n else 1
  let T : ℕ → ℕ := fun n ↦ ∏ ν : Fin q, N ν n
  have hN_had : ∀ ν n, IsHadamardOrder (N ν n) := fun ν n ↦ by
    dsimp only [N]; split_ifs
    · exact (isHadamardOrder_two_pow (a ν n)).mul (hh_had n)
    · simpa using isHadamardOrder_two_pow (a ν n)
  have hN_rho : ∀ ν n, r ν n ≤ TauCeti.radonHurwitz (N ν n) := fun ν n ↦ by
    have hra : r ν n ≤ 2 * a ν n := by dsimp only [a]; omega
    refine hra.trans (two_mul_le_hurwitzRadon_two_pow_mul ?_)
    split_ifs
    · exact (hh_had n).pos
    · exact Nat.zero_lt_one
  have hT_eq : ∀ n, T n = 2 ^ (b n) * h n := fun n ↦ by
    dsimp only [T, N, b]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    simp [ν₀]
  have hT_ge : ∀ n, n ≤ T n := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.zero_le _
    · have hle : (n : ℝ) / (2 : ℝ) ^ (b n) ≤ (h n : ℝ) := by simpa [x, hn.ne'] using hh_ge n
      have hreal : (n : ℝ) ≤ (T n : ℝ) := by
        rw [hT_eq n]; push_cast
        exact ((div_le_iff₀ (by positivity)).mp hle).trans_eq (mul_comm _ _)
      exact_mod_cast hreal
  have hT_lim : Filter.Tendsto (fun n : ℕ ↦ (T n : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
    refine hh_lim.congr' ?_
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    have hpow_ne : ((2 : ℝ) ^ (b n)) ≠ 0 := by positivity
    rw [hT_eq n]; dsimp only [x]; simp only [hn, ↓reduceIte]; push_cast; field_simp [hpow_ne]
  have hexA : ∀ n : ℕ,
      ∃ C : MultilinearForm (q + 2) (higherDims (fun ν ↦ r ν n) (m n) n),
        IsUnimodularForm C ∧ (1 ≤ n → √(n : ℝ) ≤ ‖C‖ ∧ ‖C‖ ≤ √(T n : ℝ)) := fun n ↦ by
    by_cases hn1 : 1 ≤ n
    · obtain ⟨B, hB_uni, hB_norm⟩ :=
        exists_isUnimodularForm_higherDims_norm_eq_sqrt_prod
          (N := fun ν ↦ N ν n) (r := fun ν ↦ r ν n) (m := m n)
          (fun ν ↦ hN_had ν n) (fun ν ↦ hr ν n hn1) (fun ν ↦ hN_rho ν n)
          (hm n hn1).1 ((hm n hn1).2.trans (hT_ge n))
      obtain ⟨C, hC_uni, hC_lo, hC_hi⟩ :=
        exists_isUnimodularForm_higherDims_restrict_last
          (fun ν ↦ hr ν n hn1) (hm n hn1).1 hn1 (hT_ge n) hB_uni
      exact ⟨C, hC_uni, fun _ ↦ ⟨hC_lo, hC_hi.trans_eq hB_norm⟩⟩
    · obtain ⟨C, hC_uni, _⟩ :=
        exists_isUnimodularForm_norm_eq_kszLambdaMulti (higherDims (fun ν ↦ r ν n) (m n) n)
      exact ⟨C, hC_uni, fun h ↦ absurd h hn1⟩
  choose A hA_uni hA_bounds using hexA
  have hsqrt_lim : Filter.Tendsto (fun n : ℕ ↦ √((T n : ℝ) / (n : ℝ))) Filter.atTop (nhds 1) := by
    have h1 := (Real.continuous_sqrt.tendsto 1).comp hT_lim; rwa [Real.sqrt_one] at h1
  have hA_div_lim : Filter.Tendsto (fun n : ℕ ↦ ‖A n‖ / √(n : ℝ)) Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_lim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      exact (one_le_div (Real.sqrt_pos.mpr hn_pos)).mpr (hA_bounds n hn1).1
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      rw [Real.sqrt_div (Nat.cast_nonneg (T n))]
      exact div_le_div_of_nonneg_right (hA_bounds n hn1).2 (Real.sqrt_nonneg _)
  have hlam_div_lim : Filter.Tendsto
      (fun n : ℕ ↦ kszLambdaMulti (higherDims (fun ν ↦ r ν n) (m n) n) / √(n : ℝ))
      Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA_div_lim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlo : √(n : ℝ) ≤ kszLambdaMulti (higherDims (fun ν ↦ r ν n) (m n) n) := by
        simpa [higherDims_last] using
          sqrt_le_kszLambdaMulti (higherDims_pos (fun ν ↦ hr ν n hn1) (hm n hn1).1 hn1)
            (Fin.last (q + 1))
      exact (one_le_div (Real.sqrt_pos.mpr hn_pos)).mpr hlo
    · filter_upwards [Filter.eventually_ge_atTop 1] with n _
      exact div_le_div_of_nonneg_right (kszLambdaMulti_le_norm (hA_uni n)) (Real.sqrt_nonneg _)
  exact ⟨hlam_div_lim, A, hA_uni, fun n hn1 ↦ (hA_bounds n hn1).1, hA_div_lim⟩

/-- Square-case asymptotic optimality of the normalized higher-order KSZ constant ($q \ge 1$): if
$r_{\nu, n} > 0$ for $n \ge 1$ and $\limsup_{n \to \infty} (\sum_{\nu=1}^q r_{\nu, n}) / \log_2 n
< 2$, then $K_{q+2}(r_{1, n}, \dots, r_{q, n}; n) \to 1$. -/
theorem tendsto_kszKMulti_of_limsup_lt_two {q : ℕ} (hq : 0 < q) {r : Fin q → ℕ → ℕ}
    (hr : ∀ ν n, 1 ≤ n → 0 < r ν n)
    (hlim : Filter.limsup
      (fun n : ℕ ↦ (((∑ ν : Fin q, (r ν n : ℝ)) / Real.logb 2 (n : ℝ)) : EReal))
      Filter.atTop < 2) :
    Filter.Tendsto (fun n : ℕ ↦ kszKMulti (fun ν ↦ r ν n) n) Filter.atTop (nhds 1) :=
  (higher_order_asymptotic_construction hq hr (fun _ hn ↦ ⟨hn, le_rfl⟩) hlim).1.congr
    fun n ↦ (kszKMulti_def (fun ν ↦ r ν n) n).symm

/-- Logarithmic floor specialization ($q \ge 1$): for nonnegative slopes
$\alpha_1, \dots, \alpha_q \ge 0$ with $\sum_{\nu=1}^q \alpha_\nu < 2$ and any sequence $m_n$
satisfying $1 \le m_n \le n$ ($n \ge 1$),
$\Lambda_{q+2}(\max(1, \lfloor \alpha_1 \log_2 n \rfloor), \dots,
\max(1, \lfloor \alpha_q \log_2 n \rfloor), m_n, n) / \sqrt{n} \to 1$. -/
theorem tendsto_kszLambdaMulti_floor_logb_div_sqrt {q : ℕ} (hq : 0 < q)
    {α : Fin q → ℝ} (hα_nonneg : ∀ ν, 0 ≤ α ν) (hα_sum : ∑ ν : Fin q, α ν < 2)
    {m : ℕ → ℕ} (hm : ∀ n, 1 ≤ n → 1 ≤ m n ∧ m n ≤ n) :
    Filter.Tendsto
      (fun n : ℕ ↦
        kszLambdaMulti
          (higherDims (fun ν ↦ max 1 ⌊α ν * Real.logb 2 (n : ℝ)⌋₊) (m n) n) / √(n : ℝ))
      Filter.atTop (nhds 1) := by
  let r : Fin q → ℕ → ℕ := fun ν n ↦ max 1 ⌊α ν * Real.logb 2 (n : ℝ)⌋₊
  have hr_pos : ∀ ν n, 1 ≤ n → 0 < r ν n :=
    fun _ _ _ ↦ lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let s : ℝ := ∑ ν : Fin q, α ν
  let c : ℝ := (s + 2) / 2
  have hc2 : c < 2 := by dsimp only [c]; linarith [hα_sum]
  have hcs_pos : 0 < c - s := by dsimp only [c]; linarith [hα_sum]
  have hlogb_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop :=
    (Filter.Tendsto.const_mul_atTop (inv_pos.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr
      fun n ↦ by rw [Real.logb, div_eq_inv_mul]; rfl
  have hev_le : ∀ᶠ n : ℕ in Filter.atTop,
      (((∑ ν : Fin q, (r ν n : ℝ)) / Real.logb 2 (n : ℝ)) : EReal) ≤ (c : EReal) := by
    filter_upwards [hlogb_atTop.eventually_ge_atTop ((q : ℝ) / (c - s)),
      Filter.eventually_ge_atTop 2] with n hlog_ge hn2
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hq_le : (q : ℝ) ≤ (c - s) * Real.logb 2 (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_ge hcs_pos.le
      rwa [mul_div_cancel₀ _ hcs_pos.ne'] at hmul
    have hr_le : ∀ ν : Fin q, (r ν n : ℝ) ≤ 1 + α ν * Real.logb 2 (n : ℝ) := fun ν ↦ by
      have hmax : (r ν n : ℝ) ≤ 1 + (⌊α ν * Real.logb 2 (n : ℝ)⌋₊ : ℝ) := by
        dsimp only [r]
        exact_mod_cast (by omega : max 1 ⌊α ν * Real.logb 2 (n : ℝ)⌋₊ ≤
          1 + ⌊α ν * Real.logb 2 (n : ℝ)⌋₊)
      have hfl : (⌊α ν * Real.logb 2 (n : ℝ)⌋₊ : ℝ) ≤ α ν * Real.logb 2 (n : ℝ) :=
        Nat.floor_le (mul_nonneg (hα_nonneg ν) hlog_pos.le)
      linarith
    have hsum_le : (∑ ν : Fin q, (r ν n : ℝ)) ≤ c * Real.logb 2 (n : ℝ) := calc
      (∑ ν : Fin q, (r ν n : ℝ))
        ≤ ∑ ν : Fin q, (1 + α ν * Real.logb 2 (n : ℝ)) := Finset.sum_le_sum fun ν _ ↦ hr_le ν
      _ = (q : ℝ) + s * Real.logb 2 (n : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]; simp [s]
      _ ≤ (c - s) * Real.logb 2 (n : ℝ) + s * Real.logb 2 (n : ℝ) := by linarith [hq_le]
      _ = c * Real.logb 2 (n : ℝ) := by ring
    exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hlog_pos).mpr hsum_le)
  have hlim_lt : Filter.limsup
      (fun n : ℕ ↦ (((∑ ν : Fin q, (r ν n : ℝ)) / Real.logb 2 (n : ℝ)) : EReal))
      Filter.atTop < 2 :=
    (Filter.limsup_le_of_le (by isBoundedDefault) hev_le).trans_lt (EReal.coe_lt_coe_iff.mpr hc2)
  exact (higher_order_asymptotic_construction hq hr_pos hm hlim_lt).1

/-- Square-case logarithmic floor corollary ($q \ge 1$): for $\alpha_1, \dots, \alpha_q \ge 0$ with
$\sum_{\nu=1}^q \alpha_\nu < 2$,
$K_{q+2}(\max(1, \lfloor \alpha_1 \log_2 n \rfloor), \dots,
\max(1, \lfloor \alpha_q \log_2 n \rfloor); n) \to 1$. -/
theorem tendsto_kszKMulti_floor_logb {q : ℕ} (hq : 0 < q)
    {α : Fin q → ℝ} (hα_nonneg : ∀ ν, 0 ≤ α ν) (hα_sum : ∑ ν : Fin q, α ν < 2) :
    Filter.Tendsto
      (fun n : ℕ ↦ kszKMulti (fun ν ↦ max 1 ⌊α ν * Real.logb 2 (n : ℝ)⌋₊) n)
      Filter.atTop (nhds 1) :=
  (tendsto_kszLambdaMulti_floor_logb_div_sqrt hq hα_nonneg hα_sum
    (fun _ hn ↦ ⟨hn, le_rfl⟩)).congr fun n ↦ (kszKMulti_def _ n).symm

end HigherAsymptoticConstruction

end Papers.arxiv_2608_08246
