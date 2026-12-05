module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JungHo Lee, Edward H. Kennedy, "Minimax
   Rates for Learning Smooth Populations of Parameters", arXiv:2610.04135,
   https://arxiv.org/abs/2610.04135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.AlgebraicJackson
public import Papers.arxiv_2610_04135.BernsteinDurrmeyer
public import Papers.arxiv_2610_04135.Setup

import PaperLib.Analysis.OrthogonalPolynomials.LegendreAsymptotics
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Smooth Perturbation Framework, Legendre Block Bounds, and Derivative Interpolation

Formalizes the perturbation construction and analytic estimates of Section 3.1 and Appendices
(`\label{lem:legendre_block}`, `\eqref{eq:proof_tapered_legendre_derivative}`) of Lee and
Kennedy
(`arXiv:2610.04135`):

1. **Inverse-eigenvalue sum and optimal unit perturbation** (`invEigenSum`,
   `optimalUnitPerturbation`, `min_quadraticForm_unitPerturbation`): defines
   $S_m(u) = \sum_{k=0}^m \lambda_{t,k}^{-1}\phi_k(u)^2$ and proves via Derriennic's eigenbasis
   theorem (`bernsteinDurrmeyerOp_shiftedLegendreOrthonormal`) and Cauchy–Schwarz that
   $g^\star(q) = S_m(u)^{-1}\sum_{k=0}^m \lambda_{t,k}^{-1}\phi_k(u)\phi_k(q)$ minimizes
   $\langle g, \mathtt{BD}_t g \rangle_{L^2([0, 1])}$ over degree-$\le m$ polynomials with
   $g(u) = 1$, attaining minimum value $S_m(u)^{-1}$.
2. **Endpoint tapering polynomial** (`taperPoly`): defines $w_R(q) = (q(1-q)/(u(1-u)))^R$,
   proving $w_R(u) = 1$, uniform sup-norm bound $\{4\delta(1-\delta)\}^{-R}$ on $[0, 1]$ for
   $u \in [\delta, 1 - \delta]$, $L^2$-orthogonality $\int_0^1 w_R(q)\phi_k(q)\,dq = 0$ for
   $k > 2R$, and $\mathcal{B}_t(w_R\phi_k) = 0$ for $k > t + 2R$.
3. **Consecutive Legendre block bounds** (`indexBlock`, `exists_legendre_block_bounds`,
   `exists_shiftedLegendreOrthonormal_bound`): proves Lemma 2 that
   $\sum_{k \in J(a, w)} \phi_k(u)^2 \asymp w$ uniformly over $u \in [\delta, 1 - \delta]$,
   $a \ge 0$, and $w \ge W_0(\delta)$ via Szegő's interior asymptotic
   (`Polynomial.shiftedLegendreOrthonormal_asymptotic`), and deduces the uniform interior bound
   $|\phi_k(u)| \le C_\delta$.
4. **Bernstein–Durrmeyer inverse-eigenvalue ratio bounds**
   (`inv_bernsteinDurrmeyerEigenval_ratio_bounds`, `exp_le_inv_bernsteinDurrmeyerEigenval`,
   `inv_bernsteinDurrmeyerEigenval_le_exp`): proves Lemma 10
   controlling $\lambda_{t, m - \ell}^{-1} / \lambda_{t, m}^{-1}$ for $0 \le \ell \le m \le \rho t$.
5. **Tapered Legendre derivative bound and $C^s([0, 1])$ interpolation**
   (`exists_tapered_legendre_iteratedDeriv_bound`, `holderNormIcc_le_of_iteratedDeriv_bounds`,
   `contDiffOn_and_holder_of_iteratedDeriv_bounds`): proves
   `\eqref{eq:proof_tapered_legendre_derivative}`
   $\|(w_R\phi_k)^{(j)}\|_\infty \le C_{R, r, \delta} k^j$ for $0 \le j \le r + 1$ and $R \ge r + 2$
   via Leibniz's rule and Szegő's weighted Legendre derivative bound, together with the
   $C^s([0, 1])$ derivative-to-Hölder interpolation inequality.

## Main declarations

* `invEigenSum`, `invEigenSum_def`, `invEigenSum_nonneg`, `invEigenSum_mono`,
  `invEigenSum_ge_one`, `invEigenSum_pos`, `invEigenSum_antitone_left`
* `optimalUnitPerturbation`, `optimalUnitPerturbation_def`, `optimalUnitPerturbation_self`,
  `continuous_optimalUnitPerturbation`, `integral_mul_bernsteinDurrmeyerOp_legendreSum`,
  `min_quadraticForm_unitPerturbation`
* `taperPoly`, `taperPoly_def`, `taperPoly_self`, `taperPoly_nonneg`, `taperPoly_le_of_mem_Icc`,
  `continuous_taperPoly`, `contDiff_taperPoly`,
  `integral_taperPoly_mul_shiftedLegendreOrthonormal_eq_zero`,
  `binomialMixtureOp_taperPoly_mul_shiftedLegendreOrthonormal_eq_zero`
* `indexBlock`, `indexBlock_def`, `mem_indexBlock_iff`, `card_indexBlock`,
  `exists_legendre_block_bounds`, `exists_shiftedLegendreOrthonormal_bound`
* `inv_bernsteinDurrmeyerEigenval_ratio_bounds`, `exp_le_inv_bernsteinDurrmeyerEigenval`,
  `inv_bernsteinDurrmeyerEigenval_le_exp`
* `exists_tapered_legendre_iteratedDeriv_bound`, `holderNormIcc_le_of_iteratedDeriv_bounds`,
  `contDiffOn_and_holder_of_iteratedDeriv_bounds`

## Source correspondence

* `main.tex` (`arXiv:2610.04135`):
  - `\label{sec:shared_framework}`: `invEigenSum`, `optimalUnitPerturbation`,
    `min_quadraticForm_unitPerturbation`, `taperPoly`, `indexBlock`, and Lemma 2
    (`\label{lem:legendre_block}`, `exists_legendre_block_bounds`).
  - `\label{sec:proofs_shared_construction}`:
    proof of Lemma 2 and `exists_shiftedLegendreOrthonormal_bound`.
  - `\label{sec:proofs_statistical_lower_bound}`: Lemma 10
    (`inv_bernsteinDurrmeyerEigenval_ratio_bounds`), `exists_tapered_legendre_iteratedDeriv_bound`,
    and `holderNormIcc_le_of_iteratedDeriv_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial Real Set
open scoped BigOperators Nat

namespace Papers.arxiv_2610_04135

/-! ### Section 1: Inverse-Eigenvalue Sum and Optimal Unit Perturbation -/

section OptimalUnitPerturbation

/-- Inverse-eigenvalue sum $S_m(u) = \sum_{k=0}^m \lambda_{t,k}^{-1} \phi_k(u)^2$. -/
def invEigenSum (t m : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    (bernsteinDurrmeyerEigenval t k)⁻¹ * (Polynomial.shiftedLegendreOrthonormal k u) ^ 2

/-- Definitional unfolding of `invEigenSum`. -/
lemma invEigenSum_def (t m : ℕ) (u : ℝ) :
    invEigenSum t m u =
      ∑ k ∈ Finset.range (m + 1),
        (bernsteinDurrmeyerEigenval t k)⁻¹ *
          (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := rfl

/-- Nonnegativity of `invEigenSum t m u`. -/
theorem invEigenSum_nonneg (t m : ℕ) (u : ℝ) : 0 ≤ invEigenSum t m u :=
  Finset.sum_nonneg fun k _ ↦
    mul_nonneg (inv_nonneg.mpr (bernsteinDurrmeyerEigenval_nonneg t k)) (sq_nonneg _)

/-- Monotonicity of `m ↦ invEigenSum t m u`. -/
theorem invEigenSum_mono (t : ℕ) (u : ℝ) : Monotone (fun m ↦ invEigenSum t m u) := fun _ _ hm ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm)) fun k _ _ ↦
    mul_nonneg (inv_nonneg.mpr (bernsteinDurrmeyerEigenval_nonneg t k)) (sq_nonneg _)

/-- Lower bound `1 ≤ invEigenSum t m u` from the $k = 0$ mode ($\lambda_{t,0} = 1$,
$\phi_0(u) = 1$). -/
theorem invEigenSum_ge_one (t m : ℕ) (u : ℝ) : 1 ≤ invEigenSum t m u := by
  have h0 : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
  have hterm : (bernsteinDurrmeyerEigenval t 0)⁻¹ *
      (Polynomial.shiftedLegendreOrthonormal 0 u) ^ 2 = 1 := by simp
  rw [invEigenSum_def, ← hterm]
  exact Finset.single_le_sum (f := fun k ↦ (bernsteinDurrmeyerEigenval t k)⁻¹ *
    (Polynomial.shiftedLegendreOrthonormal k u) ^ 2)
    (fun k _ ↦ mul_nonneg (inv_nonneg.mpr (bernsteinDurrmeyerEigenval_nonneg t k))
      (sq_nonneg _)) h0

/-- Strict positivity `0 < invEigenSum t m u`. -/
theorem invEigenSum_pos (t m : ℕ) (u : ℝ) : 0 < invEigenSum t m u :=
  lt_of_lt_of_le zero_lt_one (invEigenSum_ge_one t m u)

/-- Antitonicity of `t ↦ invEigenSum t m u` for `m ≤ t₁ ≤ t₂`. -/
theorem invEigenSum_antitone_left {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {m : ℕ} (hm : m ≤ t₁) (u : ℝ) :
    invEigenSum t₂ m u ≤ invEigenSum t₁ m u := by
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkt₁ : k ≤ t₁ := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hm
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (bernsteinDurrmeyerEigenval_pos hkt₁)
      (bernsteinDurrmeyerEigenval_mono_left ht k)) (sq_nonneg _)

/-- Optimal degree-$\le m$ unit perturbation at `u`:
$g^\star(q) = S_m(u)^{-1} \sum_{k=0}^m \lambda_{t,k}^{-1}\phi_k(u)\phi_k(q)$. -/
def optimalUnitPerturbation (t m : ℕ) (u q : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (m + 1),
    (bernsteinDurrmeyerEigenval t k)⁻¹ *
      Polynomial.shiftedLegendreOrthonormal k u *
      Polynomial.shiftedLegendreOrthonormal k q) / invEigenSum t m u

/-- Definitional unfolding of `optimalUnitPerturbation`. -/
lemma optimalUnitPerturbation_def (t m : ℕ) (u q : ℝ) :
    optimalUnitPerturbation t m u q =
      (∑ k ∈ Finset.range (m + 1),
        (bernsteinDurrmeyerEigenval t k)⁻¹ *
          Polynomial.shiftedLegendreOrthonormal k u *
          Polynomial.shiftedLegendreOrthonormal k q) / invEigenSum t m u := rfl

/-- Normalization `optimalUnitPerturbation t m u u = 1`. -/
theorem optimalUnitPerturbation_self (t m : ℕ) (u : ℝ) :
    optimalUnitPerturbation t m u u = 1 := by
  rw [optimalUnitPerturbation_def, invEigenSum_def]
  have hnum :
      (∑ k ∈ Finset.range (m + 1), (bernsteinDurrmeyerEigenval t k)⁻¹ *
        Polynomial.shiftedLegendreOrthonormal k u * Polynomial.shiftedLegendreOrthonormal k u) =
      ∑ k ∈ Finset.range (m + 1), (bernsteinDurrmeyerEigenval t k)⁻¹ *
        (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hnum]
  exact div_self (invEigenSum_pos t m u).ne'

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `optimalUnitPerturbation t m u`. -/
@[fun_prop]
theorem continuous_optimalUnitPerturbation (t m : ℕ) (u : ℝ) :
    Continuous (optimalUnitPerturbation t m u) := by
  rw [funext (optimalUnitPerturbation_def t m u)]
  exact (continuous_finset_sum_real _ _ fun k _ ↦
    continuous_const.mul (Polynomial.continuous_shiftedLegendreOrthonormal k)).div_const _

private lemma bernsteinDurrmeyerOp_legendreSum (t m : ℕ) (a : ℕ → ℝ) (q : ℝ) :
    bernsteinDurrmeyerOp t
        (fun x ↦ ∑ k ∈ Finset.range (m + 1), a k * Polynomial.shiftedLegendreOrthonormal k x) q =
      ∑ k ∈ Finset.range (m + 1),
        a k * bernsteinDurrmeyerEigenval t k *
          Polynomial.shiftedLegendreOrthonormal k q := by
  have hsum :
      ∀ n : ℕ,
        bernsteinDurrmeyerOp t
            (fun x ↦ ∑ k ∈ Finset.range n, a k * Polynomial.shiftedLegendreOrthonormal k x) q =
          ∑ k ∈ Finset.range n,
            a k * bernsteinDurrmeyerEigenval t k *
              Polynomial.shiftedLegendreOrthonormal k q := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hfn :
          (fun x ↦ ∑ k ∈ Finset.range (n + 1), a k * Polynomial.shiftedLegendreOrthonormal k x) =
            (fun x ↦ ∑ k ∈ Finset.range n, a k * Polynomial.shiftedLegendreOrthonormal k x) +
              (a n • Polynomial.shiftedLegendreOrthonormal n) := by
        ext x; rw [Finset.sum_range_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hint1 :
          IntervalIntegrable
            (fun x ↦ ∑ k ∈ Finset.range n, a k * Polynomial.shiftedLegendreOrthonormal k x)
            volume 0 1 :=
        (continuous_finset_sum_real _ _ fun k _ ↦
          continuous_const.mul
            (Polynomial.continuous_shiftedLegendreOrthonormal k)).intervalIntegrable 0 1
      have hint2 :
          IntervalIntegrable (a n • Polynomial.shiftedLegendreOrthonormal n) volume 0 1 :=
        (continuous_const.mul
          (Polynomial.continuous_shiftedLegendreOrthonormal n)).intervalIntegrable 0 1
      rw [hfn, bernsteinDurrmeyerOp_add t hint1 hint2 q, ih,
        bernsteinDurrmeyerOp_smul,
        bernsteinDurrmeyerOp_shiftedLegendreOrthonormal, Finset.sum_range_succ]
      ring
  exact hsum (m + 1)

/-- Diagonalized quadratic form $\langle g, \mathtt{BD}_t g \rangle_{L^2([0, 1])} =
\sum_{k=0}^m \lambda_{t,k} a_k^2$ for $g = \sum_{k=0}^m a_k \phi_k$. -/
theorem integral_mul_bernsteinDurrmeyerOp_legendreSum (t m : ℕ) (a : ℕ → ℝ) :
    (∫ q in (0 : ℝ)..1,
      (∑ k ∈ Finset.range (m + 1), a k * Polynomial.shiftedLegendreOrthonormal k q) *
        bernsteinDurrmeyerOp t
          (fun x ↦ ∑ k ∈ Finset.range (m + 1), a k * Polynomial.shiftedLegendreOrthonormal k x)
          q) =
      ∑ k ∈ Finset.range (m + 1), bernsteinDurrmeyerEigenval t k * (a k) ^ 2 := by
  simp_rw [bernsteinDurrmeyerOp_legendreSum]
  have hint_prod :
      ∀ j ∈ Finset.range (m + 1),
        IntervalIntegrable
          (fun q ↦ (a j * Polynomial.shiftedLegendreOrthonormal j q) *
            ∑ k ∈ Finset.range (m + 1),
              a k * bernsteinDurrmeyerEigenval t k *
                Polynomial.shiftedLegendreOrthonormal k q)
          volume 0 1 := fun j _ ↦
    ((continuous_const.mul (Polynomial.continuous_shiftedLegendreOrthonormal j)).mul
      (continuous_finset_sum_real _ _ fun k _ ↦
        continuous_const.mul
          (Polynomial.continuous_shiftedLegendreOrthonormal k))).intervalIntegrable 0 1
  have hrew :
      (fun q ↦ (∑ j ∈ Finset.range (m + 1), a j * Polynomial.shiftedLegendreOrthonormal j q) *
        ∑ k ∈ Finset.range (m + 1),
          a k * bernsteinDurrmeyerEigenval t k *
            Polynomial.shiftedLegendreOrthonormal k q) =
      fun q ↦ ∑ j ∈ Finset.range (m + 1),
        (a j * Polynomial.shiftedLegendreOrthonormal j q) *
          ∑ k ∈ Finset.range (m + 1),
            a k * bernsteinDurrmeyerEigenval t k *
              Polynomial.shiftedLegendreOrthonormal k q := by
    ext q
    rw [Finset.sum_mul]
  rw [hrew, intervalIntegral.integral_finsetSum hint_prod]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hint_inner :
      ∀ k ∈ Finset.range (m + 1),
        IntervalIntegrable
          (fun q ↦ (a j * Polynomial.shiftedLegendreOrthonormal j q) *
            (a k * bernsteinDurrmeyerEigenval t k *
              Polynomial.shiftedLegendreOrthonormal k q))
          volume 0 1 := fun k _ ↦
    ((continuous_const.mul (Polynomial.continuous_shiftedLegendreOrthonormal j)).mul
      (continuous_const.mul
        (Polynomial.continuous_shiftedLegendreOrthonormal k))).intervalIntegrable 0 1
  have hinner :
      (fun q ↦ (a j * Polynomial.shiftedLegendreOrthonormal j q) *
        ∑ k ∈ Finset.range (m + 1),
          a k * bernsteinDurrmeyerEigenval t k *
            Polynomial.shiftedLegendreOrthonormal k q) =
      fun q ↦ ∑ k ∈ Finset.range (m + 1),
        (a j * Polynomial.shiftedLegendreOrthonormal j q) *
          (a k * bernsteinDurrmeyerEigenval t k *
            Polynomial.shiftedLegendreOrthonormal k q) := by
    ext q
    rw [Finset.mul_sum]
  rw [hinner, intervalIntegral.integral_finsetSum hint_inner]
  have horth :
      ∀ k ∈ Finset.range (m + 1),
        (∫ q in (0 : ℝ)..1,
          (a j * Polynomial.shiftedLegendreOrthonormal j q) *
            (a k * bernsteinDurrmeyerEigenval t k *
              Polynomial.shiftedLegendreOrthonormal k q)) =
          if j = k then bernsteinDurrmeyerEigenval t j * (a j) ^ 2 else 0 := by
    intro k _
    have hfactor :
        (fun q ↦ (a j * Polynomial.shiftedLegendreOrthonormal j q) *
          (a k * bernsteinDurrmeyerEigenval t k *
            Polynomial.shiftedLegendreOrthonormal k q)) =
        fun q ↦ (a j * a k * bernsteinDurrmeyerEigenval t k) *
          (Polynomial.shiftedLegendreOrthonormal j q *
            Polynomial.shiftedLegendreOrthonormal k q) := by
      ext q
      ring
    rw [hfactor, intervalIntegral.integral_const_mul,
      Polynomial.integral_shiftedLegendreOrthonormal_mul]
    split_ifs with hjk
    · subst hjk
      ring
    · simp
  rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq (Finset.range (m + 1)) j,
    ite_eq_left_iff.mpr fun h ↦ absurd hj h]

/-- **Optimality of $g^\star$**: for $m \le t$,
$\langle g^\star, \mathtt{BD}_t g^\star \rangle_{L^2} = S_m(u)^{-1}$, and every
$g = \sum_{k=0}^m a_k \phi_k$ with $g(u) = 1$ satisfies
$S_m(u)^{-1} \le \langle g, \mathtt{BD}_t g \rangle_{L^2}$. -/
theorem min_quadraticForm_unitPerturbation {t m : ℕ} (hm : m ≤ t) (u : ℝ) :
    (∫ q in (0 : ℝ)..1,
      optimalUnitPerturbation t m u q *
        bernsteinDurrmeyerOp t (optimalUnitPerturbation t m u) q) =
      (invEigenSum t m u)⁻¹ ∧
    ∀ (a : ℕ → ℝ) (g : ℝ → ℝ),
      (∀ q, g q = ∑ k ∈ Finset.range (m + 1), a k * Polynomial.shiftedLegendreOrthonormal k q) →
      g u = 1 →
      (invEigenSum t m u)⁻¹ ≤
        ∫ q in (0 : ℝ)..1, g q * bernsteinDurrmeyerOp t g q := by
  constructor
  · let aStar : ℕ → ℝ := fun k ↦
      (bernsteinDurrmeyerEigenval t k)⁻¹ *
        Polynomial.shiftedLegendreOrthonormal k u / invEigenSum t m u
    have hgStar :
        optimalUnitPerturbation t m u =
          fun q ↦ ∑ k ∈ Finset.range (m + 1),
            aStar k * Polynomial.shiftedLegendreOrthonormal k q := by
      ext q
      rw [optimalUnitPerturbation_def, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [aStar]
      ring
    rw [hgStar, integral_mul_bernsteinDurrmeyerOp_legendreSum]
    have hS_ne : invEigenSum t m u ≠ 0 := (invEigenSum_pos t m u).ne'
    have hsum :
        (∑ k ∈ Finset.range (m + 1),
          bernsteinDurrmeyerEigenval t k * (aStar k) ^ 2) =
          (∑ k ∈ Finset.range (m + 1),
            (bernsteinDurrmeyerEigenval t k)⁻¹ *
              (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) /
            (invEigenSum t m u) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkt : k ≤ t := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hm
      have hlam_ne : bernsteinDurrmeyerEigenval t k ≠ 0 :=
        (bernsteinDurrmeyerEigenval_pos hkt).ne'
      dsimp only [aStar]
      field_simp [hlam_ne, hS_ne]
    rw [hsum, ← invEigenSum_def, sq, div_self_mul_self']
  · intro a g hg hgu
    have hg_eq :
        g = fun q ↦ ∑ k ∈ Finset.range (m + 1), a k * Polynomial.shiftedLegendreOrthonormal k q :=
      funext hg
    rw [hg_eq, integral_mul_bernsteinDurrmeyerOp_legendreSum]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (m + 1))
      (fun k ↦ Real.sqrt (bernsteinDurrmeyerEigenval t k) * a k)
      (fun k ↦ (Real.sqrt (bernsteinDurrmeyerEigenval t k))⁻¹ *
        Polynomial.shiftedLegendreOrthonormal k u)
    have hprod :
        ∀ k ∈ Finset.range (m + 1),
          (Real.sqrt (bernsteinDurrmeyerEigenval t k) * a k) *
            ((Real.sqrt (bernsteinDurrmeyerEigenval t k))⁻¹ *
              Polynomial.shiftedLegendreOrthonormal k u) =
            a k * Polynomial.shiftedLegendreOrthonormal k u := by
      intro k hk
      have hkt : k ≤ t := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hm
      have hsqrt_ne : Real.sqrt (bernsteinDurrmeyerEigenval t k) ≠ 0 :=
        (Real.sqrt_pos.mpr (bernsteinDurrmeyerEigenval_pos hkt)).ne'
      field_simp [hsqrt_ne]
    have hsq1 :
        ∀ k ∈ Finset.range (m + 1),
          (Real.sqrt (bernsteinDurrmeyerEigenval t k) * a k) ^ 2 =
            bernsteinDurrmeyerEigenval t k * (a k) ^ 2 := fun k _ ↦ by
      rw [mul_pow, Real.sq_sqrt (bernsteinDurrmeyerEigenval_nonneg t k)]
    have hsq2 :
        ∀ k ∈ Finset.range (m + 1),
          ((Real.sqrt (bernsteinDurrmeyerEigenval t k))⁻¹ *
            Polynomial.shiftedLegendreOrthonormal k u) ^ 2 =
            (bernsteinDurrmeyerEigenval t k)⁻¹ *
              (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := fun k _ ↦ by
      rw [mul_pow, inv_pow, Real.sq_sqrt (bernsteinDurrmeyerEigenval_nonneg t k)]
    rw [Finset.sum_congr rfl hprod, ← hg u, hgu, one_pow,
      Finset.sum_congr rfl hsq1, Finset.sum_congr rfl hsq2, ← invEigenSum_def] at hcs
    have hQ_pos : 0 < ∑ k ∈ Finset.range (m + 1),
        bernsteinDurrmeyerEigenval t k * (a k) ^ 2 :=
      pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hcs) (invEigenSum_pos t m u).le
    rw [inv_le_iff_one_le_mul₀ (invEigenSum_pos t m u)]
    exact hcs

end OptimalUnitPerturbation

/-! ### Section 2: Endpoint Tapering Polynomial `taperPoly` -/

section TaperPolynomial

/-- Endpoint tapering polynomial $w_R(q) = \{q(1 - q) / (u(1 - u))\}^R$. -/
def taperPoly (R : ℕ) (u q : ℝ) : ℝ :=
  ((q * (1 - q)) / (u * (1 - u))) ^ R

/-- Definitional unfolding of `taperPoly`. -/
lemma taperPoly_def (R : ℕ) (u q : ℝ) :
    taperPoly R u q = ((q * (1 - q)) / (u * (1 - u))) ^ R := rfl

/-- Normalization `taperPoly R u u = 1` for `u ∈ (0, 1)`. -/
theorem taperPoly_self {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (R : ℕ) :
    taperPoly R u u = 1 := by
  have hden : u * (1 - u) ≠ 0 := mul_ne_zero hu0.ne' (sub_pos.mpr hu1).ne'
  rw [taperPoly_def, div_self hden, one_pow]

/-- Nonnegativity of `taperPoly R u q` for `u, q ∈ [0, 1]`. -/
theorem taperPoly_nonneg {u q : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (R : ℕ) : 0 ≤ taperPoly R u q := by
  rw [taperPoly_def]
  exact pow_nonneg
    (div_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hq.2)) (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))) R

/-- Uniform sup-norm bound $w_R(q) \le \{4\delta(1 - \delta)\}^{-R}$ for
$u \in [\delta, 1 - \delta]$ and $q \in [0, 1]$. -/
theorem taperPoly_le_of_mem_Icc {δ u q : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hu : u ∈ Set.Icc δ (1 - δ)) (hq : q ∈ Set.Icc (0 : ℝ) 1) (R : ℕ) :
    taperPoly R u q ≤ (4 * δ * (1 - δ))⁻¹ ^ R := by
  rw [taperPoly_def]
  have hδ1 : 0 < 1 - δ := by linarith [hδ.2]
  have hden_pos : 0 < δ * (1 - δ) := mul_pos hδ.1 hδ1
  have hu_ge : δ * (1 - δ) ≤ u * (1 - u) := by
    have hdiff : 0 ≤ (u - δ) * (1 - δ - u) :=
      mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2)
    nlinarith
  have hnum_le : q * (1 - q) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (q - 1 / 2)]
  have hratio_nn : 0 ≤ (q * (1 - q)) / (u * (1 - u)) :=
    div_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hq.2)) (le_trans hden_pos.le hu_ge)
  have hratio_le : (q * (1 - q)) / (u * (1 - u)) ≤ (4 * δ * (1 - δ))⁻¹ := by
    calc (q * (1 - q)) / (u * (1 - u))
        ≤ (1 / 4) / (δ * (1 - δ)) :=
          div_le_div₀ (by norm_num) hnum_le hden_pos hu_ge
      _ = (4 * δ * (1 - δ))⁻¹ := by
          field_simp [hδ.1.ne', hδ1.ne']
  exact pow_le_pow_left₀ hratio_nn hratio_le R

/-- Continuity of `taperPoly R u`. -/
@[fun_prop]
theorem continuous_taperPoly (R : ℕ) (u : ℝ) : Continuous (taperPoly R u) := by
  rw [funext (taperPoly_def R u)]; fun_prop

/-- Smoothness `ContDiff ℝ n (taperPoly R u)` for every order `n : ℕ∞`. -/
theorem contDiff_taperPoly (R : ℕ) (u : ℝ) (n : ℕ∞) : ContDiff ℝ n (taperPoly R u) := by
  rw [funext (taperPoly_def R u)]; fun_prop

private def taperPolyX (R : ℕ) (u : ℝ) : ℝ[X] :=
  C ((u * (1 - u))⁻¹ ^ R) * (X * (1 - X)) ^ R

private lemma eval_taperPolyX (R : ℕ) (u q : ℝ) :
    (taperPolyX R u).eval q = taperPoly R u q := by
  simp [taperPolyX, taperPoly_def, div_eq_mul_inv, mul_pow, mul_comm]

private lemma degree_taperPolyX_le (R : ℕ) (u : ℝ) :
    (taperPolyX R u).degree ≤ ((2 * R : ℕ) : WithBot ℕ) := by
  rw [taperPolyX]
  refine (degree_mul_le _ _).trans ((add_le_add degree_C_le (degree_pow_le _ R)).trans ?_)
  have hquad : (X * (1 - X) : ℝ[X]).degree ≤ (2 : WithBot ℕ) := by
    refine (degree_mul_le _ _).trans ?_
    have hsub : (1 - X : ℝ[X]).degree ≤ (1 : WithBot ℕ) :=
      (degree_sub_le 1 X).trans (by simp)
    exact (add_le_add (degree_X_le) hsub).trans (by norm_num)
  rw [zero_add]
  exact (nsmul_le_nsmul_right hquad R).trans_eq (by
    rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_comm])

private lemma integral_eval_mul_taperPoly_mul_shiftedLegendreOrthonormal_eq_zero
    {t R k : ℕ} (hk : t + 2 * R < k) (u : ℝ) {p : ℝ[X]} (hp : p.degree ≤ (t : WithBot ℕ)) :
    ∫ q in (0 : ℝ)..1,
      p.eval q * (taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q) = 0 := by
  let Q : ℝ[X] := p * taperPolyX R u
  have hQ_deg : Q.degree < (k : WithBot ℕ) := by
    refine (degree_mul_le _ _).trans_lt ?_
    calc p.degree + (taperPolyX R u).degree
        ≤ (t : WithBot ℕ) + ((2 * R : ℕ) : WithBot ℕ) :=
          add_le_add hp (degree_taperPolyX_le R u)
      _ = ((t + 2 * R : ℕ) : WithBot ℕ) := by norm_cast
      _ < (k : WithBot ℕ) := WithBot.coe_lt_coe.mpr hk
  obtain ⟨c, hc⟩ := Polynomial.exists_eq_sum_shiftedLegendreOrthonormal hQ_deg
  have hfn :
      (fun q ↦ p.eval q * (taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q)) =
      fun q ↦ ∑ j ∈ Finset.range k,
        c j * (Polynomial.shiftedLegendreOrthonormal j q *
          Polynomial.shiftedLegendreOrthonormal k q) := by
    ext q
    have hQ_eval : Q.eval q = p.eval q * taperPoly R u q := by
      simp [Q, eval_taperPolyX]
    rw [← mul_assoc, ← hQ_eval, hc q, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint :
      ∀ j ∈ Finset.range k,
        IntervalIntegrable
          (fun q ↦ c j * (Polynomial.shiftedLegendreOrthonormal j q *
            Polynomial.shiftedLegendreOrthonormal k q))
          volume 0 1 := fun j _ ↦
    (continuous_const.mul ((Polynomial.continuous_shiftedLegendreOrthonormal j).mul
      (Polynomial.continuous_shiftedLegendreOrthonormal k))).intervalIntegrable 0 1
  rw [hfn, intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [intervalIntegral.integral_const_mul, Polynomial.integral_shiftedLegendreOrthonormal_mul,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_range.mp hj).ne, mul_zero]

/-- Legendre orthogonality $\int_0^1 w_R(q) \phi_k(q)\,dq = 0$ whenever $2R < k$. -/
theorem integral_taperPoly_mul_shiftedLegendreOrthonormal_eq_zero
    {R k : ℕ} (hk : 2 * R < k) (u : ℝ) :
    ∫ q in (0 : ℝ)..1, taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q = 0 := by
  simpa using integral_eval_mul_taperPoly_mul_shiftedLegendreOrthonormal_eq_zero
    (t := 0) (by omega : 0 + 2 * R < k) u (p := 1) (by simp)

/-- Binomial-mixture annihilation $\mathcal{B}_t(w_R \phi_k)(x) = 0$ whenever $t + 2R < k$. -/
theorem binomialMixtureOp_taperPoly_mul_shiftedLegendreOrthonormal_eq_zero
    {t R k : ℕ} (hk : t + 2 * R < k) (u : ℝ) (x : ℕ) :
    binomialMixtureOp t
      (fun q ↦ taperPoly R u q * Polynomial.shiftedLegendreOrthonormal k q) x = 0 :=
  binomialMixtureOp_eq_zero_of_orthogonal fun _ hp ↦
    integral_eval_mul_taperPoly_mul_shiftedLegendreOrthonormal_eq_zero hk u hp

end TaperPolynomial

/-! ### Section 3: Consecutive Legendre Blocks and Lemma 2 -/

section LegendreBlocks

/-- Consecutive index block $J(a, w) = \{a + 1, \dots, a + w\}$. -/
def indexBlock (a w : ℕ) : Finset ℕ := Finset.Icc (a + 1) (a + w)

/-- Definitional unfolding of `indexBlock`. -/
lemma indexBlock_def (a w : ℕ) : indexBlock a w = Finset.Icc (a + 1) (a + w) := rfl

/-- Membership characterization for `indexBlock`. -/
@[simp, grind =]
theorem mem_indexBlock_iff (a w k : ℕ) : k ∈ indexBlock a w ↔ a + 1 ≤ k ∧ k ≤ a + w :=
  Finset.mem_Icc

/-- Cardinality `(indexBlock a w).card = w`. -/
@[simp, grind =]
theorem card_indexBlock (a w : ℕ) : (indexBlock a w).card = w := by
  rw [indexBlock_def, Nat.card_Icc]; omega

private lemma sum_range_inv_succ_sq_le (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ ^ 2 ≤ 2 := by
  have h_induction :
      ∀ n : ℕ,
        ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1)⁻¹ ^ 2 ≤ 2 - ((n : ℝ) + 1)⁻¹ := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih' =>
      rw [Finset.sum_range_succ]
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hstep : (((n + 1 : ℕ) : ℝ) + 1)⁻¹ ^ 2 ≤ ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ := by
        rw [inv_sub_inv hn1.ne' hn2.ne', sq, ← mul_inv, ← one_div,
          show ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 by ring]
        push_cast
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        nlinarith
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
      rw [hcast] at hstep ⊢
      linarith
  cases N with
  | zero => simp
  | succ m => exact (h_induction m).trans (sub_le_self 2 (by positivity))

private lemma norm_geom_sum_exp_two_mul_I_le (θ : ℝ) (hsin : 0 < Real.sin θ) (w : ℕ) :
    ‖∑ j ∈ Finset.range w, (Complex.exp (2 * Complex.I * (θ : ℂ))) ^ j‖ ≤ 1 / Real.sin θ := by
  let z : ℂ := Complex.exp (2 * Complex.I * (θ : ℂ))
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]
    rw [show 2 * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hgeom : (∑ j ∈ Finset.range w, z ^ j) * (z - 1) = z ^ w - 1 := by
    induction w with
    | zero => simp
    | succ w ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hnorm_mul : ‖∑ j ∈ Finset.range w, z ^ j‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    calc ‖z ^ w - 1‖ ≤ ‖z ^ w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num
  have hdiff : z - 1 =
      Complex.exp (Complex.I * (θ : ℂ)) * (((2 * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
    have he1 : z = Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) := by
      dsimp only [z]; rw [← Complex.exp_add]; congr 1; ring
    have he0 :
        (1 : ℂ) = Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hsin_c :
        Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ))) =
          ((2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm Complex.I (θ : ℂ), ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg]
      push_cast; ring
    rw [he1, he0, ← mul_sub, hsin_c]
  have hdiff_norm : ‖z - 1‖ = 2 * Real.sin θ := by
    have h2sin : 0 < 2 * Real.sin θ := by positivity
    rw [hdiff, norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2sin, Complex.norm_I, mul_one]
  rw [hdiff_norm] at hnorm_mul
  rw [le_div_iff₀ hsin]
  linarith

private lemma abs_sum_indexBlock_cos_sq_sub_half_le (θ : ℝ) (hsin : 0 < Real.sin θ) (a w : ℕ) :
    |∑ k ∈ indexBlock a w, (Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)) ^ 2 - (w : ℝ) / 2| ≤
      1 / (2 * Real.sin θ) := by
  let z : ℂ := Complex.exp (2 * Complex.I * (θ : ℂ))
  let ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hcos_eq :
      ∀ k : ℕ,
        (Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)) ^ 2 =
          1 / 2 + (1 / 2) * (ζ * z ^ k).im := by
    intro k
    have h1 :
        (Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)) ^ 2 =
          1 / 2 + (1 / 2) * Real.sin ((2 * (k : ℝ) + 1) * θ) := by
      have hsq := Real.cos_sq (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)
      have harg : 2 * (((k : ℝ) + 1 / 2) * θ - Real.pi / 4) =
          (2 * (k : ℝ) + 1) * θ - Real.pi / 2 := by ring
      rw [harg, Real.cos_sub_pi_div_two] at hsq
      linarith
    have h2 : (ζ * z ^ k).im = Real.sin ((2 * (k : ℝ) + 1) * θ) := by
      have hexp :
          ζ * z ^ k = Complex.exp ((((2 * (k : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I) := by
        dsimp only [ζ, z]
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hexp, Complex.exp_ofReal_mul_I_im]
    rw [h1, h2]
  have hsum_rew :
      ∑ k ∈ indexBlock a w, (Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)) ^ 2 - (w : ℝ) / 2 =
        (1 / 2) * (ζ * z ^ (a + 1) * ∑ j ∈ Finset.range w, z ^ j).im := by
    simp_rw [hcos_eq]
    rw [Finset.sum_add_distrib, Finset.sum_const, card_indexBlock, nsmul_eq_mul,
      ← Finset.mul_sum, ← Complex.im_sum]
    have hshift :
        ∑ k ∈ indexBlock a w, ζ * z ^ k =
          ζ * z ^ (a + 1) * ∑ j ∈ Finset.range w, z ^ j := by
      rw [indexBlock_def, ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
        show a + w + 1 = (a + 1) + w by omega,
        Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]; ring
    rw [hshift]; ring
  rw [hsum_rew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have him :
      |(ζ * z ^ (a + 1) * ∑ j ∈ Finset.range w, z ^ j).im| ≤
        ‖∑ j ∈ Finset.range w, z ^ j‖ := by
    refine (Complex.abs_im_le_norm _).trans_eq ?_
    have hζ : ‖ζ‖ = 1 := by
      dsimp only [ζ]
      rw [mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
    have hz : ‖z‖ = 1 := by
      dsimp only [z]
      rw [show 2 * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hζ, norm_pow, hz, one_pow, one_mul, one_mul]
  calc (1 / 2) * |(ζ * z ^ (a + 1) * ∑ j ∈ Finset.range w, z ^ j).im|
      ≤ (1 / 2) * ‖∑ j ∈ Finset.range w, z ^ j‖ :=
        mul_le_mul_of_nonneg_left him (by norm_num)
    _ ≤ (1 / 2) * (1 / Real.sin θ) :=
        mul_le_mul_of_nonneg_left (norm_geom_sum_exp_two_mul_I_le θ hsin w) (by norm_num)
    _ = 1 / (2 * Real.sin θ) := by ring

/-- **Lemma 2**: for every $\delta \in (0, 1/2)$, there exist
$W_0 \ge 1$ and $0 < c \le C$ such that uniformly over $u \in [\delta, 1 - \delta]$,
$a \in \mathbb{N}$, and $w \ge W_0$,
$c w \le \sum_{k \in J(a, w)} \phi_k(u)^2 \le C w$. -/
theorem exists_legendre_block_bounds {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ (W₀ : ℕ) (c C : ℝ), 1 ≤ W₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ u ∈ Set.Icc δ (1 - δ), ∀ a w : ℕ, W₀ ≤ w →
        c * (w : ℝ) ≤ ∑ k ∈ indexBlock a w, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 ∧
        ∑ k ∈ indexBlock a w, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 ≤ C * (w : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Polynomial.shiftedLegendreOrthonormal_asymptotic hδ
  have hδ1 : 0 < 1 - δ := by linarith [hδ.2]
  let s₀ : ℝ := 2 * Real.sqrt (δ * (1 - δ))
  have hs₀_pos : 0 < s₀ := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hδ.1 hδ1))
  let C_rem : ℝ := 2 * C₀ ^ 2
  let C_shift : ℝ := 1 / (Real.pi * s₀ ^ 2) + C_rem
  let W₀ : ℕ := max 1 (Nat.ceil (2 * Real.pi * C_shift))
  let c : ℝ := 1 / (2 * Real.pi)
  let C : ℝ := 4 / (Real.pi * s₀) + 4 / (Real.pi * s₀ ^ 2) + 2 * C_rem + 1
  refine ⟨W₀, c, C, le_max_left 1 _, by positivity, by positivity, fun u hu a w hw ↦ ?_⟩
  have hw1 : (1 : ℝ) ≤ (w : ℝ) := by
    exact_mod_cast (le_max_left 1 _).trans hw
  let θ : ℝ := Real.arccos (2 * u - 1)
  have hsin_eq : Real.sin θ = 2 * Real.sqrt (u * (1 - u)) := by
    dsimp only [θ]
    rw [Real.sin_arccos, show 1 - (2 * u - 1) ^ 2 = 4 * (u * (1 - u)) by ring,
      Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hu_prod : δ * (1 - δ) ≤ u * (1 - u) := by
    have hdiff : 0 ≤ (u - δ) * (1 - δ - u) :=
      mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2)
    nlinarith
  have hsin_ge : s₀ ≤ Real.sin θ := by
    rw [hsin_eq]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu_prod) zero_le_two
  have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le hs₀_pos hsin_ge
  have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  let M : ℕ → ℝ := fun k ↦
    2 / Real.sqrt (Real.pi * Real.sin θ) * Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)
  let R : ℕ → ℝ := fun k ↦ Polynomial.shiftedLegendreOrthonormal k u - M k
  have hR_sum : ∑ k ∈ indexBlock a w, (R k) ^ 2 ≤ C_rem := by
    calc ∑ k ∈ indexBlock a w, (R k) ^ 2
        ≤ ∑ k ∈ Finset.range (a + w + 1), (R k) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
            fun _ _ _ ↦ sq_nonneg _
      _ ≤ ∑ k ∈ Finset.range (a + w + 1), C₀ ^ 2 * ((k : ℝ) + 1)⁻¹ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hbd : |R k| ≤ C₀ / ((k : ℝ) + 1) := hC₀ k u hu
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) hbd 2).trans_eq (by rw [div_eq_mul_inv, mul_pow])
      _ = C₀ ^ 2 * ∑ k ∈ Finset.range (a + w + 1), ((k : ℝ) + 1)⁻¹ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ C₀ ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left (sum_range_inv_succ_sq_le _) (sq_nonneg _)
      _ = C_rem := by dsimp only [C_rem]; ring
  have hM_sum :
      ∑ k ∈ indexBlock a w, (M k) ^ 2 =
        (4 / (Real.pi * Real.sin θ)) *
          ∑ k ∈ indexBlock a w, (Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [M]
    rw [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg Real.pi_pos.le hsin_pos.le)]
    ring
  have hcos_bounds := abs_le.mp (abs_sum_indexBlock_cos_sq_sub_half_le θ hsin_pos a w)
  have hcos_lo :
      (w : ℝ) / 2 - 1 / (2 * Real.sin θ) ≤
        ∑ k ∈ indexBlock a w, (Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)) ^ 2 := by
    linarith [hcos_bounds.1]
  have hcos_hi :
      ∑ k ∈ indexBlock a w, (Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)) ^ 2 ≤
        (w : ℝ) / 2 + 1 / (2 * Real.sin θ) := by
    linarith [hcos_bounds.2]
  constructor
  · have hquad_lo :
        ∀ k : ℕ, (1 / 2) * (M k) ^ 2 - (R k) ^ 2 ≤
          (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := fun k ↦ by
      have hphi : Polynomial.shiftedLegendreOrthonormal k u = M k + R k := by
        dsimp only [R]; ring
      rw [hphi]
      nlinarith [sq_nonneg (M k + 2 * R k)]
    have h1 :
        (1 / 2) * ∑ k ∈ indexBlock a w, (M k) ^ 2 - ∑ k ∈ indexBlock a w, (R k) ^ 2 ≤
          ∑ k ∈ indexBlock a w, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun k _ ↦ hquad_lo k
    have hM_lo :
        (w : ℝ) / Real.pi - 1 / (Real.pi * s₀ ^ 2) ≤ (1 / 2) * ∑ k ∈ indexBlock a w, (M k) ^ 2 := by
      rw [hM_sum]
      have hstep1 :
          (1 / 2) * ((4 / (Real.pi * Real.sin θ)) * ((w : ℝ) / 2 - 1 / (2 * Real.sin θ))) ≤
            (1 / 2) * ((4 / (Real.pi * Real.sin θ)) *
              ∑ k ∈ indexBlock a w, (Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos_lo (by positivity)) (by norm_num)
      have hterm1 : (w : ℝ) / Real.pi ≤ (w : ℝ) / (Real.pi * Real.sin θ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg w) (by positivity)
          (mul_le_of_le_one_right Real.pi_pos.le hsin_le)
      have hterm2 : 1 / (Real.pi * (Real.sin θ) ^ 2) ≤ 1 / (Real.pi * s₀ ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀_pos.le hsin_ge 2) Real.pi_pos.le)
      have halg :
          (1 / 2) * ((4 / (Real.pi * Real.sin θ)) * ((w : ℝ) / 2 - 1 / (2 * Real.sin θ))) =
            (w : ℝ) / (Real.pi * Real.sin θ) - 1 / (Real.pi * (Real.sin θ) ^ 2) := by
        field_simp [Real.pi_pos.ne', hsin_pos.ne']
        ring
      linarith
    have hW0_ge : 2 * Real.pi * C_shift ≤ (w : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hw)
    have hc_le : c * (w : ℝ) ≤ (w : ℝ) / Real.pi - C_shift := by
      dsimp only [c]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hdiv : C_shift ≤ (w : ℝ) / (2 * Real.pi) :=
        (le_div_iff₀' (by positivity)).mpr hW0_ge
      linarith [show (w : ℝ) / Real.pi - 1 / (2 * Real.pi) * (w : ℝ) =
        (w : ℝ) / (2 * Real.pi) by field_simp [hpi_ne]; ring]
    dsimp only [C_shift] at hc_le
    linarith
  · have hquad_hi :
        ∀ k : ℕ, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 ≤
          2 * (M k) ^ 2 + 2 * (R k) ^ 2 := fun k ↦ by
      have hphi : Polynomial.shiftedLegendreOrthonormal k u = M k + R k := by
        dsimp only [R]; ring
      rw [hphi]
      nlinarith [sq_nonneg (M k - R k)]
    have h1 :
        ∑ k ∈ indexBlock a w, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 ≤
          2 * ∑ k ∈ indexBlock a w, (M k) ^ 2 + 2 * ∑ k ∈ indexBlock a w, (R k) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ hquad_hi k
    have hM_hi :
        2 * ∑ k ∈ indexBlock a w, (M k) ^ 2 ≤
          (4 / (Real.pi * s₀) + 4 / (Real.pi * s₀ ^ 2)) * (w : ℝ) := by
      rw [hM_sum]
      have hstep1 :
          2 * ((4 / (Real.pi * Real.sin θ)) *
            ∑ k ∈ indexBlock a w, (Real.cos (((k : ℝ) + 1 / 2) * θ - Real.pi / 4)) ^ 2) ≤
            2 * ((4 / (Real.pi * Real.sin θ)) * ((w : ℝ) / 2 + 1 / (2 * Real.sin θ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos_hi (by positivity)) zero_le_two
      have hterm1 : 4 * (w : ℝ) / (Real.pi * Real.sin θ) ≤ 4 * (w : ℝ) / (Real.pi * s₀) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hsin_ge Real.pi_pos.le)
      have hterm2 : 4 / (Real.pi * (Real.sin θ) ^ 2) ≤ 4 / (Real.pi * s₀ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀_pos.le hsin_ge 2) Real.pi_pos.le)
      have hterm2w : 4 / (Real.pi * s₀ ^ 2) ≤ (4 / (Real.pi * s₀ ^ 2)) * (w : ℝ) :=
        le_mul_of_one_le_right (by positivity) hw1
      have halg :
          2 * ((4 / (Real.pi * Real.sin θ)) * ((w : ℝ) / 2 + 1 / (2 * Real.sin θ))) =
            4 * (w : ℝ) / (Real.pi * Real.sin θ) + 4 / (Real.pi * (Real.sin θ) ^ 2) := by
        field_simp [Real.pi_pos.ne', hsin_pos.ne']
      have hsum_alg :
          4 * (w : ℝ) / (Real.pi * s₀) + (4 / (Real.pi * s₀ ^ 2)) * (w : ℝ) =
            (4 / (Real.pi * s₀) + 4 / (Real.pi * s₀ ^ 2)) * (w : ℝ) := by ring
      linarith
    have hrem_w : 2 * C_rem ≤ (2 * C_rem) * (w : ℝ) :=
      le_mul_of_one_le_right (by positivity) hw1
    dsimp only [C]
    nlinarith

/-- Uniform interior sup bound `\eqref{eq:proof_uniform_legendre_bound}`: for $\delta \in (0, 1/2)$,
there exists $C_\delta > 0$ such that $|\phi_k(u)| \le C_\delta$ for all $k \in \mathbb{N}$ and all
$u \in [\delta, 1 - \delta]$. -/
theorem exists_shiftedLegendreOrthonormal_bound {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ C > 0, ∀ k : ℕ, ∀ u ∈ Set.Icc δ (1 - δ),
      |Polynomial.shiftedLegendreOrthonormal k u| ≤ C := by
  obtain ⟨W₀, _, C₁, hW₀, _, hC₁, hblock⟩ := exists_legendre_block_bounds hδ
  refine ⟨max 1 (Real.sqrt (C₁ * (W₀ : ℝ))), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun k u hu ↦ ?_⟩
  cases k with
  | zero =>
    simp
  | succ k =>
    have hmem : k + 1 ∈ indexBlock k W₀ :=
      (mem_indexBlock_iff k W₀ (k + 1)).mpr ⟨le_rfl, Nat.add_le_add_left hW₀ k⟩
    have hsq :
        (Polynomial.shiftedLegendreOrthonormal (k + 1) u) ^ 2 ≤ C₁ * (W₀ : ℝ) :=
      (Finset.single_le_sum (f := fun j ↦ (Polynomial.shiftedLegendreOrthonormal j u) ^ 2)
        (fun _ _ ↦ sq_nonneg _) hmem).trans (hblock u hu k W₀ le_rfl).2
    have habs :
        |Polynomial.shiftedLegendreOrthonormal (k + 1) u| ≤ Real.sqrt (C₁ * (W₀ : ℝ)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    exact habs.trans (le_max_right _ _)

end LegendreBlocks

/-! ### Section 4: Bernstein–Durrmeyer Inverse-Eigenvalue Ratio Bounds (Lemma 10) -/

section InverseEigenvalueRatios

private lemma sum_Ico_add_one_eq (ℓ m : ℕ) (hℓm : ℓ ≤ m) :
    2 * ∑ j ∈ Finset.Ico (m - ℓ) m, ((j : ℝ) + 1) =
      (ℓ : ℝ) * (2 * (m : ℝ) - (ℓ : ℝ) + 1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hle : m - (ℓ + 1) ≤ m - ℓ := by omega
    rw [← Finset.sum_Ico_consecutive (f := fun j : ℕ ↦ (j : ℝ) + 1) hle (by omega : m - ℓ ≤ m)]
    conv_lhs =>
      arg 2
      arg 1
      rw [show m - ℓ = (m - (ℓ + 1)) + 1 by omega]
    rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add, mul_add,
      ih (Nat.le_of_succ_le hℓm)]
    have hcast : ((m - (ℓ + 1) : ℕ) : ℝ) = (m : ℝ) - ((ℓ : ℝ) + 1) := by
      rw [Nat.cast_sub hℓm]; push_cast; ring
    rw [hcast]; push_cast; ring

/-- **Lemma 10**: for $0 \le \ell \le m \le \rho t$ with
$\rho \in (0, 1)$,
$\exp\left(-\frac{2}{1 - \rho} \frac{\ell m}{t}\right) \le
\frac{\lambda_{t, m - \ell}^{-1}}{\lambda_{t, m}^{-1}} \le
\exp\left(-\frac{1 - \rho}{1 + \rho} \frac{\ell m}{t}\right) \le 1$. -/
theorem inv_bernsteinDurrmeyerEigenval_ratio_bounds {t ℓ m : ℕ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hℓm : ℓ ≤ m) (hm : (m : ℝ) ≤ ρ * t) :
    Real.exp (-(2 / (1 - ρ)) * ((ℓ : ℝ) * m / t)) ≤
      (bernsteinDurrmeyerEigenval t (m - ℓ))⁻¹ /
        (bernsteinDurrmeyerEigenval t m)⁻¹ ∧
    (bernsteinDurrmeyerEigenval t (m - ℓ))⁻¹ /
        (bernsteinDurrmeyerEigenval t m)⁻¹ ≤
      Real.exp (-((1 - ρ) / (1 + ρ)) * ((ℓ : ℝ) * m / t)) ∧
    (bernsteinDurrmeyerEigenval t (m - ℓ))⁻¹ /
        (bernsteinDurrmeyerEigenval t m)⁻¹ ≤ 1 := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hmt : m ≤ t := by
    have hle : (m : ℝ) ≤ (t : ℝ) := hm.trans (mul_le_of_le_one_left (Nat.cast_nonneg t) hρ1.le)
    exact_mod_cast hle
  have hpos_m : 0 < bernsteinDurrmeyerEigenval t m :=
    bernsteinDurrmeyerEigenval_pos hmt
  have hpos_ml : 0 < bernsteinDurrmeyerEigenval t (m - ℓ) :=
    bernsteinDurrmeyerEigenval_pos ((Nat.sub_le m ℓ).trans hmt)
  have hratio_le_one :
      (bernsteinDurrmeyerEigenval t (m - ℓ))⁻¹ /
        (bernsteinDurrmeyerEigenval t m)⁻¹ ≤ 1 := by
    rw [div_le_one (inv_pos.mpr hpos_m)]
    exact inv_anti₀ hpos_m (bernsteinDurrmeyerEigenval_antitone t (Nat.sub_le m ℓ))
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · simp [div_self (inv_pos.mpr hpos_m).ne']
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hℓ_pos hℓm)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by nlinarith
    have hrecip_eq :
        (bernsteinDurrmeyerEigenval t m)⁻¹ /
          (bernsteinDurrmeyerEigenval t (m - ℓ))⁻¹ =
          ∏ j ∈ Finset.Ico (m - ℓ) m, ((t : ℝ) + j + 2) / ((t : ℝ) - j) := by
      rw [inv_div_inv, bernsteinDurrmeyerEigenval_def,
        bernsteinDurrmeyerEigenval_def,
        ← Finset.prod_range_mul_prod_Ico (fun j ↦ ((t : ℝ) - j) / ((t : ℝ) + j + 2))
          (Nat.sub_le m ℓ),
        div_mul_cancel_left₀
          (by rw [← bernsteinDurrmeyerEigenval_def]; exact hpos_ml.ne'),
        ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [inv_div]
    have hterm_pos :
        ∀ j ∈ Finset.Ico (m - ℓ) m, 0 < ((t : ℝ) + j + 2) / ((t : ℝ) - j) := fun j hj ↦ by
      have hjm : j < m := (Finset.mem_Ico.mp hj).2
      have hjt : (j : ℝ) < (t : ℝ) := (Nat.cast_lt.mpr hjm).trans_le (Nat.cast_le.mpr hmt)
      exact div_pos (by positivity) (sub_pos.mpr hjt)
    have hlog_bounds :
        ((1 - ρ) / (1 + ρ)) * ((ℓ : ℝ) * m / t) ≤
          Real.log ((bernsteinDurrmeyerEigenval t m)⁻¹ /
            (bernsteinDurrmeyerEigenval t (m - ℓ))⁻¹) ∧
        Real.log ((bernsteinDurrmeyerEigenval t m)⁻¹ /
          (bernsteinDurrmeyerEigenval t (m - ℓ))⁻¹) ≤
          (2 / (1 - ρ)) * ((ℓ : ℝ) * m / t) := by
      rw [hrecip_eq, Real.log_prod fun j hj ↦ (hterm_pos j hj).ne']
      have hterm_log :
          ∀ j ∈ Finset.Ico (m - ℓ) m,
            ((1 - ρ) / (1 + ρ)) * ((2 * (j : ℝ) + 2) / (t : ℝ)) ≤
              Real.log (((t : ℝ) + j + 2) / ((t : ℝ) - j)) ∧
            Real.log (((t : ℝ) + j + 2) / ((t : ℝ) - j)) ≤
              (1 / (1 - ρ)) * ((2 * (j : ℝ) + 2) / (t : ℝ)) := by
        intro j hj
        have hjm : j < m := (Finset.mem_Ico.mp hj).2
        have hj1_le_m : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjm
        have htj_ge : (1 - ρ) * (t : ℝ) ≤ (t : ℝ) - j := by linarith
        have htj_pos : 0 < (t : ℝ) - j := lt_of_lt_of_le (mul_pos h1ρ ht_pos) htj_ge
        let x : ℝ := (2 * (j : ℝ) + 2) / ((t : ℝ) - j)
        have hx_pos : 0 < x := div_pos (by positivity) htj_pos
        have h1x : 1 + x = ((t : ℝ) + j + 2) / ((t : ℝ) - j) := by
          dsimp only [x]
          field_simp [htj_pos.ne']
          ring
        rw [← h1x]
        have hx_le_rho : x ≤ 2 * ρ / (1 - ρ) := by
          dsimp only [x]
          calc (2 * (j : ℝ) + 2) / ((t : ℝ) - j)
              ≤ (2 * (ρ * (t : ℝ))) / ((1 - ρ) * (t : ℝ)) :=
                div_le_div₀ (by positivity) (by linarith) (mul_pos h1ρ ht_pos) htj_ge
            _ = 2 * ρ / (1 - ρ) := by field_simp [ht_pos.ne']
        constructor
        · have hlog_inv : x / (1 + x) ≤ Real.log (1 + x) := by
            have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 1 + x))
            rw [Real.log_inv] at h
            have hid : 1 - (1 + x)⁻¹ = x / (1 + x) := by
              field_simp [(by positivity : 1 + x ≠ 0)]
              ring
            linarith
          have hx_div : ((1 - ρ) / (1 + ρ)) * x ≤ x / (1 + x) := by
            have hden : 1 + x ≤ (1 + ρ) / (1 - ρ) := by
              have h1ρ_eq : 1 + 2 * ρ / (1 - ρ) = (1 + ρ) / (1 - ρ) := by
                field_simp [h1ρ.ne']
                ring
              linarith
            calc ((1 - ρ) / (1 + ρ)) * x
                = x / ((1 + ρ) / (1 - ρ)) := by
                    field_simp [h1ρ.ne', (by positivity : 1 + ρ ≠ 0)]
              _ ≤ x / (1 + x) :=
                    div_le_div_of_nonneg_left hx_pos.le (by positivity) hden
          have hx_ge : (2 * (j : ℝ) + 2) / (t : ℝ) ≤ x :=
            div_le_div_of_nonneg_left (by positivity) htj_pos
              (by linarith [Nat.cast_nonneg (α := ℝ) j])
          exact (mul_le_mul_of_nonneg_left hx_ge (by positivity)).trans (hx_div.trans hlog_inv)
        · have hlog_ub : Real.log (1 + x) ≤ x := by
            linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x)]
          have hx_ub : x ≤ (1 / (1 - ρ)) * ((2 * (j : ℝ) + 2) / (t : ℝ)) := by
            dsimp only [x]
            calc (2 * (j : ℝ) + 2) / ((t : ℝ) - j)
                ≤ (2 * (j : ℝ) + 2) / ((1 - ρ) * (t : ℝ)) :=
                  div_le_div_of_nonneg_left (by positivity) (mul_pos h1ρ ht_pos) htj_ge
              _ = (1 / (1 - ρ)) * ((2 * (j : ℝ) + 2) / (t : ℝ)) := by
                  field_simp [h1ρ.ne', ht_pos.ne']
          exact hlog_ub.trans hx_ub
      have hsum_j :
          ∑ j ∈ Finset.Ico (m - ℓ) m, (2 * (j : ℝ) + 2) =
            (ℓ : ℝ) * (2 * (m : ℝ) - (ℓ : ℝ) + 1) := by
        simpa [Finset.mul_sum, mul_add] using sum_Ico_add_one_eq ℓ m hℓm
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_pos
      have hℓm_r : (ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hℓm
      have hsum_lo : (ℓ : ℝ) * (m : ℝ) ≤ ∑ j ∈ Finset.Ico (m - ℓ) m, (2 * (j : ℝ) + 2) := by
        rw [hsum_j]
        nlinarith
      have hsum_hi :
          ∑ j ∈ Finset.Ico (m - ℓ) m, (2 * (j : ℝ) + 2) ≤ 2 * ((ℓ : ℝ) * (m : ℝ)) := by
        rw [hsum_j]
        nlinarith
      constructor
      · calc ((1 - ρ) / (1 + ρ)) * ((ℓ : ℝ) * m / t)
            ≤ ((1 - ρ) / (1 + ρ)) *
                ((∑ j ∈ Finset.Ico (m - ℓ) m, (2 * (j : ℝ) + 2)) / (t : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_lo ht_pos.le)
                (by positivity)
          _ = ∑ j ∈ Finset.Ico (m - ℓ) m,
                ((1 - ρ) / (1 + ρ)) * ((2 * (j : ℝ) + 2) / (t : ℝ)) := by
              rw [Finset.sum_div, Finset.mul_sum]
          _ ≤ ∑ j ∈ Finset.Ico (m - ℓ) m,
                Real.log (((t : ℝ) + j + 2) / ((t : ℝ) - j)) :=
              Finset.sum_le_sum fun j hj ↦ (hterm_log j hj).1
      · calc ∑ j ∈ Finset.Ico (m - ℓ) m, Real.log (((t : ℝ) + j + 2) / ((t : ℝ) - j))
            ≤ ∑ j ∈ Finset.Ico (m - ℓ) m,
                (1 / (1 - ρ)) * ((2 * (j : ℝ) + 2) / (t : ℝ)) :=
              Finset.sum_le_sum fun j hj ↦ (hterm_log j hj).2
          _ = (1 / (1 - ρ)) *
                ((∑ j ∈ Finset.Ico (m - ℓ) m, (2 * (j : ℝ) + 2)) / (t : ℝ)) := by
              rw [Finset.sum_div, Finset.mul_sum]
          _ ≤ (1 / (1 - ρ)) * ((2 * ((ℓ : ℝ) * (m : ℝ))) / (t : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_hi ht_pos.le)
                (by positivity)
          _ = (2 / (1 - ρ)) * ((ℓ : ℝ) * m / t) := by ring
    have hratio_pos :
        0 < (bernsteinDurrmeyerEigenval t m)⁻¹ /
          (bernsteinDurrmeyerEigenval t (m - ℓ))⁻¹ :=
      div_pos (inv_pos.mpr hpos_m) (inv_pos.mpr hpos_ml)
    have hinv_ratio :
        (bernsteinDurrmeyerEigenval t (m - ℓ))⁻¹ /
          (bernsteinDurrmeyerEigenval t m)⁻¹ =
          Real.exp (-Real.log ((bernsteinDurrmeyerEigenval t m)⁻¹ /
            (bernsteinDurrmeyerEigenval t (m - ℓ))⁻¹)) := by
      rw [Real.exp_neg, Real.exp_log hratio_pos, inv_div]
    refine ⟨?_, ?_, hratio_le_one⟩
    · rw [hinv_ratio]
      exact Real.exp_le_exp.mpr (by linarith [hlog_bounds.2])
    · rw [hinv_ratio]
      exact Real.exp_le_exp.mpr (by linarith [hlog_bounds.1])

/-- Lower bound $\exp\left(\frac{1 - \rho}{1 + \rho} \frac{k^2}{t}\right) \le \lambda_{t,k}^{-1}$
for $0 \le k \le \rho t$ (Lemma 10 with $\ell = m = k$). -/
theorem exp_le_inv_bernsteinDurrmeyerEigenval {t k : ℕ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hk : (k : ℝ) ≤ ρ * t) :
    Real.exp (((1 - ρ) / (1 + ρ)) * ((k : ℝ) ^ 2 / t)) ≤
      (bernsteinDurrmeyerEigenval t k)⁻¹ := by
  have h := (inv_bernsteinDurrmeyerEigenval_ratio_bounds hρ0 hρ1 (le_rfl : k ≤ k) hk).2.1
  rw [Nat.sub_self, bernsteinDurrmeyerEigenval_zero, inv_one, one_div, inv_inv] at h
  have hkt : k ≤ t := by
    have hle : (k : ℝ) ≤ (t : ℝ) := hk.trans (mul_le_of_le_one_left (Nat.cast_nonneg t) hρ1.le)
    exact_mod_cast hle
  have hpos := bernsteinDurrmeyerEigenval_pos hkt
  have hexp :
      (Real.exp (-((1 - ρ) / (1 + ρ)) * ((k : ℝ) * k / t)))⁻¹ ≤
        (bernsteinDurrmeyerEigenval t k)⁻¹ :=
    inv_anti₀ hpos h
  rw [← Real.exp_neg] at hexp
  refine (le_of_eq ?_).trans hexp
  congr 1
  ring

/-- Upper bound $\lambda_{t,k}^{-1} \le \exp\left(\frac{2}{1 - \rho} \frac{k^2}{t}\right)$
for $0 \le k \le \rho t$ (Lemma 10 with $\ell = m = k$). -/
theorem inv_bernsteinDurrmeyerEigenval_le_exp {t k : ℕ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hk : (k : ℝ) ≤ ρ * t) :
    (bernsteinDurrmeyerEigenval t k)⁻¹ ≤
      Real.exp ((2 / (1 - ρ)) * ((k : ℝ) ^ 2 / t)) := by
  have h := (inv_bernsteinDurrmeyerEigenval_ratio_bounds hρ0 hρ1 (le_rfl : k ≤ k) hk).1
  rw [Nat.sub_self, bernsteinDurrmeyerEigenval_zero, inv_one, one_div, inv_inv] at h
  have hexp :
      (bernsteinDurrmeyerEigenval t k)⁻¹ ≤
        (Real.exp (-(2 / (1 - ρ)) * ((k : ℝ) * k / t)))⁻¹ :=
    inv_anti₀ (Real.exp_pos _) h
  rw [← Real.exp_neg] at hexp
  refine hexp.trans_eq ?_
  congr 1
  ring

end InverseEigenvalueRatios

/-! ### Section 5: Tapered Legendre Derivative Bound and $C^s([0, 1])$ Interpolation -/

section TaperedDerivativesAndInterpolation

private lemma iteratedDeriv_pow_eq (R : ℕ) :
    ∀ {m : ℕ}, m ≤ R →
      iteratedDeriv m (fun x : ℝ ↦ x ^ R) =
        fun x : ℝ ↦ (R.descFactorial m : ℝ) * x ^ (R - m)
  | 0, _ => by simp [iteratedDeriv_zero]
  | m + 1, hm => by
    rw [iteratedDeriv_succ, iteratedDeriv_pow_eq R (Nat.le_of_succ_le hm)]
    ext x
    have hd :
        HasDerivAt (fun y : ℝ ↦ (R.descFactorial m : ℝ) * y ^ (R - m))
          ((R.descFactorial m : ℝ) * (((R - m : ℕ) : ℝ) * x ^ (R - m - 1))) x :=
      (hasDerivAt_pow (R - m) x).const_mul _
    rw [hd.deriv, Nat.descFactorial_succ, Nat.cast_mul, show R - m - 1 = R - (m + 1) by omega]
    ring

private lemma iteratedDeriv_one_sub_pow_eq (R : ℕ) :
    ∀ {m : ℕ}, m ≤ R →
      iteratedDeriv m (fun x : ℝ ↦ (1 - x) ^ R) =
        fun x : ℝ ↦ (-1 : ℝ) ^ m * (R.descFactorial m : ℝ) * (1 - x) ^ (R - m)
  | 0, _ => by simp [iteratedDeriv_zero]
  | m + 1, hm => by
    rw [iteratedDeriv_succ, iteratedDeriv_one_sub_pow_eq R (Nat.le_of_succ_le hm)]
    ext x
    have hbase : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hpow : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (R - m))
        (((R - m : ℕ) : ℝ) * (1 - x) ^ (R - m - 1) * (-1)) x :=
      (hasDerivAt_pow (R - m) (1 - x)).comp x hbase
    have hd := hpow.const_mul ((-1 : ℝ) ^ m * (R.descFactorial m : ℝ))
    rw [hd.deriv, pow_succ, Nat.descFactorial_succ, Nat.cast_mul,
      show R - m - 1 = R - (m + 1) by omega]
    ring

private lemma contDiff_shiftedLegendreOrthonormal (k : ℕ) (n : ℕ∞) :
    ContDiff ℝ n (Polynomial.shiftedLegendreOrthonormal k) := by
  have heval :
      Polynomial.shiftedLegendreOrthonormal k =
        fun x : ℝ ↦ Real.sqrt (2 * (k : ℝ) + 1) *
          ∑ i ∈ Finset.range ((Polynomial.legendre k).natDegree + 1),
            (Polynomial.legendre k).coeff i * (2 * x - 1) ^ i := by
    ext x
    rw [Polynomial.shiftedLegendreOrthonormal_apply, Polynomial.eval_eq_sum_range]
  rw [heval]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦
    contDiff_const.mul (((contDiff_const.mul contDiff_id).sub contDiff_const).pow i))

private lemma abs_iteratedDeriv_taperPoly_le {δ u q : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hu : u ∈ Set.Icc δ (1 - δ)) (hq : q ∈ Set.Icc (0 : ℝ) 1) {R a : ℕ} (haR : a ≤ R) :
    |iteratedDeriv a (taperPoly R u) q| ≤
      ((δ * (1 - δ))⁻¹ ^ R *
        ∑ c ∈ Finset.range (a + 1),
          (a.choose c : ℝ) * (R.descFactorial c : ℝ) * (R.descFactorial (a - c) : ℝ)) *
        (q * (1 - q)) ^ (R - a) := by
  have hδ1 : 0 < 1 - δ := by linarith [hδ.2]
  have hden_pos : 0 < δ * (1 - δ) := mul_pos hδ.1 hδ1
  have hu_ge : δ * (1 - δ) ≤ u * (1 - u) := by
    have hdiff : 0 ≤ (u - δ) * (1 - δ - u) :=
      mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2)
    nlinarith
  have hfun :
      taperPoly R u =
        fun x : ℝ ↦ ((u * (1 - u))⁻¹ ^ R) * (x ^ R * (1 - x) ^ R) := by
    ext x
    rw [taperPoly_def, div_eq_mul_inv, mul_pow, mul_pow, mul_comm]
  have hleib :
      iteratedDeriv a (fun x : ℝ ↦ x ^ R * (1 - x) ^ R) q =
        ∑ c ∈ Finset.range (a + 1),
          (a.choose c : ℝ) *
            (iteratedDeriv c (fun x : ℝ ↦ x ^ R) q *
              iteratedDeriv (a - c) (fun x : ℝ ↦ (1 - x) ^ R) q) := by
    have h1 : ContDiff ℝ a (fun x : ℝ ↦ x ^ R) := by fun_prop
    have h2 : ContDiff ℝ a (fun x : ℝ ↦ (1 - x) ^ R) := by fun_prop
    have hmul := iteratedDeriv_fun_mul h1.contDiffAt h2.contDiffAt (x := q) (n := a)
    simpa [Pi.mul_apply, mul_assoc] using hmul
  rw [hfun, iteratedDeriv_const_mul_field, hleib, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (le_trans hden_pos.le hu_ge)) R)]
  have hpref : (u * (1 - u))⁻¹ ^ R ≤ (δ * (1 - δ))⁻¹ ^ R :=
    pow_le_pow_left₀ (inv_nonneg.mpr (le_trans hden_pos.le hu_ge)) (inv_anti₀ hden_pos hu_ge) R
  have hsum_le :
      |∑ c ∈ Finset.range (a + 1),
          (a.choose c : ℝ) *
            (iteratedDeriv c (fun x : ℝ ↦ x ^ R) q *
              iteratedDeriv (a - c) (fun x : ℝ ↦ (1 - x) ^ R) q)| ≤
        (∑ c ∈ Finset.range (a + 1),
          (a.choose c : ℝ) * (R.descFactorial c : ℝ) * (R.descFactorial (a - c) : ℝ)) *
          (q * (1 - q)) ^ (R - a) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c hc ↦ ?_
    have hca : c ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    rw [iteratedDeriv_pow_eq R (hca.trans haR),
      iteratedDeriv_one_sub_pow_eq R ((Nat.sub_le a c).trans haR)]
    have habs_term :
        |(a.choose c : ℝ) *
          (((R.descFactorial c : ℝ) * q ^ (R - c)) *
            ((-1 : ℝ) ^ (a - c) * (R.descFactorial (a - c) : ℝ) * (1 - q) ^ (R - (a - c))))| =
          (a.choose c : ℝ) * (R.descFactorial c : ℝ) * (R.descFactorial (a - c) : ℝ) *
            (q ^ (R - c) * (1 - q) ^ (R - (a - c))) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_pow, abs_pow, abs_pow, abs_neg, abs_one, one_pow,
        Nat.abs_cast, Nat.abs_cast, Nat.abs_cast,
        abs_of_nonneg hq.1, abs_of_nonneg (sub_nonneg.mpr hq.2)]
      ring
    rw [habs_term]
    have hpow_split :
        q ^ (R - c) * (1 - q) ^ (R - (a - c)) =
          (q * (1 - q)) ^ (R - a) * (q ^ (a - c) * (1 - q) ^ c) := by
      rw [show R - c = (R - a) + (a - c) by omega,
        show R - (a - c) = (R - a) + c by omega,
        pow_add q, pow_add (1 - q), mul_pow]
      ring
    have hrem_le : q ^ (a - c) * (1 - q) ^ c ≤ 1 :=
      (mul_le_mul (pow_le_one₀ hq.1 hq.2) (pow_le_one₀ (sub_nonneg.mpr hq.2) (by linarith [hq.1]))
        (pow_nonneg (sub_nonneg.mpr hq.2) c) zero_le_one).trans_eq (mul_one _)
    rw [hpow_split, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hrem_le
      (mul_nonneg (by positivity : 0 ≤ (a.choose c : ℝ) * (R.descFactorial c : ℝ) *
        (R.descFactorial (a - c) : ℝ))
        (pow_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hq.2)) (R - a)))).trans_eq (mul_one _)
  rw [mul_assoc]
  exact mul_le_mul hpref hsum_le (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hden_pos.le) R)

/-- **Tapered Legendre derivative bound `\eqref{eq:proof_tapered_legendre_derivative}`**:
for $\delta \in (0, 1/2)$ and $R \ge r + 2$, there exists $C > 0$ such that for all
$0 \le j \le r + 1$, $k \ge 1$, $u \in [\delta, 1 - \delta]$, and $q \in [0, 1]$,
$\left|\frac{d^j}{dq^j}(w_R(q)\phi_k(q))\right| \le C k^j$. -/
theorem exists_tapered_legendre_iteratedDeriv_bound {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (R r : ℕ) (hR : r + 2 ≤ R) :
    ∃ C > 0, ∀ j ≤ r + 1, ∀ k : ℕ, 1 ≤ k →
      ∀ u ∈ Set.Icc δ (1 - δ), ∀ q ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv j
          (fun x ↦ taperPoly R u x * Polynomial.shiftedLegendreOrthonormal k x) q| ≤
          C * (k : ℝ) ^ j := by
  have hleg :
      ∀ ℓ : ℕ, ∃ C > 0, ∀ k : ℕ, 1 ≤ k → ∀ q ∈ Set.Icc (0 : ℝ) 1,
        (q * (1 - q)) ^ ((ℓ : ℝ) / 2 + 1 / 4) *
          |iteratedDeriv ℓ (Polynomial.shiftedLegendreOrthonormal k) q| ≤
          C * (k : ℝ) ^ (ℓ : ℝ) :=
    fun ℓ ↦ Polynomial.q_mul_one_sub_rpow_mul_abs_iterate_derivative_shiftedLegendreOrthonormal_le ℓ
  choose C_leg hC_leg_pos hC_leg using hleg
  let C_w : ℕ → ℝ := fun a ↦
    (δ * (1 - δ))⁻¹ ^ R *
      ∑ c ∈ Finset.range (a + 1),
        (a.choose c : ℝ) * (R.descFactorial c : ℝ) * (R.descFactorial (a - c) : ℝ)
  let C_j : ℕ → ℝ := fun j ↦
    ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) * C_w a * C_leg (j - a)
  let C : ℝ := 1 + ∑ j ∈ Finset.range (r + 2), C_j j
  have hC_w_pos : ∀ a ≤ R, 0 < C_w a := fun a haR ↦ by
    have hδ1 : 0 < 1 - δ := by linarith [hδ.2]
    have h0 : 0 ∈ Finset.range (a + 1) := Finset.mem_range.mpr (Nat.succ_pos a)
    have hterm0 :
        0 < (a.choose 0 : ℝ) * (R.descFactorial 0 : ℝ) * (R.descFactorial (a - 0) : ℝ) := by
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.descFactorial_zero, one_mul, Nat.sub_zero]
      exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr haR)
    have hsum_pos :
        0 < ∑ c ∈ Finset.range (a + 1),
          (a.choose c : ℝ) * (R.descFactorial c : ℝ) * (R.descFactorial (a - c) : ℝ) :=
      lt_of_lt_of_le hterm0
        (Finset.single_le_sum (f := fun c ↦ (a.choose c : ℝ) * (R.descFactorial c : ℝ) *
          (R.descFactorial (a - c) : ℝ)) (fun _ _ ↦ by positivity) h0)
    exact mul_pos (pow_pos (inv_pos.mpr (mul_pos hδ.1 hδ1)) R) hsum_pos
  have hC_j_pos : ∀ j ≤ r + 1, 0 < C_j j := fun j hj ↦ by
    have h0 : 0 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.succ_pos j)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun a ↦ (j.choose a : ℝ) * C_w a * C_leg (j - a))
      (fun a ha ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (hC_w_pos a (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha); omega)).le)
        (hC_leg_pos (j - a)).le) h0)
    exact mul_pos
      (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.zero_le j))) (hC_w_pos 0 (Nat.zero_le R)))
      (hC_leg_pos (j - 0))
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (r + 2), C_j j :=
      Finset.sum_nonneg fun j hj ↦ (hC_j_pos j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).le
    linarith
  refine ⟨C, hC_pos, fun j hj k hk u hu q hq ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq_nn : 0 ≤ q * (1 - q) := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
  have hq_le1 : q * (1 - q) ≤ 1 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hleib :
      iteratedDeriv j
          (fun x ↦ taperPoly R u x * Polynomial.shiftedLegendreOrthonormal k x) q =
        ∑ a ∈ Finset.range (j + 1),
          (j.choose a : ℝ) *
            (iteratedDeriv a (taperPoly R u) q *
              iteratedDeriv (j - a) (Polynomial.shiftedLegendreOrthonormal k) q) := by
    have hmul := iteratedDeriv_fun_mul (contDiff_taperPoly R u j).contDiffAt
      (contDiff_shiftedLegendreOrthonormal k j).contDiffAt (x := q) (n := j)
    simpa [Pi.mul_apply, mul_assoc] using hmul
  rw [hleib]
  have hsum_j :
      |∑ a ∈ Finset.range (j + 1),
          (j.choose a : ℝ) *
            (iteratedDeriv a (taperPoly R u) q *
              iteratedDeriv (j - a) (Polynomial.shiftedLegendreOrthonormal k) q)| ≤
        C_j j * (k : ℝ) ^ j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp only [C_j]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have haj : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have haR : a ≤ R := by omega
    let ℓ : ℕ := j - a
    let p_rem : ℝ := ((R - a : ℕ) : ℝ) - ((ℓ : ℝ) / 2 + 1 / 4)
    have hp_rem_pos : 0 < p_rem := by
      dsimp only [p_rem, ℓ]
      rw [Nat.cast_sub haR, Nat.cast_sub haj]
      have h1 : (j : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hj
      have h2 : (r : ℝ) + 2 ≤ (R : ℝ) := by exact_mod_cast hR
      have haj_r : (a : ℝ) ≤ (j : ℝ) := by exact_mod_cast haj
      linarith
    have hp_leg_pos : 0 < (ℓ : ℝ) / 2 + 1 / 4 := by positivity
    have hwt_split :
        (q * (1 - q)) ^ (R - a) =
          (q * (1 - q)) ^ p_rem * (q * (1 - q)) ^ ((ℓ : ℝ) / 2 + 1 / 4) := by
      rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
      · rw [← hq0, zero_pow (by omega : R - a ≠ 0), Real.zero_rpow hp_rem_pos.ne', zero_mul]
      · rw [← Real.rpow_add hq_pos, ← Real.rpow_natCast]
        congr 1; dsimp only [p_rem]; ring
    have hrem_le_one : (q * (1 - q)) ^ p_rem ≤ 1 :=
      Real.rpow_le_one hq_nn hq_le1 hp_rem_pos.le
    have hw_bd := abs_iteratedDeriv_taperPoly_le hδ hu hq haR
    have hl_bd := hC_leg ℓ k hk q hq
    have hk_pow_le : (k : ℝ) ^ (ℓ : ℝ) ≤ (k : ℝ) ^ j := by
      rw [← Real.rpow_natCast (k : ℝ) j]
      exact Real.rpow_le_rpow_of_exponent_le hk1 (by exact_mod_cast (Nat.sub_le j a))
    rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc (j.choose a : ℝ), mul_assoc (j.choose a : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (j.choose a))
    calc |iteratedDeriv a (taperPoly R u) q| *
            |iteratedDeriv ℓ (Polynomial.shiftedLegendreOrthonormal k) q|
        ≤ (C_w a * (q * (1 - q)) ^ (R - a)) *
            |iteratedDeriv ℓ (Polynomial.shiftedLegendreOrthonormal k) q| :=
          mul_le_mul_of_nonneg_right hw_bd (abs_nonneg _)
      _ = C_w a * (q * (1 - q)) ^ p_rem *
            ((q * (1 - q)) ^ ((ℓ : ℝ) / 2 + 1 / 4) *
              |iteratedDeriv ℓ (Polynomial.shiftedLegendreOrthonormal k) q|) := by
          rw [hwt_split]; ring
      _ ≤ (C_w a * 1) * (C_leg ℓ * (k : ℝ) ^ (ℓ : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrem_le_one (hC_w_pos a haR).le) hl_bd
            (by positivity) (mul_nonneg (hC_w_pos a haR).le zero_le_one)
      _ ≤ C_w a * C_leg ℓ * (k : ℝ) ^ j := by
          rw [mul_one, mul_assoc (C_w a)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hk_pow_le (hC_leg_pos ℓ).le) (hC_w_pos a haR).le
  have hCj_le_C : C_j j ≤ C := by
    have hj_mem : j ∈ Finset.range (r + 2) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum
      (f := C_j) (fun i hi ↦ (hC_j_pos i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).le) hj_mem
    dsimp only [C]
    linarith
  exact hsum_j.trans (mul_le_mul_of_nonneg_right hCj_le_C (pow_nonneg hk_pos.le j))

/-- **Derivative-to-$C^s([0, 1])$ interpolation lemma**: for $s > 0$, if $f$ is $C^{r+1}$ on
$\mathbb{R}$ ($r = \lfloor s \rfloor^*$) and $|f^{(j)}(q)| \le C B^j$ on $[0, 1]$ for all
$0 \le j \le r + 1$ with $C \ge 0$ and $B \ge 1$, then
$\|f\|_{C^s([0, 1])} \le (r + 3) C B^s$. -/
theorem holderNormIcc_le_of_iteratedDeriv_bounds {s C B : ℝ} {f : ℝ → ℝ}
    (hs : 0 < s) (hC : 0 ≤ C) (hB : 1 ≤ B)
    (hf : ContDiff ℝ (Real.holderIntPart s + 1) f)
    (hderiv : ∀ j ≤ Real.holderIntPart s + 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv j f q| ≤ C * B ^ j) :
    Real.holderNormIcc s f ≤ ((Real.holderIntPart s : ℝ) + 3) * C * B ^ s := by
  let r : ℕ := Real.holderIntPart s
  let α : ℝ := Real.holderFracPart s
  have hα : α ∈ Set.Ioc (0 : ℝ) 1 := Real.holderFracPart_mem_Ioc hs
  have hrs : (r : ℝ) + α = s := Real.holderIntPart_add_holderFracPart s
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hwithin :
      ∀ j ≤ r + 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin j f (Set.Icc (0 : ℝ) 1) q = iteratedDeriv j f q := fun j hj q hq ↦
    iteratedDerivWithin_eq_iteratedDeriv hu
      (hf.contDiffAt.of_le (by exact_mod_cast hj)) hq
  have hsup_j :
      ∀ j ≤ r, Real.supNormIcc (iteratedDerivWithin j f (Set.Icc (0 : ℝ) 1)) ≤ C * B ^ s := by
    intro j hj
    refine Real.supNormIcc_le (by positivity) fun q hq ↦ ?_
    rw [hwithin j (hj.trans (Nat.le_succ r)) q hq]
    have hpow_le : B ^ j ≤ B ^ s := by
      rw [← Real.rpow_natCast B j]
      refine Real.rpow_le_rpow_of_exponent_le hB ?_
      have hjr : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hj
      linarith [hα.1]
    exact (hderiv j (hj.trans (Nat.le_succ r)) q hq).trans
      (mul_le_mul_of_nonneg_left hpow_le hC)
  have hsum_le :
      ∑ j ∈ Finset.range (r + 1),
        Real.supNormIcc (iteratedDerivWithin j f (Set.Icc (0 : ℝ) 1)) ≤
        ((r : ℝ) + 1) * C * B ^ s := by
    calc ∑ j ∈ Finset.range (r + 1),
            Real.supNormIcc (iteratedDerivWithin j f (Set.Icc (0 : ℝ) 1))
        ≤ ∑ _j ∈ Finset.range (r + 1), C * B ^ s :=
          Finset.sum_le_sum fun j hj ↦ hsup_j j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = ((r + 1 : ℕ) : ℝ) * (C * B ^ s) := by simp
      _ = ((r : ℝ) + 1) * C * B ^ s := by push_cast; ring
  have hcd_r : ContDiff ℝ 1 (iteratedDeriv r f) :=
    (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp (by simpa [r] using hf)).2
  have hfr_cd : ContDiffOn ℝ 1 (iteratedDerivWithin r f (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) :=
    hcd_r.contDiffOn.congr fun q hq ↦ hwithin r (Nat.le_succ r) q hq
  have hsemi_le :
      Real.holderSeminormIcc α (iteratedDerivWithin r f (Set.Icc (0 : ℝ) 1)) ≤
        2 * C * B ^ s := by
    have hinterp := Real.holderSeminormIcc_le_two_mul_rpow hα hfr_cd
      (M₀ := C * B ^ r) (M₁ := C * B ^ (r + 1))
      (fun q hq ↦ by
        rw [hwithin r (Nat.le_succ r) q hq]
        exact hderiv r (Nat.le_succ r) q hq)
      (fun q hq ↦ by
        rw [derivWithin_congr (fun x hx ↦ hwithin r (Nat.le_succ r) x hx)
            (hwithin r (Nat.le_succ r) q hq),
          (hcd_r.differentiable one_ne_zero q).derivWithin (hu q hq),
          ← iteratedDeriv_succ]
        exact hderiv (r + 1) le_rfl q hq)
    have hcombine :
        2 * (C * B ^ r) ^ (1 - α) * (C * B ^ (r + 1)) ^ α = 2 * C * B ^ s := by
      rcases eq_or_lt_of_le hC with rfl | hC_pos
      · simp [Real.zero_rpow hα.1.ne']
      · rw [Real.mul_rpow hC (pow_nonneg hB_pos.le r),
          Real.mul_rpow hC (pow_nonneg hB_pos.le (r + 1)),
          ← Real.rpow_natCast B r, ← Real.rpow_natCast B (r + 1),
          ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hB_pos.le]
        have hC_comb : C ^ (1 - α) * C ^ α = C := by
          rw [← Real.rpow_add hC_pos, sub_add_cancel, Real.rpow_one]
        have hB_comb :
            B ^ ((r : ℝ) * (1 - α)) * B ^ (((r + 1 : ℕ) : ℝ) * α) = B ^ s := by
          rw [← Real.rpow_add hB_pos]
          congr 1
          push_cast
          linarith
        calc 2 * (C ^ (1 - α) * B ^ ((r : ℝ) * (1 - α))) *
                (C ^ α * B ^ (((r + 1 : ℕ) : ℝ) * α))
            = 2 * (C ^ (1 - α) * C ^ α) *
                (B ^ ((r : ℝ) * (1 - α)) * B ^ (((r + 1 : ℕ) : ℝ) * α)) := by ring
          _ = 2 * C * B ^ s := by rw [hC_comb, hB_comb]
    exact hinterp.trans_eq hcombine
  rw [Real.holderNormIcc_def]
  change (∑ j ∈ Finset.range (r + 1),
      Real.supNormIcc (iteratedDerivWithin j f (Set.Icc (0 : ℝ) 1))) +
    Real.holderSeminormIcc α (iteratedDerivWithin r f (Set.Icc (0 : ℝ) 1)) ≤ _
  linarith

/-- Regularity and top-order Hölder continuity certificate on $[0, 1]$ from derivative bounds
up to order $\lfloor s \rfloor^* + 1$. -/
theorem contDiffOn_and_holder_of_iteratedDeriv_bounds {s C B : ℝ} {f : ℝ → ℝ}
    (hs : 0 < s) (hC : 0 ≤ C) (hB : 1 ≤ B)
    (hf : ContDiff ℝ (Real.holderIntPart s + 1) f)
    (hderiv : ∀ j ≤ Real.holderIntPart s + 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv j f q| ≤ C * B ^ j) :
    ContDiffOn ℝ (Real.holderIntPart s) f (Set.Icc (0 : ℝ) 1) ∧
    ∃ H ≥ 0, ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ q' ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin (Real.holderIntPart s) f (Set.Icc (0 : ℝ) 1) q -
        iteratedDerivWithin (Real.holderIntPart s) f (Set.Icc (0 : ℝ) 1) q'| ≤
        H * |q - q'| ^ Real.holderFracPart s := by
  let r : ℕ := Real.holderIntPart s
  let α : ℝ := Real.holderFracPart s
  have hα : α ∈ Set.Ioc (0 : ℝ) 1 := Real.holderFracPart_mem_Ioc hs
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hwithin :
      ∀ j ≤ r + 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin j f (Set.Icc (0 : ℝ) 1) q = iteratedDeriv j f q := fun j hj q hq ↦
    iteratedDerivWithin_eq_iteratedDeriv hu
      (hf.contDiffAt.of_le (by exact_mod_cast hj)) hq
  obtain ⟨hf_r, hcd_r⟩ :=
    contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp (by simpa [r] using hf)
  have hfr_cd : ContDiffOn ℝ 1 (iteratedDerivWithin r f (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) :=
    hcd_r.contDiffOn.congr fun q hq ↦ hwithin r (Nat.le_succ r) q hq
  refine ⟨hf_r.contDiffOn,
    2 * (C * B ^ r) ^ (1 - α) * (C * B ^ (r + 1)) ^ α, by positivity, fun q hq q' hq' ↦ ?_⟩
  refine Real.abs_sub_le_two_mul_rpow hα.1 hα.2 hfr_cd
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) hq hq'
  · rw [hwithin r (Nat.le_succ r) x hx]
    exact hderiv r (Nat.le_succ r) x hx
  · rw [derivWithin_congr (fun y hy ↦ hwithin r (Nat.le_succ r) y hy)
        (hwithin r (Nat.le_succ r) x hx),
      (hcd_r.differentiable one_ne_zero x).derivWithin (hu x hx),
      ← iteratedDeriv_succ]
    exact hderiv (r + 1) le_rfl x hx

end TaperedDerivativesAndInterpolation

end Papers.arxiv_2610_04135
