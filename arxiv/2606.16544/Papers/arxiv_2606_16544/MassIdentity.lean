module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujin Guo, Yong Luo, Juncheng Wei,
   "Complete Classification and Nondegeneracy of $N$-Component Cubic Nonlinear Schrödinger
   System in ${\mathbb R}$", arXiv:2606.16544 (v1), https://arxiv.org/abs/2606.16544v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16544.ConstantsOfMotion
public import Papers.arxiv_2606_16544.MultipleParameters

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases

/-!
# Blockwise Algebraic Identity, Exact $L^2$-Mass Formula, Orthonormality Obstruction, and Witnesses

This module formalizes under standard Lean axioms the blockwise pointwise algebraic identity,
the exact whole-line $L^2(\mathbb{R})$-mass formula for spectral blocks, the characterization of
componentwise $L^2$-normalized repeated-parameter solitons, the nonexistence of equal-mass
orthogonal and orthonormal solutions for $N \ge 2$, and concrete intended-domain joint non-vacuity
witnesses for the one-dimensional $N$-component cubic nonlinear Schrödinger system

$$-u_i'' - 2\left(\sum_{j=1}^N u_j^2\right) u_i = \nu_i u_i \quad \text{in } \mathbb{R},
  \qquad i = 1, \dots, N.$$

1. **Blockwise pointwise algebraic identity (`nls_block_algebraic_identity`)**:
   For strictly increasing spectral parameters $\mu_1 < \dots < \mu_K$ with multiplicities
   $k_1 + \dots + k_K = N$ and any weak $H^1(\mathbb{R})^N$ solution $u$ whose spectral blocks
   $I_\alpha$ are all nontrivial, combining the nonlinear Wronskian block-locking reduction with
   the distinct-parameter algebraic identity yields
   $$\sum_{j \in I_\alpha} \left[(u_j')^2 + (S + \mu_\alpha) u_j^2\right]
     + \sum_{\beta \neq \alpha} \sum_{j \in I_\alpha} \sum_{l \in I_\beta}
         \frac{(u_j' u_l - u_j u_l')^2}{\mu_\beta - \mu_\alpha} = 0$$
   everywhere on $\mathbb{R}$, without requiring negativity of $\mu_\alpha$.
2. **Exact spectral-block and componentwise $L^2(\mathbb{R})$-mass formulas
   (`integral_sum_sq_h1Rep_spectralBlock`, `integral_sum_sq_h1Rep_spectralBlock_eq_and_pos`,
   `integral_sq_h1Rep_multiLiftSolH1_of_mem`)**:
   When $\mu_1 < \dots < \mu_K < 0$, every nontrivial spectral block $I_\alpha$ has exact mass
   $$\int_{\mathbb{R}} \sum_{i \in I_\alpha} u_i(x)^2 \, dx = 2\sqrt{|\mu_\alpha|} > 0,$$
   and each component $i \in I_\alpha$ of a lifted soliton $U^{a, n}$ has mass
   $2\sqrt{|\mu_\alpha|} (n_i^{(\alpha)})^2$.
3. **Componentwise $L^2$-normalized repeated-parameter solitons (`normalized_multiLiftSolH1_iff`)**:
   A lifted soliton $U^{a, n} \in \mathcal{M}_{\mathrm{multi}}$ satisfies
   $\int_{\mathbb{R}} (U_i^{a, n})^2 = 1$ for all $i = 1, \dots, N$ if and only if
   $\sqrt{|\mu_\alpha|} = k_\alpha / 2$ and $(n_i^{(\alpha)})^2 = 1 / k_\alpha$ for every block
   $\alpha$ and every $i \in I_\alpha$.
4. **Nonexistence of equal-mass orthogonal and orthonormal solutions for $N \ge 2$
   (`not_exists_equal_mass_orthogonal_isNLSSolution`, `not_exists_orthonormal_isNLSSolution`)**:
   For $N \ge 2$ and arbitrary negative spectral parameters $\nu_1, \dots, \nu_N < 0$, the cubic
   NLS system admits no $H^1(\mathbb{R})^N$ solution whose components are pairwise
   $L^2(\mathbb{R})$-orthogonal with a common positive $L^2$-mass $c > 0$ (in particular $c = 1$).
5. **Intended-domain joint non-vacuity witnesses (`exists_twoComponent_distinct_soliton_witness`,
   `exists_threeComponent_normalized_multi_witness`)**:
   Explicit $N = 2$ distinct-parameter 2-soliton ($\mu = (-4, -1)$, $a = (1, 1)$) and
   $(N, K) = (3, 2)$ repeated-parameter componentwise-normalized soliton ($k = (2, 1)$,
   $\mu = (-1, -1/4)$, $a = (1, 1)$) simultaneously inhabiting the classification, nondegeneracy,
   orthogonality, algebraic-identity, and $L^2$-mass theorems.

## Main declarations

* `Papers.arxiv_2606_16544.nls_block_algebraic_identity`:
  blockwise pointwise algebraic identity for repeated spectral parameters.
* `Papers.arxiv_2606_16544.integral_sum_sq_h1Rep_spectralBlock`,
  `Papers.arxiv_2606_16544.integral_sum_sq_h1Rep_spectralBlock_eq_and_pos`,
  `Papers.arxiv_2606_16544.integral_sq_h1Rep_multiLiftSolH1_of_mem`:
  exact spectral-block and componentwise $L^2(\mathbb{R})$-mass formulas.
* `Papers.arxiv_2606_16544.normalized_multiLiftSolH1_iff`:
  characterization of componentwise unit-$L^2$-norm solitons in $\mathcal{M}_{\mathrm{multi}}$.
* `Papers.arxiv_2606_16544.not_exists_equal_mass_orthogonal_isNLSSolution`,
  `Papers.arxiv_2606_16544.not_exists_orthonormal_isNLSSolution`:
  nonexistence of pairwise orthogonal equal-nonzero-mass and orthonormal $H^1(\mathbb{R})^N$
  solutions for $N \ge 2$.
* `Papers.arxiv_2606_16544.exists_twoComponent_distinct_soliton_witness`,
  `Papers.arxiv_2606_16544.exists_threeComponent_normalized_multi_witness`:
  concrete intended-domain joint non-vacuity witnesses.

## Source correspondence

* `GLW-Classifycation-Nsystem-2026-06-14.tex`:
  * `\label{thm:algiden}` and `\label{eq:algebraic-identity}` (lines 645–662 and 2918–3244):
    `Papers.arxiv_2606_16544.nls_block_algebraic_identity`.
  * `\label{thm L2iden}` and `\label{L2ident}` (lines 621–631, 679–685, and 3258–3510):
    `Papers.arxiv_2606_16544.integral_sum_sq_h1Rep_spectralBlock`,
    `Papers.arxiv_2606_16544.integral_sum_sq_h1Rep_spectralBlock_eq_and_pos`,
    `Papers.arxiv_2606_16544.integral_sq_h1Rep_multiLiftSolH1_of_mem`.
  * `\label{rem:normalized-solutions}` (lines 669–698):
    `Papers.arxiv_2606_16544.normalized_multiLiftSolH1_iff`.
  * Section 1.2 nonexistence remark for orthonormal solutions (lines 700–706):
    `Papers.arxiv_2606_16544.not_exists_equal_mass_orthogonal_isNLSSolution`,
    `Papers.arxiv_2606_16544.not_exists_orthonormal_isNLSSolution`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_16544

open MeasureTheory Set
open scoped ContDiff

/-! ### Section 1: Blockwise pointwise algebraic identity -/

private lemma deriv_h1Rep_blockLiftH1_of_mem {K N : ℕ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) (n : (α : Fin K) → BlockVec N mult α)
    {V : H1RN K} (hV : ∀ γ : Fin K, ContDiff ℝ 1 (h1Rep (V γ)))
    {α : Fin K} {j : Fin N} (hj : j ∈ spectralBlock (N := N) mult α) (x : ℝ) :
    deriv (h1Rep (blockLiftH1 mult hsum n V j)) x =
      n α ⟨j, hj⟩ * deriv (h1Rep (V α)) x := by
  have hrep : h1Rep (blockLiftH1 mult hsum n V j) = fun t ↦ n α ⟨j, hj⟩ * h1Rep (V α) t := by
    ext t
    rw [blockLiftH1_apply_of_mem hsum n V hj, h1Rep_smul, Pi.smul_apply, smul_eq_mul]
  rw [hrep]
  exact deriv_const_mul (n α ⟨j, hj⟩) ((hV α).differentiable one_ne_zero x)

private lemma sum_wronskian_sq_blockLiftH1_blocks {K N : ℕ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N)
    {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ γ : Fin K, n γ ∈ Metric.sphere (0 : BlockVec N mult γ) 1)
    {V : H1RN K} (hV : ∀ γ : Fin K, ContDiff ℝ 1 (h1Rep (V γ)))
    (α β : Fin K) (x : ℝ) :
    (∑ j ∈ spectralBlock (N := N) mult α,
      ∑ l ∈ spectralBlock (N := N) mult β,
        (deriv (h1Rep (blockLiftH1 mult hsum n V j)) x *
            h1Rep (blockLiftH1 mult hsum n V l) x -
          h1Rep (blockLiftH1 mult hsum n V j) x *
            deriv (h1Rep (blockLiftH1 mult hsum n V l)) x) ^ 2) =
      (deriv (h1Rep (V α)) x * h1Rep (V β) x -
        h1Rep (V α) x * deriv (h1Rep (V β)) x) ^ 2 := by
  let W : ℝ :=
    (deriv (h1Rep (V α)) x * h1Rep (V β) x - h1Rep (V α) x * deriv (h1Rep (V β)) x) ^ 2
  rw [← (spectralBlock (N := N) mult α).sum_attach]
  have houter :
      (∑ j ∈ (spectralBlock (N := N) mult α).attach,
        ∑ l ∈ spectralBlock (N := N) mult β,
          (deriv (h1Rep (blockLiftH1 mult hsum n V j.1)) x *
              h1Rep (blockLiftH1 mult hsum n V l) x -
            h1Rep (blockLiftH1 mult hsum n V j.1) x *
              deriv (h1Rep (blockLiftH1 mult hsum n V l)) x) ^ 2) =
        ∑ j : spectralBlock (N := N) mult α, (n α j) ^ 2 * W := by
    rw [Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← (spectralBlock (N := N) mult β).sum_attach]
    have hinner :
        (∑ l ∈ (spectralBlock (N := N) mult β).attach,
          (deriv (h1Rep (blockLiftH1 mult hsum n V j.1)) x *
              h1Rep (blockLiftH1 mult hsum n V l.1) x -
            h1Rep (blockLiftH1 mult hsum n V j.1) x *
              deriv (h1Rep (blockLiftH1 mult hsum n V l.1)) x) ^ 2) =
          ∑ l : spectralBlock (N := N) mult β, (n β l) ^ 2 * ((n α j) ^ 2 * W) := by
      rw [Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [deriv_h1Rep_blockLiftH1_of_mem hsum n hV j.2 x,
        deriv_h1Rep_blockLiftH1_of_mem hsum n hV l.2 x,
        blockLiftH1_apply_of_mem hsum n V j.2,
        blockLiftH1_apply_of_mem hsum n V l.2,
        h1Rep_smul, h1Rep_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      dsimp only [W]
      ring
    rw [hinner, ← Finset.sum_mul, mem_sphere_zero_one_iff_sum_sq.mp (hn β), one_mul]
  rw [houter, ← Finset.sum_mul, mem_sphere_zero_one_iff_sum_sq.mp (hn α), one_mul]

/-- **Blockwise pointwise algebraic identity for repeated spectral parameters**: let
$\mu_1 < \dots < \mu_K$ (`StrictMono μ`) have multiplicities $k_1 + \dots + k_K = N$, with spectral
blocks $I_\alpha$ and repeated parameter list $\nu_i = \mu_\alpha$ ($i \in I_\alpha$). For any weak
$H^1(\mathbb{R})^N$ solution `u` whose spectral blocks satisfy
$\sum_{i \in I_\alpha} u_i^2 \not\equiv 0$ for all $\alpha$, every block $\alpha$ and point
$x \in \mathbb{R}$ satisfy
$$\sum_{j \in I_\alpha} \left[(u_j'(x))^2 + (S(x) + \mu_\alpha) u_j(x)^2\right]
  + \sum_{\beta \neq \alpha} \sum_{j \in I_\alpha} \sum_{l \in I_\beta}
      \frac{(u_j'(x) u_l(x) - u_j(x) u_l'(x))^2}{\mu_\beta - \mu_\alpha} = 0.$$ -/
theorem nls_block_algebraic_identity {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) (hμ_mono : StrictMono μ)
    {u : H1RN N} (hu : IsNLSSolution (multiSpectralParams μ mult hsum) u)
    (hblock : ∀ α : Fin K,
      (fun x : ℝ ↦ ∑ i ∈ spectralBlock (N := N) mult α, (h1Rep (u i) x) ^ 2) ≠ 0)
    (α : Fin K) (x : ℝ) :
    ∑ j ∈ spectralBlock (N := N) mult α,
        ((deriv (h1Rep (u j)) x) ^ 2 +
          (nlsDensity (fun l ↦ h1Rep (u l)) x + μ α) * (h1Rep (u j) x) ^ 2) +
      ∑ β ∈ Finset.univ.erase α,
        ∑ j ∈ spectralBlock (N := N) mult α,
          ∑ l ∈ spectralBlock (N := N) mult β,
            (deriv (h1Rep (u j)) x * h1Rep (u l) x -
              h1Rep (u j) x * deriv (h1Rep (u l)) x) ^ 2 / (μ β - μ α) = 0 := by
  obtain ⟨n, V, hn, hV_sol, -, rfl⟩ := exists_blockLiftH1_of_isNLSSolution hsum hu hblock
  have hV_c1 : ∀ γ : Fin K, ContDiff ℝ 1 (h1Rep (V γ)) :=
    fun γ ↦ (hV_sol.contDiff_h1Rep γ).of_le (by simp)
  have hfirst :
      (∑ j ∈ spectralBlock (N := N) mult α,
        ((deriv (h1Rep (blockLiftH1 mult hsum n V j)) x) ^ 2 +
          (nlsDensity (fun l ↦ h1Rep (blockLiftH1 mult hsum n V l)) x + μ α) *
            (h1Rep (blockLiftH1 mult hsum n V j) x) ^ 2)) =
        (deriv (h1Rep (V α)) x) ^ 2 +
          (nlsDensity (fun γ ↦ h1Rep (V γ)) x + μ α) * (h1Rep (V α) x) ^ 2 := by
    rw [Finset.sum_add_distrib, sum_sq_deriv_h1Rep_blockLiftH1_block hsum hn hV_c1 α x,
      ← Finset.mul_sum, nlsDensity_blockLiftH1 hsum hn V x,
      sum_sq_h1Rep_blockLiftH1_block hsum hn V α x]
  have hsecond :
      (∑ β ∈ Finset.univ.erase α,
        ∑ j ∈ spectralBlock (N := N) mult α,
          ∑ l ∈ spectralBlock (N := N) mult β,
            (deriv (h1Rep (blockLiftH1 mult hsum n V j)) x *
                h1Rep (blockLiftH1 mult hsum n V l) x -
              h1Rep (blockLiftH1 mult hsum n V j) x *
                deriv (h1Rep (blockLiftH1 mult hsum n V l)) x) ^ 2 / (μ β - μ α)) =
        ∑ β ∈ Finset.univ.erase α,
          (deriv (h1Rep (V α)) x * h1Rep (V β) x -
            h1Rep (V α) x * deriv (h1Rep (V β)) x) ^ 2 / (μ β - μ α) := by
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp_rw [← Finset.sum_div]
    rw [sum_wronskian_sq_blockLiftH1_blocks hsum hn hV_c1 α β x]
  rw [hfirst, hsecond]
  exact nls_distinct_algebraic_identity hμ_mono hV_sol α x

/-! ### Section 2: Exact spectral-block and componentwise $L^2(\mathbb{R})$-mass formulas -/

/-- **Exact spectral-block $L^2(\mathbb{R})$-mass identity**: let $\mu_1 < \dots < \mu_K < 0$ have
multiplicities $k_1 + \dots + k_K = N$ and spectral blocks $I_\alpha$. For any weak
$H^1(\mathbb{R})^N$ solution `u` with $\sum_{i \in I_\alpha} u_i^2 \not\equiv 0$ in every spectral
block, each block $\alpha$ satisfies
$$\int_{\mathbb{R}} \left(\sum_{i \in I_\alpha} u_i(x)^2\right) dx = 2\sqrt{|\mu_\alpha|}.$$ -/
theorem integral_sum_sq_h1Rep_spectralBlock {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N)
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ α : Fin K, μ α < 0)
    {u : H1RN N} (hu : IsNLSSolution (multiSpectralParams μ mult hsum) u)
    (hblock : ∀ α : Fin K,
      (fun x : ℝ ↦ ∑ i ∈ spectralBlock (N := N) mult α, (h1Rep (u i) x) ^ 2) ≠ 0)
    (α : Fin K) :
    ∫ x : ℝ, (∑ i ∈ spectralBlock (N := N) mult α, (h1Rep (u i) x) ^ 2) =
      2 * Real.sqrt |μ α| := by
  obtain ⟨n, V, hn, hV_sol, hV_ne, rfl⟩ := exists_blockLiftH1_of_isNLSSolution hsum hu hblock
  have hcongr :
      (fun x : ℝ ↦ ∑ i ∈ spectralBlock (N := N) mult α,
        (h1Rep (blockLiftH1 mult hsum n V i) x) ^ 2) =
      fun x : ℝ ↦ (h1Rep (V α) x) ^ 2 :=
    funext (sum_sq_h1Rep_blockLiftH1_block hsum hn V α)
  rw [hcongr]
  exact integral_sq_h1Rep_eq_two_sqrt_abs_of_distinct hμ_mono hμ_neg hV_sol hV_ne α

/-- Exact spectral-block $L^2(\mathbb{R})$-mass identity together with strict positivity
$2\sqrt{|\mu_\alpha|} > 0$. -/
theorem integral_sum_sq_h1Rep_spectralBlock_eq_and_pos {K N : ℕ} {μ : Fin K → ℝ}
    {mult : Fin K → ℕ} (hsum : ∑ α : Fin K, mult α = N)
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ α : Fin K, μ α < 0)
    {u : H1RN N} (hu : IsNLSSolution (multiSpectralParams μ mult hsum) u)
    (hblock : ∀ α : Fin K,
      (fun x : ℝ ↦ ∑ i ∈ spectralBlock (N := N) mult α, (h1Rep (u i) x) ^ 2) ≠ 0)
    (α : Fin K) :
    ∫ x : ℝ, (∑ i ∈ spectralBlock (N := N) mult α, (h1Rep (u i) x) ^ 2) =
        2 * Real.sqrt |μ α| ∧
      0 < 2 * Real.sqrt |μ α| :=
  ⟨integral_sum_sq_h1Rep_spectralBlock hsum hμ_mono hμ_neg hu hblock α,
    mul_pos two_pos (Real.sqrt_pos.mpr (abs_pos.mpr (hμ_neg α).ne))⟩

/-- Componentwise $L^2(\mathbb{R})$-mass formula for a lifted repeated-parameter soliton
$U^{a, n}$: for $\mu_1 < \dots < \mu_K < 0$, $a \in (\mathbb{R} \setminus \{0\})^K$, and
$i \in I_\alpha$,
$$\int_{\mathbb{R}} (U_i^{a, n}(x))^2 \, dx = 2\sqrt{|\mu_\alpha|} \, (n_i^{(\alpha)})^2.$$ -/
theorem integral_sq_h1Rep_multiLiftSolH1_of_mem {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N)
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ α : Fin K, μ α < 0)
    {a : Fin K → ℝ} (ha : ∀ α : Fin K, a α ≠ 0)
    (n : (α : Fin K) → BlockVec N mult α)
    {α : Fin K} {i : Fin N} (hi : i ∈ spectralBlock (N := N) mult α) :
    ∫ x : ℝ, (h1Rep (multiLiftSolH1 μ mult hsum a n i) x) ^ 2 =
      2 * Real.sqrt |μ α| * (n α ⟨i, hi⟩) ^ 2 := by
  have hfun :
      (fun x : ℝ ↦ (h1Rep (multiLiftSolH1 μ mult hsum a n i) x) ^ 2) =
      fun x : ℝ ↦ (n α ⟨i, hi⟩) ^ 2 * (h1Rep (detSolH1 μ a α) x) ^ 2 := by
    ext x
    rw [multiLiftSolH1_apply_of_mem μ mult hsum a n hi, h1Rep_smul, Pi.smul_apply,
      smul_eq_mul, mul_pow]
  rw [hfun, integral_const_mul,
    integral_sq_h1Rep_eq_two_sqrt_abs_of_distinct hμ_mono hμ_neg
      (isNLSSolution_detSolH1 hμ_mono hμ_neg ha) (detSolH1_ne_zero hμ_mono hμ_neg ha) α]
  ring

/-! ### Section 3: Characterization of componentwise $L^2$-normalized solutions -/

/-- **Characterization of componentwise $L^2(\mathbb{R})$-normalized repeated-parameter solitons**:
for $\mu_1 < \dots < \mu_K < 0$, $a \in (\mathbb{R} \setminus \{0\})^K$, and unit-sphere weights
$n^{(\alpha)} \in \mathbb{S}^{k_\alpha - 1}$, the lifted soliton $U^{a, n}$ has unit $L^2$-mass in
every component $i \in \{1, \dots, N\}$ if and only if $\sqrt{|\mu_\alpha|} = k_\alpha / 2$ and
$(n_i^{(\alpha)})^2 = 1 / k_\alpha$ for every block $\alpha$ and every $i \in I_\alpha$. -/
theorem normalized_multiLiftSolH1_iff {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N)
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ α : Fin K, μ α < 0)
    {a : Fin K → ℝ} (ha : ∀ α : Fin K, a α ≠ 0)
    {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1) :
    (∀ i : Fin N, ∫ x : ℝ, (h1Rep (multiLiftSolH1 μ mult hsum a n i) x) ^ 2 = 1) ↔
      ∀ α : Fin K,
        Real.sqrt |μ α| = (mult α : ℝ) / 2 ∧
          ∀ i : spectralBlock (N := N) mult α, (n α i) ^ 2 = 1 / (mult α : ℝ) := by
  constructor
  · intro hnorm α
    have hmult_pos : 0 < mult α := pos_mult_of_mem_sphere_zero_one hsum (hn α)
    have hmult_ne : (mult α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmult_pos.ne'
    have hcomp : ∀ j : spectralBlock (N := N) mult α,
        2 * Real.sqrt |μ α| * (n α j) ^ 2 = 1 := fun j ↦ by
      rw [← integral_sq_h1Rep_multiLiftSolH1_of_mem hsum hμ_mono hμ_neg ha n j.2]
      exact hnorm j.1
    have hsum_block : 2 * Real.sqrt |μ α| = (mult α : ℝ) := by
      calc 2 * Real.sqrt |μ α|
          = 2 * Real.sqrt |μ α| * ∑ j : spectralBlock (N := N) mult α, (n α j) ^ 2 := by
            rw [mem_sphere_zero_one_iff_sum_sq.mp (hn α), mul_one]
        _ = ∑ j : spectralBlock (N := N) mult α, (2 * Real.sqrt |μ α| * (n α j) ^ 2) := by
            rw [Finset.mul_sum]
        _ = ∑ _j : spectralBlock (N := N) mult α, (1 : ℝ) :=
            Finset.sum_congr rfl fun j _ ↦ hcomp j
        _ = (mult α : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
              card_spectralBlock hsum α, nsmul_eq_mul, mul_one]
    refine ⟨by linarith, fun j ↦ ?_⟩
    have hj := hcomp j
    rw [hsum_block] at hj
    field_simp [hmult_ne]
    linarith
  · intro hrhs i
    set α := blockOfIndex mult hsum i
    have hi : i ∈ spectralBlock (N := N) mult α := blockOfIndex_mem mult hsum i
    have hmult_ne : (mult α : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pos_mult_of_mem_sphere_zero_one hsum (hn α)).ne'
    rw [integral_sq_h1Rep_multiLiftSolH1_of_mem hsum hμ_mono hμ_neg ha n hi,
      (hrhs α).1, (hrhs α).2 ⟨i, hi⟩]
    field_simp [hmult_ne]

/-! ### Section 4: Nonexistence of equal-mass orthogonal and orthonormal solutions for $N \ge 2$ -/

/-- **Nonexistence of pairwise orthogonal equal-nonzero-mass $H^1(\mathbb{R})^N$ solutions**:
for $N \ge 2$ and any negative spectral parameters $\nu_1, \dots, \nu_N < 0$, there is no weak
$H^1(\mathbb{R})^N$ solution of the cubic NLS system whose components are pairwise
$L^2(\mathbb{R})$-orthogonal and share a common positive $L^2$-mass $c > 0$. -/
theorem not_exists_equal_mass_orthogonal_isNLSSolution {N : ℕ} (hN : 2 ≤ N)
    {ν : Fin N → ℝ} (hν_neg : ∀ i : Fin N, ν i < 0) :
    ¬ ∃ (u : H1RN N) (c : ℝ),
        0 < c ∧
        IsNLSSolution ν u ∧
        (∀ i j : Fin N, i ≠ j → ∫ x : ℝ, h1Rep (u i) x * h1Rep (u j) x = 0) ∧
        ∀ i : Fin N, ∫ x : ℝ, (h1Rep (u i) x) ^ 2 = c := by
  rintro ⟨u, c, hc_pos, hu, horth, hmass⟩
  have hu_ne : ∀ i : Fin N, u i ≠ 0 := fun i hu0 ↦ by
    have h0 : ∫ x : ℝ, (h1Rep (u i) x) ^ 2 = 0 := by
      simp [hu0]
    linarith [hmass i]
  have hν_inj : Function.Injective ν := fun i j hν_eq ↦ by
    by_contra hij
    exact hu.ne_of_integral_mul_eq_zero (hu_ne i) (hu_ne j) (horth i j hij) hν_eq
  have hsqrt : ∀ i : Fin N, 2 * Real.sqrt |ν i| = c := fun i ↦ by
    rw [← integral_sq_h1Rep_eq_two_sqrt_abs_of_injective hν_inj hν_neg hu (hu_ne i)]
    exact hmass i
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := by
    intro h
    have hval := congrArg Fin.val h
    norm_num [i₀, i₁] at hval
  have hsq_eq : Real.sqrt |ν i₀| = Real.sqrt |ν i₁| := by
    linarith [hsqrt i₀, hsqrt i₁]
  have habs_eq : |ν i₀| = |ν i₁| := by
    calc |ν i₀|
        = (Real.sqrt |ν i₀|) ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
      _ = (Real.sqrt |ν i₁|) ^ 2 := by rw [hsq_eq]
      _ = |ν i₁| := Real.sq_sqrt (abs_nonneg _)
  rw [abs_of_neg (hν_neg i₀), abs_of_neg (hν_neg i₁)] at habs_eq
  exact hi_ne (hν_inj (neg_inj.mp habs_eq))

/-- **Nonexistence of $L^2(\mathbb{R})$-orthonormal $H^1(\mathbb{R})^N$ solutions for $N \ge 2$**,
resolving the conjecture of Frank, Gontier, and Lewin and of Guo, Luo, and Wei: for $N \ge 2$ and
any negative spectral parameters $\nu_1, \dots, \nu_N < 0$, the $N$-component cubic NLS system
admits no $H^1(\mathbb{R})^N$ solution with pairwise $L^2(\mathbb{R})$-orthogonal unit-mass
components. -/
theorem not_exists_orthonormal_isNLSSolution {N : ℕ} (hN : 2 ≤ N)
    {ν : Fin N → ℝ} (hν_neg : ∀ i : Fin N, ν i < 0) :
    ¬ ∃ u : H1RN N,
        IsNLSSolution ν u ∧
        (∀ i j : Fin N, i ≠ j → ∫ x : ℝ, h1Rep (u i) x * h1Rep (u j) x = 0) ∧
        ∀ i : Fin N, ∫ x : ℝ, (h1Rep (u i) x) ^ 2 = 1 := by
  rintro ⟨u, hu, horth, hmass⟩
  exact not_exists_equal_mass_orthogonal_isNLSSolution hN hν_neg
    ⟨u, 1, zero_lt_one, hu, horth, hmass⟩

/-! ### Section 5: Concrete intended-domain joint non-vacuity witnesses -/

/-- **Concrete $N = 2$ distinct-parameter 2-soliton non-vacuity witness**: the determinant
2-soliton $U = U^a \in H^1(\mathbb{R})^2$ with $\mu = (-4, -1)$ and $a = (1, 1)$ simultaneously
satisfies `StrictMono μ`, `∀ i, μ i < 0`, `∀ i, a i ≠ 0`, `IsNLSSolution μ U`, `∀ i, U i ≠ 0`,
$\dim_{\mathbb{R}} \ker_{H^1(\mathbb{R})^2} \mathcal{L}_U = 2$, $\int_{\mathbb{R}} U_0^2 = 4$,
$\int_{\mathbb{R}} U_1^2 = 2$, and $\int_{\mathbb{R}} U_0 U_1 = 0$. -/
theorem exists_twoComponent_distinct_soliton_witness :
    ∃ (μ a : Fin 2 → ℝ) (U : H1RN 2),
      U = detSolH1 μ a ∧
      StrictMono μ ∧
      (∀ i : Fin 2, μ i < 0) ∧
      (∀ i : Fin 2, a i ≠ 0) ∧
      IsNLSSolution μ U ∧
      (∀ i : Fin 2, U i ≠ 0) ∧
      Module.finrank ℝ (h1KernelSubmodule μ U) = 2 ∧
      (∫ x : ℝ, (h1Rep (U 0) x) ^ 2 = 4) ∧
      (∫ x : ℝ, (h1Rep (U 1) x) ^ 2 = 2) ∧
      ∫ x : ℝ, h1Rep (U 0) x * h1Rep (U 1) x = 0 := by
  let μ₂ : Fin 2 → ℝ := ![-4, -1]
  let a₂ : Fin 2 → ℝ := ![1, 1]
  let U₂ : H1RN 2 := detSolH1 μ₂ a₂
  have hμ_mono : StrictMono μ₂ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [μ₂] at hij ⊢
  have hμ_neg : ∀ i : Fin 2, μ₂ i < 0 := by
    intro i
    fin_cases i <;> norm_num [μ₂]
  have ha : ∀ i : Fin 2, a₂ i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [a₂]
  have hsol : IsNLSSolution μ₂ U₂ := isNLSSolution_detSolH1 hμ_mono hμ_neg ha
  have hne : ∀ i : Fin 2, U₂ i ≠ 0 := detSolH1_ne_zero hμ_mono hμ_neg ha
  have hmass0 : ∫ x : ℝ, (h1Rep (U₂ 0) x) ^ 2 = 4 := by
    rw [integral_sq_h1Rep_eq_two_sqrt_abs_of_distinct hμ_mono hμ_neg hsol hne 0]
    have h4 : |μ₂ 0| = (2 : ℝ) ^ 2 := by norm_num [μ₂]
    rw [h4, Real.sqrt_sq (by norm_num)]
    norm_num
  have hmass1 : ∫ x : ℝ, (h1Rep (U₂ 1) x) ^ 2 = 2 := by
    rw [integral_sq_h1Rep_eq_two_sqrt_abs_of_distinct hμ_mono hμ_neg hsol hne 1]
    have h1 : |μ₂ 1| = 1 := by norm_num [μ₂]
    rw [h1, Real.sqrt_one, mul_one]
  have horth : ∫ x : ℝ, h1Rep (U₂ 0) x * h1Rep (U₂ 1) x = 0 :=
    integral_mul_h1Rep_eq_zero_of_ne_spectral hsol (hμ_neg 0) (hμ_neg 1) (by norm_num [μ₂])
  exact ⟨μ₂, a₂, U₂, rfl, hμ_mono, hμ_neg, ha, hsol, hne,
    finrank_h1KernelSubmodule_detSolH1 hμ_mono hμ_neg ha, hmass0, hmass1, horth⟩

/-- **Concrete $(N, K) = (3, 2)$ repeated-parameter normalized soliton non-vacuity witness**:
with multiplicities $k = (2, 1)$ ($k_0 + k_1 = 3$), distinct negative spectral parameters
$\mu = (-1, -1/4)$, amplitudes $a = (1, 1)$, and unit vectors
$n^{(0)} = (1/\sqrt{2}, 1/\sqrt{2}) \in \mathbb{S}^1$ and $n^{(1)} = (1) \in \mathbb{S}^0$, the
lifted 3-component soliton $U = U^{a, n} \in H^1(\mathbb{R})^3$ simultaneously belongs to
$\mathcal{M}_{\mathrm{multi}}$, solves the repeated-parameter cubic NLS system with nonvanishing
spectral blocks, has 3-dimensional linearized kernel equal to $T_{U^{a, n}}
\mathcal{M}_{\mathrm{multi}}$, has block $L^2$-masses $2$ and $1$, and has unit $L^2$-mass in each
of its three components. -/
theorem exists_threeComponent_normalized_multi_witness :
    ∃ (μ : Fin 2 → ℝ) (mult : Fin 2 → ℕ) (hsum : ∑ α : Fin 2, mult α = 3)
        (a : Fin 2 → ℝ) (n : (α : Fin 2) → BlockVec 3 mult α) (U : H1RN 3),
      mult 0 = 2 ∧
      mult 1 = 1 ∧
      StrictMono μ ∧
      (∀ α : Fin 2, μ α < 0) ∧
      (∀ α : Fin 2, a α ≠ 0) ∧
      (∀ α : Fin 2, n α ∈ Metric.sphere (0 : BlockVec 3 mult α) 1) ∧
      U = multiLiftSolH1 μ mult hsum a n ∧
      U ∈ multiSolFamily μ mult hsum ∧
      IsNLSSolution (multiSpectralParams μ mult hsum) U ∧
      (∀ α : Fin 2,
        (fun x : ℝ ↦ ∑ i ∈ spectralBlock (N := 3) mult α, (h1Rep (U i) x) ^ 2) ≠ 0) ∧
      Module.finrank ℝ (h1KernelSubmodule (multiSpectralParams μ mult hsum) U) = 3 ∧
      h1KernelSubmodule (multiSpectralParams μ mult hsum) U =
        multiTangentSpace μ mult hsum a n ∧
      (∫ x : ℝ, (∑ i ∈ spectralBlock (N := 3) mult 0, (h1Rep (U i) x) ^ 2) = 2) ∧
      (∫ x : ℝ, (∑ i ∈ spectralBlock (N := 3) mult 1, (h1Rep (U i) x) ^ 2) = 1) ∧
      ∀ i : Fin 3, ∫ x : ℝ, (h1Rep (U i) x) ^ 2 = 1 := by
  let mult₃ : Fin 2 → ℕ := ![2, 1]
  have hsum₃ : ∑ α : Fin 2, mult₃ α = 3 := by
    simp [Fin.sum_univ_two, mult₃]
  let μ₃ : Fin 2 → ℝ := ![-1, -1 / 4]
  let a₃ : Fin 2 → ℝ := ![1, 1]
  let n₃ : (α : Fin 2) → BlockVec 3 mult₃ α :=
    fun α ↦ WithLp.toLp 2 fun _ ↦ if α = 0 then 1 / Real.sqrt 2 else 1
  let U₃ : H1RN 3 := multiLiftSolH1 μ₃ mult₃ hsum₃ a₃ n₃
  have hμ_mono : StrictMono μ₃ :=
    Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr
        ⟨fun h ↦ absurd h (lt_irrefl 0), fun _ ↦ by norm_num [μ₃]⟩,
      Fin.forall_fin_two.mpr
        ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (lt_irrefl 1)⟩⟩
  have hμ_neg : ∀ α : Fin 2, μ₃ α < 0 := by
    intro α
    fin_cases α <;> norm_num [μ₃]
  have ha : ∀ α : Fin 2, a₃ α ≠ 0 := by
    intro α
    fin_cases α <;> norm_num [a₃]
  have hconst : ∀ α : Fin 2,
      (∑ j : spectralBlock (N := 3) mult₃ α, (n₃ α j) ^ 2) =
        (mult₃ α : ℝ) * (if α = 0 then 1 / Real.sqrt 2 else 1) ^ 2 := fun α ↦ by
    change (∑ _j : spectralBlock (N := 3) mult₃ α,
      (if α = 0 then 1 / Real.sqrt 2 else 1) ^ 2) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      card_spectralBlock hsum₃ α, nsmul_eq_mul]
  have hn : ∀ α : Fin 2, n₃ α ∈ Metric.sphere (0 : BlockVec 3 mult₃ α) 1 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [mem_sphere_zero_one_iff_sum_sq, hconst 0]
      have h0 : (mult₃ 0 : ℝ) * (if (0 : Fin 2) = 0 then 1 / Real.sqrt 2 else 1) ^ 2 =
          2 * (1 / Real.sqrt 2) ^ 2 := by
        simp [mult₃]
      rw [h0, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · rw [mem_sphere_zero_one_iff_sum_sq, hconst 1]
      simp [mult₃]
  have hmem : U₃ ∈ multiSolFamily μ₃ mult₃ hsum₃ :=
    multiLiftSolH1_mem_multiSolFamily hsum₃ ha hn
  obtain ⟨hsol, hblock⟩ :=
    isNLSSolution_and_block_ne_zero_of_mem_multiSolFamily hsum₃ hμ_mono hμ_neg hmem
  obtain ⟨hfinrank, hker⟩ := nondegeneracy_multiLiftSolH1 hsum₃ hμ_mono hμ_neg ha hn
  have hsqrt0 : Real.sqrt |μ₃ 0| = 1 := by
    have h1 : |μ₃ 0| = 1 := by norm_num [μ₃]
    rw [h1, Real.sqrt_one]
  have hsqrt1 : Real.sqrt |μ₃ 1| = 1 / 2 := by
    have h1 : |μ₃ 1| = (1 / 2 : ℝ) ^ 2 := by norm_num [μ₃]
    rw [h1, Real.sqrt_sq (by norm_num)]
  have hblock0 :
      ∫ x : ℝ, (∑ i ∈ spectralBlock (N := 3) mult₃ 0, (h1Rep (U₃ i) x) ^ 2) = 2 := by
    rw [integral_sum_sq_h1Rep_spectralBlock hsum₃ hμ_mono hμ_neg hsol hblock 0, hsqrt0, mul_one]
  have hblock1 :
      ∫ x : ℝ, (∑ i ∈ spectralBlock (N := 3) mult₃ 1, (h1Rep (U₃ i) x) ^ 2) = 1 := by
    rw [integral_sum_sq_h1Rep_spectralBlock hsum₃ hμ_mono hμ_neg hsol hblock 1, hsqrt1]
    norm_num
  have hunit : ∀ i : Fin 3, ∫ x : ℝ, (h1Rep (U₃ i) x) ^ 2 = 1 := by
    rw [normalized_multiLiftSolH1_iff hsum₃ hμ_mono hμ_neg ha hn]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · refine ⟨by rw [hsqrt0]; norm_num [mult₃], fun _ ↦ ?_⟩
      change (if (0 : Fin 2) = 0 then 1 / Real.sqrt 2 else 1) ^ 2 = 1 / (mult₃ 0 : ℝ)
      have h0 : (if (0 : Fin 2) = 0 then 1 / Real.sqrt 2 else 1) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
        simp
      rw [h0, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num [mult₃]
    · refine ⟨by rw [hsqrt1]; norm_num [mult₃], fun _ ↦ ?_⟩
      change (if (1 : Fin 2) = 0 then 1 / Real.sqrt 2 else 1) ^ 2 = 1 / (mult₃ 1 : ℝ)
      simp [mult₃]
  exact ⟨μ₃, mult₃, hsum₃, a₃, n₃, U₃, rfl, rfl, hμ_mono, hμ_neg, ha, hn, rfl,
    hmem, hsol, hblock, hfinrank, hker, hblock0, hblock1, hunit⟩

end Papers.arxiv_2606_16544
