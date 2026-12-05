module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, Kawsar Ali, Sujoy Majumder,
   Dilip Chandra Pramanik, "Bohr-type inequalities for certain integral transforms of
   operator-valued analytic functions on shifted disc", arXiv:2610.05194,
   https://arxiv.org/abs/2610.05194. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05194.Preliminaries
public import Papers.arxiv_2610_05194.ExtremalFunctions

import PaperLib.Analysis.Complex.OperatorSchwarzPick.AndersonRovnyak
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Operator-Valued Volterra Bohr Inequality on Shifted Disks

This module formalizes the repaired operator-valued Volterra Bohr inequality, its sharpness,
its scalar specialization on the open unit disk, numerical radius enclosures, and explicit
counterexamples and non-degenerate witnesses from Goutam Haldar, Kawsar Ali, Sujoy Majumder,
and Dilip Chandra Pramanik, *Bohr-type inequalities for certain integral transforms of
operator-valued analytic functions on shifted disc* (`arXiv:2610.05194`), in Lean with
standard Lean axioms:

1. **Repaired operator-valued Volterra Bohr inequality and sharpness on $\Omega_\gamma$**:
   - `volterraBohr_le`: under the repaired unitarity hypothesis `U ∈ unitary (H →L[ℂ] H)` on the
     constant term $A_0 = a_0 U$ ($|a_0| < 1$), every bounded holomorphic map
     $f : \Omega_\gamma \to \mathcal{B}(\mathcal{H})$ ($\|f\|_{H^\infty(\Omega_\gamma)} \le 1$,
     $0 \le \gamma < 1$) satisfies $M_V^f(r) \le r$ for all $0 \le r \le R_\gamma$, where
     $R_\gamma \in (0, 1)$ is the unique positive root of $(3 + \gamma)x + 2\ln(1 - x) = 0$.
   - `volterraBohr_sharp`: for every $r \in (R_\gamma, 1)$ and nontrivial complex Hilbert space
     $\mathcal{H}$, the scalar-multiple Möbius family `extremalOp H γ a` ($a \in (\gamma, 1)$
     close to $1$) with $U = I$ satisfies $M_V^f(r) > r$.
   - `forall_radius_le_volterraRadius` and `theorem_volterraBohr`: maximality of $R_\gamma$ and
     combined statement of the repaired theorem.

2. **Scalar specialization on $\mathbb{D}$ and numerical enclosure**:
   - `shiftedDisk_zero_eq_ball`: identification $\Omega_0 = \mathbb{D}$.
   - `corollary_scalar_volterraBohr_le`, `corollary_scalar_volterraBohr_sharp`, and
     `corollary_scalar_volterraBohr`: scalar Volterra Bohr inequality on $\mathbb{D}$ for all
     holomorphic self-maps $f : \mathbb{D} \to \overline{\mathbb{D}}$ (including $|f(0)| = 1$)
     with sharp radius $R_0 \in (0, 1)$ solving $3x + 2\ln(1 - x) = 0$.
   - `remark_volterraRadius_zero_enclosure`: numerical enclosure $0.5828 < R_0 < 0.5829$.

3. **Errata disproofs and non-degenerate intended-domain witness**:
   - `erratum_volterraBohr_fails_isometry`: counterexample on $\ell^2(\mathbb{N})$ when $U$ is
     the unilateral right shift ($U^* U = I$, $\|U\| = 1$, non-normal).
   - `erratum_volterraBohr_fails_normal_contraction`: counterexample on $\mathbb{C}^2$ when $U$
     is a rank-one orthogonal projection ($U$ normal and self-adjoint, $\|U\| = 1$, non-unitary).
   - `erratum_volterra_sharpness_param_range`: proof that $R_{9/10} < 9/10$, so every
     $a \in (0, R_{9/10})$ gives a negative real scalar coefficient $(a - \gamma)/(1 - a\gamma)$
     in $A_0$, whereas choosing $a \in (\gamma, 1)$ establishes sharpness for
     $0 \le \gamma < 1$.
   - `exists_nondegenerate_volterraBohr_witness`: concrete non-degenerate witness on
     $\ell^2(\mathbb{N})$ with $\gamma = 1/2$, $a_0 = 1/4$, Householder unitary
     $U = I - 2 e_0 \otimes e_0^* \neq I$, non-scalar
     $f(z) = a_0 U + (z/4) e_1 \otimes e_1^*$, and $r = 1/3 \le R_{1/2}$.

## Main declarations

- `volterraBohr_le`, `volterraBohr_sharp`, `forall_radius_le_volterraRadius`,
  `theorem_volterraBohr`.
- `shiftedDisk_zero_eq_ball`, `existsUnique_volterraRadius_zero`,
  `corollary_scalar_volterraBohr_le`, `corollary_scalar_volterraBohr_sharp`,
  `corollary_scalar_volterraBohr`, `remark_volterraRadius_zero_enclosure`.
- `erratum_volterraBohr_fails_isometry`, `erratum_volterraBohr_fails_normal_contraction`,
  `erratum_volterra_sharpness_param_range`, `exists_nondegenerate_volterraBohr_witness`.

## Source correspondence

- Section 3, Theorem 3.2 and Section 5 (proof of Theorem 3.2):
  `volterraBohr_le`, `volterraBohr_sharp`, `forall_radius_le_volterraRadius`,
  `theorem_volterraBohr` (with repaired unitarity condition `U ∈ unitary (H →L[ℂ] H)`).
- Section 3, Remark 3.2, Corollary 3.2, and Remark 3.3:
  `shiftedDisk_zero_eq_ball`, `corollary_scalar_volterraBohr_le`,
  `corollary_scalar_volterraBohr_sharp`, `corollary_scalar_volterraBohr`,
  `remark_volterraRadius_zero_enclosure` (correcting the subscript typo `R_\gamma` to `R_0`).
- Section 5, sharpness parameter range:
  `erratum_volterra_sharpness_param_range`.
-/

public section
namespace Papers.arxiv_2610_05194
noncomputable section

open Complex Filter Finset Metric Set
open scoped BigOperators InnerProductSpace Topology

/-! ### Private Operator, Taylor Coefficient, and Majorant Helpers -/

private lemma isStarNormal_smul_of_mem_unitary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a₀ : ℂ) {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    IsStarNormal (a₀ • U) := by
  rw [isStarNormal_iff]
  change star (a₀ • U) * (a₀ • U) = (a₀ • U) * star (a₀ • U)
  rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    Unitary.star_mul_self_of_mem hU, mul_smul_comm, smul_mul_assoc, smul_smul,
    Unitary.mul_star_self_of_mem hU, mul_comm]

private lemma norm_one_sub_star_mul_self_smul_unitary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a₀ : ℂ} (ha₀ : ‖a₀‖ ≤ 1) {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    ‖(1 : H →L[ℂ] H) - star (a₀ • U) * (a₀ • U)‖ ≤ 1 - ‖a₀‖ ^ 2 := by
  have hstar : star (a₀ • U) * (a₀ • U) = ((‖a₀‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      Unitary.star_mul_self_of_mem hU, Complex.star_def, Complex.conj_mul',
      Complex.ofReal_pow]
  have hsub : (1 : H →L[ℂ] H) - star (a₀ • U) * (a₀ • U) =
      ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [hstar, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hnonneg : 0 ≤ 1 - ‖a₀‖ ^ 2 := by nlinarith [norm_nonneg a₀]
  rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  exact mul_le_of_le_one_right hnonneg ContinuousLinearMap.norm_id_le

private lemma norm_taylorCoeff_succ_le_of_unitary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (shiftedDisk γ))
    (hf_norm : ∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀ : ‖a₀‖ ≤ 1) {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (ht0 : taylorCoeff f 0 = a₀ • U) (k : ℕ) :
    ‖taylorCoeff f (k + 1)‖ ≤ (1 - ‖a₀‖ ^ 2) / (1 + γ) := by
  have hf0 : f 0 = a₀ • U := by rw [← taylorCoeff_zero f, ht0]
  have hnormal : IsStarNormal (f 0) := by
    rw [hf0]
    exact isStarNormal_smul_of_mem_unitary a₀ hU
  have hf_ball :
      DifferentiableOn ℂ f (Metric.ball (-((γ / (1 - γ) : ℝ) : ℂ)) (1 / (1 - γ))) := by
    rwa [← shiftedDisk_eq_ball γ]
  have hf_norm_ball :
      ∀ z ∈ Metric.ball (-((γ / (1 - γ) : ℝ) : ℂ)) (1 / (1 - γ)), ‖f z‖ ≤ 1 := by
    rwa [← shiftedDisk_eq_ball γ]
  have har := ContinuousLinearMap.norm_iteratedDeriv_div_factorial_shiftedDisk_le
    hγ0 hγ1 hf_ball hf_norm_ball hnormal (Nat.succ_pos k)
  rw [hf0] at har
  rw [taylorCoeff_def]
  have h1γ : 0 < 1 + γ := by linarith
  exact har.trans
    (div_le_div_of_nonneg_right (norm_one_sub_star_mul_self_smul_unitary ha₀ hU) h1γ.le)

private lemma volterraBohr_le_of_norm_le_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (shiftedDisk γ))
    (hf_norm : ∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀ : ‖a₀‖ ≤ 1) {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (ht0 : taylorCoeff f 0 = a₀ • U)
    {r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ volterraRadius γ) :
    Summable (fun n : ℕ ↦ (‖taylorCoeff f n‖ / (n + 1 : ℝ)) * r ^ (n + 1)) ∧
      volterraMajorant f r ≤ r := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have hzero :
        (fun n : ℕ ↦ (‖taylorCoeff f n‖ / (n + 1 : ℝ)) * (0 : ℝ) ^ (n + 1)) = 0 := by
      ext n
      simp
    refine ⟨?_, ?_⟩
    · rw [hzero]
      exact summable_zero
    · rw [volterraMajorant_def, hzero]
      exact tsum_zero.le
  · have hr1 : r < 1 := hrR.trans_lt (volterraRadius_mem_Ioo hγ0 hγ1).2
    have hr_abs : |r| < 1 := by
      rw [abs_of_pos hr_pos]
      exact hr1
    let S₁ : ℝ := -Real.log (1 - r) - r
    have hS₁_sum : HasSum (fun k : ℕ ↦ (r ^ (k + 2)) / (k + 2 : ℝ)) S₁ :=
      hasSum_pow_div_succ_tail hr_abs
    have hS₁_nn : 0 ≤ S₁ :=
      hS₁_sum.nonneg fun k ↦ div_nonneg (pow_nonneg hr_pos.le _) (by positivity)
    let Vterm : ℕ → ℝ := fun n ↦ (‖taylorCoeff f n‖ / (n + 1 : ℝ)) * r ^ (n + 1)
    let c : ℝ := (1 - ‖a₀‖ ^ 2) / (1 + γ)
    let Bterm : ℕ → ℝ := fun k ↦ c * ((r ^ (k + 2)) / (k + 2 : ℝ))
    have hB_sum : HasSum Bterm (c * S₁) := hS₁_sum.mul_left c
    have hV_nn : ∀ n : ℕ, 0 ≤ Vterm n := fun n ↦
      mul_nonneg (div_nonneg (norm_nonneg _) (by positivity)) (pow_nonneg hr_pos.le _)
    have hV_le : ∀ k : ℕ, Vterm (k + 1) ≤ Bterm k := by
      intro k
      have hk := norm_taylorCoeff_succ_le_of_unitary hγ0 hγ1 hf hf_norm ha₀ hU ht0 k
      dsimp only [Vterm, Bterm, c]
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k + 2 : ℝ) := by
        push_cast
        ring
      have hpow : k + 1 + 1 = k + 2 := by omega
      rw [hcast, hpow, div_mul_eq_mul_div, mul_div_assoc']
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk (pow_nonneg hr_pos.le (k + 2))) (by positivity)
    have hV_shift_sum : Summable (fun k : ℕ ↦ Vterm (k + 1)) :=
      Summable.of_nonneg_of_le (fun k ↦ hV_nn (k + 1)) hV_le hB_sum.summable
    have hV_sum : Summable Vterm := (summable_nat_add_iff 1).mp hV_shift_sum
    refine ⟨hV_sum, ?_⟩
    rw [volterraMajorant_def]
    change ∑' n : ℕ, Vterm n ≤ r
    rw [hV_sum.tsum_eq_zero_add]
    have hV0 : Vterm 0 ≤ ‖a₀‖ * r := by
      dsimp only [Vterm]
      rw [ht0, Nat.cast_zero, zero_add, div_one, pow_one, norm_smul]
      have hUnorm : ‖U‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound U zero_le_one fun x ↦ by
        rw [ContinuousLinearMap.norm_map_of_mem_unitary hU x, one_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg a₀) hUnorm) hr_pos.le
    have htail_le : (∑' k : ℕ, Vterm (k + 1)) ≤ c * S₁ := by
      rw [← hB_sum.tsum_eq]
      exact hV_shift_sum.tsum_le_tsum hV_le hB_sum.summable
    have h1γ : 0 < 1 + γ := by linarith
    have h1t : 0 ≤ 1 - ‖a₀‖ := sub_nonneg.mpr ha₀
    have hS₁_bound : (1 + ‖a₀‖) * S₁ ≤ 2 * S₁ :=
      mul_le_mul_of_nonneg_right (by linarith) hS₁_nn
    have heq_nn : 0 ≤ volterraEq γ r := volterraEq_nonneg_of_le hγ0 hγ1 hr_pos.le hrR
    have hlin : 0 ≤ (1 + γ) * r - (1 + ‖a₀‖) * S₁ := by
      have hvolt : (1 + γ) * r - 2 * S₁ = volterraEq γ r := by
        dsimp only [S₁]
        rw [volterraEq_def]
        ring
      linarith
    have halg : r - (‖a₀‖ * r + c * S₁) =
        ((1 - ‖a₀‖) / (1 + γ)) * ((1 + γ) * r - (1 + ‖a₀‖) * S₁) := by
      dsimp only [c]
      field_simp [h1γ.ne']
      ring
    have hdiff_nn : 0 ≤ r - (‖a₀‖ * r + c * S₁) := by
      rw [halg]
      exact mul_nonneg (div_nonneg h1t h1γ.le) hlin
    linarith

private lemma taylorCoeff_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) (v : E) (n : ℕ) :
    taylorCoeff (fun z : ℂ ↦ g z • v) n = taylorCoeff g n • v := by
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) :=
    hg.analyticOnNhd Metric.isOpen_ball
  have hiter_an : ∀ m : ℕ, AnalyticOnNhd ℂ (iteratedDeriv m g) (Metric.ball (0 : ℂ) 1) := by
    intro m
    induction m with
    | zero => simpa using hg_an
    | succ m ih =>
      simp_rw [iteratedDeriv_succ]
      exact ih.deriv
  have hiter : ∀ m : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv m (fun w : ℂ ↦ g w • v) z = iteratedDeriv m g z • v := by
    intro m
    induction m with
    | zero =>
      intro z _
      simp
    | succ m ih =>
      intro z hz
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have heq : iteratedDeriv m (fun w : ℂ ↦ g w • v) =ᶠ[𝓝 z]
          fun w : ℂ ↦ iteratedDeriv m g w • v :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦ ih w hw
      rw [heq.deriv_eq]
      exact ((hiter_an m z hz).differentiableAt.hasDerivAt.smul_const v).deriv
  rw [taylorCoeff_def, taylorCoeff_def, hiter n 0 (Metric.mem_ball_self zero_lt_one), smul_assoc]

private def rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : H) :
    H →L[ℂ] H :=
  ContinuousLinearMap.smulRight (innerSL ℂ e) e

private lemma rankOneOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e x : H) : rankOneOp e x = ⟪e, x⟫_ℂ • e := rfl

private lemma star_rankOneOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (e : H) :
    star (rankOneOp e) = rankOneOp e := by
  change ContinuousLinearMap.adjoint (rankOneOp e) = rankOneOp e
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [rankOneOp_apply, rankOneOp_apply, inner_smul_left, inner_smul_right, inner_conj_symm,
    mul_comm]

/-! ### Part 1: Repaired Operator-Valued Volterra Bohr Inequality & Sharpness -/

/-- **Repaired Operator-Valued Volterra Bohr Inequality on $\Omega_\gamma$**:
for $0 \le \gamma < 1$, if $f : \Omega_\gamma \to \mathcal{B}(\mathcal{H})$ is holomorphic with
$\|f(z)\| \le 1$ on $\Omega_\gamma$ and $f(0) = a_0 U$ where $a_0 \in \mathbb{C}$, $|a_0| < 1$,
and $U \in \mathcal{B}(\mathcal{H})$ is unitary (`U ∈ unitary (H →L[ℂ] H)`), then for every
$0 \le r \le R_\gamma$ (`volterraRadius γ`), the Volterra majorant series converges and
$M_V^f(r) \le r$. -/
theorem volterraBohr_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (shiftedDisk γ))
    (hf_norm : ∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀ : ‖a₀‖ < 1) {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (ht0 : taylorCoeff f 0 = a₀ • U)
    {r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ volterraRadius γ) :
    Summable (fun n : ℕ ↦ (‖taylorCoeff f n‖ / (n + 1 : ℝ)) * r ^ (n + 1)) ∧
      volterraMajorant f r ≤ r :=
  volterraBohr_le_of_norm_le_one hγ0 hγ1 hf hf_norm ha₀.le hU ht0 hr0 hrR

/-- **Sharpness of the Operator-Valued Volterra Bohr Radius on $\Omega_\gamma$**:
for any nontrivial complex Hilbert space $\mathcal{H}$, $0 \le \gamma < 1$, and
$R_\gamma < r < 1$, there exist $a_0 \in \mathbb{C}$ with $|a_0| < 1$, a unitary operator
$U \in \mathcal{B}(\mathcal{H})$ (namely $U = I$), and a holomorphic contraction
$f : \Omega_\gamma \to \mathcal{B}(\mathcal{H})$ with $f(0) = a_0 U$ such that
$r < M_V^f(r)$. -/
theorem volterraBohr_sharp
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {r : ℝ} (hrR : volterraRadius γ < r) (hr1 : r < 1) :
    ∃ (a₀ : ℂ) (U : H →L[ℂ] H) (f : ℂ → H →L[ℂ] H),
      ‖a₀‖ < 1 ∧ U ∈ unitary (H →L[ℂ] H) ∧
      DifferentiableOn ℂ f (shiftedDisk γ) ∧
      (∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1) ∧
      taylorCoeff f 0 = a₀ • U ∧
      r < volterraMajorant f r := by
  obtain ⟨a, ha, hgt⟩ := exists_extremalOp_volterraMajorant_gt H hγ0 hγ1 hrR hr1
  have ha0 : 0 < a := hγ0.trans_lt ha.1
  have ha1 : a < 1 := ha.2
  have h1aγ : 0 < 1 - a * γ := sub_pos.mpr (by nlinarith)
  let a₀ : ℂ := (((a - γ) / (1 - a * γ) : ℝ) : ℂ)
  have ha₀_norm : ‖a₀‖ < 1 := by
    have hnonneg : 0 ≤ (a - γ) / (1 - a * γ) :=
      div_nonneg (sub_nonneg.mpr ha.1.le) h1aγ.le
    rw [Complex.norm_real, Real.norm_of_nonneg hnonneg, div_lt_one h1aγ]
    nlinarith
  exact ⟨a₀, 1, extremalOp H γ a, ha₀_norm, one_mem (unitary (H →L[ℂ] H)),
    differentiableOn_extremalOp H hγ0 hγ1 ha0 ha1,
    fun z hz ↦ norm_extremalOp_le_one H hγ0 hγ1 ha0 ha1 hz,
    taylorCoeff_extremalOp_zero H γ a, hgt⟩

/-- **Maximality of the Operator-Valued Volterra Bohr Radius**:
any radius $R < 1$ at which the operator-valued Volterra Bohr inequality holds for all
holomorphic contractions $f : \Omega_\gamma \to \mathcal{B}(\mathcal{H})$ with unitary-multiple
constant term $f(0) = a_0 U$ ($|a_0| < 1$) satisfies $R \le R_\gamma$. -/
theorem forall_radius_le_volterraRadius
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {R : ℝ} (hR1 : R < 1)
    (hR : ∀ (a₀ : ℂ) (U : H →L[ℂ] H) (f : ℂ → H →L[ℂ] H),
      ‖a₀‖ < 1 → U ∈ unitary (H →L[ℂ] H) →
      DifferentiableOn ℂ f (shiftedDisk γ) →
      (∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1) →
      taylorCoeff f 0 = a₀ • U →
      volterraMajorant f R ≤ R) :
    R ≤ volterraRadius γ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a₀, U, f, ha₀, hU, hf, hf_norm, ht0, hgt⟩ :=
    volterraBohr_sharp H hγ0 hγ1 hlt hR1
  exact hgt.not_ge (hR a₀ U f ha₀ hU hf hf_norm ht0)

/-- **Combined Repaired Operator-Valued Volterra Bohr Theorem on $\Omega_\gamma$**:
for $0 \le \gamma < 1$ and any nontrivial complex Hilbert space $\mathcal{H}$,
$R_\gamma \in (0, 1)$ is the unique positive root of $(3 + \gamma)x + 2\ln(1 - x) = 0$,
$M_V^f(r) \le r$ holds for every $0 \le r \le R_\gamma$ and every holomorphic contraction
$f : \Omega_\gamma \to \mathcal{B}(\mathcal{H})$ with $f(0) = a_0 U$ ($|a_0| < 1$,
$U \in \mathcal{U}(\mathcal{H})$), and $R_\gamma$ is sharp. -/
theorem theorem_volterraBohr
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (volterraRadius γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      volterraEq γ (volterraRadius γ) = 0 ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, volterraEq γ x = 0 → x = volterraRadius γ) ∧
    (∀ (a₀ : ℂ) (U : H →L[ℂ] H) (f : ℂ → H →L[ℂ] H),
      ‖a₀‖ < 1 → U ∈ unitary (H →L[ℂ] H) →
      DifferentiableOn ℂ f (shiftedDisk γ) →
      (∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1) →
      taylorCoeff f 0 = a₀ • U →
      ∀ r : ℝ, 0 ≤ r → r ≤ volterraRadius γ →
        Summable (fun n : ℕ ↦ (‖taylorCoeff f n‖ / (n + 1 : ℝ)) * r ^ (n + 1)) ∧
          volterraMajorant f r ≤ r) ∧
    (∀ r : ℝ, volterraRadius γ < r → r < 1 →
      ∃ (a₀ : ℂ) (U : H →L[ℂ] H) (f : ℂ → H →L[ℂ] H),
        ‖a₀‖ < 1 ∧ U ∈ unitary (H →L[ℂ] H) ∧
        DifferentiableOn ℂ f (shiftedDisk γ) ∧
        (∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1) ∧
        taylorCoeff f 0 = a₀ • U ∧
        r < volterraMajorant f r) := by
  refine ⟨⟨volterraRadius_mem_Ioo hγ0 hγ1, volterraEq_volterraRadius hγ0 hγ1,
    fun x hx hxeq ↦ (existsUnique_volterraRadius hγ0 hγ1).unique ⟨hx, hxeq⟩
      ⟨volterraRadius_mem_Ioo hγ0 hγ1, volterraEq_volterraRadius hγ0 hγ1⟩⟩,
    fun a₀ U f ha₀ hU hf hf_norm ht0 r hr0 hrR ↦
      volterraBohr_le hγ0 hγ1 hf hf_norm ha₀ hU ht0 hr0 hrR,
    fun r hrR hr1 ↦ volterraBohr_sharp H hγ0 hγ1 hrR hr1⟩

/-! ### Part 2: Scalar Specialization on $\mathbb{D}$ and Numerical Enclosure -/

/-- At $\gamma = 0$, the shifted disk `shiftedDisk 0` coincides with the open unit disk
`Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem shiftedDisk_zero_eq_ball : shiftedDisk 0 = Metric.ball (0 : ℂ) 1 := by
  rw [shiftedDisk_eq_ball]
  simp

/-- Existence and uniqueness of the scalar unit-disk Volterra Bohr radius
`volterraRadius 0 ∈ Set.Ioo (0 : ℝ) 1` as the unique root of
`3 * x + 2 * Real.log (1 - x) = 0`. -/
theorem existsUnique_volterraRadius_zero :
    ∃! x ∈ Set.Ioo (0 : ℝ) 1, 3 * x + 2 * Real.log (1 - x) = 0 := by
  have heq : ∀ x : ℝ, (3 * x + 2 * Real.log (1 - x) = 0) ↔ volterraEq 0 x = 0 := by
    intro x
    rw [volterraEq_def]
    ring_nf
  simpa only [heq] using existsUnique_volterraRadius le_rfl zero_lt_one

/-- **Scalar Volterra Bohr Inequality on the Open Unit Disk**:
for every holomorphic function $f : \mathbb{D} \to \mathbb{C}$ with $|f(z)| \le 1$ on
$\mathbb{D}$ (including $|f(0)| = 1$) and every $0 \le r \le R_0$ (`volterraRadius 0`),
the Volterra majorant series converges and $M_V^f(r) \le r$. -/
theorem corollary_scalar_volterraBohr_le
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hf_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ volterraRadius 0) :
    Summable (fun n : ℕ ↦ (‖taylorCoeff f n‖ / (n + 1 : ℝ)) * r ^ (n + 1)) ∧
      volterraMajorant f r ≤ r := by
  let F : ℂ → ℂ →L[ℂ] ℂ := fun z ↦ f z • (1 : ℂ →L[ℂ] ℂ)
  have hF_diff : DifferentiableOn ℂ F (shiftedDisk 0) := by
    rw [shiftedDisk_zero_eq_ball]
    exact hf.smul_const (1 : ℂ →L[ℂ] ℂ)
  have hF_norm : ∀ z ∈ shiftedDisk 0, ‖F z‖ ≤ 1 := by
    intro z hz
    rw [shiftedDisk_zero_eq_ball] at hz
    dsimp only [F]
    rw [norm_smul, norm_one, mul_one]
    exact hf_norm z hz
  have hf0_norm : ‖f 0‖ ≤ 1 := hf_norm 0 (Metric.mem_ball_self zero_lt_one)
  have ht0 : taylorCoeff F 0 = f 0 • (1 : ℂ →L[ℂ] ℂ) := by
    rw [taylorCoeff_zero]
  obtain ⟨hsum, hle⟩ := volterraBohr_le_of_norm_le_one le_rfl zero_lt_one hF_diff hF_norm
    hf0_norm (one_mem (unitary (ℂ →L[ℂ] ℂ))) ht0 hr0 hrR
  have hnorm_coeff : ∀ n : ℕ, ‖taylorCoeff F n‖ = ‖taylorCoeff f n‖ := by
    intro n
    dsimp only [F]
    rw [taylorCoeff_smul_const hf (1 : ℂ →L[ℂ] ℂ) n, norm_smul, norm_one, mul_one]
  refine ⟨?_, ?_⟩
  · simpa only [hnorm_coeff] using hsum
  · have hmaj : volterraMajorant F r = volterraMajorant f r := by
      rw [volterraMajorant_def, volterraMajorant_def]
      simp_rw [hnorm_coeff]
    rwa [hmaj] at hle

/-- **Sharpness of the Scalar Volterra Bohr Radius on $\mathbb{D}$**:
for every $r \in (R_0, 1)$, there exists a holomorphic function $f : \mathbb{D} \to \mathbb{C}$
with $|f(z)| \le 1$ on $\mathbb{D}$ such that $r < M_V^f(r)$. -/
theorem corollary_scalar_volterraBohr_sharp
    {r : ℝ} (hrR : volterraRadius 0 < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
      r < volterraMajorant f r := by
  obtain ⟨a, ha, hgt⟩ := exists_extremalScalar_volterraMajorant_gt le_rfl zero_lt_one hrR hr1
  refine ⟨extremalScalar 0 a, ?_, ?_, hgt⟩
  · rw [← shiftedDisk_zero_eq_ball]
    exact differentiableOn_extremalScalar le_rfl zero_lt_one ha.1 ha.2
  · intro z hz
    rw [← shiftedDisk_zero_eq_ball] at hz
    exact norm_extremalScalar_le_one le_rfl zero_lt_one ha.1 ha.2 hz

/-- **Combined Scalar Volterra Bohr Corollary on $\mathbb{D}$**:
on `Metric.ball (0 : ℂ) 1 = shiftedDisk 0`, the sharp Volterra Bohr radius is
`volterraRadius 0 ∈ Set.Ioo (0 : ℝ) 1`, the unique root of `3 * x + 2 * Real.log (1 - x) = 0`. -/
theorem corollary_scalar_volterraBohr :
    (volterraRadius 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      3 * volterraRadius 0 + 2 * Real.log (1 - volterraRadius 0) = 0 ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        3 * x + 2 * Real.log (1 - x) = 0 → x = volterraRadius 0) ∧
    (∀ (f : ℂ → ℂ),
      DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) →
      ∀ r : ℝ, 0 ≤ r → r ≤ volterraRadius 0 →
        Summable (fun n : ℕ ↦ (‖taylorCoeff f n‖ / (n + 1 : ℝ)) * r ^ (n + 1)) ∧
          volterraMajorant f r ≤ r) ∧
    (∀ r : ℝ, volterraRadius 0 < r → r < 1 →
      ∃ f : ℂ → ℂ,
        DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
        r < volterraMajorant f r) := by
  have hroot : volterraRadius 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      3 * volterraRadius 0 + 2 * Real.log (1 - volterraRadius 0) = 0 := by
    have h0 := volterraEq_volterraRadius le_rfl zero_lt_one
    rw [volterraEq_def] at h0
    exact ⟨volterraRadius_mem_Ioo le_rfl zero_lt_one, by linarith⟩
  refine ⟨⟨hroot.1, hroot.2, fun x hx hxeq ↦
    existsUnique_volterraRadius_zero.unique ⟨hx, hxeq⟩ hroot⟩,
    fun f hf hf_norm r hr0 hrR ↦ corollary_scalar_volterraBohr_le hf hf_norm hr0 hrR,
    fun r hrR hr1 ↦ corollary_scalar_volterraBohr_sharp hrR hr1⟩

/-- **Unit-Disk Identification and Numerical Enclosure for $R_0$**:
$\Omega_0 = \mathbb{D}$ and $0.5828 < R_0 < 0.5829$. -/
theorem remark_volterraRadius_zero_enclosure :
    shiftedDisk 0 = Metric.ball (0 : ℂ) 1 ∧
      (0.5828 : ℝ) < volterraRadius 0 ∧ volterraRadius 0 < (0.5829 : ℝ) :=
  ⟨shiftedDisk_zero_eq_ball, volterraRadius_zero_gt, volterraRadius_zero_lt⟩

/-! ### Part 3: Errata Disproofs and Non-Degenerate Intended-Domain Witness -/

/-- **Counterexample Showing Necessity of Normality/Unitarity (Isometric Shift)**:
on $\ell^2(\mathbb{N})$ with $\gamma = 0$, the unilateral right shift $U$ satisfies
$U^* U = I$ and $\|U\| = 1$, yet there exist $|a_0| < 1$ and a holomorphic contraction
$f : \Omega_0 \to \mathcal{B}(\ell^2(\mathbb{N}))$ with $f(0) = a_0 U$ such that
$M_V^f(R_0) > R_0$. -/
theorem erratum_volterraBohr_fails_isometry :
    ∃ (U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (a₀ : ℂ)
      (f : ℂ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      star U * U = 1 ∧ ‖U‖ = 1 ∧
      DifferentiableOn ℂ f (shiftedDisk 0) ∧
      (∀ z ∈ shiftedDisk 0, ‖f z‖ ≤ 1) ∧
      taylorCoeff f 0 = a₀ • U ∧
      ‖a₀‖ < 1 ∧
      volterraRadius 0 < volterraMajorant f (volterraRadius 0) :=
  counterexample_volterra_shift

/-- **Counterexample Showing Normality Alone Is Insufficient (Rank-One Orthogonal Projection)**:
on $\mathbb{C}^2$ with $\gamma = 0$, a rank-one orthogonal projection $U$ is normal (in fact
self-adjoint) with $\|U\| = 1$, yet there exist $|a_0| < 1$ and a holomorphic contraction
$f : \Omega_0 \to \mathcal{B}(\mathbb{C}^2)$ with $f(0) = a_0 U$ such that
$M_V^f(R_0) > R_0$. -/
theorem erratum_volterraBohr_fails_normal_contraction :
    ∃ (U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (a₀ : ℂ)
      (f : ℂ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsStarNormal U ∧ ‖U‖ = 1 ∧
      DifferentiableOn ℂ f (shiftedDisk 0) ∧
      (∀ z ∈ shiftedDisk 0, ‖f z‖ ≤ 1) ∧
      taylorCoeff f 0 = a₀ • U ∧
      ‖a₀‖ < 1 ∧
      volterraRadius 0 < volterraMajorant f (volterraRadius 0) :=
  counterexample_volterra_normal_proj

/-- **Parameter Range Obstruction for the Extremal Family**:
at $\gamma = 9/10$, we have $R_{9/10} < 9/10$, so every parameter $a \in (0, R_{9/10})$ satisfies
$a < 9/10$ and gives a strictly negative real scalar coefficient
$(a - 9/10)/(1 - 9a/10) < 0$ in `taylorCoeff (extremalOp H (9 / 10) a) 0`. -/
theorem erratum_volterra_sharpness_param_range
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    volterraRadius (9 / 10) < (9 / 10 : ℝ) ∧
      ∀ a ∈ Set.Ioo (0 : ℝ) (volterraRadius (9 / 10)),
        a < (9 / 10 : ℝ) ∧
        (a - 9 / 10) / (1 - a * (9 / 10)) < 0 ∧
        taylorCoeff (extremalOp H (9 / 10) a) 0 =
          (((a - 9 / 10) / (1 - a * (9 / 10)) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have hlt : volterraRadius (9 / 10) < (9 / 10 : ℝ) := volterraRadius_nine_tenths_lt
  refine ⟨hlt, fun a ha ↦ ?_⟩
  have ha_lt : a < (9 / 10 : ℝ) := ha.2.trans hlt
  have hnum : a - 9 / 10 < 0 := sub_neg.mpr ha_lt
  have hden : 0 < 1 - a * (9 / 10) := by nlinarith [ha.1]
  exact ⟨ha_lt, div_neg_of_neg_of_pos hnum hden, taylorCoeff_extremalOp_zero H (9 / 10) a⟩

/-- **Concrete Non-Degenerate Intended-Domain Witness**:
on $\mathcal{H} = \ell^2(\mathbb{N})$ with $\gamma = 1/2$, $a_0 = 1/4$, the non-identity
Householder unitary $U = I - 2 e_0 \otimes e_0^*$, the non-scalar holomorphic contraction
$f(z) = a_0 U + \frac{z}{4} e_1 \otimes e_1^*$ on $\Omega_{1/2}$, and $r = 1/3 \le R_{1/2}$,
all hypotheses and conclusions of the repaired operator-valued Volterra Bohr inequality hold
simultaneously. -/
theorem exists_nondegenerate_volterraBohr_witness :
    ∃ (γ : ℝ) (a₀ : ℂ)
      (U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (f : ℂ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (r : ℝ),
      0 ≤ γ ∧ γ < 1 ∧
      ‖a₀‖ < 1 ∧
      U ∈ unitary (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∧
      U ≠ 1 ∧
      (¬ ∃ c : ℂ, U = c • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      DifferentiableOn ℂ f (shiftedDisk γ) ∧
      (∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1) ∧
      taylorCoeff f 0 = a₀ • U ∧
      (¬ ∃ c : ℂ → ℂ,
        ∀ z, f z = c z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      f 1 ≠ f 0 ∧
      0 ≤ r ∧ r ≤ volterraRadius γ ∧
      Summable (fun n : ℕ ↦ (‖taylorCoeff f n‖ / (n + 1 : ℝ)) * r ^ (n + 1)) ∧
      volterraMajorant f r ≤ r := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let e₀ : H := lp.single 2 0 (1 : ℂ)
  let e₁ : H := lp.single 2 1 (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) 0 (1 : ℂ), norm_one]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) 1 (1 : ℂ), norm_one]
  have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he₀_norm]
    simp
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by
    rw [lp.inner_eq_tsum]
    have hterm : ∀ n : ℕ, ⟪e₀ n, e₁ n⟫_ℂ = 0 := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · have h10 : e₁ 0 = 0 :=
          lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ) (by decide : (0 : ℕ) ≠ 1)
        rw [h10, inner_zero_right]
      · have h0n : e₀ n = 0 :=
          lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) hn0
        rw [h0n, inner_zero_left]
    simp_rw [hterm, tsum_zero]
  let P₀ : H →L[ℂ] H := rankOneOp e₀
  let P₁ : H →L[ℂ] H := rankOneOp e₁
  let U : H →L[ℂ] H := 1 - (2 : ℂ) • P₀
  have hstarU : star U = U := by
    dsimp only [U, P₀]
    rw [star_sub, star_one, star_smul, star_rankOneOp]
    norm_num
  have hU_sq : U * U = 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [mul_apply_eq_comp, one_apply_eq_self, U, P₀, sub_apply, smul_apply,
      rankOneOp_apply, inner_sub_right, inner_smul_right, he₀₀, mul_one]
    module
  have hU_mem : U ∈ unitary (H →L[ℂ] H) := by
    rw [Unitary.mem_iff, hstarU, hU_sq]
    exact ⟨rfl, rfl⟩
  have hU_e₀ : U e₀ = -e₀ := by
    dsimp only [U, P₀]
    change e₀ - (2 : ℂ) • rankOneOp e₀ e₀ = -e₀
    rw [rankOneOp_apply, he₀₀, one_smul]
    module
  have hU_e₁ : U e₁ = e₁ := by
    dsimp only [U, P₀]
    change e₁ - (2 : ℂ) • rankOneOp e₀ e₁ = e₁
    rw [rankOneOp_apply, he₀₁, zero_smul, smul_zero, sub_zero]
  have hU_not_scalar : ¬ ∃ c : ℂ, U = c • (1 : H →L[ℂ] H) := by
    rintro ⟨c, hc⟩
    have h1 : U e₀ = c • e₀ := by
      rw [hc]
      rfl
    have h2 : U e₁ = c • e₁ := by
      rw [hc]
      rfl
    rw [hU_e₀] at h1
    rw [hU_e₁] at h2
    have hc1 : (c + 1 : ℂ) • e₀ = 0 := by
      rw [add_smul, one_smul, ← h1, neg_add_cancel]
    have hc2 : (c - 1 : ℂ) • e₁ = 0 := by
      rw [sub_smul, one_smul, ← h2, sub_self]
    have hn1 : ‖c + 1‖ = 0 := by
      simpa [norm_smul, he₀_norm] using congrArg norm hc1
    have hn2 : ‖c - 1‖ = 0 := by
      simpa [norm_smul, he₁_norm] using congrArg norm hc2
    rw [norm_eq_zero] at hn1 hn2
    have h0 : (2 : ℂ) = 0 := by linear_combination hn1 - hn2
    norm_num at h0
  have hU_ne_one : U ≠ 1 := fun h ↦ hU_not_scalar ⟨1, by simpa using h⟩
  let γ : ℝ := 1 / 2
  let a₀ : ℂ := (1 / 4 : ℂ)
  let f : ℂ → H →L[ℂ] H := fun z ↦ a₀ • U + ((1 / 4 : ℂ) * z) • P₁
  let r : ℝ := 1 / 3
  have hγ0 : 0 ≤ γ := by norm_num [γ]
  have hγ1 : γ < 1 := by norm_num [γ]
  have ha₀ : ‖a₀‖ < 1 := by norm_num [a₀]
  have hf_diff : DifferentiableOn ℂ f (shiftedDisk γ) :=
    ((differentiable_const (a₀ • U)).add
      ((differentiable_id.const_mul (1 / 4 : ℂ)).smul_const P₁)).differentiableOn
  have hf_norm : ∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1 := by
    intro z hz
    rw [mem_shiftedDisk_iff] at hz
    have hz1 : ‖z + 1‖ < 2 := by
      have h1 : ((γ / (1 - γ) : ℝ) : ℂ) = 1 := by
        dsimp only [γ]
        norm_num
      have h2 : (1 / (1 - γ) : ℝ) = 2 := by
        dsimp only [γ]
        norm_num
      rwa [h1, h2] at hz
    have hz_le : ‖z‖ ≤ 3 := by
      calc
        ‖z‖ = ‖(z + 1) - 1‖ := by ring_nf
        _ ≤ ‖z + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 2 + 1 := by
          rw [norm_one]
          linarith
        _ = 3 := by norm_num
    have hU_le : ‖U‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound U zero_le_one fun x ↦ by
      rw [ContinuousLinearMap.norm_map_of_mem_unitary hU_mem x, one_mul]
    have hP₁_le : ‖P₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound P₁ zero_le_one fun x ↦ by
      rw [one_mul, rankOneOp_apply, norm_smul, he₁_norm, mul_one]
      simpa [he₁_norm] using norm_inner_le_norm (𝕜 := ℂ) e₁ x
    have hterm1 : ‖a₀ • U‖ ≤ 1 / 4 := by
      rw [norm_smul, show ‖a₀‖ = 1 / 4 by norm_num [a₀]]
      nlinarith
    have hterm2 : ‖((1 / 4 : ℂ) * z) • P₁‖ ≤ 3 / 4 := by
      rw [norm_smul, norm_mul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
      have h1 : (1 / 4 : ℝ) * ‖z‖ ≤ 3 / 4 := by linarith
      exact (mul_le_of_le_one_right (by positivity) hP₁_le).trans h1
    exact (norm_add_le (a₀ • U) (((1 / 4 : ℂ) * z) • P₁)).trans (by linarith)
  have ht0 : taylorCoeff f 0 = a₀ • U := by
    rw [taylorCoeff_zero]
    simp [f]
  have hf_nonscalar : ¬ ∃ c : ℂ → ℂ, ∀ z, f z = c z • (1 : H →L[ℂ] H) := by
    rintro ⟨c, hc⟩
    have h0 : f 0 = c 0 • (1 : H →L[ℂ] H) := hc 0
    have hf0 : f 0 = (1 / 4 : ℂ) • U := by simp [f, a₀]
    rw [hf0] at h0
    have hU_eq : U = (4 * c 0) • (1 : H →L[ℂ] H) := by
      calc
        U = (4 : ℂ) • ((1 / 4 : ℂ) • U) := by
          rw [smul_smul]
          norm_num
        _ = (4 : ℂ) • (c 0 • (1 : H →L[ℂ] H)) := by rw [h0]
        _ = (4 * c 0) • (1 : H →L[ℂ] H) := by rw [smul_smul]
    exact hU_not_scalar ⟨4 * c 0, hU_eq⟩
  have hf_nonconst : f 1 ≠ f 0 := by
    intro h
    have h1 : (f 1 - f 0) e₁ = 0 := by rw [h, sub_self, zero_apply]
    have hdiff_eq : (f 1 - f 0) e₁ = (1 / 4 : ℂ) • e₁ := by
      dsimp only [f, P₁]
      simp only [smul_apply, mul_one, mul_zero, zero_smul, add_zero, add_sub_cancel_left]
      rw [rankOneOp_apply, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he₁_norm]
      simp
    rw [hdiff_eq] at h1
    have hnorm : ‖(1 / 4 : ℂ)‖ = 0 := by
      simpa [norm_smul, he₁_norm] using congrArg norm h1
    norm_num at hnorm
  have hr0 : 0 ≤ r := by norm_num [r]
  have hrR : r ≤ volterraRadius γ := by
    have hlog : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hlog23 : Real.log (1 - r) = -Real.log (3 / 2 : ℝ) := by
      dsimp only [r]
      rw [show (1 - (1 / 3 : ℝ)) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have hval : 0 < volterraEq γ r := by
      rw [volterraEq_def, hlog23]
      dsimp only [γ, r]
      linarith
    by_contra hlt
    push Not at hlt
    exact (volterraEq_neg_of_gt hγ0 hγ1 hlt (by norm_num [r])).not_gt hval
  obtain ⟨hsum, hle⟩ := volterraBohr_le hγ0 hγ1 hf_diff hf_norm ha₀ hU_mem ht0 hr0 hrR
  exact ⟨γ, a₀, U, f, r, hγ0, hγ1, ha₀, hU_mem, hU_ne_one, hU_not_scalar, hf_diff, hf_norm,
    ht0, hf_nonscalar, hf_nonconst, hr0, hrR, hsum, hle⟩

end
end Papers.arxiv_2610_05194
end
