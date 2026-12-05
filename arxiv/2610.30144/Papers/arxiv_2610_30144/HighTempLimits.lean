module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junjie Guo, "Forward Tangent-Centered
   Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport to KL", arXiv:2610.30144 (v1),
   https://arxiv.org/abs/2610.30144v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30144.LowTempLimits
import Papers.arxiv_2610_30144.ReferenceInvariance

/-!
# High-Temperature KL Limits and Ambiguity-Set Convergence

Proves the product-reference Pinsker sandwich, uniform high-temperature
convergence of $\gamma^{-1} D_\gamma^{\mathrm{TC}}(q \Vert p)$ to marginal KL divergence
(`thm:limits`), symmetric Hausdorff
convergence of scaled ambiguity sets, and convergence of bounded-loss DRO risks
(`main.tex:271-274`, `main.tex:282`, `appendix.tex:297-300`) for `arXiv:2610.30144v1` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_30144.costMaxAbs`: entrywise maximum absolute value $M_C$ of a cost matrix.
* `Papers.arxiv_2610_30144.productRefEotValue_sub_le_and_le`: product-reference Pinsker
  sandwich.
* `Papers.arxiv_2610_30144.tendsto_sSup_abs_inv_mul_tcDivergence_sub_marginalKL`: uniform
  high-temperature KL limit (`thm:limits`).
* `Papers.arxiv_2610_30144.hausdorff_tendsto_tcAmbiguitySet_klBall`: symmetric Hausdorff
  convergence of $\mathcal{U}_{\gamma\tau, \gamma}^{\mathrm{TC}}(p)$ to the marginal KL ball.
* `Papers.arxiv_2610_30144.tendsto_droPrimalRisk_mul_atTop`: uniform convergence of
  bounded-loss DRO risks at $\rho = \gamma \tau$ to the KL-DRO risk.
* `Papers.arxiv_2610_30144.tendsto_sSup_abs_droPrimalRisk_mul_sub_klDroRisk`: indexed supremum
  formulation of uniform high-temperature KL-DRO risk convergence.
* `Papers.arxiv_2610_30144.tendsto_droPrimalRisk_mul_atTop_of_fixed`: pointwise convergence of
  DRO risk at $\rho = \gamma \tau$ for a fixed loss vector.
* `Papers.arxiv_2610_30144.tcAmbiguitySet_fixed_rho_collapse`: uniform collapse of fixed-radius
  ambiguity sets $\mathcal{U}_{\rho, \gamma}^{\mathrm{TC}}(p)$ to $\{p\}$ as $\gamma \to \infty$
  (`main.tex:271`).

## Source correspondence

* `main.tex` (`\label{thm:limits}`,
  `main.tex:271-274`, `main.tex:282`).
* `appendix.tex` (`\label{app:limit-proofs}`, `appendix.tex:297-300`).

## Formalization notes

None.
-/

public section

open Finset Real
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2610_30144

section HighTemperatureLimits

variable {m : ℕ}

/-- Entrywise maximum absolute value $M_C = \max_{j, i} |C_{ji}|$ of a cost matrix. -/
noncomputable def costMaxAbs (C : Matrix (Fin m) (Fin m) ℝ) : ℝ := by
  classical
  exact if h : Nonempty (Fin m) then
    Finset.univ.sup' Finset.univ_nonempty fun x : Fin m × Fin m ↦ |C x.1 x.2|
  else 0

lemma costMaxAbs_nonneg (C : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ costMaxAbs C := by
  classical
  dsimp only [costMaxAbs]
  split_ifs with h
  · obtain ⟨i₀⟩ := h
    exact (abs_nonneg _).trans
      (Finset.le_sup' (fun x : Fin m × Fin m ↦ |C x.1 x.2|) (Finset.mem_univ (i₀, i₀)))
  · exact le_rfl

lemma abs_apply_le_costMaxAbs (C : Matrix (Fin m) (Fin m) ℝ) (j i : Fin m) :
    |C j i| ≤ costMaxAbs C := by
  classical
  have hne : Nonempty (Fin m) := ⟨j⟩
  dsimp only [costMaxAbs]
  split_ifs
  exact Finset.le_sup' (fun x : Fin m × Fin m ↦ |C x.1 x.2|) (Finset.mem_univ (j, i))

private lemma half_l1_sq_le_relEntropy_vecMulVec {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m)
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P ∈ Matrix.transportPolytope q p) :
    2⁻¹ * (∑ j, ∑ i, |P j i - q j * p i|) ^ 2 ≤
      Matrix.relEntropy P (Matrix.vecMulVec q p) := by
  obtain ⟨hq0, hq1⟩ := mem_simplex_iff.1 hq
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 hP
  obtain ⟨hPr, _⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
  have hsumP : ∑ j, ∑ i, P j i = 1 := by simp_rw [hPr]; exact hq1
  have hsumQP : ∑ j, ∑ i, q j * p i = 1 := by simp_rw [← Finset.mul_sum, hp1, mul_one, hq1]
  have hterm (j i : Fin m) :
      3 * |P j i - q j * p i| ^ 2 ≤
        (4 * (q j * p i) + 2 * P j i) *
          (P j i * Real.log (P j i) - P j i * Real.log (q j * p i) - P j i + q j * p i) := by
    have hqp0 : 0 ≤ q j * p i := mul_nonneg (hq0 j) (hp0 i)
    rcases hqp0.eq_or_lt with h0 | hqp_pos
    · have hPji0 : P j i = 0 := by
        have hle := hPm.apply_le hP0 j i
        rcases mul_eq_zero.mp h0.symm with hqj0 | hpi0
        · exact le_antisymm (hqj0 ▸ hle.1) (hP0 j i)
        · exact le_antisymm (hpi0 ▸ hle.2) (hP0 j i)
      simp [← h0, hPji0]
    · set u := P j i / (q j * p i)
      have hsc := three_sq_le_four_add_two_mul_kl (div_nonneg (hP0 j i) hqp_pos.le)
      have hmul := mul_le_mul_of_nonneg_left hsc (sq_nonneg (q j * p i))
      have h1 : (q j * p i) ^ 2 * (3 * (u - 1) ^ 2) = 3 * |P j i - q j * p i| ^ 2 := by
        have hdiv_sub : (q j * p i) * (P j i / (q j * p i) - 1) = P j i - q j * p i := by
          rw [mul_sub, mul_div_cancel₀ _ hqp_pos.ne', mul_one]
        calc (q j * p i) ^ 2 * (3 * (u - 1) ^ 2)
          _ = 3 * ((q j * p i) * (P j i / (q j * p i) - 1)) ^ 2 := by dsimp only [u]; ring
          _ = 3 * |P j i - q j * p i| ^ 2 := by rw [hdiv_sub, sq_abs]
      have h2 : (q j * p i) ^ 2 * ((4 + 2 * u) * (u * Real.log u - u + 1)) =
          (4 * (q j * p i) + 2 * P j i) *
            (P j i * Real.log (P j i) - P j i * Real.log (q j * p i) - P j i + q j * p i) := by
        rcases (hP0 j i).eq_or_lt with hP0' | hPpos
        · simp only [u, ← hP0', zero_div, mul_zero, add_zero, zero_sub, zero_add, mul_one,
            Real.log_zero, sub_zero]; ring
        · have hqj_ne : q j ≠ 0 := left_ne_zero_of_mul hqp_pos.ne'
          have hpi_ne : p i ≠ 0 := right_ne_zero_of_mul hqp_pos.ne'
          dsimp only [u]; rw [Real.log_div hPpos.ne' hqp_pos.ne']; field_simp [hqj_ne, hpi_ne]
      linarith
  have ha (j i : Fin m) : 0 ≤ 4 * (q j * p i) + 2 * P j i := by
    linarith [mul_nonneg (hq0 j) (hp0 i), hP0 j i]
  have hb (j i : Fin m) :
      0 ≤ P j i * Real.log (P j i) - P j i * Real.log (q j * p i) - P j i + q j * p i := by
    rcases (hP0 j i).eq_or_lt with h0 | hpos
    · simp [← h0, mul_nonneg (hq0 j) (hp0 i)]
    · have hqp_pos : 0 < q j * p i := by
        have hle := hPm.apply_le hP0 j i
        exact mul_pos (hpos.trans_le hle.1) (hpos.trans_le hle.2)
      have hlog : Real.log ((q j * p i) / P j i) ≤ (q j * p i) / P j i - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hqp_pos hpos)
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hdiv : P j i * ((q j * p i) / P j i - 1) = q j * p i - P j i := by
        field_simp [hpos.ne']
      rw [Real.log_div hqp_pos.ne' hpos.ne'] at hmul; linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin m))
    (fun x ↦ Real.sqrt (4 * (q x.1 * p x.2) + 2 * P x.1 x.2))
    (fun x ↦ Real.sqrt (P x.1 x.2 * Real.log (P x.1 x.2) -
      P x.1 x.2 * Real.log (q x.1 * p x.2) - P x.1 x.2 + (q x.1 * p x.2)))
  have hlhs : 3 * (∑ j, ∑ i, |P j i - q j * p i|) ^ 2 ≤
      (∑ x : Fin m × Fin m, Real.sqrt (4 * (q x.1 * p x.2) + 2 * P x.1 x.2) *
        Real.sqrt (P x.1 x.2 * Real.log (P x.1 x.2) - P x.1 x.2 * Real.log (q x.1 * p x.2) -
          P x.1 x.2 + (q x.1 * p x.2))) ^ 2 := by
    have hpt (x : Fin m × Fin m) :
        Real.sqrt 3 * |P x.1 x.2 - q x.1 * p x.2| ≤
          Real.sqrt (4 * (q x.1 * p x.2) + 2 * P x.1 x.2) *
            Real.sqrt (P x.1 x.2 * Real.log (P x.1 x.2) - P x.1 x.2 * Real.log (q x.1 * p x.2) -
              P x.1 x.2 + (q x.1 * p x.2)) := by
      have hsq : (Real.sqrt 3 * |P x.1 x.2 - q x.1 * p x.2|) ^ 2 ≤
          (Real.sqrt (4 * (q x.1 * p x.2) + 2 * P x.1 x.2) *
            Real.sqrt (P x.1 x.2 * Real.log (P x.1 x.2) - P x.1 x.2 * Real.log (q x.1 * p x.2) -
              P x.1 x.2 + (q x.1 * p x.2))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (ha x.1 x.2), Real.sq_sqrt (hb x.1 x.2)]
        exact hterm x.1 x.2
      nlinarith [mul_nonneg (Real.sqrt_nonneg 3) (abs_nonneg (P x.1 x.2 - q x.1 * p x.2)),
        mul_nonneg (Real.sqrt_nonneg (4 * (q x.1 * p x.2) + 2 * P x.1 x.2))
          (Real.sqrt_nonneg (P x.1 x.2 * Real.log (P x.1 x.2) -
            P x.1 x.2 * Real.log (q x.1 * p x.2) - P x.1 x.2 + (q x.1 * p x.2)))]
    have hsum_le : Real.sqrt 3 * (∑ j, ∑ i, |P j i - q j * p i|) ≤
        ∑ x : Fin m × Fin m, Real.sqrt (4 * (q x.1 * p x.2) + 2 * P x.1 x.2) *
          Real.sqrt (P x.1 x.2 * Real.log (P x.1 x.2) - P x.1 x.2 * Real.log (q x.1 * p x.2) -
            P x.1 x.2 + (q x.1 * p x.2)) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hpt (j, i)
    have hpow := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg 3)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) hsum_le 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hpow; exact hpow
  have hrhs1 : (∑ x : Fin m × Fin m,
      Real.sqrt (4 * (q x.1 * p x.2) + 2 * P x.1 x.2) ^ 2) = 6 := by
    simp_rw [fun x : Fin m × Fin m ↦ Real.sq_sqrt (ha x.1 x.2)]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsumP, hq1, hp1]
    ring
  have hrhs2 : (∑ x : Fin m × Fin m, Real.sqrt (P x.1 x.2 * Real.log (P x.1 x.2) -
      P x.1 x.2 * Real.log (q x.1 * p x.2) - P x.1 x.2 + (q x.1 * p x.2)) ^ 2) =
      Matrix.relEntropy P (Matrix.vecMulVec q p) := by
    simp_rw [fun x : Fin m × Fin m ↦ Real.sq_sqrt (hb x.1 x.2)]
    rw [Fintype.sum_prod_type, Matrix.relEntropy_def]
    simp only [Matrix.vecMulVec_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hsumP, hsumQP]; ring
  rw [hrhs1, hrhs2] at hcs; linarith [hlhs, hcs]

/-- Product-reference entropic OT sandwich: for $q, p \in \Delta_m$ and
$\gamma > 0$,
$q^{\mathsf T} C p - \frac{M_C^2}{2\gamma} \le h_{\gamma, p}(q) \le q^{\mathsf T} C p$. -/
theorem productRefEotValue_sub_le_and_le {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (∑ j, ∑ i, C j i * (q j * p i)) - costMaxAbs C ^ 2 / (2 * γ) ≤
      productRefEotValue C γ q p ∧
    productRefEotValue C γ q p ≤ ∑ j, ∑ i, C j i * (q j * p i) := by
  obtain ⟨hq0, hq1⟩ := mem_simplex_iff.1 hq
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  rw [productRefEotValue_def]
  refine ⟨?_, ?_⟩
  · have hne := transportPolytope_nonempty hq hp
    rw [Matrix.entropicTransportValue_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    rw [Matrix.entropicTransportObjective_def]
    set t : ℝ := ∑ j, ∑ i, |P j i - q j * p i|
    set M : ℝ := costMaxAbs C
    have hcost_diff :
        (∑ j, ∑ i, C j i * (q j * p i)) - (∑ j, ∑ i, C j i * P j i) ≤ M * t := by
      have hrew : (∑ j, ∑ i, C j i * (q j * p i)) - (∑ j, ∑ i, C j i * P j i) =
          ∑ j, ∑ i, C j i * (q j * p i - P j i) := by
        simp only [← Finset.sum_sub_distrib, ← mul_sub]
      rw [hrew]
      calc ∑ j, ∑ i, C j i * (q j * p i - P j i)
        _ ≤ ∑ j, ∑ i, |C j i * (q j * p i - P j i)| :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ le_abs_self _
        _ = ∑ j, ∑ i, |C j i| * |P j i - q j * p i| :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
              rw [abs_mul, abs_sub_comm]
        _ ≤ ∑ j, ∑ i, M * |P j i - q j * p i| :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (abs_apply_le_costMaxAbs C j i) (abs_nonneg _)
        _ = M * t := by simp only [t, ← Finset.mul_sum]
    have hpinsk := mul_le_mul_of_nonneg_left (half_l1_sq_le_relEntropy_vecMulVec hq hp hP) hγ.le
    have hsq : 0 ≤ (γ * t - M) ^ 2 := sq_nonneg _
    have hquad : M * t - M ^ 2 / (2 * γ) ≤ γ * (2⁻¹ * t ^ 2) := by
      rw [sub_le_iff_le_add]
      have hmul : (M * t) * (2 * γ) ≤ (γ * (2⁻¹ * t ^ 2)) * (2 * γ) + M ^ 2 := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * γ)
      have h1 : (M * t) * (2 * γ) / (2 * γ) = M * t := mul_div_cancel_right₀ _ (by positivity)
      have h2 : ((γ * (2⁻¹ * t ^ 2)) * (2 * γ) + M ^ 2) / (2 * γ) =
          γ * (2⁻¹ * t ^ 2) + M ^ 2 / (2 * γ) := by
        rw [add_div, mul_div_cancel_right₀ _ (by positivity)]
      linarith
    linarith
  · set P_ind : Matrix (Fin m) (Fin m) ℝ := Matrix.vecMulVec q p
    have hP_ind : P_ind ∈ Matrix.transportPolytope q p := by
      refine Matrix.mem_transportPolytope.2 ⟨fun j i ↦ mul_nonneg (hq0 j) (hp0 i),
        (Matrix.hasMarginals_def _ _ _).2 ⟨fun j ↦ ?_, fun i ↦ ?_⟩⟩
      · simp [P_ind, Matrix.vecMulVec_apply, ← Finset.mul_sum, hp1]
      · simp [P_ind, Matrix.vecMulVec_apply, ← Finset.sum_mul, hq1]
    have hle := Matrix.entropicTransportValue_le_entropicTransportObjective
      (C := C) (ε := γ) hP_ind
    rw [Matrix.entropicTransportObjective_def, Matrix.relEntropy_self, mul_zero, add_zero] at hle
    exact hle

private noncomputable def negEntSum (q : Fin m → ℝ) : ℝ := ∑ j, q j * Real.log (q j)

private noncomputable def scaledEot (C : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (γ : ℝ) (q : Fin m → ℝ) : ℝ := γ⁻¹ * eotValue C γ q p

private noncomputable def infScaledEot (p : Fin m → ℝ) (q : Fin m → ℝ) : ℝ :=
  negEntSum q + negEntSum p - 1

private lemma tendsto_costMaxAbs_err (C : Matrix (Fin m) (Fin m) ℝ) :
    Filter.Tendsto (fun γ : ℝ ↦ costMaxAbs C / γ + costMaxAbs C ^ 2 / (2 * γ ^ 2))
      Filter.atTop (𝓝 0) := by
  have h1 : Filter.Tendsto (fun γ : ℝ ↦ costMaxAbs C / γ) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h2 : Filter.Tendsto (fun γ : ℝ ↦ costMaxAbs C ^ 2 / (2 * γ ^ 2)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2))
  simpa using h1.add h2

private lemma abs_scaledEot_sub_infScaledEot_le (C : Matrix (Fin m) (Fin m) ℝ)
    {p q : Fin m → ℝ} (hp : p ∈ simplex m) (hq : q ∈ simplex m) {γ : ℝ} (hγ : 0 < γ) :
    |scaledEot C p γ q - infScaledEot p q| ≤
      costMaxAbs C / γ + costMaxAbs C ^ 2 / (2 * γ ^ 2) := by
  obtain ⟨hq0, hq1⟩ := mem_simplex_iff.1 hq
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  have hrel := eotValue_eq_productRefEotValue_add hq hp C γ
  have hscaled : scaledEot C p γ q - infScaledEot p q = γ⁻¹ * productRefEotValue C γ q p := by
    simp only [scaledEot, infScaledEot, negEntSum, hrel]; field_simp [hγ.ne']; ring
  obtain ⟨hlow, hhigh⟩ := productRefEotValue_sub_le_and_le hq hp C hγ
  have hquad_abs : |∑ j, ∑ i, C j i * (q j * p i)| ≤ costMaxAbs C := by
    calc |∑ j, ∑ i, C j i * (q j * p i)|
      _ ≤ ∑ j, ∑ i, |C j i * (q j * p i)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ j, ∑ i, |C j i| * (q j * p i) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hq0 j) (hp0 i))]
      _ ≤ ∑ j, ∑ i, costMaxAbs C * (q j * p i) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (abs_apply_le_costMaxAbs C j i)
              (mul_nonneg (hq0 j) (hp0 i))
      _ = costMaxAbs C := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hp1, mul_one, hq1, mul_one]
  have hquad_bounds := abs_le.mp hquad_abs
  rw [hscaled, abs_mul, abs_of_pos (inv_pos.mpr hγ)]
  have habs_R : |productRefEotValue C γ q p| ≤ costMaxAbs C + costMaxAbs C ^ 2 / (2 * γ) := by
    have hnonneg : 0 ≤ costMaxAbs C ^ 2 / (2 * γ) := by
      have : 0 ≤ costMaxAbs C := costMaxAbs_nonneg C; positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hmul := mul_le_mul_of_nonneg_left habs_R (inv_nonneg.mpr hγ.le)
  have hrhs : γ⁻¹ * (costMaxAbs C + costMaxAbs C ^ 2 / (2 * γ)) =
      costMaxAbs C / γ + costMaxAbs C ^ 2 / (2 * γ ^ 2) := by field_simp [hγ.ne']
  linarith

private lemma tendsto_scaledEot_atTop (C : Matrix (Fin m) (Fin m) ℝ)
    {p q : Fin m → ℝ} (hp : p ∈ simplex m) (hq : q ∈ simplex m) :
    Filter.Tendsto (fun γ ↦ scaledEot C p γ q) Filter.atTop (𝓝 (infScaledEot p q)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (tendsto_costMaxAbs_err C)) ε hε
  refine ⟨max N 1, fun γ hγ ↦ ?_⟩
  have hγ_pos : 0 < γ := by linarith [(le_max_right N 1).trans hγ]
  have hb := abs_scaledEot_sub_infScaledEot_le C hp hq hγ_pos
  have hNγ := hN γ ((le_max_left N 1).trans hγ)
  have hnonneg : 0 ≤ costMaxAbs C / γ + costMaxAbs C ^ 2 / (2 * γ ^ 2) := by
    have hM := costMaxAbs_nonneg C; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hNγ
  rw [Real.dist_eq]; exact hb.trans_lt hNγ

private lemma tendsto_infScaledEot_diff_quot {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (v : Fin m → ℝ) :
    Filter.Tendsto
      (fun t : ℝ ↦ (infScaledEot p (p + t • v) - infScaledEot p p) / t)
      (𝓝[≠] 0) (𝓝 (vecDot (fun j ↦ Real.log (p j) + 1) v)) := by
  obtain ⟨hp0, _⟩ := mem_interiorSimplex_iff.1 hp
  have hderiv_term (j : Fin m) :
      HasDerivAt (fun t : ℝ ↦ (p j + t * v j) * Real.log (p j + t * v j))
        ((Real.log (p j) + 1) * v j) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ p j + t * v j) (v j) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (p j)).add ((hasDerivAt_id (0 : ℝ)).mul_const (v j))
      exact h.congr_deriv (by norm_num)
    have hmul : HasDerivAt (fun t : ℝ ↦ (p j + t * v j) * Real.log (p j + t * v j))
        ((Real.log (p j + 0 * v j) + 1) * v j) 0 :=
      (Real.hasDerivAt_mul_log (by simpa using (hp0 j).ne')).comp (0 : ℝ) hlin
    simpa using hmul
  have hderiv_sum : HasDerivAt (fun t : ℝ ↦ infScaledEot p (p + t • v))
      (vecDot (fun j ↦ Real.log (p j) + 1) v) 0 := by
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ j ∈ Finset.univ, (p j + t * v j) * Real.log (p j + t * v j))
        (∑ j ∈ Finset.univ, (Real.log (p j) + 1) * v j) 0 :=
      HasDerivAt.fun_sum fun j _ ↦ hderiv_term j
    have hfull := hsum.add_const (negEntSum p - 1)
    rw [← vecDot_def] at hfull
    refine hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [infScaledEot, negEntSum, add_sub_assoc]
  rw [hasDerivAt_iff_tendsto_slope] at hderiv_sum
  exact hderiv_sum.congr fun t ↦ by simp [slope_def_field]

private lemma tendsto_scaledPotential_dir (C : Matrix (Fin m) (Fin m) ℝ)
    {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    {v : Fin m → ℝ} (hv : ∑ j, v j = 0) :
    Filter.Tendsto
      (fun γ ↦ vecDot (γ⁻¹ • semiDualPotential C γ p p - fun j ↦ Real.log (p j) + 1) v)
      Filter.atTop (𝓝 0) := by
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp
  have hp_simp : p ∈ simplex m := interiorSimplex_subset_simplex m hp
  have : NeZero m := neZero_of_mem_simplex hp_simp
  let Mv : ℝ := 1 + ∑ j, |v j|
  have hMv : 0 < Mv := by
    have : 0 ≤ ∑ j, |v j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _; linarith
  let pmin : ℝ := Finset.univ.inf' Finset.univ_nonempty p
  have hpmin : 0 < pmin := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ hp0 j
  let t₀ : ℝ := pmin / (2 * Mv)
  have ht₀ : 0 < t₀ := div_pos hpmin (by linarith)
  have hmem_seg {t : ℝ} (ht : |t| ≤ t₀) : p + t • v ∈ simplex m := by
    refine mem_simplex_iff.2 ⟨fun j ↦ ?_, ?_⟩
    · have hvj : |v j| ≤ Mv := by
        have hle := Finset.single_le_sum (fun k _ ↦ abs_nonneg (v k)) (Finset.mem_univ j)
        linarith
      have htv : |t * v j| ≤ pmin / 2 := by
        rw [abs_mul]
        calc |t| * |v j| ≤ (pmin / (2 * Mv)) * Mv :=
              mul_le_mul ht hvj (abs_nonneg _) (div_pos hpmin (by linarith)).le
          _ = pmin / 2 := by field_simp [hMv.ne']
      have hpj_ge : pmin ≤ p j := Finset.inf'_le p (Finset.mem_univ j)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [(abs_le.mp htv).1]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hp1, hv, mul_zero, add_zero]
  set u_inf : Fin m → ℝ := fun j ↦ Real.log (p j) + 1
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ :=
    Metric.tendsto_nhdsWithin_nhds.1 (tendsto_infScaledEot_diff_quot hp v) (ε / 3) (by linarith)
  obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ :=
    Metric.tendsto_nhdsWithin_nhds.1
      (tendsto_infScaledEot_diff_quot hp (-v)) (ε / 3) (by linarith)
  set t : ℝ := min t₀ (min (δ₁ / 2) (δ₂ / 2))
  have ht_pos : 0 < t := lt_min ht₀ (lt_min (by linarith) (by linarith))
  have ht_le_t₀ : |t| ≤ t₀ := by rw [abs_of_pos ht_pos]; exact min_le_left _ _
  have ht_lt_δ₁ : dist t 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have ht_lt_δ₂ : dist t 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hinf_pos :
      |(infScaledEot p (p + t • v) - infScaledEot p p) / t - vecDot u_inf v| < ε / 3 := by
    simpa [Real.dist_eq] using hδ₁_prop ht_pos.ne' ht_lt_δ₁
  have hinf_neg :
      |(infScaledEot p p - infScaledEot p (p - t • v)) / t - vecDot u_inf v| < ε / 3 := by
    have h1 := hδ₂_prop ht_pos.ne' ht_lt_δ₂; rw [Real.dist_eq] at h1
    have hrew : (infScaledEot p (p + t • -v) - infScaledEot p p) / t - vecDot u_inf (-v) =
        -((infScaledEot p p - infScaledEot p (p - t • v)) / t - vecDot u_inf v) := by
      have hp_sub : p + t • -v = p - t • v := by ext j; simp [sub_eq_add_neg]
      have hdot_neg : vecDot u_inf (-v) = -vecDot u_inf v := by
        simp [vecDot_def, Finset.sum_neg_distrib]
      rw [hp_sub, hdot_neg]; ring
    rw [hrew, abs_neg] at h1; exact h1
  have hp_plus : p + t • v ∈ simplex m := hmem_seg ht_le_t₀
  have hp_minus : p - t • v ∈ simplex m := by
    have heq : p - t • v = p + (-t) • v := by ext j; simp [sub_eq_add_neg]
    rw [heq]; exact hmem_seg (by simpa [abs_neg] using ht_le_t₀)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1
    (tendsto_scaledEot_atTop C hp_simp hp_plus)) (t * ε / 6) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1
    (tendsto_scaledEot_atTop C hp_simp hp_simp)) (t * ε / 6) (by positivity)
  obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.1
    (tendsto_scaledEot_atTop C hp_simp hp_minus)) (t * ε / 6) (by positivity)
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun γ hγ ↦ ?_⟩
  have hγ_pos : 0 < γ := by linarith [(le_max_left 1 _).trans hγ]
  have hR := (le_max_right 1 _).trans hγ
  have h1 := hN₁ γ ((le_max_left N₁ _).trans hR)
  have h2 := hN₂ γ ((le_max_left N₂ _).trans ((le_max_right N₁ _).trans hR))
  have h3 := hN₃ γ ((le_max_right N₂ _).trans ((le_max_right N₁ _).trans hR))
  rw [Real.dist_eq] at h1 h2 h3
  set u_γ : Fin m → ℝ := γ⁻¹ • semiDualPotential C γ p p
  have hsub_plus : t * vecDot u_γ v ≤ scaledEot C p γ (p + t • v) - scaledEot C p γ p := by
    have hnonneg := tcDivergence_nonneg hp_plus hp C hγ_pos
    rw [tcDivergence_def, vecDot_def, add_sub_cancel_left] at hnonneg
    have hmul := mul_le_mul_of_nonneg_left hnonneg (inv_nonneg.mpr hγ_pos.le)
    rw [mul_zero, mul_sub, Finset.mul_sum] at hmul
    simp only [scaledEot, u_γ, vecDot_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at hmul ⊢
    have hdot : (∑ j, t * (γ⁻¹ * semiDualPotential C γ p p j * v j)) =
        ∑ j, γ⁻¹ * (semiDualPotential C γ p p j * (t * v j)) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot]; linarith
  have hsub_minus : scaledEot C p γ p - scaledEot C p γ (p - t • v) ≤ t * vecDot u_γ v := by
    have hnonneg := tcDivergence_nonneg hp_minus hp C hγ_pos
    rw [tcDivergence_def, vecDot_def] at hnonneg
    have hmul := mul_le_mul_of_nonneg_left hnonneg (inv_nonneg.mpr hγ_pos.le)
    rw [mul_zero, mul_sub, Finset.mul_sum] at hmul
    simp only [scaledEot, u_γ, vecDot_def, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      Finset.mul_sum] at hmul ⊢
    have hdot : (∑ j, t * (γ⁻¹ * semiDualPotential C γ p p j * v j)) =
        -(∑ j, γ⁻¹ * (semiDualPotential C γ p p j * (p j - t * v j - p j))) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot]; linarith
  have hquot_plus : vecDot u_γ v ≤ (scaledEot C p γ (p + t • v) - scaledEot C p γ p) / t :=
    (le_div_iff₀ ht_pos).2 (by linarith)
  have hquot_minus : (scaledEot C p γ p - scaledEot C p γ (p - t • v)) / t ≤ vecDot u_γ v :=
    (div_le_iff₀ ht_pos).2 (by linarith)
  have hdiff_q1 : |(scaledEot C p γ (p + t • v) - scaledEot C p γ p) / t -
      (infScaledEot p (p + t • v) - infScaledEot p p) / t| < ε / 3 := by
    rw [← sub_div, abs_div, abs_of_pos ht_pos]; refine (div_lt_iff₀ ht_pos).2 ?_
    calc |(scaledEot C p γ (p + t • v) - scaledEot C p γ p) -
            (infScaledEot p (p + t • v) - infScaledEot p p)|
      _ = |(scaledEot C p γ (p + t • v) - infScaledEot p (p + t • v)) -
            (scaledEot C p γ p - infScaledEot p p)| := by ring_nf
      _ ≤ |scaledEot C p γ (p + t • v) - infScaledEot p (p + t • v)| +
            |scaledEot C p γ p - infScaledEot p p| := abs_sub _ _
      _ < t * ε / 6 + t * ε / 6 := add_lt_add h1 h2
      _ = ε / 3 * t := by ring
  have hdiff_q2 : |(scaledEot C p γ p - scaledEot C p γ (p - t • v)) / t -
      (infScaledEot p p - infScaledEot p (p - t • v)) / t| < ε / 3 := by
    rw [← sub_div, abs_div, abs_of_pos ht_pos]; refine (div_lt_iff₀ ht_pos).2 ?_
    calc |(scaledEot C p γ p - scaledEot C p γ (p - t • v)) -
            (infScaledEot p p - infScaledEot p (p - t • v))|
      _ = |(scaledEot C p γ p - infScaledEot p p) -
            (scaledEot C p γ (p - t • v) - infScaledEot p (p - t • v))| := by ring_nf
      _ ≤ |scaledEot C p γ p - infScaledEot p p| +
            |scaledEot C p γ (p - t • v) - infScaledEot p (p - t • v)| := abs_sub _ _
      _ < t * ε / 6 + t * ε / 6 := add_lt_add h2 h3
      _ = ε / 3 * t := by ring
  have hlin_diff : vecDot (u_γ - u_inf) v = vecDot u_γ v - vecDot u_inf v := by
    simp only [vecDot_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [Real.dist_eq, sub_zero, hlin_diff, abs_lt]
  exact ⟨by linarith [(abs_lt.mp hinf_neg).1, (abs_lt.mp hdiff_q2).1],
    by linarith [(abs_lt.mp hinf_pos).2, (abs_lt.mp hdiff_q1).2]⟩

private lemma tendsto_sum_univ_real {α : Type*} [Fintype α] {f : α → ℝ → ℝ} {a : α → ℝ}
    (hf : ∀ x, Filter.Tendsto (f x) Filter.atTop (𝓝 (a x))) :
    Filter.Tendsto (fun t ↦ ∑ x, f x t) Filter.atTop (𝓝 (∑ x, a x)) := by
  classical
  suffices ∀ s : Finset α,
      Filter.Tendsto (fun t ↦ ∑ x ∈ s, f x t) Filter.atTop (𝓝 (∑ x ∈ s, a x)) from
    this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simpa [Finset.sum_insert hx] using (hf x).add ih

private lemma marginalKL_eq_bregman_negEntSum {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ interiorSimplex m) :
    marginalKL q p =
      infScaledEot p q - infScaledEot p p - vecDot (fun j ↦ Real.log (p j) + 1) (q - p) := by
  obtain ⟨hq0, hq1⟩ := mem_simplex_iff.1 hq
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp
  have hsum_diff : ∑ j, (q j - p j) = 0 := by rw [Finset.sum_sub_distrib, hq1, hp1, sub_self]
  rw [marginalKL_eq_sum]; simp only [infScaledEot, negEntSum, vecDot_def, Pi.sub_apply]
  have hterm (j : Fin m) : q j * Real.log (q j / p j) = q j * Real.log (q j) -
      p j * Real.log (p j) - (Real.log (p j) + 1) * (q j - p j) + (q j - p j) := by
    rcases eq_or_lt_of_le (hq0 j) with h0 | hpos
    · simp [← h0]; ring
    · rw [Real.log_div hpos.ne' (hp0 j).ne']; ring
  calc ∑ j, q j * Real.log (q j / p j)
    _ = ∑ j, (q j * Real.log (q j) - p j * Real.log (p j) -
          (Real.log (p j) + 1) * (q j - p j) + (q j - p j)) :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = (∑ j, q j * Real.log (q j)) - (∑ j, p j * Real.log (p j)) -
          (∑ j, (Real.log (p j) + 1) * (q j - p j)) + ∑ j, (q j - p j) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = _ := by rw [hsum_diff]; ring

private def basisDiffVec (p : Fin m → ℝ) (j : Fin m) : Fin m → ℝ :=
  fun k ↦ if k = j then 1 - p k else -p k

private noncomputable def highTempErrBound (C : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) (γ : ℝ) : ℝ :=
  2 * (costMaxAbs C / γ + costMaxAbs C ^ 2 / (2 * γ ^ 2)) +
    ∑ j, |vecDot (γ⁻¹ • semiDualPotential C γ p p - fun i ↦ Real.log (p i) + 1)
      (basisDiffVec p j)|

private lemma abs_inv_mul_tcDivergence_sub_marginalKL_le
    (C : Matrix (Fin m) (Fin m) ℝ) {p q : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) (hq : q ∈ simplex m) {γ : ℝ} (hγ : 0 < γ) :
    |γ⁻¹ * tcDivergence C γ (semiDualPotential C γ p p) q p - marginalKL q p| ≤
      highTempErrBound C p γ := by
  have hp_simp : p ∈ simplex m := interiorSimplex_subset_simplex m hp
  obtain ⟨hq0, hq1⟩ := mem_simplex_iff.1 hq
  set u_inf : Fin m → ℝ := fun j ↦ Real.log (p j) + 1
  set u_γ : Fin m → ℝ := γ⁻¹ • semiDualPotential C γ p p
  have hident : γ⁻¹ * tcDivergence C γ (semiDualPotential C γ p p) q p - marginalKL q p =
      (scaledEot C p γ q - infScaledEot p q) - (scaledEot C p γ p - infScaledEot p p) -
        vecDot (u_γ - u_inf) (q - p) := by
    rw [marginalKL_eq_bregman_negEntSum hq hp, tcDivergence_def]
    simp only [scaledEot, u_γ, vecDot_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hdot : (∑ j, (γ⁻¹ * semiDualPotential C γ p p j - u_inf j) * (q j - p j)) =
        γ⁻¹ * (∑ j, semiDualPotential C γ p p j * (q j - p j)) - ∑ j, u_inf j * (q j - p j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot]; ring
  have hq_decomp : vecDot (u_γ - u_inf) (q - p) =
      ∑ j, q j * vecDot (u_γ - u_inf) (basisDiffVec p j) := by
    simp only [vecDot_def, basisDiffVec, Pi.sub_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hq_exp : q k - p k = ∑ j, q j * (if k = j then 1 - p k else -p k) := by
      have hterm (j : Fin m) : q j * (if k = j then 1 - p k else -p k) =
          (if k = j then q j else 0) - q j * p k := by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, one_mul]
      have hsing : (∑ j : Fin m, if k = j then q j else 0) = q k := by
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Ne.symm hjk]) (by simp)]; simp
      rw [hsing]
    rw [hq_exp, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hdot_abs : |vecDot (u_γ - u_inf) (q - p)| ≤
      ∑ j, |vecDot (u_γ - u_inf) (basisDiffVec p j)| := by
    rw [hq_decomp]
    calc |∑ j, q j * vecDot (u_γ - u_inf) (basisDiffVec p j)|
      _ ≤ ∑ j, |q j * vecDot (u_γ - u_inf) (basisDiffVec p j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, q j * |vecDot (u_γ - u_inf) (basisDiffVec p j)| :=
          Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hq0 j)]
      _ ≤ ∑ j, 1 * |vecDot (u_γ - u_inf) (basisDiffVec p j)| := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have := Finset.single_le_sum (fun i _ ↦ hq0 i) (Finset.mem_univ j); linarith
      _ = ∑ j, |vecDot (u_γ - u_inf) (basisDiffVec p j)| := by simp
  have hb_q := abs_scaledEot_sub_infScaledEot_le C hp_simp hq hγ
  have hb_p := abs_scaledEot_sub_infScaledEot_le C hp_simp hp_simp hγ
  rw [hident]
  calc |(scaledEot C p γ q - infScaledEot p q) -
          (scaledEot C p γ p - infScaledEot p p) - vecDot (u_γ - u_inf) (q - p)|
    _ ≤ |(scaledEot C p γ q - infScaledEot p q) -
          (scaledEot C p γ p - infScaledEot p p)| + |vecDot (u_γ - u_inf) (q - p)| := abs_sub _ _
    _ ≤ |scaledEot C p γ q - infScaledEot p q| +
          |scaledEot C p γ p - infScaledEot p p| + |vecDot (u_γ - u_inf) (q - p)| := by
        linarith [abs_sub (scaledEot C p γ q - infScaledEot p q)
          (scaledEot C p γ p - infScaledEot p p)]
    _ ≤ highTempErrBound C p γ := by dsimp only [highTempErrBound, u_γ, u_inf]; linarith

/-- Uniform high-temperature KL limit (`thm:limits`): for any finite cost
$C$ and $p \in \Delta_m^\circ$,
$\sup_{q \in \Delta_m} |\gamma^{-1} D_\gamma^{\mathrm{TC}}(q \Vert p) - \mathrm{KL}(q \Vert p)|
\to 0$ as $\gamma \to \infty$. -/
theorem tendsto_sSup_abs_inv_mul_tcDivergence_sub_marginalKL
    (C : Matrix (Fin m) (Fin m) ℝ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) :
    Filter.Tendsto
      (fun γ ↦ sSup ((fun q ↦
        |γ⁻¹ * tcDivergence C γ (semiDualPotential C γ p p) q p - marginalKL q p|) '' simplex m))
      Filter.atTop (𝓝 0) := by
  obtain ⟨_, hp1⟩ := mem_interiorSimplex_iff.1 hp
  have hp_simp : p ∈ simplex m := interiorSimplex_subset_simplex m hp
  have he_sum (j : Fin m) : ∑ k, basisDiffVec p j k = 0 := by
    have hterm (k : Fin m) : basisDiffVec p j k = (if k = j then 1 else 0) - p k := by
      dsimp only [basisDiffVec]; split_ifs <;> ring
    simp_rw [hterm]; rw [Finset.sum_sub_distrib, hp1]
    have hsing : (∑ k : Fin m, if k = j then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]; simp
    linarith
  have hB_tendsto : Filter.Tendsto (highTempErrBound C p) Filter.atTop (𝓝 0) := by
    have h3 : Filter.Tendsto (fun γ ↦ ∑ j, |vecDot (γ⁻¹ • semiDualPotential C γ p p -
        fun i ↦ Real.log (p i) + 1) (basisDiffVec p j)|) Filter.atTop (𝓝 0) := by
      have hterm (j : Fin m) : Filter.Tendsto (fun γ ↦ |vecDot (γ⁻¹ • semiDualPotential C γ p p -
          fun i ↦ Real.log (p i) + 1) (basisDiffVec p j)|) Filter.atTop (𝓝 0) := by
        have h := (tendsto_scaledPotential_dir C hp (he_sum j)).abs; rwa [abs_zero] at h
      simpa using tendsto_sum_univ_real hterm
    have hB_eq : highTempErrBound C p = fun γ ↦
        2 * (costMaxAbs C / γ + costMaxAbs C ^ 2 / (2 * γ ^ 2)) +
          ∑ j, |vecDot (γ⁻¹ • semiDualPotential C γ p p - fun i ↦ Real.log (p i) + 1)
            (basisDiffVec p j)| := rfl
    rw [hB_eq]; simpa using (tendsto_const_nhds.mul (tendsto_costMaxAbs_err C)).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
    refine le_csSup_of_le ⟨highTempErrBound C p γ, ?_⟩ ⟨p, hp_simp, rfl⟩ (abs_nonneg _)
    rintro _ ⟨q, hq, rfl⟩; exact abs_inv_mul_tcDivergence_sub_marginalKL_le C hp hq hγ
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
    refine csSup_le ⟨_, ⟨p, hp_simp, rfl⟩⟩ ?_
    rintro _ ⟨q, hq, rfl⟩; exact abs_inv_mul_tcDivergence_sub_marginalKL_le C hp hq hγ

end HighTemperatureLimits

section HighTemperatureSetAndRiskConvergence

variable {m : ℕ}

private lemma continuous_sum_univ_real {α β : Type*} [TopologicalSpace α] [Fintype β]
    {f : β → α → ℝ} (hf : ∀ b, Continuous (f b)) :
    Continuous (fun a ↦ ∑ b, f b a) := by
  classical
  suffices ∀ s : Finset β, Continuous (fun a ↦ ∑ b ∈ s, f b a) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert b s hb ih =>
    have heq : (fun a ↦ ∑ x ∈ insert b s, f x a) = fun a ↦ f b a + ∑ x ∈ s, f x a := by
      ext a; exact Finset.sum_insert hb
    rw [heq]; exact (hf b).add ih

private lemma isCompact_simplex (m : ℕ) : IsCompact (simplex m) := by
  have hclosed : IsClosed (simplex m) := by
    have heq : simplex m = (⋂ j : Fin m, {q : Fin m → ℝ | 0 ≤ q j}) ∩
        {q : Fin m → ℝ | ∑ j, q j = 1} := by
      ext q; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, mem_simplex_iff]
    rw [heq]
    exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_eq (continuous_sum_univ_real fun j ↦ continuous_apply j) continuous_const)
  have hsub : simplex m ⊆ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by
    intro q hq j _; obtain ⟨hq0, hq1⟩ := mem_simplex_iff.1 hq; refine ⟨hq0 j, ?_⟩
    have hle := Finset.single_le_sum (fun i _ ↦ hq0 i) (Finset.mem_univ j); linarith
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma continuous_marginalKL_left {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) :
    Continuous (fun q : Fin m → ℝ ↦ marginalKL q p) := by
  obtain ⟨hp0, _⟩ := mem_interiorSimplex_iff.1 hp
  have heq : (fun q : Fin m → ℝ ↦ marginalKL q p) =
      fun q ↦ ∑ j, p j * ((q j / p j) * Real.log (q j / p j)) := by
    ext q; rw [marginalKL_eq_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : p j * (q j / p j) = q j := mul_div_cancel₀ _ (hp0 j).ne'
    calc q j * Real.log (q j / p j) = (p j * (q j / p j)) * Real.log (q j / p j) := by rw [hmul]
      _ = p j * ((q j / p j) * Real.log (q j / p j)) := by ring
  rw [heq]; refine continuous_sum_univ_real fun j ↦ ?_
  have happ : Continuous (fun q : Fin m → ℝ ↦ q j) := continuous_apply j
  exact continuous_const.mul (Real.continuous_mul_log.comp (happ.div_const (p j)))

private lemma continuous_l1Norm_sub (r : Fin m → ℝ) :
    Continuous (fun q : Fin m → ℝ ↦ l1Norm (q - r)) := by
  simp only [l1Norm_def, Pi.sub_apply]; refine continuous_sum_univ_real fun j ↦ ?_
  have happ : Continuous (fun q : Fin m → ℝ ↦ q j) := continuous_apply j
  exact (happ.sub continuous_const).abs

private lemma marginalKL_convex_comb_le {p q₁ q₂ : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) (hq₁ : q₁ ∈ simplex m) (hq₂ : q₂ ∈ simplex m)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    marginalKL (a • q₁ + b • q₂) p ≤ a * marginalKL q₁ p + b * marginalKL q₂ p := by
  obtain ⟨hp0, _⟩ := mem_interiorSimplex_iff.1 hp
  obtain ⟨hq₁0, _⟩ := mem_simplex_iff.1 hq₁
  obtain ⟨hq₂0, _⟩ := mem_simplex_iff.1 hq₂
  rw [marginalKL_eq_sum, marginalKL_eq_sum, marginalKL_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hconv := Real.concaveOn_negMulLog.2 (hq₁0 j) (hq₂0 j) ha hb hab
  simp only [Real.negMulLog_def, smul_eq_mul] at hconv
  have hpj : 0 < p j := hp0 j
  have hterm (x : ℝ) (hx : 0 ≤ x) :
      x * Real.log (x / p j) = x * Real.log x - x * Real.log (p j) := by
    rcases hx.eq_or_lt with rfl | hxpos
    · simp
    · rw [Real.log_div hxpos.ne' hpj.ne']; ring
  have hcomb_nonneg : 0 ≤ a * q₁ j + b * q₂ j :=
    add_nonneg (mul_nonneg ha (hq₁0 j)) (mul_nonneg hb (hq₂0 j))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hterm (a * q₁ j + b * q₂ j) hcomb_nonneg, hterm (q₁ j) (hq₁0 j), hterm (q₂ j) (hq₂0 j)]
  linarith

private lemma eventually_all_finset_real {α : Type*} (s : Finset α)
    {P : α → ℝ → Prop} (hP : ∀ x ∈ s, ∀ᶠ γ in Filter.atTop, P x γ) :
    ∀ᶠ γ in Filter.atTop, ∀ x ∈ s, P x γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' := hP a (Finset.mem_insert_self a s)
    have hs' := ih fun x hx ↦ hP x (Finset.mem_insert_of_mem hx)
    filter_upwards [ha', hs'] with γ hγa hγs x hx
    rcases Finset.mem_insert.1 hx with rfl | hxs
    · exact hγa
    · exact hγs x hxs

/-- Symmetric Hausdorff convergence of scaled tangent-centered ambiguity sets
$\mathcal{U}_{\gamma\tau, \gamma}^{\mathrm{TC}}(p)$ to the marginal KL ball
$\{q \in \Delta_m : \mathrm{KL}(q \Vert p) \le \tau\}$ in $\ell_1$ distance as
$\gamma \to \infty$ (`main.tex:271-274`, `appendix.tex:297-300`). -/
theorem hausdorff_tendsto_tcAmbiguitySet_klBall
    (C : Matrix (Fin m) (Fin m) ℝ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ ε > 0, ∀ᶠ γ in Filter.atTop,
      (∀ q ∈ tcAmbiguitySet C γ (semiDualPotential C γ p p) p (γ * τ),
        ∃ r ∈ {x ∈ simplex m | marginalKL x p ≤ τ}, l1Norm (q - r) < ε) ∧
      (∀ r ∈ {x ∈ simplex m | marginalKL x p ≤ τ},
        ∃ q ∈ tcAmbiguitySet C γ (semiDualPotential C γ p p) p (γ * τ), l1Norm (q - r) < ε) := by
  have hp_simp : p ∈ simplex m := interiorSimplex_subset_simplex m hp
  set klBall : Set (Fin m → ℝ) := {x ∈ simplex m | marginalKL x p ≤ τ}
  let δ (γ : ℝ) : ℝ :=
    sSup ((fun q ↦ |γ⁻¹ * tcDivergence C γ (semiDualPotential C γ p p) q p - marginalKL q p|) ''
      simplex m)
  have hδ_lim : Filter.Tendsto δ Filter.atTop (𝓝 0) :=
    tendsto_sSup_abs_inv_mul_tcDivergence_sub_marginalKL C hp
  have hδ_bound {γ : ℝ} (hγ : 0 < γ) {q : Fin m → ℝ} (hq : q ∈ simplex m) :
      |γ⁻¹ * tcDivergence C γ (semiDualPotential C γ p p) q p - marginalKL q p| ≤ δ γ := by
    refine le_csSup ⟨highTempErrBound C p γ, ?_⟩ ⟨q, hq, rfl⟩
    rintro _ ⟨x, hx, rfl⟩; exact abs_inv_mul_tcDivergence_sub_marginalKL_le C hp hx hγ
  intro ε hε
  have hdir1 : ∀ᶠ γ in Filter.atTop,
      ∀ q ∈ tcAmbiguitySet C γ (semiDualPotential C γ p p) p (γ * τ),
        ∃ r ∈ klBall, l1Norm (q - r) < ε := by
    by_contra hnot
    have hfreq : ∃ᶠ γ in Filter.atTop,
        ∃ q ∈ tcAmbiguitySet C γ (semiDualPotential C γ p p) p (γ * τ),
          ∀ r ∈ klBall, ε ≤ l1Norm (q - r) := by
      rw [Filter.not_eventually] at hnot
      refine hnot.mono fun γ hγ ↦ ?_; push Not at hγ; exact hγ
    choose γ_seq hγ_ge q_seq hq_mem hq_far using
      fun n : ℕ ↦ Filter.frequently_atTop.1 hfreq ((n : ℝ) + 1)
    obtain ⟨q_lim, hq_lim_simp, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_simplex m).tendsto_subseq fun n ↦ (mem_tcAmbiguitySet_iff.1 (hq_mem n)).1
    have hγ_top : Filter.Tendsto (γ_seq ∘ φ) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]; intro b; obtain ⟨N, hN⟩ := exists_nat_ge b
      refine ⟨N, fun n hn ↦ ?_⟩; simp only [Function.comp_apply]
      have hφn : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn.trans (hφ_mono.id_le n)
      linarith [hγ_ge (φ n)]
    have hkl_le_seq : ∀ n, marginalKL (q_seq (φ n)) p ≤ τ + δ (γ_seq (φ n)) := by
      intro n
      have hγn : 0 < γ_seq (φ n) := by linarith [hγ_ge (φ n), Nat.cast_nonneg (α := ℝ) (φ n)]
      obtain ⟨hq_s, hD_le⟩ := mem_tcAmbiguitySet_iff.1 (hq_mem (φ n))
      have hscaled_le : (γ_seq (φ n))⁻¹ * tcDivergence C (γ_seq (φ n))
            (semiDualPotential C (γ_seq (φ n)) p p) (q_seq (φ n)) p ≤ τ := by
        rw [inv_mul_eq_div, div_le_iff₀ hγn]; linarith
      linarith [(abs_le.mp (hδ_bound hγn hq_s)).1]
    have hqlim_mem : q_lim ∈ klBall := ⟨hq_lim_simp, by
      have hlim_rhs : Filter.Tendsto (fun n ↦ τ + δ (γ_seq (φ n))) Filter.atTop (𝓝 (τ + 0)) :=
        tendsto_const_nhds.add (hδ_lim.comp hγ_top)
      rw [add_zero] at hlim_rhs
      exact le_of_tendsto_of_tendsto
        ((continuous_marginalKL_left hp).continuousAt.tendsto.comp hφ_lim) hlim_rhs
        (Filter.Eventually.of_forall hkl_le_seq)⟩
    have hl1_lim : Filter.Tendsto (fun n ↦ l1Norm (q_seq (φ n) - q_lim)) Filter.atTop (𝓝 0) := by
      have h0 : l1Norm (0 : Fin m → ℝ) = 0 := by simp [l1Norm_def]
      have hcomp := (continuous_l1Norm_sub q_lim).continuousAt.tendsto.comp hφ_lim
      rw [sub_self, h0] at hcomp; exact hcomp
    linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hl1_lim
      (Filter.Eventually.of_forall fun n ↦ hq_far (φ n) q_lim hqlim_mem)]
  have hdir2 : ∀ᶠ γ in Filter.atTop,
      ∀ r ∈ klBall,
        ∃ q ∈ tcAmbiguitySet C γ (semiDualPotential C γ p p) p (γ * τ), l1Norm (q - r) < ε := by
    have hK_compact : IsCompact klBall :=
      (isCompact_simplex m).of_isClosed_subset ((isCompact_simplex m).isClosed.inter
        (isClosed_le (continuous_marginalKL_left hp) continuous_const))
        (by rintro _ ⟨hx, _⟩; exact hx)
    let U : (Fin m → ℝ) → Set (Fin m → ℝ) := fun r ↦ {y | l1Norm (y - r) < ε / 2}
    obtain ⟨S, hS_sub, hS_cov⟩ := hK_compact.elim_nhds_subcover U fun r _ ↦
      (isOpen_lt (continuous_l1Norm_sub r) continuous_const).mem_nhds
        (by change l1Norm (r - r) < ε / 2; simp [l1Norm_def, hε])
    set t : ℝ := min (1 / 2) (ε / 4)
    have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
    have h1mt_nonneg : 0 ≤ 1 - t := by linarith [min_le_left (1 / 2) (ε / 4)]
    have hS_ev : ∀ᶠ γ in Filter.atTop, ∀ r₀ ∈ S,
        ∃ q₀ ∈ tcAmbiguitySet C γ (semiDualPotential C γ p p) p (γ * τ),
          l1Norm (q₀ - r₀) ≤ ε / 2 := by
      refine eventually_all_finset_real S fun r₀ hr₀ ↦ ?_
      obtain ⟨hr₀_simp, hr₀_kl⟩ := hS_sub r₀ hr₀
      set q₀ : Fin m → ℝ := (1 - t) • r₀ + t • p
      have hq₀_simp : q₀ ∈ simplex m := by
        obtain ⟨hr0, hr1⟩ := mem_simplex_iff.1 hr₀_simp
        obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp_simp
        refine mem_simplex_iff.2 ⟨fun j ↦ add_nonneg (mul_nonneg h1mt_nonneg (hr0 j))
          (mul_nonneg ht_pos.le (hp0 j)), ?_⟩
        simp only [q₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hr1, hp1]; linarith
      have hq₀_kl : marginalKL q₀ p < τ := by
        have hconv :=
          marginalKL_convex_comb_le hp hr₀_simp hp_simp h1mt_nonneg ht_pos.le (by ring)
        have hkl_pp : marginalKL p p = 0 := by rw [marginalKL_eq_sum]; simp
        rw [hkl_pp, mul_zero, add_zero] at hconv
        have hle1 : (1 - t) * marginalKL r₀ p ≤ (1 - t) * τ :=
          mul_le_mul_of_nonneg_left hr₀_kl h1mt_nonneg
        have hlt2 : (1 - t) * τ < τ := by nlinarith
        linarith
      have hq₀_dist : l1Norm (q₀ - r₀) ≤ ε / 2 := by
        have hvec : q₀ - r₀ = t • (p - r₀) := by
          ext j; simp only [q₀, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        calc l1Norm (q₀ - r₀) = t * l1Norm (p - r₀) := by
              simp only [l1Norm_def, hvec, Pi.smul_apply, smul_eq_mul, abs_mul,
                abs_of_pos ht_pos, ← Finset.mul_sum]
          _ ≤ t * 2 := mul_le_mul_of_nonneg_left (l1Norm_sub_le_two hp_simp hr₀_simp) ht_pos.le
          _ ≤ (ε / 4) * 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num)
          _ = ε / 2 := by ring
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
        hδ_lim (Iio_mem_nhds (by linarith : 0 < τ - marginalKL q₀ p))] with γ hγ hδγ
      refine ⟨q₀, mem_tcAmbiguitySet_iff.2 ⟨hq₀_simp, ?_⟩, hq₀_dist⟩
      have hdiff := (abs_le.mp (hδ_bound hγ hq₀_simp)).2
      have hδγ' : δ γ < τ - marginalKL q₀ p := hδγ
      have hscaled_le : γ⁻¹ * tcDivergence C γ (semiDualPotential C γ p p) q₀ p ≤ τ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hscaled_le hγ.le
      have hcancel : γ * (γ⁻¹ * tcDivergence C γ (semiDualPotential C γ p p) q₀ p) =
          tcDivergence C γ (semiDualPotential C γ p p) q₀ p := by field_simp [hγ.ne']
      linarith
    filter_upwards [hS_ev] with γ hγ r hr
    have hr_cov := hS_cov hr; simp only [Set.mem_iUnion, exists_prop] at hr_cov
    obtain ⟨r₀, hr₀S, hrU⟩ := hr_cov; obtain ⟨q₀, hq₀_mem, hq₀_dist⟩ := hγ r₀ hr₀S
    refine ⟨q₀, hq₀_mem, ?_⟩
    have htri : l1Norm (q₀ - r) ≤ l1Norm (q₀ - r₀) + l1Norm (r - r₀) := by
      simp only [l1Norm_def, Pi.sub_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : q₀ j - r j = (q₀ j - r₀ j) - (r j - r₀ j) := by ring
      rw [h1]; exact abs_sub _ _
    have hrU' : l1Norm (r - r₀) < ε / 2 := hrU; linarith
  filter_upwards [hdir1, hdir2] with γ h1 h2; exact ⟨h1, h2⟩

/-- Uniform high-temperature convergence of bounded-loss DRO risks at radius $\rho = \gamma \tau$
to the KL-DRO risk over all loss vectors $L$ with $\|L\|_\infty \le B$
(`main.tex:282`, `appendix.tex:300`). -/
theorem tendsto_droPrimalRisk_mul_atTop
    (C : Matrix (Fin m) (Fin m) ℝ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    {τ B : ℝ} (hτ : 0 < τ) (hB : 0 ≤ B) :
    ∀ ε > 0, ∀ᶠ γ in Filter.atTop,
      ∀ L : Fin m → ℝ, (∀ j, |L j| ≤ B) →
        |droPrimalRisk C γ (semiDualPotential C γ p p) p (γ * τ) L -
          sSup ((fun q ↦ vecDot q L) '' {q ∈ simplex m | marginalKL q p ≤ τ})| < ε := by
  have hp_simp : p ∈ simplex m := interiorSimplex_subset_simplex m hp
  set klBall : Set (Fin m → ℝ) := {q ∈ simplex m | marginalKL q p ≤ τ}
  have hp_kl : p ∈ klBall := ⟨hp_simp, by rw [marginalKL_eq_sum]; simp [hτ.le]⟩
  set B' : ℝ := B + 1
  have hB' : 0 < B' := by linarith
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hausdorff_tendsto_tcAmbiguitySet_klBall C hp hτ (ε / (2 * B')) (div_pos hε (by positivity)))
  refine Filter.eventually_atTop.2 ⟨max N 1, fun γ hγ L hL ↦ ?_⟩
  have hL' : ∀ j, |L j| ≤ B' := fun j ↦ (hL j).trans (by linarith)
  have hdot_lip (q r : Fin m → ℝ) : |vecDot q L - vecDot r L| ≤ B' * l1Norm (q - r) := by
    have hsub : vecDot q L - vecDot r L = ∑ j, (q j - r j) * L j := by
      simp only [vecDot_def, sub_mul, Finset.sum_sub_distrib]
    rw [hsub]
    calc |∑ j, (q j - r j) * L j| ≤ ∑ j, |(q j - r j) * L j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |q j - r j| * |L j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j, |q j - r j| * B' :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hL' j) (abs_nonneg _)
      _ = B' * l1Norm (q - r) := by simp only [l1Norm_def, Pi.sub_apply, ← Finset.sum_mul]; ring
  have hγ_pos : 0 < γ := by linarith [(le_max_right N 1).trans hγ]
  obtain ⟨h1, h2⟩ := hN γ ((le_max_left N 1).trans hγ)
  have hp_tc : p ∈ tcAmbiguitySet C γ (semiDualPotential C γ p p) p (γ * τ) :=
    mem_tcAmbiguitySet_iff.2 ⟨hp_simp, by rw [tcDivergence_self]; positivity⟩
  have hcancel : B' * (ε / (2 * B')) = ε / 2 := by field_simp [hB'.ne']
  have hup : droPrimalRisk C γ (semiDualPotential C γ p p) p (γ * τ) L ≤
      sSup ((fun q ↦ vecDot q L) '' klBall) + ε / 2 := by
    rw [droPrimalRisk_def]; refine csSup_le ⟨vecDot p L, ⟨p, hp_tc, rfl⟩⟩ ?_
    rintro _ ⟨q, hq, rfl⟩; dsimp only; obtain ⟨r, hr, hqr⟩ := h1 q hq
    have hr_le := le_csSup
      (bddAbove_vecDot_on_simplex hL' klBall (by rintro _ ⟨hx, _⟩; exact hx)) ⟨r, hr, rfl⟩
    have hdiff := (abs_le.mp (hdot_lip q r)).2
    have hmul : B' * l1Norm (q - r) < ε / 2 := by
      have := mul_lt_mul_of_pos_left hqr hB'; linarith
    linarith
  have hdown : sSup ((fun q ↦ vecDot q L) '' klBall) ≤
      droPrimalRisk C γ (semiDualPotential C γ p p) p (γ * τ) L + ε / 2 := by
    rw [droPrimalRisk_def]; refine csSup_le ⟨vecDot p L, ⟨p, hp_kl, rfl⟩⟩ ?_
    rintro _ ⟨r, hr, rfl⟩; dsimp only; obtain ⟨q, hq, hqr⟩ := h2 r hr
    have hq_le := le_csSup
      (bddAbove_vecDot_on_simplex hL' _ fun x hx ↦ (mem_tcAmbiguitySet_iff.1 hx).1) ⟨q, hq, rfl⟩
    have hdiff := (abs_le.mp (hdot_lip r q)).2
    have hsym : l1Norm (r - q) = l1Norm (q - r) := by
      simp only [l1Norm_def, Pi.sub_apply, abs_sub_comm]
    have hmul : B' * l1Norm (r - q) < ε / 2 := by
      rw [hsym]; have := mul_lt_mul_of_pos_left hqr hB'; linarith
    linarith
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- Indexed supremum formulation of uniform high-temperature DRO risk convergence at radius
$\rho = \gamma \tau$ over parameter-indexed bounded losses $\sup_\theta \|L(\theta)\|_\infty \le B$
(`main.tex:282`, `appendix.tex:300`). -/
theorem tendsto_sSup_abs_droPrimalRisk_mul_sub_klDroRisk
    {Θ : Type*} (C : Matrix (Fin m) (Fin m) ℝ)
    {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) {τ B : ℝ} (hτ : 0 < τ) (hB : 0 ≤ B)
    {L : Θ → Fin m → ℝ} (hL : ∀ θ j, |L θ j| ≤ B) :
    Filter.Tendsto
      (fun γ ↦ sSup (Set.range fun θ : Θ ↦
        |droPrimalRisk C γ (semiDualPotential C γ p p) p (γ * τ) (L θ) -
          sSup ((fun q ↦ vecDot q (L θ)) '' {q ∈ simplex m | marginalKL q p ≤ τ})|))
      Filter.atTop (𝓝 0) := by
  by_cases hΘ : Nonempty Θ
  · obtain ⟨θ₀⟩ := hΘ
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (tendsto_droPrimalRisk_mul_atTop C hp hτ hB (ε / 2) (half_pos hε))
    refine ⟨N, fun γ hγ ↦ ?_⟩
    set S : Set ℝ := Set.range fun θ : Θ ↦
      |droPrimalRisk C γ (semiDualPotential C γ p p) p (γ * τ) (L θ) -
        sSup ((fun q ↦ vecDot q (L θ)) '' {q ∈ simplex m | marginalKL q p ≤ τ})|
    have hle_ub : ∀ x ∈ S, x ≤ ε / 2 := by
      rintro _ ⟨θ, rfl⟩; exact (hN γ hγ (L θ) (hL θ)).le
    have hnonneg : 0 ≤ sSup S := le_csSup_of_le ⟨ε / 2, hle_ub⟩ ⟨θ₀, rfl⟩ (abs_nonneg _)
    have hle : sSup S ≤ ε / 2 := csSup_le ⟨_, ⟨θ₀, rfl⟩⟩ hle_ub
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]; linarith
  · have hemp : ∀ γ : ℝ, (Set.range fun θ : Θ ↦
        |droPrimalRisk C γ (semiDualPotential C γ p p) p (γ * τ) (L θ) -
          sSup ((fun q ↦ vecDot q (L θ)) '' {q ∈ simplex m | marginalKL q p ≤ τ})|) = ∅ :=
      fun _ ↦ Set.range_eq_empty_iff.2 ⟨fun θ ↦ hΘ ⟨θ⟩⟩
    simp_rw [hemp, Real.sSup_empty]
    exact tendsto_const_nhds

/-- Pointwise high-temperature convergence of DRO risk at radius $\rho = \gamma \tau$ to the
KL-DRO risk for a fixed loss vector $L$ (`main.tex:282`, `appendix.tex:300`). -/
theorem tendsto_droPrimalRisk_mul_atTop_of_fixed
    (C : Matrix (Fin m) (Fin m) ℝ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    {τ : ℝ} (hτ : 0 < τ) (L : Fin m → ℝ) :
    Filter.Tendsto
      (fun γ ↦ droPrimalRisk C γ (semiDualPotential C γ p p) p (γ * τ) L)
      Filter.atTop
      (𝓝 (sSup ((fun q ↦ vecDot q L) '' {q ∈ simplex m | marginalKL q p ≤ τ}))) := by
  have hB : 0 ≤ ∑ j, |L j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (tendsto_droPrimalRisk_mul_atTop C hp hτ hB ε hε)
  exact ⟨N, fun γ hγ ↦ by
    rw [Real.dist_eq]
    exact hN γ hγ L fun j ↦ Finset.single_le_sum (fun i _ ↦ abs_nonneg (L i)) (Finset.mem_univ j)⟩

/-- Fixed-radius collapse (`main.tex:271`): at fixed $\rho \ge 0$, $p$ lies in every
$\mathcal{U}_{\rho, \gamma}^{\mathrm{TC}}(p)$, every
$q \in \mathcal{U}_{\rho, \gamma}^{\mathrm{TC}}(p)$ satisfies
$\|q - p\|_1 \le \sqrt{2 \rho / \gamma}$, and $\mathcal{U}_{\rho, \gamma}^{\mathrm{TC}}(p)$
collapses uniformly to $\{p\}$ as $\gamma \to \infty$. -/
theorem tcAmbiguitySet_fixed_rho_collapse (C : Matrix (Fin m) (Fin m) ℝ)
    {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ {γ : ℝ}, 0 < γ → p ∈ tcAmbiguitySet C γ (semiDualPotential C γ p p) p ρ) ∧
    (∀ {γ : ℝ}, 0 < γ → ∀ q ∈ tcAmbiguitySet C γ (semiDualPotential C γ p p) p ρ,
      l1Norm (q - p) ≤ Real.sqrt (2 * ρ / γ)) ∧
    (∀ ε > 0, ∀ᶠ γ in Filter.atTop,
      ∀ q ∈ tcAmbiguitySet C γ (semiDualPotential C γ p p) p ρ, l1Norm (q - p) < ε) := by
  have hmem_p : ∀ {γ : ℝ}, 0 < γ →
      p ∈ tcAmbiguitySet C γ (semiDualPotential C γ p p) p ρ := by
    intro γ _
    refine mem_tcAmbiguitySet_iff.2 ⟨interiorSimplex_subset_simplex m hp, ?_⟩
    rw [tcDivergence_self]
    exact hρ
  have hbound : ∀ {γ : ℝ}, 0 < γ →
      ∀ q ∈ tcAmbiguitySet C γ (semiDualPotential C γ p p) p ρ,
        l1Norm (q - p) ≤ Real.sqrt (2 * ρ / γ) := by
    intro γ hγ q hq_mem
    obtain ⟨hq, hdiv⟩ := mem_tcAmbiguitySet_iff.1 hq_mem
    have htv := (tcDivergence_ge_marginalKL_and_l1 hq hp C hγ).2
    have hkl := (tcDivergence_ge_marginalKL_and_l1 hq hp C hγ).1
    have hsq : l1Norm (q - p) ^ 2 ≤ 2 * ρ / γ := by
      have h1 : 2⁻¹ * γ * l1Norm (q - p) ^ 2 ≤ ρ := htv.trans (hkl.trans hdiv)
      rw [le_div_iff₀ hγ]
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  refine ⟨hmem_p, hbound, fun ε hε ↦ ?_⟩
  have hlim : Filter.Tendsto (fun γ : ℝ ↦ Real.sqrt (2 * ρ / γ)) Filter.atTop (𝓝 0) := by
    have hdiv : Filter.Tendsto (fun γ : ℝ ↦ 2 * ρ / γ) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hsqrt : Filter.Tendsto (fun γ : ℝ ↦ Real.sqrt (2 * ρ / γ))
        Filter.atTop (𝓝 (Real.sqrt 0)) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
    rwa [Real.sqrt_zero] at hsqrt
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hlim (Iio_mem_nhds hε)] with
    γ hγ hlt q hq
  exact (hbound hγ q hq).trans_lt hlt

end HighTemperatureSetAndRiskConvergence

end Papers.arxiv_2610_30144

end
