module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Arcia-Lopez, Marek Gluza, Yudai
   Suzuki, Cyrus Mostajeran, "Quantum-compatible Riemannian conjugate gradient for ground-state
   preparation", arXiv:2610.21782 (v1), https://arxiv.org/abs/2610.21782. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21782.ProductFormulas

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Higher-Order QCGD Product-Formula Repairs (`arXiv:2610.21782v1`)

Unconditional product-formula repairs for the higher-order QCGD update of Appendix B.2
(Eqs. (562), (602)--(608)), replacing the asymmetric memory-reflection products with
time-reversible compositions that restore higher-order convergence for arbitrary noncommuting
projectors:

1. **Symmetric Strang splitting (`O(μ^{3/2})`)**: `strangReflectionProd` approximates
   $e^{i\alpha \phi_k}$ to $O(\alpha^3)$, eliminating the $O(\mu)$ commutator error of the raw
   Trotterized formula (`strangHigherOrderQcgdStepUnitary_isBigO`,
   `strangHigherOrderQcgdStepUnitary_qcgdPhi_isBigO`).
2. **Four-stage third-order Strang composition (`O(μ^2)`)**: `thirdOrderReflectionProd` composes
   four symmetric Strang stages with rational weights $(-1, 1/2, 2/3, 5/6)$ satisfying
   $\sum w_m = 1$ and $\sum w_m^3 = 0$, approximating $e^{i\alpha \phi_k}$ to $O(\alpha^4)$ and
   restoring the claimed $O(\mu^2)$ convergence order unconditionally
   (`thirdOrderQcgdStepUnitary_isBigO`, `thirdOrderQcgdStepUnitary_qcgdPhi_isBigO`).

## Main declarations

* `strangReflectionProd_zero_angle`, `strangReflectionProd_neg_mul_self`,
  `strangReflectionProd_sub_exp_isBigO`.
* `strangHigherOrderQcgdStepUnitary_isBigO`, `strangHigherOrderQcgdStepUnitary_qcgdPhi_isBigO`,
  `strangHigherOrderQcgdStepUnitary_zero_step`.
* `thirdOrderReflectionProd_zero_angle`, `thirdOrderReflectionProd_sub_exp_isBigO`.
* `thirdOrderQcgdStepUnitary_isBigO`, `thirdOrderQcgdStepUnitary_qcgdPhi_isBigO`,
  `thirdOrderQcgdStepUnitary_zero_step`.

## Source correspondence

`main.tex` (`arXiv:2610.21782v1`):
* Appendix B.2 (`\label{qcgd hopf}`, Eqs. (562), (602)--(608)): unconditional $O(\mu^{3/2})$
  Strang repair and unconditional $O(\mu^2)$ 4-stage third-order Strang repair; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_21782

open Matrix Complex Filter Asymptotics
open scoped Matrix.Norms.Operator Topology BigOperators

section StrangSplittingRepair

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At zero angle `α = 0`, symmetric Strang splitting `strangReflectionProd` reduces to `1`. -/
@[simp]
theorem strangReflectionProd_zero_angle (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian)
    (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (c : Fin (k + 1) → ℝ) :
    strangReflectionProd ρ₀ hρ k U 0 c = 1 := by
  rw [strangReflectionProd_def]
  have h0 : (fun j : Fin (k + 1) ↦ -((0 / 2 : ℝ) * c j)) =
      fun j ↦ (0 / 2 : ℝ) * c j :=
    funext fun j ↦ by ring
  rw [h0]
  exact reflectionProdAsc_mul_reflectionProdDesc ρ₀ hρ (k + 1) U _

/-- Exact inverse symmetry `strangReflectionProd ... (-α) * strangReflectionProd ... α = 1`. -/
theorem strangReflectionProd_neg_mul_self (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian)
    (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (α : ℝ) (c : Fin (k + 1) → ℝ) :
    strangReflectionProd ρ₀ hρ k U (-α) c * strangReflectionProd ρ₀ hρ k U α c = 1 := by
  rw [strangReflectionProd_def, strangReflectionProd_def]
  have h1 : (fun j : Fin (k + 1) ↦ -((-α / 2) * c j)) = fun j ↦ (α / 2) * c j := by
    funext j; ring
  have h2 : (fun j : Fin (k + 1) ↦ (-α / 2) * c j) = fun j ↦ -((α / 2) * c j) := by
    funext j; ring
  rw [h1, h2]
  calc (reflectionProdAsc ρ₀ hρ (k + 1) U (fun j ↦ (α / 2) * c j) *
          reflectionProdDesc ρ₀ hρ (k + 1) U (fun j ↦ -((α / 2) * c j))) *
        (reflectionProdAsc ρ₀ hρ (k + 1) U (fun j ↦ -((α / 2) * c j)) *
          reflectionProdDesc ρ₀ hρ (k + 1) U (fun j ↦ (α / 2) * c j))
      = reflectionProdAsc ρ₀ hρ (k + 1) U (fun j ↦ (α / 2) * c j) *
          (reflectionProdDesc ρ₀ hρ (k + 1) U (fun j ↦ -((α / 2) * c j)) *
            reflectionProdAsc ρ₀ hρ (k + 1) U (fun j ↦ -((α / 2) * c j))) *
          reflectionProdDesc ρ₀ hρ (k + 1) U (fun j ↦ (α / 2) * c j) := by group
    _ = 1 := by
        rw [reflectionProdDesc_mul_reflectionProdAsc, mul_one,
          reflectionProdAsc_mul_reflectionProdDesc]

private lemma strangReflectionProd_taylor3 (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian)
    (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (c : Fin (k + 1) → ℝ) :
    let S := I • ∑ j : Fin (k + 1), (c j : ℂ) • preparedDensity (U j) ρ₀
    let L := ascGenList ρ₀ (k + 1) U (fun j ↦ -(2⁻¹ * c j)) ++
      descGenList ρ₀ (k + 1) U (fun j ↦ 2⁻¹ * c j)
    (fun α : ℝ ↦ (strangReflectionProd ρ₀ hρ k U α c : Matrix ι ι ℂ) -
      (1 + (α : ℂ) • S + ((α ^ 2 : ℝ) : ℂ) • ((2⁻¹ : ℂ) • (S * S)) +
        ((α ^ 3 : ℝ) : ℂ) • listCubicCoeff L)) =O[𝓝 0] (fun α ↦ α ^ 4) := by
  intro S L
  have hprod : ∀ α : ℝ,
      ((L.map (fun M ↦ NormedSpace.exp ((α : ℂ) • M))).prod) =
        (strangReflectionProd ρ₀ hρ k U α c : Matrix ι ι ℂ) := fun α ↦ by
    simp only [L, List.map_append, List.prod_append, ascGenList_prod ρ₀ hρ,
      descGenList_prod ρ₀ hρ, strangReflectionProd_def, Matrix.UnitaryGroup.mul_val]
    congr 2 <;> congr 1 <;> funext j <;> ring
  have hsum : L.sum = S := by
    simp only [L, List.sum_append, ascGenList_sum, descGenList_sum]
    have hneg :
        -(I • ∑ j : Fin (k + 1), ((-(2⁻¹ * c j) : ℝ) : ℂ) • preparedDensity (U j) ρ₀) =
          (2⁻¹ : ℂ) • S := by
      simp only [S, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_ofNat, neg_smul, Finset.sum_neg_distrib, smul_neg, neg_neg,
        ← smul_smul, ← Finset.smul_sum]
      rw [smul_comm I (2⁻¹ : ℂ)]
    have hpos :
        I • ∑ j : Fin (k + 1), ((2⁻¹ * c j : ℝ) : ℂ) • preparedDensity (U j) ρ₀ =
          (2⁻¹ : ℂ) • S := by
      simp only [S, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat,
        ← smul_smul, ← Finset.smul_sum]
      rw [smul_comm I (2⁻¹ : ℂ)]
    rw [hneg, hpos, ← add_smul]; norm_num
  have hpos4 : (fun α : ℝ ↦ (strangReflectionProd ρ₀ hρ k U α c : Matrix ι ι ℂ) -
      (1 + (α : ℂ) • S + ((α ^ 2 : ℝ) : ℂ) • listQuadCoeff L +
        ((α ^ 3 : ℝ) : ℂ) • listCubicCoeff L)) =O[𝓝 0] (fun α ↦ α ^ 4) := by
    refine (exp_listProd_sub_poly3_isBigO L).congr_left fun α ↦ ?_
    rw [hprod α, hsum]
  have hneg4 : (fun α : ℝ ↦ (strangReflectionProd ρ₀ hρ k U (-α) c : Matrix ι ι ℂ) -
      (1 + (α : ℂ) • (-S) + ((α ^ 2 : ℝ) : ℂ) • listQuadCoeff L +
        ((α ^ 3 : ℝ) : ℂ) • (-listCubicCoeff L))) =O[𝓝 0] (fun α ↦ α ^ 4) := by
    have ht : Tendsto (fun α : ℝ ↦ -α) (𝓝 0) (𝓝 0) := by
      simpa using continuous_neg.tendsto (0 : ℝ)
    refine (hpos4.comp_tendsto ht).congr' ?_ ?_
    · filter_upwards with α
      dsimp only [Function.comp_def]
      rw [Complex.ofReal_neg, neg_sq, show (-α) ^ 3 = -(α ^ 3) by ring, Complex.ofReal_neg]
      simp only [neg_smul, smul_neg]
    · filter_upwards with α
      dsimp only [Function.comp_def]
      rw [show (-α) ^ 4 = α ^ 4 by ring]
  have hmul4 := taylor3_mul le_rfl hneg4 hpos4
  have h2_coeff : listQuadCoeff L = (2⁻¹ : ℂ) • (S * S) := by
    have hsq_O3 : (fun α : ℝ ↦
        ((α ^ 2 : ℝ) : ℂ) • ((2 : ℂ) • listQuadCoeff L - S * S)) =O[𝓝 0]
          (fun α ↦ α ^ 3) := by
      have h4to3 := hmul4.trans (isBigO_pow_nhds_zero (n := 3) (m := 4) (by omega))
      have hc3 : (fun α : ℝ ↦ ((α ^ 3 : ℝ) : ℂ) •
          (1 * listCubicCoeff L + (-S) * listQuadCoeff L + listQuadCoeff L * S +
            (-listCubicCoeff L) * 1)) =O[𝓝 0] (fun α ↦ α ^ 3) :=
        smul_pow_isBigO_pow (le_refl 3) _
      refine (h4to3.add hc3).neg_left.congr_left fun α ↦ ?_
      have h1_eq : (strangReflectionProd ρ₀ hρ k U (-α) c : Matrix ι ι ℂ) *
          (strangReflectionProd ρ₀ hρ k U α c : Matrix ι ι ℂ) = 1 := by
        rw [← Matrix.UnitaryGroup.mul_val, strangReflectionProd_neg_mul_self]; rfl
      rw [h1_eq]
      simp only [one_mul, mul_one, Matrix.neg_mul]
      module
    have hsq_o2 : (fun α : ℝ ↦
        ((α ^ 2 : ℝ) : ℂ) • ((2 : ℂ) • listQuadCoeff L - S * S)) =o[𝓝[>] 0]
          (fun α ↦ α ^ 2) :=
      (hsq_O3.mono nhdsWithin_le_nhds).trans_isLittleO
        (by simpa using (isLittleO_rpow_nhdsWithin_Ioi (a := (2 : ℝ)) (b := (3 : ℝ))
          (by norm_num)))
    have htwo : (2 : ℂ) • listQuadCoeff L = S * S :=
      sub_eq_zero.mp (eq_zero_of_smul_pow_isLittleO_nhdsWithin hsq_o2)
    calc listQuadCoeff L = (2⁻¹ : ℂ) • ((2 : ℂ) • listQuadCoeff L) := by
          rw [smul_smul]; norm_num
      _ = (2⁻¹ : ℂ) • (S * S) := by rw [htwo]
  simpa [h2_coeff] using hpos4

/-- Symmetric Strang splitting `strangReflectionProd` approximates $e^{i\alpha\phi_k}$ to
$O(\alpha^3)$ at $\alpha = 0$. -/
theorem strangReflectionProd_sub_exp_isBigO (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian)
    (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (c : Fin (k + 1) → ℝ) :
    let S := I • ∑ j : Fin (k + 1), (c j : ℂ) • preparedDensity (U j) ρ₀
    (fun α : ℝ ↦ (strangReflectionProd ρ₀ hρ k U α c : Matrix ι ι ℂ) -
      NormedSpace.exp ((α : ℂ) • S)) =O[𝓝 0] (fun α ↦ α ^ 3) := by
  intro S
  have h3 := (strangReflectionProd_taylor3 ρ₀ hρ k U c).trans
    (isBigO_pow_nhds_zero (n := 3) (m := 4) (by omega))
  have hc3 : (fun α : ℝ ↦ ((α ^ 3 : ℝ) : ℂ) •
      listCubicCoeff (ascGenList ρ₀ (k + 1) U (fun j ↦ -(2⁻¹ * c j)) ++
        descGenList ρ₀ (k + 1) U (fun j ↦ 2⁻¹ * c j))) =O[𝓝 0] (fun α ↦ α ^ 3) :=
    smul_pow_isBigO_pow (le_refl 3) _
  have hpoly : (fun α : ℝ ↦ (strangReflectionProd ρ₀ hρ k U α c : Matrix ι ι ℂ) -
      (1 + (α : ℂ) • S + ((α ^ 2 / 2 : ℝ) : ℂ) • S ^ 2)) =O[𝓝 0] (fun α ↦ α ^ 3) := by
    refine (h3.add hc3).congr_left fun α ↦ ?_
    have hp2 : S ^ 2 = S * S := pow_two S
    have h2 : ((α ^ 2 / 2 : ℝ) : ℂ) • (S * S) =
        ((α ^ 2 : ℝ) : ℂ) • ((2⁻¹ : ℂ) • (S * S)) := by
      rw [smul_smul]; congr 1; push_cast; ring
    rw [hp2, h2]; abel
  simpa using hpoly.sub (exp_smul_sub_taylor_three_isBigO S)

private lemma goldenRatio_sixFactor_diff_isBigO {n : ℕ} (H Φ : Matrix ι ι ℂ)
    (R : ℝ → Matrix ι ι ℂ)
    (hR : (fun α : ℝ ↦ R α - NormedSpace.exp ((α : ℂ) • (I • Φ))) =O[𝓝 0] (fun α ↦ α ^ n)) :
    let φ := goldenRatio
    (fun μ : ℝ ↦
      NormedSpace.exp (((φ * Real.sqrt μ : ℝ) : ℂ) • (I • H)) * R (φ * Real.sqrt μ) *
        NormedSpace.exp (((-Real.sqrt μ : ℝ) : ℂ) • (I • H)) * R (-(1 + φ) * Real.sqrt μ) *
        NormedSpace.exp ((((1 - φ) * Real.sqrt μ : ℝ) : ℂ) • (I • H)) * R (Real.sqrt μ) -
      higherOrderCommutator μ H Φ) =O[𝓝[>] 0] (fun μ ↦ Real.sqrt μ ^ n) := by
  intro φ
  let Y := I • Φ
  let P (w s : ℝ) : Matrix ι ι ℂ := NormedSpace.exp (((w * s : ℝ) : ℂ) • (I • H))
  let Q (w s : ℝ) : Matrix ι ι ℂ := NormedSpace.exp (((w * s : ℝ) : ℂ) • Y)
  have hP (w : ℝ) : P w =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
    (exp_smul_isBigO_one ((w : ℂ) • (I • H))).congr_left fun s ↦ by
      dsimp only [P]; rw [smul_smul, Complex.ofReal_mul, mul_comm]
  have hQ (w : ℝ) : Q w =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
    (exp_smul_isBigO_one ((w : ℂ) • Y)).congr_left fun s ↦ by
      dsimp only [Q]; rw [smul_smul, Complex.ofReal_mul, mul_comm]
  have hmul1 {f g : ℝ → Matrix ι ι ℂ} (hf : f =O[𝓝 0] (fun _ ↦ (1 : ℝ)))
      (hg : g =O[𝓝 0] (fun _ ↦ (1 : ℝ))) :
      (fun s ↦ f s * g s) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
    simpa using hf.mul hg
  have hdiff (w : ℝ) : (fun s : ℝ ↦ R (w * s) - Q w s) =O[𝓝 0] (fun s ↦ s ^ n) := by
    have ht : Tendsto (fun s : ℝ ↦ w * s) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul w).tendsto (0 : ℝ)
    exact (hR.comp_tendsto ht).trans
      (IsBigO.of_bound (|w| ^ n) (Eventually.of_forall fun s ↦ by simp [mul_pow]))
  have hp_triv (f : ℝ → Matrix ι ι ℂ) : (fun s : ℝ ↦ f s - f s) =O[𝓝 0] (fun s ↦ s ^ n) := by
    simpa using (isBigO_zero (fun s : ℝ ↦ s ^ n) (𝓝 0) :
      (fun _ : ℝ ↦ (0 : Matrix ι ι ℂ)) =O[𝓝 0] _)
  have hsn : (fun s : ℝ ↦ s ^ n) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
    isBigO_pow_nhds_zero (Nat.zero_le n)
  have h12 := isBigO_mul_of_sub_nhds (hp_triv (P φ)) (hdiff φ) (hP φ) (hQ φ) hsn
  have h123 := isBigO_mul_of_sub_nhds h12 (hp_triv (P (-1)))
    (hmul1 (hP φ) (hQ φ)) (hP (-1)) hsn
  have h1234 := isBigO_mul_of_sub_nhds h123 (hdiff (-(1 + φ)))
    (hmul1 (hmul1 (hP φ) (hQ φ)) (hP (-1))) (hQ (-(1 + φ))) hsn
  have h12345 := isBigO_mul_of_sub_nhds h1234 (hp_triv (P (1 - φ)))
    (hmul1 (hmul1 (hmul1 (hP φ) (hQ φ)) (hP (-1))) (hQ (-(1 + φ)))) (hP (1 - φ)) hsn
  have h_all := isBigO_mul_of_sub_nhds h12345 (hdiff 1)
    (hmul1 (hmul1 (hmul1 (hmul1 (hP φ) (hQ φ)) (hP (-1))) (hQ (-(1 + φ)))) (hP (1 - φ)))
    (hQ 1) hsn
  refine (h_all.comp_tendsto (tendsto_const_mul_sqrt_nhdsWithin 1)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with μ _
    dsimp only [Function.comp_def, P, Q, Y, φ]
    rw [one_mul, higherOrderCommutator_def]
    simp only [one_mul, neg_one_mul, smul_smul, Complex.ofReal_mul]
  · filter_upwards [self_mem_nhdsWithin] with μ _
    simp [one_mul]

/-- Unconditional $O(\mu^{3/2})$ repair of higher-order QCGD using symmetric Strang splitting
for the reflection sum (`strangHigherOrderQcgdStepUnitary`). -/
theorem strangHigherOrderQcgdStepUnitary_isBigO (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (c : Fin (k + 1) → ℝ) :
    let Φ := ∑ j : Fin (k + 1), (c j : ℂ) • preparedDensity (U j) ρ₀
    (fun μ : ℝ ↦ (strangHigherOrderQcgdStepUnitary H ρ₀ hH hρ k U μ c : Matrix ι ι ℂ) -
      NormedSpace.exp ((-μ : ℂ) • commutator H Φ)) =O[𝓝[>] 0] (fun μ ↦ μ ^ (3 / 2 : ℝ)) := by
  intro Φ
  have hdiff := goldenRatio_sixFactor_diff_isBigO H Φ
    (fun α ↦ (strangReflectionProd ρ₀ hρ k U α c : Matrix ι ι ℂ))
    (strangReflectionProd_sub_exp_isBigO ρ₀ hρ k U c)
  have hdiff' : (fun μ : ℝ ↦
      (strangHigherOrderQcgdStepUnitary H ρ₀ hH hρ k U μ c : Matrix ι ι ℂ) -
        higherOrderCommutator μ H Φ) =O[𝓝[>] 0] (fun μ ↦ μ ^ (3 / 2 : ℝ)) := by
    refine hdiff.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with μ _
      rw [strangHigherOrderQcgdStepUnitary_def]
      simp only [Matrix.UnitaryGroup.mul_val, coe_expHermitian, smul_smul, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one, mul_comm _ Complex.I]
    · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      exact rpow_three_halves_of_nonneg hμ.le
  have hoc := (higherOrderCommutator_isBigO H Φ).trans
    ((isBigO_rpow_nhdsWithin_Ioi (a := (3 / 2 : ℝ)) (b := 2) (by norm_num) (by norm_num)).congr_left
      fun _ ↦ by norm_num)
  simpa using hdiff'.add hoc

/-- Specialized `qcgdPhi` corollary of `strangHigherOrderQcgdStepUnitary_isBigO`. -/
theorem strangHigherOrderQcgdStepUnitary_qcgdPhi_isBigO (H ρ₀ : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian) (k : ℕ)
    (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) :
    (fun μ : ℝ ↦
      (strangHigherOrderQcgdStepUnitary H ρ₀ hH hρ k (fun j ↦ U j.1) μ
          (fun j ↦ qcgdCoeff γ k j.1) : Matrix ι ι ℂ) -
        NormedSpace.exp ((-μ : ℂ) • commutator H (qcgdPhi ρ₀ U γ k))) =O[𝓝[>] 0]
      (fun μ ↦ μ ^ (3 / 2 : ℝ)) := by
  rw [qcgdPhi_eq_univ]
  exact strangHigherOrderQcgdStepUnitary_isBigO H ρ₀ hH hρ k (fun j ↦ U j.1)
    (fun j ↦ qcgdCoeff γ k j.1)

/-- At zero step size `μ = 0`, `strangHigherOrderQcgdStepUnitary` equals the identity `1`. -/
@[simp]
theorem strangHigherOrderQcgdStepUnitary_zero_step (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (c : Fin (k + 1) → ℝ) :
    strangHigherOrderQcgdStepUnitary H ρ₀ hH hρ k U 0 c = 1 := by
  simp [strangHigherOrderQcgdStepUnitary_def]

end StrangSplittingRepair

section ThirdOrderCompositionRepair

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At zero angle `α = 0`, `thirdOrderReflectionProd` equals the identity `1`. -/
@[simp]
theorem thirdOrderReflectionProd_zero_angle (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian)
    (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (c : Fin (k + 1) → ℝ) :
    thirdOrderReflectionProd ρ₀ hρ k U 0 c = 1 := by
  simp [thirdOrderReflectionProd_def]

private noncomputable def strangPoly (S T₃ : Matrix ι ι ℂ) (a b c d : ℂ) (α : ℝ) :
    Matrix ι ι ℂ :=
  1 + (α : ℂ) • (a • S) + ((α ^ 2 : ℝ) : ℂ) • (b • (S * S)) +
    ((α ^ 3 : ℝ) : ℂ) • (c • (S * S * S) + d • T₃)

private lemma taylor3_mul_strang {S T₃ : Matrix ι ι ℂ} {f g : ℝ → Matrix ι ι ℂ}
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ}
    (hf : (fun α ↦ f α - strangPoly S T₃ a₁ b₁ c₁ d₁ α) =O[𝓝 0] (fun α ↦ α ^ 4))
    (hg : (fun α ↦ g α - strangPoly S T₃ a₂ b₂ c₂ d₂ α) =O[𝓝 0] (fun α ↦ α ^ 4)) :
    (fun α ↦ f α * g α - strangPoly S T₃ (a₁ + a₂) (b₁ + a₁ * a₂ + b₂)
      (c₁ + a₁ * b₂ + b₁ * a₂ + c₂) (d₁ + d₂) α) =O[𝓝 0] (fun α ↦ α ^ 4) := by
  have h1 : (1 : Matrix ι ι ℂ) * (a₂ • S) + (a₁ • S) * 1 = (a₁ + a₂) • S := by
    simp only [one_mul, mul_one, add_smul]; module
  have h2 : (1 : Matrix ι ι ℂ) * (b₂ • (S * S)) + (a₁ • S) * (a₂ • S) +
      (b₁ • (S * S)) * 1 = (b₁ + a₁ * a₂ + b₂) • (S * S) := by
    simp only [one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_smul]
    module
  have h3 : (1 : Matrix ι ι ℂ) * (c₂ • (S * S * S) + d₂ • T₃) +
      (a₁ • S) * (b₂ • (S * S)) + (b₁ • (S * S)) * (a₂ • S) +
      (c₁ • (S * S * S) + d₁ • T₃) * 1 =
      (c₁ + a₁ * b₂ + b₁ * a₂ + c₂) • (S * S * S) + (d₁ + d₂) • T₃ := by
    simp only [one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc,
      add_smul]
    module
  refine (taylor3_mul le_rfl hf hg).congr_left fun α ↦ ?_
  dsimp only [strangPoly]
  rw [one_mul, h1, h2, h3]

/-- Four-stage rational third-order Strang composition `thirdOrderReflectionProd` approximates
$e^{i\alpha\phi_k}$ to $O(\alpha^4)$ at $\alpha = 0$. -/
theorem thirdOrderReflectionProd_sub_exp_isBigO (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian)
    (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (c : Fin (k + 1) → ℝ) :
    let S := I • ∑ j : Fin (k + 1), (c j : ℂ) • preparedDensity (U j) ρ₀
    (fun α : ℝ ↦ (thirdOrderReflectionProd ρ₀ hρ k U α c : Matrix ι ι ℂ) -
      NormedSpace.exp ((α : ℂ) • S)) =O[𝓝 0] (fun α ↦ α ^ 4) := by
  intro S
  let L := ascGenList ρ₀ (k + 1) U (fun j ↦ -(2⁻¹ * c j)) ++
    descGenList ρ₀ (k + 1) U (fun j ↦ 2⁻¹ * c j)
  let T₃ := listCubicCoeff L
  have hT := strangReflectionProd_taylor3 ρ₀ hρ k U c
  have hw (w : ℝ) : (fun α : ℝ ↦
      (strangReflectionProd ρ₀ hρ k U (w * α) c : Matrix ι ι ℂ) -
        strangPoly S T₃ (w : ℂ) ((w : ℂ) ^ 2 / 2) 0 ((w : ℂ) ^ 3) α) =O[𝓝 0]
      (fun α ↦ α ^ 4) := by
    have ht : Tendsto (fun α : ℝ ↦ w * α) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul w).tendsto (0 : ℝ)
    have hpow : (fun α : ℝ ↦ (w * α) ^ 4) =O[𝓝 0] (fun α ↦ α ^ 4) :=
      IsBigO.of_bound (|w| ^ 4) (Eventually.of_forall fun α : ℝ ↦ by
        rw [norm_pow, norm_mul, mul_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs])
    have hc := (hT.comp_tendsto ht).trans hpow
    refine hc.congr_left fun α ↦ ?_
    dsimp only [Function.comp_def, strangPoly, S, T₃, L]
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, smul_smul, zero_smul, zero_add]
    congr 1
    · congr 1
      · congr 1; ring
      · congr 1; ring
    · congr 1; ring
  have hm1234 := taylor3_mul_strang
    (taylor3_mul_strang (taylor3_mul_strang (hw (-1)) (hw (1 / 2))) (hw (2 / 3))) (hw (5 / 6))
  have hpoly : (fun α : ℝ ↦ (thirdOrderReflectionProd ρ₀ hρ k U α c : Matrix ι ι ℂ) -
      (1 + (α : ℂ) • S + ((α ^ 2 / 2 : ℝ) : ℂ) • S ^ 2 +
        ((α ^ 3 / 6 : ℝ) : ℂ) • S ^ 3)) =O[𝓝 0] (fun α ↦ α ^ 4) := by
    refine hm1234.congr_left fun α ↦ ?_
    have hprod : (strangReflectionProd ρ₀ hρ k U ((-1 : ℝ) * α) c : Matrix ι ι ℂ) *
        (strangReflectionProd ρ₀ hρ k U ((1 / 2 : ℝ) * α) c : Matrix ι ι ℂ) *
        (strangReflectionProd ρ₀ hρ k U ((2 / 3 : ℝ) * α) c : Matrix ι ι ℂ) *
        (strangReflectionProd ρ₀ hρ k U ((5 / 6 : ℝ) * α) c : Matrix ι ι ℂ) =
        (thirdOrderReflectionProd ρ₀ hρ k U α c : Matrix ι ι ℂ) := by
      rw [thirdOrderReflectionProd_def]; simp only [Matrix.UnitaryGroup.mul_val]
    have ha : ((-1 : ℂ) + (1 / 2 : ℂ) + (2 / 3 : ℂ) + (5 / 6 : ℂ)) = 1 := by norm_num
    have hb : ((-1 : ℂ) ^ 2 / 2 + (-1 : ℂ) * (1 / 2 : ℂ) + (1 / 2 : ℂ) ^ 2 / 2 +
        ((-1 : ℂ) + (1 / 2 : ℂ)) * (2 / 3 : ℂ) + (2 / 3 : ℂ) ^ 2 / 2 +
        ((-1 : ℂ) + (1 / 2 : ℂ) + (2 / 3 : ℂ)) * (5 / 6 : ℂ) +
        (5 / 6 : ℂ) ^ 2 / 2) = 2⁻¹ := by
      norm_num
    have hc : (0 + (-1 : ℂ) * ((1 / 2 : ℂ) ^ 2 / 2) + ((-1 : ℂ) ^ 2 / 2) * (1 / 2 : ℂ) + 0 +
        ((-1 : ℂ) + (1 / 2 : ℂ)) * ((2 / 3 : ℂ) ^ 2 / 2) +
        ((-1 : ℂ) ^ 2 / 2 + (-1 : ℂ) * (1 / 2 : ℂ) + (1 / 2 : ℂ) ^ 2 / 2) * (2 / 3 : ℂ) +
        0 + ((-1 : ℂ) + (1 / 2 : ℂ) + (2 / 3 : ℂ)) * ((5 / 6 : ℂ) ^ 2 / 2) +
        ((-1 : ℂ) ^ 2 / 2 + (-1 : ℂ) * (1 / 2 : ℂ) + (1 / 2 : ℂ) ^ 2 / 2 +
          ((-1 : ℂ) + (1 / 2 : ℂ)) * (2 / 3 : ℂ) + (2 / 3 : ℂ) ^ 2 / 2) *
          (5 / 6 : ℂ) + 0) = 6⁻¹ := by
      norm_num
    have hd : ((-1 : ℂ) ^ 3 + (1 / 2 : ℂ) ^ 3 + (2 / 3 : ℂ) ^ 3 + (5 / 6 : ℂ) ^ 3) = 0 := by
      norm_num
    rw [hprod]
    congr 1
    dsimp only [strangPoly]
    push_cast
    rw [ha, hb, hc, hd]
    have hp2 : S ^ 2 = S * S := pow_two S
    have hp3 : S ^ 3 = S * S * S := by rw [pow_succ, pow_two]
    simp only [one_smul, zero_smul, add_zero, hp2, hp3, smul_smul, div_eq_mul_inv]
  simpa using hpoly.sub (exp_smul_sub_taylor_four_isBigO S)

/-- Unconditional $O(\mu^2)$ repair of Appendix B.2 Eq. (562)/(602)--(608) using the
4-stage third-order Strang reflection composition (`thirdOrderQcgdStepUnitary`). -/
theorem thirdOrderQcgdStepUnitary_isBigO (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (c : Fin (k + 1) → ℝ) :
    let Φ := ∑ j : Fin (k + 1), (c j : ℂ) • preparedDensity (U j) ρ₀
    (fun μ : ℝ ↦ (thirdOrderQcgdStepUnitary H ρ₀ hH hρ k U μ c : Matrix ι ι ℂ) -
      NormedSpace.exp ((-μ : ℂ) • commutator H Φ)) =O[𝓝[>] 0] (fun μ ↦ μ ^ 2) := by
  intro Φ
  have hdiff := goldenRatio_sixFactor_diff_isBigO H Φ
    (fun α ↦ (thirdOrderReflectionProd ρ₀ hρ k U α c : Matrix ι ι ℂ))
    (thirdOrderReflectionProd_sub_exp_isBigO ρ₀ hρ k U c)
  have hdiff' : (fun μ : ℝ ↦
      (thirdOrderQcgdStepUnitary H ρ₀ hH hρ k U μ c : Matrix ι ι ℂ) -
        higherOrderCommutator μ H Φ) =O[𝓝[>] 0] (fun μ ↦ μ ^ 2) := by
    refine hdiff.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with μ _
      rw [thirdOrderQcgdStepUnitary_def]
      simp only [Matrix.UnitaryGroup.mul_val, coe_expHermitian, smul_smul, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one, mul_comm _ Complex.I]
    · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      exact rpow_four_halves_of_nonneg hμ.le
  simpa using hdiff'.add (higherOrderCommutator_isBigO H Φ)

/-- Specialized `qcgdPhi` corollary of `thirdOrderQcgdStepUnitary_isBigO`. -/
theorem thirdOrderQcgdStepUnitary_qcgdPhi_isBigO (H ρ₀ : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian) (k : ℕ)
    (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) :
    (fun μ : ℝ ↦
      (thirdOrderQcgdStepUnitary H ρ₀ hH hρ k (fun j ↦ U j.1) μ
          (fun j ↦ qcgdCoeff γ k j.1) : Matrix ι ι ℂ) -
        NormedSpace.exp ((-μ : ℂ) • commutator H (qcgdPhi ρ₀ U γ k))) =O[𝓝[>] 0]
      (fun μ ↦ μ ^ 2) := by
  rw [qcgdPhi_eq_univ]
  exact thirdOrderQcgdStepUnitary_isBigO H ρ₀ hH hρ k (fun j ↦ U j.1)
    (fun j ↦ qcgdCoeff γ k j.1)

/-- At zero step size `μ = 0`, `thirdOrderQcgdStepUnitary` equals the identity `1`. -/
@[simp]
theorem thirdOrderQcgdStepUnitary_zero_step (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (c : Fin (k + 1) → ℝ) :
    thirdOrderQcgdStepUnitary H ρ₀ hH hρ k U 0 c = 1 := by
  simp [thirdOrderQcgdStepUnitary_def]

end ThirdOrderCompositionRepair

end Papers.arxiv_2610_21782
