module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Vallarino,
   "Identification and Inference in Nonlinear Dynamic Network Models",
   arXiv:2604.04961 (v1), https://arxiv.org/abs/2604.04961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2604_04961.Testing

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Nonlinear Network Dynamics: Joint Intended-Domain Non-Vacuity Witness

This module constructs an explicit, non-degenerate two-unit nonlinear dynamic network model
satisfying all standing and theorem-level assumptions across Sections 2--7 of Diego Vallarino,
*"Identification and Inference in Nonlinear Dynamic Network Models"* (`arXiv:2604.04961v1`,
`main.tex`), establishing joint consistency and non-vacuity of the
formalized definitions and theorems on genuine canonical carriers.

## Main declarations

- `Papers.«arxiv-2604.04961».intended_domain_nonvacuity_witness`: concrete `Fin 2` nonlinear
  network system with `f(x, θ) = arctan(x)` and non-exchangeable symmetric interaction matrix
  `A₀ = ![![1/4, 1/8], ![1/8, 0]]` simultaneously witnessing contraction fixed-point existence,
  Fréchet linearization, Schur stability, unique positive-definite discrete Lyapunov
  solvability, non-exchangeability and distinct eigenvalues, invertible GMM Jacobian and
  positive-definite Gram matrix, row-sum sparsity, and strictly positive Frobenius and spectral
  test statistics.

## Source correspondence

- Sections 2--7 (`\label{eq:2.nonlinear_network}`, `\label{eq:2.operator_B}`,
  `\label{eq:4.lyapunov}`, `\label{eq:4.exchangeable}`, `\label{eq:5.M}`, `\label{eq:5.G}`,
  `\label{eq:6.sparsity}`, `\label{eq:6.stability}`, `\label{eq:7.delta}`, `\label{eq:7.stat}`,
  `\label{eq:7.spec}`): `intended_domain_nonvacuity_witness`.

## Formalization notes

See `README.md#formalization-notes` for source statement discrepancies and repairs.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder NNReal InnerProductSpace Topology

namespace Papers.arxiv_2604_04961

section L2OpBound

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_le_frobenius_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ ≤ (open scoped Matrix.Norms.Frobenius in ‖A‖) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _
    (open scoped Matrix.Norms.Frobenius in norm_nonneg A) fun x ↦
      Matrix.norm_toEuclideanLin_le_frobenius_mul A x

private lemma norm_le_l2_opNorm_fin2 (M : Matrix (Fin 2) (Fin 2) ℂ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ M) :
    ‖μ‖ ≤ ‖M‖ := by
  have h1 : ‖μ‖ ≤ ‖M‖ * ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ := spectrum.norm_le_norm_mul_of_mem hμ
  have h2 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hv : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) v = v := by
      ext i
      simp
    rw [hv, one_mul]
  exact h1.trans (mul_le_of_le_one_right (norm_nonneg M) h2)

private lemma isSchurStable_of_l2_opNorm_lt_one (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : ‖B‖ < 1) :
    B.IsSchurStable := by
  rw [Matrix.isSchurStable_iff]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hpow : Tendsto (fun k : ℕ ↦ ‖B‖ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg B) hB
  refine squeeze_zero_norm (fun k ↦ ?_) hpow
  let ej : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hej_norm : ‖ej‖ = 1 := by
    have hsq : ‖ej‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j]
      · simp [ej]
      · intro c _ hc
        simp [ej, Pi.single_eq_of_ne hc]
      · intro hmem
        exact absurd (Finset.mem_univ j) hmem
    nlinarith [norm_nonneg ej]
  let T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (B ^ k)
  have hval : (B ^ k) i j = (T ej).ofLp i := by
    dsimp only [T]
    rw [Matrix.ofLp_toEuclideanCLM]
    simp only [ej, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp
    · intro c _ hc
      simp [Pi.single_eq_of_ne hc]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  have hentry : |(B ^ k) i j| ≤ ‖T ej‖ := by
    rw [hval, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (T ej) i
  have hop : ‖T ej‖ ≤ ‖B ^ k‖ := by
    have h1 := T.le_opNorm ej
    rw [show ‖T‖ = ‖B ^ k‖ from Matrix.l2_opNorm_toEuclideanCLM (B ^ k),
      hej_norm, mul_one] at h1
    exact h1
  rw [Real.norm_eq_abs]
  exact hentry.trans (hop.trans (norm_pow_le B k))

end L2OpBound

open scoped Matrix.Norms.Frobenius

/-- **Joint intended-domain non-vacuity witness**:
Constructs a concrete two-unit nonlinear dynamic network system (`n = Fin 2`) with smooth globally
`1`-Lipschitz activation `f(x, θ) = arctan(x)`, persistence `δ = 1`, shock covariance `Ω = I₂`,
GMM weighting `W = I₄`, and non-exchangeable symmetric interaction matrix
`A₀ = ![![1/4, 1/8], ![1/8, 0]]`, and proves that it simultaneously satisfies:
1. global contraction and unique steady-state fixed point (`z_star = 0`),
2. Fréchet linearization with invertible `D_f = I₂` and effective operator `B₀ = A₀`,
3. Schur stability (`B₀.IsSchurStable` and `∀ μ ∈ σ(B₀), ‖μ‖ < 1`) and unique positive-definite
   discrete Lyapunov solution `Γ₀` (`Γ₀ = B₀ Γ₀ B₀ᵀ + I₂`),
4. non-exchangeability of both `A₀` and `Γ₀` and distinct eigenvalues of `A₀`,
5. GMM moment satisfaction (`M(A₀) = 0`), invertible Kronecker Jacobian `G = gmmJacobian D_f Γ₀`,
   and positive-definite Gram matrix `Gᵀ W G`,
6. row-sum sparsity (`maxRowSumNorm A₀ ≤ 1`) and spectral stability (`ρ(B₀) < 1`), and
7. strictly positive Frobenius and spectral test statistics under `H₁ : A₀ ≠ 0`. -/
theorem intended_domain_nonvacuity_witness :
    let δ : ℝ := 1
    let f : ℝ → Unit → ℝ := fun x _ ↦ Real.arctan x
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 4, 1 / 8], ![1 / 8, 0]]
    let D_f : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let B₀ := effectiveOperator δ D_f A₀
    A₀ ≠ 0 ∧
      ∃ hA₀_symm : A₀.IsSymm,
      (∀ x y : ℝ, |f x () - f y ()| ≤ (1 : ℝ) * |x - y|) ∧
      ((open scoped Matrix.Norms.L2Operator in |1 - δ| + ‖A₀‖ * 1 < 1)) ∧
      (∃! z_star : Fin 2 → ℝ, nonlinearNetworkStep δ f A₀ () z_star 0 0 = z_star) ∧
      HasFDerivAt (fun z : Fin 2 → ℝ ↦ nonlinearNetworkStep δ f A₀ () z 0 0)
        (Matrix.mulVecLin B₀).toContinuousLinearMap 0 ∧
      IsUnit D_f ∧
      B₀.IsSchurStable ∧
      (∀ μ ∈ spectrum ℂ (B₀.map Complex.ofRealHom), ‖μ‖ < 1) ∧
      ∃ Γ₀ : Matrix (Fin 2) (Fin 2) ℝ,
        Γ₀.PosDef ∧
        IsUnit Γ₀ ∧
        IsDiscreteLyapunovSol B₀ Ω Γ₀ ∧
        (∀ σSq τSq : ℝ, A₀ ≠ exchangeableMatrix (Fin 2) σSq τSq) ∧
        (∀ σSq τSq : ℝ, Γ₀ ≠ exchangeableMatrix (Fin 2) σSq τSq) ∧
        (Matrix.isHermitian_iff_isSymm.mpr hA₀_symm).eigenvalues 0 ≠
          (Matrix.isHermitian_iff_isSymm.mpr hA₀_symm).eigenvalues 1 ∧
        let Γ₁ := B₀ * Γ₀
        popMoment δ D_f Γ₀ Γ₁ A₀ = 0 ∧
          IsUnit (gmmJacobian D_f Γ₀) ∧
          ((gmmJacobian D_f Γ₀)ᵀ * W * gmmJacobian D_f Γ₀).PosDef ∧
          maxRowSumNorm A₀ ≤ 1 ∧
          spectralRadiusReal B₀ < 1 ∧
          deviationMatrix δ Γ₀ Γ₁ ≠ 0 ∧
          0 < frobTestStat (deviationMatrix δ Γ₀ Γ₁) ∧
          0 < specTestStat A₀ := by
  dsimp only
  let δ : ℝ := 1
  let f : ℝ → Unit → ℝ := fun x _ ↦ Real.arctan x
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 4, 1 / 8], ![1 / 8, 0]]
  let D_f : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Ω : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
  let B₀ := effectiveOperator δ D_f A₀
  have hB₀_eq : B₀ = A₀ := by
    dsimp only [B₀]
    rw [effectiveOperator_def]
    simp [δ, D_f]
  have hA₀_ne : A₀ ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 0) 0
    simp [A₀] at h
  have hA₀_symm : A₀.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A₀]
  have hlip_arctan : LipschitzWith 1 Real.arctan := by
    refine lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.deriv_arctan,
      Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg x]) (by positivity)
  have hf_lip : ∀ x y : ℝ, |f x () - f y ()| ≤ (1 : ℝ) * |x - y| := by
    intro x y
    simpa only [f, one_mul, NNReal.coe_one, Real.dist_eq] using hlip_arctan.dist_le_mul x y
  have hA₀_frob_lt : ‖A₀‖ < 1 / 2 := by
    have hsq : ‖A₀‖ ^ 2 = 3 / 32 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two]
      simp [A₀, Fin.sum_univ_two]
      norm_num
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [hsq]
    norm_num
  have hA₀_op_lt : (open scoped Matrix.Norms.L2Operator in ‖A₀‖) < 1 / 2 :=
    (l2_opNorm_le_frobenius_fin2 A₀).trans_lt hA₀_frob_lt
  have hcontr : (open scoped Matrix.Norms.L2Operator in |1 - δ| + ‖A₀‖ * 1 < 1) := by
    simp only [δ, sub_self, abs_zero, zero_add, mul_one]
    exact hA₀_op_lt.trans (by norm_num)
  have hfix : ∃! z_star : Fin 2 → ℝ, nonlinearNetworkStep δ f A₀ () z_star 0 0 = z_star :=
    existsUnique_fixedPoint_nonlinearNetworkStep δ f A₀ () 0 zero_le_one hf_lip hcontr
  have hfderiv : HasFDerivAt (fun z : Fin 2 → ℝ ↦ nonlinearNetworkStep δ f A₀ () z 0 0)
      (Matrix.mulVecLin B₀).toContinuousLinearMap 0 := by
    have h1 : ∀ i : Fin 2,
        HasDerivAt (fun x : ℝ ↦ f x ()) ((fun _ : Fin 2 ↦ (1 : ℝ)) i) ((0 : Fin 2 → ℝ) i) :=
      fun _ ↦ by simpa [f] using Real.hasDerivAt_arctan 0
    have hdiag1 : Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) = D_f := by
      ext i j
      by_cases hij : i = j <;> simp [D_f, hij]
    simpa only [hdiag1, B₀] using
      hasFDerivAt_nonlinearNetworkStep δ f A₀ () 0 0 0 (fun _ ↦ 1) h1
  have hB₀_schur : B₀.IsSchurStable := by
    rw [hB₀_eq]
    exact isSchurStable_of_l2_opNorm_lt_one A₀ (hA₀_op_lt.trans (by norm_num))
  have hspec_A₀_le : spectralRadiusReal A₀ ≤ ‖A₀‖ := by
    simpa only [specTestStat_def] using specTestStat_le_frobenius_norm A₀
  have hSchur_spec : ∀ μ ∈ spectrum ℂ (B₀.map Complex.ofRealHom), ‖μ‖ < 1 := by
    intro μ hμ
    rw [hB₀_eq] at hμ
    have hle : ‖μ‖ ≤ spectralRadiusReal A₀ := by
      rw [spectralRadiusReal_def]
      refine le_csSup ?_ ⟨μ, hμ, rfl⟩
      refine ⟨(open scoped Matrix.Norms.L2Operator in ‖A₀.map Complex.ofRealHom‖), ?_⟩
      rintro _ ⟨ν, hν, rfl⟩
      exact norm_le_l2_opNorm_fin2 (A₀.map Complex.ofRealHom) hν
    linarith
  obtain ⟨Γ₀, ⟨hΓ₀_sol, hΓ₀_pos⟩, _⟩ :=
    existsUnique_posDef_discreteLyapunovSol hB₀_schur Matrix.PosDef.one
  have hΓ₀_unit : IsUnit Γ₀ := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact hΓ₀_pos.det_pos.ne'
  have hA₀_not_exch : ∀ σSq τSq : ℝ, A₀ ≠ exchangeableMatrix (Fin 2) σSq τSq := by
    intro σSq τSq heq
    have h0 := congrFun (congrFun heq 0) 0
    have h1 := congrFun (congrFun heq 1) 1
    simp [A₀, exchangeableMatrix_apply] at h0 h1
    linarith
  have hΓ₀_not_exch : ∀ σSq τSq : ℝ, Γ₀ ≠ exchangeableMatrix (Fin 2) σSq τSq := by
    intro σSq τSq heq
    have hlyap : Γ₀ = A₀ * Γ₀ * A₀ᵀ + 1 := by
      simpa only [isDiscreteLyapunovSol_def, hB₀_eq, Ω] using hΓ₀_sol
    rw [heq] at hlyap
    have e00 := congrFun (congrFun hlyap 0) 0
    have e01 := congrFun (congrFun hlyap 0) 1
    have e11 := congrFun (congrFun hlyap 1) 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
      exchangeableMatrix_apply, A₀, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e00 e01 e11
    linarith
  have hA₀_distinct_eig :
      (Matrix.isHermitian_iff_isSymm.mpr hA₀_symm).eigenvalues 0 ≠
        (Matrix.isHermitian_iff_isSymm.mpr hA₀_symm).eigenvalues 1 := by
    intro heq
    let hH₀ := Matrix.isHermitian_iff_isSymm.mpr hA₀_symm
    have hall : ∀ i : Fin 2, hH₀.eigenvalues i = hH₀.eigenvalues 0 := by
      intro i
      fin_cases i
      · rfl
      · exact heq.symm
    let U : Matrix (Fin 2) (Fin 2) ℝ := hH₀.eigenvectorUnitary.1
    have hUU : U * Uᵀ = 1 := by
      have h := Unitary.mul_star_self_of_mem hH₀.eigenvectorUnitary.2
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have hspec : A₀ = U * Matrix.diagonal hH₀.eigenvalues * Uᵀ := by
      have h := hH₀.spectral_theorem
      rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have hdiag_smul : Matrix.diagonal hH₀.eigenvalues =
        hH₀.eigenvalues 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hall i]
      · simp [hij]
    have hA₀_scalar : A₀ = hH₀.eigenvalues 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      calc A₀ = U * Matrix.diagonal hH₀.eigenvalues * Uᵀ := hspec
        _ = U * (hH₀.eigenvalues 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Uᵀ := by rw [hdiag_smul]
        _ = hH₀.eigenvalues 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
    have h01 := congrFun (congrFun hA₀_scalar 0) 1
    simp [A₀] at h01
  have hM : popMoment δ D_f Γ₀ (B₀ * Γ₀) A₀ = 0 := by
    rw [popMoment_def, sub_self]
  have hG_unit : IsUnit (gmmJacobian D_f Γ₀) := isUnit_gmmJacobian isUnit_one hΓ₀_unit
  have hGram_pos : ((gmmJacobian D_f Γ₀)ᵀ * W * gmmJacobian D_f Γ₀).PosDef :=
    posDef_gmmGram hG_unit Matrix.PosDef.one
  have hrow_sparse : maxRowSumNorm A₀ ≤ 1 := by
    rw [maxRowSumNorm_le_iff]
    intro i
    fin_cases i <;> simp [A₀, Fin.sum_univ_two] <;> norm_num
  have hspec_rad_lt : spectralRadiusReal B₀ < 1 := by
    rw [hB₀_eq]
    linarith
  have hΔ_ne : deviationMatrix δ Γ₀ (B₀ * Γ₀) ≠ 0 := by
    intro h0
    exact hA₀_ne ((deviationMatrix_eq_zero_iff δ isUnit_one hΓ₀_unit (B₀ * Γ₀) A₀ hM).mp h0)
  have hfrob_pos : 0 < frobTestStat (deviationMatrix δ Γ₀ (B₀ * Γ₀)) := by
    rw [frobTestStat_def]
    exact sq_pos_of_pos (norm_pos_iff.mpr hΔ_ne)
  have hspec_pos : 0 < specTestStat A₀ := by
    let μ : ℝ := (1 + √2) / 8
    have hμ_mem : (μ : ℂ) ∈ spectrum ℂ (A₀.map Complex.ofRealHom) := by
      rw [spectrum.mem_iff]
      intro hu
      have hdet_unit : IsUnit ((algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) -
          A₀.map Complex.ofRealHom).det) :=
        (Matrix.isUnit_iff_isUnit_det _).mp hu
      have hdet_zero : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) -
          A₀.map Complex.ofRealHom).det = 0 := by
        rw [Matrix.det_fin_two, Algebra.algebraMap_eq_smul_one]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero,
          Matrix.map_apply, A₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.ofRealHom_eq_coe, μ, Complex.ofReal_div, Complex.ofReal_add,
          Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_ofNat]
        have hsqrt : (√2 : ℂ) ^ 2 = 2 := by
          exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        linear_combination ((1 : ℂ) / 64) * hsqrt
      exact hdet_unit.ne_zero hdet_zero
    have hle : ‖(μ : ℂ)‖ ≤ spectralRadiusReal A₀ := by
      rw [spectralRadiusReal_def]
      refine le_csSup ?_ ⟨(μ : ℂ), hμ_mem, rfl⟩
      refine ⟨(open scoped Matrix.Norms.L2Operator in ‖A₀.map Complex.ofRealHom‖), ?_⟩
      rintro _ ⟨ν, hν, rfl⟩
      exact norm_le_l2_opNorm_fin2 (A₀.map Complex.ofRealHom) hν
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
    rw [specTestStat_def]
    exact lt_of_lt_of_le (by positivity) hle
  exact ⟨hA₀_ne, ⟨hA₀_symm, hf_lip, hcontr, hfix, hfderiv, isUnit_one, hB₀_schur, hSchur_spec,
    Γ₀, hΓ₀_pos, hΓ₀_unit, hΓ₀_sol, hA₀_not_exch, hΓ₀_not_exch, hA₀_distinct_eig,
    hM, hG_unit, hGram_pos, hrow_sparse, hspec_rad_lt, hΔ_ne, hfrob_pos, hspec_pos⟩⟩

end Papers.arxiv_2604_04961

end
