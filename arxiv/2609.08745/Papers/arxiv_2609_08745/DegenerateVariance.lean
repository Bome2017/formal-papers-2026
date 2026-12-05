module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayanava Dasgupta, Naqueeb Ahmad Warsi,
   Premanshu Chatterjee, "Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum
   U-Statistics", arXiv:2609.08745 (v1), https://arxiv.org/abs/2609.08745. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08745.CramerRao
public import Papers.arxiv_2609_08745.Hoeffding

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Asymptotic Cramér-Rao Efficiency and Degenerate Variance Hierarchy

Formalizes Section IV-D ("Asymptotic Efficiency", lines 1137–1163) and Appendix C of
`arXiv:2609.08745v1` under
standard Lean axioms:
1. Finite-sample observable QCRB (`qcrb_qVar_le_of_unbiased`), single-copy SLD projective POVM
   attainment (`exists_single_copy_povm_attaining_qcrb`), and asymptotic Cramér-Rao efficiency of
   unbiased permutation-invariant estimators (`qVar_permInvariant_eq_qcrb_add_O_inv_sq`,
   `tendsto_mul_qVar_permInvariant_eq_inv_sldInner`, `tendsto_mul_qVar_permInvariant_eq_qcrb`),
   equating `lim_{n → ∞} n Var_{ρ^{⊗ n}}(O_n)` to the single-copy quantum Cramér-Rao bound
   `⟨L_1, L_1⟩_ρ⁻¹`.
2. Appendix C second-order Hessian operators `polyHessian` and `polyHomHessian`, together with the
   second-order marginal identity `polyHomHessian_eq_mul_marginalOfCard_two`.
3. Repaired second-order degenerate variance scaling (`qVar_permInvariant_degenerate_second_order`,
   `tendsto_sq_mul_qVar_permInvariant_degenerate`) and the general `r`-th order degenerate
   hierarchy (`qVar_uStat_degenerate_higher_order`).

## Source correspondence & errata

Source: `main.tex` (`arXiv:2609.08745v1`). Corollary
`\label{cor:degenerate_variance}` omits homogeneity hypotheses: for mixed-degree polynomials, the
`O(1/n^2)` coefficient is governed by `polyHomHessian`, not `polyHessian`. Restricting to
homogeneous polynomials repairs the corollary cleanly.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2609_08745

section SpectralPOVMHelpers

variable {α : Type*} [Fintype α] [DecidableEq α]

private def spectralPOVM {A : Matrix α α ℂ} (hA : A.IsHermitian) (i : α) : Matrix α α ℂ :=
  (hA.eigenvectorUnitary : Matrix α α ℂ) * Matrix.single i i (1 : ℂ) *
    (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ

private lemma isPOVM_spectralPOVM {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    Matrix.IsPOVM (spectralPOVM hA) := by
  let U : Matrix α α ℂ := hA.eigenvectorUnitary
  refine Matrix.isPOVM_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · have hE : (Matrix.single i i (1 : ℂ))ᴴ * Matrix.single i i (1 : ℂ) =
        Matrix.single i i (1 : ℂ) := by
      rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
    have hfac : spectralPOVM hA i =
        (Matrix.single i i (1 : ℂ) * Uᴴ)ᴴ * (Matrix.single i i (1 : ℂ) * Uᴴ) := by
      dsimp [spectralPOVM, U]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        Matrix.mul_assoc U, ← Matrix.mul_assoc (Matrix.single i i (1 : ℂ))ᴴ, hE]
    rw [hfac]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · have hsumE : (∑ i : α, Matrix.single i i (1 : ℂ)) = 1 := by
      ext a b
      rw [Matrix.sum_apply, Finset.sum_eq_single a]
      · by_cases hab : a = b <;> simp [Matrix.single, Matrix.one_apply, hab]
      · intro j _ hja; simp [Matrix.single, hja]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    dsimp [spectralPOVM]
    simp_rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    rw [hsumE, Matrix.mul_one]
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2

private lemma trace_single_mul_diag (M : Matrix α α ℂ) (i : α) :
    (Matrix.single i i (1 : ℂ) * M).trace = M i i := by
  rw [Matrix.trace, Finset.sum_eq_single i]
  · simp [Matrix.mul_apply, Matrix.single]
  · intro j _ hji
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.single, hji.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma sum_spectralPOVM_cfc (B : Matrix α α ℂ) {A : Matrix α α ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ∑ i : α, f (hA.eigenvalues i) * RCLike.re (B * spectralPOVM hA i).trace =
      RCLike.re (B * cfc f A).trace := by
  let U : Matrix α α ℂ := hA.eigenvectorUnitary
  let D : Matrix α α ℂ := Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues)
  have hcfc : cfc f A = U * D * Uᴴ := by
    simpa [U, D, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hA.cfc_eq (f := f)
  have htrD : (B * (U * D * Uᴴ)).trace = (D * (Uᴴ * B * U)).trace := by
    calc (B * (U * D * Uᴴ)).trace
        = ((B * (U * D)) * Uᴴ).trace := by simp [Matrix.mul_assoc]
      _ = (Uᴴ * (B * (U * D))).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * B * U) * D).trace := by simp [Matrix.mul_assoc]
      _ = (D * (Uᴴ * B * U)).trace := Matrix.trace_mul_comm _ _
  have htrP (i : α) : (B * spectralPOVM hA i).trace = (Uᴴ * B * U) i i := by
    dsimp [spectralPOVM, U]
    calc (B * (U * Matrix.single i i (1 : ℂ) * Uᴴ)).trace
        = ((B * (U * Matrix.single i i (1 : ℂ))) * Uᴴ).trace := by simp [Matrix.mul_assoc]
      _ = (Uᴴ * (B * (U * Matrix.single i i (1 : ℂ)))).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * B * U) * Matrix.single i i (1 : ℂ)).trace := by simp [Matrix.mul_assoc]
      _ = (Matrix.single i i (1 : ℂ) * (Uᴴ * B * U)).trace := Matrix.trace_mul_comm _ _
      _ = (Uᴴ * B * U) i i := trace_single_mul_diag _ i
  rw [hcfc, htrD, Matrix.trace]
  simp only [D, Matrix.diag_apply, Matrix.diagonal_mul, Function.comp_apply, map_sum,
    RCLike.re_eq_complex_re, htrP]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (RCLike.ofReal (f (hA.eigenvalues i)) : ℂ) = ((f (hA.eigenvalues i) : ℝ) : ℂ) from rfl,
    Complex.re_ofReal_mul]

private lemma sum_spectralPOVM_id (B : Matrix α α ℂ) {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    ∑ i : α, hA.eigenvalues i * RCLike.re (B * spectralPOVM hA i).trace =
      RCLike.re (B * A).trace := by
  simpa [cfc_id' ℝ A hA.isSelfAdjoint] using sum_spectralPOVM_cfc B hA (fun x : ℝ ↦ x)

private lemma povmCovMatrix_spectralPOVM_eq_qVar {σ A : Matrix α α ℂ}
    (hσ : σ.trace = 1) (hA : A.IsHermitian) {m : Type*} (i₀ : m) :
    povmCovMatrix σ (spectralPOVM hA) (fun i _ ↦ hA.eigenvalues i)
        (fun _ ↦ qExpect σ A) i₀ i₀ =
      qVar σ A := by
  let μ := qExpect σ A
  have h2 : ∑ i : α, (hA.eigenvalues i) ^ 2 * RCLike.re (σ * spectralPOVM hA i).trace =
      qExpect σ (A ^ 2) := by
    have h := sum_spectralPOVM_cfc σ hA (fun x : ℝ ↦ x ^ 2)
    rw [cfc_pow_id (R := ℝ) A 2 hA.isSelfAdjoint, Matrix.trace_mul_comm, ← qExpect_def] at h
    exact h
  have h1 : ∑ i : α, hA.eigenvalues i * RCLike.re (σ * spectralPOVM hA i).trace = μ := by
    have h := sum_spectralPOVM_id σ hA
    rw [Matrix.trace_mul_comm, ← qExpect_def] at h
    exact h
  have h0 : ∑ i : α, RCLike.re (σ * spectralPOVM hA i).trace = 1 := by
    have h := sum_spectralPOVM_cfc σ hA (fun _ : ℝ ↦ (1 : ℝ))
    rw [cfc_const 1 A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, one_smul,
      Matrix.mul_one, hσ, RCLike.one_re] at h
    simpa using h
  rw [povmCovMatrix_apply]
  change (∑ i : α, (hA.eigenvalues i - μ) * (hA.eigenvalues i - μ) *
      RCLike.re (σ * spectralPOVM hA i).trace) = qVar σ A
  have hterm (i : α) :
      (hA.eigenvalues i - μ) * (hA.eigenvalues i - μ) *
          RCLike.re (σ * spectralPOVM hA i).trace =
        (hA.eigenvalues i) ^ 2 * RCLike.re (σ * spectralPOVM hA i).trace -
          2 * μ * (hA.eigenvalues i * RCLike.re (σ * spectralPOVM hA i).trace) +
          μ ^ 2 * RCLike.re (σ * spectralPOVM hA i).trace := by
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, h1, h0]
  rw [qVar_def]
  dsimp [μ]
  ring

end SpectralPOVMHelpers

section AsymptoticEfficiency

/-! ### Section IV-D: Finite-Sample Observable QCRB and Asymptotic Efficiency -/

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Single-Copy Optimal SLD Measurement Attainment** (`main.tex` line 1146): the projective
eigenbasis POVM of the shifted centered-gradient observable
`A_* = centeredPolyGrad P ρ + f(ρ) • 1` satisfies all local unbiasedness hypotheses of
`qcrb_localParamState_single_copy` (`none`-row Jacobian `(1, 0, …, 0)`) and achieves the exact
single-copy QCRB variance `Var_ρ(∇f(ρ))`. -/
theorem exists_single_copy_povm_attaining_qcrb [Nonempty d] {P : InterleavedPoly d}
    (hP : P.IsRealOnHermitian) {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix)
    (hnondeg : ¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1) :
    ∃ (M : d → Matrix d d ℂ)
      (est : d → Option (Fin (Fintype.card d ^ 2 - 2)) → ℝ)
      (mean : Option (Fin (Fintype.card d ^ 2 - 2)) → ℝ),
      Matrix.IsPOVM M ∧
      estimatorJacobian M est
        (localParamTangent P ρ (nuisanceVecs hP hρpd hρ hnondeg)) none none = 1 ∧
      (∀ j, estimatorJacobian M est
        (localParamTangent P ρ (nuisanceVecs hP hρpd hρ hnondeg)) none (some j) = 0) ∧
      povmCovMatrix ρ M est mean none none = qVar ρ (polyGrad P ρ) := by
  let f₀ : ℝ := RCLike.re (evalPoly P ρ)
  let A : Matrix d d ℂ := centeredPolyGrad P ρ + f₀ • (1 : Matrix d d ℂ)
  have hA : A.IsHermitian :=
    (isHermitian_centeredPolyGrad hP hρ.isHermitian).add
      (Matrix.isHermitian_one.smul (IsSelfAdjoint.all f₀))
  let X := nuisanceVecs hP hρpd hρ hnondeg
  have hXA (Y : Matrix d d ℂ) (hY : Y.trace = 0) :
      RCLike.re (Y * A).trace = RCLike.re (Y * polyGrad P ρ).trace := by
    dsimp [A]
    rw [centeredPolyGrad_def,
      show f₀ • (1 : Matrix d d ℂ) = (f₀ : ℂ) • (1 : Matrix d d ℂ) by
        ext i j; simp [Complex.real_smul],
      Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      hY, smul_zero, smul_zero, sub_zero, add_zero]
  have hmean : qExpect ρ A = f₀ := by
    dsimp [A]
    rw [centeredPolyGrad_def, qExpect_add, qExpect_sub,
      show (qExpect ρ (polyGrad P ρ) : ℂ) • (1 : Matrix d d ℂ) =
        qExpect ρ (polyGrad P ρ) • (1 : Matrix d d ℂ) by ext; simp [Complex.real_smul],
      qExpect_smul_real, qExpect_smul_real, qExpect_one hρ.trace]
    ring
  refine ⟨spectralPOVM hA, fun i _ ↦ hA.eigenvalues i, fun _ ↦ f₀,
    isPOVM_spectralPOVM hA, ?_, ?_, ?_⟩
  · rw [estimatorJacobian_apply, localParamTangent_none, sum_spectralPOVM_id _ hA,
      hXA _ (primaryTangent_mem_tracelessHermSubspace hP hρ).2,
      trace_primaryTangent_mul_polyGrad hP hρpd hρ hnondeg, RCLike.one_re]
  · intro j
    rw [estimatorJacobian_apply, localParamTangent_some, sum_spectralPOVM_id _ hA,
      hXA _ (nuisanceVecs_mem hP hρpd hρ hnondeg j).2.1,
      (nuisanceVecs_mem hP hρpd hρ hnondeg j).2.2]
  · rw [← hmean, povmCovMatrix_spectralPOVM_eq_qVar hρ.trace hA none]
    dsimp [A]
    rw [centeredPolyGrad_def,
      show polyGrad P ρ - (qExpect ρ (polyGrad P ρ) : ℂ) • 1 + f₀ • (1 : Matrix d d ℂ) =
        polyGrad P ρ + (f₀ - qExpect ρ (polyGrad P ρ) : ℝ) • (1 : Matrix d d ℂ) by
          ext i j; simp [Complex.real_smul]; ring,
      qVar_add_smul_one hρ.trace]

/-- **Finite-Sample Quantum Cramér-Rao Bound for Unbiased `n`-Copy Observables**
(Sections IV-C & IV-D, lines 1053–1058 & 1141–1144): for any `n ≠ 0`, full-rank density state `ρ`,
real-on-Hermitian polynomial `P` with `∇f(ρ) ≠ c I`, and any Hermitian `n`-copy observable `O_n`
that unbiasedly estimates `evalPoly P` on all density matrices,
`Var_ρ(∇f(ρ)) / n ≤ Var_{ρ^{⊗ n}}(O_n)`. Proved by instantiating `qcrb_localParamState_n_copy` on
the spectral eigenbasis POVM of `O_n`. -/
theorem qcrb_qVar_le_of_unbiased [Nonempty d] {n : ℕ} (hn : n ≠ 0)
    {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix)
    (hnondeg : ¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1)
    {O_n : Matrix (Fin n → d) (Fin n → d) ℂ} (hO_herm : O_n.IsHermitian)
    (hO_unb : ∀ σ : Matrix d d ℂ, σ.IsDensityMatrix →
      qExpect (σ.kroneckerPower (Fin n)) O_n = RCLike.re (evalPoly P σ)) :
    qVar ρ (polyGrad P ρ) / (n : ℝ) ≤ qVar (ρ.kroneckerPower (Fin n)) O_n := by
  let X := nuisanceVecs hP hρpd hρ hnondeg
  have hX := nuisanceVecs_mem hP hρpd hρ hnondeg
  let θ₀ : Option (Fin (Fintype.card d ^ 2 - 2)) → ℝ := localParamBase P ρ
  let dρ := localParamTangent P ρ X
  let dρ_n := fun k ↦ ∑ a : Fin n, Matrix.piKronecker (Function.update (fun _ : Fin n ↦ ρ) a (dρ k))
  let M := spectralPOVM hO_herm
  let est : (Fin n → d) → Option (Fin (Fintype.card d ^ 2 - 2)) → ℝ :=
    fun i _ ↦ hO_herm.eigenvalues i
  let mean : Option (Fin (Fintype.card d ^ 2 - 2)) → ℝ :=
    fun _ ↦ qExpect (ρ.kroneckerPower (Fin n)) O_n
  obtain ⟨ε, hε, hball⟩ := exists_ball_posDef_isDensityMatrix_localParamState hP hρpd hρ hX
  have hderiv_lhs (k : Option (Fin (Fintype.card d ^ 2 - 2))) :
      HasDerivAt
        (fun s : ℝ ↦ povmExpect ((localParamState P ρ X (θ₀ + s • Pi.single k 1)).kroneckerPower
          (Fin n)) M est none)
        (estimatorJacobian M est dρ_n none k) 0 := by
    refine hasDerivAt_povmExpect_of_entrywise
      (ρ := fun θ ↦ (localParamState P ρ X θ).kroneckerPower (Fin n)) M est none k fun u v ↦ ?_
    have hfn :
        (fun s : ℝ ↦ ((localParamState P ρ X (θ₀ + s • Pi.single k 1)).kroneckerPower
          (Fin n)) u v) =
          fun s : ℝ ↦ ((ρ + (s : ℂ) • dρ k).kroneckerPower (Fin n)) u v := by
      funext s
      dsimp only [θ₀, dρ]
      rw [localParamState_add_single, localParamState_base]
    rw [hfn]
    exact hasDerivAt_piKronecker_add_smul n ρ (dρ k) u v
  have hev_eq (k : Option (Fin (Fintype.card d ^ 2 - 2))) :
      (fun s : ℝ ↦ povmExpect ((localParamState P ρ X (θ₀ + s • Pi.single k 1)).kroneckerPower
        (Fin n)) M est none) =ᶠ[𝓝 0]
      fun s : ℝ ↦ RCLike.re (evalPoly P (localParamState P ρ X (θ₀ + s • Pi.single k 1))) := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) hε) fun s hs ↦ ?_
    have hs_abs : |s| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have hdens : (localParamState P ρ X (θ₀ + s • Pi.single k 1)).IsDensityMatrix := by
      refine (hball (θ₀ + s • Pi.single k 1) fun l ↦ ?_).2
      dsimp only [θ₀]
      by_cases hlk : l = k
      · subst hlk; simpa using hs_abs
      · simp [hlk, hε]
    change povmExpect ((localParamState P ρ X (θ₀ + s • Pi.single k 1)).kroneckerPower
        (Fin n)) M est none =
      RCLike.re (evalPoly P (localParamState P ρ X (θ₀ + s • Pi.single k 1)))
    rw [povmExpect_def]; dsimp only [M, est]
    rw [sum_spectralPOVM_id _ hO_herm, Matrix.trace_mul_comm, ← qExpect_def, hO_unb _ hdens]
  have hjac_diag : estimatorJacobian M est dρ_n none none = 1 :=
    (hderiv_lhs none).unique
      ((hasDerivAt_evalPoly_localParamState_none hP hρpd hρ hnondeg X).congr_of_eventuallyEq
        (hev_eq none))
  have hjac_off (j : Fin (Fintype.card d ^ 2 - 2)) :
      estimatorJacobian M est dρ_n none (some j) = 0 :=
    (hderiv_lhs (some j)).unique
      ((hasDerivAt_evalPoly_localParamState_some hX j).congr_of_eventuallyEq
        (hev_eq (some j)))
  have hqcrb := qcrb_localParamState_n_copy hn hP hρpd hρ hnondeg (isPOVM_spectralPOVM hO_herm)
    est mean hjac_diag hjac_off
  rwa [povmCovMatrix_spectralPOVM_eq_qVar
    (kroneckerPower_isDensityMatrix hρ).trace hO_herm none] at hqcrb

/-- Finite-sample Cramér-Rao variance expansion (Section IV-D, lines 1153–1156): any unbiased
permutation-invariant Hermitian `n`-copy estimator `O_n` of `evalPoly P` satisfies
`Var_{ρ^{⊗ n}}(O_n) = n⁻¹ ⟨L_1, L_1⟩_ρ⁻¹ + O(n⁻²)`. -/
theorem qVar_permInvariant_eq_qcrb_add_O_inv_sq [Nonempty d] {m : ℕ}
    {P : InterleavedPoly d} (hdeg : P.maxDeg = m + 1) (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix)
    (hnondeg : ¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, m + 1 ≤ n → ∀ O_n : Matrix (Fin n → d) (Fin n → d) ℂ,
      O_n.IsHermitian → IsPermInvariant O_n → (∀ σ : Matrix d d ℂ, σ.IsDensityMatrix →
        qExpect (σ.kroneckerPower (Fin n)) O_n = RCLike.re (evalPoly P σ)) →
      |qVar (ρ.kroneckerPower (Fin n)) O_n - (1 / (n : ℝ)) * (sldInner ρ
        (sldOperator ρ (localParamTangent P ρ (nuisanceVecs hP hρpd hρ hnondeg) none))
        (sldOperator ρ (localParamTangent P ρ (nuisanceVecs hP hρpd hρ hnondeg) none)))⁻¹| ≤
        C / (n : ℝ) ^ 2 := by
  simpa only [inv_sldInner_localParamTangent_none hP hρpd hρ hnondeg
    (nuisanceVecs hP hρpd hρ hnondeg)] using qVar_permInvariant_eq_grad_add_O_inv_sq hdeg hP hρ

/-- **Asymptotic Cramér-Rao Efficiency of Permutation-Invariant Estimators**
(Section IV-D, lines 1137–1163): for any full-rank density matrix `ρ`, real-on-Hermitian polynomial
`P` of degree `m + 1` with non-degenerate gradient `∇f(ρ) ≠ c I`, nuisance tangent frame `X`, and
sequence `O n` of unbiased permutation-invariant Hermitian `n`-copy estimators of `evalPoly P`,
`lim_{n → ∞} n Var_{ρ^{⊗ n}}(O n) = ⟨L_1, L_1⟩_ρ⁻¹`. -/
theorem tendsto_mul_qVar_permInvariant_eq_inv_sldInner [Nonempty d] {m : ℕ}
    {P : InterleavedPoly d} (hdeg : P.maxDeg = m + 1) (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix)
    (hnondeg : ¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1)
    {ν : Type*} (X : ν → Matrix d d ℂ)
    (O : (n : ℕ) → Matrix (Fin n → d) (Fin n → d) ℂ)
    (hO_herm : ∀ n, m + 1 ≤ n → (O n).IsHermitian)
    (hO_perm : ∀ n, m + 1 ≤ n → IsPermInvariant (O n))
    (hO_unb : ∀ n, m + 1 ≤ n → ∀ σ : Matrix d d ℂ, σ.IsDensityMatrix →
      qExpect (σ.kroneckerPower (Fin n)) (O n) = RCLike.re (evalPoly P σ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * qVar (ρ.kroneckerPower (Fin n)) (O n)) atTop
      (𝓝 ((sldInner ρ (sldOperator ρ (localParamTangent P ρ X none))
        (sldOperator ρ (localParamTangent P ρ X none)))⁻¹)) := by
  rw [inv_sldInner_localParamTangent_none hP hρpd hρ hnondeg X]
  exact tendsto_mul_qVar_permInvariant_eq_qVar_polyGrad hdeg hP hρ O hO_herm hO_perm hO_unb

/-- Canonical-frame asymptotic Cramér-Rao efficiency (Section IV-D, lines 1139–1163): any sequence
`O n` of globally unbiased permutation-invariant Hermitian `n`-copy estimators achieves the
single-copy quantum Cramér-Rao bound `⟨L_1, L_1⟩_ρ⁻¹` of the canonical `(d² - 1)`-parameter local
tangent model at `ρ`. -/
theorem tendsto_mul_qVar_permInvariant_eq_qcrb [Nonempty d] {m : ℕ}
    {P : InterleavedPoly d} (hdeg : P.maxDeg = m + 1) (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix)
    (hnondeg : ¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1)
    (O : (n : ℕ) → Matrix (Fin n → d) (Fin n → d) ℂ)
    (hO_herm : ∀ n, m + 1 ≤ n → (O n).IsHermitian)
    (hO_perm : ∀ n, m + 1 ≤ n → IsPermInvariant (O n))
    (hO_unb : ∀ n, m + 1 ≤ n → ∀ σ : Matrix d d ℂ, σ.IsDensityMatrix →
      qExpect (σ.kroneckerPower (Fin n)) (O n) = RCLike.re (evalPoly P σ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * qVar (ρ.kroneckerPower (Fin n)) (O n)) atTop
      (𝓝 ((sldInner ρ
        (sldOperator ρ (localParamTangent P ρ (nuisanceVecs hP hρpd hρ hnondeg) none))
        (sldOperator ρ (localParamTangent P ρ (nuisanceVecs hP hρpd hρ hnondeg) none)))⁻¹)) :=
  tendsto_mul_qVar_permInvariant_eq_inv_sldInner hdeg hP hρpd hρ hnondeg
    (nuisanceVecs hP hρpd hρ hnondeg) O hO_herm hO_perm hO_unb

end AsymptoticEfficiency

section AppendixCHessianAndHierarchy

/-! ### Appendix C: Second-Order Hessian Limit and Hierarchy -/

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma eq_zero_of_hermCommutant_of_forall_trace_eq_zero {n : ℕ}
    {D : Matrix (Fin n → d) (Fin n → d) ℂ} (hD_herm : D.IsHermitian)
    (hD_perm : IsPermInvariant D)
    (hDX : ∀ X : Matrix d d ℂ, X.IsHermitian → (D * X.kroneckerPower (Fin n)).trace = 0) :
    D = 0 := by
  have hmem : D ∈ hermCommutantSubspace n d := ⟨hD_herm, hD_perm⟩
  rw [hermCommutantSubspace_eq_span] at hmem
  have hDD : (D * D).trace = 0 := by
    refine Submodule.span_induction (p := fun Z _ ↦ (D * Z).trace = 0) (fun Z hZ ↦ ?_) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [Matrix.mul_add, Matrix.trace_add, h1, h2, add_zero])
      (fun r _ _ h ↦ by
        rw [ofReal_smul_eq_complex_smul, Matrix.mul_smul, Matrix.trace_smul, h, smul_zero]) hmem
    obtain ⟨X, hX, rfl⟩ := hZ; exact hDX X hX
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rwa [hD_herm.eq])

private lemma isHermitian_of_isPermInvariant_of_forall_trace_im_eq_zero {n : ℕ}
    {M : Matrix (Fin n → d) (Fin n → d) ℂ} (hM : IsPermInvariant M)
    (him : ∀ X : Matrix d d ℂ, X.IsHermitian → (M * X.kroneckerPower (Fin n)).trace.im = 0) :
    M.IsHermitian := by
  let H : Matrix (Fin n → d) (Fin n → d) ℂ := Complex.I • (M - Mᴴ)
  have hH_herm : H.IsHermitian := by
    ext u v; simp only [H, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, star_mul, star_sub, Complex.star_def, Complex.conj_I, Complex.conj_conj]; ring
  have hM_perm : IsPermInvariant Mᴴ := fun π ↦ by
    calc (permMatrix (d := d) π)ᴴ * Mᴴ * permMatrix (d := d) π
        = ((permMatrix (d := d) π)ᴴ * M * permMatrix (d := d) π)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Mᴴ := congrArg Matrix.conjTranspose (hM π)
  have hH0 : H = 0 := eq_zero_of_hermCommutant_of_forall_trace_eq_zero hH_herm
    (isPermInvariant_smul _ (isPermInvariant_sub hM hM_perm)) fun X hX ↦ by
      have hXk : (X.kroneckerPower (Fin n)).IsHermitian := by
        rw [kroneckerPower_eq_piKronecker]; exact Matrix.IsHermitian.piKronecker fun _ ↦ hX
      have hstar : star ((M * X.kroneckerPower (Fin n)).trace) =
          (M * X.kroneckerPower (Fin n)).trace := Complex.conj_eq_iff_im.mpr (him X hX)
      have hdag : (Mᴴ * X.kroneckerPower (Fin n)).trace = (M * X.kroneckerPower (Fin n)).trace := by
        rw [← hstar, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hXk.eq,
          Matrix.trace_mul_comm]
      simp [H, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub, hdag]
  have hsub0 : M - Mᴴ = 0 := by
    ext u v; have huv := congrFun (congrFun hH0 u) v
    simp only [H, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at huv
    exact (mul_eq_zero.mp huv).resolve_left Complex.I_ne_zero
  exact (sub_eq_zero.mp hsub0).symm

/-- **Uniqueness of 2-copy permutation-invariant Hessian operators**: any two permutation-invariant
`2`-copy matrices with identical traces against all `X^{⊗ 2}` (`X` Hermitian) coincide. -/
theorem polyHessian_unique {H₁ H₂ : Matrix (Fin 2 → d) (Fin 2 → d) ℂ}
    (h1_perm : IsPermInvariant H₁) (h2_perm : IsPermInvariant H₂)
    (h1_herm : H₁.IsHermitian) (h2_herm : H₂.IsHermitian) (heq : ∀ X : Matrix d d ℂ,
      X.IsHermitian → (H₁ * X.kroneckerPower (Fin 2)).trace =
        (H₂ * X.kroneckerPower (Fin 2)).trace) : H₁ = H₂ :=
  sub_eq_zero.mp <| eq_zero_of_hermCommutant_of_forall_trace_eq_zero (h1_herm.sub h2_herm)
    (isPermInvariant_sub h1_perm h2_perm) fun X hX ↦ by simp [Matrix.sub_mul, Matrix.trace_sub,
      heq X hX]

omit [Fintype d] [DecidableEq d] in
private lemma hasDerivAt_shift_matrix (f : Matrix d d ℂ → ℂ) {L : ℂ} {ρ X : Matrix d d ℂ} {s : ℝ}
    (h : HasDerivAt (fun t : ℝ ↦ f ((ρ + (s : ℂ) • X) + (t : ℂ) • X)) L 0) :
    HasDerivAt (fun t : ℝ ↦ f (ρ + (t : ℂ) • X)) L s := by
  rw [show (fun t : ℝ ↦ f ((ρ + (s : ℂ) • X) + (t : ℂ) • X)) =
      fun t : ℝ ↦ f (ρ + ((s + t : ℝ) : ℂ) • X) from funext fun t ↦ by
        congr 1; ext i j; simp; ring] at h
  convert HasDerivAt.scomp (g₁ := fun t : ℝ ↦ f (ρ + ((s + t : ℝ) : ℂ) • X))
    (h := fun t : ℝ ↦ t - s) s (by simpa using h) (by simpa using (hasDerivAt_id s).sub_const s)
    using 1 <;> [funext t; skip] <;> simp

private lemma hasDerivAt_trace_mul_kroneckerPower_at {m : ℕ}
    {K : Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ} (hK : IsPermInvariant K)
    (ρ X : Matrix d d ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (K * (ρ + (t : ℂ) • X).kroneckerPower (Fin (m + 1))).trace)
      (((m + 1 : ℂ) • firstMarginalKernel K (ρ + (s : ℂ) • X) * X).trace) s :=
  hasDerivAt_shift_matrix (fun σ ↦ (K * σ.kroneckerPower (Fin (m + 1))).trace)
    (hasDerivAt_trace_mul_kroneckerPower_add_smul hK (ρ + (s : ℂ) • X) X)

private lemma hasDerivAt2_trace_mul_kroneckerPower (m : ℕ)
    {K : Matrix (Fin (m + 2) → d) (Fin (m + 2) → d) ℂ} (hK : IsPermInvariant K)
    (ρ X : Matrix d d ℂ) :
    HasDerivAt (fun s : ℝ ↦ ((m + 2 : ℂ) • firstMarginalKernel K (ρ + (s : ℂ) • X) * X).trace)
      ((((m + 2) * (m + 1) : ℕ) : ℂ) •
        marginalOfCard 2 (by omega : 2 ≤ m + 2) K ρ * X.kroneckerPower (Fin 2)).trace 0 := by
  let M (s : ℝ) : Fin (m + 2) → Matrix d d ℂ :=
    Fin.cases (motive := fun _ ↦ Matrix d d ℂ) X fun _ : Fin (m + 1) ↦ ρ + (s : ℂ) • X
  have heq (s : ℝ) : (((m + 2 : ℂ) • firstMarginalKernel K (ρ + (s : ℂ) • X) * X).trace) =
      (m + 2 : ℂ) * (K * Matrix.piKronecker (M s)).trace := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_firstMarginalKernel_mul]
  have hpi_entry (u v : Fin (m + 2) → d) : HasDerivAt (fun s : ℝ ↦ Matrix.piKronecker (M s) u v)
      ((∑ i : Fin (m + 1), Matrix.piKronecker (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) X
        (Function.update (fun _ : Fin (m + 1) ↦ ρ) i X))) u v) 0 := by
    rw [show (fun s : ℝ ↦ Matrix.piKronecker (M s) u v) = fun s : ℝ ↦ X (u 0) (v 0) *
        ((ρ + (s : ℂ) • X).kroneckerPower (Fin (m + 1))) (u ∘ Fin.succ) (v ∘ Fin.succ) from
      funext fun s ↦ by simp only [Matrix.piKronecker_apply, Fin.prod_univ_succ, M, Fin.cases_zero,
        Fin.cases_succ, Matrix.kroneckerPower_apply, Function.comp_apply]]
    convert (hasDerivAt_piKronecker_add_smul (m + 1) ρ X (u ∘ Fin.succ) (v ∘ Fin.succ)).const_mul
      (X (u 0) (v 0)) using 1
    simp only [Matrix.sum_apply, Finset.mul_sum, Matrix.piKronecker_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.prod_univ_succ, Fin.cases_zero]; congr 1
  have htr : HasDerivAt (fun s : ℝ ↦ (K * Matrix.piKronecker (M s)).trace)
      (∑ i : Fin (m + 1), (K * Matrix.piKronecker (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) X
          (Function.update (fun _ : Fin (m + 1) ↦ ρ) i X))).trace) 0 := by
    have hmul (u v) : HasDerivAt (fun s : ℝ ↦ (K * Matrix.piKronecker (M s)) u v)
        ((K * ∑ i : Fin (m + 1), Matrix.piKronecker (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) X
          (Function.update (fun _ : Fin (m + 1) ↦ ρ) i X))) u v) 0 := by
      simpa only [Matrix.mul_apply] using
        HasDerivAt.fun_sum fun w _ ↦ (hpi_entry w v).const_mul (K u w)
    have hsum' := HasDerivAt.fun_sum
      fun u (_ : u ∈ (Finset.univ : Finset (Fin (m + 2) → d))) ↦ hmul u u
    refine hsum'.congr_deriv ?_
    rw [Matrix.mul_sum]; simp_rw [Matrix.sum_apply, Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_comm
  have hterm (i : Fin (m + 1)) : (K * Matrix.piKronecker (Fin.cases (motive := fun _ ↦ Matrix d d ℂ)
        X (Function.update (fun _ : Fin (m + 1) ↦ ρ) i X))).trace =
      (marginalOfCard 2 (by omega : 2 ≤ m + 2) K ρ * X.kroneckerPower (Fin 2)).trace := by
    let π : Equiv.Perm (Fin (m + 2)) := Equiv.swap (1 : Fin (m + 2)) i.succ
    have hconj_fn : (fun j : Fin (m + 2) ↦ Fin.cases (motive := fun _ ↦ Matrix d d ℂ) X
          (Function.update (fun _ : Fin (m + 1) ↦ ρ) i X) (π⁻¹ j)) =
        Fin.cases (motive := fun _ ↦ Matrix d d ℂ) X
          (Function.update (fun _ : Fin (m + 1) ↦ ρ) 0 X) := by
      have h1eq : (1 : Fin (m + 2)) = Fin.succ 0 := rfl
      funext j; rw [show π⁻¹ = Equiv.swap (1 : Fin (m + 2)) i.succ from Equiv.swap_inv _ _]
      refine Fin.cases (by rw [h1eq, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero 0).symm
        (Fin.succ_ne_zero i).symm]; simp) (fun a ↦ ?_) j
      by_cases ha0 : a = 0
      · subst ha0; rw [← h1eq, Equiv.swap_apply_left, h1eq, Fin.cases_succ, Fin.cases_succ,
          Function.update_self, Function.update_self]
      · have hne1 : a.succ ≠ (1 : Fin (m + 2)) := by rw [h1eq]; exact mt Fin.succ_inj.mp ha0
        by_cases hai : a = i
        · subst hai; rw [Equiv.swap_apply_right, Fin.cases_succ, Function.update_of_ne ha0,
            h1eq, Fin.cases_succ, Function.update_of_ne (Ne.symm ha0)]
        · rw [Equiv.swap_apply_of_ne_of_ne hne1 (mt Fin.succ_inj.mp hai)]; simp [hai, ha0]
    let P_i := Matrix.piKronecker (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) X
      (Function.update (fun _ : Fin (m + 1) ↦ ρ) i X))
    have hK_eq : (K * P_i).trace = (K * Matrix.piKronecker (Fin.cases
        (motive := fun _ ↦ Matrix d d ℂ) X (Function.update (fun _ : Fin (m + 1) ↦ ρ) 0 X))).trace
        := by
      calc (K * P_i).trace
          = ((permMatrix (d := d) π)ᴴ * K * permMatrix (d := d) π * P_i).trace := by rw [hK π]
        _ = (K * (permMatrix (d := d) π * P_i * (permMatrix (d := d) π)ᴴ)).trace := by
            rw [Matrix.mul_assoc ((permMatrix (d := d) π)ᴴ),
              Matrix.mul_assoc ((permMatrix (d := d) π)ᴴ), Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [permMatrix_conj_piKronecker, hconj_fn]
    rw [hK_eq, trace_marginalOfCard_mul 2 (by omega : 2 ≤ m + 2) K ρ (X.kroneckerPower (Fin 2)),
      trace_eqRec_mul]; congr 2; ext u v
    simp only [Matrix.submatrix_apply, padBlock_apply, Matrix.kroneckerPower_apply,
      Matrix.piKronecker_apply, Function.comp_apply]
    have hl : (∏ j : Fin 2, X (u (finCongr (Nat.add_sub_of_le (by omega : 2 ≤ m + 2))
        (Fin.castAdd (m + 2 - 2) j))) (v (finCongr (Nat.add_sub_of_le (by omega : 2 ≤ m + 2))
          (Fin.castAdd (m + 2 - 2) j)))) = X (u 0) (v 0) * X (u 1) (v 1) := by
      rw [Fin.prod_univ_two]; refine congrArg₂ (· * ·) ?_ ?_ <;>
        exact congrArg₂ X (congrArg u (Fin.ext (by simp))) (congrArg v (Fin.ext (by simp)))
    have hr := Fintype.prod_equiv (finCongr (by omega : m + 2 - 2 = m)) (fun j : Fin (m + 2 - 2) ↦
        ρ (u (finCongr (Nat.add_sub_of_le (by omega : 2 ≤ m + 2)) (Fin.natAdd 2 j)))
          (v (finCongr (Nat.add_sub_of_le (by omega : 2 ≤ m + 2)) (Fin.natAdd 2 j))))
      (fun j : Fin m ↦ ρ (u j.succ.succ) (v j.succ.succ)) fun j ↦
        congrArg₂ ρ (congrArg u (Fin.ext (by simp [finCongr])))
          (congrArg v (Fin.ext (by simp [finCongr])))
    rw [hl, hr, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ,
      Function.update_self, mul_assoc]; congr 1
  simp_rw [heq, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr ⊢
  convert htr.const_mul (m + 2 : ℂ) using 1
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; push_cast; ring

/-- Second-order Hessian matrix contribution of a single interleaved monomial `t` at `ρ`. -/
def termHessian (t : InterleavedTerm d) (ρ : Matrix d d ℂ) : Matrix (Fin 2 → d) (Fin 2 → d) ℂ :=
  if h : 1 ≤ t.m then (((t.m + 1) * t.m : ℕ) : ℂ) •
    marginalOfCard 2 (by omega) (symmetrizeKernel (termRawKernel t)) ρ else 0

theorem termHessian_def (t : InterleavedTerm d) (ρ : Matrix d d ℂ) :
    termHessian t ρ = if h : 1 ≤ t.m then (((t.m + 1) * t.m : ℕ) : ℂ) •
      marginalOfCard 2 (by omega) (symmetrizeKernel (termRawKernel t)) ρ else 0 := rfl

/-- Exact second-order Hessian operator `\nabla^2 f(\rho)` of `evalPoly P` at `ρ`. -/
def polyHessian (P : InterleavedPoly d) (ρ : Matrix d d ℂ) : Matrix (Fin 2 → d) (Fin 2 → d) ℂ :=
  (P.terms.map fun t ↦ termHessian t ρ).sum

theorem polyHessian_def (P : InterleavedPoly d) (ρ : Matrix d d ℂ) :
    polyHessian P ρ = (P.terms.map fun t ↦ termHessian t ρ).sum := rfl

/-- Homogenized second-order Hessian contribution of monomial `t` inside `evalPolyHom P`. -/
def termHomHessian (k : ℕ) (t : InterleavedTerm d) (ρ : Matrix d d ℂ) :
    Matrix (Fin 2 → d) (Fin 2 → d) ℂ :=
  let p := k - (t.m + 1)
  ρ.trace ^ p • termHessian t ρ + ((p : ℂ) * ρ.trace ^ (p - 1)) •
    (Matrix.piKronecker ![termGrad t ρ, 1] + Matrix.piKronecker ![1, termGrad t ρ]) +
    (((p * (p - 1) : ℕ) : ℂ) * ρ.trace ^ (p - 2) * evalTerm t ρ) • 1

theorem termHomHessian_def (k : ℕ) (t : InterleavedTerm d) (ρ : Matrix d d ℂ) :
    termHomHessian k t ρ = let p := k - (t.m + 1)
      ρ.trace ^ p • termHessian t ρ + ((p : ℂ) * ρ.trace ^ (p - 1)) •
        (Matrix.piKronecker ![termGrad t ρ, 1] + Matrix.piKronecker ![1, termGrad t ρ]) +
        (((p * (p - 1) : ℕ) : ℂ) * ρ.trace ^ (p - 2) * evalTerm t ρ) • 1 := rfl

/-- Exact second-order Hessian operator of the homogenized polynomial `evalPolyHom P` at `ρ`. -/
def polyHomHessian (P : InterleavedPoly d) (ρ : Matrix d d ℂ) : Matrix (Fin 2 → d) (Fin 2 → d) ℂ :=
  (((P.maxDeg * (P.maxDeg - 1) : ℕ) : ℂ) * P.constTerm * ρ.trace ^ (P.maxDeg - 2)) • 1 +
    (P.terms.map fun t ↦ termHomHessian P.maxDeg t ρ).sum

theorem polyHomHessian_def (P : InterleavedPoly d) (ρ : Matrix d d ℂ) :
    polyHomHessian P ρ =
      (((P.maxDeg * (P.maxDeg - 1) : ℕ) : ℂ) * P.constTerm * ρ.trace ^ (P.maxDeg - 2)) • 1 +
        (P.terms.map fun t ↦ termHomHessian P.maxDeg t ρ).sum := rfl

private lemma isPermInvariant_list_sum' {k : ℕ} (l : List (Matrix (Fin k → d) (Fin k → d) ℂ))
    (hl : ∀ M ∈ l, IsPermInvariant M) : IsPermInvariant l.sum := by
  induction l with
  | nil => intro π; simp
  | cons M Ms ih =>
    rw [List.sum_cons]
    exact isPermInvariant_add (hl M List.mem_cons_self)
      (ih fun N hN ↦ hl N (List.mem_cons_of_mem M hN))

theorem isPermInvariant_termHessian (t : InterleavedTerm d) (ρ : Matrix d d ℂ) :
    IsPermInvariant (termHessian t ρ) := by
  rw [termHessian_def]; split_ifs with h
  · exact isPermInvariant_smul _ (isPermInvariant_marginalOfCard 2 (by omega)
      (isPermInvariant_symmetrizeKernel _) ρ)
  · intro π; simp

theorem isPermInvariant_polyHessian (P : InterleavedPoly d) (ρ : Matrix d d ℂ) :
    IsPermInvariant (polyHessian P ρ) := by
  rw [polyHessian_def]; refine isPermInvariant_list_sum' _ fun M hM ↦ ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hM; exact isPermInvariant_termHessian t ρ

theorem isPermInvariant_polyHomHessian (P : InterleavedPoly d) (ρ : Matrix d d ℂ) :
    IsPermInvariant (polyHomHessian P ρ) := by
  rw [polyHomHessian_def]
  refine isPermInvariant_add (isPermInvariant_smul _ isPermInvariant_one)
    (isPermInvariant_list_sum' _ fun M hM ↦ ?_)
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hM; rw [termHomHessian_def]
  have hsym : Matrix.piKronecker ![termGrad t ρ, 1] + Matrix.piKronecker ![1, termGrad t ρ] =
      (termGrad t ρ + 1).kroneckerPower (Fin 2) - (termGrad t ρ).kroneckerPower (Fin 2) -
        (1 : Matrix d d ℂ).kroneckerPower (Fin 2) := by
    ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.piKronecker_apply,
      Matrix.kroneckerPower_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine isPermInvariant_add (isPermInvariant_add (isPermInvariant_smul _
    (isPermInvariant_termHessian t ρ)) (isPermInvariant_smul _ ?_))
    (isPermInvariant_smul _ isPermInvariant_one)
  rw [hsym]
  exact isPermInvariant_sub (isPermInvariant_sub (fun π ↦ permMatrix_inv_conj_kroneckerPower π _)
    (fun π ↦ permMatrix_inv_conj_kroneckerPower π _))
    (fun π ↦ permMatrix_inv_conj_kroneckerPower π _)

theorem polyHomHessian_eq_polyHessian_of_homogeneous {P : InterleavedPoly d}
    (hconst : P.constTerm = 0) (hhom : ∀ t ∈ P.terms, t.m + 1 = P.maxDeg)
    (ρ : Matrix d d ℂ) : polyHomHessian P ρ = polyHessian P ρ := by
  rw [polyHomHessian_def, polyHessian_def, hconst, mul_zero, zero_mul, zero_smul, zero_add]
  congr 1; exact List.map_congr_left fun t ht ↦ by simp [termHomHessian_def, hhom t ht]

private lemma trace_listMap_sum_mul {ι α : Type*} [Fintype ι] (l : List α)
    (f : α → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    ((l.map f).sum * X).trace = (l.map fun a ↦ (f a * X).trace).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, Matrix.add_mul, Matrix.trace_add, ih]

/-- Second directional derivative of `evalTerm t` along `ρ + s • X` at `s = 0`. -/
theorem hasDerivAt2_evalTerm (t : InterleavedTerm d) (ρ X : Matrix d d ℂ) :
    HasDerivAt (fun s : ℝ ↦ (termGrad t (ρ + (s : ℂ) • X) * X).trace)
      ((termHessian t ρ * X.kroneckerPower (Fin 2)).trace) 0 := by
  rcases t with ⟨_ | m', c, mats⟩
  · have hconst : (fun s : ℝ ↦ (termGrad ⟨0, c, mats⟩ (ρ + (s : ℂ) • X) * X).trace) =
        fun _ : ℝ ↦ (termGrad ⟨0, c, mats⟩ ρ * X).trace :=
      funext fun s ↦ by simp [termGrad_def, finMatProd_zero]
    rw [hconst, termHessian_def]
    simp only [Nat.not_le_of_lt (by omega : 0 < 1), ↓reduceDIte, Matrix.zero_mul, Matrix.trace_zero]
    exact hasDerivAt_const (0 : ℝ) _
  · let t : InterleavedTerm d := ⟨m' + 1, c, mats⟩
    let K := symmetrizeKernel (termRawKernel t)
    have hK_perm : IsPermInvariant K := isPermInvariant_symmetrizeKernel _
    have hgrad_eq (s : ℝ) : (termGrad t (ρ + (s : ℂ) • X) * X).trace =
        (((m' + 2 : ℂ)) • firstMarginalKernel K (ρ + (s : ℂ) • X) * X).trace := by
      have h1 := hasDerivAt_evalTerm t (ρ + (s : ℂ) • X) X
      have h2 := hasDerivAt_trace_mul_kroneckerPower_add_smul hK_perm (ρ + (s : ℂ) • X) X
      rw [show (fun h : ℝ ↦ evalTerm t ((ρ + (s : ℂ) • X) + (h : ℂ) • X)) = fun h : ℝ ↦ (K *
          ((ρ + (s : ℂ) • X) + (h : ℂ) • X).kroneckerPower (Fin (m' + 2))).trace from funext
            fun h ↦ by dsimp [K]; rw [trace_symmetrizeKernel_mul_kroneckerPower,
              trace_termRawKernel_mul_kroneckerPower]] at h1
      simpa only [show ((t.m : ℂ) + 1) = (m' + 2 : ℂ) by dsimp [t]; push_cast; ring] using
        h1.unique h2
    change HasDerivAt (fun s : ℝ ↦ (termGrad t (ρ + (s : ℂ) • X) * X).trace)
      ((termHessian t ρ * X.kroneckerPower (Fin 2)).trace) 0
    simp_rw [hgrad_eq]
    rw [show termHessian t ρ = (((m' + 2) * (m' + 1) : ℕ) : ℂ) •
        marginalOfCard 2 (by omega : 2 ≤ m' + 2) K ρ from by
      rw [termHessian_def]; simp only [t, le_add_iff_nonneg_left, zero_le, ↓reduceDIte]; congr 1]
    exact hasDerivAt2_trace_mul_kroneckerPower m' hK_perm ρ X

/-- Second directional derivative of `evalPoly P` along `ρ + s • X` at `s = 0`. -/
theorem hasDerivAt2_evalPoly (P : InterleavedPoly d) (ρ X : Matrix d d ℂ) :
    HasDerivAt (fun s : ℝ ↦ (polyGrad P (ρ + (s : ℂ) • X) * X).trace)
      ((polyHessian P ρ * X.kroneckerPower (Fin 2)).trace) 0 := by
  simp_rw [polyGrad_def, polyHessian_def, trace_listMap_sum_mul]
  induction P.terms with
  | nil => simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]; exact (hasDerivAt2_evalTerm t ρ X).add ih

/-- First directional derivative of `evalPolyHom P` at `σ` in direction `X`. -/
def homDeriv1 (P : InterleavedPoly d) (σ X : Matrix d d ℂ) : ℂ :=
  P.constTerm * (P.maxDeg : ℂ) * σ.trace ^ (P.maxDeg - 1) * X.trace +
    (P.terms.map fun t ↦ (termGrad t σ * X).trace * σ.trace ^ (P.maxDeg - (t.m + 1)) +
      evalTerm t σ * ((P.maxDeg - (t.m + 1) : ℕ) : ℂ) *
        σ.trace ^ (P.maxDeg - (t.m + 1) - 1) * X.trace).sum

omit [DecidableEq d] in
private lemma hasDerivAt_trace_pow_at (ρ X : Matrix d d ℂ) (p : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (ρ + (t : ℂ) • X).trace ^ p)
      ((p : ℂ) * (ρ + (s : ℂ) • X).trace ^ (p - 1) * X.trace) s := by
  let g (t : ℝ) : ℂ := ρ.trace + (t : ℂ) * X.trace
  have hg : HasDerivAt g X.trace s := by
    simpa [g] using (((hasDerivAt_id s).ofReal_comp).mul_const X.trace).const_add ρ.trace
  rw [show (fun t : ℝ ↦ (ρ + (t : ℂ) • X).trace ^ p) = fun t ↦ g t ^ p from
      funext fun t ↦ by simp [g, Matrix.trace_add, Matrix.trace_smul],
    show (ρ + (s : ℂ) • X).trace = g s by simp [g, Matrix.trace_add, Matrix.trace_smul]]
  exact hg.fun_pow p

private lemma hasDerivAt_evalPolyHom_at (P : InterleavedPoly d) (ρ X : Matrix d d ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ evalPolyHom P (ρ + (t : ℂ) • X))
      (homDeriv1 P (ρ + (s : ℂ) • X) X) s := by
  have hev_t (t : InterleavedTerm d) : HasDerivAt (fun u : ℝ ↦ evalTerm t (ρ + (u : ℂ) • X))
      ((termGrad t (ρ + (s : ℂ) • X) * X).trace) s :=
    hasDerivAt_shift_matrix (evalTerm t) (hasDerivAt_evalTerm t (ρ + (s : ℂ) • X) X)
  have hconst : HasDerivAt (fun u : ℝ ↦ P.constTerm * (ρ + (u : ℂ) • X).trace ^ P.maxDeg)
      (P.constTerm * (P.maxDeg : ℂ) * (ρ + (s : ℂ) • X).trace ^ (P.maxDeg - 1) * X.trace) s := by
    convert (hasDerivAt_trace_pow_at ρ X P.maxDeg s).const_mul P.constTerm using 1; ring
  have hterms : HasDerivAt (fun u : ℝ ↦ (P.terms.map fun t ↦ evalTerm t (ρ + (u : ℂ) • X) *
        (ρ + (u : ℂ) • X).trace ^ (P.maxDeg - (t.m + 1))).sum) ((P.terms.map fun t ↦
          (termGrad t (ρ + (s : ℂ) • X) * X).trace * (ρ + (s : ℂ) • X).trace ^ (P.maxDeg -
            (t.m + 1)) + evalTerm t (ρ + (s : ℂ) • X) * ((P.maxDeg - (t.m + 1) : ℕ) : ℂ) *
            (ρ + (s : ℂ) • X).trace ^ (P.maxDeg - (t.m + 1) - 1) * X.trace).sum) s := by
    induction P.terms with
    | nil => simpa using hasDerivAt_const s (0 : ℂ)
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      convert ((hev_t t).mul (hasDerivAt_trace_pow_at ρ X (P.maxDeg - (t.m + 1)) s)).add ih using 2
      ring
  exact hconst.add hterms

/-- Second directional derivative of `evalPolyHom P` along `ρ + s • X` at `s = 0`. -/
theorem hasDerivAt2_evalPolyHom (P : InterleavedPoly d) (ρ X : Matrix d d ℂ) :
    HasDerivAt (fun s : ℝ ↦ homDeriv1 P (ρ + (s : ℂ) • X) X)
      ((polyHomHessian P ρ * X.kroneckerPower (Fin 2)).trace) 0 := by
  have hkr_one : ((1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) * X.kroneckerPower (Fin 2)).trace =
      X.trace ^ 2 := by
    rw [Matrix.one_mul, kroneckerPower_eq_piKronecker, Matrix.trace_piKronecker,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hkr_swap (A : Matrix d d ℂ) : ((Matrix.piKronecker ![A, 1] + Matrix.piKronecker ![1, A]) *
      X.kroneckerPower (Fin 2)).trace = 2 * (A * X).trace * X.trace := by
    rw [Matrix.add_mul, Matrix.trace_add, kroneckerPower_eq_piKronecker, Matrix.piKronecker_mul,
      Matrix.piKronecker_mul, Matrix.trace_piKronecker, Matrix.trace_piKronecker,
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_mul]; ring
  have hconst : HasDerivAt (fun s : ℝ ↦ P.constTerm * (P.maxDeg : ℂ) * (ρ +
      (s : ℂ) • X).trace ^ (P.maxDeg - 1) * X.trace) ((((((P.maxDeg * (P.maxDeg - 1) : ℕ) : ℂ) *
        P.constTerm * ρ.trace ^ (P.maxDeg - 2)) • (1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ)) *
          X.kroneckerPower (Fin 2)).trace) 0 := by
    have hd := ((hasDerivAt_trace_pow_at ρ X (P.maxDeg - 1) 0).const_mul
      (P.constTerm * (P.maxDeg : ℂ))).mul_const X.trace
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at hd; convert hd using 1
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hkr_one, Nat.sub_sub P.maxDeg 1 1]
    push_cast; ring
  have hterms : HasDerivAt (fun s : ℝ ↦ (P.terms.map fun t ↦ (termGrad t (ρ + (s : ℂ) • X) *
      X).trace * (ρ + (s : ℂ) • X).trace ^ (P.maxDeg - (t.m + 1)) + evalTerm t (ρ + (s : ℂ) • X) *
        ((P.maxDeg - (t.m + 1) : ℕ) : ℂ) * (ρ + (s : ℂ) • X).trace ^ (P.maxDeg - (t.m + 1) - 1) *
          X.trace).sum) ((P.terms.map fun t ↦ (termHomHessian P.maxDeg t ρ *
            X.kroneckerPower (Fin 2)).trace).sum) 0 := by
    induction P.terms with
    | nil => simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := (hasDerivAt2_evalTerm t ρ X).mul
        (hasDerivAt_trace_pow_at ρ X (P.maxDeg - (t.m + 1)) 0)
      have h2 := (((hasDerivAt_evalTerm t ρ X).mul_const ((P.maxDeg - (t.m + 1) : ℕ) : ℂ)).mul
        (hasDerivAt_trace_pow_at ρ X (P.maxDeg - (t.m + 1) - 1) 0)).mul_const X.trace
      simp only [Complex.ofReal_zero, zero_smul, add_zero] at h1 h2
      convert (h1.add h2).add ih using 2
      rw [termHomHessian_def, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hkr_swap, hkr_one,
        Nat.sub_sub (P.maxDeg - (t.m + 1)) 1 1]; push_cast; ring
  rw [polyHomHessian_def, Matrix.add_mul, Matrix.trace_add, trace_listMap_sum_mul]
  exact hconst.add hterms

private lemma hasDerivAt2_im_eq_zero {g g1 : ℝ → ℂ} {g2 : ℂ} (hg_im : ∀ s : ℝ, (g s).im = 0)
    (h1 : ∀ s : ℝ, HasDerivAt g (g1 s) s) (h2 : HasDerivAt g1 g2 0) : g2.im = 0 := by
  have hg1_im (s : ℝ) : (g1 s).im = 0 := by
    have hd := (Complex.imCLM.hasFDerivAt.comp s (h1 s).hasFDerivAt).hasDerivAt
    rw [show ⇑Complex.imCLM ∘ g = fun _ : ℝ ↦ (0 : ℝ) from funext hg_im] at hd
    simpa using hd.unique (hasDerivAt_const s (0 : ℝ))
  have hd2 := (Complex.imCLM.hasFDerivAt.comp (0 : ℝ) h2.hasFDerivAt).hasDerivAt
  rw [show ⇑Complex.imCLM ∘ g1 = fun _ : ℝ ↦ (0 : ℝ) from funext hg1_im] at hd2
  simpa using hd2.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

theorem isHermitian_polyHessian_of_isRealOnHermitian {P : InterleavedPoly d}
    (hP : P.IsRealOnHermitian) {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    (polyHessian P ρ).IsHermitian :=
  isHermitian_of_isPermInvariant_of_forall_trace_im_eq_zero (isPermInvariant_polyHessian P ρ)
    fun X hX ↦ hasDerivAt2_im_eq_zero (fun s ↦ evalPoly_im_eq_zero hP
      (hρ.add (ofReal_smul_eq_complex_smul s X ▸ hX.smul (IsSelfAdjoint.all s))))
      (fun s ↦ hasDerivAt_shift_matrix (evalPoly P) (hasDerivAt_evalPoly P (ρ + (s : ℂ) • X) X))
      (hasDerivAt2_evalPoly P ρ X)

theorem isHermitian_polyHomHessian_of_isRealOnHermitian {P : InterleavedPoly d}
    (hP : P.IsRealOnHermitian) {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    (polyHomHessian P ρ).IsHermitian :=
  isHermitian_of_isPermInvariant_of_forall_trace_im_eq_zero (isPermInvariant_polyHomHessian P ρ)
    fun X hX ↦ hasDerivAt2_im_eq_zero
      (fun s ↦ Complex.conj_eq_iff_im.mp (evalPolyHom_star_eq (σ := ρ + (s : ℂ) • X) hP
        (hρ.add (ofReal_smul_eq_complex_smul s X ▸ hX.smul (IsSelfAdjoint.all s)))))
      (hasDerivAt_evalPolyHom_at P ρ X) (hasDerivAt2_evalPolyHom P ρ X)

/-- **Appendix C Hessian–marginal identity (homogenized)**: for any `P` real on Hermitian
matrices with `2 ≤ P.maxDeg` and any Hermitian `ρ`,
`polyHomHessian P ρ = k(k-1) marginalOfCard 2 _ (genericSymKernel P) ρ`. -/
theorem polyHomHessian_eq_mul_marginalOfCard_two {P : InterleavedPoly d} (hk2 : 2 ≤ P.maxDeg)
    (hP : P.IsRealOnHermitian) {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    polyHomHessian P ρ = ((P.maxDeg * (P.maxDeg - 1) : ℕ) : ℂ) •
      marginalOfCard 2 hk2 (genericSymKernel P) ρ := by
  rcases P with ⟨c₀, _ | _ | m, terms, deg_le⟩
  · simp at hk2
  · simp at hk2
  · let P : InterleavedPoly d := ⟨c₀, m + 2, terms, deg_le⟩
    have hM_herm : (((((m + 2) * (m + 1) : ℕ) : ℂ)) •
        marginalOfCard 2 hk2 (genericSymKernel P) ρ).IsHermitian := by
      rw [show ((((m + 2) * (m + 1) : ℕ) : ℂ)) = ((((m + 2) * (m + 1) : ℕ) : ℝ) : ℂ) by
          push_cast; rfl, ← ofReal_smul_eq_complex_smul]
      exact (isHermitian_marginalOfCard 2 hk2 (isHermitian_genericSymKernel P) hρ).smul
        (IsSelfAdjoint.all _)
    refine polyHessian_unique (isPermInvariant_polyHomHessian P ρ)
      (isPermInvariant_smul _ (isPermInvariant_marginalOfCard 2 hk2
        (isPermInvariant_genericSymKernel P) ρ))
      (isHermitian_polyHomHessian_of_isRealOnHermitian hP hρ) hM_herm fun X hX ↦ ?_
    have hd2 := hasDerivAt2_trace_mul_kroneckerPower m (isPermInvariant_genericSymKernel P) ρ X
    have hderiv1 (s : ℝ) : ((m + 2 : ℂ) • firstMarginalKernel (genericSymKernel P)
        (ρ + (s : ℂ) • X) * X).trace = homDeriv1 P (ρ + (s : ℂ) • X) X := by
      have h1 := hasDerivAt_trace_mul_kroneckerPower_at (m := m + 1)
        (isPermInvariant_genericSymKernel P) ρ X s
      rw [show (fun t : ℝ ↦ (genericSymKernel P *
            (ρ + (t : ℂ) • X).kroneckerPower (Fin (m + 1 + 1))).trace) =
          fun t : ℝ ↦ evalPolyHom P (ρ + (t : ℂ) • X) from funext fun t ↦
            trace_genericSymKernel_mul_kroneckerPower hP
              (hρ.add (ofReal_smul_eq_complex_smul t X ▸ hX.smul (IsSelfAdjoint.all t)))] at h1
      simpa only [Nat.cast_add, Nat.cast_one, show ((m : ℂ) + 1 + 1) = (m + 2 : ℂ) by ring] using
        h1.unique (hasDerivAt_evalPolyHom_at P ρ X s)
    simp_rw [hderiv1] at hd2; exact (hasDerivAt2_evalPolyHom P ρ X).unique hd2

/-- **Appendix C Hessian–marginal identity (homogeneous case)**: for homogeneous `P` real on
Hermitian matrices (`2 ≤ P.maxDeg`),
`polyHessian P ρ = k(k-1) marginalOfCard 2 _ (genericSymKernel P) ρ`. -/
theorem polyHessian_eq_mul_marginalOfCard_two_of_homogeneous {P : InterleavedPoly d}
    (hk2 : 2 ≤ P.maxDeg) (hP : P.IsRealOnHermitian) (hconst : P.constTerm = 0)
    (hhom : ∀ t ∈ P.terms, t.m + 1 = P.maxDeg) {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    polyHessian P ρ = ((P.maxDeg * (P.maxDeg - 1) : ℕ) : ℂ) •
      marginalOfCard 2 hk2 (genericSymKernel P) ρ := by
  rw [← polyHomHessian_eq_polyHessian_of_homogeneous hconst hhom ρ]
  exact polyHomHessian_eq_mul_marginalOfCard_two hk2 hP hρ

private lemma qVar_hoeffdingProj_two_eq_marginalOfCard {k : ℕ} (hk2 : 2 ≤ k)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK_herm : K.IsHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) {c₁ : ℝ}
    (h1 : marginalOfCard 1 (by omega) K ρ = (c₁ : ℂ) • (1 : Matrix (Fin 1 → d) (Fin 1 → d) ℂ)) :
    qVar (ρ.kroneckerPower (Fin 2)) (hoeffdingProj 2 hk2 K ρ) =
      qVar (ρ.kroneckerPower (Fin 2)) (marginalOfCard 2 hk2 K ρ) := by
  classical
  let R := ∑ A ∈ (Finset.univ : Finset (Fin 2)).powerset.erase Finset.univ,
    if hA : A.card ≤ k then (-1 : ℂ) ^ (2 - A.card) • liftMarg K ρ A hA else 0
  have hR_scalar : ∃ r₂ : ℝ, R = (r₂ : ℂ) • (1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) := by
    refine Finset.sum_induction _ (fun M : Matrix (Fin 2 → d) (Fin 2 → d) ℂ ↦
        ∃ r : ℝ, M = (r : ℂ) • (1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ))
      (fun _ _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ ⟨r₁ + r₂, by push_cast; rw [add_smul, hr₁, hr₂]⟩)
      ⟨0, by simp⟩ fun A hA ↦ ?_
    have hlt : A.card < 2 := by
      simpa using Finset.card_lt_card
        (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, (Finset.mem_erase.mp hA).1⟩)
    have hAc : A.card ≤ k := by omega
    simp only [hAc, ↓reduceDIte, liftMarg_def]
    rcases (by omega : A.card = 0 ∨ A.card = 1) with hcard | hcard
    · have hm0 : marginalOfCard A.card hAc K ρ =
          (qExpect (ρ.kroneckerPower (Fin k)) K : ℂ) • 1 := by
        generalize A.card = N at hAc hcard ⊢; subst hcard; exact marginalOfCard_zero hK_herm
          hρ.isHermitian
      rw [hm0, liftSubset_smul, liftSubset_one, smul_smul]
      exact ⟨(-1 : ℝ) ^ (2 - A.card) * qExpect (ρ.kroneckerPower (Fin k)) K, by push_cast; rfl⟩
    · have hm1 : marginalOfCard A.card hAc K ρ = (c₁ : ℂ) • 1 := by
        generalize A.card = N at hAc hcard ⊢; subst hcard; exact h1
      rw [hm1, liftSubset_smul, liftSubset_one, smul_smul]
      exact ⟨(-1 : ℝ) ^ (2 - A.card) * c₁, by push_cast; rfl⟩
  obtain ⟨r₂, hr₂⟩ := hR_scalar
  have hsplit : hoeffdingProj 2 hk2 K ρ = marginalOfCard 2 hk2 K ρ + R := by
    have hex := Finset.add_sum_erase ((Finset.univ : Finset (Fin 2)).powerset)
      (fun A : Finset (Fin 2) ↦ if hA : A.card ≤ k then
        (-1 : ℂ) ^ ((Finset.univ : Finset (Fin 2)).card - A.card) • liftMarg K ρ A hA else 0)
      (Finset.mem_powerset.mpr (Finset.subset_univ Finset.univ))
    have hu : (if hA : (Finset.univ : Finset (Fin 2)).card ≤ k then
        (-1 : ℂ) ^ ((Finset.univ : Finset (Fin 2)).card - (Finset.univ : Finset (Fin 2)).card) •
          liftMarg K ρ Finset.univ hA else 0) = marginalOfCard 2 hk2 K ρ := by
      have hk2' : (Finset.univ : Finset (Fin 2)).card ≤ k := by simp; omega
      simp only [hk2', ↓reduceDIte, Nat.sub_self, pow_zero, one_smul]
      exact liftMarg_univ hk2' hk2 K ρ
    rw [hoeffdingProj_def, hoeffdingTerm_def, ← hex, hu]; congr 1
  rw [hsplit, hr₂, ← ofReal_smul_eq_complex_smul,
    qVar_add_smul_one (kroneckerPower_isDensityMatrix hρ).trace]

private lemma choose_two_real (n : ℕ) : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h2 := (Nat.descFactorial_eq_factorial_mul_choose n 2).symm
  rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two, mul_comm] at h2
  have h2r : (2 : ℝ) * (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rcases n with _ | n; · simp at h2 ⊢
    have := congrArg (Nat.cast (R := ℝ)) h2; push_cast at this ⊢; linarith
  linarith

/-- Homogenized second-order degenerate variance expansion (`O(1/n^3)` remainder). -/
theorem qVar_permInvariant_degenerate_second_order_hom [Nonempty d]
    {P : InterleavedPoly d} (hk2 : 2 ≤ P.maxDeg) (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    (hgrad : ∃ c₁ : ℝ, polyGrad P ρ = (c₁ : ℂ) • 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, P.maxDeg ≤ n → ∀ O_n : Matrix (Fin n → d) (Fin n → d) ℂ,
      O_n.IsHermitian → IsPermInvariant O_n → (∀ σ : Matrix d d ℂ, σ.IsDensityMatrix →
        qExpect (σ.kroneckerPower (Fin n)) O_n = RCLike.re (evalPoly P σ)) →
      |qVar (ρ.kroneckerPower (Fin n)) O_n - (1 / (2 * (n : ℝ) ^ 2)) *
        qVar (ρ.kroneckerPower (Fin 2)) (polyHomHessian P ρ)| ≤ C / (n : ℝ) ^ 3 := by
  obtain ⟨c₁, hc₁⟩ := hgrad; have hdeg : P.maxDeg = (P.maxDeg - 1) + 1 := by omega
  let K := genericSymKernel P
  have hK_herm := isHermitian_genericSymKernel P; have hK_perm := isPermInvariant_genericSymKernel P
  have hm := firstMarginalKernel_genericSymKernel hdeg hP hρ.isHermitian hρ.trace
  have hc_shift : polyPaddingShift P ρ = ((polyPaddingShift P ρ).re : ℂ) :=
    Complex.ext rfl (polyPaddingShift_im_eq_zero hdeg hP hρ.isHermitian hρ.trace)
  let c1' : ℝ := (c₁ + (polyPaddingShift P ρ).re) / (P.maxDeg : ℝ)
  have hmarg1_d : firstMarginalKernel (hdeg ▸ K) ρ = (c1' : ℂ) • 1 := by
    have h1 : (P.maxDeg : ℂ) • firstMarginalKernel (hdeg ▸ K) ρ =
        ((c₁ + (polyPaddingShift P ρ).re : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
      rw [show (P.maxDeg : ℂ) = (P.maxDeg - 1 : ℕ) + 1 by exact_mod_cast hdeg, hm, hc₁, hc_shift,
        ← add_smul]; push_cast; rfl
    have hne : (P.maxDeg : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc firstMarginalKernel (hdeg ▸ K) ρ = (P.maxDeg : ℂ)⁻¹ • ((P.maxDeg : ℂ) •
          firstMarginalKernel (hdeg ▸ K) ρ) := (inv_smul_smul₀ hne _).symm
      _ = (P.maxDeg : ℂ)⁻¹ • (((c₁ + (polyPaddingShift P ρ).re : ℝ) : ℂ) •
          (1 : Matrix d d ℂ)) := congrArg _ h1
      _ = (c1' : ℂ) • 1 := by rw [smul_smul]; congr 1; simp [c1', div_eq_inv_mul]
  have hp1_zero : qVar (ρ.kroneckerPower (Fin 1)) (hoeffdingProj 1 (by omega) K ρ) = 0 := by
    rw [hoeffdingProj_one hdeg hK_herm hρ.isHermitian, hmarg1_d, ← sub_smul,
      submatrix_funZero_smul_one, show ((c1' : ℂ) - (qExpect (ρ.kroneckerPower (Fin P.maxDeg)) K :
        ℂ)) = ((c1' - qExpect (ρ.kroneckerPower (Fin P.maxDeg)) K : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_smul_eq_complex_smul]
    exact qVar_eq_zero_of_eq_smul_one (kroneckerPower_isDensityMatrix hρ).trace rfl
  have hp2_eq := qVar_hoeffdingProj_two_eq_marginalOfCard hk2 hK_herm hρ
    (by rw [marginalOfCard_one hdeg K ρ, hmarg1_d, submatrix_funZero_smul_one])
  have hhess : qVar (ρ.kroneckerPower (Fin 2)) (polyHomHessian P ρ) =
      ((P.maxDeg * (P.maxDeg - 1) : ℕ) : ℝ) ^ 2 *
        qVar (ρ.kroneckerPower (Fin 2)) (marginalOfCard 2 hk2 K ρ) := by
    rw [polyHomHessian_eq_mul_marginalOfCard_two hk2 hP hρ.isHermitian, show (((P.maxDeg *
      (P.maxDeg - 1) : ℕ) : ℂ)) = ((((P.maxDeg * (P.maxDeg - 1) : ℕ) : ℝ) : ℂ)) by push_cast; rfl,
      ← ofReal_smul_eq_complex_smul, qVar_smul_real]
  let V2 := qVar (ρ.kroneckerPower (Fin 2)) (polyHomHessian P ρ)
  have hV2 := qVar_nonneg (kroneckerPower_isDensityMatrix hρ)
    (isHermitian_polyHomHessian_of_isRealOnHermitian hP hρ.isHermitian)
  let C3 : ℝ := ∑ r ∈ Finset.Icc 3 P.maxDeg, if hr : r ≤ P.maxDeg then
      ((3 : ℝ) ^ 3 * (Nat.factorial r : ℝ) * (Nat.choose P.maxDeg r : ℝ) ^ 2) *
        qVar (ρ.kroneckerPower (Fin r)) (hoeffdingProj r hr K ρ) else 0
  refine ⟨V2 + C3, add_nonneg hV2
    (sum_Icc_hoeffdingProj_mul_nonneg P.maxDeg 3 _ (fun _ ↦ by positivity) hK_herm hρ),
    fun n hn O_n hO_herm hO_perm hO_unb ↦ ?_⟩
  rw [eq_uStat_of_isPermInvariant_of_unbiased_qExpect hn (fun σ ↦ RCLike.re (evalPoly P σ))
    hK_herm hK_perm (fun _ hσ ↦ qExpect_genericSymKernel hP hσ.isHermitian hσ.trace)
    hO_herm hO_perm hO_unb, qVar_uStat_eq_sum_hoeffdingProj (by omega) hn hK_perm hK_herm hρ,
    show Finset.Icc 1 P.maxDeg = insert 1 (insert 2 (Finset.Icc 3 P.maxDeg)) from by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp only [show (1 : ℕ) ≤ P.maxDeg by omega, hk2, ↓reduceDIte]
  rw [hp1_zero, mul_zero, zero_add, hp2_eq]
  have hk_choose2 : (Nat.choose P.maxDeg 2 : ℝ) = (P.maxDeg * (P.maxDeg - 1) : ℕ) / 2 := by
    rw [choose_two_real P.maxDeg, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ P.maxDeg)]; simp
  have hn2 : 2 ≤ n := hk2.trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [show ((Nat.choose P.maxDeg 2 : ℝ) ^ 2 / (Nat.choose n 2 : ℝ)) * qVar (ρ.kroneckerPower
      (Fin 2)) (marginalOfCard 2 hk2 K ρ) = (1 / (2 * (n : ℝ) * ((n : ℝ) - 1))) * V2 from by
        dsimp [V2]; rw [hk_choose2, choose_two_real n, hhess]; field_simp [hn_pos.ne', hn1_pos.ne'],
    add_sub_right_comm, show (1 / (2 * (n : ℝ) * ((n : ℝ) - 1))) * V2 -
        (1 / (2 * (n : ℝ) ^ 2)) * V2 =
      (1 / (2 * (n : ℝ) * ((n : ℝ) - 1)) - 1 / (2 * (n : ℝ) ^ 2)) * V2 from by ring]
  have hdiff_nn : 0 ≤ (1 / (2 * (n : ℝ) * ((n : ℝ) - 1)) - 1 / (2 * (n : ℝ) ^ 2)) * V2 :=
    mul_nonneg (sub_nonneg.mpr <| (one_div_le_one_div (by positivity) (by positivity)).mpr <|
      by nlinarith) hV2
  rw [abs_of_nonneg (add_nonneg hdiff_nn
    (sum_Icc_hoeffdingProj_mul_nonneg P.maxDeg 3 _ (fun _ ↦ by positivity) hK_herm hρ)), add_div]
  refine add_le_add ?_ (sum_Icc_hoeffdingProj_le (m := 3) (by omega) hn hK_herm hρ)
  have hcoeff_le : 1 / (2 * (n : ℝ) * ((n : ℝ) - 1)) - 1 / (2 * (n : ℝ) ^ 2) ≤ 1 / (n : ℝ) ^ 3 := by
    rw [show 1 / (2 * (n : ℝ) * ((n : ℝ) - 1)) - 1 / (2 * (n : ℝ) ^ 2) =
        1 / (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1)) from by field_simp [hn_pos.ne', hn1_pos.ne']; ring,
      one_div_le_one_div (by positivity) (by positivity)]
    nlinarith [sq_nonneg (n : ℝ)]
  calc (1 / (2 * (n : ℝ) * ((n : ℝ) - 1)) - 1 / (2 * (n : ℝ) ^ 2)) * V2
      ≤ (1 / (n : ℝ) ^ 3) * V2 := mul_le_mul_of_nonneg_right hcoeff_le hV2
    _ = V2 / (n : ℝ) ^ 3 := by ring

/-- **Repaired Corollary**: for a homogeneous real-on-Hermitian
polynomial `P` (`2 ≤ P.maxDeg`) with first-order degeneracy `∇f(ρ) = c₁ I`, any unbiased
permutation-invariant `n`-copy Hermitian estimator `O_n` satisfies
`Var_{ρ^{⊗ n}}(O_n) = (2 n^2)⁻¹ Var_{ρ^{⊗ 2}}(∇^2 f(ρ)) + O(n⁻³)`. -/
theorem qVar_permInvariant_degenerate_second_order [Nonempty d]
    {P : InterleavedPoly d} (hk2 : 2 ≤ P.maxDeg) (hP : P.IsRealOnHermitian)
    (hconst : P.constTerm = 0) (hhom : ∀ t ∈ P.terms, t.m + 1 = P.maxDeg)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    (hgrad : ∃ c₁ : ℝ, polyGrad P ρ = (c₁ : ℂ) • 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, P.maxDeg ≤ n → ∀ O_n : Matrix (Fin n → d) (Fin n → d) ℂ,
      O_n.IsHermitian → IsPermInvariant O_n → (∀ σ : Matrix d d ℂ, σ.IsDensityMatrix →
        qExpect (σ.kroneckerPower (Fin n)) O_n = RCLike.re (evalPoly P σ)) →
      |qVar (ρ.kroneckerPower (Fin n)) O_n -
        (1 / (2 * (n : ℝ) ^ 2)) * qVar (ρ.kroneckerPower (Fin 2)) (polyHessian P ρ)| ≤
        C / (n : ℝ) ^ 3 := by
  simpa only [polyHomHessian_eq_polyHessian_of_homogeneous hconst hhom ρ] using
    qVar_permInvariant_degenerate_second_order_hom hk2 hP hρ hgrad

/-- Asymptotic `n^2`-scaled second-order variance limit for first-order degenerate homogeneous
polynomial functionals. -/
theorem tendsto_sq_mul_qVar_permInvariant_degenerate [Nonempty d]
    {P : InterleavedPoly d} (hk2 : 2 ≤ P.maxDeg) (hP : P.IsRealOnHermitian)
    (hconst : P.constTerm = 0) (hhom : ∀ t ∈ P.terms, t.m + 1 = P.maxDeg)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) (hgrad : ∃ c₁ : ℝ, polyGrad P ρ = (c₁ : ℂ) • 1)
    (O : (n : ℕ) → Matrix (Fin n → d) (Fin n → d) ℂ) (hO_herm : ∀ n, P.maxDeg ≤ n →
      (O n).IsHermitian) (hO_perm : ∀ n, P.maxDeg ≤ n → IsPermInvariant (O n))
    (hO_unb : ∀ n, P.maxDeg ≤ n → ∀ σ : Matrix d d ℂ, σ.IsDensityMatrix →
      qExpect (σ.kroneckerPower (Fin n)) (O n) = RCLike.re (evalPoly P σ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * qVar (ρ.kroneckerPower (Fin n)) (O n)) atTop
      (𝓝 ((1 / 2 : ℝ) * qVar (ρ.kroneckerPower (Fin 2)) (polyHessian P ρ))) := by
  obtain ⟨C, _, hle⟩ := qVar_permInvariant_degenerate_second_order hk2 hP hconst hhom hρ hgrad
  refine tendsto_pow_mul_of_abs_sub_le (C := C) (r := 2) (N := P.maxDeg) fun n hn ↦ ?_
  have hn' : P.maxDeg ≤ n := (le_max_left _ _).trans hn
  convert hle n hn' (O n) (hO_herm n hn') (hO_perm n hn') (hO_unb n hn') using 2; ring

private lemma tendsto_pow_div_descFactorial (r : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ r / (Nat.descFactorial n r : ℝ)) atTop (𝓝 1) := by
  have hprod : Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      simp_rw [Finset.prod_range_succ]
      simpa using ih.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat (r : ℝ)))
  have heq : (fun n : ℕ ↦ (n : ℝ) ^ r / (Nat.descFactorial n r : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ (∏ i ∈ Finset.range r, (1 - (i : ℝ) / (n : ℝ)))⁻¹ := by
    refine eventually_atTop.mpr ⟨max r 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by have := (le_max_right r 1).trans hn; omega)
    have hdesc : (Nat.descFactorial n r : ℝ) / (n : ℝ) ^ r =
        ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (n : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      conv_lhs => rhs; rw [← Finset.card_range r, ← Finset.prod_const (b := (n : ℝ))]
      rw [← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Nat.cast_sub ((Finset.mem_range.mp hi).le.trans ((le_max_left r 1).trans hn)),
        sub_div, div_self hn_pos.ne']
    dsimp only; rw [← hdesc, inv_div]
  simpa using (hprod.inv₀ one_ne_zero).congr' heq.symm

/-- **Appendix C `r`-th order degenerate variance hierarchy** (`main.tex` line 2193):
if all Hoeffding projections of orders `1 ≤ i < r` have zero variance in `ρ^{⊗ i}`, then
`n^r Var_{ρ^{⊗ n}}(U_{n, k}) → binom(k, r)^2 r! Var_{ρ^{⊗ r}}(H_{k, r}^{sym})`. -/
theorem qVar_uStat_degenerate_higher_order {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK_perm : IsPermInvariant K)
    (hK_herm : K.IsHermitian) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    (hdeg : ∀ (i : ℕ) (hi : i ∈ Finset.Ico 1 r), qVar (ρ.kroneckerPower (Fin i))
      (hoeffdingProj i (le_trans (Nat.le_of_lt (Finset.mem_Ico.mp hi).2) hrk) K ρ) = 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ r * qVar (ρ.kroneckerPower (Fin n)) (uStat n K)) atTop
      (𝓝 (((Nat.choose k r : ℝ) ^ 2 * (Nat.factorial r : ℝ)) *
        qVar (ρ.kroneckerPower (Fin r)) (hoeffdingProj r hrk K ρ))) := by
  let V_r := qVar (ρ.kroneckerPower (Fin r)) (hoeffdingProj r hrk K ρ)
  let C : ℝ := ∑ s ∈ Finset.Icc (r + 1) k, if hs : s ≤ k then
      (((r + 1 : ℝ) ^ (r + 1) * (Nat.factorial s : ℝ)) * (Nat.choose k s : ℝ) ^ 2) *
        qVar (ρ.kroneckerPower (Fin s)) (hoeffdingProj s hs K ρ) else 0
  let lead (n : ℕ) : ℝ := ((Nat.choose k r : ℝ) ^ 2 * (Nat.factorial r : ℝ)) *
      ((n : ℝ) ^ r / (Nat.descFactorial n r : ℝ)) * V_r
  let rem (n : ℕ) : ℝ := (n : ℝ) ^ r * ∑ s ∈ Finset.Icc (r + 1) k, if hs : s ≤ k then
      ((Nat.choose k s : ℝ) ^ 2 / (Nat.choose n s : ℝ)) *
        qVar (ρ.kroneckerPower (Fin s)) (hoeffdingProj s hs K ρ) else 0
  have heq : (fun n : ℕ ↦ (n : ℝ) ^ r * qVar (ρ.kroneckerPower (Fin n)) (uStat n K)) =ᶠ[atTop]
      fun n : ℕ ↦ lead n + rem n := by
    refine eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩
    dsimp only; rw [qVar_uStat_eq_sum_hoeffdingProj (hr1.trans hrk) hn hK_perm hK_herm hρ,
      show Finset.Icc 1 k = Finset.Ico 1 r ∪ insert r (Finset.Icc (r + 1) k) from by
        ext s; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico,
          Finset.mem_insert]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc] at hs1 hs2; omega),
      Finset.sum_insert (by simp)]
    have hzero : (∑ i ∈ Finset.Ico 1 r, if hi : i ≤ k then
        ((Nat.choose k i : ℝ) ^ 2 / (Nat.choose n i : ℝ)) *
          qVar (ρ.kroneckerPower (Fin i)) (hoeffdingProj i hi K ρ) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hik : i ≤ k := le_trans (Nat.le_of_lt (Finset.mem_Ico.mp hi).2) hrk
        simp only [hik, ↓reduceDIte, hdeg i hi, mul_zero]
    have hlead_n : (n : ℝ) ^ r * (((Nat.choose k r : ℝ) ^ 2 / (Nat.choose n r : ℝ)) * V_r) =
        lead n := by
      have hdesc : (Nat.descFactorial n r : ℝ) = (Nat.factorial r : ℝ) * (Nat.choose n r : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n r
      dsimp [lead]; rw [hdesc]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r),
        Nat.cast_ne_zero.mpr (Nat.choose_pos (hrk.trans hn)).ne']
    simp only [hrk, ↓reduceDIte, hzero, zero_add, mul_add]; rw [hlead_n]
  have hlead_lim : Tendsto lead atTop
      (𝓝 (((Nat.choose k r : ℝ) ^ 2 * (Nat.factorial r : ℝ)) * V_r)) := by
    simpa [lead] using ((tendsto_pow_div_descFactorial r).const_mul
      ((Nat.choose k r : ℝ) ^ 2 * (Nat.factorial r : ℝ))).mul_const V_r
  have hrem_lim : Tendsto rem atTop (𝓝 0) := by
    have hbound : ∀ᶠ n : ℕ in atTop, 0 ≤ rem n ∧ rem n ≤ C / (n : ℝ) := by
      refine eventually_atTop.mpr ⟨max k 1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by have := (le_max_right k 1).trans hn; omega)
      refine ⟨mul_nonneg (pow_nonneg hn_pos.le r)
        (sum_Icc_hoeffdingProj_mul_nonneg k (r + 1) _ (fun _ ↦ by positivity) hK_herm hρ), ?_⟩
      have hrem := mul_le_mul_of_nonneg_left
        (sum_Icc_hoeffdingProj_le (m := r + 1) (by omega) ((le_max_left k 1).trans hn) hK_herm hρ)
        (pow_nonneg hn_pos.le r)
      refine hrem.trans_eq ?_; dsimp [C]; push_cast; rw [pow_succ]; field_simp [hn_pos.ne']; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat C) (hbound.mono fun _ h ↦ h.1)
      (hbound.mono fun _ h ↦ h.2)
  simpa using (hlead_lim.add hrem_lim).congr' heq.symm

end AppendixCHessianAndHierarchy

end Papers.arxiv_2609_08745
