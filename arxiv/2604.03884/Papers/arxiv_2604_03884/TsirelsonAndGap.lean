module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianrun Zhao, Nengkun Yu, "Formalizing CHSH
   Rigidity in Lean 4", arXiv:2604.03884, https://arxiv.org/abs/2604.03884. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03884.Defs

import CslibFrontier.Foundations.Analysis.InnerProductSpace.CHSH
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Literature Gap, Tsirelson's Bound, and Anticommutator Estimates (`arXiv:2604.03884`)

This module formalizes:
1. Section 2 of `main.tex` (`arXiv:2604.03884`): the concrete two-dimensional counterexample to the
   anticommutation claim `{X'_B, Z'_B} = 0` under the kernel-`+1` convention for `M / |M|`
   (`B₀ = B₁ = σ_z`), together with the bias upper bound `β(S) ≤ 2` whenever `B₀ = B₁`.
2. Section 3.2 of `main.tex`: Tsirelson's operator sum-of-squares identity
   `2√2 I - CHSH = (1/√2)(P² + Q²)` and Tsirelson's bound `β(S) ≤ 2√2` (via
   `chsh_re_inner_le` from `CslibFrontier.Foundations.Analysis.InnerProductSpace.CHSH`).
3. Section 4 of `main.tex`: the near-optimal sum-of-squares estimates (via `chsh_rigidity` from
   `CslibFrontier.Foundations.Analysis.InnerProductSpace.CHSH`) and the Alice/Bob anticommutator
   bounds both in sharp form and with the paper's constant `c = 128√2`.

## Main definitions

* `Papers.arxiv_2604_03884.signKernelOne`: spectral sign operator `M / |M|` acting as `+I` on
  `ker M` for any symmetric operator `M` on a finite-dimensional complex inner product space.
* `Papers.arxiv_2604_03884.tsirelsonP`, `tsirelsonQ`: the two sum-of-squares operators in
  Section 3.2.
* `Papers.arxiv_2604_03884.cConst`: the constant `128√2` from Section 4.

## Main results

* `Papers.arxiv_2604_03884.mckague_gap_counterexample`: for `B₀ = B₁ = Z` on `Qubit`,
  `X'_B = Z`, `Z'_B = I`, and `{X'_B, Z'_B} = 2 Z ≠ 0`.
* `Papers.arxiv_2604_03884.chshBias_le_two_of_B0_eq_B1`: if `B₀ = B₁` then `β(S) ≤ 2`.
* `Papers.arxiv_2604_03884.tsirelson_sos_identity` and `tsirelson_bound`:
  `2√2 I - CHSH = (1/√2)(P² + Q²)` and `β(S) ≤ 2√2`.
* `Papers.arxiv_2604_03884.alice_anticomm_sq_le`, `bob_anticomm_sq_le`:
  `Re⟨ψ | {A₀, A₁}² ⊗ I | ψ⟩ ≤ c ε` and `Re⟨ψ | I ⊗ {B₀, B₁}² | ψ⟩ ≤ c ε`.
-/

public section

namespace Papers.arxiv_2604_03884

open scoped TensorProduct InnerProductSpace

/-! ### Section 2: Counterexample to the kernel-`+1` anticommutation claim -/

/-- For a symmetric operator `M` on a finite-dimensional complex inner product space, the spectral
operator `M / |M|` defined with eigenvalue `+1` on `ker M` (acting as `+1` on eigenspaces with
eigenvalue `≥ 0` and as `-1` on eigenspaces with eigenvalue `< 0`), formalizing the convention
discussed in Section 2 of `main.tex`. -/
noncomputable def signKernelOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (M : H →ₗ[ℂ] H) (hM : M.IsSymmetric) : H →ₗ[ℂ] H :=
  let b := hM.eigenvectorBasis (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
  let ev := hM.eigenvalues (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
  ∑ i : Fin (Module.finrank ℂ H),
    (if ev i < 0 then (-1 : ℂ) else 1) •
      (InnerProductSpace.rankOne ℂ (b i) (b i)).toLinearMap

/-- Action of `signKernelOne M hM` on any eigenvector `v` of `M` with real eigenvalue `μ`:
it acts as `-1` when `μ < 0` and as `+1` when `μ ≥ 0` (in particular, `+1` on `ker M`). -/
theorem signKernelOne_apply_of_eigen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {M : H →ₗ[ℂ] H} (hM : M.IsSymmetric) {μ : ℝ} {v : H}
    (hv : M v = (μ : ℂ) • v) :
    signKernelOne M hM v = (if μ < 0 then (-1 : ℂ) else 1) • v := by
  let b := hM.eigenvectorBasis (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
  let ev := hM.eigenvalues (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
  have hterm : ∀ i : Fin (Module.finrank ℂ H),
      (if ev i < 0 then (-1 : ℂ) else 1) • ⟪b i, v⟫_ℂ • b i =
        (if μ < 0 then (-1 : ℂ) else 1) • ⟪b i, v⟫_ℂ • b i := by
    intro i
    by_cases hEq : ev i = μ
    · rw [hEq]
    · have hzero : ⟪b i, v⟫_ℂ = 0 := by
        have h1 : ⟪b i, M v⟫_ℂ = (μ : ℂ) * ⟪b i, v⟫_ℂ := by
          rw [hv, inner_smul_right]
        have h2 : ⟪b i, M v⟫_ℂ = (ev i : ℂ) * ⟪b i, v⟫_ℂ := by
          rw [← hM (b i) v]
          have hbe : M (b i) = (ev i : ℂ) • b i :=
            hM.apply_eigenvectorBasis (rfl : Module.finrank ℂ H = _) i
          rw [hbe, inner_smul_left, Complex.conj_ofReal]
        have hdiff : ((ev i : ℂ) - (μ : ℂ)) * ⟪b i, v⟫_ℂ = 0 := by
          linear_combination h2.symm.trans h1
        have hne : (ev i : ℂ) - (μ : ℂ) ≠ 0 := by
          exact sub_ne_zero.mpr (by exact_mod_cast hEq)
        exact (mul_eq_zero.mp hdiff).resolve_left hne
      simp [hzero]
  have hsum : signKernelOne M hM v =
      ∑ i : Fin (Module.finrank ℂ H),
        (if ev i < 0 then (-1 : ℂ) else 1) • ⟪b i, v⟫_ℂ • b i := by
    simp only [signKernelOne, b, ev, LinearMap.sum_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
  rw [hsum]
  calc
    ∑ i : Fin (Module.finrank ℂ H),
        (if ev i < 0 then (-1 : ℂ) else 1) • ⟪b i, v⟫_ℂ • b i
      = ∑ i : Fin (Module.finrank ℂ H),
          (if μ < 0 then (-1 : ℂ) else 1) • ⟪b i, v⟫_ℂ • b i :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (if μ < 0 then (-1 : ℂ) else 1) • ∑ i : Fin (Module.finrank ℂ H), ⟪b i, v⟫_ℂ • b i := by
        rw [Finset.smul_sum]
    _ = (if μ < 0 then (-1 : ℂ) else 1) • v := by
        rw [b.sum_repr' v]

/-- Concrete 2D counterexample (`main.tex`, Section 2): taking `B₀ = B₁ = σ_z` on `Qubit`, under
the kernel-`+1` convention one obtains `X'_B = (B₀ + B₁)/|B₀ + B₁| = σ_z` and
`Z'_B = (B₀ - B₁)/|B₀ - B₁| = I`, whose anticommutator is `{X'_B, Z'_B} = 2 σ_z ≠ 0`. -/
theorem mckague_gap_counterexample :
    let B0 : Qubit →ₗ[ℂ] Qubit := pauliZ
    let B1 : Qubit →ₗ[ℂ] Qubit := pauliZ
    let hAdd : (B0 + B1).IsSymmetric :=
      isBinaryObservable_pauliZ.symm.add isBinaryObservable_pauliZ.symm
    let hSub : (B0 - B1).IsSymmetric :=
      isBinaryObservable_pauliZ.symm.sub isBinaryObservable_pauliZ.symm
    let X'B := signKernelOne (B0 + B1) hAdd
    let Z'B := signKernelOne (B0 - B1) hSub
    X'B = pauliZ ∧ Z'B = LinearMap.id ∧
      X'B ∘ₗ Z'B + Z'B ∘ₗ X'B = (2 : ℂ) • pauliZ ∧
      X'B ∘ₗ Z'B + Z'B ∘ₗ X'B ≠ 0 := by
  intro B0 B1 hAdd hSub X'B Z'B
  have hX : X'B = pauliZ := by
    apply qubit_linearMap_ext
    · have h0 : (B0 + B1) ket0 = ((2 : ℝ) : ℂ) • ket0 := by
        simp only [B0, B1, LinearMap.add_apply, pauliZ_ket0, Complex.ofReal_ofNat]
        module
      rw [signKernelOne_apply_of_eigen hAdd h0]
      norm_num
    · have h1 : (B0 + B1) ket1 = ((-2 : ℝ) : ℂ) • ket1 := by
        simp only [B0, B1, LinearMap.add_apply, pauliZ_ket1, Complex.ofReal_neg,
          Complex.ofReal_ofNat]
        module
      rw [signKernelOne_apply_of_eigen hAdd h1]
      norm_num
  have hZ : Z'B = LinearMap.id := by
    apply LinearMap.ext
    intro v
    have hv : (B0 - B1) v = ((0 : ℝ) : ℂ) • v := by simp [B0, B1]
    rw [signKernelOne_apply_of_eigen hSub hv]
    simp
  have hAnti : X'B ∘ₗ Z'B + Z'B ∘ₗ X'B = (2 : ℂ) • pauliZ := by
    rw [hX, hZ]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.smul_apply]
    module
  refine ⟨hX, hZ, hAnti, ?_⟩
  intro hZero
  rw [hAnti] at hZero
  have hk := LinearMap.congr_fun hZero ket0
  simp only [LinearMap.smul_apply, pauliZ_ket0, LinearMap.zero_apply] at hk
  have hn := congrArg norm hk
  simp [norm_smul, norm_ket0] at hn

/-- Bias bound for equal Bob observables (`main.tex`, Section 2): whenever `S.B0 = S.B1`, the
CHSH bias satisfies `β(S) ≤ 2`. -/
theorem chshBias_le_two_of_B0_eq_B1 {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [NormedAddCommGroup H_B]
    [InnerProductSpace ℂ H_A] [InnerProductSpace ℂ H_B]
    (S : CHSHStrategy H_A H_B) (hB : S.B0 = S.B1) :
    chshBias S ≤ 2 := by
  have hOp : chshOp S.A0 S.A1 S.B0 S.B1 = (2 : ℂ) • TensorProduct.map S.A0 S.B0 := by
    rw [chshOp_eq, ← hB]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]
    module
  have : IsBinaryObservable S.A0 := S.A0_bin
  have : IsBinaryObservable S.B0 := S.B0_bin
  have hBin : IsBinaryObservable (TensorProduct.map S.A0 S.B0) :=
    IsBinaryObservable.tensorMap S.A0 S.B0
  have hNorm : ‖TensorProduct.map S.A0 S.B0 S.psi‖ = 1 := by
    rw [IsBinaryObservable.norm_map, S.psi_norm]
  rw [chshBias_eq, hOp, LinearMap.smul_apply, inner_smul_right]
  have hre : Complex.re (2 * ⟪S.psi, TensorProduct.map S.A0 S.B0 S.psi⟫_ℂ) =
      2 * Complex.re ⟪S.psi, TensorProduct.map S.A0 S.B0 S.psi⟫_ℂ := by
    simp
  rw [hre]
  have hcs : Complex.re ⟪S.psi, TensorProduct.map S.A0 S.B0 S.psi⟫_ℂ ≤ 1 := by
    simpa [RCLike.re_to_complex, S.psi_norm, hNorm] using
      re_inner_le_norm (𝕜 := ℂ) S.psi (TensorProduct.map S.A0 S.B0 S.psi)
  linarith

/-! ### Section 3.2: Tsirelson's sum-of-squares identity and bound -/

section TsirelsonAndSOS

variable {H_A H_B : Type*} [NormedAddCommGroup H_A] [NormedAddCommGroup H_B]
  [InnerProductSpace ℂ H_A] [InnerProductSpace ℂ H_B]

/-- First Tsirelson sum-of-squares operator `P = ((A₀ + A₁)/√2) ⊗ I - I ⊗ B₀`
(`main.tex`, Section 3.2). -/
noncomputable def tsirelsonP (A0 A1 : H_A →ₗ[ℂ] H_A) (B0 : H_B →ₗ[ℂ] H_B) :
    (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B) :=
  applyAlice ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (A0 + A1)) - applyBob B0

/-- Second Tsirelson sum-of-squares operator `Q = ((A₁ - A₀)/√2) ⊗ I + I ⊗ B₁`
(`main.tex`, Section 3.2). -/
noncomputable def tsirelsonQ (A0 A1 : H_A →ₗ[ℂ] H_A) (B1 : H_B →ₗ[ℂ] H_B) :
    (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B) :=
  applyAlice ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (A1 - A0)) + applyBob B1

/-- Tsirelson's operator sum-of-squares identity (`main.tex`, Section 3.2):
`2√2 I - CHSH(A₀, A₁, B₀, B₁) = (1/√2) (P² + Q²)`, where `P` and `Q` are symmetric. -/
theorem tsirelson_sos_identity (S : CHSHStrategy H_A H_B) :
    ((2 * Real.sqrt 2 : ℝ) : ℂ) • LinearMap.id - chshOp S.A0 S.A1 S.B0 S.B1 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (tsirelsonP S.A0 S.A1 S.B0 ∘ₗ tsirelsonP S.A0 S.A1 S.B0 +
          tsirelsonQ S.A0 S.A1 S.B1 ∘ₗ tsirelsonQ S.A0 S.A1 S.B1) := by
  have : IsBinaryObservable S.A0 := S.A0_bin
  have : IsBinaryObservable S.A1 := S.A1_bin
  have : IsBinaryObservable S.B0 := S.B0_bin
  have : IsBinaryObservable S.B1 := S.B1_bin
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hc2 : c * c = (2 : ℂ)⁻¹ := by
    rw [show c = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt zero_le_two]
    push_cast
    rfl
  have h4c : (4 : ℂ) * c = ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
    rw [show c = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) from rfl]
    exact_mod_cast (show (4 : ℝ) * (Real.sqrt 2)⁻¹ = 2 * Real.sqrt 2 by
      field_simp; rw [Real.sq_sqrt zero_le_two]; ring)
  apply TensorProduct.ext'
  intro a b
  have hA0 : S.A0 (S.A0 a) = a := IsBinaryObservable.apply_apply S.A0 a
  have hA1 : S.A1 (S.A1 a) = a := IsBinaryObservable.apply_apply S.A1 a
  have hB0 : S.B0 (S.B0 b) = b := IsBinaryObservable.apply_apply S.B0 b
  have hB1 : S.B1 (S.B1 b) = b := IsBinaryObservable.apply_apply S.B1 b
  have hP : (tsirelsonP S.A0 S.A1 S.B0 ∘ₗ tsirelsonP S.A0 S.A1 S.B0) (a ⊗ₜ[ℂ] b) =
      (c * c) • (a ⊗ₜ[ℂ] b + S.A0 (S.A1 a) ⊗ₜ[ℂ] b + S.A1 (S.A0 a) ⊗ₜ[ℂ] b + a ⊗ₜ[ℂ] b) +
        a ⊗ₜ[ℂ] b - (2 * c) • (S.A0 a ⊗ₜ[ℂ] S.B0 b + S.A1 a ⊗ₜ[ℂ] S.B0 b) := by
    simp only [tsirelsonP, LinearMap.comp_apply, LinearMap.sub_apply, applyAlice_tmul,
      applyBob_tmul, LinearMap.smul_apply, LinearMap.add_apply, map_sub, map_add, map_smul,
      hA0, hA1, hB0, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', c]
    module
  have hQ : (tsirelsonQ S.A0 S.A1 S.B1 ∘ₗ tsirelsonQ S.A0 S.A1 S.B1) (a ⊗ₜ[ℂ] b) =
      (c * c) • (a ⊗ₜ[ℂ] b - S.A1 (S.A0 a) ⊗ₜ[ℂ] b - S.A0 (S.A1 a) ⊗ₜ[ℂ] b + a ⊗ₜ[ℂ] b) +
        a ⊗ₜ[ℂ] b + (2 * c) • (S.A1 a ⊗ₜ[ℂ] S.B1 b - S.A0 a ⊗ₜ[ℂ] S.B1 b) := by
    simp only [tsirelsonQ, LinearMap.comp_apply, LinearMap.add_apply, applyAlice_tmul,
      applyBob_tmul, LinearMap.smul_apply, LinearMap.sub_apply, map_sub, map_add, map_smul,
      hA0, hA1, hB1, TensorProduct.sub_tmul, ← TensorProduct.smul_tmul', c]
    module
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    chshOp_eq, TensorProduct.map_tmul]
  rw [hP, hQ, hc2]
  have hsum :
      ((2 : ℂ)⁻¹ • (a ⊗ₜ[ℂ] b + S.A0 (S.A1 a) ⊗ₜ[ℂ] b + S.A1 (S.A0 a) ⊗ₜ[ℂ] b + a ⊗ₜ[ℂ] b) +
          a ⊗ₜ[ℂ] b - (2 * c) • (S.A0 a ⊗ₜ[ℂ] S.B0 b + S.A1 a ⊗ₜ[ℂ] S.B0 b)) +
        ((2 : ℂ)⁻¹ • (a ⊗ₜ[ℂ] b - S.A1 (S.A0 a) ⊗ₜ[ℂ] b - S.A0 (S.A1 a) ⊗ₜ[ℂ] b + a ⊗ₜ[ℂ] b) +
          a ⊗ₜ[ℂ] b + (2 * c) • (S.A1 a ⊗ₜ[ℂ] S.B1 b - S.A0 a ⊗ₜ[ℂ] S.B1 b)) =
        (4 : ℂ) • (a ⊗ₜ[ℂ] b) -
          (2 * c) • (S.A0 a ⊗ₜ[ℂ] S.B0 b + S.A0 a ⊗ₜ[ℂ] S.B1 b +
            S.A1 a ⊗ₜ[ℂ] S.B0 b - S.A1 a ⊗ₜ[ℂ] S.B1 b) := by
    module
  rw [hsum, smul_sub, smul_smul, smul_smul]
  have hcc : c * (2 * c) = 1 := by
    rw [show c * (2 * c) = 2 * (c * c) by ring, hc2]
    norm_num
  rw [show c * (4 : ℂ) = (4 : ℂ) * c by ring, h4c, hcc, one_smul]

/-- Reformulation of `chshBias S` in terms of inner products of `(A_i ⊗ I)|ψ⟩` and `(I ⊗ B_j)|ψ⟩`.
-/
theorem chshBias_eq_re_inner_alice_bob (S : CHSHStrategy H_A H_B) :
    chshBias S =
      Complex.re ⟪applyAlice S.A0 S.psi, applyBob S.B0 S.psi⟫_ℂ +
        Complex.re ⟪applyAlice S.A0 S.psi, applyBob S.B1 S.psi⟫_ℂ +
        Complex.re ⟪applyAlice S.A1 S.psi, applyBob S.B0 S.psi⟫_ℂ -
        Complex.re ⟪applyAlice S.A1 S.psi, applyBob S.B1 S.psi⟫_ℂ := by
  have hpair : ∀ (A : H_A →ₗ[ℂ] H_A) (B : H_B →ₗ[ℂ] H_B), A.IsSymmetric →
      ⟪applyAlice A S.psi, applyBob B S.psi⟫_ℂ = ⟪S.psi, TensorProduct.map A B S.psi⟫_ℂ := by
    intro A B hA
    have hsymA : (applyAlice (H_B := H_B) A).IsSymmetric := isSymmetric_applyAlice hA
    rw [hsymA S.psi (applyBob B S.psi), ← LinearMap.comp_apply, applyAlice_eq, applyBob_eq,
      ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  rw [hpair S.A0 S.B0 S.A0_bin.symm, hpair S.A0 S.B1 S.A0_bin.symm,
    hpair S.A1 S.B0 S.A1_bin.symm, hpair S.A1 S.B1 S.A1_bin.symm]
  simp only [chshBias_eq, chshOp_eq, LinearMap.sub_apply, LinearMap.add_apply,
    inner_sub_right, inner_add_right, Complex.sub_re, Complex.add_re]

/-- Symmetric reformulation of `chshBias S` with Bob's vectors on the left and Alice's on the right.
-/
theorem chshBias_eq_re_inner_bob_alice (S : CHSHStrategy H_A H_B) :
    chshBias S =
      Complex.re ⟪applyBob S.B0 S.psi, applyAlice S.A0 S.psi⟫_ℂ +
        Complex.re ⟪applyBob S.B0 S.psi, applyAlice S.A1 S.psi⟫_ℂ +
        Complex.re ⟪applyBob S.B1 S.psi, applyAlice S.A0 S.psi⟫_ℂ -
        Complex.re ⟪applyBob S.B1 S.psi, applyAlice S.A1 S.psi⟫_ℂ := by
  rw [chshBias_eq_re_inner_alice_bob]
  have hsym : ∀ u v : H_A ⊗[ℂ] H_B, Complex.re ⟪u, v⟫_ℂ = Complex.re ⟪v, u⟫_ℂ := fun u v ↦ by
    simpa [RCLike.re_to_complex] using inner_re_symm (𝕜 := ℂ) u v
  rw [hsym (applyAlice S.A0 S.psi) (applyBob S.B0 S.psi),
    hsym (applyAlice S.A0 S.psi) (applyBob S.B1 S.psi),
    hsym (applyAlice S.A1 S.psi) (applyBob S.B0 S.psi),
    hsym (applyAlice S.A1 S.psi) (applyBob S.B1 S.psi)]
  ring

/-- Tsirelson's bound (`main.tex`, Section 3.2): every CHSH strategy satisfies `β(S) ≤ 2√2`. -/
theorem tsirelson_bound (S : CHSHStrategy H_A H_B) : chshBias S ≤ 2 * Real.sqrt 2 := by
  have : IsBinaryObservable S.A0 := S.A0_bin
  have : IsBinaryObservable S.A1 := S.A1_bin
  have : IsBinaryObservable S.B0 := S.B0_bin
  have : IsBinaryObservable S.B1 := S.B1_bin
  have hu0 : ‖applyAlice S.A0 S.psi‖ ≤ 1 := by
    have : IsBinaryObservable (applyAlice (H_B := H_B) S.A0) := isBinaryObservable_applyAlice S.A0
    rw [IsBinaryObservable.norm_map, S.psi_norm]
  have hu1 : ‖applyAlice S.A1 S.psi‖ ≤ 1 := by
    have : IsBinaryObservable (applyAlice (H_B := H_B) S.A1) := isBinaryObservable_applyAlice S.A1
    rw [IsBinaryObservable.norm_map, S.psi_norm]
  have hv0 : ‖applyBob S.B0 S.psi‖ ≤ 1 := by
    have : IsBinaryObservable (applyBob (H_A := H_A) S.B0) := isBinaryObservable_applyBob S.B0
    rw [IsBinaryObservable.norm_map, S.psi_norm]
  have hv1 : ‖applyBob S.B1 S.psi‖ ≤ 1 := by
    have : IsBinaryObservable (applyBob (H_A := H_A) S.B1) := isBinaryObservable_applyBob S.B1
    rw [IsBinaryObservable.norm_map, S.psi_norm]
  rw [chshBias_eq_re_inner_alice_bob]
  simpa [RCLike.re_to_complex] using chsh_re_inner_le (𝕜 := ℂ) hu0 hu1 hv0 hv1

/-- Any bias lower bound `β(S) ≥ 2√2 - ε` automatically implies `0 ≤ ε`. -/
theorem nonneg_of_chshBias_ge {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) : 0 ≤ ε := by
  linarith [tsirelson_bound S]

/-! ### Section 4: Near-optimal SOS and anticommutator estimates -/

/-- The constant `c := 128√2` used in Section 4 of `main.tex`. -/
noncomputable def cConst : ℝ := 128 * Real.sqrt 2

/-- Explicit formula `cConst = 128√2`. -/
theorem cConst_eq : cConst = 128 * Real.sqrt 2 := by
  simp [cConst]

theorem cConst_pos : 0 < cConst := by
  rw [cConst_eq]
  positivity

/-- Alice-side vector sum-of-squares estimate from near-optimal CHSH bias, derived from
`chsh_rigidity` (`CslibFrontier.Foundations.Analysis.InnerProductSpace.CHSH`). -/
theorem chsh_sos_alice {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ‖applyAlice S.A0 S.psi -
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (applyBob S.B0 S.psi + applyBob S.B1 S.psi)‖ ^ 2 +
        ‖applyAlice S.A1 S.psi -
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (applyBob S.B0 S.psi - applyBob S.B1 S.psi)‖ ^ 2 ≤
      Real.sqrt 2 * ε := by
  have : IsBinaryObservable S.A0 := S.A0_bin
  have : IsBinaryObservable S.A1 := S.A1_bin
  have : IsBinaryObservable S.B0 := S.B0_bin
  have : IsBinaryObservable S.B1 := S.B1_bin
  have hA0 : ‖applyAlice S.A0 S.psi‖ = 1 := by
    have : IsBinaryObservable (applyAlice (H_B := H_B) S.A0) := isBinaryObservable_applyAlice S.A0
    rw [IsBinaryObservable.norm_map, S.psi_norm]
  have hA1 : ‖applyAlice S.A1 S.psi‖ = 1 := by
    have : IsBinaryObservable (applyAlice (H_B := H_B) S.A1) := isBinaryObservable_applyAlice S.A1
    rw [IsBinaryObservable.norm_map, S.psi_norm]
  have hB0 : ‖applyBob S.B0 S.psi‖ = 1 := by
    have : IsBinaryObservable (applyBob (H_A := H_A) S.B0) := isBinaryObservable_applyBob S.B0
    rw [IsBinaryObservable.norm_map, S.psi_norm]
  have hB1 : ‖applyBob S.B1 S.psi‖ = 1 := by
    have : IsBinaryObservable (applyBob (H_A := H_A) S.B1) := isBinaryObservable_applyBob S.B1
    rw [IsBinaryObservable.norm_map, S.psi_norm]
  have hrig := chsh_rigidity (𝕜 := ℂ) (u₀ := applyAlice S.A0 S.psi) (u₁ := applyAlice S.A1 S.psi)
    (v₀ := applyBob S.B0 S.psi) (v₁ := applyBob S.B1 S.psi) (η := ε) (by
      simpa [RCLike.re_to_complex, ← chshBias_eq_re_inner_alice_bob] using hBias)
  rw [hA0, hA1, hB0, hB1] at hrig
  norm_num at hrig
  simpa using hrig

/-- Bob-side vector sum-of-squares estimate from near-optimal CHSH bias. -/
theorem chsh_sos_bob {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ‖applyBob S.B0 S.psi -
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (applyAlice S.A0 S.psi + applyAlice S.A1 S.psi)‖ ^ 2 +
        ‖applyBob S.B1 S.psi -
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (applyAlice S.A0 S.psi - applyAlice S.A1 S.psi)‖ ^ 2 ≤
      Real.sqrt 2 * ε := by
  have : IsBinaryObservable S.A0 := S.A0_bin
  have : IsBinaryObservable S.A1 := S.A1_bin
  have : IsBinaryObservable S.B0 := S.B0_bin
  have : IsBinaryObservable S.B1 := S.B1_bin
  have hA0 : ‖applyAlice S.A0 S.psi‖ = 1 := by
    have : IsBinaryObservable (applyAlice (H_B := H_B) S.A0) := isBinaryObservable_applyAlice S.A0
    rw [IsBinaryObservable.norm_map, S.psi_norm]
  have hA1 : ‖applyAlice S.A1 S.psi‖ = 1 := by
    have : IsBinaryObservable (applyAlice (H_B := H_B) S.A1) := isBinaryObservable_applyAlice S.A1
    rw [IsBinaryObservable.norm_map, S.psi_norm]
  have hB0 : ‖applyBob S.B0 S.psi‖ = 1 := by
    have : IsBinaryObservable (applyBob (H_A := H_A) S.B0) := isBinaryObservable_applyBob S.B0
    rw [IsBinaryObservable.norm_map, S.psi_norm]
  have hB1 : ‖applyBob S.B1 S.psi‖ = 1 := by
    have : IsBinaryObservable (applyBob (H_A := H_A) S.B1) := isBinaryObservable_applyBob S.B1
    rw [IsBinaryObservable.norm_map, S.psi_norm]
  have hrig := chsh_rigidity (𝕜 := ℂ) (u₀ := applyBob S.B0 S.psi) (u₁ := applyBob S.B1 S.psi)
    (v₀ := applyAlice S.A0 S.psi) (v₁ := applyAlice S.A1 S.psi) (η := ε) (by
      simpa [RCLike.re_to_complex, ← chshBias_eq_re_inner_bob_alice] using hBias)
  rw [hA0, hA1, hB0, hB1] at hrig
  norm_num at hrig
  simpa using hrig

/-- Sharp norm bound on Alice's anticommutator `‖({A₀, A₁} ⊗ I) |ψ⟩‖ ≤ (2 + √2) √(√2 ε)`. -/
theorem norm_alice_anticomm_le {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ‖applyAlice (S.A0 ∘ₗ S.A1 + S.A1 ∘ₗ S.A0) S.psi‖ ≤
      (2 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε) := by
  have : IsBinaryObservable S.A0 := S.A0_bin
  have : IsBinaryObservable S.A1 := S.A1_bin
  have : IsBinaryObservable S.B0 := S.B0_bin
  have : IsBinaryObservable S.B1 := S.B1_bin
  have hA0bin : IsBinaryObservable (applyAlice (H_B := H_B) S.A0) :=
    isBinaryObservable_applyAlice S.A0
  have hA1bin : IsBinaryObservable (applyAlice (H_B := H_B) S.A1) :=
    isBinaryObservable_applyAlice S.A1
  have hB0bin : IsBinaryObservable (applyBob (H_A := H_A) S.B0) :=
    isBinaryObservable_applyBob S.B0
  have hB1bin : IsBinaryObservable (applyBob (H_A := H_A) S.B1) :=
    isBinaryObservable_applyBob S.B1
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  set X0 : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B) :=
    c • (applyBob S.B0 + applyBob S.B1)
  set X1 : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B) :=
    c • (applyBob S.B0 - applyBob S.B1)
  set e0 := applyAlice S.A0 S.psi - X0 S.psi
  set e1 := applyAlice S.A1 S.psi - X1 S.psi
  have hc_norm : ‖c‖ = (Real.sqrt 2)⁻¹ := by
    rw [show c = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have h2 : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  have hX0_norm : ∀ v : H_A ⊗[ℂ] H_B, ‖X0 v‖ ≤ Real.sqrt 2 * ‖v‖ := by
    intro v
    calc
      ‖X0 v‖ = ‖c‖ * ‖applyBob S.B0 v + applyBob S.B1 v‖ := by
        rw [show X0 v = c • (applyBob S.B0 v + applyBob S.B1 v) by rfl, norm_smul]
      _ ≤ (Real.sqrt 2)⁻¹ * (‖applyBob S.B0 v‖ + ‖applyBob S.B1 v‖) := by
        rw [hc_norm]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = (Real.sqrt 2)⁻¹ * (‖v‖ + ‖v‖) := by
        rw [IsBinaryObservable.norm_map (applyBob S.B0),
          IsBinaryObservable.norm_map (applyBob S.B1)]
      _ = Real.sqrt 2 * ‖v‖ := by linear_combination ‖v‖ * h2
  have hX1_norm : ∀ v : H_A ⊗[ℂ] H_B, ‖X1 v‖ ≤ Real.sqrt 2 * ‖v‖ := by
    intro v
    calc
      ‖X1 v‖ = ‖c‖ * ‖applyBob S.B0 v - applyBob S.B1 v‖ := by
        rw [show X1 v = c • (applyBob S.B0 v - applyBob S.B1 v) by rfl, norm_smul]
      _ ≤ (Real.sqrt 2)⁻¹ * (‖applyBob S.B0 v‖ + ‖applyBob S.B1 v‖) := by
        rw [hc_norm]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ = (Real.sqrt 2)⁻¹ * (‖v‖ + ‖v‖) := by
        rw [IsBinaryObservable.norm_map (applyBob S.B0),
          IsBinaryObservable.norm_map (applyBob S.B1)]
      _ = Real.sqrt 2 * ‖v‖ := by linear_combination ‖v‖ * h2
  have hXanti : X1 (X0 S.psi) + X0 (X1 S.psi) = 0 := by
    have hB0sq : applyBob (H_A := H_A) S.B0 (applyBob S.B0 S.psi) = S.psi :=
      IsBinaryObservable.apply_apply _ S.psi
    have hB1sq : applyBob (H_A := H_A) S.B1 (applyBob S.B1 S.psi) = S.psi :=
      IsBinaryObservable.apply_apply _ S.psi
    simp only [X0, X1, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      map_smul, map_add, map_sub, hB0sq, hB1sq]
    module
  have hA0X1 : applyAlice S.A0 (X1 S.psi) = X1 (applyAlice S.A0 S.psi) := by
    simp only [X1, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub,
      applyAlice_applyBob_comm]
  have hA1X0 : applyAlice S.A1 (X0 S.psi) = X0 (applyAlice S.A1 S.psi) := by
    simp only [X0, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
      applyAlice_applyBob_comm]
  have hsplit : applyAlice (S.A0 ∘ₗ S.A1 + S.A1 ∘ₗ S.A0) S.psi =
      applyAlice S.A0 e1 + X1 e0 + applyAlice S.A1 e0 + X0 e1 := by
    rw [applyAlice_add, LinearMap.add_apply, applyAlice_comp, applyAlice_comp,
      LinearMap.comp_apply, LinearMap.comp_apply]
    simp only [e0, e1, map_sub, hA0X1, hA1X0]
    have hbal :
        applyAlice S.A0 (applyAlice S.A1 S.psi) + applyAlice S.A1 (applyAlice S.A0 S.psi) =
          (applyAlice S.A0 (applyAlice S.A1 S.psi) - X1 (applyAlice S.A0 S.psi)) +
          (X1 (applyAlice S.A0 S.psi) - X1 (X0 S.psi)) +
          (applyAlice S.A1 (applyAlice S.A0 S.psi) - X0 (applyAlice S.A1 S.psi)) +
          (X0 (applyAlice S.A1 S.psi) - X0 (X1 S.psi)) +
          (X1 (X0 S.psi) + X0 (X1 S.psi)) := by
      abel
    rw [hbal, hXanti, add_zero]
  have hsos : ‖e0‖ ^ 2 + ‖e1‖ ^ 2 ≤ Real.sqrt 2 * ε := by
    have h0 : e0 = applyAlice S.A0 S.psi - c • (applyBob S.B0 S.psi + applyBob S.B1 S.psi) := rfl
    have h1 : e1 = applyAlice S.A1 S.psi - c • (applyBob S.B0 S.psi - applyBob S.B1 S.psi) := rfl
    rw [h0, h1]
    exact chsh_sos_alice hBias
  have hsum_le : ‖e0‖ + ‖e1‖ ≤ Real.sqrt 2 * Real.sqrt (Real.sqrt 2 * ε) := by
    have hε : 0 ≤ ε := nonneg_of_chshBias_ge hBias
    have hsq : (‖e0‖ + ‖e1‖) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (Real.sqrt 2 * ε)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (‖e0‖ - ‖e1‖)]
    exact le_of_sq_le_sq hsq (by positivity)
  calc
    ‖applyAlice (S.A0 ∘ₗ S.A1 + S.A1 ∘ₗ S.A0) S.psi‖
      = ‖applyAlice S.A0 e1 + X1 e0 + applyAlice S.A1 e0 + X0 e1‖ := by rw [hsplit]
    _ ≤ ‖applyAlice S.A0 e1‖ + ‖X1 e0‖ + ‖applyAlice S.A1 e0‖ + ‖X0 e1‖ := by
        linarith [norm_add_le (applyAlice S.A0 e1 + X1 e0 + applyAlice S.A1 e0) (X0 e1),
          norm_add_le (applyAlice S.A0 e1 + X1 e0) (applyAlice S.A1 e0),
          norm_add_le (applyAlice S.A0 e1) (X1 e0)]
    _ ≤ ‖e1‖ + Real.sqrt 2 * ‖e0‖ + ‖e0‖ + Real.sqrt 2 * ‖e1‖ := by
        rw [IsBinaryObservable.norm_map (applyAlice S.A0),
          IsBinaryObservable.norm_map (applyAlice S.A1)]
        linarith [hX1_norm e0, hX0_norm e1]
    _ = (1 + Real.sqrt 2) * (‖e0‖ + ‖e1‖) := by ring
    _ ≤ (1 + Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt (Real.sqrt 2 * ε)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε) := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        linear_combination Real.sqrt (Real.sqrt 2 * ε) * hsq2

/-- Sharp norm bound on Bob's anticommutator `‖(I ⊗ {B₀, B₁}) |ψ⟩‖ ≤ (2 + √2) √(√2 ε)`. -/
theorem norm_bob_anticomm_le {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ‖applyBob (S.B0 ∘ₗ S.B1 + S.B1 ∘ₗ S.B0) S.psi‖ ≤
      (2 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε) := by
  have : IsBinaryObservable S.A0 := S.A0_bin
  have : IsBinaryObservable S.A1 := S.A1_bin
  have : IsBinaryObservable S.B0 := S.B0_bin
  have : IsBinaryObservable S.B1 := S.B1_bin
  have hA0bin : IsBinaryObservable (applyAlice (H_B := H_B) S.A0) :=
    isBinaryObservable_applyAlice S.A0
  have hA1bin : IsBinaryObservable (applyAlice (H_B := H_B) S.A1) :=
    isBinaryObservable_applyAlice S.A1
  have hB0bin : IsBinaryObservable (applyBob (H_A := H_A) S.B0) :=
    isBinaryObservable_applyBob S.B0
  have hB1bin : IsBinaryObservable (applyBob (H_A := H_A) S.B1) :=
    isBinaryObservable_applyBob S.B1
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  set Y0 : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B) :=
    c • (applyAlice S.A0 + applyAlice S.A1)
  set Y1 : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B) :=
    c • (applyAlice S.A0 - applyAlice S.A1)
  set e0 := applyBob S.B0 S.psi - Y0 S.psi
  set e1 := applyBob S.B1 S.psi - Y1 S.psi
  have hc_norm : ‖c‖ = (Real.sqrt 2)⁻¹ := by
    rw [show c = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have h2 : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  have hY0_norm : ∀ v : H_A ⊗[ℂ] H_B, ‖Y0 v‖ ≤ Real.sqrt 2 * ‖v‖ := by
    intro v
    calc
      ‖Y0 v‖ = ‖c‖ * ‖applyAlice S.A0 v + applyAlice S.A1 v‖ := by
        rw [show Y0 v = c • (applyAlice S.A0 v + applyAlice S.A1 v) by rfl, norm_smul]
      _ ≤ (Real.sqrt 2)⁻¹ * (‖applyAlice S.A0 v‖ + ‖applyAlice S.A1 v‖) := by
        rw [hc_norm]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = (Real.sqrt 2)⁻¹ * (‖v‖ + ‖v‖) := by
        rw [IsBinaryObservable.norm_map (applyAlice S.A0),
          IsBinaryObservable.norm_map (applyAlice S.A1)]
      _ = Real.sqrt 2 * ‖v‖ := by linear_combination ‖v‖ * h2
  have hY1_norm : ∀ v : H_A ⊗[ℂ] H_B, ‖Y1 v‖ ≤ Real.sqrt 2 * ‖v‖ := by
    intro v
    calc
      ‖Y1 v‖ = ‖c‖ * ‖applyAlice S.A0 v - applyAlice S.A1 v‖ := by
        rw [show Y1 v = c • (applyAlice S.A0 v - applyAlice S.A1 v) by rfl, norm_smul]
      _ ≤ (Real.sqrt 2)⁻¹ * (‖applyAlice S.A0 v‖ + ‖applyAlice S.A1 v‖) := by
        rw [hc_norm]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ = (Real.sqrt 2)⁻¹ * (‖v‖ + ‖v‖) := by
        rw [IsBinaryObservable.norm_map (applyAlice S.A0),
          IsBinaryObservable.norm_map (applyAlice S.A1)]
      _ = Real.sqrt 2 * ‖v‖ := by linear_combination ‖v‖ * h2
  have hYanti : Y1 (Y0 S.psi) + Y0 (Y1 S.psi) = 0 := by
    have hA0sq : applyAlice (H_B := H_B) S.A0 (applyAlice S.A0 S.psi) = S.psi :=
      IsBinaryObservable.apply_apply _ S.psi
    have hA1sq : applyAlice (H_B := H_B) S.A1 (applyAlice S.A1 S.psi) = S.psi :=
      IsBinaryObservable.apply_apply _ S.psi
    simp only [Y0, Y1, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      map_smul, map_add, map_sub, hA0sq, hA1sq]
    module
  have hB0Y1 : applyBob S.B0 (Y1 S.psi) = Y1 (applyBob S.B0 S.psi) := by
    simp only [Y1, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub,
      ← applyAlice_applyBob_comm]
  have hB1Y0 : applyBob S.B1 (Y0 S.psi) = Y0 (applyBob S.B1 S.psi) := by
    simp only [Y0, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
      ← applyAlice_applyBob_comm]
  have hsplit : applyBob (S.B0 ∘ₗ S.B1 + S.B1 ∘ₗ S.B0) S.psi =
      applyBob S.B0 e1 + Y1 e0 + applyBob S.B1 e0 + Y0 e1 := by
    rw [applyBob_add, LinearMap.add_apply, applyBob_comp, applyBob_comp,
      LinearMap.comp_apply, LinearMap.comp_apply]
    simp only [e0, e1, map_sub, hB0Y1, hB1Y0]
    have hbal :
        applyBob S.B0 (applyBob S.B1 S.psi) + applyBob S.B1 (applyBob S.B0 S.psi) =
          (applyBob S.B0 (applyBob S.B1 S.psi) - Y1 (applyBob S.B0 S.psi)) +
          (Y1 (applyBob S.B0 S.psi) - Y1 (Y0 S.psi)) +
          (applyBob S.B1 (applyBob S.B0 S.psi) - Y0 (applyBob S.B1 S.psi)) +
          (Y0 (applyBob S.B1 S.psi) - Y0 (Y1 S.psi)) +
          (Y1 (Y0 S.psi) + Y0 (Y1 S.psi)) := by
      abel
    rw [hbal, hYanti, add_zero]
  have hsos : ‖e0‖ ^ 2 + ‖e1‖ ^ 2 ≤ Real.sqrt 2 * ε := by
    have h0 : e0 = applyBob S.B0 S.psi - c • (applyAlice S.A0 S.psi + applyAlice S.A1 S.psi) := rfl
    have h1 : e1 = applyBob S.B1 S.psi - c • (applyAlice S.A0 S.psi - applyAlice S.A1 S.psi) := rfl
    rw [h0, h1]
    exact chsh_sos_bob hBias
  have hsum_le : ‖e0‖ + ‖e1‖ ≤ Real.sqrt 2 * Real.sqrt (Real.sqrt 2 * ε) := by
    have hε : 0 ≤ ε := nonneg_of_chshBias_ge hBias
    have hsq : (‖e0‖ + ‖e1‖) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (Real.sqrt 2 * ε)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (‖e0‖ - ‖e1‖)]
    exact le_of_sq_le_sq hsq (by positivity)
  calc
    ‖applyBob (S.B0 ∘ₗ S.B1 + S.B1 ∘ₗ S.B0) S.psi‖
      = ‖applyBob S.B0 e1 + Y1 e0 + applyBob S.B1 e0 + Y0 e1‖ := by rw [hsplit]
    _ ≤ ‖applyBob S.B0 e1‖ + ‖Y1 e0‖ + ‖applyBob S.B1 e0‖ + ‖Y0 e1‖ := by
        linarith [norm_add_le (applyBob S.B0 e1 + Y1 e0 + applyBob S.B1 e0) (Y0 e1),
          norm_add_le (applyBob S.B0 e1 + Y1 e0) (applyBob S.B1 e0),
          norm_add_le (applyBob S.B0 e1) (Y1 e0)]
    _ ≤ ‖e1‖ + Real.sqrt 2 * ‖e0‖ + ‖e0‖ + Real.sqrt 2 * ‖e1‖ := by
        rw [IsBinaryObservable.norm_map (applyBob S.B0),
          IsBinaryObservable.norm_map (applyBob S.B1)]
        linarith [hY1_norm e0, hY0_norm e1]
    _ = (1 + Real.sqrt 2) * (‖e0‖ + ‖e1‖) := by ring
    _ ≤ (1 + Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt (Real.sqrt 2 * ε)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε) := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        linear_combination Real.sqrt (Real.sqrt 2 * ε) * hsq2

private theorem sharp_const_sq_le_cConst :
    (2 + Real.sqrt 2) ^ 2 * Real.sqrt 2 ≤ cConst := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h1 : (2 + Real.sqrt 2) ^ 2 = 6 + 4 * Real.sqrt 2 := by nlinarith
  have h2 : Real.sqrt 2 ≥ 1 := by
    nlinarith [Real.sqrt_nonneg 2, hsq]
  rw [h1, cConst_eq]
  nlinarith [hsq, h2]

/-- Alice's anticommutator squared norm bound with `c = 128√2`:
`‖({A₀, A₁} ⊗ I) |ψ⟩‖² ≤ c ε`. -/
theorem norm_alice_anticomm_sq_le {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ‖applyAlice (S.A0 ∘ₗ S.A1 + S.A1 ∘ₗ S.A0) S.psi‖ ^ 2 ≤ cConst * ε := by
  have hε : 0 ≤ ε := nonneg_of_chshBias_ge hBias
  have hnorm := norm_alice_anticomm_le hBias
  have hsq : ‖applyAlice (S.A0 ∘ₗ S.A1 + S.A1 ∘ₗ S.A0) S.psi‖ ^ 2 ≤
      ((2 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε)) ^ 2 := by
    nlinarith [norm_nonneg (applyAlice (S.A0 ∘ₗ S.A1 + S.A1 ∘ₗ S.A0) S.psi),
      Real.sqrt_nonneg 2, Real.sqrt_nonneg (Real.sqrt 2 * ε)]
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  calc
    ‖applyAlice (S.A0 ∘ₗ S.A1 + S.A1 ∘ₗ S.A0) S.psi‖ ^ 2
      ≤ (2 + Real.sqrt 2) ^ 2 * Real.sqrt 2 * ε := by linarith
    _ ≤ cConst * ε := mul_le_mul_of_nonneg_right sharp_const_sq_le_cConst hε

/-- Bob's anticommutator squared norm bound with `c = 128√2`:
`‖(I ⊗ {B₀, B₁}) |ψ⟩‖² ≤ c ε`. -/
theorem norm_bob_anticomm_sq_le {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ‖applyBob (S.B0 ∘ₗ S.B1 + S.B1 ∘ₗ S.B0) S.psi‖ ^ 2 ≤ cConst * ε := by
  have hε : 0 ≤ ε := nonneg_of_chshBias_ge hBias
  have hnorm := norm_bob_anticomm_le hBias
  have hsq : ‖applyBob (S.B0 ∘ₗ S.B1 + S.B1 ∘ₗ S.B0) S.psi‖ ^ 2 ≤
      ((2 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε)) ^ 2 := by
    nlinarith [norm_nonneg (applyBob (S.B0 ∘ₗ S.B1 + S.B1 ∘ₗ S.B0) S.psi),
      Real.sqrt_nonneg 2, Real.sqrt_nonneg (Real.sqrt 2 * ε)]
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  calc
    ‖applyBob (S.B0 ∘ₗ S.B1 + S.B1 ∘ₗ S.B0) S.psi‖ ^ 2
      ≤ (2 + Real.sqrt 2) ^ 2 * Real.sqrt 2 * ε := by linarith
    _ ≤ cConst * ε := mul_le_mul_of_nonneg_right sharp_const_sq_le_cConst hε

/-- Expectation-value form of Alice's anticommutator estimate (`main.tex`, Section 4):
`Re⟨ψ | ({A₀, A₁}² ⊗ I) | ψ⟩ ≤ c ε`. -/
theorem alice_anticomm_sq_le {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    Complex.re
        ⟪S.psi, applyAlice
          ((S.A0 ∘ₗ S.A1 + S.A1 ∘ₗ S.A0) ∘ₗ (S.A0 ∘ₗ S.A1 + S.A1 ∘ₗ S.A0)) S.psi⟫_ℂ ≤
      cConst * ε := by
  set M := S.A0 ∘ₗ S.A1 + S.A1 ∘ₗ S.A0
  have hMsym : M.IsSymmetric := by
    intro x y
    simp only [M, LinearMap.add_apply, LinearMap.comp_apply, inner_add_left, inner_add_right]
    rw [S.A0_bin.symm (S.A1 x) y, S.A1_bin.symm x (S.A0 y),
      S.A1_bin.symm (S.A0 x) y, S.A0_bin.symm x (S.A1 y), add_comm]
  have hAppSym : (applyAlice (H_B := H_B) M).IsSymmetric := isSymmetric_applyAlice hMsym
  rw [applyAlice_comp, LinearMap.comp_apply, ← hAppSym S.psi (applyAlice M S.psi),
    show Complex.re ⟪applyAlice M S.psi, applyAlice M S.psi⟫_ℂ = ‖applyAlice M S.psi‖ ^ 2 by
      simpa [RCLike.re_to_complex] using
        (inner_self_eq_norm_sq (𝕜 := ℂ) (applyAlice M S.psi))]
  exact norm_alice_anticomm_sq_le hBias

/-- Expectation-value form of Bob's anticommutator estimate (`main.tex`, Section 4):
`Re⟨ψ | (I ⊗ {B₀, B₁}²) | ψ⟩ ≤ c ε`. -/
theorem bob_anticomm_sq_le {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    Complex.re
        ⟪S.psi, applyBob
          ((S.B0 ∘ₗ S.B1 + S.B1 ∘ₗ S.B0) ∘ₗ (S.B0 ∘ₗ S.B1 + S.B1 ∘ₗ S.B0)) S.psi⟫_ℂ ≤
      cConst * ε := by
  set M := S.B0 ∘ₗ S.B1 + S.B1 ∘ₗ S.B0
  have hMsym : M.IsSymmetric := by
    intro x y
    simp only [M, LinearMap.add_apply, LinearMap.comp_apply, inner_add_left, inner_add_right]
    rw [S.B0_bin.symm (S.B1 x) y, S.B1_bin.symm x (S.B0 y),
      S.B1_bin.symm (S.B0 x) y, S.B0_bin.symm x (S.B1 y), add_comm]
  have hAppSym : (applyBob (H_A := H_A) M).IsSymmetric := isSymmetric_applyBob hMsym
  rw [applyBob_comp, LinearMap.comp_apply, ← hAppSym S.psi (applyBob M S.psi),
    show Complex.re ⟪applyBob M S.psi, applyBob M S.psi⟫_ℂ = ‖applyBob M S.psi‖ ^ 2 by
      simpa [RCLike.re_to_complex] using
        (inner_self_eq_norm_sq (𝕜 := ℂ) (applyBob M S.psi))]
  exact norm_bob_anticomm_sq_le hBias

end TsirelsonAndSOS

end Papers.arxiv_2604_03884
