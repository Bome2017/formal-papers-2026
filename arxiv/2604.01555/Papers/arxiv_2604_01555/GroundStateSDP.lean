module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Wang, David Jansen, Irénée Frerot,
   Marc-Olivier Renou, Victor Magron, Antonio Acín, "Scalable Ground-State Certification of
   Quantum Spin Systems via Structured Noncommutative Polynomial Optimization", arXiv:2604.01555
   (v2), https://arxiv.org/abs/2604.01555v2, DOI: https://doi.org/10.21468/SciPostPhys.21.3.074.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01555.PauliAlgebra
public import PaperLib.Algebra.Star.HermitianSquares
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Ground-State Certification via Noncommutative Polynomial Optimization

Formalizes Section 3 of Wang–Jansen–Frerot–Renou–Magron–Acín (`arXiv:2604.01555v2`) under
standard Lean axioms:
- ground-state optimization (3.1) across eigenvalues, Rayleigh quotients, states, and Hilbert
  space representations;
- the nonnegativity reformulation (3.2) and SOHS SDP hierarchy (3.3)–(3.4);
- the state dual (3.5), truncated moment relaxation (3.6), replacement-rule bridge, and Slater
  strong duality (`λ_d = λ_d^*`) via `HermitianSDP`;
- observable expectation bounds (3.7), symmetry restriction remark, and an `N = 1` witness.
-/

public section

namespace Papers.arxiv_2604_01555

open Complex Matrix
open scoped ComplexOrder

/-! ### 1. Ground-State Functional and Ground-State Energy (3.1) -/

section GroundState

private lemma star_dotProduct_self {α : Type*} [Fintype α] (ψ : α → ℂ) :
    star ψ ⬝ᵥ ψ = ((∑ σ : α, ‖ψ σ‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]

private lemma star_dotProduct_self_re {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (star ψ ⬝ᵥ ψ).re = ∑ σ : α, ‖ψ σ‖ ^ 2 := by
  rw [star_dotProduct_self, Complex.ofReal_re]

private lemma complex_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.le_def.mpr ⟨hr, rfl⟩

/-- State functional `f ↦ ⟨ψ, π(f) ψ⟩` associated with a vector `ψ : SpinConfig N → ℂ`. -/
noncomputable def groundStateFunctional {N : ℕ} (ψ : SpinConfig N → ℂ) :
    PauliAlgebra N →ₗ[ℂ] ℂ where
  toFun f := star ψ ⬝ᵥ (pauliRep f).mulVec ψ
  map_add' f g := by simp [map_add, Matrix.add_mulVec, dotProduct_add]
  map_smul' c f := by simp [map_smul, Matrix.smul_mulVec, dotProduct_smul]

theorem groundStateFunctional_def {N : ℕ} (ψ : SpinConfig N → ℂ) :
    groundStateFunctional ψ =
      { toFun := fun f ↦ star ψ ⬝ᵥ (pauliRep f).mulVec ψ
        map_add' := fun f g ↦ by simp [map_add, Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c f ↦ by simp [map_smul, Matrix.smul_mulVec, dotProduct_smul] } := (rfl)

@[simp, grind =] theorem groundStateFunctional_apply {N : ℕ} (ψ : SpinConfig N → ℂ)
    (f : PauliAlgebra N) :
    groundStateFunctional ψ f = star ψ ⬝ᵥ (pauliRep f).mulVec ψ := (rfl)

theorem isState_groundStateFunctional {N : ℕ} {ψ : SpinConfig N → ℂ}
    (hψ : ∑ σ : SpinConfig N, ‖ψ σ‖ ^ 2 = 1) :
    StarAlgebra.IsState (groundStateFunctional ψ) := by
  rw [StarAlgebra.isState_iff]
  refine ⟨by simp [groundStateFunctional_apply, star_dotProduct_self, hψ], fun f ↦ ?_⟩
  rw [groundStateFunctional_apply, map_mul, map_star, Matrix.star_eq_conjTranspose,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
    star_star, star_dotProduct_self]
  exact complex_ofReal_nonneg (Finset.sum_nonneg fun σ _ ↦ sq_nonneg _)

/-- `pauliRep H` is Hermitian whenever `H : PauliAlgebra N` is self-adjoint. -/
theorem isHermitian_pauliRep {N : ℕ} {H : PauliAlgebra N} (hH : IsSelfAdjoint H) :
    (pauliRep H).IsHermitian := by
  change star (pauliRep H) = pauliRep H; rw [← map_star, hH.star_eq]

/-- Ground-state energy `E_GS` (eq. (3.1)), the infimum of Rayleigh quotients over unit
vectors `ψ : SpinConfig N → ℂ`. -/
noncomputable def groundStateEnergy {N : ℕ} (H : PauliAlgebra N) : ℝ :=
  sInf { r : ℝ | ∃ ψ : SpinConfig N → ℂ,
    (∑ σ : SpinConfig N, ‖ψ σ‖ ^ 2 = 1) ∧ r = (star ψ ⬝ᵥ (pauliRep H).mulVec ψ).re }

theorem groundStateEnergy_def {N : ℕ} (H : PauliAlgebra N) :
    groundStateEnergy H = sInf { r : ℝ | ∃ ψ : SpinConfig N → ℂ,
      (∑ σ : SpinConfig N, ‖ψ σ‖ ^ 2 = 1) ∧ r = (star ψ ⬝ᵥ (pauliRep H).mulVec ψ).re } := (rfl)

private lemma bddBelow_rayleighSet {N : ℕ} (H : PauliAlgebra N) :
    BddBelow { r : ℝ | ∃ ψ : SpinConfig N → ℂ,
      (∑ σ : SpinConfig N, ‖ψ σ‖ ^ 2 = 1) ∧ r = (star ψ ⬝ᵥ (pauliRep H).mulVec ψ).re } := by
  refine ⟨-(∑ σ : SpinConfig N, ∑ τ : SpinConfig N, ‖pauliRep H σ τ‖), ?_⟩
  rintro r ⟨ψ, hψ, rfl⟩
  have hle1 : ∀ σ, ‖ψ σ‖ ≤ 1 := fun σ ↦ by
    have hsq : ‖ψ σ‖ ^ 2 ≤ ∑ τ : SpinConfig N, ‖ψ τ‖ ^ 2 :=
      Finset.single_le_sum (fun τ _ ↦ sq_nonneg ‖ψ τ‖) (Finset.mem_univ σ)
    rw [hψ] at hsq; nlinarith [norm_nonneg (ψ σ)]
  have hbound : ‖star ψ ⬝ᵥ (pauliRep H).mulVec ψ‖ ≤
      ∑ σ : SpinConfig N, ∑ τ : SpinConfig N, ‖pauliRep H σ τ‖ := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_))
    rw [Pi.star_apply, norm_mul, norm_mul, norm_star]
    calc ‖ψ σ‖ * (‖pauliRep H σ τ‖ * ‖ψ τ‖) ≤ 1 * (‖pauliRep H σ τ‖ * 1) := by
          gcongr <;> exact hle1 _
      _ = ‖pauliRep H σ τ‖ := by ring
  linarith [neg_le_abs (star ψ ⬝ᵥ (pauliRep H).mulVec ψ).re,
    (Complex.abs_re_le_norm (star ψ ⬝ᵥ (pauliRep H).mulVec ψ)).trans hbound]

/-- Every normalized state vector has energy expectation at least `groundStateEnergy H`. -/
theorem groundStateEnergy_le_rayleigh {N : ℕ} {H : PauliAlgebra N} {ψ : SpinConfig N → ℂ}
    (hψ : ∑ σ : SpinConfig N, ‖ψ σ‖ ^ 2 = 1) :
    groundStateEnergy H ≤ (star ψ ⬝ᵥ (pauliRep H).mulVec ψ).re :=
  csInf_le (bddBelow_rayleighSet H) ⟨ψ, hψ, rfl⟩

private lemma posSemidef_sub_smul_one_of_le_eigenvalues {N : ℕ} {H : PauliAlgebra N}
    (hH : IsSelfAdjoint H) {μ : ℝ}
    (hμ : ∀ i : SpinConfig N, μ ≤ (isHermitian_pauliRep hH).eigenvalues i) :
    (pauliRep (H - (μ : ℂ) • 1)).PosSemidef := by
  let hA := isHermitian_pauliRep hH
  let e := Unitary.conjStarAlgAut ℂ (SpinMatrix N) hA.eigenvectorUnitary
  have hdiag : (Matrix.diagonal fun i : SpinConfig N ↦
      ((hA.eigenvalues i - μ : ℝ) : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ complex_ofReal_nonneg (sub_nonneg.mpr (hμ i))
  have heq : pauliRep (H - (μ : ℂ) • 1) = (hA.eigenvectorUnitary : SpinMatrix N) *
      Matrix.diagonal (fun i : SpinConfig N ↦ ((hA.eigenvalues i - μ : ℝ) : ℂ)) *
      (hA.eigenvectorUnitary : SpinMatrix N)ᴴ := by
    rw [map_sub, map_smul, map_one]
    conv_lhs =>
      rw [hA.spectral_theorem, ← map_one e, ← map_smul e, ← map_sub e,
        Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_sub]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [heq]
  exact hdiag.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : SpinMatrix N)

private lemma re_sub_smul_one_dotProduct {N : ℕ} (H : PauliAlgebra N) (μ : ℝ)
    {ψ : SpinConfig N → ℂ} (hψ : ∑ σ : SpinConfig N, ‖ψ σ‖ ^ 2 = 1) :
    (star ψ ⬝ᵥ (pauliRep (H - (μ : ℂ) • 1)).mulVec ψ).re =
      (star ψ ⬝ᵥ (pauliRep H).mulVec ψ).re - μ := by
  rw [map_sub, map_smul, map_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, star_dotProduct_self_re, hψ]; ring

/-- For self-adjoint `H`, `groundStateEnergy H` equals the smallest eigenvalue of `π(H)`. -/
theorem groundStateEnergy_eq_inf'_eigenvalues {N : ℕ} {H : PauliAlgebra N}
    (hH : IsSelfAdjoint H) :
    groundStateEnergy H =
      Finset.univ.inf' Finset.univ_nonempty (isHermitian_pauliRep hH).eigenvalues := by
  let hA := isHermitian_pauliRep hH
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
  let ψ₀ : SpinConfig N → ℂ := ⇑(hA.eigenvectorBasis i₀)
  have hψ₀ : ∑ σ : SpinConfig N, ‖ψ₀ σ‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq (hA.eigenvectorBasis i₀),
      hA.eigenvectorBasis.orthonormal.1 i₀, one_pow]
  have heig : (star ψ₀ ⬝ᵥ (pauliRep H).mulVec ψ₀).re =
      Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues := by
    simpa [ψ₀, RCLike.re_to_complex] using (hA.eigenvalues_eq i₀).symm.trans hi₀.symm
  refine le_antisymm (by rw [← heig]; exact groundStateEnergy_le_rayleigh hψ₀) ?_
  refine le_csInf ⟨_, ψ₀, hψ₀, heig.symm⟩ fun r ⟨ψ, hψ, heq⟩ ↦ ?_
  have hpsd := posSemidef_sub_smul_one_of_le_eigenvalues hH
    (μ := Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues)
    fun i ↦ Finset.inf'_le hA.eigenvalues (Finset.mem_univ i)
  have hnonneg := (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg ψ)).1
  rw [Complex.zero_re, re_sub_smul_one_dotProduct H _ hψ, ← heq] at hnonneg; linarith

/-- Attainment of `groundStateEnergy H` by an eigenvector `ψ₀` of `π(H)`. -/
theorem exists_unitVec_rayleigh_eq_groundStateEnergy {N : ℕ} {H : PauliAlgebra N}
    (hH : IsSelfAdjoint H) :
    ∃ ψ : SpinConfig N → ℂ, (∑ σ : SpinConfig N, ‖ψ σ‖ ^ 2 = 1) ∧
      (pauliRep H).mulVec ψ = (groundStateEnergy H : ℂ) • ψ ∧
      (star ψ ⬝ᵥ (pauliRep H).mulVec ψ).re = groundStateEnergy H := by
  let hA := isHermitian_pauliRep hH
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
  let ψ : SpinConfig N → ℂ := ⇑(hA.eigenvectorBasis i₀)
  have hψ : ∑ σ : SpinConfig N, ‖ψ σ‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq (hA.eigenvectorBasis i₀),
      hA.eigenvectorBasis.orthonormal.1 i₀, one_pow]
  have hE : hA.eigenvalues i₀ = groundStateEnergy H :=
    hi₀.symm.trans (groundStateEnergy_eq_inf'_eigenvalues hH).symm
  have hmul : (pauliRep H).mulVec ψ = (groundStateEnergy H : ℂ) • ψ := by
    have hm := hA.mulVec_eigenvectorBasis i₀; rw [hE] at hm
    ext σ; simpa [ψ, Complex.real_smul] using congrFun hm σ
  have hray : (star ψ ⬝ᵥ (pauliRep H).mulVec ψ).re = groundStateEnergy H := by
    rw [hmul, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, star_dotProduct_self_re, hψ]; ring
  exact ⟨ψ, hψ, hmul, hray⟩

/-- Every algebraic state `ℓ` on `PauliAlgebra N` has `(ℓ H).re ≥ groundStateEnergy H`. -/
theorem groundStateEnergy_le_state {N : ℕ} {H : PauliAlgebra N} (hH : IsSelfAdjoint H)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : StarAlgebra.IsState ℓ) :
    groundStateEnergy H ≤ (ℓ H).re := by
  have hpsd : IsNonneg (H - (groundStateEnergy H : ℂ) • 1) := by
    rw [isNonneg_iff]; exact posSemidef_sub_smul_one_of_le_eigenvalues hH fun i ↦ by
      rw [groundStateEnergy_eq_inf'_eigenvalues hH]; exact Finset.inf'_le _ (Finset.mem_univ i)
  have hsohs := (isNonneg_iff_isSumOfHermitianSquares _).mp hpsd
  have hpos := (Complex.le_def.mp (hℓ.apply_nonneg_of_isSumOfHermitianSquares hsohs)).1
  rw [Complex.zero_re, map_sub, map_smul, hℓ.map_one, smul_eq_mul, mul_one, Complex.sub_re,
    Complex.ofReal_re] at hpos; linarith

/-- Attainment of `groundStateEnergy H` among algebraic states on `PauliAlgebra N`. -/
theorem exists_isState_eq_groundStateEnergy {N : ℕ} {H : PauliAlgebra N} (hH : IsSelfAdjoint H) :
    ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ, StarAlgebra.IsState ℓ ∧ (ℓ H).re = groundStateEnergy H := by
  obtain ⟨ψ, hψ, _, hray⟩ := exists_unitVec_rayleigh_eq_groundStateEnergy hH
  exact ⟨groundStateFunctional ψ, isState_groundStateFunctional hψ, hray⟩

/-- Universal `*`-algebraic lower bound for (3.1): any representation satisfying the Pauli
relations evaluated on any state gives energy at least `groundStateEnergy H`. -/
theorem groundStateEnergy_le_lift_state {N : ℕ} {H : PauliAlgebra N} (hH : IsSelfAdjoint H)
    {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    (S : Fin N → PauliAxis → B) (h_sa : ∀ i a, IsSelfAdjoint (S i a))
    (h_sq : ∀ i a, S i a * S i a = 1)
    (h_xy : ∀ i, S i .x * S i .y = Complex.I • S i .z)
    (h_yz : ∀ i, S i .y * S i .z = Complex.I • S i .x)
    (h_zx : ∀ i, S i .z * S i .x = Complex.I • S i .y)
    (h_anti : ∀ i a b, a ≠ b → S i a * S i b + S i b * S i a = 0)
    (h_comm : ∀ i j, i ≠ j → ∀ b c, S i b * S j c = S j c * S i b)
    {φ : B →ₗ[ℂ] ℂ} (hφ : StarAlgebra.IsState φ) :
    groundStateEnergy H ≤
      (φ (pauliAlgebraLift S h_sa h_sq h_xy h_yz h_zx h_anti h_comm H)).re :=
  groundStateEnergy_le_state hH
    (hφ.comp (pauliAlgebraLift S h_sa h_sq h_xy h_yz h_zx h_anti h_comm))

/-- Hilbert-space Rayleigh quotient lower bound for (3.1) on any complex Hilbert space `ℋ`. -/
theorem groundStateEnergy_le_hilbert_rayleigh {N : ℕ} {H : PauliAlgebra N} (hH : IsSelfAdjoint H)
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (S : Fin N → PauliAxis → (ℋ →L[ℂ] ℋ)) (h_sa : ∀ i a, IsSelfAdjoint (S i a))
    (h_sq : ∀ i a, S i a * S i a = 1)
    (h_xy : ∀ i, S i .x * S i .y = Complex.I • S i .z)
    (h_yz : ∀ i, S i .y * S i .z = Complex.I • S i .x)
    (h_zx : ∀ i, S i .z * S i .x = Complex.I • S i .y)
    (h_anti : ∀ i a b, a ≠ b → S i a * S i b + S i b * S i a = 0)
    (h_comm : ∀ i j, i ≠ j → ∀ b c, S i b * S j c = S j c * S i b)
    {ψ : ℋ} (hψ : ‖ψ‖ = 1) :
    groundStateEnergy H ≤
      (@inner ℂ ℋ _ ψ (pauliAlgebraLift S h_sa h_sq h_xy h_yz h_zx h_anti h_comm H ψ)).re := by
  let φ : (ℋ →L[ℂ] ℋ) →ₗ[ℂ] ℂ :=
    { toFun := fun T ↦ @inner ℂ ℋ _ ψ (T ψ)
      map_add' := fun _ _ ↦ by simp [inner_add_right]
      map_smul' := fun _ _ ↦ by simp [inner_smul_right] }
  have hφ : StarAlgebra.IsState φ := (StarAlgebra.isState_iff φ).mpr
    ⟨by change @inner ℂ ℋ _ ψ ((1 : ℋ →L[ℂ] ℋ) ψ) = 1; simp [inner_self_eq_norm_sq_to_K, hψ],
     fun T ↦ by
      change 0 ≤ @inner ℂ ℋ _ ψ ((star T * T) ψ)
      have hmul : (star T * T) ψ = ContinuousLinearMap.adjoint T (T ψ) := rfl
      rw [hmul, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      exact pow_nonneg (complex_ofReal_nonneg (norm_nonneg (T ψ))) 2⟩
  exact groundStateEnergy_le_lift_state hH S h_sa h_sq h_xy h_yz h_zx h_anti h_comm hφ

/-- Existence of a Hilbert-space realization attaining `groundStateEnergy H` in (3.1). -/
theorem exists_hilbert_rayleigh_eq_groundStateEnergy {N : ℕ} {H : PauliAlgebra N}
    (hH : IsSelfAdjoint H) :
    ∃ (S : Fin N → PauliAxis → (EuclideanSpace ℂ (SpinConfig N) →L[ℂ]
        EuclideanSpace ℂ (SpinConfig N)))
      (h_sa : ∀ i a, IsSelfAdjoint (S i a)) (h_sq : ∀ i a, S i a * S i a = 1)
      (h_xy : ∀ i, S i .x * S i .y = Complex.I • S i .z)
      (h_yz : ∀ i, S i .y * S i .z = Complex.I • S i .x)
      (h_zx : ∀ i, S i .z * S i .x = Complex.I • S i .y)
      (h_anti : ∀ i a b, a ≠ b → S i a * S i b + S i b * S i a = 0)
      (h_comm : ∀ i j, i ≠ j → ∀ b c, S i b * S j c = S j c * S i b)
      (ψ : EuclideanSpace ℂ (SpinConfig N)), ‖ψ‖ = 1 ∧
      (@inner ℂ _ _ ψ (pauliAlgebraLift S h_sa h_sq h_xy h_yz h_zx h_anti h_comm H ψ)).re =
        groundStateEnergy H := by
  let toCLM : SpinMatrix N →⋆ₐ[ℂ]
      (EuclideanSpace ℂ (SpinConfig N) →L[ℂ] EuclideanSpace ℂ (SpinConfig N)) :=
    Matrix.toEuclideanCLM.toStarAlgHom
  let S := fun i a ↦ toCLM (pauliRep (sigma i a))
  have h_sa : ∀ i a, IsSelfAdjoint (S i a) := fun i a ↦ by
    change star (toCLM (pauliRep (sigma i a))) = _; rw [← map_star, ← map_star, star_sigma]
  have h_sq : ∀ i a, S i a * S i a = 1 := fun i a ↦ by simp [S, ← map_mul]
  have h_xy : ∀ i, S i .x * S i .y = Complex.I • S i .z := fun i ↦ by
    simp only [S, ← map_mul, sigma_x_mul_y, map_smul]
  have h_yz : ∀ i, S i .y * S i .z = Complex.I • S i .x := fun i ↦ by
    simp only [S, ← map_mul, sigma_y_mul_z, map_smul]
  have h_zx : ∀ i, S i .z * S i .x = Complex.I • S i .y := fun i ↦ by
    simp only [S, ← map_mul, sigma_z_mul_x, map_smul]
  have h_anti : ∀ i a b, a ≠ b → S i a * S i b + S i b * S i a = 0 := fun i a b hab ↦ by
    simp only [S, ← map_mul, ← map_add, sigma_anticomm hab, map_zero]
  have h_comm : ∀ i j, i ≠ j → ∀ b c, S i b * S j c = S j c * S i b := fun i j hij b c ↦ by
    simp only [S, ← map_mul, sigma_mul_comm_of_ne hij b c]
  have hcomp : pauliAlgebraLift S h_sa h_sq h_xy h_yz h_zx h_anti h_comm = toCLM.comp pauliRep := by
    ext i a; simp [S]
  obtain ⟨ψ₀, hψ₀, _, hray⟩ := exists_unitVec_rayleigh_eq_groundStateEnergy hH
  let ψ : EuclideanSpace ℂ (SpinConfig N) := WithLp.toLp 2 ψ₀
  have hnorm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; exact hψ₀
    nlinarith [norm_nonneg ψ]
  refine ⟨S, h_sa, h_sq, h_xy, h_yz, h_zx, h_anti, h_comm, ψ, hnorm, ?_⟩
  rw [hcomp, StarAlgHom.comp_apply]
  have hin : @inner ℂ _ _ ψ (toCLM (pauliRep H) ψ) = star ψ₀ ⬝ᵥ (pauliRep H).mulVec ψ₀ := by
    have happ : toCLM (pauliRep H) ψ = WithLp.toLp 2 ((pauliRep H).mulVec ψ₀) :=
      Matrix.toEuclideanCLM_toLp (pauliRep H) ψ₀
    rw [happ, PiLp.inner_apply]
    simp [ψ, dotProduct, RCLike.inner_apply, mul_comm]
  rw [hin, hray]

end GroundState

/-! ### 2. Nonnegativity Reformulation (3.2) -/

section NonnegReformulation

/-- Nonnegativity lower bound `sup { λ : ℝ | H - λ • 1 ⪰ 0 }` (eq. (3.2)). -/
noncomputable def nonnegLowerBound {N : ℕ} (H : PauliAlgebra N) : ℝ :=
  sSup { μ : ℝ | IsNonneg (H - (μ : ℂ) • 1) }

theorem nonnegLowerBound_def {N : ℕ} (H : PauliAlgebra N) :
    nonnegLowerBound H = sSup { μ : ℝ | IsNonneg (H - (μ : ℂ) • 1) } := (rfl)

/-- For self-adjoint `H`, `H - μ • 1 ⪰ 0` iff `μ ≤ groundStateEnergy H`. -/
theorem isNonneg_sub_iff_le_groundStateEnergy {N : ℕ} {H : PauliAlgebra N}
    (hH : IsSelfAdjoint H) (μ : ℝ) :
    IsNonneg (H - (μ : ℂ) • 1) ↔ μ ≤ groundStateEnergy H := by
  constructor
  · intro hnn
    obtain ⟨ψ, hψ, _, hray⟩ := exists_unitVec_rayleigh_eq_groundStateEnergy hH
    have hpos := (Complex.le_def.mp ((isNonneg_iff _).mp hnn |>.dotProduct_mulVec_nonneg ψ)).1
    rw [Complex.zero_re, re_sub_smul_one_dotProduct H μ hψ, hray] at hpos; linarith
  · intro hle; rw [isNonneg_iff]
    exact posSemidef_sub_smul_one_of_le_eigenvalues hH fun i ↦ hle.trans
      (by rw [groundStateEnergy_eq_inf'_eigenvalues hH]; exact Finset.inf'_le _ (Finset.mem_univ i))

/-- Equivalence of (3.1) and (3.2): `nonnegLowerBound H = groundStateEnergy H`. -/
theorem nonnegLowerBound_eq_groundStateEnergy {N : ℕ} {H : PauliAlgebra N}
    (hH : IsSelfAdjoint H) : nonnegLowerBound H = groundStateEnergy H := by
  rw [nonnegLowerBound_def]
  exact le_antisymm
    (csSup_le ⟨groundStateEnergy H, (isNonneg_sub_iff_le_groundStateEnergy hH _).mpr le_rfl⟩
      fun μ hμ ↦ (isNonneg_sub_iff_le_groundStateEnergy hH μ).mp hμ)
    (le_csSup ⟨groundStateEnergy H, fun μ hμ ↦
      (isNonneg_sub_iff_le_groundStateEnergy hH μ).mp hμ⟩
      ((isNonneg_sub_iff_le_groundStateEnergy hH _).mpr le_rfl))

/-- Attainment of the supremum in (3.2) at `μ = nonnegLowerBound H`. -/
theorem isNonneg_sub_nonnegLowerBound {N : ℕ} {H : PauliAlgebra N} (hH : IsSelfAdjoint H) :
    IsNonneg (H - (nonnegLowerBound H : ℂ) • 1) := by
  rw [nonnegLowerBound_eq_groundStateEnergy hH, isNonneg_sub_iff_le_groundStateEnergy hH]

end NonnegReformulation

/-! ### 3. SOHS SDP Strengthening (3.3)–(3.4) -/

section SOHSStrengthening

/-- SOHS SDP relaxation value `λ_d` (eq. (3.3)). -/
noncomputable def sohsLowerBound {N : ℕ} (H : PauliAlgebra N) (d : ℕ) : ℝ :=
  sSup { μ : ℝ | ∃ G : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ,
    G.PosSemidef ∧ H - (μ : ℂ) • 1 = pauliGramPoly G }

theorem sohsLowerBound_def {N : ℕ} (H : PauliAlgebra N) (d : ℕ) :
    sohsLowerBound H d = sSup { μ : ℝ | ∃ G : Matrix (BoundedPauliString N d)
      (BoundedPauliString N d) ℂ, G.PosSemidef ∧ H - (μ : ℂ) • 1 = pauliGramPoly G } := (rfl)

private lemma pauliGramPoly_real_smul {N d : ℕ} (r : ℝ)
    (G : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ) :
    pauliGramPoly (r • G) = (r : ℂ) • pauliGramPoly G := by
  have h : r • G = (r : ℂ) • G := by ext u v; simp [Complex.real_smul]
  rw [h, pauliGramPoly_smul]

private lemma pauliGramPoly_sub {N d : ℕ}
    (A B : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ) :
    pauliGramPoly (A - B) = pauliGramPoly A - pauliGramPoly B := by
  rw [sub_eq_add_neg, pauliGramPoly_add, ← neg_one_smul ℂ B, pauliGramPoly_smul, neg_one_smul,
    ← sub_eq_add_neg]

private lemma pauliGramPoly_sum {N d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ) :
    pauliGramPoly (∑ x ∈ s, f x) = ∑ x ∈ s, pauliGramPoly (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, pauliGramPoly_add, ih, Finset.sum_insert hx]

private lemma pauliGramPoly_conjTranspose {N d : ℕ}
    (A : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ) :
    pauliGramPoly Aᴴ = star (pauliGramPoly A) := by
  rw [pauliGramPoly_def, pauliGramPoly_def, star_sum]
  simp_rw [star_sum, star_smul, star_mul, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.conjTranspose_apply]

private lemma pauliGramPoly_single {N d : ℕ} (u v : BoundedPauliString N d) :
    pauliGramPoly (Matrix.single u v (1 : ℂ)) =
      star (pauliMonomial u.1) * pauliMonomial v.1 := by
  classical
  rw [pauliGramPoly_def]
  rw [Finset.sum_eq_single u (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx.symm])
    (fun h ↦ absurd (Finset.mem_univ u) h),
    Finset.sum_eq_single v (fun y _ hy ↦ by simp [hy.symm])
    (fun h ↦ absurd (Finset.mem_univ v) h)]
  simp

private lemma exists_posSemidef_gramPoly_mono {N d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {G : Matrix (BoundedPauliString N d₁) (BoundedPauliString N d₁) ℂ} (hG : G.PosSemidef) :
    ∃ G' : Matrix (BoundedPauliString N d₂) (BoundedPauliString N d₂) ℂ,
      G'.PosSemidef ∧ pauliGramPoly G' = pauliGramPoly G := by
  classical
  obtain ⟨A, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hG
  let A' : Matrix (BoundedPauliString N d₁) (BoundedPauliString N d₂) ℂ :=
    fun k w ↦ if hw : pauliStringDeg w.1 ≤ d₁ then A k ⟨w.1, hw⟩ else 0
  refine ⟨A'ᴴ * A', Matrix.posSemidef_conjTranspose_mul_self A', ?_⟩
  rw [pauliGramPoly_conjTranspose_mul_self, pauliGramPoly_conjTranspose_mul_self]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrow : (∑ w : BoundedPauliString N d₂, A' k w • pauliMonomial w.1) =
      ∑ w : BoundedPauliString N d₁, A k w • pauliMonomial w.1 := by
    let s := Finset.univ.filter fun w : BoundedPauliString N d₂ ↦ pauliStringDeg w.1 ≤ d₁
    rw [← Finset.sum_subset s.subset_univ fun w _ hw ↦ by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp [A', hw]]
    symm
    exact Finset.sum_nbij
      (fun w : BoundedPauliString N d₁ ↦ (⟨w.1, w.2.trans hd⟩ : BoundedPauliString N d₂))
      (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
      (fun _ _ _ _ h ↦
        Subtype.ext (congrArg (Subtype.val : BoundedPauliString N d₂ → PauliString N) h))
      (fun (w : BoundedPauliString N d₂) hw ↦
        ⟨⟨w.1, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
      (fun w _ ↦ by simp [A', w.2])
  rw [hrow]

private lemma mulOptionPauli_none_left (v : Option PauliAxis) :
    mulOptionPauli none v = (.one, v) := by
  have hm := pauliOptionMatrix_mul none v
  rw [pauliOptionMatrix_none, one_mul] at hm
  have htr := congrArg (fun M ↦ (pauliOptionMatrix v * M).trace) hm
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliOptionMatrix_mul,
    ↓reduceIte] at htr
  have hr : v = (mulOptionPauli none v).2 := by by_contra hne; simp [hne] at htr
  rw [← hr, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at htr
  have hc : (mulOptionPauli none v).1.toComplex = 1 :=
    mul_right_cancel₀ (by norm_num) (htr.symm.trans (one_mul 2).symm)
  exact Prod.ext (PauliPhase.toComplex_injective (hc.trans PauliPhase.toComplex_one.symm)) hr.symm

private lemma mulOptionPauli_none_right (u : Option PauliAxis) :
    mulOptionPauli u none = (.one, u) := by
  have hm := pauliOptionMatrix_mul u none
  rw [pauliOptionMatrix_none, mul_one] at hm
  have htr := congrArg (fun M ↦ (pauliOptionMatrix u * M).trace) hm
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliOptionMatrix_mul,
    ↓reduceIte] at htr
  have hr : u = (mulOptionPauli u none).2 := by by_contra hne; simp [hne] at htr
  rw [← hr, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at htr
  have hc : (mulOptionPauli u none).1.toComplex = 1 :=
    mul_right_cancel₀ (by norm_num) (htr.symm.trans (one_mul 2).symm)
  exact Prod.ext (PauliPhase.toComplex_injective (hc.trans PauliPhase.toComplex_one.symm)) hr.symm

private lemma exists_split_boundedPauliString {N d : ℕ} {p : PauliString N}
    (hp : pauliStringDeg p ≤ 2 * d) :
    ∃ p₁ p₂ : BoundedPauliString N d,
      mulPauliString p₁.1 p₂.1 = (.one, p) ∧ mulPauliString p₂.1 p₁.1 = (.one, p) := by
  classical
  let L := (pauliStringSupport p).sort (· ≤ ·)
  let L₁ := L.take d; let L₂ := L.drop d
  have hdisj : L₁.Disjoint L₂ := List.disjoint_iff_ne.mpr
    (List.nodup_append.mp (by rw [List.take_append_drop]; exact Finset.sort_nodup _ _)).2.2
  let q₁ : PauliString N := fun i ↦ if i ∈ L₁ then p i else none
  let q₂ : PauliString N := fun i ↦ if i ∈ L₂ then p i else none
  have hq₁_deg : pauliStringDeg q₁ ≤ d := by
    rw [pauliStringDeg_def]
    refine (Finset.card_le_card fun i hi ↦ ?_).trans
      ((List.toFinset_card_le L₁).trans (List.length_take_le d L))
    rw [mem_pauliStringSupport] at hi
    by_cases hi1 : i ∈ L₁; exacts [List.mem_toFinset.mpr hi1, by simp [q₁, hi1] at hi]
  have hq₂_deg : pauliStringDeg q₂ ≤ d := by
    rw [pauliStringDeg_def]
    have hL_len : L.length = pauliStringDeg p := by
      rw [pauliStringDeg_def]; exact Finset.length_sort _
    refine (Finset.card_le_card fun i hi ↦ ?_).trans
      ((List.toFinset_card_le L₂).trans (by rw [List.length_drop]; omega))
    rw [mem_pauliStringSupport] at hi
    by_cases hi2 : i ∈ L₂; exacts [List.mem_toFinset.mpr hi2, by simp [q₂, hi2] at hi]
  have hopt : ∀ i : Fin N, mulOptionPauli (q₁ i) (q₂ i) = (.one, p i) ∧
      mulOptionPauli (q₂ i) (q₁ i) = (.one, p i) := fun i ↦ by
    cases hpi : p i with
    | none => simp [q₁, q₂, hpi]
    | some a =>
      have hiL : i ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (by simp [hpi])
      rw [← List.take_append_drop d L, List.mem_append] at hiL
      rcases hiL with hi1 | hi2
      · have hi1' : i ∈ L₁ := hi1
        have hi2' : i ∉ L₂ := fun h ↦ hdisj hi1' h
        simp [q₁, q₂, hpi, hi1', hi2', mulOptionPauli_none_right, mulOptionPauli_none_left]
      · have hi2' : i ∈ L₂ := hi2
        have hi1' : i ∉ L₁ := fun h ↦ hdisj h hi2'
        simp [q₁, q₂, hpi, hi1', hi2', mulOptionPauli_none_left, mulOptionPauli_none_right]
  have hfold : ∀ l : List PauliPhase, (∀ x ∈ l, x = .one) →
      l.foldl PauliPhase.mul .one = .one := fun l hl ↦ by
    induction l with | nil => rfl | cons x t ih =>
      rw [List.foldl_cons, hl x (by simp), PauliPhase.one_mul]
      exact ih fun y hy ↦ hl y (by simp [hy])
  refine ⟨⟨q₁, hq₁_deg⟩, ⟨q₂, hq₂_deg⟩, ?_, ?_⟩
  · rw [mulPauliString_def]
    exact Prod.ext (hfold _ fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; rw [(hopt i).1])
      (funext fun i ↦ congrArg Prod.snd (hopt i).1)
  · rw [mulPauliString_def]
    exact Prod.ext (hfold _ fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; rw [(hopt i).2])
      (funext fun i ↦ congrArg Prod.snd (hopt i).2)

private lemma pauli_term_gram {N d : ℕ} (p : BoundedPauliString N (2 * d)) (c : ℝ) :
    ∃ G : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ,
      G.PosSemidef ∧ pauliGramPoly G = (c : ℂ) • pauliMonomial p.1 + ((|c| : ℝ) : ℂ) • 1 := by
  classical
  obtain ⟨p₁, p₂, h12, h21⟩ := exists_split_boundedPauliString p.2
  let s : ℝ := if 0 ≤ c then 1 else -1
  let α : ℂ := ((Real.sqrt (|c| / 2) : ℝ) : ℂ)
  let A : Matrix (Fin 1) (BoundedPauliString N d) ℂ :=
    fun _ u ↦ (if u = p₁ then α else 0) + (if u = p₂ then α * (s : ℂ) else 0)
  refine ⟨Aᴴ * A, Matrix.posSemidef_conjTranspose_mul_self A, ?_⟩
  rw [pauliGramPoly_conjTranspose_mul_self, Finset.univ_unique, Finset.sum_singleton]
  have hsum : (∑ u : BoundedPauliString N d, A default u • pauliMonomial u.1) =
      α • pauliMonomial p₁.1 + (α * (s : ℂ)) • pauliMonomial p₂.1 := by
    simp [A, add_smul, Finset.sum_add_distrib]
  have hm12 : pauliMonomial p₁.1 * pauliMonomial p₂.1 = pauliMonomial p.1 := by
    rw [pauliMonomial_mul_pauliMonomial, stringProdCoeff_def, stringProdMonomial_def, h12]; simp
  have hm21 : pauliMonomial p₂.1 * pauliMonomial p₁.1 = pauliMonomial p.1 := by
    rw [pauliMonomial_mul_pauliMonomial, stringProdCoeff_def, stringProdMonomial_def, h21]; simp
  have hα_mul : α * α = ((|c| / 2 : ℝ) : ℂ) := by
    dsimp [α]; norm_cast; exact Real.mul_self_sqrt (by positivity)
  have hss : (s : ℂ) * (s : ℂ) = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hsc : ((|c| / 2 : ℝ) : ℂ) * (2 * (s : ℂ)) = (c : ℂ) := by
    have hr : (|c| / 2) * (2 * s) = c := by
      dsimp [s]; split_ifs with h <;> [rw [abs_of_nonneg h]; (push Not at h; rw [abs_of_neg h])] <;>
        ring
    exact_mod_cast hr
  rw [hsum, star_add, star_smul, star_smul, show star α = α by simp [α],
    show star (α * (s : ℂ)) = α * (s : ℂ) by simp [α], star_pauliMonomial, star_pauliMonomial,
    add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, pauliMonomial_mul_self, hm12, hm21]
  rw [show (α * (s : ℂ)) * α = (α * α) * (s : ℂ) by ring,
    show α * (α * (s : ℂ)) = (α * α) * (s : ℂ) by ring,
    show (α * (s : ℂ)) * (α * (s : ℂ)) = (α * α) * ((s : ℂ) * (s : ℂ)) by ring,
    hα_mul, hss, mul_one]
  calc _ = (((|c| / 2 : ℝ) : ℂ) * (2 * (s : ℂ))) • pauliMonomial p.1 +
        (((|c| / 2 : ℝ) : ℂ) + ((|c| / 2 : ℝ) : ℂ)) • (1 : PauliAlgebra N) := by module
    _ = (c : ℂ) • pauliMonomial p.1 + ((|c| : ℝ) : ℂ) • 1 := by
        rw [hsc]; congr 2; push_cast; ring

private lemma exists_posSemidef_gramPoly_sub_smul {N d : ℕ} {H : PauliAlgebra N}
    (hH : IsSelfAdjoint H) (hdeg : pauliDeg H ≤ 2 * d) :
    ∃ (μ : ℝ) (G : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ),
      G.PosSemidef ∧ H - (μ : ℂ) • 1 = pauliGramPoly G := by
  have hc_eq : ∀ p : PauliString N, ((pauliCoeff p H).re : ℂ) = pauliCoeff p H :=
    fun p ↦ Complex.ext rfl ((isSelfAdjoint_iff_forall_pauliCoeff_im_zero H).mp hH p).symm
  choose Gp hGp_psd hGp_eq using fun p : BoundedPauliString N (2 * d) ↦
    pauli_term_gram (N := N) (d := d) p ((pauliCoeff p.1 H).re)
  let μ : ℝ := -∑ p : BoundedPauliString N (2 * d), |(pauliCoeff p.1 H).re|
  refine ⟨μ, ∑ p, Gp p, Matrix.posSemidef_sum Finset.univ fun p _ ↦ hGp_psd p, ?_⟩
  rw [pauliGramPoly_sum]; simp_rw [hGp_eq, Finset.sum_add_distrib]
  have hH_sum : H = ∑ p : BoundedPauliString N (2 * d),
      ((pauliCoeff p.1 H).re : ℂ) • pauliMonomial p.1 := by
    conv_lhs => rw [eq_sum_boundedPauliString_of_pauliDeg_le hdeg]
    simp_rw [hc_eq]
  rw [← hH_sum]; simp only [μ, Complex.ofReal_neg, Complex.ofReal_sum, neg_smul, sub_neg_eq_add,
    Finset.sum_smul]

private lemma bddAbove_sohsSet {N d : ℕ} {H : PauliAlgebra N} (hH : IsSelfAdjoint H) :
    BddAbove { μ : ℝ | ∃ G : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ,
      G.PosSemidef ∧ H - (μ : ℂ) • 1 = pauliGramPoly G } :=
  ⟨groundStateEnergy H, fun μ ⟨G, hG, hμ⟩ ↦ (isNonneg_sub_iff_le_groundStateEnergy hH μ).mp
    (hμ ▸ (isNonneg_iff_isSumOfHermitianSquares _).mpr
      ((isSumOfHermitianSquares_iff_exists_posSemidef _).mpr ⟨d, G, hG, rfl⟩))⟩

/-- Monotonicity of the SOHS relaxation hierarchy (eq. (3.4)): `λ_d ≤ λ_{d+1}`. -/
theorem sohsLowerBound_mono {N : ℕ} {H : PauliAlgebra N} (hH : IsSelfAdjoint H) {d : ℕ}
    (hdeg : pauliDeg H ≤ 2 * d) : sohsLowerBound H d ≤ sohsLowerBound H (d + 1) := by
  rw [sohsLowerBound_def, sohsLowerBound_def]
  obtain ⟨μ₀, G₀, hG₀, hG₀eq⟩ := exists_posSemidef_gramPoly_sub_smul hH hdeg
  refine csSup_le ⟨μ₀, G₀, hG₀, hG₀eq⟩ fun μ ⟨G, hG, hGeq⟩ ↦ ?_
  obtain ⟨G', hG', hG'eq⟩ := exists_posSemidef_gramPoly_mono (Nat.le_succ d) hG
  exact le_csSup (bddAbove_sohsSet hH) ⟨G', hG', hGeq.trans hG'eq.symm⟩

/-- Every finite-level SOHS relaxation lower-bounds `groundStateEnergy H` (eq. (3.4)). -/
theorem sohsLowerBound_le_groundStateEnergy {N : ℕ} {H : PauliAlgebra N} (hH : IsSelfAdjoint H)
    {d : ℕ} (hdeg : pauliDeg H ≤ 2 * d) : sohsLowerBound H d ≤ groundStateEnergy H := by
  rw [sohsLowerBound_def]
  obtain ⟨μ₀, G₀, hG₀, hG₀eq⟩ := exists_posSemidef_gramPoly_sub_smul hH hdeg
  exact csSup_le ⟨μ₀, G₀, hG₀, hG₀eq⟩ fun μ ⟨G, hG, hGeq⟩ ↦
    (isNonneg_sub_iff_le_groundStateEnergy hH μ).mp
      (hGeq ▸ (isNonneg_iff_isSumOfHermitianSquares _).mpr
        ((isSumOfHermitianSquares_iff_exists_posSemidef _).mpr ⟨d, G, hG, rfl⟩))

/-- Finite-level convergence of the SOHS hierarchy: `λ_d = E_GS` for all `d ≥ N` (eq. (3.4)). -/
theorem sohsLowerBound_eq_groundStateEnergy_of_le {N : ℕ} {H : PauliAlgebra N}
    (hH : IsSelfAdjoint H) {d : ℕ} (hd : N ≤ d) :
    sohsLowerBound H d = groundStateEnergy H := by
  have hdeg : pauliDeg H ≤ 2 * d := (pauliDeg_le_site H).trans (by omega)
  refine le_antisymm (sohsLowerBound_le_groundStateEnergy hH hdeg) ?_
  obtain ⟨t, g, hg⟩ := (StarAlgebra.isSumOfHermitianSquares_iff _).mp
    ((isNonneg_iff_isSumOfHermitianSquares _).mp
      ((isNonneg_sub_iff_le_groundStateEnergy hH _).mpr le_rfl))
  choose c hc using fun k : Fin t ↦ eq_sum_boundedPauliString_of_le N hd (g k)
  let A : Matrix (Fin t) (BoundedPauliString N d) ℂ := fun k v ↦ c k v
  have hGeq : H - (groundStateEnergy H : ℂ) • 1 = pauliGramPoly (Aᴴ * A) := by
    rw [pauliGramPoly_conjTranspose_mul_self, hg]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← hc k]
  exact le_csSup (bddAbove_sohsSet hH) ⟨Aᴴ * A, Matrix.posSemidef_conjTranspose_mul_self A, hGeq⟩

end SOHSStrengthening

/-! ### 4. State Dual (3.5), Truncated Moment Relaxation (3.6), and Slater Strong Duality -/

section MomentRelaxation

/-- State dual lower bound `inf { (ℓ H).re | IsState ℓ }` (eq. (3.5)). -/
noncomputable def stateLowerBound {N : ℕ} (H : PauliAlgebra N) : ℝ :=
  sInf { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ, StarAlgebra.IsState ℓ ∧ (ℓ H).re = r }

theorem stateLowerBound_def {N : ℕ} (H : PauliAlgebra N) :
    stateLowerBound H = sInf { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
      StarAlgebra.IsState ℓ ∧ (ℓ H).re = r } := (rfl)

/-- Equivalence of the state dual (3.5) and `groundStateEnergy H`. -/
theorem stateLowerBound_eq_groundStateEnergy {N : ℕ} {H : PauliAlgebra N}
    (hH : IsSelfAdjoint H) : stateLowerBound H = groundStateEnergy H := by
  rw [stateLowerBound_def]
  obtain ⟨ℓ₀, hℓ₀, hℓ₀eq⟩ := exists_isState_eq_groundStateEnergy hH
  have hbdd : BddBelow { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
      StarAlgebra.IsState ℓ ∧ (ℓ H).re = r } :=
    ⟨groundStateEnergy H, by rintro r ⟨ℓ, hℓ, rfl⟩; exact groundStateEnergy_le_state hH hℓ⟩
  exact le_antisymm (csInf_le hbdd ⟨ℓ₀, hℓ₀, hℓ₀eq⟩)
    (le_csInf ⟨(ℓ₀ H).re, ℓ₀, hℓ₀, rfl⟩ fun r ⟨ℓ, hℓ, heq⟩ ↦
      heq ▸ groundStateEnergy_le_state hH hℓ)

/-- Characterization of algebraic states matching the constraints of (3.5). -/
theorem isState_iff_pauli_sohs_moment {N : ℕ} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    StarAlgebra.IsState ℓ ↔ ℓ 1 = 1 ∧
      (∀ f : PauliAlgebra N, StarAlgebra.IsSumOfHermitianSquares f → 0 ≤ ℓ f) ∧
      (∀ u : PauliString N, ℓ (star (pauliMonomial u)) = star (ℓ (pauliMonomial u))) :=
  ⟨fun hℓ ↦ ⟨hℓ.map_one, fun _ hf ↦ hℓ.apply_nonneg_of_isSumOfHermitianSquares hf,
      fun u ↦ hℓ.map_star (pauliMonomial u)⟩,
    fun ⟨h1, hsohs, _⟩ ↦ (StarAlgebra.isState_iff_forall_isSumOfHermitianSquares_nonneg ℓ).mpr
      ⟨h1, hsohs⟩⟩

/-- Truncated moment matrix `M_d(ℓ)` indexed by `BoundedPauliString N d` (eq. (3.6)). -/
noncomputable def pauliMomentMatrix {N : ℕ} (d : ℕ) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ :=
  Matrix.of fun v w ↦ ℓ (star (pauliMonomial v.1) * pauliMonomial w.1)

theorem pauliMomentMatrix_def {N : ℕ} (d : ℕ) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    pauliMomentMatrix d ℓ =
      Matrix.of fun v w ↦ ℓ (star (pauliMonomial v.1) * pauliMonomial w.1) := (rfl)

@[simp, grind =] theorem pauliMomentMatrix_apply {N : ℕ} (d : ℕ) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    (v w : BoundedPauliString N d) :
    pauliMomentMatrix d ℓ v w = ℓ (star (pauliMonomial v.1) * pauliMonomial w.1) := (rfl)

theorem apply_pauliGramPoly_eq_trace_mul {N d : ℕ} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    (G : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ) :
    ℓ (pauliGramPoly G) = (G * (pauliMomentMatrix d ℓ)ᵀ).trace := by
  rw [pauliGramPoly_def, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, pauliMomentMatrix_apply]

/-- Feasibility predicate for the `d`-th order moment relaxation (eq. (3.6)). -/
def IsMomentFeasible (N d : ℕ) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : Prop :=
  (pauliMomentMatrix d ℓ).PosSemidef ∧
    (∀ u : BoundedPauliString N (2 * d),
      ℓ (star (pauliMonomial u.1)) = star (ℓ (pauliMonomial u.1))) ∧
    ℓ 1 = 1

theorem isMomentFeasible_def (N d : ℕ) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    IsMomentFeasible N d ℓ = ((pauliMomentMatrix d ℓ).PosSemidef ∧
      (∀ u : BoundedPauliString N (2 * d),
        ℓ (star (pauliMonomial u.1)) = star (ℓ (pauliMonomial u.1))) ∧
      ℓ 1 = 1) := (rfl)

@[simp, grind =] theorem isMomentFeasible_iff {N d : ℕ} {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} :
    IsMomentFeasible N d ℓ ↔ (pauliMomentMatrix d ℓ).PosSemidef ∧
      (∀ u : BoundedPauliString N (2 * d),
        ℓ (star (pauliMonomial u.1)) = star (ℓ (pauliMonomial u.1))) ∧
      ℓ 1 = 1 := Iff.rfl

/-- Linear functional on `PauliAlgebra N` determined by a coefficient vector
`y : BoundedPauliString N (2 * d) → ℂ` on `[P_N]_{2d}` (eq. (3.6)). -/
noncomputable def momentFunctionalOfVec {N d : ℕ} (y : BoundedPauliString N (2 * d) → ℂ) :
    PauliAlgebra N →ₗ[ℂ] ℂ :=
  (pauliBasis N).constr ℂ fun p : PauliString N ↦
    if hp : pauliStringDeg p ≤ 2 * d then y ⟨p, hp⟩ else 0

theorem momentFunctionalOfVec_def {N d : ℕ} (y : BoundedPauliString N (2 * d) → ℂ) :
    momentFunctionalOfVec y = (pauliBasis N).constr ℂ fun p : PauliString N ↦
      if hp : pauliStringDeg p ≤ 2 * d then y ⟨p, hp⟩ else 0 := (rfl)

@[simp, grind =] theorem momentFunctionalOfVec_pauliMonomial {N d : ℕ}
    (y : BoundedPauliString N (2 * d) → ℂ) (u : BoundedPauliString N (2 * d)) :
    momentFunctionalOfVec y (pauliMonomial u.1) = y u := by
  rw [momentFunctionalOfVec_def, ← pauliBasis_apply N u.1, Module.Basis.constr_basis]
  simp [u.2]

/-- Replacement-rule evaluation of the moment matrix `M_d(ℓ_y)` directly in terms of `y` and
`mulPauliString` (eqs. (2.4) and (3.6)). -/
theorem pauliMomentMatrix_momentFunctionalOfVec_apply {N d : ℕ}
    (y : BoundedPauliString N (2 * d) → ℂ) (v w : BoundedPauliString N d) :
    pauliMomentMatrix d (momentFunctionalOfVec y) v w =
      stringProdCoeff v.1 w.1 * y ⟨stringProdMonomial v.1 w.1, by
        rw [stringProdMonomial_def]
        exact (pauliStringDeg_mulPauliString_le v.1 w.1).trans
          (by rw [two_mul]; exact Nat.add_le_add v.2 w.2)⟩ := by
  rw [pauliMomentMatrix_apply, star_pauliMonomial, pauliMonomial_mul_pauliMonomial, map_smul,
    smul_eq_mul]
  congr 1; exact momentFunctionalOfVec_pauliMonomial y ⟨stringProdMonomial v.1 w.1, _⟩

/-- Every linear functional `ℓ` agrees on `[P_N]_{2d}` with `momentFunctionalOfVec y` for
`y u = ℓ (pauliMonomial u.1)`, preserving `pauliMomentMatrix d` and `IsMomentFeasible N d`. -/
theorem momentFunctionalOfVec_eq_on_subspace {N d : ℕ} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    let y : BoundedPauliString N (2 * d) → ℂ := fun u ↦ ℓ (pauliMonomial u.1)
    (∀ f ∈ pauliSubspace N (2 * d), momentFunctionalOfVec y f = ℓ f) ∧
      pauliMomentMatrix d (momentFunctionalOfVec y) = pauliMomentMatrix d ℓ ∧
      (IsMomentFeasible N d (momentFunctionalOfVec y) ↔ IsMomentFeasible N d ℓ) := by
  intro y
  have hsub : ∀ f ∈ pauliSubspace N (2 * d), momentFunctionalOfVec y f = ℓ f := fun f hf ↦ by
    rw [mem_pauliSubspace_iff_pauliDeg_le] at hf
    conv_lhs => rw [eq_sum_boundedPauliString_of_pauliDeg_le hf]
    conv_rhs => rw [eq_sum_boundedPauliString_of_pauliDeg_le hf]
    simp only [map_sum, map_smul, momentFunctionalOfVec_pauliMonomial, y]
  have hmat : pauliMomentMatrix d (momentFunctionalOfVec y) = pauliMomentMatrix d ℓ := by
    ext v w; rw [pauliMomentMatrix_apply, pauliMomentMatrix_apply]
    refine hsub _ (mem_pauliSubspace_iff_pauliDeg_le.mpr ((pauliDeg_mul_le _ _).trans ?_))
    rw [pauliDeg_star, pauliDeg_pauliMonomial, pauliDeg_pauliMonomial, two_mul]
    exact Nat.add_le_add v.2 w.2
  have hfeas : IsMomentFeasible N d (momentFunctionalOfVec y) ↔ IsMomentFeasible N d ℓ := by
    have h1 : momentFunctionalOfVec y (1 : PauliAlgebra N) = ℓ 1 :=
      hsub 1 (mem_pauliSubspace_iff_pauliDeg_le.mpr (by simp))
    simp only [isMomentFeasible_iff, hmat, h1]
    refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun u ↦ ?_
    rw [star_pauliMonomial, hsub _ (mem_pauliSubspace_iff_pauliDeg_le.mpr
      (by rw [pauliDeg_pauliMonomial]; exact u.2))]
  exact ⟨hsub, hmat, hfeas⟩

/-- `d`-th order moment relaxation value `λ_d^*` (eq. (3.6)). -/
noncomputable def momentLowerBound {N : ℕ} (H : PauliAlgebra N) (d : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ, IsMomentFeasible N d ℓ ∧ (ℓ H).re = r }

theorem momentLowerBound_def {N : ℕ} (H : PauliAlgebra N) (d : ℕ) :
    momentLowerBound H d = sInf { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
      IsMomentFeasible N d ℓ ∧ (ℓ H).re = r } := (rfl)

/-- Every algebraic state is moment-feasible at every level `d`. -/
theorem isMomentFeasible_of_isState {N d : ℕ} {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (hℓ : StarAlgebra.IsState ℓ) : IsMomentFeasible N d ℓ := by
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩,
    fun u ↦ hℓ.map_star (pauliMonomial u.1), hℓ.map_one⟩
  · ext v w; simp only [Matrix.conjTranspose_apply, pauliMomentMatrix_apply]
    rw [← hℓ.map_star, star_mul, star_star]
  · let g : PauliAlgebra N := ∑ v : BoundedPauliString N d, x v • pauliMonomial v.1
    have hq : star x ⬝ᵥ (pauliMomentMatrix d ℓ).mulVec x = ℓ (star g * g) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, pauliMomentMatrix_apply]
      rw [star_sum, Finset.sum_mul, map_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, smul_eq_mul]; ring
    rw [hq]; exact hℓ.square_nonneg g

private lemma bddBelow_momentSet {N d : ℕ} {H : PauliAlgebra N} (hH : IsSelfAdjoint H)
    (hdeg : pauliDeg H ≤ 2 * d) :
    BddBelow { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ, IsMomentFeasible N d ℓ ∧ (ℓ H).re = r } ∧
      (∀ (μ : ℝ) (G : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ),
        G.PosSemidef → H - (μ : ℂ) • 1 = pauliGramPoly G →
        ∀ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ, IsMomentFeasible N d ℓ → μ ≤ (ℓ H).re) := by
  have hpair : ∀ (μ : ℝ) (G : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ),
      G.PosSemidef → H - (μ : ℂ) • 1 = pauliGramPoly G →
      ∀ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ, IsMomentFeasible N d ℓ → μ ≤ (ℓ H).re := by
    intro μ G hG hGeq ℓ hℓ
    have htr : 0 ≤ ((G * (pauliMomentMatrix d ℓ)ᵀ).trace).re :=
      hG.hermTraceInner_nonneg (Matrix.posSemidef_transpose_iff.mpr hℓ.1)
    rw [← apply_pauliGramPoly_eq_trace_mul, ← hGeq, map_sub, map_smul, hℓ.2.2,
      smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at htr; linarith
  obtain ⟨μ₀, G₀, hG₀, hG₀eq⟩ := exists_posSemidef_gramPoly_sub_smul hH hdeg
  exact ⟨⟨μ₀, by rintro r ⟨ℓ, hℓ, rfl⟩; exact hpair μ₀ G₀ hG₀ hG₀eq ℓ hℓ⟩, hpair⟩

/-- Weak duality between (3.3) and (3.6): `λ_d ≤ λ_d^*`. -/
theorem sohsLowerBound_le_momentLowerBound {N : ℕ} {H : PauliAlgebra N} (hH : IsSelfAdjoint H)
    {d : ℕ} (hdeg : pauliDeg H ≤ 2 * d) :
    sohsLowerBound H d ≤ momentLowerBound H d := by
  obtain ⟨μ₀, G₀, hG₀, hG₀eq⟩ := exists_posSemidef_gramPoly_sub_smul hH hdeg
  have hpair := (bddBelow_momentSet hH hdeg).2
  rw [sohsLowerBound_def, momentLowerBound_def]
  exact csSup_le ⟨μ₀, G₀, hG₀, hG₀eq⟩ fun μ ⟨G, hG, hGeq⟩ ↦
    le_csInf ⟨(pauliTraceState N H).re, pauliTraceState N,
      isMomentFeasible_of_isState (isState_pauliTraceState N), rfl⟩
      fun r ⟨ℓ, hℓ, heq⟩ ↦ heq ▸ hpair μ G hG hGeq ℓ hℓ

/-- The moment relaxation at any valid level lower-bounds `groundStateEnergy H`. -/
theorem momentLowerBound_le_groundStateEnergy {N : ℕ} {H : PauliAlgebra N}
    (hH : IsSelfAdjoint H) {d : ℕ} (hdeg : pauliDeg H ≤ 2 * d) :
    momentLowerBound H d ≤ groundStateEnergy H := by
  obtain ⟨ℓ₀, hℓ₀, hℓ₀eq⟩ := exists_isState_eq_groundStateEnergy hH
  rw [momentLowerBound_def, ← hℓ₀eq]
  exact csInf_le (bddBelow_momentSet hH hdeg).1 ⟨ℓ₀, isMomentFeasible_of_isState hℓ₀, rfl⟩

private lemma isSelfAdjoint_pauliGramPoly {N d : ℕ}
    {G : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ} (hG : G.IsHermitian) :
    IsSelfAdjoint (pauliGramPoly G) := by
  change star (pauliGramPoly G) = pauliGramPoly G; rw [← pauliGramPoly_conjTranspose, hG.eq]

private noncomputable def gramToSelfAdjoint (N d : ℕ) :
    Matrix.HermFrobenius (BoundedPauliString N d) →ₗ[ℝ]
      selfAdjoint.submodule ℝ (PauliAlgebra N) where
  toFun X := ⟨pauliGramPoly X.toMatrix, isSelfAdjoint_pauliGramPoly X.isHermitian_toMatrix⟩
  map_add' X Y := by ext1; simp [pauliGramPoly_add]
  map_smul' r X := by ext1; exact pauliGramPoly_real_smul r X.toMatrix

private lemma gramToSelfAdjoint_coe (N d : ℕ)
    (X : Matrix.HermFrobenius (BoundedPauliString N d)) :
    ((gramToSelfAdjoint N d X : selfAdjoint.submodule ℝ (PauliAlgebra N)) : PauliAlgebra N) =
      pauliGramPoly X.toMatrix := rfl

private lemma pauliTraceState_pauliGramPoly {N d : ℕ}
    (G : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ) :
    pauliTraceState N (pauliGramPoly G) = G.trace := by
  rw [pauliGramPoly_def, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul, pauliTraceState_pauliMonomial_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_eq_single u (fun v _ hvu ↦ by
    simp [show u.1 ≠ v.1 from fun h ↦ hvu (Subtype.ext h.symm)])
    (fun h ↦ absurd (Finset.mem_univ u) h)]
  simp

private lemma trace_single_mul {α : Type*} [Fintype α] [DecidableEq α]
    (v w : α) (X : Matrix α α ℂ) : (Matrix.single v w (1 : ℂ) * X).trace = X w v := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_eq_single v (fun i _ hiv ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hiv.symm])
    (fun h ↦ absurd (Finset.mem_univ v) h),
    Finset.sum_eq_single w (fun j _ hjw ↦ by simp [hjw.symm])
    (fun h ↦ absurd (Finset.mem_univ w) h)]
  simp

private lemma exists_prod_boundedPauliString {N d : ℕ} (u : BoundedPauliString N (2 * d)) :
    ∃ v w : BoundedPauliString N d, stringProdMonomial v.1 w.1 = u.1 := by
  obtain ⟨v, w, hvw, _⟩ := exists_split_boundedPauliString u.2
  exact ⟨v, w, by simp [stringProdMonomial_def, hvw]⟩

private lemma trace_mul_eq_zero_of_gram_zero {N d : ℕ}
    (bker : Module.Basis (Fin (Module.finrank ℝ (LinearMap.ker (gramToSelfAdjoint N d)))) ℝ
      (LinearMap.ker (gramToSelfAdjoint N d)))
    {X : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ} (hX_herm : X.IsHermitian)
    (hX_ker : ∀ j, Matrix.hermTraceInner (bker j : Matrix.HermFrobenius _).toMatrix X = 0)
    {A : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ} (hA : pauliGramPoly A = 0) :
    (A * X).trace = 0 := by
  have hAh : pauliGramPoly Aᴴ = 0 := by rw [pauliGramPoly_conjTranspose, hA, star_zero]
  let K₁ := A + Aᴴ; let K₂ := Complex.I • (A - Aᴴ)
  have hK₁_herm : K₁.IsHermitian := by
    change (A + Aᴴ)ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hK₂_herm : K₂.IsHermitian := by
    change (Complex.I • (A - Aᴴ))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  have hre : ∀ (K : Matrix _ _ ℂ) (hK : K.IsHermitian), pauliGramPoly K = 0 →
      ((K * X).trace).re = 0 := fun K hK hKg ↦ by
    let W : LinearMap.ker (gramToSelfAdjoint N d) :=
      ⟨Matrix.HermFrobenius.ofIsHermitian K hK, by rw [LinearMap.mem_ker]; ext1; exact hKg⟩
    have hWm : K = ∑ j, bker.repr W j • (bker j : Matrix.HermFrobenius _).toMatrix := by
      let f : LinearMap.ker (gramToSelfAdjoint N d) →ₗ[ℝ] Matrix _ _ ℂ :=
        Matrix.HermFrobenius.toMatrix.comp (LinearMap.ker (gramToSelfAdjoint N d)).subtype
      have h := congrArg f (bker.sum_repr W).symm
      simp only [f, LinearMap.comp_apply, Submodule.coe_subtype, map_sum, map_smul, W,
        Matrix.HermFrobenius.toMatrix_ofIsHermitian] at h
      exact h
    change Matrix.hermTraceInner K X = 0
    rw [hWm, Matrix.hermTraceInner_sum_left]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [Matrix.hermTraceInner_smul_left, hX_ker j, mul_zero]
  have h1 := hre K₁ hK₁_herm (by dsimp [K₁]; rw [pauliGramPoly_add, hA, hAh, add_zero])
  have h2 := hre K₂ hK₂_herm (by
    dsimp [K₂]; rw [pauliGramPoly_smul, pauliGramPoly_sub, hA, hAh, sub_zero, smul_zero])
  have hAX : (Aᴴ * X).trace = star ((A * X).trace) := by
    have h : Aᴴ * X = (X * A)ᴴ := by rw [Matrix.conjTranspose_mul, hX_herm.eq]
    rw [h, Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
  have h1' : 2 * ((A * X).trace).re = 0 := by simpa [K₁, Matrix.add_mul, hAX, two_mul] using h1
  have h2' : -2 * ((A * X).trace).im = 0 := by
    have heq : ((K₂ * X).trace).re = -2 * ((A * X).trace).im := by
      simp only [K₂, Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub, hAX,
        smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    linarith
  exact Complex.ext (by rw [Complex.zero_re]; linarith) (by rw [Complex.zero_im]; linarith)

private lemma momentFunctional_of_primalFeasible {N d : ℕ} {H : PauliAlgebra N}
    {C₀ A₀ : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ}
    (hC₀_gram : pauliGramPoly C₀ = H) (hA₀_herm : A₀.IsHermitian) (hA₀_gram : pauliGramPoly A₀ = 1)
    (bker : Module.Basis (Fin (Module.finrank ℝ (LinearMap.ker (gramToSelfAdjoint N d)))) ℝ
      (LinearMap.ker (gramToSelfAdjoint N d)))
    {X : Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ} (hX_psd : X.PosSemidef)
    (hX_one : Matrix.hermTraceInner A₀ X = 1)
    (hX_ker : ∀ j, Matrix.hermTraceInner (bker j : Matrix.HermFrobenius _).toMatrix X = 0) :
    ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ, IsMomentFeasible N d ℓ ∧
      pauliMomentMatrix d ℓ = Xᵀ ∧ (ℓ H).re = Matrix.hermTraceInner C₀ X := by
  classical
  let M := BoundedPauliString N d
  have hker := fun {A} hA ↦
    trace_mul_eq_zero_of_gram_zero bker hX_psd.isHermitian hX_ker (A := A) hA
  choose vp wp hvw using fun u : BoundedPauliString N (2 * d) ↦ exists_prod_boundedPauliString u
  let y : BoundedPauliString N (2 * d) → ℂ :=
    fun u ↦ (stringProdCoeff (vp u).1 (wp u).1)⁻¹ * X (wp u) (vp u)
  let ℓ : PauliAlgebra N →ₗ[ℂ] ℂ := momentFunctionalOfVec y
  have hsc_ne : ∀ v w : M, stringProdCoeff v.1 w.1 ≠ 0 := fun v w ↦ by
    rw [stringProdCoeff_def]; exact PauliPhase.toComplex_ne_zero _
  have hℓ_prod : ∀ v w : M, ℓ (star (pauliMonomial v.1) * pauliMonomial w.1) = X w v := by
    intro v w
    let u : BoundedPauliString N (2 * d) := ⟨stringProdMonomial v.1 w.1, by
      rw [stringProdMonomial_def]
      exact (pauliStringDeg_mulPauliString_le v.1 w.1).trans
        (by rw [two_mul]; exact Nat.add_le_add v.2 w.2)⟩
    let c := stringProdCoeff v.1 w.1; let cu := stringProdCoeff (vp u).1 (wp u).1
    have htr := hker (by
      rw [pauliGramPoly_sub, pauliGramPoly_smul, pauliGramPoly_smul, pauliGramPoly_single,
        pauliGramPoly_single, star_pauliMonomial, star_pauliMonomial,
        pauliMonomial_mul_pauliMonomial, pauliMonomial_mul_pauliMonomial, hvw u, smul_smul,
        smul_smul, inv_mul_cancel₀ (hsc_ne v w), inv_mul_cancel₀ (hsc_ne (vp u) (wp u)),
        one_smul, sub_self] :
        pauliGramPoly (c⁻¹ • Matrix.single v w 1 - cu⁻¹ • Matrix.single (vp u) (wp u) 1) = 0)
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, trace_single_mul, trace_single_mul, smul_eq_mul, smul_eq_mul,
      sub_eq_zero] at htr
    rw [star_pauliMonomial, pauliMonomial_mul_pauliMonomial, map_smul, smul_eq_mul]
    change c * momentFunctionalOfVec y (pauliMonomial u.1) = X w v
    rw [momentFunctionalOfVec_pauliMonomial]
    calc c * y u = c * (c⁻¹ * X w v) := by dsimp [y, cu]; rw [htr]
      _ = X w v := by rw [← mul_assoc, mul_inv_cancel₀ (hsc_ne v w), one_mul]
  have hmat : pauliMomentMatrix d ℓ = Xᵀ := by
    ext v w; rw [pauliMomentMatrix_apply, Matrix.transpose_apply, hℓ_prod]
  have h1 : ℓ 1 = 1 := by
    let v₀ : M := ⟨fun _ ↦ none, by simp [pauliStringDeg_def, pauliStringSupport_def]⟩
    have htr1 := hker (by rw [pauliGramPoly_sub, pauliGramPoly_single,
      pauliMonomial_star_mul_self, hA₀_gram, sub_self] :
        pauliGramPoly (Matrix.single v₀ v₀ 1 - A₀) = 0)
    rw [Matrix.sub_mul, Matrix.trace_sub, trace_single_mul, sub_eq_zero] at htr1
    have htr_im : ((A₀ * X).trace).im = 0 := Complex.conj_eq_iff_im.mp (by
      rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        hX_psd.isHermitian.eq, hA₀_herm.eq, Matrix.trace_mul_comm])
    have htr_eq : (A₀ * X).trace = 1 :=
      Complex.ext (by simpa [Matrix.hermTraceInner_def] using hX_one) htr_im
    rw [← pauliMonomial_star_mul_self v₀.1, hℓ_prod, htr1, htr_eq]
  have hstar : ∀ u : BoundedPauliString N (2 * d),
      ℓ (star (pauliMonomial u.1)) = star (ℓ (pauliMonomial u.1)) := fun u ↦ by
    let Au : Matrix M M ℂ := (stringProdCoeff (vp u).1 (wp u).1)⁻¹ • Matrix.single (vp u) (wp u) 1
    have hAug : pauliGramPoly Au = pauliMonomial u.1 := by
      dsimp [Au]; rw [pauliGramPoly_smul, pauliGramPoly_single, star_pauliMonomial,
        pauliMonomial_mul_pauliMonomial, hvw u, smul_smul,
        inv_mul_cancel₀ (hsc_ne (vp u) (wp u)), one_smul]
    have htr := hker (by rw [pauliGramPoly_sub, pauliGramPoly_conjTranspose, hAug,
      star_pauliMonomial, sub_self] : pauliGramPoly (Au - Auᴴ) = 0)
    have hAX : (Auᴴ * X).trace = star ((Au * X).trace) := by
      rw [show Auᴴ * X = (X * Au)ᴴ by rw [Matrix.conjTranspose_mul, hX_psd.isHermitian.eq],
        Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
    rw [Matrix.sub_mul, Matrix.trace_sub, hAX, sub_eq_zero] at htr
    have hval : (Au * X).trace = ℓ (pauliMonomial u.1) := by
      dsimp [Au]; rw [Matrix.smul_mul, Matrix.trace_smul, trace_single_mul, smul_eq_mul]
      exact (momentFunctionalOfVec_pauliMonomial y u).symm
    rw [star_pauliMonomial, ← hval]; exact htr
  exact ⟨ℓ, ⟨hmat ▸ Matrix.posSemidef_transpose_iff.mpr hX_psd, hstar, h1⟩, hmat,
    by rw [← hC₀_gram, apply_pauliGramPoly_eq_trace_mul, hmat, Matrix.transpose_transpose]; rfl⟩

/-- **Slater strong duality and primal attainment (L231):** for self-adjoint `H` with
`pauliDeg H ≤ 2 * d`, `sohsLowerBound H d = momentLowerBound H d` (`λ_d = λ_d^*`), and the
moment minimum is attained by a feasible functional `ℓ`. -/
theorem sohsLowerBound_eq_momentLowerBound {N : ℕ} {H : PauliAlgebra N} (hH : IsSelfAdjoint H)
    {d : ℕ} (hdeg : pauliDeg H ≤ 2 * d) :
    sohsLowerBound H d = momentLowerBound H d ∧
      ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ, IsMomentFeasible N d ℓ ∧
        (ℓ H).re = momentLowerBound H d := by
  let M := BoundedPauliString N d
  let K : ℝ := (Fintype.card M : ℝ)
  have hK_ne : K ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  let Φ := gramToSelfAdjoint N d
  let bker := Module.finBasis ℝ (LinearMap.ker Φ)
  let m := Module.finrank ℝ (LinearMap.ker Φ)
  obtain ⟨μ₀, G₀, hG₀, hG₀eq⟩ := exists_posSemidef_gramPoly_sub_smul hH hdeg
  have hreal_herm : ∀ r : ℝ, (r • (1 : Matrix M M ℂ)).IsHermitian := fun r ↦ by
    change (r • (1 : Matrix M M ℂ))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
  let C₀ : Matrix M M ℂ := G₀ + (μ₀ / K) • (1 : Matrix M M ℂ)
  have hC₀_gram : pauliGramPoly C₀ = H := by
    dsimp [C₀]; rw [pauliGramPoly_add, pauliGramPoly_real_smul, pauliGramPoly_one, ← hG₀eq,
      smul_smul, show ((μ₀ / K : ℝ) : ℂ) * (Fintype.card M : ℂ) = (μ₀ : ℂ) by
        dsimp [K]; norm_cast; field_simp]
    abel
  let A₀ : Matrix M M ℂ := K⁻¹ • (1 : Matrix M M ℂ)
  have hA₀_herm : A₀.IsHermitian := hreal_herm K⁻¹
  have hA₀_gram : pauliGramPoly A₀ = 1 := by
    dsimp [A₀]; rw [pauliGramPoly_real_smul, pauliGramPoly_one, smul_smul,
      show ((K⁻¹ : ℝ) : ℂ) * (Fintype.card M : ℂ) = 1 by dsimp [K]; norm_cast; field_simp]
    exact one_smul ℂ _
  let P : HermitianSDP (Unit ⊕ Fin m) M :=
    { cost := C₀
      constraint := Sum.elim (fun _ ↦ A₀) (fun j ↦ (bker j : Matrix.HermFrobenius M).toMatrix)
      rhs := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) }
  have hP : P.IsHermitian := ⟨Matrix.IsHermitian.add hG₀.isHermitian (hreal_herm (μ₀ / K)), by
    rintro (⟨⟩ | j); exacts [hA₀_herm, (bker j : Matrix.HermFrobenius M).isHermitian_toMatrix]⟩
  have hX₀ : P.IsPrimalFeasible (1 : Matrix M M ℂ) := ⟨Matrix.PosDef.one.posSemidef, by
    rintro (⟨⟩ | j)
    · simp only [P, Sum.elim_inl, Matrix.hermTraceInner_def, Matrix.mul_one, A₀,
        Matrix.trace_smul, Matrix.trace_one, Complex.real_smul,
        ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      dsimp [K]; field_simp
    · simp only [P, Sum.elim_inr, Matrix.hermTraceInner_def, Matrix.mul_one]
      rw [← pauliTraceState_pauliGramPoly, ← gramToSelfAdjoint_coe,
        LinearMap.mem_ker.mp (bker j).2, ZeroMemClass.coe_zero, map_zero, Complex.zero_re]⟩
  let y₀ : Unit ⊕ Fin m → ℝ := Sum.elim (fun _ ↦ μ₀ - K) (fun _ ↦ 0)
  have hy₀ : P.IsStrictlyDualFeasible y₀ := by
    rw [HermitianSDP.isStrictlyDualFeasible_iff, HermitianSDP.dualSlack_def]
    have hsum : (∑ l : Unit ⊕ Fin m, y₀ l • P.constraint l) =
        ((μ₀ - K) * K⁻¹) • (1 : Matrix M M ℂ) := by
      rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        Finset.sum_eq_zero (fun j _ ↦ by simp [y₀]), add_zero]
      simp [P, y₀, A₀, smul_smul]
    have hcoeff : μ₀ / K - (μ₀ - K) * K⁻¹ = 1 := by field_simp; ring
    have hslack : P.cost - ∑ l : Unit ⊕ Fin m, y₀ l • P.constraint l = G₀ + 1 := by
      rw [hsum]; dsimp [P, C₀]; rw [add_sub_assoc, ← sub_smul, hcoeff, one_smul]
    rw [hslack]; exact Matrix.PosDef.posSemidef_add hG₀ Matrix.PosDef.one
  have hdual_eq : P.dualValue = sohsLowerBound H d := by
    rw [HermitianSDP.dualValue_def, sohsLowerBound_def]; congr 1; ext μ; constructor
    · rintro ⟨y, hy, rfl⟩; refine ⟨P.dualSlack y, hy, ?_⟩
      have hobj : P.dualObjective y = y (Sum.inl ()) := by
        simp [HermitianSDP.dualObjective_def, P, Fintype.sum_sum_type]
      rw [hobj, HermitianSDP.dualSlack_def, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, pauliGramPoly_sub]
      change H - (y (Sum.inl ()) : ℂ) • 1 = pauliGramPoly C₀ -
        pauliGramPoly (y (Sum.inl ()) • A₀ + ∑ j : Fin m, y (Sum.inr j) •
          (bker j : Matrix.HermFrobenius M).toMatrix)
      rw [hC₀_gram, pauliGramPoly_add, pauliGramPoly_real_smul, hA₀_gram, pauliGramPoly_sum]
      have h2 : (∑ j : Fin m, pauliGramPoly (y (Sum.inr j) •
          (bker j : Matrix.HermFrobenius M).toMatrix)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [pauliGramPoly_real_smul, ← gramToSelfAdjoint_coe, LinearMap.mem_ker.mp (bker j).2,
            ZeroMemClass.coe_zero, smul_zero]
      rw [h2, add_zero]
    · rintro ⟨G, hG, hGeq⟩
      let D := Matrix.HermFrobenius.ofIsHermitian C₀ hP.1 -
        μ • Matrix.HermFrobenius.ofIsHermitian A₀ hA₀_herm -
        Matrix.HermFrobenius.ofIsHermitian G hG.isHermitian
      have hDmat : D.toMatrix = C₀ - μ • A₀ - G := by
        simp only [D, map_sub, map_smul, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
      have hD_ker : D ∈ LinearMap.ker Φ := by
        rw [LinearMap.mem_ker]; ext1
        change pauliGramPoly D.toMatrix = 0
        rw [hDmat, pauliGramPoly_sub, pauliGramPoly_sub, hC₀_gram, pauliGramPoly_real_smul,
          hA₀_gram, ← hGeq]; abel
      let Dsub : LinearMap.ker Φ := ⟨D, hD_ker⟩
      let c : Fin m → ℝ := fun j ↦ bker.repr Dsub j
      let y : Unit ⊕ Fin m → ℝ := Sum.elim (fun _ ↦ μ) c
      refine ⟨y, ?_, by simp [HermitianSDP.dualObjective_def, P, y, Fintype.sum_sum_type]⟩
      change (P.dualSlack y).PosSemidef
      rw [HermitianSDP.dualSlack_def, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton]
      have hsum_mat : (∑ j : Fin m, c j • (bker j : Matrix.HermFrobenius M).toMatrix) =
          C₀ - μ • A₀ - G := by
        let f : LinearMap.ker Φ →ₗ[ℝ] Matrix M M ℂ :=
          Matrix.HermFrobenius.toMatrix.comp (LinearMap.ker Φ).subtype
        have h := congrArg f (bker.sum_repr Dsub)
        simp only [f, LinearMap.comp_apply, Submodule.coe_subtype, map_sum, map_smul, Dsub] at h
        exact h.trans hDmat
      have hG' : P.cost - (y (Sum.inl ()) • P.constraint (Sum.inl ()) +
          ∑ j : Fin m, y (Sum.inr j) • P.constraint (Sum.inr j)) = G := by
        dsimp [P, y]; rw [hsum_mat]; abel
      rwa [hG']
  have hprimal_eq : P.primalValue = momentLowerBound H d := by
    rw [HermitianSDP.primalValue_def, momentLowerBound_def]; congr 1; ext r; constructor
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨ℓ, hℓ, _, hobj⟩ := momentFunctional_of_primalFeasible hC₀_gram hA₀_herm hA₀_gram bker
        hX.1 (hX.2 (Sum.inl ())) (fun j ↦ hX.2 (Sum.inr j))
      exact ⟨ℓ, hℓ, hobj⟩
    · rintro ⟨ℓ, hℓ, rfl⟩
      refine ⟨(pauliMomentMatrix d ℓ)ᵀ, ⟨Matrix.posSemidef_transpose_iff.mpr hℓ.1, ?_⟩, ?_⟩
      · rintro (⟨⟩ | j)
        · simp only [P, Sum.elim_inl, Matrix.hermTraceInner_def]
          rw [← apply_pauliGramPoly_eq_trace_mul, hA₀_gram, hℓ.2.2, Complex.one_re]
        · simp only [P, Sum.elim_inr, Matrix.hermTraceInner_def]
          rw [← apply_pauliGramPoly_eq_trace_mul, ← gramToSelfAdjoint_coe,
            LinearMap.mem_ker.mp (bker j).2, ZeroMemClass.coe_zero, map_zero, Complex.zero_re]
      · rw [HermitianSDP.primalObjective_def, Matrix.hermTraceInner_def]
        change ((C₀ * (pauliMomentMatrix d ℓ)ᵀ).trace).re = (ℓ H).re
        rw [← apply_pauliGramPoly_eq_trace_mul, hC₀_gram]
  obtain ⟨hslater, X_opt, hX_opt, hX_opt_eq⟩ :=
    HermitianSDP.dualValue_eq_primalValue_of_slater hP hX₀ hy₀
  obtain ⟨ℓ_opt, hℓ_opt, _, hℓ_opt_eq⟩ := momentFunctional_of_primalFeasible hC₀_gram hA₀_herm
    hA₀_gram bker hX_opt.1 (hX_opt.2 (Sum.inl ())) (fun j ↦ hX_opt.2 (Sum.inr j))
  exact ⟨hdual_eq.symm.trans (hslater.trans hprimal_eq), ℓ_opt, hℓ_opt,
    by rw [hℓ_opt_eq, ← HermitianSDP.primalObjective_def P X_opt, hX_opt_eq, hprimal_eq]⟩

/-- Monotonicity of the moment relaxation hierarchy: `λ_d^* ≤ λ_{d+1}^*` (eq. (3.4)). -/
theorem momentLowerBound_mono {N : ℕ} {H : PauliAlgebra N} (hH : IsSelfAdjoint H) {d : ℕ}
    (hdeg : pauliDeg H ≤ 2 * d) :
    momentLowerBound H d ≤ momentLowerBound H (d + 1) := by
  rw [← (sohsLowerBound_eq_momentLowerBound hH hdeg).1,
    ← (sohsLowerBound_eq_momentLowerBound hH (hdeg.trans (by omega))).1]
  exact sohsLowerBound_mono hH hdeg

/-- Finite-level convergence of the moment relaxation: `λ_d^* = E_GS` for `d ≥ N`. -/
theorem momentLowerBound_eq_groundStateEnergy_of_le {N : ℕ} {H : PauliAlgebra N}
    (hH : IsSelfAdjoint H) {d : ℕ} (hd : N ≤ d) :
    momentLowerBound H d = groundStateEnergy H := by
  have hdeg : pauliDeg H ≤ 2 * d := (pauliDeg_le_site H).trans (by omega)
  rw [← (sohsLowerBound_eq_momentLowerBound hH hdeg).1]
  exact sohsLowerBound_eq_groundStateEnergy_of_le hH hd

end MomentRelaxation

/-! ### 5. Observable Expectation Bounds (3.7) and Symmetry Restriction Remark -/

section ObservableBoundsAndSymmetry

/-- Lower bound SDP for ground-state observable expectation `⟨O⟩` (eq. (3.7)). -/
noncomputable def observableMomentLower {N : ℕ} (H O : PauliAlgebra N) (d : ℕ)
    (E_lb E_ub : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
    IsMomentFeasible N d ℓ ∧ E_lb ≤ (ℓ H).re ∧ (ℓ H).re ≤ E_ub ∧ (ℓ O).re = r }

theorem observableMomentLower_def {N : ℕ} (H O : PauliAlgebra N) (d : ℕ) (E_lb E_ub : ℝ) :
    observableMomentLower H O d E_lb E_ub = sInf { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
      IsMomentFeasible N d ℓ ∧ E_lb ≤ (ℓ H).re ∧ (ℓ H).re ≤ E_ub ∧ (ℓ O).re = r } := (rfl)

/-- Upper bound SDP for ground-state observable expectation `⟨O⟩` (eq. (3.7)). -/
noncomputable def observableMomentUpper {N : ℕ} (H O : PauliAlgebra N) (d : ℕ)
    (E_lb E_ub : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
    IsMomentFeasible N d ℓ ∧ E_lb ≤ (ℓ H).re ∧ (ℓ H).re ≤ E_ub ∧ (ℓ O).re = r }

theorem observableMomentUpper_def {N : ℕ} (H O : PauliAlgebra N) (d : ℕ) (E_lb E_ub : ℝ) :
    observableMomentUpper H O d E_lb E_ub = sSup { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
      IsMomentFeasible N d ℓ ∧ E_lb ≤ (ℓ H).re ∧ (ℓ H).re ≤ E_ub ∧ (ℓ O).re = r } := (rfl)

private lemma norm_pauliMomentMatrix_entry_le_one {N d : ℕ} {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (hℓ : IsMomentFeasible N d ℓ) (v w : BoundedPauliString N d) :
    ‖pauliMomentMatrix d ℓ v w‖ ≤ 1 := by
  classical
  set M := pauliMomentMatrix d ℓ
  have hdiag : ∀ u : BoundedPauliString N d, M u u = 1 := fun u ↦ by
    simp [M, pauliMomentMatrix_apply, hℓ.2.2]
  by_cases hvw : v = w
  · subst hvw; rw [hdiag v, norm_one]
  · let x : BoundedPauliString N d → ℂ :=
      fun u ↦ (if u = v then 1 else 0) + (if u = w then -star (M v w) else 0)
    have hnonneg := (Complex.le_def.mp (hℓ.1.dotProduct_mulVec_nonneg x)).1
    have hq : star x ⬝ᵥ M.mulVec x = ((1 - ‖M v w‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      have hrow : ∀ a, (∑ z, star (x a) * (M a z * x z)) =
          star (x a) * (M a v * x v + M a w * x w) := fun a ↦ by
        rw [Finset.sum_eq_add v w hvw (fun z _ h ↦ by simp [x, h.1, h.2])
          (fun h ↦ absurd (Finset.mem_univ v) h) (fun h ↦ absurd (Finset.mem_univ w) h)]; ring
      rw [Finset.sum_eq_add v w hvw (fun u _ h ↦ Finset.sum_eq_zero fun z _ ↦ by
          simp [x, h.1, h.2]) (fun h ↦ absurd (Finset.mem_univ v) h)
        (fun h ↦ absurd (Finset.mem_univ w) h), hrow v, hrow w]
      have hMwv : M w v = star (M v w) := (hℓ.1.isHermitian.apply w v).symm
      rw [show x v = 1 by simp [x, hvw], show x w = -star (M v w) by simp [x, Ne.symm hvw],
        hdiag v, hdiag w, hMwv, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
        show (‖M v w‖ : ℂ) ^ 2 = M v w * star (M v w) by
          rw [mul_comm, Complex.star_def, Complex.conj_mul']]
      simp; ring
    rw [hq, Complex.ofReal_re, Complex.zero_re] at hnonneg; nlinarith [norm_nonneg (M v w)]

private lemma bdd_observableMomentSet {N d : ℕ} (H O : PauliAlgebra N) (E_lb E_ub : ℝ)
    (hdegO : pauliDeg O ≤ 2 * d) :
    let S := { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
      IsMomentFeasible N d ℓ ∧ E_lb ≤ (ℓ H).re ∧ (ℓ H).re ≤ E_ub ∧ (ℓ O).re = r }
    BddBelow S ∧ BddAbove S := by
  intro S; let B : ℝ := ∑ u : BoundedPauliString N (2 * d), ‖pauliCoeff u.1 O‖
  have hbound : ∀ r ∈ S, |r| ≤ B := by
    rintro r ⟨ℓ, hℓ, _, _, rfl⟩
    have hO : ℓ O =
        ∑ u : BoundedPauliString N (2 * d), pauliCoeff u.1 O * ℓ (pauliMonomial u.1) := by
      conv_lhs => rw [eq_sum_boundedPauliString_of_pauliDeg_le hdegO]
      simp [map_sum, map_smul, smul_eq_mul]
    have hnorm : ‖ℓ O‖ ≤ B := by
      rw [hO]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
      obtain ⟨v, w, hvw⟩ := exists_prod_boundedPauliString u
      have hmul : pauliMomentMatrix d ℓ v w = stringProdCoeff v.1 w.1 * ℓ (pauliMonomial u.1) := by
        rw [pauliMomentMatrix_apply, star_pauliMonomial, pauliMonomial_mul_pauliMonomial, hvw,
          map_smul, smul_eq_mul]
      have hsc_norm : ‖stringProdCoeff v.1 w.1‖ = 1 := by
        have hmem := (mulPauliString v.1 w.1).1.toComplex_mem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h | h | h | h <;> simp [stringProdCoeff_def, h]
      have hℓu : ‖ℓ (pauliMonomial u.1)‖ ≤ 1 := by
        rw [← one_mul ‖ℓ (pauliMonomial u.1)‖, ← hsc_norm, ← norm_mul, ← hmul]
        rw [hsc_norm]; exact norm_pauliMomentMatrix_entry_le_one hℓ v w
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hℓu (norm_nonneg _)).trans (le_of_eq (mul_one _))
    exact (Complex.abs_re_le_norm (ℓ O)).trans hnorm
  exact ⟨⟨-B, fun r hr ↦ neg_le_of_abs_le (hbound r hr)⟩,
    ⟨B, fun r hr ↦ le_of_abs_le (hbound r hr)⟩⟩

/-- Ground-state observable expectation bounds (eq. (3.7)): any ground state `ψ` of `H`
satisfies `observableMomentLower H O d E_lb E_ub ≤ (groundStateFunctional ψ O).re` and
`(groundStateFunctional ψ O).re ≤ observableMomentUpper H O d E_lb E_ub`. -/
theorem groundState_observable_mem_bounds {N d : ℕ} {H O : PauliAlgebra N}
    (hO : pauliDeg O ≤ 2 * d) {E_lb E_ub : ℝ}
    {ψ : SpinConfig N → ℂ} (hψ : ∑ σ : SpinConfig N, ‖ψ σ‖ ^ 2 = 1)
    (hGS : (groundStateFunctional ψ H).re = groundStateEnergy H)
    (hEb : E_lb ≤ groundStateEnergy H ∧ groundStateEnergy H ≤ E_ub) :
    observableMomentLower H O d E_lb E_ub ≤ (groundStateFunctional ψ O).re ∧
      (groundStateFunctional ψ O).re ≤ observableMomentUpper H O d E_lb E_ub := by
  have hmem : (groundStateFunctional ψ O).re ∈
      { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
        IsMomentFeasible N d ℓ ∧ E_lb ≤ (ℓ H).re ∧ (ℓ H).re ≤ E_ub ∧ (ℓ O).re = r } :=
    ⟨groundStateFunctional ψ, isMomentFeasible_of_isState (isState_groundStateFunctional hψ),
      hGS.symm ▸ hEb.1, hGS.symm ▸ hEb.2, rfl⟩
  have hbdd := bdd_observableMomentSet H O E_lb E_ub hO
  exact ⟨csInf_le hbdd.1 hmem, le_csSup hbdd.2 hmem⟩

/-- Reynolds group average `ℓ̄(f) = |G|⁻¹ ∑_{g ∈ G} ℓ(ρ(g) f)` for a finite symmetry group `G`
acting on `PauliAlgebra N` by `*`-automorphisms. -/
noncomputable def reynoldsAverage {N : ℕ} {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N))
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : PauliAlgebra N →ₗ[ℂ] ℂ where
  toFun f := ((Fintype.card G : ℂ)⁻¹) * ∑ g : G, ℓ (ρ g f)
  map_add' f₁ f₂ := by simp [map_add, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring

theorem reynoldsAverage_def {N : ℕ} {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N)) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    reynoldsAverage ρ ℓ =
      { toFun := fun f ↦ ((Fintype.card G : ℂ)⁻¹) * ∑ g : G, ℓ (ρ g f)
        map_add' := fun f₁ f₂ ↦ by simp [map_add, Finset.sum_add_distrib, mul_add]
        map_smul' := fun c f ↦ by
          simp only [map_smul, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring } := (rfl)

@[simp, grind =] theorem reynoldsAverage_apply {N : ℕ} {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N))
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (f : PauliAlgebra N) :
    reynoldsAverage ρ ℓ f = ((Fintype.card G : ℂ)⁻¹) * ∑ g : G, ℓ (ρ g f) := (rfl)

/-- `reynoldsAverage ρ ℓ` is `G`-invariant. -/
theorem reynoldsAverage_comp_eq {N : ℕ} {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N))
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (g₀ : G) (f : PauliAlgebra N) :
    reynoldsAverage ρ ℓ (ρ g₀ f) = reynoldsAverage ρ ℓ f := by
  simp only [reynoldsAverage_apply]; congr 1
  simp_rw [show ∀ g : G, ρ g (ρ g₀ f) = ρ (g * g₀) f from fun g ↦ by rw [map_mul]; rfl]
  exact Equiv.sum_comp (Equiv.mulRight g₀) fun g ↦ ℓ (ρ g f)

/-- On any `G`-fixed element, `reynoldsAverage ρ ℓ` agrees with `ℓ`. -/
theorem reynoldsAverage_eq_of_fixed {N : ℕ} {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N))
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) {x : PauliAlgebra N} (hx : ∀ g : G, ρ g x = x) :
    reynoldsAverage ρ ℓ x = ℓ x := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [reynoldsAverage_apply, hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Reynolds averaging preserves `IsMomentFeasible N d` whenever `ρ` preserves Pauli degree. -/
theorem isMomentFeasible_reynoldsAverage {N d : ℕ} {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N))
    (hdeg : ∀ (g : G) (f : PauliAlgebra N), pauliDeg (ρ g f) ≤ pauliDeg f)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : IsMomentFeasible N d ℓ) :
    IsMomentFeasible N d (reynoldsAverage ρ ℓ) := by
  refine ⟨?_, ?_, (reynoldsAverage_eq_of_fixed ρ ℓ fun g ↦ map_one (ρ g)).trans hℓ.2.2⟩
  · let Cg : G → Matrix (BoundedPauliString N d) (BoundedPauliString N d) ℂ :=
      fun g v u ↦ pauliCoeff v.1 (ρ g (pauliMonomial u.1))
    have hmat : pauliMomentMatrix d (reynoldsAverage ρ ℓ) =
        ((Fintype.card G : ℝ)⁻¹ : ℝ) • ∑ g : G, (Cg g)ᴴ * pauliMomentMatrix d ℓ * Cg g := by
      ext u w
      simp only [pauliMomentMatrix_apply, reynoldsAverage_apply, Matrix.smul_apply,
        Matrix.sum_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
      congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      have hgu := eq_sum_boundedPauliString_of_pauliDeg_le (d := d)
        ((hdeg g (pauliMonomial u.1)).trans (by rw [pauliDeg_pauliMonomial]; exact u.2))
      have hgw := eq_sum_boundedPauliString_of_pauliDeg_le (d := d)
        ((hdeg g (pauliMonomial w.1)).trans (by rw [pauliDeg_pauliMonomial]; exact w.2))
      have hlhs : ℓ (star (ρ g (pauliMonomial u.1)) * ρ g (pauliMonomial w.1)) =
          ∑ v₂ : BoundedPauliString N d, ∑ v₁ : BoundedPauliString N d,
            (star (Cg g v₁ u) * pauliMomentMatrix d ℓ v₁ v₂) * Cg g v₂ w := by
        rw [hgu, hgw, star_sum, Finset.sum_mul, map_sum]
        simp_rw [Finset.mul_sum, map_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₂ _ ↦ Finset.sum_congr rfl fun v₁ _ ↦ ?_
        rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, smul_eq_mul,
          pauliMomentMatrix_apply]
        ring
      rw [map_mul, map_star, hlhs]
    rw [hmat]
    exact (Matrix.posSemidef_sum Finset.univ fun g _ ↦
      hℓ.1.conjTranspose_mul_mul_same (Cg g)).smul (inv_nonneg.mpr (Nat.cast_nonneg _))
  · intro u
    rw [star_pauliMonomial, reynoldsAverage_apply, star_mul, mul_comm,
      show star ((Fintype.card G : ℂ)⁻¹) = (Fintype.card G : ℂ)⁻¹ by simp]
    congr 1; rw [star_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hgu_deg : pauliDeg (ρ g (pauliMonomial u.1)) ≤ 2 * d :=
      (hdeg g _).trans (by rw [pauliDeg_pauliMonomial]; exact u.2)
    have hgu_sa : IsSelfAdjoint (ρ g (pauliMonomial u.1)) := by
      rw [IsSelfAdjoint, ← map_star, star_pauliMonomial]
    have him := (isSelfAdjoint_iff_forall_pauliCoeff_im_zero _).mp hgu_sa
    conv_lhs => rw [eq_sum_boundedPauliString_of_pauliDeg_le hgu_deg]
    conv_rhs => rw [eq_sum_boundedPauliString_of_pauliDeg_le hgu_deg]
    simp only [map_sum, map_smul, smul_eq_mul, star_sum, star_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Complex.star_def, Complex.conj_eq_iff_im.mpr (him w.1), ← Complex.star_def,
      ← hℓ.2.1 w, star_pauliMonomial, mul_comm]

/-- Symmetry-restriction invariance (Remark L247–249, part 1): averaging a feasible functional
over a degree-preserving finite symmetry group fixing `H` preserves `IsMomentFeasible`,
the energy expectation `ℓ H`, and `E_lb ≤ (ℓ H).re ≤ E_ub`. -/
theorem reynoldsAverage_observable_bounds {N d : ℕ} {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N))
    (hdeg : ∀ (g : G) (f : PauliAlgebra N), pauliDeg (ρ g f) ≤ pauliDeg f)
    {H : PauliAlgebra N} (hH_fix : ∀ g : G, ρ g H = H)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : IsMomentFeasible N d ℓ) {E_lb E_ub : ℝ}
    (hE : E_lb ≤ (ℓ H).re ∧ (ℓ H).re ≤ E_ub) :
    IsMomentFeasible N d (reynoldsAverage ρ ℓ) ∧
      (∀ g : G, ∀ f : PauliAlgebra N, reynoldsAverage ρ ℓ (ρ g f) = reynoldsAverage ρ ℓ f) ∧
      reynoldsAverage ρ ℓ H = ℓ H ∧
      E_lb ≤ (reynoldsAverage ρ ℓ H).re ∧ (reynoldsAverage ρ ℓ H).re ≤ E_ub := by
  have hfix := reynoldsAverage_eq_of_fixed ρ ℓ hH_fix
  exact ⟨isMomentFeasible_reynoldsAverage ρ hdeg hℓ, fun g f ↦ reynoldsAverage_comp_eq ρ ℓ g f,
    hfix, hfix ▸ hE.1, hfix ▸ hE.2⟩

/-- Unique ground-state symmetry invariance (Remark L247–249, part 2): if `H` has a unique
minimizing algebraic state `ℓ₀` and every `ρ g` fixes `H`, then `ℓ₀` is `G`-invariant, so any
ground-state vector `ψ` remains feasible in the `G`-invariant restriction of (3.7). -/
theorem isInvariant_of_unique_groundState {N d : ℕ} {G : Type*} [Group G]
    (ρ : G →* (PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N))
    {H O : PauliAlgebra N} (hH_fix : ∀ g : G, ρ g H = H) (hO : pauliDeg O ≤ 2 * d)
    {ℓ₀ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ₀ : StarAlgebra.IsState ℓ₀)
    (hℓ₀_min : (ℓ₀ H).re = groundStateEnergy H)
    (huniq : ∀ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
      StarAlgebra.IsState ℓ → (ℓ H).re = groundStateEnergy H → ℓ = ℓ₀) :
    (∀ (g : G) (f : PauliAlgebra N), ℓ₀ (ρ g f) = ℓ₀ f) ∧
      ∀ {ψ : SpinConfig N → ℂ} {E_lb E_ub : ℝ},
        (∑ σ : SpinConfig N, ‖ψ σ‖ ^ 2 = 1) →
        (groundStateFunctional ψ H).re = groundStateEnergy H →
        E_lb ≤ groundStateEnergy H ∧ groundStateEnergy H ≤ E_ub →
        (∀ g f, groundStateFunctional ψ (ρ g f) = groundStateFunctional ψ f) ∧
          let S_inv := { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
            IsMomentFeasible N d ℓ ∧ (∀ g f, ℓ (ρ g f) = ℓ f) ∧
            E_lb ≤ (ℓ H).re ∧ (ℓ H).re ≤ E_ub ∧ (ℓ O).re = r }
          sInf S_inv ≤ (groundStateFunctional ψ O).re ∧
            (groundStateFunctional ψ O).re ≤ sSup S_inv := by
  have hinv : ∀ (g : G) (f : PauliAlgebra N), ℓ₀ (ρ g f) = ℓ₀ f := fun g f ↦ by
    let φg : PauliAlgebra N →⋆ₐ[ℂ] PauliAlgebra N := (ρ g).toStarAlgHom
    let ℓg : PauliAlgebra N →ₗ[ℂ] ℂ := ℓ₀.comp φg.toAlgHom.toLinearMap
    have hℓg_app : ∀ x, ℓg x = ℓ₀ (ρ g x) := fun _ ↦ rfl
    have hℓg_min : (ℓg H).re = groundStateEnergy H := by
      rw [hℓg_app H, hH_fix g, hℓ₀_min]
    exact (hℓg_app f).symm.trans (DFunLike.congr_fun (huniq ℓg (hℓ₀.comp φg) hℓg_min) f)
  refine ⟨hinv, fun {ψ E_lb E_ub} hψ hGS hEb ↦ ?_⟩
  have hψ_eq := huniq (groundStateFunctional ψ) (isState_groundStateFunctional hψ) hGS
  have hψ_inv : ∀ g f, groundStateFunctional ψ (ρ g f) = groundStateFunctional ψ f := fun g f ↦ by
    rw [hψ_eq]; exact hinv g f
  obtain ⟨⟨B_lb, hB_lb⟩, ⟨B_ub, hB_ub⟩⟩ := bdd_observableMomentSet H O E_lb E_ub hO
  have hmem : (groundStateFunctional ψ O).re ∈
      { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
        IsMomentFeasible N d ℓ ∧ (∀ g f, ℓ (ρ g f) = ℓ f) ∧
        E_lb ≤ (ℓ H).re ∧ (ℓ H).re ≤ E_ub ∧ (ℓ O).re = r } :=
    ⟨groundStateFunctional ψ, isMomentFeasible_of_isState (isState_groundStateFunctional hψ),
      hψ_inv, hGS.symm ▸ hEb.1, hGS.symm ▸ hEb.2, rfl⟩
  refine ⟨hψ_inv, ?_, ?_⟩
  · exact csInf_le ⟨B_lb, by rintro r ⟨ℓ, hℓ, _, h1, h2, rfl⟩; exact hB_lb ⟨ℓ, hℓ, h1, h2, rfl⟩⟩
      hmem
  · exact le_csSup ⟨B_ub, by rintro r ⟨ℓ, hℓ, _, h1, h2, rfl⟩; exact hB_ub ⟨ℓ, hℓ, h1, h2, rfl⟩⟩
      hmem

end ObservableBoundsAndSymmetry

/-! ### 6. Non-Vacuity Witness (N = 1, H = σ₀ᶻ, d = 1) -/

section Witness

/-- For `N = 1` and `H = sigma 0 .z`, the exact ground-state energy is `-1`. -/
theorem groundStateEnergy_sigma_zero_z :
    groundStateEnergy (sigma (0 : Fin 1) .z) = -1 := by
  let H : PauliAlgebra 1 := sigma (0 : Fin 1) .z
  let ψ₁ : SpinConfig 1 → ℂ := fun σ ↦ if σ 0 = 1 then 1 else 0
  have hψ₁ : ∑ σ : SpinConfig 1, ‖ψ₁ σ‖ ^ 2 = 1 := by
    let e : SpinConfig 1 ≃ Fin 2 := ⟨fun σ ↦ σ 0, fun a _ ↦ a,
      fun σ ↦ funext fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
    rw [show (∑ σ : SpinConfig 1, ‖ψ₁ σ‖ ^ 2) =
        ∑ a : Fin 2, ‖if a = 1 then (1 : ℂ) else 0‖ ^ 2 from
      Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    norm_num
  have hmul : (pauliRep H).mulVec ψ₁ = (-1 : ℂ) • ψ₁ := by
    have hrep : pauliRep H = tensorDiagMatrix fun _ : Fin 1 ↦ pauliMatrix .z := by
      rw [show H = pauliMonomial (singlePauliString 0 .z) from
        by rw [singlePauliString_def, pauliMonomial_single], pauliRep_pauliMonomial]
      congr 1; funext i; fin_cases i; simp [singlePauliString_def]
    ext σ; rw [hrep, Matrix.mulVec, dotProduct]
    have hτ : ∀ τ : SpinConfig 1,
        (tensorDiagMatrix (fun _ ↦ pauliMatrix .z) σ τ * ψ₁ τ) =
          if τ = σ then (if σ 0 = 1 then -1 else 0) else 0 := fun τ ↦ by
      rw [tensorDiagMatrix_apply, Fin.prod_univ_one, pauliMatrix_z]
      rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with hσ | hσ <;>
        rcases (by omega : τ 0 = 0 ∨ τ 0 = 1) with hτ | hτ <;>
        simp [ψ₁, funext_iff, Fin.forall_fin_one, hσ, hτ]
    simp_rw [hτ]; simp [ψ₁]
  have hray₁ : (star ψ₁ ⬝ᵥ (pauliRep H).mulVec ψ₁).re = -1 := by
    rw [hmul, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.neg_re, Complex.one_re,
      Complex.neg_im, Complex.one_im, star_dotProduct_self_re, hψ₁]; norm_num
  have hle : groundStateEnergy H ≤ -1 := by rw [← hray₁]; exact groundStateEnergy_le_rayleigh hψ₁
  have hH : IsSelfAdjoint H := isSelfAdjoint_sigma 0 .z
  have hsohs : StarAlgebra.IsSumOfHermitianSquares (H - ((-1 : ℝ) : ℂ) • 1) := by
    let α : ℂ := ((Real.sqrt (1 / 2) : ℝ) : ℂ)
    have hα : α * α = ((1 / 2 : ℝ) : ℂ) := by
      dsimp [α]; norm_cast; exact Real.mul_self_sqrt (by norm_num)
    refine (StarAlgebra.isSumOfHermitianSquares_iff _).mpr ⟨1, fun _ ↦ α • (1 + H), ?_⟩
    rw [Finset.univ_unique, Finset.sum_singleton, star_smul, show star α = α by simp [α],
      smul_mul_assoc, mul_smul_comm, smul_smul, hα, star_add, star_one, hH.star_eq]
    have hsq : (1 + H) * (1 + H) = (2 : ℂ) • (H + 1) := by
      calc (1 + H) * (1 + H) = 1 + H + H + H * H := by noncomm_ring
        _ = (2 : ℂ) • (H + 1) := by rw [sigma_sq 0 .z, two_smul]; abel
    rw [hsq, smul_smul]; norm_num
  have hge : (-1 : ℝ) ≤ groundStateEnergy H :=
    (isNonneg_sub_iff_le_groundStateEnergy hH (-1)).mp
      ((isNonneg_iff_isSumOfHermitianSquares _).mpr hsohs)
  exact le_antisymm hle hge

/-- Concrete non-vacuity witness on `N = 1`, `H = sigma 0 .z`, `d = 1`: all relaxations (3.1)–(3.6)
coincide at `-1` and observable bounds (3.7) hold on `O = sigma 0 .z`. -/
theorem groundStateSDP_nonvacuity_witness :
    let H : PauliAlgebra 1 := sigma (0 : Fin 1) .z
    IsSelfAdjoint H ∧ pauliDeg H ≤ 2 * 1 ∧
      groundStateEnergy H = -1 ∧ nonnegLowerBound H = -1 ∧ stateLowerBound H = -1 ∧
      sohsLowerBound H 1 = -1 ∧ momentLowerBound H 1 = -1 ∧
      ∃ ψ : SpinConfig 1 → ℂ, (∑ σ : SpinConfig 1, ‖ψ σ‖ ^ 2 = 1) ∧
        (groundStateFunctional ψ H).re = -1 ∧
        observableMomentLower H H 1 (-1) (-1) ≤ (groundStateFunctional ψ H).re ∧
        (groundStateFunctional ψ H).re ≤ observableMomentUpper H H 1 (-1) (-1) := by
  intro H
  have hH : IsSelfAdjoint H := isSelfAdjoint_sigma 0 .z
  have hdeg : pauliDeg H ≤ 2 * 1 := by
    rw [show H = pauliMonomial (singlePauliString 0 .z) from
      by rw [singlePauliString_def, pauliMonomial_single],
      pauliDeg_pauliMonomial, pauliStringDeg_singlePauliString]; norm_num
  have hE : groundStateEnergy H = -1 := groundStateEnergy_sigma_zero_z
  obtain ⟨ψ, hψ, _, hray⟩ := exists_unitVec_rayleigh_eq_groundStateEnergy hH
  have hobs := groundState_observable_mem_bounds hdeg hψ hray (by rw [hE]; exact ⟨le_rfl, le_rfl⟩)
  refine ⟨hH, hdeg, hE,
    (nonnegLowerBound_eq_groundStateEnergy hH).trans hE,
    (stateLowerBound_eq_groundStateEnergy hH).trans hE,
    (sohsLowerBound_eq_groundStateEnergy_of_le hH le_rfl).trans hE,
    (momentLowerBound_eq_groundStateEnergy_of_le hH le_rfl).trans hE,
    ψ, hψ, by simpa [hE] using hray, hobs.1, hobs.2⟩

end Witness

end Papers.arxiv_2604_01555
