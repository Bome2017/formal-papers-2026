module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Amaro-Alcalá, Carlos Pineda,
   "Integrable, Mixed, and Chaotic Dynamics in a Single All-to-All Ising Spin Model",
   arXiv:2604.14798 (v1), https://arxiv.org/abs/2604.14798v1, DOI:
   https://doi.org/10.1088/1751-8121/ae5ff8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_14798.Defs
public import Mathlib.Analysis.InnerProductSpace.Symmetric

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Collective Spin Algebra, Hermiticity, Unitarity, and Spectral Bounds

Collective spin identities, $\mathfrak{su}(2)$ Lie algebra and Casimir commutativity, corrected
exponential factorizations, unitarity, $S_N$ permutation invariance, Ising-chain splitting,
classical kicked-top sphere invariance, and RMT spectral bounds for `arXiv:2604.14798v1`, using
standard Lean axioms.

## Main declarations & source correspondence

- Spin & Floquet (`summary.tex` Secs. 3.1–3.2): `commute_opExp*`, `inner_opExp_neg_I_smul`,
  `collectiveSpinZ_sq_eq*`, `ataHamiltonian_eq`, `kickHamiltonian_eq`, `commutatorOp_*`,
  `commute_*_totalSpinSq`, `ataUnitary_eq_phase_mul_exp`, `kickUnitary_eq_exp`,
  `ataFloquetUnitary_eq_exp_mul_exp`, `inner_*Unitary`, `norm_*Unitary`, `qubitPerm`,
  `commute_qubitPerm_*`, `opExp_ataHamiltonian_add_randomChainHamiltonian`.
- Kicked-top, RMT & errata (Secs. 2.2–2.3, 3.1, 4.2): `norm_*_classicalKickedTopStep`,
  `spacingRatio_*`, `spectralRigidity*`, `poissonRatio_*`, `goeRatio_*`, `gueRatio_*`, plus
  errata `sum_pauliZOp_sq_ne_*`, `ataUnitary_ne_*`, `kickUnitary_ne_*`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2604_14798

open QuantumInformation

section OperatorAlgebraAndUnitarity

private lemma commutatorOp_sum_left {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (s : Finset ι) (A : ι → (V →ₗ[R] V)) (B : V →ₗ[R] V) :
    commutatorOp (∑ i ∈ s, A i) B = ∑ i ∈ s, commutatorOp (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, commutatorOp_add_left, ih]

private lemma commutatorOp_sum_right {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (A : V →ₗ[R] V) (s : Finset ι) (B : ι → (V →ₗ[R] V)) :
    commutatorOp A (∑ i ∈ s, B i) = ∑ i ∈ s, commutatorOp A (B i) := by
  simp_rw [commutatorOp_skew A, commutatorOp_sum_left, Finset.sum_neg_distrib]

private lemma commute_sum_left {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {s : Finset ι} {A : ι → (V →ₗ[R] V)} {B : V →ₗ[R] V}
    (h : ∀ i ∈ s, Commute (A i) B) : Commute (∑ i ∈ s, A i) B :=
  Finset.sum_induction A (fun T ↦ Commute T B) (fun _ _ h₁ h₂ ↦ h₁.add_left h₂)
    (Commute.zero_left B) h

private lemma commute_sum_right {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {A : V →ₗ[R] V} {s : Finset ι} {B : ι → (V →ₗ[R] V)}
    (h : ∀ i ∈ s, Commute A (B i)) : Commute A (∑ i ∈ s, B i) :=
  (commute_sum_left fun i hi ↦ (h i hi).symm).symm

/-- If two linear endomorphisms commute, then `opExp A` commutes with `B`. -/
lemma commute_opExp_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {A B : E →ₗ[ℂ] E} (h : Commute A B) : Commute (opExp A) B := by
  rw [Commute, SemiconjBy]; apply (Module.End.toContinuousLinearMap E).injective
  rw [map_mul, map_mul, toContinuousLinearMap_opExp]
  exact (h.map (Module.End.toContinuousLinearMap E)).exp_left

/-- If two linear endomorphisms commute, then `A` commutes with `opExp B`. -/
lemma commute_opExp_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {A B : E →ₗ[ℂ] E} (h : Commute A B) : Commute A (opExp B) :=
  (commute_opExp_left h.symm).symm

/-- If two linear endomorphisms commute, then their operator exponentials commute. -/
lemma commute_opExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {A B : E →ₗ[ℂ] E} (h : Commute A B) : Commute (opExp A) (opExp B) :=
  commute_opExp_right (commute_opExp_left h)

private lemma opExp_apply_of_apply_eq_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {A : E →ₗ[ℂ] E} {v : E} {μ : ℂ}
    (hv : A v = μ • v) : opExp A v = Complex.exp μ • v := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  change (Module.End.toContinuousLinearMap E (opExp A)) v = Complex.exp μ • v
  rw [toContinuousLinearMap_opExp,
    ContinuousLinearMap.exp_apply_of_apply_eq_smul _ hv, Complex.exp_eq_exp_ℂ]

private lemma clm_adjoint_opExp_neg_I_smul_mul_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) :
    (Module.End.toContinuousLinearMap E (opExp (-Complex.I • H))).adjoint *
      Module.End.toContinuousLinearMap E (opExp (-Complex.I • H)) = 1 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let Hclm : E →L[ℂ] E := Module.End.toContinuousLinearMap E H
  have hU : Module.End.toContinuousLinearMap E (opExp (-Complex.I • H)) =
      NormedSpace.exp (-Complex.I • Hclm) := by rw [toContinuousLinearMap_opExp, map_smul]
  have hstarU : (Module.End.toContinuousLinearMap E (opExp (-Complex.I • H))).adjoint =
      NormedSpace.exp (Complex.I • Hclm) := by
    rw [hU, ← ContinuousLinearMap.star_eq_adjoint, NormedSpace.star_exp, star_smul,
      LinearMap.IsSymmetric.isSelfAdjoint hH]; simp
  have hneg : Complex.I • Hclm + -Complex.I • Hclm = 0 := by rw [← add_smul]; simp
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  rw [hstarU, hU, ← NormedSpace.exp_add_of_commute
    (((Commute.refl Hclm).smul_left Complex.I).smul_right (-Complex.I)), hneg,
    NormedSpace.exp_zero]

/-- Symmetric $H$ induces inner-product-preserving $\exp(-i H)$ in finite dimension. -/
theorem inner_opExp_neg_I_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) (ψ φ : E) :
    ⟪opExp (-Complex.I • H) ψ, opExp (-Complex.I • H) φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let U : E →L[ℂ] E := Module.End.toContinuousLinearMap E (opExp (-Complex.I • H))
  change ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right U ψ (U φ), ← mul_apply_eq_comp,
    clm_adjoint_opExp_neg_I_smul_mul_self hH, one_apply_eq_self]

/-- For symmetric $H$ on a finite-dim inner product space, $\exp(-i H)$ preserves norms. -/
theorem norm_opExp_neg_I_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) (ψ : E) :
    ‖opExp (-Complex.I • H) ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_opExp_neg_I_smul hH, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- For symmetric $H$, $\exp(-i H)$ preserves normalized quantum states. -/
theorem isNormalizedState_opExp_neg_I_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric)
    {ψ : E} (hψ : IsNormalizedState ψ) : IsNormalizedState (opExp (-Complex.I • H) ψ) := by
  rw [isNormalizedState_iff, norm_opExp_neg_I_smul hH, hψ.norm_eq_one]

end OperatorAlgebraAndUnitarity

section CollectiveSpinAlgebra

/-- Expansion of $\bigl(\sum_i Z_i\bigr)^2$ into identity and strictly upper-triangular pairs. -/
theorem sum_pauliZOp_sq_eq (N : ℕ) :
    (∑ i : Fin N, pauliZOp i) ^ 2 =
      (N : ℂ) • (LinearMap.id : QubitSpace N →ₗ[ℂ] QubitSpace N) +
        (2 : ℂ) • ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
          pauliZOp p.1 ∘ₗ pauliZOp p.2 := by
  have hsq : (∑ i : Fin N, pauliZOp i) ^ 2 =
      ∑ p : Fin N × Fin N, pauliZOp p.1 ∘ₗ pauliZOp p.2 := by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum, Module.End.mul_eq_comp]
    exact (Fintype.sum_prod_type (fun p : Fin N × Fin N ↦ pauliZOp p.1 ∘ₗ pauliZOp p.2)).symm
  have hpart : ∑ p : Fin N × Fin N, pauliZOp p.1 ∘ₗ pauliZOp p.2 =
      ∑ p : Fin N × Fin N, (if p.1 = p.2 then pauliZOp p.1 ∘ₗ pauliZOp p.2 else 0) +
        (∑ p : Fin N × Fin N, (if p.1 < p.2 then pauliZOp p.1 ∘ₗ pauliZOp p.2 else 0) +
          ∑ p : Fin N × Fin N, (if p.2 < p.1 then pauliZOp p.1 ∘ₗ pauliZOp p.2 else 0)) := by
    simp only [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [ne_of_lt h, h, not_lt_of_gt h]
    · simp [h]
    · simp [ne_of_gt h, h, not_lt_of_gt h]
  have hdiag : ∑ p : Fin N × Fin N, (if p.1 = p.2 then pauliZOp p.1 ∘ₗ pauliZOp p.2 else 0) =
      (N : ℂ) • (LinearMap.id : QubitSpace N →ₗ[ℂ] QubitSpace N) := by
    rw [Fintype.sum_prod_type]; simp [pauliZOp_comp_self, Nat.cast_smul_eq_nsmul]
  have hswap : ∑ p : Fin N × Fin N, (if p.2 < p.1 then pauliZOp p.1 ∘ₗ pauliZOp p.2 else 0) =
      ∑ p : Fin N × Fin N, (if p.1 < p.2 then pauliZOp p.1 ∘ₗ pauliZOp p.2 else 0) := by
    refine Fintype.sum_equiv (Equiv.prodComm (Fin N) (Fin N)) _ _ fun p ↦ ?_
    have hcomm := (commutatorOp_eq_zero_iff (pauliZOp p.1) (pauliZOp p.2)).mp
      (commutatorOp_pauliZOp p.1 p.2)
    rw [Equiv.prodComm_apply]; dsimp only [Prod.fst_swap, Prod.snd_swap]; rw [hcomm]
  rw [hsq, hpart, hdiag, hswap, ← two_smul ℂ, Finset.sum_filter]

/-- Expansion of $J_z^2$ into $\sigma_i^z \sigma_k^z$ couplings plus $\frac{N}{4}\mathbb{1}$. -/
theorem collectiveSpinZ_sq_eq (N : ℕ) :
    collectiveSpinZ N ^ 2 =
      ((1 / 2 : ℝ) : ℂ) •
          ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
            pauliZOp p.1 ∘ₗ pauliZOp p.2 +
        (((N : ℝ) / 4 : ℝ) : ℂ) • LinearMap.id := by
  rw [collectiveSpinZ_def, sq, Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.comp_smul,
    ← Module.End.mul_eq_comp, ← sq, sum_pauliZOp_sq_eq, smul_add, smul_add, smul_smul, smul_smul,
    smul_smul, smul_smul, add_comm]
  congr 1 <;> · congr 1; push_cast; ring

/-- Expression for $J_z^2$ via $H_{\mathrm{A}}(\tau_{\mathrm{A}})$ when $\tau_{\mathrm{A}}≠0$. -/
theorem collectiveSpinZ_sq_eq_ataHamiltonian (N : ℕ) {τA : ℝ} (hτ : τA ≠ 0) :
    collectiveSpinZ N ^ 2 =
      ((1 / (2 * τA) : ℝ) : ℂ) • ataHamiltonian N τA +
        (((N : ℝ) / 4 : ℝ) : ℂ) • LinearMap.id := by
  rw [collectiveSpinZ_sq_eq, ataHamiltonian_def, smul_smul]
  congr 2; rw [← Complex.ofReal_mul]; congr 1; field_simp

/-- Expression for $H_{\mathrm{A}}(\tau_{\mathrm{A}})$ in terms of $J_z^2$. -/
theorem ataHamiltonian_eq (N : ℕ) (τA : ℝ) :
    ataHamiltonian N τA =
      (2 * τA : ℂ) • (collectiveSpinZ N ^ 2 - (((N : ℝ) / 4 : ℝ) : ℂ) • LinearMap.id) := by
  rw [collectiveSpinZ_sq_eq, add_sub_cancel_right, ataHamiltonian_def, smul_smul]
  congr 1; push_cast; ring

/-- Expression for $H_{\mathrm{K}}(b_x)$ in terms of $J_x$. -/
theorem kickHamiltonian_eq (N : ℕ) (bx : ℝ) :
    kickHamiltonian N bx = (2 * bx : ℂ) • collectiveSpinX N := by
  rw [kickHamiltonian_def, collectiveSpinX_def, smul_smul]; congr 1; push_cast; ring

/-- Counterexample showing $(\sum_i \sigma_i^z)^2 \ne J_z^2$ for every $N > 0$. -/
theorem sum_pauliZOp_sq_ne_collectiveSpinZ_sq {N : ℕ} (hN : 0 < N) :
    (∑ i : Fin N, pauliZOp i) ^ 2 ≠ collectiveSpinZ N ^ 2 := by
  intro heq; let x₀ : Fin N → Bool := fun _ ↦ false
  have hS : (∑ i : Fin N, pauliZOp i) (ket x₀) = (N : ℂ) • ket x₀ := by
    ext x; simp [pauliZOp_ket, x₀, Finset.sum_apply, Finset.sum_const]
  have hJ : collectiveSpinZ N (ket x₀) = ((N : ℂ) / 2) • ket x₀ := by
    rw [collectiveSpinZ_def, LinearMap.smul_apply, hS, smul_smul]; congr 1; push_cast; ring
  have hval := congr_arg (fun T : QubitSpace N →ₗ[ℂ] QubitSpace N ↦ (T (ket x₀)).ofLp x₀) heq
  simp only [sq, mul_apply_eq_comp, hS, hJ, map_smul, smul_smul, PiLp.smul_apply, smul_eq_mul,
    ket_apply, ↓reduceIte, mul_one] at hval
  have hreal : (N : ℝ) * N = ((N : ℝ) / 2) * ((N : ℝ) / 2) :=
    Complex.ofReal_injective (by simpa [Nat.cast_mul] using hval)
  nlinarith [show (0 : ℝ) < N from Nat.cast_pos.mpr hN]

end CollectiveSpinAlgebra

section HermiticityAndSU2Algebra

/-- The collective $x$-spin operator $J_x$ is symmetric on `QubitSpace N`. -/
lemma isSymmetric_collectiveSpinX (N : ℕ) : (collectiveSpinX N).IsSymmetric := by
  rw [collectiveSpinX_def]
  exact (LinearMap.isSymmetric_sum Finset.univ fun i _ ↦ isSymmetric_pauliXOp i).smul
    (Complex.conj_ofReal _)

/-- The collective $y$-spin operator $J_y$ is symmetric on `QubitSpace N`. -/
lemma isSymmetric_collectiveSpinY (N : ℕ) : (collectiveSpinY N).IsSymmetric := by
  rw [collectiveSpinY_def]
  exact (LinearMap.isSymmetric_sum Finset.univ fun i _ ↦ isSymmetric_pauliYOp i).smul
    (Complex.conj_ofReal _)

/-- The collective $z$-spin operator $J_z$ is symmetric on `QubitSpace N`. -/
lemma isSymmetric_collectiveSpinZ (N : ℕ) : (collectiveSpinZ N).IsSymmetric := by
  rw [collectiveSpinZ_def]
  exact (LinearMap.isSymmetric_sum Finset.univ fun i _ ↦ isSymmetric_pauliZOp i).smul
    (Complex.conj_ofReal _)

/-- The total angular momentum squared $\mathbf{J}^2$ is symmetric on `QubitSpace N`. -/
lemma isSymmetric_totalSpinSq (N : ℕ) : (totalSpinSq N).IsSymmetric := by
  rw [totalSpinSq_def]
  exact ((isSymmetric_collectiveSpinX N).pow 2).add ((isSymmetric_collectiveSpinY N).pow 2) |>.add
    ((isSymmetric_collectiveSpinZ N).pow 2)

/-- The all-to-all Ising Hamiltonian $H_{\mathrm{A}}(\tau_{\mathrm{A}})$ is symmetric. -/
lemma isSymmetric_ataHamiltonian (N : ℕ) (τA : ℝ) : (ataHamiltonian N τA).IsSymmetric := by
  rw [ataHamiltonian_eq, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
  exact (((isSymmetric_collectiveSpinZ N).pow 2).sub
    (LinearMap.IsSymmetric.id.smul (Complex.conj_ofReal _))).smul (Complex.conj_ofReal _)

/-- The transverse kick Hamiltonian $H_{\mathrm{K}}(b_x)$ is symmetric. -/
lemma isSymmetric_kickHamiltonian (N : ℕ) (bx : ℝ) : (kickHamiltonian N bx).IsSymmetric := by
  rw [kickHamiltonian_eq, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
  exact (isSymmetric_collectiveSpinX N).smul (Complex.conj_ofReal _)

private lemma isSymmetric_pauliZOp_comp (N : ℕ) (i j : Fin N) :
    (pauliZOp i ∘ₗ pauliZOp j).IsSymmetric := by
  rw [← Module.End.mul_eq_comp]
  exact (isSymmetric_pauliZOp i).mul_of_commute (isSymmetric_pauliZOp j)
    ((commutatorOp_eq_zero_iff_commute _ _).mp (commutatorOp_pauliZOp i j))

/-- The nearest-neighbour Ising chain Hamiltonian $H_{\mathrm{C}}$ is symmetric. -/
lemma isSymmetric_isingChainHamiltonian (N : ℕ) : (isingChainHamiltonian N).IsSymmetric := by
  rw [isingChainHamiltonian_def]
  exact LinearMap.isSymmetric_sum Finset.univ fun i _ ↦ isSymmetric_pauliZOp_comp N i (nextSite i)

/-- The disordered Ising chain Hamiltonian $H_{\mathrm{RC}}(\boldsymbol{\delta})$ is symmetric. -/
lemma isSymmetric_randomChainHamiltonian (N : ℕ) (δ : Fin N → ℝ) :
    (randomChainHamiltonian N δ).IsSymmetric := by
  rw [randomChainHamiltonian_def]
  exact LinearMap.isSymmetric_sum Finset.univ fun i _ ↦
    (isSymmetric_pauliZOp_comp N i (nextSite i)).smul (Complex.conj_ofReal _)

private lemma commutatorOp_collective_helper (N : ℕ)
    (A B C : Fin N → QubitSpace N →ₗ[ℂ] QubitSpace N)
    (hsame : ∀ i, commutatorOp (A i) (B i) = ((2 : ℂ) * Complex.I) • C i)
    (hne : ∀ {i j}, i ≠ j → commutatorOp (A i) (B j) = 0) :
    commutatorOp (((1 / 2 : ℝ) : ℂ) • ∑ i : Fin N, A i)
        (((1 / 2 : ℝ) : ℂ) • ∑ j : Fin N, B j) =
      Complex.I • (((1 / 2 : ℝ) : ℂ) • ∑ i : Fin N, C i) := by
  rw [commutatorOp_smul_left, commutatorOp_smul_right, commutatorOp_sum_left]
  have hterm : ∀ i : Fin N, commutatorOp (A i) (∑ j : Fin N, B j) =
      ((2 : ℂ) * Complex.I) • C i := fun i ↦ by
    rw [commutatorOp_sum_right, Finset.sum_eq_single i
      (fun j _ hj ↦ hne hj.symm) (fun hi ↦ absurd (Finset.mem_univ i) hi), hsame]
  simp_rw [hterm, ← Finset.smul_sum, smul_smul]; congr 1; push_cast; ring

/-- Collective $\mathfrak{su}(2)$ Lie algebra relation $[J_x, J_y] = i J_z$. -/
theorem commutatorOp_collectiveSpinX_collectiveSpinY (N : ℕ) :
    commutatorOp (collectiveSpinX N) (collectiveSpinY N) = Complex.I • collectiveSpinZ N := by
  rw [collectiveSpinX_def, collectiveSpinY_def, collectiveSpinZ_def]
  exact commutatorOp_collective_helper N pauliXOp pauliYOp pauliZOp
    commutatorOp_pauliXOp_pauliYOp_same commutatorOp_pauliXOp_pauliYOp_of_ne

/-- Collective $\mathfrak{su}(2)$ Lie algebra relation $[J_y, J_z] = i J_x$. -/
theorem commutatorOp_collectiveSpinY_collectiveSpinZ (N : ℕ) :
    commutatorOp (collectiveSpinY N) (collectiveSpinZ N) = Complex.I • collectiveSpinX N := by
  rw [collectiveSpinY_def, collectiveSpinZ_def, collectiveSpinX_def]
  exact commutatorOp_collective_helper N pauliYOp pauliZOp pauliXOp
    commutatorOp_pauliYOp_pauliZOp_same commutatorOp_pauliYOp_pauliZOp_of_ne

/-- Collective $\mathfrak{su}(2)$ Lie algebra relation $[J_z, J_x] = i J_y$. -/
theorem commutatorOp_collectiveSpinZ_collectiveSpinX (N : ℕ) :
    commutatorOp (collectiveSpinZ N) (collectiveSpinX N) = Complex.I • collectiveSpinY N := by
  rw [collectiveSpinZ_def, collectiveSpinX_def, collectiveSpinY_def]
  exact commutatorOp_collective_helper N pauliZOp pauliXOp pauliYOp
    commutatorOp_pauliZOp_pauliXOp_same commutatorOp_pauliZOp_pauliXOp_of_ne

private lemma commute_casimir_of_lie {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B C : V →ₗ[ℂ] V} {c : ℂ}
    (hAB : commutatorOp A B = c • C) (hCA : commutatorOp C A = c • B) :
    Commute A (A ^ 2 + B ^ 2 + C ^ 2) := by
  rw [← commutatorOp_eq_zero_iff_commute]
  simp only [commutatorOp_add_right, sq, Module.End.mul_eq_comp, commutatorOp_comp_right,
    commutatorOp_self, LinearMap.zero_comp, LinearMap.comp_zero, add_zero, hAB,
    commutatorOp_skew A C, hCA, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.neg_comp,
    LinearMap.comp_neg, ← smul_add, ← neg_add, add_comm (B ∘ₗ C) (C ∘ₗ B)]; abel

/-- The collective $x$-spin $J_x$ commutes with $\mathbf{J}^2$. -/
theorem commute_collectiveSpinX_totalSpinSq (N : ℕ) :
    Commute (collectiveSpinX N) (totalSpinSq N) := by
  rw [totalSpinSq_def]
  exact commute_casimir_of_lie (commutatorOp_collectiveSpinX_collectiveSpinY N)
    (commutatorOp_collectiveSpinZ_collectiveSpinX N)

/-- The collective $y$-spin $J_y$ commutes with $\mathbf{J}^2$. -/
theorem commute_collectiveSpinY_totalSpinSq (N : ℕ) :
    Commute (collectiveSpinY N) (totalSpinSq N) := by
  have h := commute_casimir_of_lie (commutatorOp_collectiveSpinY_collectiveSpinZ N)
    (commutatorOp_collectiveSpinX_collectiveSpinY N)
  rw [totalSpinSq_def]; simpa only [add_assoc, add_comm (collectiveSpinX N ^ 2)] using h

/-- The collective $z$-spin $J_z$ commutes with $\mathbf{J}^2$. -/
theorem commute_collectiveSpinZ_totalSpinSq (N : ℕ) :
    Commute (collectiveSpinZ N) (totalSpinSq N) := by
  have h := commute_casimir_of_lie (commutatorOp_collectiveSpinZ_collectiveSpinX N)
    (commutatorOp_collectiveSpinY_collectiveSpinZ N)
  rw [totalSpinSq_def]; simpa only [add_assoc, add_comm (collectiveSpinZ N ^ 2)] using h

/-- Vanishing commutator $[J_x, \mathbf{J}^2] = 0$. -/
lemma commutatorOp_collectiveSpinX_totalSpinSq (N : ℕ) :
    commutatorOp (collectiveSpinX N) (totalSpinSq N) = 0 :=
  (commutatorOp_eq_zero_iff_commute _ _).mpr (commute_collectiveSpinX_totalSpinSq N)

/-- Vanishing commutator $[J_y, \mathbf{J}^2] = 0$. -/
lemma commutatorOp_collectiveSpinY_totalSpinSq (N : ℕ) :
    commutatorOp (collectiveSpinY N) (totalSpinSq N) = 0 :=
  (commutatorOp_eq_zero_iff_commute _ _).mpr (commute_collectiveSpinY_totalSpinSq N)

/-- Vanishing commutator $[J_z, \mathbf{J}^2] = 0$. -/
lemma commutatorOp_collectiveSpinZ_totalSpinSq (N : ℕ) :
    commutatorOp (collectiveSpinZ N) (totalSpinSq N) = 0 :=
  (commutatorOp_eq_zero_iff_commute _ _).mpr (commute_collectiveSpinZ_totalSpinSq N)

/-- $H_{\mathrm{A}}(\tau_{\mathrm{A}})$ commutes with $\mathbf{J}^2$. -/
theorem commute_ataHamiltonian_totalSpinSq (N : ℕ) (τA : ℝ) :
    Commute (ataHamiltonian N τA) (totalSpinSq N) := by
  rw [ataHamiltonian_eq]
  refine (((commute_collectiveSpinZ_totalSpinSq N).pow_left 2).sub_left ?_).smul_left _
  rw [← Module.End.one_eq_id]; exact (Commute.one_left _).smul_left _

/-- Vanishing commutator $[H_{\mathrm{A}}(\tau_{\mathrm{A}}), \mathbf{J}^2] = 0$. -/
lemma commutatorOp_ataHamiltonian_totalSpinSq (N : ℕ) (τA : ℝ) :
    commutatorOp (ataHamiltonian N τA) (totalSpinSq N) = 0 :=
  (commutatorOp_eq_zero_iff_commute _ _).mpr (commute_ataHamiltonian_totalSpinSq N τA)

/-- The transverse kick Hamiltonian $H_{\mathrm{K}}(b_x)$ commutes with $\mathbf{J}^2$. -/
theorem commute_kickHamiltonian_totalSpinSq (N : ℕ) (bx : ℝ) :
    Commute (kickHamiltonian N bx) (totalSpinSq N) := by
  rw [kickHamiltonian_eq]; exact (commute_collectiveSpinX_totalSpinSq N).smul_left _

/-- Vanishing commutator $[H_{\mathrm{K}}(b_x), \mathbf{J}^2] = 0$. -/
lemma commutatorOp_kickHamiltonian_totalSpinSq (N : ℕ) (bx : ℝ) :
    commutatorOp (kickHamiltonian N bx) (totalSpinSq N) = 0 :=
  (commutatorOp_eq_zero_iff_commute _ _).mpr (commute_kickHamiltonian_totalSpinSq N bx)

/-- $U_{\mathrm{A}}(\tau_{\mathrm{A}})$ commutes with $\mathbf{J}^2$. -/
theorem commute_ataUnitary_totalSpinSq (N : ℕ) (τA : ℝ) :
    Commute (ataUnitary N τA) (totalSpinSq N) := by
  rw [ataUnitary_def]
  exact commute_opExp_left ((commute_ataHamiltonian_totalSpinSq N τA).smul_left _)

/-- Vanishing commutator $[U_{\mathrm{A}}(\tau_{\mathrm{A}}), \mathbf{J}^2] = 0$. -/
lemma commutatorOp_ataUnitary_totalSpinSq (N : ℕ) (τA : ℝ) :
    commutatorOp (ataUnitary N τA) (totalSpinSq N) = 0 :=
  (commutatorOp_eq_zero_iff_commute _ _).mpr (commute_ataUnitary_totalSpinSq N τA)

/-- The transverse kick unitary $U_{\mathrm{K}}(b_x)$ commutes with $\mathbf{J}^2$. -/
theorem commute_kickUnitary_totalSpinSq (N : ℕ) (bx : ℝ) :
    Commute (kickUnitary N bx) (totalSpinSq N) := by
  rw [kickUnitary_def]
  exact commute_opExp_left ((commute_kickHamiltonian_totalSpinSq N bx).smul_left _)

/-- Vanishing commutator $[U_{\mathrm{K}}(b_x), \mathbf{J}^2] = 0$. -/
lemma commutatorOp_kickUnitary_totalSpinSq (N : ℕ) (bx : ℝ) :
    commutatorOp (kickUnitary N bx) (totalSpinSq N) = 0 :=
  (commutatorOp_eq_zero_iff_commute _ _).mpr (commute_kickUnitary_totalSpinSq N bx)

/-- The Floquet unitary $U_{\mathrm{KA}}(\tau_{\mathrm{A}}, b_x)$ commutes with $\mathbf{J}^2$. -/
theorem commute_ataFloquetUnitary_totalSpinSq (N : ℕ) (τA bx : ℝ) :
    Commute (ataFloquetUnitary N τA bx) (totalSpinSq N) := by
  rw [ataFloquetUnitary_def, ← Module.End.mul_eq_comp]
  exact (commute_kickUnitary_totalSpinSq N bx).mul_left (commute_ataUnitary_totalSpinSq N τA)

/-- Vanishing commutator $[U_{\mathrm{KA}}(\tau_{\mathrm{A}}, b_x), \mathbf{J}^2] = 0$. -/
lemma commutatorOp_ataFloquetUnitary_totalSpinSq (N : ℕ) (τA bx : ℝ) :
    commutatorOp (ataFloquetUnitary N τA bx) (totalSpinSq N) = 0 :=
  (commutatorOp_eq_zero_iff_commute _ _).mpr (commute_ataFloquetUnitary_totalSpinSq N τA bx)

end HermiticityAndSU2Algebra

section ExponentialFactoringAndUnitarity

/-- Phase-factored form of $U_{\mathrm{A}}(\tau_{\mathrm{A}})$ in terms of $J_z^2$. -/
theorem ataUnitary_eq_phase_mul_exp (N : ℕ) (τA : ℝ) :
    ataUnitary N τA =
      Complex.exp (Complex.I * (τA * N / 2)) •
        opExp ((-Complex.I * (2 * τA)) • (collectiveSpinZ N ^ 2)) := by
  rw [ataUnitary_def, ataHamiltonian_eq]
  have harg : -Complex.I • ((2 * τA : ℂ) •
        (collectiveSpinZ N ^ 2 - (((N : ℝ) / 4 : ℝ) : ℂ) • LinearMap.id)) =
      (Complex.I * (τA * N / 2)) • (LinearMap.id : QubitSpace N →ₗ[ℂ] QubitSpace N) +
        (-Complex.I * (2 * τA)) • (collectiveSpinZ N ^ 2) := by
    simp only [smul_sub, smul_smul]; rw [sub_eq_neg_add, ← neg_smul]; congr 1; congr 1
    push_cast; ring
  rw [harg, opExp_add_of_commute (by
      rw [← Module.End.one_eq_id]; exact (Commute.one_left _).smul_left _),
    opExp_smul_id, LinearMap.smul_comp, LinearMap.id_comp]

/-- Corrected exponential expression $U_{\mathrm{K}}(b_x) = \exp(-2 i b_x J_x)$. -/
theorem kickUnitary_eq_exp (N : ℕ) (bx : ℝ) :
    kickUnitary N bx = opExp ((-Complex.I * (2 * bx)) • collectiveSpinX N) := by
  rw [kickUnitary_def, kickHamiltonian_eq, smul_smul]

/-- Corrected exponential factorization of the kicked all-to-all Ising Floquet operator. -/
theorem ataFloquetUnitary_eq_exp_mul_exp (N : ℕ) (τA bx : ℝ) :
    ataFloquetUnitary N τA bx =
      Complex.exp (Complex.I * (τA * N / 2)) •
        (opExp ((-Complex.I * (2 * bx)) • collectiveSpinX N) ∘ₗ
          opExp ((-Complex.I * (2 * τA)) • (collectiveSpinZ N ^ 2))) := by
  rw [ataFloquetUnitary_def, kickUnitary_eq_exp, ataUnitary_eq_phase_mul_exp, LinearMap.comp_smul]

private lemma exp_neg_I_mul_ne_one {c : ℝ} (hc0 : 0 < c) (hcπ : c < Real.pi) :
    Complex.exp (-Complex.I * c) ≠ 1 := by
  intro h
  have him := congr_arg Complex.im h
  have harg : (-Complex.I * c : ℂ) = ⟨0, -c⟩ := Complex.ext (by simp) (by simp)
  rw [Complex.exp_im, harg, Real.exp_zero, one_mul, Complex.one_im, Real.sin_neg] at him
  linarith [Real.sin_pos_of_pos_of_lt_pi hc0 hcπ]

/-- Counterexample: negative-phase factorization fails at $N = 1, \tau_{\mathrm{A}} = 1$. -/
theorem ataUnitary_ne_neg_phase_mul_exp :
    ataUnitary 1 1 ≠
      Complex.exp (-Complex.I * ((1 : ℝ) * (1 : ℕ) / 2)) •
        opExp ((-Complex.I * (2 * (1 : ℝ))) • (collectiveSpinZ 1 ^ 2)) := by
  intro heq
  have hempty : (Finset.univ : Finset (Fin 1 × Fin 1)).filter (fun p ↦ p.1 < p.2) = ∅ := by
    ext p; simp [Fin.eq_zero p.1, Fin.eq_zero p.2]
  have hLHS : ataUnitary 1 1 = LinearMap.id := by
    rw [ataUnitary_def, ataHamiltonian_def, hempty]; simp
  have hJ : collectiveSpinZ 1 ^ 2 =
      ((1 / 4 : ℝ) : ℂ) • (LinearMap.id : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) := by
    rw [collectiveSpinZ_sq_eq, hempty]; simp
  rw [hLHS, hJ, smul_smul, show (-Complex.I * (2 * (1 : ℝ))) * ((1 / 4 : ℝ) : ℂ) =
      -Complex.I * (1 / 2 : ℝ) by push_cast; ring, opExp_smul_id, smul_smul,
      ← Complex.exp_add] at heq
  let x₀ : Fin 1 → Bool := fun _ ↦ false
  have hval := congr_arg (fun T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 ↦ (T (ket x₀)).ofLp x₀) heq
  simp only [LinearMap.id_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
    ↓reduceIte, mul_one, show -Complex.I * ((1 : ℝ) * (1 : ℕ) / 2) + -Complex.I * (1 / 2 : ℝ) =
      -Complex.I * (1 : ℝ) by push_cast; ring] at hval
  exact exp_neg_I_mul_ne_one zero_lt_one (by linarith [Real.pi_gt_d2]) hval.symm

/-- Counterexample: omitting the factor $2$ in the kick exponent fails at $N = 1, b_x = 1$. -/
theorem kickUnitary_ne_single_spinX_exp :
    kickUnitary 1 1 ≠ opExp ((-Complex.I * (1 : ℝ)) • collectiveSpinX 1) := by
  intro heq
  let x₀ : Fin 1 → Bool := fun _ ↦ false
  let x₁ : Fin 1 → Bool := fun _ ↦ true
  let ψ : QubitSpace 1 := ket x₀ + ket x₁
  have hX : collectiveSpinX 1 ψ = ((1 / 2 : ℝ) : ℂ) • ψ := by
    rw [collectiveSpinX_def, LinearMap.smul_apply, Fintype.sum_unique, Fin.default_eq_zero,
      map_add, pauliXOp_ket, pauliXOp_ket,
      show bitFlip 0 x₀ = x₁ from by ext i; simp [Fin.eq_zero i, bitFlip_same, x₀, x₁],
      show bitFlip 0 x₁ = x₀ from by ext i; simp [Fin.eq_zero i, bitFlip_same, x₀, x₁],
      add_comm]
  have hLHS : kickUnitary 1 1 ψ = Complex.exp (-Complex.I) • ψ := by
    rw [kickUnitary_eq_exp]; exact opExp_apply_of_apply_eq_smul
      (by rw [LinearMap.smul_apply, hX, smul_smul]; congr 1; push_cast; ring)
  have hRHS : opExp ((-Complex.I * (1 : ℝ)) • collectiveSpinX 1) ψ =
      Complex.exp (-Complex.I * (1 / 2 : ℝ)) • ψ := opExp_apply_of_apply_eq_smul
    (by rw [LinearMap.smul_apply, hX, smul_smul]; congr 1; push_cast; ring)
  have hval := congr_arg (fun T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 ↦ (T ψ).ofLp x₀) heq
  have hψ0 : ψ.ofLp x₀ = 1 := by
    have hx : x₀ ≠ x₁ := fun h ↦ by simpa [x₀, x₁] using congr_fun h 0
    simp [ψ, ket_apply, hx]
  rw [hLHS, hRHS] at hval; simp only [PiLp.smul_apply, smul_eq_mul, hψ0, mul_one] at hval
  have hratio : Complex.exp (-Complex.I * (1 / 2 : ℝ)) = 1 := by
    simpa only [← Complex.exp_add, show (-Complex.I : ℂ) + Complex.I * (1 / 2 : ℝ) =
      -Complex.I * (1 / 2 : ℝ) by push_cast; ring, show -Complex.I * (1 / 2 : ℝ) +
      Complex.I * (1 / 2 : ℝ) = 0 by ring, Complex.exp_zero] using
      congr_arg (· * Complex.exp (Complex.I * (1 / 2 : ℝ))) hval
  exact exp_neg_I_mul_ne_one (by norm_num) (by linarith [Real.pi_gt_d2]) hratio

/-- Inner-product preservation (unitarity) for $U_{\mathrm{A}}(\tau_{\mathrm{A}})$. -/
theorem inner_ataUnitary (N : ℕ) (τA : ℝ) (ψ φ : QubitSpace N) :
    ⟪ataUnitary N τA ψ, ataUnitary N τA φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [ataUnitary_def]; exact inner_opExp_neg_I_smul (isSymmetric_ataHamiltonian N τA) ψ φ

/-- Norm preservation for $U_{\mathrm{A}}(\tau_{\mathrm{A}})$. -/
theorem norm_ataUnitary (N : ℕ) (τA : ℝ) (ψ : QubitSpace N) : ‖ataUnitary N τA ψ‖ = ‖ψ‖ := by
  rw [ataUnitary_def]; exact norm_opExp_neg_I_smul (isSymmetric_ataHamiltonian N τA) ψ

/-- `ataUnitary N τA` preserves normalized quantum states. -/
theorem isNormalizedState_ataUnitary (N : ℕ) (τA : ℝ) {ψ : QubitSpace N}
    (hψ : IsNormalizedState ψ) : IsNormalizedState (ataUnitary N τA ψ) := by
  rw [isNormalizedState_iff, norm_ataUnitary, hψ.norm_eq_one]

/-- Inner-product preservation (unitarity) for $U_{\mathrm{K}}(b_x)$. -/
theorem inner_kickUnitary (N : ℕ) (bx : ℝ) (ψ φ : QubitSpace N) :
    ⟪kickUnitary N bx ψ, kickUnitary N bx φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [kickUnitary_def]; exact inner_opExp_neg_I_smul (isSymmetric_kickHamiltonian N bx) ψ φ

/-- Norm preservation for $U_{\mathrm{K}}(b_x)$. -/
theorem norm_kickUnitary (N : ℕ) (bx : ℝ) (ψ : QubitSpace N) : ‖kickUnitary N bx ψ‖ = ‖ψ‖ := by
  rw [kickUnitary_def]; exact norm_opExp_neg_I_smul (isSymmetric_kickHamiltonian N bx) ψ

/-- `kickUnitary N bx` preserves normalized quantum states. -/
theorem isNormalizedState_kickUnitary (N : ℕ) (bx : ℝ) {ψ : QubitSpace N}
    (hψ : IsNormalizedState ψ) : IsNormalizedState (kickUnitary N bx ψ) := by
  rw [isNormalizedState_iff, norm_kickUnitary, hψ.norm_eq_one]

/-- Inner-product preservation (unitarity) for $U_{\mathrm{KA}}(\tau_{\mathrm{A}}, b_x)$. -/
theorem inner_ataFloquetUnitary (N : ℕ) (τA bx : ℝ) (ψ φ : QubitSpace N) :
    ⟪ataFloquetUnitary N τA bx ψ, ataFloquetUnitary N τA bx φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  simp_rw [ataFloquetUnitary_apply]; rw [inner_kickUnitary, inner_ataUnitary]

/-- Norm preservation for $U_{\mathrm{KA}}(\tau_{\mathrm{A}}, b_x)$. -/
theorem norm_ataFloquetUnitary (N : ℕ) (τA bx : ℝ) (ψ : QubitSpace N) :
    ‖ataFloquetUnitary N τA bx ψ‖ = ‖ψ‖ := by
  rw [ataFloquetUnitary_apply, norm_kickUnitary, norm_ataUnitary]

/-- `ataFloquetUnitary N τA bx` preserves normalized quantum states. -/
theorem isNormalizedState_ataFloquetUnitary (N : ℕ) (τA bx : ℝ) {ψ : QubitSpace N}
    (hψ : IsNormalizedState ψ) : IsNormalizedState (ataFloquetUnitary N τA bx ψ) := by
  rw [isNormalizedState_iff, norm_ataFloquetUnitary, hψ.norm_eq_one]

/-- Inner-product preservation (unitarity) for $U_{\mathrm{C}}(\tau_{\mathrm{C}})$. -/
theorem inner_isingChainUnitary (N : ℕ) (τC : ℝ) (ψ φ : QubitSpace N) :
    ⟪isingChainUnitary N τC ψ, isingChainUnitary N τC φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [isingChainUnitary_def, mul_smul]; exact inner_opExp_neg_I_smul
    ((isSymmetric_isingChainHamiltonian N).smul (Complex.conj_ofReal τC)) ψ φ

/-- Norm preservation for $U_{\mathrm{C}}(\tau_{\mathrm{C}})$. -/
theorem norm_isingChainUnitary (N : ℕ) (τC : ℝ) (ψ : QubitSpace N) :
    ‖isingChainUnitary N τC ψ‖ = ‖ψ‖ := by
  rw [isingChainUnitary_def, mul_smul]; exact norm_opExp_neg_I_smul
    ((isSymmetric_isingChainHamiltonian N).smul (Complex.conj_ofReal τC)) ψ

/-- `isingChainUnitary N τC` preserves normalized quantum states. -/
theorem isNormalizedState_isingChainUnitary (N : ℕ) (τC : ℝ) {ψ : QubitSpace N}
    (hψ : IsNormalizedState ψ) : IsNormalizedState (isingChainUnitary N τC ψ) := by
  rw [isNormalizedState_iff, norm_isingChainUnitary, hψ.norm_eq_one]

/-- Inner-product preservation (unitarity) for $U_{\mathrm{RC}}(\boldsymbol{\delta})$. -/
theorem inner_randomChainUnitary (N : ℕ) (δ : Fin N → ℝ) (ψ φ : QubitSpace N) :
    ⟪randomChainUnitary N δ ψ, randomChainUnitary N δ φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [randomChainUnitary_def]
  exact inner_opExp_neg_I_smul (isSymmetric_randomChainHamiltonian N δ) ψ φ

/-- Norm preservation for $U_{\mathrm{RC}}(\boldsymbol{\delta})$. -/
theorem norm_randomChainUnitary (N : ℕ) (δ : Fin N → ℝ) (ψ : QubitSpace N) :
    ‖randomChainUnitary N δ ψ‖ = ‖ψ‖ := by
  rw [randomChainUnitary_def]
  exact norm_opExp_neg_I_smul (isSymmetric_randomChainHamiltonian N δ) ψ

/-- `randomChainUnitary N δ` preserves normalized quantum states. -/
theorem isNormalizedState_randomChainUnitary (N : ℕ) (δ : Fin N → ℝ) {ψ : QubitSpace N}
    (hψ : IsNormalizedState ψ) : IsNormalizedState (randomChainUnitary N δ ψ) := by
  rw [isNormalizedState_iff, norm_randomChainUnitary, hψ.norm_eq_one]

end ExponentialFactoringAndUnitarity

section PermutationInvariance

private def bitstringPerm {N : ℕ} (π : Equiv.Perm (Fin N)) :
    (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun x := x ∘ π.symm
  invFun x := x ∘ π
  left_inv x := funext fun i ↦ congrArg x (π.symm_apply_apply i)
  right_inv x := funext fun i ↦ congrArg x (π.apply_symm_apply i)

/-- Unitary permutation representation of $\pi \in S_N$ on `QubitSpace N`. -/
noncomputable def qubitPerm {N : ℕ} (π : Equiv.Perm (Fin N)) :
    QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitstringPerm π)

/-- Coordinate evaluation of `qubitPerm π`. -/
@[simp]
lemma qubitPerm_apply {N : ℕ} (π : Equiv.Perm (Fin N)) (ψ : QubitSpace N) (x : Fin N → Bool) :
    (qubitPerm π ψ).ofLp x = ψ.ofLp (x ∘ π) := (rfl)

/-- The identity permutation induces the identity isometric equivalence. -/
@[simp]
lemma qubitPerm_one (N : ℕ) :
    qubitPerm (1 : Equiv.Perm (Fin N)) = LinearIsometryEquiv.refl ℂ (QubitSpace N) := by
  ext ψ x; simp

/-- The inverse of `qubitPerm π` is `qubitPerm π.symm`. -/
@[simp]
lemma qubitPerm_symm {N : ℕ} (π : Equiv.Perm (Fin N)) :
    (qubitPerm π).symm = qubitPerm π.symm := by
  ext ψ x; rw [qubitPerm, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl

/-- Composition law for qubit permutations: $P_{\pi_1 \pi_2} = P_{\pi_1} \circ P_{\pi_2}$. -/
lemma qubitPerm_mul {N : ℕ} (π₁ π₂ : Equiv.Perm (Fin N)) (ψ : QubitSpace N) :
    qubitPerm (π₁ * π₂) ψ = qubitPerm π₁ (qubitPerm π₂ ψ) := by ext x; rfl

private lemma bitFlip_comp_perm {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) (x : Fin N → Bool) :
    bitFlip i (x ∘ π) = (bitFlip (π i) x) ∘ π := by
  ext k; simp only [Function.comp_apply, bitFlip_eval, Equiv.apply_eq_iff_eq]

/-- Equivariance of `pauliXOp`: $P_\pi \circ X_i = X_{\pi(i)} \circ P_\pi$. -/
lemma qubitPerm_comp_pauliXOp {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) :
    (qubitPerm π).toLinearMap ∘ₗ pauliXOp i = pauliXOp (π i) ∘ₗ (qubitPerm π).toLinearMap := by
  ext ψ x; simp [bitFlip_comp_perm]

/-- Equivariance of `pauliYOp`: $P_\pi \circ Y_i = Y_{\pi(i)} \circ P_\pi$. -/
lemma qubitPerm_comp_pauliYOp {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) :
    (qubitPerm π).toLinearMap ∘ₗ pauliYOp i = pauliYOp (π i) ∘ₗ (qubitPerm π).toLinearMap := by
  ext ψ x; simp [bitFlip_comp_perm]

/-- Equivariance of `pauliZOp`: $P_\pi \circ Z_i = Z_{\pi(i)} \circ P_\pi$. -/
lemma qubitPerm_comp_pauliZOp {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) :
    (qubitPerm π).toLinearMap ∘ₗ pauliZOp i = pauliZOp (π i) ∘ₗ (qubitPerm π).toLinearMap := by
  ext ψ x; simp

private lemma commute_qubitPerm_sum {N : ℕ} (π : Equiv.Perm (Fin N))
    (A : Fin N → QubitSpace N →ₗ[ℂ] QubitSpace N)
    (heq : ∀ i : Fin N, (qubitPerm π).toLinearMap ∘ₗ A i = A (π i) ∘ₗ (qubitPerm π).toLinearMap) :
    Commute (qubitPerm π).toLinearMap (∑ i : Fin N, A i) := by
  rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  simp_rw [← LinearMap.comp_apply, heq, LinearMap.comp_apply]
  exact Equiv.sum_comp π fun i ↦ A i ((qubitPerm π).toLinearMap ψ)

/-- Every qubit permutation commutes with $J_x$. -/
theorem commute_qubitPerm_collectiveSpinX {N : ℕ} (π : Equiv.Perm (Fin N)) :
    Commute (qubitPerm π).toLinearMap (collectiveSpinX N) := by
  rw [collectiveSpinX_def]
  exact (commute_qubitPerm_sum π pauliXOp (qubitPerm_comp_pauliXOp π)).smul_right _

/-- Every qubit permutation commutes with $J_y$. -/
theorem commute_qubitPerm_collectiveSpinY {N : ℕ} (π : Equiv.Perm (Fin N)) :
    Commute (qubitPerm π).toLinearMap (collectiveSpinY N) := by
  rw [collectiveSpinY_def]
  exact (commute_qubitPerm_sum π pauliYOp (qubitPerm_comp_pauliYOp π)).smul_right _

/-- Every qubit permutation commutes with $J_z$. -/
theorem commute_qubitPerm_collectiveSpinZ {N : ℕ} (π : Equiv.Perm (Fin N)) :
    Commute (qubitPerm π).toLinearMap (collectiveSpinZ N) := by
  rw [collectiveSpinZ_def]
  exact (commute_qubitPerm_sum π pauliZOp (qubitPerm_comp_pauliZOp π)).smul_right _

/-- Every qubit permutation commutes with $\mathbf{J}^2$. -/
theorem commute_qubitPerm_totalSpinSq {N : ℕ} (π : Equiv.Perm (Fin N)) :
    Commute (qubitPerm π).toLinearMap (totalSpinSq N) := by
  rw [totalSpinSq_def]
  exact ((commute_qubitPerm_collectiveSpinX π).pow_right 2).add_right
    ((commute_qubitPerm_collectiveSpinY π).pow_right 2) |>.add_right
    ((commute_qubitPerm_collectiveSpinZ π).pow_right 2)

/-- Every qubit permutation commutes with $H_{\mathrm{A}}(\tau_{\mathrm{A}})$. -/
theorem commute_qubitPerm_ataHamiltonian {N : ℕ} (π : Equiv.Perm (Fin N)) (τA : ℝ) :
    Commute (qubitPerm π).toLinearMap (ataHamiltonian N τA) := by
  rw [ataHamiltonian_eq]
  refine (((commute_qubitPerm_collectiveSpinZ π).pow_right 2).sub_right ?_).smul_right _
  rw [← Module.End.one_eq_id]; exact (Commute.one_right _).smul_right _

/-- Every qubit permutation commutes with $H_{\mathrm{K}}(b_x)$. -/
theorem commute_qubitPerm_kickHamiltonian {N : ℕ} (π : Equiv.Perm (Fin N)) (bx : ℝ) :
    Commute (qubitPerm π).toLinearMap (kickHamiltonian N bx) := by
  rw [kickHamiltonian_eq]; exact (commute_qubitPerm_collectiveSpinX π).smul_right _

/-- Every qubit permutation commutes with $U_{\mathrm{A}}(\tau_{\mathrm{A}})$. -/
theorem commute_qubitPerm_ataUnitary {N : ℕ} (π : Equiv.Perm (Fin N)) (τA : ℝ) :
    Commute (qubitPerm π).toLinearMap (ataUnitary N τA) := by
  rw [ataUnitary_def]
  exact commute_opExp_right ((commute_qubitPerm_ataHamiltonian π τA).smul_right _)

/-- Every qubit permutation commutes with $U_{\mathrm{K}}(b_x)$. -/
theorem commute_qubitPerm_kickUnitary {N : ℕ} (π : Equiv.Perm (Fin N)) (bx : ℝ) :
    Commute (qubitPerm π).toLinearMap (kickUnitary N bx) := by
  rw [kickUnitary_def]
  exact commute_opExp_right ((commute_qubitPerm_kickHamiltonian π bx).smul_right _)

/-- Every qubit permutation commutes with $U_{\mathrm{KA}}(\tau_{\mathrm{A}}, b_x)$. -/
theorem commute_qubitPerm_ataFloquetUnitary {N : ℕ} (π : Equiv.Perm (Fin N)) (τA bx : ℝ) :
    Commute (qubitPerm π).toLinearMap (ataFloquetUnitary N τA bx) := by
  rw [ataFloquetUnitary_def, ← Module.End.mul_eq_comp]
  exact (commute_qubitPerm_kickUnitary π bx).mul_right (commute_qubitPerm_ataUnitary π τA)

end PermutationInvariance

section IsingChainPerturbations

private lemma commute_pauliZOp (N : ℕ) (i j : Fin N) : Commute (pauliZOp i) (pauliZOp j) :=
  (commutatorOp_eq_zero_iff_commute _ _).mp (commutatorOp_pauliZOp i j)

private lemma commute_pauliZOp_comp_pauliZOp (N : ℕ) (i j k l : Fin N) :
    Commute (pauliZOp i ∘ₗ pauliZOp j) (pauliZOp k ∘ₗ pauliZOp l) := by
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
  exact ((commute_pauliZOp N i k).mul_right (commute_pauliZOp N i l)).mul_left
    ((commute_pauliZOp N j k).mul_right (commute_pauliZOp N j l))

/-- $H_{\mathrm{A}}(\tau_{\mathrm{A}})$ commutes with $H_{\mathrm{C}}$. -/
theorem commute_ataHamiltonian_isingChainHamiltonian (N : ℕ) (τA : ℝ) :
    Commute (ataHamiltonian N τA) (isingChainHamiltonian N) := by
  rw [ataHamiltonian_def, isingChainHamiltonian_def]
  refine (commute_sum_left fun p _ ↦ commute_sum_right fun q _ ↦
    commute_pauliZOp_comp_pauliZOp N p.1 p.2 q (nextSite q)).smul_left _

/-- Vanishing commutator $[H_{\mathrm{A}}(\tau_{\mathrm{A}}), H_{\mathrm{C}}] = 0$. -/
theorem commutatorOp_ataHamiltonian_isingChainHamiltonian (N : ℕ) (τA : ℝ) :
    commutatorOp (ataHamiltonian N τA) (isingChainHamiltonian N) = 0 :=
  (commutatorOp_eq_zero_iff_commute _ _).mpr (commute_ataHamiltonian_isingChainHamiltonian N τA)

/-- $H_{\mathrm{A}}(\tau_{\mathrm{A}})$ commutes with $H_{\mathrm{RC}}(\boldsymbol{\delta})$. -/
theorem commute_ataHamiltonian_randomChainHamiltonian (N : ℕ) (τA : ℝ) (δ : Fin N → ℝ) :
    Commute (ataHamiltonian N τA) (randomChainHamiltonian N δ) := by
  rw [ataHamiltonian_def, randomChainHamiltonian_def]
  refine (commute_sum_left fun p _ ↦ commute_sum_right fun q _ ↦
    (commute_pauliZOp_comp_pauliZOp N p.1 p.2 q (nextSite q)).smul_right _).smul_left _

/-- $[H_{\mathrm{A}}(\tau_{\mathrm{A}}), H_{\mathrm{RC}}(\boldsymbol{\delta})] = 0$. -/
theorem commutatorOp_ataHamiltonian_randomChainHamiltonian (N : ℕ) (τA : ℝ) (δ : Fin N → ℝ) :
    commutatorOp (ataHamiltonian N τA) (randomChainHamiltonian N δ) = 0 :=
  (commutatorOp_eq_zero_iff_commute _ _).mpr
    (commute_ataHamiltonian_randomChainHamiltonian N τA δ)

/-- $U_{\mathrm{A}}(\tau_{\mathrm{A}})$ commutes with $U_{\mathrm{C}}(\tau_{\mathrm{C}})$. -/
theorem commute_ataUnitary_isingChainUnitary (N : ℕ) (τA τC : ℝ) :
    Commute (ataUnitary N τA) (isingChainUnitary N τC) := by
  rw [ataUnitary_def, isingChainUnitary_def]; exact commute_opExp
    (((commute_ataHamiltonian_isingChainHamiltonian N τA).smul_left _).smul_right _)

/-- $U_{\mathrm{A}}(\tau_{\mathrm{A}})$ commutes with $U_{\mathrm{RC}}(\boldsymbol{\delta})$. -/
theorem commute_ataUnitary_randomChainUnitary (N : ℕ) (τA : ℝ) (δ : Fin N → ℝ) :
    Commute (ataUnitary N τA) (randomChainUnitary N δ) := by
  rw [ataUnitary_def, randomChainUnitary_def]; exact commute_opExp
    (((commute_ataHamiltonian_randomChainHamiltonian N τA δ).smul_left _).smul_right _)

/-- Exact exponential splitting for the disordered Ising-chain perturbation. -/
theorem opExp_ataHamiltonian_add_randomChainHamiltonian (N : ℕ) (τA : ℝ) (δ : Fin N → ℝ) :
    opExp (-Complex.I • (ataHamiltonian N τA + randomChainHamiltonian N δ)) =
      randomChainUnitary N δ ∘ₗ ataUnitary N τA := by
  rw [add_comm, smul_add, opExp_add_of_commute
    ((((commute_ataHamiltonian_randomChainHamiltonian N τA δ).symm).smul_left _).smul_right _),
    ← randomChainUnitary_def, ← ataUnitary_def]

end IsingChainPerturbations

section ClassicalKickedTopSphere

/-- The classical kicked-top map preserves the squared Euclidean norm. -/
theorem norm_sq_classicalKickedTopStep (τT α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖classicalKickedTopStep τT α v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
    classicalKickedTopStep_apply_zero, classicalKickedTopStep_apply_one,
    classicalKickedTopStep_apply_two]
  linear_combination (v.ofLp 0 ^ 2 + (v.ofLp 1 * Real.cos α - v.ofLp 2 * Real.sin α) ^ 2) *
    Real.sin_sq_add_cos_sq (τT * (v.ofLp 1 * Real.sin α + v.ofLp 2 * Real.cos α)) +
    (v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2) * Real.sin_sq_add_cos_sq α

/-- The classical kicked-top map is norm-preserving on `EuclideanSpace ℝ (Fin 3)`. -/
@[simp]
theorem norm_classicalKickedTopStep (τT α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖classicalKickedTopStep τT α v‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_classicalKickedTopStep τT α v)

/-- If $v$ lies on `Metric.sphere 0 r`, then so does `classicalKickedTopStep τT α v`. -/
theorem mem_sphere_classicalKickedTopStep {τT α r : ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r) :
    classicalKickedTopStep τT α v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r := by
  simpa using hv

/-- At vanishing kick and twist parameters, the classical kicked-top map is the identity. -/
@[simp]
theorem classicalKickedTopStep_zero_zero (v : EuclideanSpace ℝ (Fin 3)) :
    classicalKickedTopStep 0 0 v = v := by ext i; fin_cases i <;> simp

end ClassicalKickedTopSphere

section RandomMatrixStatisticsBounds

/-- Non-negativity of the adjacent level-spacing ratio for non-negative spacings. -/
lemma spacingRatio_nonneg {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) : 0 ≤ spacingRatio s₁ s₂ := by
  rw [spacingRatio_def]; exact div_nonneg (le_min h₁ h₂) (le_max_of_le_left h₁)

/-- Upper bound $\tilde{r}(s_1, s_2) \le 1$ for non-negative spacings. -/
lemma spacingRatio_le_one {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) : spacingRatio s₁ s₂ ≤ 1 := by
  rw [spacingRatio_def]
  rcases le_total s₁ s₂ with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]; exact div_le_one_of_le₀ hle h₂
  · rw [min_eq_right hle, max_eq_left hle]; exact div_le_one_of_le₀ hle h₁

/-- Symmetry of the adjacent level-spacing ratio in its arguments. -/
lemma spacingRatio_symm (s₁ s₂ : ℝ) : spacingRatio s₁ s₂ = spacingRatio s₂ s₁ := by
  rw [spacingRatio_def, spacingRatio_def, min_comm, max_comm]

/-- Non-negativity of the mean consecutive level-spacing ratio for non-negative spacings. -/
lemma meanSpacingRatio_nonneg {m : ℕ} {s : Fin (m + 2) → ℝ} (hs : ∀ i, 0 ≤ s i) :
    0 ≤ meanSpacingRatio s := by
  rw [meanSpacingRatio_def]
  exact div_nonneg (Finset.sum_nonneg fun n _ ↦ spacingRatio_nonneg (hs _) (hs _)) (by positivity)

/-- Upper bound $\langle \tilde{r} \rangle \le 1$ for non-negative level spacings. -/
lemma meanSpacingRatio_le_one {m : ℕ} {s : Fin (m + 2) → ℝ} (hs : ∀ i, 0 ≤ s i) :
    meanSpacingRatio s ≤ 1 := by
  rw [meanSpacingRatio_def]; refine div_le_one_of_le₀ ?_ (by positivity)
  simpa using Finset.sum_le_sum (s := Finset.univ) fun (n : Fin (m + 1)) _ ↦
    spacingRatio_le_one (hs n.succ) (hs n.castSucc)

/-- Non-negativity of the integrated squared deviation for $L \ge 0$. -/
lemma spectralRigidityDeviation_nonneg (S : Finset ℝ) (a b : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ spectralRigidityDeviation S a b L := by
  rw [spectralRigidityDeviation_def]
  exact intervalIntegral.integral_nonneg_of_forall hL fun _ ↦ sq_nonneg _

/-- Non-negativity of the Dyson–Mehta spectral rigidity $\Delta_3(L) \ge 0$ for $L \ge 0$. -/
theorem spectralRigidity_nonneg (S : Finset ℝ) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ spectralRigidity S L := by
  rw [spectralRigidity_def]; refine Real.sInf_nonneg ?_
  rintro v ⟨a, b, rfl⟩; exact spectralRigidityDeviation_nonneg S a b hL

private lemma sqrt_three_gt : (1.73205 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)

private lemma sqrt_three_lt : Real.sqrt 3 < (1.732051 : ℝ) :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Lower numerical bracket $0.386 < r_{\mathrm{Poisson}}$. -/
theorem poissonRatio_gt : (0.386 : ℝ) < poissonRatio := by
  rw [poissonRatio_def]; linarith [Real.log_two_gt_d9]

/-- Upper numerical bracket $r_{\mathrm{Poisson}} < 0.387$. -/
theorem poissonRatio_lt : poissonRatio < (0.387 : ℝ) := by
  rw [poissonRatio_def]; linarith [Real.log_two_lt_d9]

/-- Positivity of the Poisson ensemble mean spacing ratio: $0 < 2 \ln 2 - 1$. -/
theorem poissonRatio_pos : 0 < poissonRatio := lt_trans (by norm_num) poissonRatio_gt

/-- Lower numerical bracket $0.535 < r_{\mathrm{GOE}}$. -/
theorem goeRatio_gt : (0.535 : ℝ) < goeRatio := by rw [goeRatio_def]; linarith [sqrt_three_lt]

/-- Upper numerical bracket $r_{\mathrm{GOE}} < 0.5365$. -/
theorem goeRatio_lt : goeRatio < (0.5365 : ℝ) := by rw [goeRatio_def]; linarith [sqrt_three_gt]

/-- Lower numerical bracket $0.6026 < r_{\mathrm{GUE}}$. -/
theorem gueRatio_gt : (0.6026 : ℝ) < gueRatio := by
  rw [gueRatio_def]
  have h1 : (2 * 1.73205 : ℝ) / 3.141593 < (2 * 1.73205 : ℝ) / Real.pi :=
    div_lt_div_of_pos_left (by norm_num) Real.pi_pos Real.pi_lt_d6
  linarith [div_lt_div_of_pos_right
    (show (2 * 1.73205 : ℝ) < 2 * Real.sqrt 3 by linarith [sqrt_three_gt]) Real.pi_pos]

/-- Upper numerical bracket $r_{\mathrm{GUE}} < 0.6027$. -/
theorem gueRatio_lt : gueRatio < (0.6027 : ℝ) := by
  rw [gueRatio_def]
  have h1 : (2 * 1.732051 : ℝ) / Real.pi < (2 * 1.732051 : ℝ) / 3.141592 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_d6
  linarith [div_lt_div_of_pos_right
    (show 2 * Real.sqrt 3 < (2 * 1.732051 : ℝ) by linarith [sqrt_three_lt]) Real.pi_pos]

/-- Strict upper bound $r_{\mathrm{GUE}} < 1$. -/
theorem gueRatio_lt_one : gueRatio < 1 := lt_trans gueRatio_lt (by norm_num)

/-- Strict ordering $r_{\mathrm{Poisson}} < r_{\mathrm{GOE}}$. -/
theorem poissonRatio_lt_goeRatio : poissonRatio < goeRatio :=
  lt_trans poissonRatio_lt (lt_trans (by norm_num) goeRatio_gt)

/-- Strict ordering $r_{\mathrm{GOE}} < r_{\mathrm{GUE}}$. -/
theorem goeRatio_lt_gueRatio : goeRatio < gueRatio :=
  lt_trans goeRatio_lt (lt_trans (by norm_num) gueRatio_gt)

end RandomMatrixStatisticsBounds

end Papers.arxiv_2604_14798
