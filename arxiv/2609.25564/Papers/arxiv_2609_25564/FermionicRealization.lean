module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alisson M. Silva, "Finite
   Rodriguez-Villegas Approximants to the Riemann $ξ$-Function", arXiv:2609.25564 (v1),
   https://arxiv.org/abs/2609.25564. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25564.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Fermionic Fock-Space Realization of the Finite Rodríguez-Villegas Numerator

This module formalizes the fermionic Fock-space realization, grand-canonical Gibbs state
factorization, binomial occupation moments, and particle--hole reciprocity interpretation from
Alisson M. Silva, *Finite Rodríguez-Villegas Approximants to the Riemann $\xi$-Function*
(`arXiv:2609.25564v1`), under standard Lean axioms.

## Main declarations

- `finrank_fermionFock` and `finrank_exteriorPower_fin`: $\dim_{\mathbb{C}} \mathcal{F}_E = 2^E$
  and $\dim_{\mathbb{C}} \bigwedge^j \mathbb{C}^E = \binom{E}{j}$.
- `fermionFockBasis_mem_exteriorPower`, `fermionNumberOp_apply_of_mem_exteriorPower`, and
  `fermionParityOp_apply_of_mem_exteriorPower`: sector membership of occupation basis vectors and
  scalar action of $N$ and $(-1)^N$ on $\bigwedge^j \mathbb{C}^E$.
- `fermionDiagonalOp_comp`, `trace_fermionDiagonalOp`, and `fermionSupertrace_diagonalOp`:
  multiplicativity and sector-by-sector trace and supertrace formulas for $f(N)$.
- `rvNumeratorPoly_aeval_eq_supertrace` and `rvNumeratorPoly_eval_eq_supertrace`: exact supertrace
  realization $U_E(q) = \mathrm{Str}_{\mathcal{F}_E}(P_\xi(N / E) q^N)$.
- `rvNumeratorPoly_eval_neg_exp_eq_trace` and `trace_fermionBoltzmannOp`: parity sign cancellation
  $U_E(-e^u) = \mathrm{Tr}_{\mathcal{F}_E}(P_\xi(N / E) e^{u N})$ and partition function
  $\mathrm{Tr}_{\mathcal{F}_E}(e^{u N}) = (1 + e^u)^E$.
- `bernsteinProfilePoly_eval_sigmoid_eq_gibbs_trace`,
  `bernsteinProfilePoly_eval_sigmoid_eq_trace_gibbsState`,
  `bernsteinProfilePoly_eval_eq_binomial_expectation`, and `fermionic_realization`: normalized
  Gibbs-trace and $\mathrm{Binomial}(E, x)$ expectation identities for $B_E P_\xi(x)$.
- `fermionTensorEquiv_conj_gibbsState` and `fermionTensorEquiv_conj_gibbsState_sigmoid`:
  factorization $e^{u N} / (1 + e^u)^E = \varrho_x^{\otimes E}$ across one-mode spaces.
- `trace_gibbsState_comp_diagonalOp`, `binomial_expectation_div`, and `binomial_variance_div`:
  general thermal-to-binomial expectation identity $\mathrm{Tr}(\varrho_{E, u} g(N)) =
  \mathbb{E}_{\sigma(u)}[g(N)]$, mean $\mathbb{E}_x(N / E) = x$, and variance
  $\mathrm{Var}_x(N / E) = x(1 - x) / E$ under `ProbabilityTheory.binomial`.
- `particleHoleInvolution_conj_numberOp`, `particleHoleInvolution_conj_profileOp`,
  `particleHoleInvolution_conj_parityOp`, and `rvNumeratorPoly_reciprocity_via_fock`:
  particle--hole conjugation identities and Fock-space supertrace proof of
  $U_E(q) = q^E U_E(q^{-1})$ for even $E$.

## Source correspondence

- `main.tex` (`arXiv:2609.25564v1`):
  - Section 4, Theorem 4.1 (`\label{thm:fermionic}`), equations `(eq:supertrace)` and
    `(eq:gibbs-trace)`, and proof (lines 309--342).
  - Section 4, one-mode tensor-product factorization and binomial occupation mean/variance
    (lines 344--357).
  - Section 4, particle--hole involution $C_E$ and Fock-space derivation of reciprocity
    (lines 359--374).
  - Section 5, grand-canonical Gibbs state `(eq:gibbs-state)` and thermal expectation
    $\mathrm{Tr}(\varrho_{E, u} P_\xi(N / E))$ (lines 388--409).
-/

public section

namespace Papers.arxiv_2609_25564

open Complex Real Filter MeasureTheory Set Topology Polynomial TensorProduct PiTensorProduct
open scoped BigOperators Convolution ProbabilityTheory Topology unitInterval

/-! ### 1. Sector grading, functional calculus, trace, and supertrace on $\mathcal{F}_E$ -/

/-- The $E$-mode fermionic Fock space $\mathcal{F}_E = \bigwedge^\bullet \mathbb{C}^E$ has complex
dimension $2^E$. -/
theorem finrank_fermionFock (E : ℕ) :
    Module.finrank ℂ (FermionFock E) = 2 ^ E := by
  rw [Module.finrank_eq_card_basis (fermionFockBasis E), Fintype.card_finset, Fintype.card_fin]

/-- The $j$-particle sector $\bigwedge^j \mathbb{C}^E$ of $\mathcal{F}_E$ has complex dimension
$\binom{E}{j}$. -/
theorem finrank_exteriorPower_fin (E j : ℕ) :
    Module.finrank ℂ (⋀[ℂ]^j (Fin E → ℂ)) = E.choose j := by
  rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]

/-- An occupation basis vector $e_S$ with $|S| = j$ lies in the $j$-particle exterior power
submodule $\bigwedge^j \mathbb{C}^E \subseteq \mathcal{F}_E$. -/
theorem fermionFockBasis_mem_exteriorPower (E j : ℕ) {S : Finset (Fin E)} (hS : S.card = j) :
    fermionFockBasis E S ∈ (⋀[ℂ]^j (Fin E → ℂ) : Submodule ℂ (FermionFock E)) := by
  let s : Set.powersetCard (Fin E) j := Set.powersetCard.ofCard hS
  have hs : (s : Finset (Fin E)) = S := Set.powersetCard.val_ofCard hS
  rw [fermionFockBasis_def, ← hs, ExteriorAlgebra.basis_eq_coe_basis]
  exact Submodule.coe_mem _

/-- Every diagonal number-operator functional $f(N)$ acts on the $j$-particle sector
$\bigwedge^j \mathbb{C}^E$ as scalar multiplication by $f(j)$. -/
theorem fermionDiagonalOp_apply_of_mem_exteriorPower (E j : ℕ) (f : ℕ → ℂ)
    {v : FermionFock E} (hv : v ∈ (⋀[ℂ]^j (Fin E → ℂ) : Submodule ℂ (FermionFock E))) :
    fermionDiagonalOp E f v = f j • v := by
  let b := (Pi.basisFun ℂ (Fin E)).exteriorPower j
  let ι := (⋀[ℂ]^j (Fin E → ℂ) : Submodule ℂ (FermionFock E)).subtype
  have hmap : (fermionDiagonalOp E f).comp ι = f j • ι := by
    refine b.ext fun s ↦ ?_
    have hcoe : ι (b s) = fermionFockBasis E (s : Finset (Fin E)) := by
      rw [fermionFockBasis_def, ExteriorAlgebra.basis_eq_coe_basis]
      rfl
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hcoe, fermionDiagonalOp_basis,
      Set.powersetCard.card_eq]
  exact DFunLike.congr_fun hmap ⟨v, hv⟩

/-- The fermion-number operator $N$ acts on the $j$-particle sector $\bigwedge^j \mathbb{C}^E$ by
multiplication by $j$. -/
theorem fermionNumberOp_apply_of_mem_exteriorPower (E j : ℕ)
    {v : FermionFock E} (hv : v ∈ (⋀[ℂ]^j (Fin E → ℂ) : Submodule ℂ (FermionFock E))) :
    fermionNumberOp E v = (j : ℂ) • v := by
  rw [fermionNumberOp_def]
  exact fermionDiagonalOp_apply_of_mem_exteriorPower E j _ hv

/-- The fermion parity operator $(-1)^N$ acts on the $j$-particle sector
$\bigwedge^j \mathbb{C}^E$ by multiplication by $(-1)^j$. -/
theorem fermionParityOp_apply_of_mem_exteriorPower (E j : ℕ)
    {v : FermionFock E} (hv : v ∈ (⋀[ℂ]^j (Fin E → ℂ) : Submodule ℂ (FermionFock E))) :
    fermionParityOp E v = (-1 : ℂ) ^ j • v := by
  rw [fermionParityOp_def]
  exact fermionDiagonalOp_apply_of_mem_exteriorPower E j _ hv

/-- The constant-one diagonal operator on $\mathcal{F}_E$ is the identity endomorphism. -/
@[simp]
theorem fermionDiagonalOp_one (E : ℕ) :
    fermionDiagonalOp E (fun _ ↦ 1) = LinearMap.id := by
  refine (fermionFockBasis E).ext fun S ↦ ?_
  simp

/-- Scalar-multiplication compatibility for the functional calculus $f \mapsto f(N)$. -/
theorem fermionDiagonalOp_smul (E : ℕ) (c : ℂ) (f : ℕ → ℂ) :
    fermionDiagonalOp E (fun j ↦ c * f j) = c • fermionDiagonalOp E f := by
  refine (fermionFockBasis E).ext fun S ↦ ?_
  simp [mul_smul]

/-- Additive compatibility for the functional calculus $f \mapsto f(N)$. -/
theorem fermionDiagonalOp_add (E : ℕ) (f g : ℕ → ℂ) :
    fermionDiagonalOp E (fun j ↦ f j + g j) = fermionDiagonalOp E f + fermionDiagonalOp E g := by
  refine (fermionFockBasis E).ext fun S ↦ ?_
  simp [add_smul]

/-- Subtractive compatibility for the functional calculus $f \mapsto f(N)$. -/
theorem fermionDiagonalOp_sub (E : ℕ) (f g : ℕ → ℂ) :
    fermionDiagonalOp E (fun j ↦ f j - g j) = fermionDiagonalOp E f - fermionDiagonalOp E g := by
  refine (fermionFockBasis E).ext fun S ↦ ?_
  simp [sub_smul]

/-- Composition of diagonal number-operator functionals corresponds to pointwise multiplication:
$f(N) g(N) = (fg)(N)$. -/
theorem fermionDiagonalOp_comp (E : ℕ) (f g : ℕ → ℂ) :
    fermionDiagonalOp E f ∘ₗ fermionDiagonalOp E g =
      fermionDiagonalOp E (fun j ↦ f j * g j) := by
  refine (fermionFockBasis E).ext fun S ↦ ?_
  simp [← mul_smul, mul_comm]

/-- Any two diagonal number-operator functionals commute on $\mathcal{F}_E$. -/
theorem fermionDiagonalOp_comm (E : ℕ) (f g : ℕ → ℂ) :
    fermionDiagonalOp E f ∘ₗ fermionDiagonalOp E g =
      fermionDiagonalOp E g ∘ₗ fermionDiagonalOp E f := by
  rw [fermionDiagonalOp_comp, fermionDiagonalOp_comp]
  congr 1
  ext j
  exact mul_comm (f j) (g j)

/-- Sector-by-sector trace formula for diagonal operators $f(N)$ on $\mathcal{F}_E$:
$$\mathrm{Tr}_{\mathcal{F}_E}(f(N)) = \sum_{j=0}^E \binom{E}{j} f(j).$$ -/
theorem trace_fermionDiagonalOp (E : ℕ) (f : ℕ → ℂ) :
    LinearMap.trace ℂ (FermionFock E) (fermionDiagonalOp E f) =
      ∑ j ∈ Finset.range (E + 1), (E.choose j : ℂ) * f j := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ (fermionFockBasis E) (fermionDiagonalOp E f),
    Matrix.trace]
  have hdiag : ∀ S : Finset (Fin E),
      LinearMap.toMatrix (fermionFockBasis E) (fermionFockBasis E)
        (fermionDiagonalOp E f) S S = f S.card := by
    intro S
    rw [LinearMap.toMatrix_apply, fermionDiagonalOp_basis, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same]
  simp_rw [Matrix.diag_apply, hdiag]
  have huniv : (Finset.univ : Finset (Finset (Fin E))) =
      (Finset.univ : Finset (Fin E)).powerset := by
    ext S
    simp
  rw [huniv, ← Finset.sum_fiberwise_of_maps_to
    (g := Finset.card) (t := Finset.range (E + 1)) (fun S _ ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      simpa using Finset.card_le_univ S)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.powersetCard_eq_filter]
  have hsum : ∑ S ∈ (Finset.univ : Finset (Fin E)).powersetCard j, f S.card =
      ∑ _S ∈ (Finset.univ : Finset (Fin E)).powersetCard j, f j := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]

/-- Sector-by-sector supertrace formula for diagonal operators $f(N)$ on $\mathcal{F}_E$:
$$\mathrm{Str}_{\mathcal{F}_E}(f(N)) = \sum_{j=0}^E (-1)^j \binom{E}{j} f(j).$$ -/
theorem fermionSupertrace_diagonalOp (E : ℕ) (f : ℕ → ℂ) :
    fermionSupertrace E (fermionDiagonalOp E f) =
      ∑ j ∈ Finset.range (E + 1), (-1 : ℂ) ^ j * (E.choose j : ℂ) * f j := by
  rw [fermionSupertrace_apply, fermionParityOp_def, fermionDiagonalOp_comp,
    trace_fermionDiagonalOp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### 2. Supertrace realization, Gibbs trace, and binomial expectation -/

private theorem sigmoid_eq_exp_div (u : ℝ) :
    Real.sigmoid u = Real.exp u / (1 + Real.exp u) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  have hexp : Real.exp u ≠ 0 := Real.exp_ne_zero u
  have h1 : 1 + Real.exp u ≠ 0 := by positivity
  field_simp
  ring

private theorem bernsteinPolynomial_real_eval (E j : ℕ) (x : ℝ) :
    (bernsteinPolynomial ℝ E j).eval x =
      (E.choose j : ℝ) * x ^ j * (1 - x) ^ (E - j) := by
  change ((E.choose j : ℝ[X]) * X ^ j * (1 - X) ^ (E - j)).eval x = _
  simp

/-- Complex supertrace realization of the finite Rodríguez-Villegas numerator:
$$U_E(q) = \mathrm{Str}_{\mathcal{F}_E}\!\left(P_\xi(N / E) q^N\right).$$ -/
theorem rvNumeratorPoly_aeval_eq_supertrace (E : ℕ) (q : ℂ) :
    Polynomial.aeval q (rvNumeratorPoly E) =
      fermionSupertrace E (fermionProfileOp E ∘ₗ fermionFugacityOp E q) := by
  rw [rvNumeratorPoly_def, map_sum, fermionProfileOp_def, fermionFugacityOp_def,
    fermionDiagonalOp_comp, fermionSupertrace_diagonalOp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, real_smul, mul_one,
    map_pow, Polynomial.aeval_X, rvNumeratorCoeff_apply]
  push_cast
  ring

/-- Real-argument supertrace realization of the finite Rodríguez-Villegas numerator $U_E(q)$. -/
theorem rvNumeratorPoly_eval_eq_supertrace (E : ℕ) (q : ℝ) :
    (((rvNumeratorPoly E).eval q : ℝ) : ℂ) =
      fermionSupertrace E (fermionProfileOp E ∘ₗ fermionFugacityOp E (q : ℂ)) := by
  rw [← rvNumeratorPoly_aeval_eq_supertrace, rvNumeratorPoly_def, ← Polynomial.coe_evalRingHom,
    map_sum, map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Algebra.algebraMap_eq_smul_one]

/-- At fugacity $q = -e^u$, the parity operator $(-1)^N$ cancels the sign in $q^N$ to yield the
unnormalized Boltzmann operator $e^{u N}$. -/
theorem fermionParityOp_comp_fugacityOp_neg_exp (E : ℕ) (u : ℝ) :
    fermionParityOp E ∘ₗ fermionFugacityOp E (-(Real.exp u : ℂ)) = fermionBoltzmannOp E u := by
  rw [fermionParityOp_def, fermionFugacityOp_def, fermionBoltzmannOp_def, fermionDiagonalOp_comp]
  congr 1
  ext j
  rw [← mul_pow, mul_neg, neg_one_mul, neg_neg, mul_comm u (j : ℝ), Real.exp_nat_mul]
  push_cast
  rfl

/-- Evaluating $U_E$ at $q = -e^u$ cancels the supertrace parity factor and converts the
supertrace into an ungraded Fock-space trace:
$$U_E(-e^u) = \mathrm{Tr}_{\mathcal{F}_E}\!\left(P_\xi(N / E) e^{u N}\right).$$ -/
theorem rvNumeratorPoly_eval_neg_exp_eq_trace (E : ℕ) (u : ℝ) :
    (((rvNumeratorPoly E).eval (-Real.exp u) : ℝ) : ℂ) =
      LinearMap.trace ℂ (FermionFock E) (fermionProfileOp E ∘ₗ fermionBoltzmannOp E u) := by
  rw [rvNumeratorPoly_eval_eq_supertrace, Complex.ofReal_neg, fermionSupertrace_apply]
  have hcomm :
      fermionParityOp E ∘ₗ (fermionProfileOp E ∘ₗ fermionFugacityOp E (-(Real.exp u : ℂ))) =
        fermionProfileOp E ∘ₗ (fermionParityOp E ∘ₗ fermionFugacityOp E (-(Real.exp u : ℂ))) := by
    rw [← LinearMap.comp_assoc, fermionParityOp_def, fermionProfileOp_def, fermionDiagonalOp_comm,
      LinearMap.comp_assoc]
  rw [hcomm, fermionParityOp_comp_fugacityOp_neg_exp]

/-- The grand-canonical partition function on $\mathcal{F}_E$ is
$$\mathrm{Tr}_{\mathcal{F}_E}(e^{u N}) = (1 + e^u)^E.$$ -/
theorem trace_fermionBoltzmannOp (E : ℕ) (u : ℝ) :
    LinearMap.trace ℂ (FermionFock E) (fermionBoltzmannOp E u) =
      (((1 + Real.exp u) ^ E : ℝ) : ℂ) := by
  rw [fermionBoltzmannOp_def, trace_fermionDiagonalOp]
  have hpow : (((1 + Real.exp u) ^ E : ℝ) : ℂ) = ((Real.exp u : ℂ) + 1) ^ E := by
    push_cast
    ring
  rw [hpow, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm u (j : ℝ), Real.exp_nat_mul]
  push_cast
  ring

/-- The grand-canonical partition function $\mathrm{Tr}_{\mathcal{F}_E}(e^{u N})$ is nonzero for
every $u \in \mathbb{R}$. -/
theorem trace_fermionBoltzmannOp_ne_zero (E : ℕ) (u : ℝ) :
    LinearMap.trace ℂ (FermionFock E) (fermionBoltzmannOp E u) ≠ 0 := by
  rw [trace_fermionBoltzmannOp, Complex.ofReal_ne_zero]
  positivity

/-- The grand-canonical Gibbs density state $\varrho_{E, u} = e^{u N} / (1 + e^u)^E$ has unit
trace on $\mathcal{F}_E$. -/
@[simp]
theorem trace_fermionGibbsState (E : ℕ) (u : ℝ) :
    LinearMap.trace ℂ (FermionFock E) (fermionGibbsState E u) = 1 := by
  have hne : (((1 + Real.exp u) ^ E : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [fermionGibbsState_def, map_smul, trace_fermionBoltzmannOp, smul_eq_mul, inv_mul_cancel₀ hne]

/-- Algebraic link $U_E(-e^u) / (1 + e^u)^E = B_E P_\xi(e^u / (1 + e^u))$ between the numerator at
negative fugacity and the Bernstein polynomial at the Fermi--Dirac occupation probability. -/
theorem rvNumeratorPoly_eval_neg_exp_div_eq_bernstein (E : ℕ) (u : ℝ) :
    (rvNumeratorPoly E).eval (-Real.exp u) / (1 + Real.exp u) ^ E =
      (bernsteinProfilePoly E).eval (Real.exp u / (1 + Real.exp u)) := by
  rw [rvNumeratorPoly_def, bernsteinProfilePoly_def, ← Polynomial.coe_evalRingHom,
    ← Polynomial.coe_evalRingHom, map_sum, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Polynomial.coe_evalRingHom]
  have hjE : j ≤ E := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : 1 + Real.exp u ≠ 0 := by positivity
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, bernsteinPolynomial_real_eval, rvNumeratorCoeff_apply]
  have hsign : (-1 : ℝ) ^ j * (-Real.exp u) ^ j = Real.exp u ^ j := by
    rw [← mul_pow, mul_neg, neg_one_mul, neg_neg]
  have hsub : 1 - Real.exp u / (1 + Real.exp u) = 1 / (1 + Real.exp u) := by
    field_simp
    ring
  rw [hsub, div_pow, div_pow, one_pow]
  have hden : (1 + Real.exp u) ^ j * (1 + Real.exp u) ^ (E - j) = (1 + Real.exp u) ^ E := by
    rw [← pow_add, Nat.add_sub_of_le hjE]
  calc (-1 : ℝ) ^ j * (E.choose j : ℝ) * thetaLogisticProfile ((j : ℝ) / (E : ℝ)) *
        (-Real.exp u) ^ j / (1 + Real.exp u) ^ E
      = thetaLogisticProfile ((j : ℝ) / (E : ℝ)) * (E.choose j : ℝ) * Real.exp u ^ j /
          ((1 + Real.exp u) ^ j * (1 + Real.exp u) ^ (E - j)) := by
        rw [hden, ← hsign]
        ring
    _ = thetaLogisticProfile ((j : ℝ) / (E : ℝ)) *
          ((E.choose j : ℝ) * (Real.exp u ^ j / (1 + Real.exp u) ^ j) *
            (1 / (1 + Real.exp u) ^ (E - j))) := by
        ring

/-- Normalized Gibbs-trace representation of $B_E P_\xi(e^u / (1 + e^u))$. -/
theorem bernsteinProfilePoly_eval_eq_gibbs_trace (E : ℕ) (u : ℝ) :
    (((bernsteinProfilePoly E).eval (Real.exp u / (1 + Real.exp u)) : ℝ) : ℂ) =
      LinearMap.trace ℂ (FermionFock E) (fermionProfileOp E ∘ₗ fermionBoltzmannOp E u) /
        LinearMap.trace ℂ (FermionFock E) (fermionBoltzmannOp E u) := by
  rw [← rvNumeratorPoly_eval_neg_exp_div_eq_bernstein, Complex.ofReal_div,
    rvNumeratorPoly_eval_neg_exp_eq_trace, trace_fermionBoltzmannOp]

/-- Normalized Gibbs-trace representation of $B_E P_\xi(\sigma(u))$ at `Real.sigmoid u`. -/
theorem bernsteinProfilePoly_eval_sigmoid_eq_gibbs_trace (E : ℕ) (u : ℝ) :
    (((bernsteinProfilePoly E).eval (Real.sigmoid u) : ℝ) : ℂ) =
      LinearMap.trace ℂ (FermionFock E) (fermionProfileOp E ∘ₗ fermionBoltzmannOp E u) /
        LinearMap.trace ℂ (FermionFock E) (fermionBoltzmannOp E u) := by
  rw [sigmoid_eq_exp_div, bernsteinProfilePoly_eval_eq_gibbs_trace]

/-- Thermal expectation representation $B_E P_\xi(\sigma(u)) = \mathrm{Tr}(\varrho_{E, u}
P_\xi(N / E))$ in terms of the grand-canonical Gibbs state $\varrho_{E, u}$. -/
theorem bernsteinProfilePoly_eval_sigmoid_eq_trace_gibbsState (E : ℕ) (u : ℝ) :
    (((bernsteinProfilePoly E).eval (Real.sigmoid u) : ℝ) : ℂ) =
      LinearMap.trace ℂ (FermionFock E) (fermionGibbsState E u ∘ₗ fermionProfileOp E) := by
  rw [bernsteinProfilePoly_eval_sigmoid_eq_gibbs_trace E u, fermionGibbsState_def,
    LinearMap.smul_comp, map_smul, smul_eq_mul, trace_fermionBoltzmannOp,
    inv_mul_eq_div, fermionBoltzmannOp_def, fermionProfileOp_def, fermionDiagonalOp_comm]

/-- Probabilistic Bernstein expectation identity under `ProbabilityTheory.binomial`:
$$B_E P_\xi(x) = \mathbb{E}_x\!\left[P_\xi(N / E)\right], \qquad N \sim \mathrm{Binomial}(E, x).$$
-/
theorem bernsteinProfilePoly_eval_eq_binomial_expectation (E : ℕ) (x : unitInterval) :
    (bernsteinProfilePoly E).eval (x : ℝ) =
      ∫ j : ℕ, thetaLogisticProfile ((j : ℝ) / (E : ℝ)) ∂(ProbabilityTheory.binomial E x) := by
  rw [ProbabilityTheory.integral_binomial, ← Nat.range_succ_eq_Iic, bernsteinProfilePoly_def,
    ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    bernsteinPolynomial_real_eval, smul_eq_mul]
  ring

/-- Complete fermionic Fock-space realization of $U_E(q)$ and $B_E P_\xi(x)$: the supertrace
identity for $U_E(q)$ together with both the grand-canonical Gibbs trace and binomial expectation
representations of $B_E P_\xi(e^u / (1 + e^u))$. -/
theorem fermionic_realization (E : ℕ) :
    (∀ q : ℂ, Polynomial.aeval q (rvNumeratorPoly E) =
      fermionSupertrace E (fermionProfileOp E ∘ₗ fermionFugacityOp E q)) ∧
    (∀ u : ℝ,
      (((bernsteinProfilePoly E).eval (Real.exp u / (1 + Real.exp u)) : ℝ) : ℂ) =
        LinearMap.trace ℂ (FermionFock E) (fermionProfileOp E ∘ₗ fermionBoltzmannOp E u) /
          LinearMap.trace ℂ (FermionFock E) (fermionBoltzmannOp E u) ∧
      (bernsteinProfilePoly E).eval (Real.exp u / (1 + Real.exp u)) =
        ∫ j : ℕ, thetaLogisticProfile ((j : ℝ) / (E : ℝ))
          ∂(ProbabilityTheory.binomial E (unitInterval.sigmoid u))) := by
  refine ⟨rvNumeratorPoly_aeval_eq_supertrace E, fun u ↦ ⟨?_, ?_⟩⟩
  · exact bernsteinProfilePoly_eval_eq_gibbs_trace E u
  · have hx : ((unitInterval.sigmoid u : unitInterval) : ℝ) = Real.exp u / (1 + Real.exp u) :=
      sigmoid_eq_exp_div u
    rw [← hx, bernsteinProfilePoly_eval_eq_binomial_expectation]

/-! ### 3. One-mode tensor-product factorization and binomial occupation moments -/

/-- Action of the one-mode state $\varrho_x$ on the unoccupied basis state $\lvert 0\rangle$. -/
theorem oneModeGibbsOp_basis_zero (x : ℝ) :
    oneModeGibbsOp x (Pi.basisFun ℂ (Fin 2) 0) =
      ((1 - x : ℝ) : ℂ) • Pi.basisFun ℂ (Fin 2) 0 := by
  rw [oneModeGibbsOp_def, Module.Basis.constr_basis]
  simp

/-- Action of the one-mode state $\varrho_x$ on the occupied basis state $\lvert 1\rangle$. -/
theorem oneModeGibbsOp_basis_one (x : ℝ) :
    oneModeGibbsOp x (Pi.basisFun ℂ (Fin 2) 1) =
      (x : ℂ) • Pi.basisFun ℂ (Fin 2) 1 := by
  rw [oneModeGibbsOp_def, Module.Basis.constr_basis]
  simp

@[simp]
private theorem oneModeGibbsOp_single_zero (x : ℝ) :
    oneModeGibbsOp x (Pi.single 0 (1 : ℂ)) = ((1 - x : ℝ) : ℂ) • Pi.single 0 1 := by
  simpa using oneModeGibbsOp_basis_zero x

@[simp]
private theorem oneModeGibbsOp_single_one (x : ℝ) :
    oneModeGibbsOp x (Pi.single 1 (1 : ℂ)) = (x : ℂ) • Pi.single 1 1 := by
  simpa using oneModeGibbsOp_basis_one x

/-- Coordinate action of $\varrho_x = (1 - x)\lvert 0\rangle\langle 0\rvert +
x\lvert 1\rangle\langle 1\rvert$ on component $0$. -/
@[simp]
theorem oneModeGibbsOp_apply_zero (x : ℝ) (v : Fin 2 → ℂ) :
    oneModeGibbsOp x v 0 = ((1 - x : ℝ) : ℂ) * v 0 := by
  have hv : v = v 0 • Pi.single 0 (1 : ℂ) + v 1 • Pi.single 1 (1 : ℂ) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp [mul_comm]

/-- Coordinate action of $\varrho_x = (1 - x)\lvert 0\rangle\langle 0\rvert +
x\lvert 1\rangle\langle 1\rvert$ on component $1$. -/
@[simp]
theorem oneModeGibbsOp_apply_one (x : ℝ) (v : Fin 2 → ℂ) :
    oneModeGibbsOp x v 1 = (x : ℂ) * v 1 := by
  have hv : v = v 0 • Pi.single 0 (1 : ℂ) + v 1 • Pi.single 1 (1 : ℂ) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp [mul_comm]

/-- The one-mode density operator $\varrho_x$ has unit trace for all $x \in \mathbb{R}$. -/
@[simp]
theorem trace_oneModeGibbsOp (x : ℝ) :
    LinearMap.trace ℂ (Fin 2 → ℂ) (oneModeGibbsOp x) = 1 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)) (oneModeGibbsOp x),
    Matrix.trace, Fin.sum_univ_two]
  simp

/-- Eigenvalue action of the tensor-power state $\varrho_x^{\otimes E}$ on the tensor-product
image of the occupation basis vector $e_S$:
$$\varrho_x^{\otimes E}(\lvert 1_{i \in S}\rangle^{\otimes})
  = x^{|S|}(1 - x)^{E - |S|} \lvert 1_{i \in S}\rangle^{\otimes}.$$ -/
theorem fermionTensorGibbsOp_apply_basis (E : ℕ) (x : ℝ) (S : Finset (Fin E)) :
    fermionTensorGibbsOp E x (fermionTensorEquiv E (fermionFockBasis E S)) =
      ((x : ℂ) ^ S.card * ((1 - x : ℝ) : ℂ) ^ (E - S.card)) •
        fermionTensorEquiv E (fermionFockBasis E S) := by
  classical
  have heq : fermionTensorEquiv E (fermionFockBasis E S) =
      ⨂ₜ[ℂ] i : Fin E, Pi.basisFun ℂ (Fin 2) (occupationConfigEquiv E S i) := by
    rw [fermionTensorEquiv_def, Module.Basis.equiv_apply, Basis.piTensorProduct_apply]
  rw [heq, fermionTensorGibbsOp_def, PiTensorProduct.map_tprod]
  have hmode : ∀ i : Fin E,
      oneModeGibbsOp x (Pi.basisFun ℂ (Fin 2) (occupationConfigEquiv E S i)) =
        (if i ∈ S then (x : ℂ) else ((1 - x : ℝ) : ℂ)) •
          Pi.basisFun ℂ (Fin 2) (occupationConfigEquiv E S i) := by
    intro i
    by_cases hi : i ∈ S <;> simp [hi]
  simp_rw [hmode]
  rw [MultilinearMap.map_smul_univ]
  congr 1
  simp only [RingHom.id_apply]
  rw [Finset.prod_ite]
  have h1 : (Finset.univ.filter fun i : Fin E ↦ i ∈ S) = S := by
    ext i
    simp
  have h2 : (Finset.univ.filter fun i : Fin E ↦ i ∉ S) = Sᶜ := by
    ext i
    simp
  rw [h1, h2, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin]

/-- Under the canonical occupation-basis isomorphism $\mathcal{F}_E \simeq_\mathbb{C}
(\mathbb{C}^2)^{\otimes E}$, the grand-canonical Gibbs state factorizes into the $E$-fold tensor
power of the one-mode state $\varrho_x$ with $x = e^u / (1 + e^u)$:
$$\frac{e^{u N}}{(1 + e^u)^E} = \varrho_x^{\otimes E}.$$ -/
theorem fermionTensorEquiv_conj_gibbsState (E : ℕ) (u : ℝ) :
    (fermionTensorEquiv E).conj (fermionGibbsState E u) =
      fermionTensorGibbsOp E (Real.exp u / (1 + Real.exp u)) := by
  let b₂ := fun _ : Fin E ↦ Pi.basisFun ℂ (Fin 2)
  refine (Basis.piTensorProduct b₂).ext fun cfg ↦ ?_
  let S : Finset (Fin E) := (occupationConfigEquiv E).symm cfg
  have hB : Basis.piTensorProduct b₂ cfg = fermionTensorEquiv E (fermionFockBasis E S) := by
    rw [fermionTensorEquiv_def, Module.Basis.equiv_apply, Equiv.apply_symm_apply]
  rw [hB]
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rw [fermionGibbsState_def, fermionBoltzmannOp_def, LinearMap.smul_apply,
    fermionDiagonalOp_basis, map_smul, map_smul, smul_smul, fermionTensorGibbsOp_apply_basis]
  congr 1
  have hS : S.card ≤ E := by simpa using Finset.card_le_univ S
  have h1 : (1 : ℝ) + Real.exp u ≠ 0 := by positivity
  have hsub : (1 : ℝ) - Real.exp u / (1 + Real.exp u) = 1 / (1 + Real.exp u) := by
    field_simp
    ring
  rw [hsub, mul_comm u (S.card : ℝ), Real.exp_nat_mul]
  push_cast
  rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add,
    Nat.add_sub_of_le hS, div_eq_inv_mul]

/-- Tensor-product factorization of `fermionGibbsState E u` written in terms of `Real.sigmoid u`.
-/
theorem fermionTensorEquiv_conj_gibbsState_sigmoid (E : ℕ) (u : ℝ) :
    (fermionTensorEquiv E).conj (fermionGibbsState E u) =
      fermionTensorGibbsOp E (Real.sigmoid u) := by
  rw [sigmoid_eq_exp_div, fermionTensorEquiv_conj_gibbsState]

/-- For any real-valued number observable $g(N)$ on $\mathcal{F}_E$, its thermal expectation in
the grand-canonical Gibbs state $\varrho_{E, u}$ coincides with the expectation of $g$ under
`ProbabilityTheory.binomial E (unitInterval.sigmoid u)`. -/
theorem trace_gibbsState_comp_diagonalOp (E : ℕ) (u : ℝ) (g : ℕ → ℝ) :
    LinearMap.trace ℂ (FermionFock E)
        (fermionGibbsState E u ∘ₗ fermionDiagonalOp E (fun j ↦ (g j : ℂ))) =
      ((∫ j : ℕ, g j ∂(ProbabilityTheory.binomial E (unitInterval.sigmoid u)) : ℝ) : ℂ) := by
  rw [fermionGibbsState_def, fermionBoltzmannOp_def, LinearMap.smul_comp, fermionDiagonalOp_comp,
    map_smul, trace_fermionDiagonalOp, smul_eq_mul, ProbabilityTheory.integral_binomial,
    ← Nat.range_succ_eq_Iic, Complex.ofReal_sum, Finset.mul_sum]
  have hx : ((unitInterval.sigmoid u : unitInterval) : ℝ) = Real.exp u / (1 + Real.exp u) :=
    sigmoid_eq_exp_div u
  have h1 : (1 : ℝ) + Real.exp u ≠ 0 := by positivity
  have hsub : (1 : ℝ) - Real.exp u / (1 + Real.exp u) = 1 / (1 + Real.exp u) := by
    field_simp
    ring
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjE : j ≤ E := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [smul_eq_mul, hx, hsub, mul_comm u (j : ℝ), Real.exp_nat_mul]
  push_cast
  rw [div_pow, div_pow, one_pow, mul_assoc (E.choose j : ℂ), div_mul_div_comm, mul_one,
    ← pow_add, Nat.add_sub_of_le hjE]
  ring

private theorem hasLaw_natCast_binomial (E : ℕ) (x : unitInterval) :
    ProbabilityTheory.HasLaw (Nat.cast : ℕ → ℝ)
      ((ProbabilityTheory.binomial E x).map (Nat.cast : ℕ → ℝ))
      (ProbabilityTheory.binomial E x) :=
  ⟨Measurable.aemeasurable .of_discrete, rfl⟩

/-- Mean occupation density under `ProbabilityTheory.binomial E x`:
$$\mathbb{E}_x(N / E) = x.$$ -/
theorem binomial_expectation_div (E : ℕ) (hE : 0 < E) (x : unitInterval) :
    ∫ j : ℕ, (j : ℝ) / (E : ℝ) ∂(ProbabilityTheory.binomial E x) = (x : ℝ) := by
  have hE0 : (E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.ne'
  have hmean : ∫ j : ℕ, (j : ℝ) ∂(ProbabilityTheory.binomial E x) = (x : ℝ) * (E : ℝ) :=
    ProbabilityTheory.integral_of_hasLaw_binomial (hasLaw_natCast_binomial E x)
  rw [MeasureTheory.integral_div, hmean, mul_div_cancel_right₀ _ hE0]

/-- Variance of the occupation density $N / E$ under `ProbabilityTheory.binomial E x`:
$$\mathrm{Var}_x(N / E) = \frac{x(1 - x)}{E}.$$ -/
theorem binomial_variance_div (E : ℕ) (hE : 0 < E) (x : unitInterval) :
    ProbabilityTheory.variance (fun j : ℕ ↦ (j : ℝ) / (E : ℝ))
      (ProbabilityTheory.binomial E x) = (x : ℝ) * (1 - (x : ℝ)) / (E : ℝ) := by
  have hE0 : (E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.ne'
  have hvar : ProbabilityTheory.variance (Nat.cast : ℕ → ℝ) (ProbabilityTheory.binomial E x) =
      (x : ℝ) * (1 - (x : ℝ)) * (E : ℝ) :=
    TauCeti.Probability.variance_of_hasLaw_binomial (hasLaw_natCast_binomial E x)
  have hdiv : (fun j : ℕ ↦ (j : ℝ) / (E : ℝ)) = fun j : ℕ ↦ (j : ℝ) * (E : ℝ)⁻¹ := by
    ext j
    exact div_eq_mul_inv (j : ℝ) (E : ℝ)
  rw [hdiv, ProbabilityTheory.variance_mul_const, hvar]
  field_simp

/-! ### 4. Particle--hole involution $C_E$ and Fock-space derivation of reciprocity -/

private theorem thetaLogKernel_neg_aux (v : ℝ) :
    thetaLogKernel (-v) = thetaLogKernel v := by
  rw [thetaLogKernel_apply, thetaLogKernel_apply, exp_half_mul_riemannXiKernel_exp_neg]

private theorem sechKernel_neg_aux (v : ℝ) :
    sechKernel (-v) = sechKernel v := by
  rw [sechKernel_apply, sechKernel_apply, neg_div, Real.cosh_neg]

private theorem xiConvolvedWeight_neg_aux (u : ℝ) :
    xiConvolvedWeight (-u) = xiConvolvedWeight u := by
  rw [xiConvolvedWeight_apply, xiConvolvedWeight_apply, ← MeasureTheory.integral_neg_eq_self]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [thetaLogKernel_neg_aux, show -u - -v = -(u - v) by ring, sechKernel_neg_aux]

private theorem thetaLogisticProfileOpen_one_sub_aux (y : ℝ) :
    thetaLogisticProfileOpen (1 - y) = thetaLogisticProfileOpen y := by
  have hlog : Real.log ((1 - y) / y) = -Real.log (y / (1 - y)) := by
    rw [← inv_div, Real.log_inv]
  rw [thetaLogisticProfileOpen_apply, thetaLogisticProfileOpen_apply, logitCoord_apply,
    logitCoord_apply, sub_sub_cancel, hlog, xiConvolvedWeight_neg_aux, mul_comm (1 - y) y]

private theorem thetaLogisticProfile_one_sub_aux (x : ℝ) :
    thetaLogisticProfile (1 - x) = thetaLogisticProfile x := by
  rw [thetaLogisticProfile_apply, thetaLogisticProfile_apply]
  let e : ℝ ≃ₜ ℝ := Homeomorph.subLeft (1 : ℝ)
  have heIoo : e '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext y
    simp only [e, Homeomorph.subLeft_apply, Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · intro ⟨hy0, hy1⟩
      exact ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩
  have hnhds : Filter.map e (𝓝[Ioo (0 : ℝ) 1] x) = 𝓝[Ioo (0 : ℝ) 1] (1 - x) := by
    simpa [e, heIoo] using e.isInducing.map_nhdsWithin_eq (Ioo (0 : ℝ) 1) x
  have hcomp : thetaLogisticProfileOpen ∘ e = thetaLogisticProfileOpen := by
    ext y
    exact thetaLogisticProfileOpen_one_sub_aux y
  change lim (Filter.map thetaLogisticProfileOpen (𝓝[Ioo (0 : ℝ) 1] (1 - x))) =
    lim (Filter.map thetaLogisticProfileOpen (𝓝[Ioo (0 : ℝ) 1] x))
  rw [← hnhds, Filter.map_map, hcomp]

/-- The particle--hole operator $C_E$ is an involution on $\mathcal{F}_E$. -/
@[simp]
theorem particleHoleInvolution_apply_apply (E : ℕ) (v : FermionFock E) :
    particleHoleInvolution E (particleHoleInvolution E v) = v := by
  have h : (particleHoleInvolution E).toLinearMap ∘ₗ (particleHoleInvolution E).toLinearMap =
      LinearMap.id := by
    refine (fermionFockBasis E).ext fun S ↦ ?_
    simp
  exact DFunLike.congr_fun h v

/-- The inverse of `particleHoleInvolution E` is `particleHoleInvolution E` itself. -/
@[simp]
theorem particleHoleInvolution_symm (E : ℕ) :
    (particleHoleInvolution E).symm = particleHoleInvolution E := by
  ext v
  exact (particleHoleInvolution E).injective (by simp)

/-- Conjugating any diagonal number-operator functional $f(N)$ by the particle--hole involution
$C_E$ yields $f(E - N)$. -/
theorem particleHoleInvolution_conj_diagonalOp (E : ℕ) (f : ℕ → ℂ) :
    (particleHoleInvolution E).conj (fermionDiagonalOp E f) =
      fermionDiagonalOp E (fun j ↦ f (E - j)) := by
  refine (fermionFockBasis E).ext fun S ↦ ?_
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    particleHoleInvolution_symm, particleHoleInvolution_basis, fermionDiagonalOp_basis,
    map_smul, compl_compl, Finset.card_compl, Fintype.card_fin]

/-- Particle--hole conjugation of the fermion-number operator:
$$C_E N C_E^{-1} = E - N.$$ -/
theorem particleHoleInvolution_conj_numberOp (E : ℕ) :
    (particleHoleInvolution E).conj (fermionNumberOp E) =
      (E : ℂ) • LinearMap.id - fermionNumberOp E := by
  rw [fermionNumberOp_def, particleHoleInvolution_conj_diagonalOp]
  refine (fermionFockBasis E).ext fun S ↦ ?_
  have hS : S.card ≤ E := by simpa using Finset.card_le_univ S
  simp [Nat.cast_sub hS, sub_smul]

/-- Particle--hole invariance of the profile observable $P_\xi(N / E)$:
$$C_E P_\xi(N / E) C_E^{-1} = P_\xi(N / E).$$ -/
theorem particleHoleInvolution_conj_profileOp (E : ℕ) :
    (particleHoleInvolution E).conj (fermionProfileOp E) = fermionProfileOp E := by
  rw [fermionProfileOp_def, particleHoleInvolution_conj_diagonalOp]
  refine (fermionFockBasis E).ext fun S ↦ ?_
  rcases Nat.eq_zero_or_pos E with rfl | hE
  · simp
  · have hS : S.card ≤ E := by simpa using Finset.card_le_univ S
    have hE0 : (E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.ne'
    have hdiv : ((E - S.card : ℕ) : ℝ) / (E : ℝ) = 1 - (S.card : ℝ) / (E : ℝ) := by
      rw [Nat.cast_sub hS, sub_div, div_self hE0]
    simp [hdiv, thetaLogisticProfile_one_sub_aux]

/-- For even $E$, the particle--hole involution $C_E$ commutes with fermion parity $(-1)^N$. -/
theorem particleHoleInvolution_conj_parityOp (E : ℕ) (hEven : Even E) :
    (particleHoleInvolution E).conj (fermionParityOp E) = fermionParityOp E := by
  rw [fermionParityOp_def, particleHoleInvolution_conj_diagonalOp]
  refine (fermionFockBasis E).ext fun S ↦ ?_
  have hS : S.card ≤ E := by simpa using Finset.card_le_univ S
  have hpow : (-1 : ℂ) ^ (E - S.card) = (-1 : ℂ) ^ S.card := by
    have hprod : (-1 : ℂ) ^ (E - S.card) * (-1 : ℂ) ^ S.card = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hS]
      exact hEven.neg_one_pow
    have hsq : (-1 : ℂ) ^ S.card * (-1 : ℂ) ^ S.card = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    exact mul_right_cancel₀ (pow_ne_zero S.card (by norm_num)) (hprod.trans hsq.symm)
  simp [hpow]

/-- Particle--hole conjugation of the fugacity operator $q^N$ ($q \ne 0$):
$$C_E q^N C_E^{-1} = q^E (q^{-1})^N.$$ -/
theorem particleHoleInvolution_conj_fugacityOp (E : ℕ) {q : ℂ} (hq : q ≠ 0) :
    (particleHoleInvolution E).conj (fermionFugacityOp E q) =
      (q ^ E) • fermionFugacityOp E q⁻¹ := by
  rw [fermionFugacityOp_def, fermionFugacityOp_def, particleHoleInvolution_conj_diagonalOp]
  refine (fermionFockBasis E).ext fun S ↦ ?_
  have hS : S.card ≤ E := by simpa using Finset.card_le_univ S
  have hqpow : q ^ (E - S.card) = q ^ E * (q⁻¹) ^ S.card := by
    calc q ^ (E - S.card)
        = q ^ (E - S.card) * (q * q⁻¹) ^ S.card := by rw [mul_inv_cancel₀ hq, one_pow, mul_one]
      _ = q ^ (E - S.card) * q ^ S.card * (q⁻¹) ^ S.card := by rw [mul_pow, mul_assoc]
      _ = q ^ E * (q⁻¹) ^ S.card := by rw [← pow_add, Nat.sub_add_cancel hS]
  simp [hqpow, mul_smul]

/-- For even $E$, the fermionic supertrace on $\mathcal{F}_E$ is invariant under conjugation by
the particle--hole involution $C_E$. -/
theorem fermionSupertrace_conj_particleHoleInvolution (E : ℕ) (hEven : Even E)
    (A : FermionFock E →ₗ[ℂ] FermionFock E) :
    fermionSupertrace E ((particleHoleInvolution E).conj A) = fermionSupertrace E A := by
  rw [fermionSupertrace_apply, ← particleHoleInvolution_conj_parityOp E hEven,
    ← LinearEquiv.conj_comp, LinearMap.trace_conj', ← fermionSupertrace_apply]

/-- Direct Fock-space derivation of the reciprocity identity $U_E(q) = q^E U_E(q^{-1})$ for even
$E$ and $q \ne 0$, obtained by conjugating the supertrace formula for $U_E(q)$ by the
particle--hole involution $C_E$. -/
theorem rvNumeratorPoly_reciprocity_via_fock (E : ℕ) (hEven : Even E) {q : ℂ} (hq : q ≠ 0) :
    Polynomial.aeval q (rvNumeratorPoly E) =
      q ^ E * Polynomial.aeval q⁻¹ (rvNumeratorPoly E) := by
  calc Polynomial.aeval q (rvNumeratorPoly E)
      = fermionSupertrace E (fermionProfileOp E ∘ₗ fermionFugacityOp E q) :=
        rvNumeratorPoly_aeval_eq_supertrace E q
    _ = fermionSupertrace E
          ((particleHoleInvolution E).conj (fermionProfileOp E ∘ₗ fermionFugacityOp E q)) :=
        (fermionSupertrace_conj_particleHoleInvolution E hEven _).symm
    _ = fermionSupertrace E
          ((particleHoleInvolution E).conj (fermionProfileOp E) ∘ₗ
            (particleHoleInvolution E).conj (fermionFugacityOp E q)) := by
        rw [LinearEquiv.conj_comp]
    _ = fermionSupertrace E
          (fermionProfileOp E ∘ₗ ((q ^ E) • fermionFugacityOp E q⁻¹)) := by
        rw [particleHoleInvolution_conj_profileOp, particleHoleInvolution_conj_fugacityOp E hq]
    _ = q ^ E * fermionSupertrace E (fermionProfileOp E ∘ₗ fermionFugacityOp E q⁻¹) := by
        rw [LinearMap.comp_smul, map_smul, smul_eq_mul]
    _ = q ^ E * Polynomial.aeval q⁻¹ (rvNumeratorPoly E) := by
        rw [← rvNumeratorPoly_aeval_eq_supertrace]

end Papers.arxiv_2609_25564
