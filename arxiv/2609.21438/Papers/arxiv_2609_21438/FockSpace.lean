module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Fransson, A. P. Sowa,
   "Entanglement-Inducing Quantum Markov Processes", arXiv:2609.21438 (v1),
   https://arxiv.org/abs/2609.21438. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.PNat.Prime
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Squarefree

/-!
# Number-Theoretic Bosonic Fock Space and Canonical Bosonic Operators

This module formalizes the number-theoretic bosonic Fock space
$\mathbb{H}^\odot = \ell^2(\mathbb{N}^+)$, the arithmetic functions $\Omega, \omega, Q$,
fixed particle-number subspaces $\mathbb{H}_{\mathrm{SP}}^{\odot k}$, and the canonical bosonic
ladder operators $\hat{a}_p, \hat{a}_p^\dagger$, number operators $\hat{N}_p, \hat{N}$, and
diagonal Bose--Hubbard Hamiltonian $\mathcal{H}_o$.

## Main declarations

- `FockSpace`, `ket`, `orthonormal_ket`, `ketHilbertBasis`, `hasSum_ket_repr`: Hilbert space
  $\ell^2(\mathbb{N}^+)$ and its canonical Fock basis.
- `omegaTotal`, `omegaDistinct`, `factorSqSum`: arithmetic functions $\Omega$, $\omega$, and $Q$
  on $\mathbb{N}^+$ with comparison and squarefreeness characterizations.
- `particleSubspace`, `singleParticleSubspace`, `isClosed_particleSubspace`,
  `particleSubspace_orthogonal`, `iSup_particleSubspace_orthogonal_eq_bot`: closed orthogonal
  particle-number decomposition.
- `FinsuppState`, `finsuppToFock`, `bosonAnnih`, `bosonCreate`, `bosonAnnih_comm`,
  `bosonCommutator_eq_ite`, `siteNumberOp`, `totalNumberOp`, `boseHubbardDiagCoeff`,
  `boseHubbardDiagOp`, `boseHubbardOnParticle`: canonical bosonic BCCR and diagonal
  Bose--Hubbard Hamiltonian.

## Source correspondence

Formalizes Sections 3.1 and 3.3 of J. Fransson and A. P. Sowa, *Entanglement-Inducing Quantum
Markov Processes*, `arXiv:2609.21438v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21438

open scoped InnerProductSpace BigOperators

private lemma prime_coe_pnat_val (p : Nat.Primes) : ((p : ℕ+) : ℕ) = (p : ℕ) := rfl

private def pnatDiv (d n : ℕ+) (h : (d : ℕ) ∣ (n : ℕ)) : ℕ+ :=
  ⟨(n : ℕ) / (d : ℕ), Nat.div_pos (Nat.le_of_dvd n.pos h) d.pos⟩

private lemma pnatDiv_mul (d n : ℕ+) (h : (d : ℕ) ∣ (n : ℕ)) : pnatDiv d n h * d = n :=
  PNat.eq (Nat.div_mul_cancel h)

private lemma pnatDiv_mul_self (m n : ℕ+) :
    pnatDiv n (m * n) (dvd_mul_left (n : ℕ) (m : ℕ)) = m :=
  PNat.eq (Nat.mul_div_cancel (m : ℕ) n.pos)

private lemma tsum_eq_zero_of_eq {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {f : α → β} (h : ∀ a, f a = 0) : ∑' a, f a = 0 := by simp [h]

/-! ### Section 1: Arithmetic Fock Space and Arithmetic Functions -/

/-- The arithmetic bosonic Fock space $\mathbb{H}^\odot = \ell^2(\mathbb{N}^+)$. -/
noncomputable abbrev FockSpace := lp (fun _ : ℕ+ ↦ ℂ) 2

/-- Standard Fock basis ket $|n\rangle = \delta_n \in \ell^2(\mathbb{N}^+)$. -/
noncomputable def ket (n : ℕ+) : FockSpace := lp.single 2 n 1

theorem ket_def (n : ℕ+) : ket n = lp.single 2 n 1 := by rfl

@[simp]
theorem ket_apply (n m : ℕ+) : ket n m = if m = n then 1 else 0 := by
  simp [ket, lp.single_apply, Pi.single_apply]

@[simp]
theorem norm_ket (n : ℕ+) : ‖ket n‖ = 1 := by simp [ket, lp.norm_single]

@[simp]
theorem inner_ket_left (n : ℕ+) (ψ : FockSpace) : ⟪ket n, ψ⟫_ℂ = ψ n := by
  simp [ket, lp.inner_single_left]

@[simp]
theorem inner_ket_right (ψ : FockSpace) (n : ℕ+) : ⟪ψ, ket n⟫_ℂ = star (ψ n) := by
  simp [ket, lp.inner_single_right]

/-- Inner product of standard Fock basis vectors. -/
theorem inner_ket (n m : ℕ+) : ⟪ket n, ket m⟫_ℂ = if n = m then 1 else 0 := by simp [eq_comm]

/-- The standard Fock basis vectors $\{|n\rangle : n \in \mathbb{N}^+\}$ are orthonormal. -/
theorem orthonormal_ket : Orthonormal ℂ ket := orthonormal_iff_ite.mpr inner_ket

/-- The canonical Hilbert basis of `FockSpace` indexed by `ℕ+`. -/
noncomputable def ketHilbertBasis : HilbertBasis ℕ+ ℂ FockSpace :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ FockSpace)

@[simp]
theorem ketHilbertBasis_apply (n : ℕ+) : ketHilbertBasis n = ket n := by
  rw [← ketHilbertBasis.repr_symm_single n]; rfl

/-- Every vector in `FockSpace` admits the unconditionally convergent expansion
$\psi = \sum_{n \in \mathbb{N}^+} \psi_n |n\rangle$. -/
theorem hasSum_ket_repr (ψ : FockSpace) : HasSum (fun n ↦ ψ n • ket n) ψ := by
  have h := ketHilbertBasis.hasSum_repr ψ
  simp only [ketHilbertBasis_apply] at h; exact h

/-- Total number of prime factors counted with multiplicity, $\Omega(n) = \sum_p a_p(n)$. -/
def omegaTotal (n : ℕ+) : ℕ := ArithmeticFunction.cardFactors (n : ℕ)

/-- Number of distinct prime factors, $\omega(n) = |\{p \text{ prime} : p \mid n\}|$. -/
def omegaDistinct (n : ℕ+) : ℕ := ArithmeticFunction.cardDistinctFactors (n : ℕ)

/-- Sum of squared prime-factor multiplicities, $Q(n) = \sum_p a_p(n)^2$. -/
def factorSqSum (n : ℕ+) : ℕ := (n : ℕ).factorization.sum fun _ k ↦ k ^ 2

@[simp]
theorem omegaTotal_one : omegaTotal 1 = 0 := by simp [omegaTotal]

/-- $\Omega$ is completely additive on $\mathbb{N}^+$. -/
theorem omegaTotal_mul (m n : ℕ+) : omegaTotal (m * n) = omegaTotal m + omegaTotal n := by
  simpa [omegaTotal] using ArithmeticFunction.cardFactors_mul m.ne_zero n.ne_zero

/-- $\Omega(p) = 1$ for every prime $p$. -/
theorem omegaTotal_prime (p : Nat.Primes) : omegaTotal (p : ℕ+) = 1 :=
  ArithmeticFunction.cardFactors_apply_prime p.prop

/-- $\Omega(p^k) = k$ for every prime $p$ and exponent $k \in \mathbb{N}$. -/
theorem omegaTotal_prime_pow (p : Nat.Primes) (k : ℕ) : omegaTotal ((p : ℕ+) ^ k) = k := by
  rw [omegaTotal, PNat.pow_coe, prime_coe_pnat_val]
  exact ArithmeticFunction.cardFactors_apply_prime_pow p.prop

theorem omegaTotal_eq_zero_iff (n : ℕ+) : omegaTotal n = 0 ↔ n = 1 := by
  rw [omegaTotal, ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one,
    or_iff_right n.ne_zero]
  exact ⟨fun h ↦ PNat.eq h, fun h ↦ congrArg PNat.val h⟩

theorem omegaTotal_eq_one_iff (n : ℕ+) : omegaTotal n = 1 ↔ (n : ℕ).Prime :=
  ArithmeticFunction.cardFactors_eq_one_iff_prime

theorem omegaTotal_eq_sum_factorization (n : ℕ+) :
    omegaTotal n = ∑ p ∈ (n : ℕ).primeFactors, (n : ℕ).factorization p := by
  rw [omegaTotal, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization]

theorem factorSqSum_eq_sum_primeFactors (n : ℕ+) :
    factorSqSum n = ∑ p ∈ (n : ℕ).primeFactors, (n : ℕ).factorization p ^ 2 := by
  rw [factorSqSum, Finsupp.sum, Nat.support_factorization]

@[simp]
theorem factorSqSum_one : factorSqSum 1 = 0 := by simp [factorSqSum_eq_sum_primeFactors]

/-- $Q(p) = 1$ for every prime $p$. -/
theorem factorSqSum_prime (p : Nat.Primes) : factorSqSum (p : ℕ+) = 1 := by
  rw [factorSqSum_eq_sum_primeFactors, prime_coe_pnat_val, p.prop.primeFactors]
  simp [p.prop.factorization_self]

/-- $Q(p^k) = k^2$ for every prime $p$ and exponent $k \in \mathbb{N}$. -/
theorem factorSqSum_prime_pow (p : Nat.Primes) (k : ℕ) : factorSqSum ((p : ℕ+) ^ k) = k ^ 2 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [factorSqSum_eq_sum_primeFactors, PNat.pow_coe, prime_coe_pnat_val,
      Nat.primeFactors_pow _ (Nat.succ_ne_zero m), p.prop.primeFactors, Finset.sum_singleton,
      Nat.factorization_pow_self p.prop]

/-- For every $n \in \mathbb{N}^+$, $\Omega(n) \le Q(n)$. -/
theorem omegaTotal_le_factorSqSum (n : ℕ+) : omegaTotal n ≤ factorSqSum n := by
  rw [omegaTotal_eq_sum_factorization, factorSqSum_eq_sum_primeFactors]
  exact Finset.sum_le_sum fun p _ ↦ Nat.le_self_pow two_ne_zero _

/-- For every $n \in \mathbb{N}^+$, $Q(n) \le \Omega(n)^2$. -/
theorem factorSqSum_le_sq_omegaTotal (n : ℕ+) : factorSqSum n ≤ (omegaTotal n) ^ 2 := by
  rw [omegaTotal_eq_sum_factorization, factorSqSum_eq_sum_primeFactors]
  classical
  induction (n : ℕ).primeFactors using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    linarith [Nat.zero_le (2 * (n : ℕ).factorization a * ∑ p ∈ s, (n : ℕ).factorization p)]

/-- Equality $Q(n) = \Omega(n)$ holds if and only if $n$ is squarefree. -/
theorem factorSqSum_eq_omegaTotal_iff_squarefree (n : ℕ+) :
    factorSqSum n = omegaTotal n ↔ Squarefree (n : ℕ) := by
  rw [factorSqSum_eq_sum_primeFactors, omegaTotal_eq_sum_factorization,
    Nat.squarefree_iff_factorization_le_one n.ne_zero, eq_comm,
    Finset.sum_eq_sum_iff_of_le fun p _ ↦ Nat.le_self_pow two_ne_zero _]
  constructor
  · intro h p
    by_cases hp : p ∈ (n : ℕ).primeFactors
    · have hsq := h p hp; nlinarith
    · have h0 : (n : ℕ).factorization p = 0 := by
        by_contra hne
        exact hp (Nat.support_factorization (n : ℕ) ▸ Finsupp.mem_support_iff.mpr hne)
      omega
  · intro h p hp
    have h1 := h p
    have hpos : 0 < (n : ℕ).factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization (n : ℕ) ▸ hp))
    have heq : (n : ℕ).factorization p = 1 := by omega
    simp [heq]

theorem omegaDistinct_eq_card_primeFactors (n : ℕ+) :
    omegaDistinct n = (n : ℕ).primeFactors.card :=
  ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors

@[simp]
theorem omegaDistinct_one : omegaDistinct 1 = 0 := by simp [omegaDistinct_eq_card_primeFactors]

/-- For every $n \in \mathbb{N}^+$, $\omega(n) \le \Omega(n)$. -/
theorem omegaDistinct_le_omegaTotal (n : ℕ+) : omegaDistinct n ≤ omegaTotal n := by
  rw [omegaDistinct_eq_card_primeFactors, omegaTotal_eq_sum_factorization, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun p hp ↦
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization (n : ℕ) ▸ hp))

/-- $\omega(p) = 1$ for every prime $p$. -/
theorem omegaDistinct_prime (p : Nat.Primes) : omegaDistinct (p : ℕ+) = 1 :=
  ArithmeticFunction.cardDistinctFactors_apply_prime p.prop

/-- The $k$-particle subspace $\mathbb{H}_{\mathrm{SP}}^{\odot k} \subseteq \mathbb{H}^\odot$,
consisting of states supported on indices $n \in \mathbb{N}^+$ with $\Omega(n) = k$. -/
def particleSubspace (k : ℕ) : Submodule ℂ FockSpace where
  carrier := {ψ : FockSpace | ∀ n : ℕ+, omegaTotal n ≠ k → ψ n = 0}
  zero_mem' _ _ := rfl
  add_mem' hψ hφ n hn := by simp [hψ n hn, hφ n hn]
  smul_mem' c _ hψ n hn := by simp [hψ n hn]

/-- The single-particle subspace $\mathbb{H}_{\mathrm{SP}} = \mathbb{H}_{\mathrm{SP}}^{\odot 1}$. -/
abbrev singleParticleSubspace : Submodule ℂ FockSpace := particleSubspace 1

@[simp]
theorem mem_particleSubspace_iff (k : ℕ) (ψ : FockSpace) :
    ψ ∈ particleSubspace k ↔ ∀ n : ℕ+, omegaTotal n ≠ k → ψ n = 0 := Iff.rfl

/-- A basis ket $|n\rangle$ belongs to $\mathbb{H}_{\mathrm{SP}}^{\odot k}$ iff $\Omega(n) = k$. -/
theorem ket_mem_particleSubspace_iff (n : ℕ+) (k : ℕ) :
    ket n ∈ particleSubspace k ↔ omegaTotal n = k := by
  constructor
  · intro h; by_contra hne; have h0 := h n hne; simp at h0
  · intro h m hm; simp [show m ≠ n from fun heq ↦ hm (heq ▸ h)]

/-- Every $k$-particle subspace $\mathbb{H}_{\mathrm{SP}}^{\odot k}$ is closed in `FockSpace`. -/
theorem isClosed_particleSubspace (k : ℕ) : IsClosed (particleSubspace k : Set FockSpace) := by
  have heq : (particleSubspace k : Set FockSpace) =
      ⋂ n : {n : ℕ+ // omegaTotal n ≠ k},
        (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 n.1) ⁻¹' {(0 : ℂ)} := by
    ext ψ; simp [mem_particleSubspace_iff, lp.evalCLM]
  rw [heq]
  exact isClosed_iInter fun n ↦
    isClosed_singleton.preimage (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 n.1).continuous

/-- Each $k$-particle subspace $\mathbb{H}_{\mathrm{SP}}^{\odot k}$ is a complete Hilbert space. -/
theorem completeSpace_particleSubspace (k : ℕ) : CompleteSpace (particleSubspace k) :=
  (isClosed_particleSubspace k).completeSpace_coe

/-- Distinct particle-number subspaces $\mathbb{H}_{\mathrm{SP}}^{\odot j}$ and
$\mathbb{H}_{\mathrm{SP}}^{\odot k}$ ($j \ne k$) are mutually orthogonal. -/
theorem particleSubspace_orthogonal {j k : ℕ} (hjk : j ≠ k) {ψ φ : FockSpace}
    (hψ : ψ ∈ particleSubspace j) (hφ : φ ∈ particleSubspace k) : ⟪ψ, φ⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  refine tsum_eq_zero_of_eq fun n ↦ ?_
  by_cases h : omegaTotal n = j
  · simp [hφ n (h ▸ hjk)]
  · simp [hψ n h]

/-- The algebraic span of all particle-number subspaces is dense in `FockSpace`, i.e.,
$\left(\bigvee_{k \ge 0} \mathbb{H}_{\mathrm{SP}}^{\odot k}\right)^\perp = \{0\}$. -/
theorem iSup_particleSubspace_orthogonal_eq_bot : (⨆ k : ℕ, particleSubspace k)ᗮ = ⊥ := by
  rw [eq_bot_iff]; intro ψ hψ; rw [Submodule.mem_bot]; ext n
  have hmem : ket n ∈ ⨆ k : ℕ, particleSubspace k :=
    le_iSup particleSubspace (omegaTotal n) ((ket_mem_particleSubspace_iff n _).mpr rfl)
  simpa using (Submodule.mem_orthogonal _ _).mp hψ (ket n) hmem

/-! ### Section 2: Canonical Bosonic Operators and Diagonal Bose--Hubbard Hamiltonian -/

/-- Finitely supported states $\mathbb{N}^+ \to_0 \mathbb{C}$, forming a dense core of
`FockSpace` on which the unbounded canonical bosonic operators act. -/
abbrev FinsuppState := ℕ+ →₀ ℂ

/-- Canonical embedding of finitely supported states into `FockSpace`. -/
noncomputable def finsuppToFock : FinsuppState →ₗ[ℂ] FockSpace :=
  Finsupp.lsum ℂ fun n ↦ (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (ket n)

@[simp]
theorem finsuppToFock_single (n : ℕ+) (c : ℂ) :
    finsuppToFock (Finsupp.single n c) = c • ket n := by simp [finsuppToFock]

@[simp]
theorem finsuppToFock_apply (f : FinsuppState) (m : ℕ+) : finsuppToFock f m = f m := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hf₁ hf₂ => simp [hf₁, hf₂]
  | single n c => simp [Finsupp.single_apply, eq_comm]

theorem finsuppToFock_injective : Function.Injective finsuppToFock := fun _ _ h ↦ by
  ext m; simpa using congrArg (fun ψ : FockSpace ↦ ψ m) h

/-- Canonical bosonic annihilation operator $\hat{a}_p$ at prime site $p$ on `FinsuppState`,
acting via $\hat{a}_p |n\rangle = \sqrt{a_p(n)} |n/p\rangle$ (and $0$ when $p \nmid n$). -/
noncomputable def bosonAnnih (p : Nat.Primes) : FinsuppState →ₗ[ℂ] FinsuppState :=
  Finsupp.lsum ℂ fun n ↦
    if h : (p : ℕ) ∣ (n : ℕ) then
      (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight
        (((Real.sqrt ((n : ℕ).factorization p) : ℝ) : ℂ) •
          Finsupp.single (pnatDiv (p : ℕ+) n h) 1)
    else 0

/-- Canonical bosonic creation operator $\hat{a}_p^\dagger$ at prime site $p$ on `FinsuppState`,
acting via $\hat{a}_p^\dagger |n\rangle = \sqrt{a_p(n) + 1} |np\rangle$. -/
noncomputable def bosonCreate (p : Nat.Primes) : FinsuppState →ₗ[ℂ] FinsuppState :=
  Finsupp.lsum ℂ fun n ↦
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight
      (((Real.sqrt (((n : ℕ).factorization p : ℝ) + 1) : ℝ) : ℂ) •
        Finsupp.single (n * (p : ℕ+)) 1)

private lemma bosonAnnih_single_of_dvd (p : Nat.Primes) (n : ℕ+) (h : (p : ℕ) ∣ (n : ℕ)) :
    bosonAnnih p (Finsupp.single n 1) =
      ((Real.sqrt ((n : ℕ).factorization p) : ℝ) : ℂ) •
        Finsupp.single (pnatDiv (p : ℕ+) n h) 1 := by simp [bosonAnnih, h]

private lemma bosonAnnih_single_of_not_dvd (p : Nat.Primes) (n : ℕ+) (h : ¬ (p : ℕ) ∣ (n : ℕ)) :
    bosonAnnih p (Finsupp.single n 1) = 0 := by simp [bosonAnnih, h]

/-- Action of $\hat{a}_p$ on a basis ket $|n\rangle$. -/
theorem bosonAnnih_single (p : Nat.Primes) (n : ℕ+) :
    bosonAnnih p (Finsupp.single n 1) =
      if h : (p : ℕ) ∣ (n : ℕ) then
        ((Real.sqrt ((n : ℕ).factorization p) : ℝ) : ℂ) •
          Finsupp.single ⟨(n : ℕ) / (p : ℕ), Nat.div_pos (Nat.le_of_dvd n.pos h) p.prop.pos⟩ 1
      else 0 := by
  simp only [bosonAnnih, Finsupp.lsum_single]
  split_ifs <;> simp [pnatDiv, prime_coe_pnat_val]

/-- Action of $\hat{a}_p^\dagger$ on a basis ket $|n\rangle$. -/
theorem bosonCreate_single (p : Nat.Primes) (n : ℕ+) :
    bosonCreate p (Finsupp.single n 1) =
      ((Real.sqrt (((n : ℕ).factorization p : ℝ) + 1) : ℝ) : ℂ) •
        Finsupp.single (n * (p : ℕ+)) 1 := by
  simp [bosonCreate]

private lemma factorization_mul_prime_self (n : ℕ+) (p : Nat.Primes) :
    ((n * (p : ℕ+) : ℕ+) : ℕ).factorization p = (n : ℕ).factorization p + 1 := by
  rw [PNat.mul_coe, prime_coe_pnat_val, Nat.factorization_mul n.ne_zero p.prop.ne_zero]
  simp [p.prop.factorization_self]

private lemma factorization_mul_prime_ne (n : ℕ+) {p q : Nat.Primes} (hpq : p ≠ q) :
    ((n * (q : ℕ+) : ℕ+) : ℕ).factorization p = (n : ℕ).factorization p := by
  have hval : (p : ℕ) ≠ (q : ℕ) := fun h ↦ hpq (Subtype.ext h)
  rw [PNat.mul_coe, prime_coe_pnat_val, Nat.factorization_mul n.ne_zero q.prop.ne_zero]
  simp [q.prop.factorization, Finsupp.single_eq_of_ne hval]

private lemma factorization_div_prime_ne (n : ℕ+) {p q : Nat.Primes} (hpq : p ≠ q)
    (h : (q : ℕ) ∣ (n : ℕ)) :
    ((pnatDiv (q : ℕ+) n h : ℕ+) : ℕ).factorization p = (n : ℕ).factorization p := by
  have hmul := congrArg (fun m : ℕ+ ↦ (m : ℕ).factorization p) (pnatDiv_mul (q : ℕ+) n h)
  rwa [factorization_mul_prime_ne _ hpq] at hmul

private lemma dvd_pnatDiv_iff (n : ℕ+) {p q : Nat.Primes} (hpq : p ≠ q) (h : (q : ℕ) ∣ (n : ℕ)) :
    (p : ℕ) ∣ (pnatDiv (q : ℕ+) n h : ℕ) ↔ (p : ℕ) ∣ (n : ℕ) := by
  have hcop : Nat.Coprime (p : ℕ) (q : ℕ) :=
    (Nat.coprime_primes p.prop q.prop).mpr (fun heq ↦ hpq (Subtype.ext heq))
  rw [← hcop.dvd_mul_right]; exact Nat.div_mul_cancel h ▸ Iff.rfl

/-- Bosonic annihilation operators commute: $[\hat{a}_p, \hat{a}_q] = 0$. -/
theorem bosonAnnih_comm (p q : Nat.Primes) :
    bosonAnnih p ∘ₗ bosonAnnih q = bosonAnnih q ∘ₗ bosonAnnih p := by
  by_cases hpq : p = q
  · subst hpq; rfl
  · apply Finsupp.lhom_ext'; intro n; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    by_cases hq : (q : ℕ) ∣ (n : ℕ) <;> by_cases hp : (p : ℕ) ∣ (n : ℕ)
    · have hp' : (p : ℕ) ∣ (pnatDiv (q : ℕ+) n hq : ℕ) := (dvd_pnatDiv_iff n hpq hq).mpr hp
      have hq' : (q : ℕ) ∣ (pnatDiv (p : ℕ+) n hp : ℕ) :=
        (dvd_pnatDiv_iff n (Ne.symm hpq) hp).mpr hq
      rw [bosonAnnih_single_of_dvd q n hq, bosonAnnih_single_of_dvd p n hp, map_smul, map_smul,
        bosonAnnih_single_of_dvd p _ hp', bosonAnnih_single_of_dvd q _ hq', smul_smul, smul_smul,
        factorization_div_prime_ne n hpq hq, factorization_div_prime_ne n (Ne.symm hpq) hp,
        mul_comm]
      congr 2; exact PNat.eq (Nat.div_right_comm (n : ℕ) (q : ℕ) (p : ℕ))
    · have hnp : ¬ (p : ℕ) ∣ (pnatDiv (q : ℕ+) n hq : ℕ) :=
        fun hd ↦ hp ((dvd_pnatDiv_iff n hpq hq).mp hd)
      rw [bosonAnnih_single_of_dvd q n hq, bosonAnnih_single_of_not_dvd p n hp, map_smul,
        bosonAnnih_single_of_not_dvd p _ hnp, smul_zero, map_zero]
    · have hnq : ¬ (q : ℕ) ∣ (pnatDiv (p : ℕ+) n hp : ℕ) :=
        fun hd ↦ hq ((dvd_pnatDiv_iff n (Ne.symm hpq) hp).mp hd)
      rw [bosonAnnih_single_of_not_dvd q n hq, bosonAnnih_single_of_dvd p n hp, map_smul,
        bosonAnnih_single_of_not_dvd q _ hnq, smul_zero, map_zero]
    · rw [bosonAnnih_single_of_not_dvd q n hq, bosonAnnih_single_of_not_dvd p n hp,
        map_zero, map_zero]

/-- Canonical bosonic site number operator $\hat{N}_p = \hat{a}_p^\dagger \hat{a}_p$. -/
noncomputable def siteNumberOp (p : Nat.Primes) : FinsuppState →ₗ[ℂ] FinsuppState :=
  bosonCreate p ∘ₗ bosonAnnih p

/-- Each basis ket $|n\rangle$ is an eigenstate of $\hat{N}_p$ with eigenvalue $a_p(n)$. -/
theorem siteNumberOp_single (p : Nat.Primes) (n : ℕ+) :
    siteNumberOp p (Finsupp.single n 1) = ((n : ℕ).factorization p : ℂ) • Finsupp.single n 1 := by
  rw [siteNumberOp, LinearMap.comp_apply]
  by_cases h : (p : ℕ) ∣ (n : ℕ)
  · rw [bosonAnnih_single_of_dvd p n h, map_smul, bosonCreate_single, smul_smul,
      pnatDiv_mul (p : ℕ+) n h]
    have hfac : ((pnatDiv (p : ℕ+) n h : ℕ+) : ℕ).factorization p + 1 =
        (n : ℕ).factorization p := by
      have := congrArg (fun k : ℕ+ ↦ (k : ℕ).factorization p) (pnatDiv_mul (p : ℕ+) n h)
      rwa [factorization_mul_prime_self] at this
    have hcast : (((pnatDiv (p : ℕ+) n h : ℕ+) : ℕ).factorization p : ℝ) + 1 =
        ((n : ℕ).factorization p : ℝ) := by exact_mod_cast hfac
    rw [hcast, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  · have h0 : (n : ℕ).factorization p = 0 := by
      by_contra hne; exact h (Nat.dvd_of_factorization_pos hne)
    rw [bosonAnnih_single_of_not_dvd p n h, map_zero, h0]; simp

/-- Bosonic canonical commutation relations: $[\hat{a}_p, \hat{a}_q^\dagger] = \delta_{p,q}$. -/
theorem bosonCommutator_eq_ite (p q : Nat.Primes) :
    bosonAnnih p ∘ₗ bosonCreate q - bosonCreate q ∘ₗ bosonAnnih p =
      if p = q then LinearMap.id else 0 := by
  apply Finsupp.lhom_ext'; intro n; apply LinearMap.ext_ring
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply]
  by_cases hpq : p = q
  · subst hpq
    have hdvd : (p : ℕ) ∣ ((n * (p : ℕ+) : ℕ+) : ℕ) := by
      rw [PNat.mul_coe, prime_coe_pnat_val]; exact dvd_mul_left _ _
    simp only [↓reduceIte, LinearMap.id_apply]
    rw [bosonCreate_single, map_smul,
      bosonAnnih_single_of_dvd p _ hdvd, smul_smul, pnatDiv_mul_self n (p : ℕ+),
      factorization_mul_prime_self, ← LinearMap.comp_apply,
      show bosonCreate p ∘ₗ bosonAnnih p = siteNumberOp p from rfl, siteNumberOp_single]
    have hcast : (((n : ℕ).factorization p + 1 : ℕ) : ℝ) = ((n : ℕ).factorization p : ℝ) + 1 := by
      push_cast; rfl
    rw [hcast, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
      ← sub_smul, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
    simp
  · simp only [hpq, ↓reduceIte, LinearMap.zero_apply]
    rw [bosonCreate_single, map_smul]
    have hcop : Nat.Coprime (p : ℕ) (q : ℕ) :=
      (Nat.coprime_primes p.prop q.prop).mpr (fun h ↦ hpq (Subtype.ext h))
    have hdvd : (p : ℕ) ∣ ((n * (q : ℕ+) : ℕ+) : ℕ) ↔ (p : ℕ) ∣ (n : ℕ) := by
      rw [PNat.mul_coe, prime_coe_pnat_val]; exact hcop.dvd_mul_right
    by_cases h2 : (p : ℕ) ∣ (n : ℕ)
    · have h1 : (p : ℕ) ∣ ((n * (q : ℕ+) : ℕ+) : ℕ) := hdvd.mpr h2
      rw [bosonAnnih_single_of_dvd p _ h1, bosonAnnih_single_of_dvd p n h2, map_smul,
        bosonCreate_single, smul_smul, smul_smul, factorization_mul_prime_ne n hpq,
        factorization_div_prime_ne n (Ne.symm hpq) h2, mul_comm]
      have hdiv : pnatDiv (p : ℕ+) (n * (q : ℕ+)) h1 = pnatDiv (p : ℕ+) n h2 * (q : ℕ+) :=
        PNat.eq (by
          change ((n : ℕ) * (q : ℕ)) / (p : ℕ) = (n : ℕ) / (p : ℕ) * (q : ℕ)
          exact (Nat.div_mul_right_comm h2 (q : ℕ)).symm)
      rw [hdiv, sub_self]
    · have h1 : ¬ (p : ℕ) ∣ ((n * (q : ℕ+) : ℕ+) : ℕ) := fun h ↦ h2 (hdvd.mp h)
      rw [bosonAnnih_single_of_not_dvd p _ h1, bosonAnnih_single_of_not_dvd p n h2,
        smul_zero, map_zero, sub_self]

/-- Total particle-number operator $\hat{N} = \sum_p \hat{N}_p$ on `FinsuppState`. -/
noncomputable def totalNumberOp : FinsuppState →ₗ[ℂ] FinsuppState :=
  Finsupp.lsum ℂ fun n ↦
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight ((omegaTotal n : ℂ) • Finsupp.single n 1)

/-- Each basis ket $|n\rangle$ is an eigenstate of $\hat{N}$ with eigenvalue $\Omega(n)$. -/
theorem totalNumberOp_single (n : ℕ+) :
    totalNumberOp (Finsupp.single n 1) = (omegaTotal n : ℂ) • Finsupp.single n 1 := by
  simp [totalNumberOp]

/-- On every basis ket $|n\rangle$, $\hat{N} |n\rangle$ equals the finite sum of
$\hat{N}_p |n\rangle$ over the prime divisors of $n$. -/
theorem totalNumberOp_single_eq_sum_siteNumberOp (n : ℕ+) :
    totalNumberOp (Finsupp.single n 1) =
      ∑ p ∈ (n : ℕ).primeFactors.attach,
        siteNumberOp ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩ (Finsupp.single n 1) := by
  rw [totalNumberOp_single, omegaTotal_eq_sum_factorization, Nat.cast_sum,
    ← Finset.sum_attach (n : ℕ).primeFactors (fun p ↦ ((n : ℕ).factorization p : ℂ)),
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let q : Nat.Primes := ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩
  exact (siteNumberOp_single q n).symm

/-- Diagonal Bose--Hubbard eigenvalue on $|n\rangle$:
$\frac{U}{2} Q(n) - \left(\frac{U}{2} + \mu\right)\Omega(n)$. -/
noncomputable def boseHubbardDiagCoeff (U μ : ℝ) (n : ℕ+) : ℝ :=
  (U / 2) * (factorSqSum n : ℝ) - (U / 2 + μ) * (omegaTotal n : ℝ)

theorem boseHubbardDiagCoeff_def (U μ : ℝ) (n : ℕ+) :
    boseHubbardDiagCoeff U μ n =
      (U / 2) * (factorSqSum n : ℝ) - (U / 2 + μ) * (omegaTotal n : ℝ) := by rfl

/-- Prime-site decomposition of the diagonal Bose--Hubbard eigenvalue:
$\sum_{p \mid n} \left(\frac{U}{2} a_p(n)(a_p(n) - 1) - \mu a_p(n)\right)$. -/
theorem boseHubbardDiagCoeff_eq_sum_primes (U μ : ℝ) (n : ℕ+) :
    boseHubbardDiagCoeff U μ n =
      ∑ p ∈ (n : ℕ).primeFactors,
        ((U / 2) * ((n : ℕ).factorization p : ℝ) * (((n : ℕ).factorization p : ℝ) - 1) -
          μ * ((n : ℕ).factorization p : ℝ)) := by
  rw [boseHubbardDiagCoeff, factorSqSum_eq_sum_primeFactors, omegaTotal_eq_sum_factorization,
    Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ by push_cast; ring

/-- Diagonal Bose--Hubbard Hamiltonian $\mathcal{H}_o$ on `FinsuppState`. -/
noncomputable def boseHubbardDiagOp (U μ : ℝ) : FinsuppState →ₗ[ℂ] FinsuppState :=
  Finsupp.lsum ℂ fun n ↦
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight ((boseHubbardDiagCoeff U μ n : ℂ) • Finsupp.single n 1)

theorem boseHubbardDiagOp_single (U μ : ℝ) (n : ℕ+) :
    boseHubbardDiagOp U μ (Finsupp.single n 1) =
      (boseHubbardDiagCoeff U μ n : ℂ) • Finsupp.single n 1 := by simp [boseHubbardDiagOp]

private lemma abs_boseHubbardDiagCoeff_le (U μ : ℝ) {N : ℕ} {n : ℕ+} (hn : omegaTotal n = N) :
    |boseHubbardDiagCoeff U μ n| ≤ (|U| / 2) * (N : ℝ) ^ 2 + (|U| / 2 + |μ|) * (N : ℝ) := by
  have hq : (factorSqSum n : ℝ) ≤ (N : ℝ) ^ 2 := by
    exact_mod_cast hn ▸ factorSqSum_le_sq_omegaTotal n
  have h1 : |U / 2 + μ| ≤ |U| / 2 + |μ| := by
    simpa [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)] using abs_add_le (U / 2) μ
  rw [boseHubbardDiagCoeff, hn]
  have htri := abs_sub ((U / 2) * (factorSqSum n : ℝ)) ((U / 2 + μ) * (N : ℝ))
  rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), Nat.abs_cast,
    Nat.abs_cast] at htri
  nlinarith [abs_nonneg U, Nat.cast_nonneg (α := ℝ) N]

private lemma norm_boseHubbard_term_le (U μ : ℝ) (N : ℕ) (ψ : particleSubspace N) (n : ℕ+) :
    ‖(boseHubbardDiagCoeff U μ n : ℂ) * ψ.1 n‖ ≤
      ((|U| / 2) * (N : ℝ) ^ 2 + (|U| / 2 + |μ|) * (N : ℝ)) * ‖ψ.1 n‖ := by
  by_cases hn : omegaTotal n = N
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_boseHubbardDiagCoeff_le U μ hn) (norm_nonneg _)
  · simp [ψ.2 n hn]

private lemma memℓp_boseHubbard (U μ : ℝ) (N : ℕ) (ψ : particleSubspace N) :
    Memℓp (fun n : ℕ+ ↦ (boseHubbardDiagCoeff U μ n : ℂ) * ψ.1 n) 2 := by
  set C : ℝ := (|U| / 2) * (N : ℝ) ^ 2 + (|U| / 2 + |μ|) * (N : ℝ)
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun n ↦ ?_)
    (((lp.memℓp ψ.1).summable hp).mul_left (C ^ (2 : ENNReal).toReal))
  rw [← Real.mul_rpow (by positivity : 0 ≤ C) (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_boseHubbard_term_le U μ N ψ n) hp.le

private lemma norm_boseHubbard_le (U μ : ℝ) (N : ℕ) (ψ : particleSubspace N) :
    ‖(⟨fun n : ℕ+ ↦ (boseHubbardDiagCoeff U μ n : ℂ) * ψ.1 n,
      memℓp_boseHubbard U μ N ψ⟩ : FockSpace)‖ ≤
      ((|U| / 2) * (N : ℝ) ^ 2 + (|U| / 2 + |μ|) * (N : ℝ)) * ‖ψ‖ := by
  set C : ℝ := (|U| / 2) * (N : ℝ) ^ 2 + (|U| / 2 + |μ|) * (N : ℝ)
  have hC : 0 ≤ C := by positivity
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hmul : (fun n : ℕ+ ↦ (C * ‖ψ.1 n‖) ^ (2 : ENNReal).toReal) =
      fun n : ℕ+ ↦ C ^ (2 : ENNReal).toReal * ‖ψ.1 n‖ ^ (2 : ENNReal).toReal :=
    funext fun n ↦ Real.mul_rpow hC (norm_nonneg _)
  refine lp.norm_le_of_tsum_le hp (mul_nonneg hC (norm_nonneg _)) ?_
  calc
    ∑' n : ℕ+, ‖(boseHubbardDiagCoeff U μ n : ℂ) * ψ.1 n‖ ^ (2 : ENNReal).toReal
        ≤ ∑' n : ℕ+, (C * ‖ψ.1 n‖) ^ (2 : ENNReal).toReal := Summable.tsum_le_tsum
            (fun n ↦ Real.rpow_le_rpow (norm_nonneg _) (norm_boseHubbard_term_le U μ N ψ n) hp.le)
            ((memℓp_boseHubbard U μ N ψ).summable hp)
            (hmul ▸ ((lp.memℓp ψ.1).summable hp).mul_left _)
    _ = (C * ‖ψ.1‖) ^ (2 : ENNReal).toReal := by
          rw [hmul, tsum_mul_left, Real.mul_rpow hC (norm_nonneg _), lp.norm_rpow_eq_tsum hp ψ.1]

/-- Bounded restriction of the diagonal Bose--Hubbard Hamiltonian $\mathcal{H}_o$ to the
fixed $N$-particle subspace $\mathbb{H}_{\mathrm{SP}}^{\odot N}$. -/
noncomputable def boseHubbardOnParticle (U μ : ℝ) (N : ℕ) :
    particleSubspace N →L[ℂ] particleSubspace N :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦
        ⟨⟨fun n ↦ (boseHubbardDiagCoeff U μ n : ℂ) * ψ.1 n, memℓp_boseHubbard U μ N ψ⟩,
          fun n hn ↦ by simp [ψ.2 n hn]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext n; exact mul_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext n; exact mul_left_comm _ _ _) }
    ((|U| / 2) * (N : ℝ) ^ 2 + (|U| / 2 + |μ|) * (N : ℝ))
    (norm_boseHubbard_le U μ N)

@[simp]
theorem boseHubbardOnParticle_apply (U μ : ℝ) (N : ℕ) (ψ : particleSubspace N) (n : ℕ+) :
    (boseHubbardOnParticle U μ N ψ).1 n = (boseHubbardDiagCoeff U μ n : ℂ) * ψ.1 n :=
  congrArg (fun φ : particleSubspace N ↦ φ.1 n) (LinearMap.mkContinuous_apply _ _ _ ψ)


end Papers.arxiv_2609_21438
