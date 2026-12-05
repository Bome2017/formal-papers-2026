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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Finset.NoncommProd
public import Papers.arxiv_2609_21438.FockSpace

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Generalized Bosonic Operators, Almost-CCR, and Single-Particle Commutator (Lemma 2)

This module formalizes Section 3.4 of J. Fransson and A. P. Sowa: the bounded generalized bosonic
shift operators $\hat{b}_n, \hat{b}_n^\dagger$, their adjoints, multiplicativity, prime-power
factorization, unit operator norms, almost-CCR projections $\pi_p$, generalized site number
operators $\hat{M}_p$, reduced Hamiltonian $\mathcal{H}_o^b$, and the single-particle
commutator identity (Lemma 2) both pointwise on basis kets and as bounded operators.

## Main declarations

- `genAnnih`, `genCreate`, `genAnnih_ket`, `genCreate_ket`, `genAnnih_adjoint`,
  `genCreate_adjoint`, `genAnnih_one`, `genCreate_one`, `genAnnih_mul`, `genCreate_mul`,
  `genAnnih_comm`, `genAnnih_eq_prod_prime`, `genAnnih_comp_genCreate_self`,
  `norm_genCreate_apply`, `norm_genCreate`, `norm_genAnnih`: generalized bosonic shifts.
- `genNotDivProj`, `genNotDivProj_apply`, `genNotDivProj_ket`, `genAnnih_genCreate_comm_of_ne`,
  `genAnnih_genCreate_comm_self`, `genSiteNumberOp`, `genSiteNumberOp_ket`, `genSiteNumberOp_sq`,
  `genTotalNumber_expect`, `reducedBoseHubbardCoeff`, `reducedBoseHubbardCoeff_eq_sum_primes`:
  almost-CCR projections and generalized number operators.
- `singleParticleAnnihAction`, `singleParticleCreateAction`, `lemma_commut_X`,
  `lemma_commut_X_coeff_eq_pow_zero`, `singleParticleOp`, `lemma_commut_X_bounded`:
  pointwise and bounded-operator Lemma 2.

## Source correspondence

Formalizes Section 3.4 (including Lemma 2) of J. Fransson and A. P. Sowa, *Entanglement-Inducing
Quantum Markov Processes*, `arXiv:2609.21438v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21438

open scoped InnerProductSpace BigOperators

private lemma prime_val_eq (p : Nat.Primes) : ((p : ℕ+) : ℕ) = (p : ℕ) := rfl

private def pnatQuot (d n : ℕ+) (h : (d : ℕ) ∣ (n : ℕ)) : ℕ+ :=
  ⟨(n : ℕ) / (d : ℕ), Nat.div_pos (Nat.le_of_dvd n.pos h) d.pos⟩

private lemma pnatQuot_mul (d n : ℕ+) (h : (d : ℕ) ∣ (n : ℕ)) : pnatQuot d n h * d = n :=
  PNat.eq (Nat.div_mul_cancel h)

private lemma pnatQuot_mul_self (m n : ℕ+) :
    pnatQuot n (m * n) (dvd_mul_left (n : ℕ) (m : ℕ)) = m :=
  PNat.eq (Nat.mul_div_cancel (m : ℕ) n.pos)

private lemma prime_inj : Function.Injective (fun p : Nat.Primes ↦ (p : ℕ+)) :=
  fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)

private lemma tsum_zero_of_forall {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {f : α → β} (h : ∀ a, f a = 0) : ∑' a, f a = 0 := by simp [h]

private def toPrime {n : ℕ+} (p : {m // m ∈ (n : ℕ).primeFactors}) : Nat.Primes :=
  ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩

private lemma toPrime_inj {n : ℕ+} : Function.Injective (toPrime (n := n)) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) h)

private lemma evalCLM_apply (k : ℕ+) (ψ : FockSpace) :
    lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 k ψ = ψ k := rfl

private noncomputable def primeFinset (n : ℕ+) : Finset Nat.Primes := by
  classical
  exact (n : ℕ).primeFactors.attach.image toPrime

private lemma mem_primeFinset_iff (n : ℕ+) (p : Nat.Primes) :
    p ∈ primeFinset n ↔ (p : ℕ) ∣ (n : ℕ) := by
  classical
  constructor
  · intro hp; obtain ⟨q, -, hq⟩ := Finset.mem_image.mp hp
    exact hq ▸ Nat.dvd_of_mem_primeFactors q.2
  · intro hd
    exact Finset.mem_image.mpr
      ⟨⟨(p : ℕ), Nat.mem_primeFactors.mpr ⟨p.prop, hd, n.ne_zero⟩⟩,
        Finset.mem_attach _ _, Subtype.ext rfl⟩

private lemma card_primeFinset (n : ℕ+) : (primeFinset n).card = (n : ℕ).primeFactors.card := by
  classical
  rw [primeFinset, Finset.card_image_of_injective _ toPrime_inj, Finset.card_attach]

/-! ### Section 1: Generalized Bosonic Shift Operators -/

private lemma memℓp_genAnnih (n : ℕ+) (ψ : FockSpace) : Memℓp (fun k : ℕ+ ↦ ψ (k * n)) 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  exact (memℓp_gen_iff hp).mpr
    (((lp.memℓp ψ).summable hp).comp_injective (fun _ _ h ↦ mul_right_cancel h))

private lemma norm_genAnnih_le (n : ℕ+) (ψ : FockSpace) :
    ‖(⟨fun k : ℕ+ ↦ ψ (k * n), memℓp_genAnnih n ψ⟩ : FockSpace)‖ ≤ 1 * ‖ψ‖ := by
  rw [one_mul]
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hinj : Function.Injective (fun k : ℕ+ ↦ k * n) := fun _ _ h ↦ mul_right_cancel h
  refine lp.norm_le_of_tsum_le hp (norm_nonneg ψ) ?_
  rw [lp.norm_rpow_eq_tsum hp ψ]
  exact (((lp.memℓp ψ).summable hp).comp_injective hinj).tsum_le_tsum_of_inj (· * n) hinj
    (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun _ ↦ le_rfl) ((lp.memℓp ψ).summable hp)

/-- Generalized bosonic annihilation operator $\hat{b}_n : \mathbb{H}^\odot \to \mathbb{H}^\odot$,
acting via $(\hat{b}_n \psi)_k = \psi_{k n}$ and $\hat{b}_n |k\rangle = |k/n\rangle$. -/
noncomputable def genAnnih (n : ℕ+) : FockSpace →L[ℂ] FockSpace :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun k ↦ ψ (k * n), memℓp_genAnnih n ψ⟩
      map_add' := fun _ _ ↦ by ext k; rfl
      map_smul' := fun _ _ ↦ by ext k; rfl }
    1 (norm_genAnnih_le n)

private def genCreateFun (n : ℕ+) (ψ : FockSpace) (k : ℕ+) : ℂ :=
  if h : (n : ℕ) ∣ (k : ℕ) then ψ (pnatQuot n k h) else 0

private lemma hasSum_genCreateFun (n : ℕ+) (ψ : FockSpace) :
    HasSum (fun k : ℕ+ ↦ ‖genCreateFun n ψ k‖ ^ (2 : ENNReal).toReal)
      (∑' m : ℕ+, ‖ψ m‖ ^ (2 : ENNReal).toReal) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hinj : Function.Injective (fun m : ℕ+ ↦ m * n) := fun _ _ h ↦ mul_right_cancel h
  have hcomp : HasSum (fun m : ℕ+ ↦ ‖genCreateFun n ψ (m * n)‖ ^ (2 : ENNReal).toReal)
      (∑' m : ℕ+, ‖ψ m‖ ^ (2 : ENNReal).toReal) := by
    have heq : (fun m : ℕ+ ↦ ‖genCreateFun n ψ (m * n)‖ ^ (2 : ENNReal).toReal) =
        fun m : ℕ+ ↦ ‖ψ m‖ ^ (2 : ENNReal).toReal :=
      funext fun m ↦ by simp [genCreateFun, pnatQuot_mul_self]
    rw [heq]; exact ((lp.memℓp ψ).summable hp).hasSum
  refine (hinj.hasSum_iff fun k hk ↦ ?_).mp hcomp
  have hndvd : ¬ (n : ℕ) ∣ (k : ℕ) := fun hd ↦ hk ⟨pnatQuot n k hd, pnatQuot_mul n k hd⟩
  simp [genCreateFun, hndvd]

private lemma memℓp_genCreate (n : ℕ+) (ψ : FockSpace) : Memℓp (genCreateFun n ψ) 2 :=
  (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
    (hasSum_genCreateFun n ψ).summable

private lemma norm_genCreate_le (n : ℕ+) (ψ : FockSpace) :
    ‖(⟨genCreateFun n ψ, memℓp_genCreate n ψ⟩ : FockSpace)‖ ≤ 1 * ‖ψ‖ := by
  rw [one_mul]
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  refine lp.norm_le_of_tsum_le hp (norm_nonneg ψ) ?_
  rw [lp.norm_rpow_eq_tsum hp ψ]; exact ((hasSum_genCreateFun n ψ).tsum_eq).le

/-- Generalized bosonic creation operator $\hat{b}_n^\dagger : \mathbb{H}^\odot \to
\mathbb{H}^\odot$, acting via $\hat{b}_n^\dagger |k\rangle = |kn\rangle$. -/
noncomputable def genCreate (n : ℕ+) : FockSpace →L[ℂ] FockSpace :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨genCreateFun n ψ, memℓp_genCreate n ψ⟩
      map_add' := fun ψ φ ↦ by
        ext k; change genCreateFun n (ψ + φ) k = genCreateFun n ψ k + genCreateFun n φ k
        dsimp [genCreateFun]; split_ifs <;> simp
      map_smul' := fun c ψ ↦ by
        ext k; change genCreateFun n (c • ψ) k = c * genCreateFun n ψ k
        dsimp [genCreateFun]; split_ifs <;> simp }
    1 (norm_genCreate_le n)

@[simp]
theorem genAnnih_apply (n : ℕ+) (ψ : FockSpace) (k : ℕ+) : genAnnih n ψ k = ψ (k * n) := by
  simp [genAnnih]

theorem genCreate_apply (n : ℕ+) (ψ : FockSpace) (k : ℕ+) :
    genCreate n ψ k =
      if h : (n : ℕ) ∣ (k : ℕ) then
        ψ ⟨(k : ℕ) / (n : ℕ), Nat.div_pos (Nat.le_of_dvd k.pos h) n.pos⟩
      else 0 := by
  simp [genCreate, genCreateFun, pnatQuot]

@[simp]
theorem genCreate_apply_mul (n : ℕ+) (ψ : FockSpace) (m : ℕ+) :
    genCreate n ψ (m * n) = ψ m := by
  simp [genCreate, genCreateFun, pnatQuot_mul_self]

theorem genCreate_apply_of_not_dvd (n : ℕ+) (ψ : FockSpace) (k : ℕ+) (h : ¬ (n : ℕ) ∣ (k : ℕ)) :
    genCreate n ψ k = 0 := by simp [genCreate_apply, h]

/-- Action of $\hat{b}_n$ on basis kets: $\hat{b}_n |k\rangle = |k/n\rangle$ if $n \mid k$,
else $0$. -/
theorem genAnnih_ket (n k : ℕ+) :
    genAnnih n (ket k) =
      if h : (n : ℕ) ∣ (k : ℕ) then
        ket ⟨(k : ℕ) / (n : ℕ), Nat.div_pos (Nat.le_of_dvd k.pos h) n.pos⟩
      else 0 := by
  ext m
  by_cases h : (n : ℕ) ∣ (k : ℕ)
  · simp only [h, ↓reduceDIte]
    change genAnnih n (ket k) m = ket (pnatQuot n k h) m
    rw [genAnnih_apply, ket_apply, ket_apply]
    have hiff : m * n = k ↔ m = pnatQuot n k h :=
      ⟨fun heq ↦ by subst heq; exact (pnatQuot_mul_self m n).symm,
        fun heq ↦ by rw [heq, pnatQuot_mul]⟩
    simp [hiff]
  · simp only [h, ↓reduceDIte, genAnnih_apply, ket_apply, lp.coeFn_zero, Pi.zero_apply,
      ite_eq_right_iff]
    intro heq; exact absurd (heq ▸ dvd_mul_left (n : ℕ) (m : ℕ)) h

/-- Action of $\hat{b}_n^\dagger$ on basis kets: $\hat{b}_n^\dagger |k\rangle = |kn\rangle$. -/
@[simp]
theorem genCreate_ket (n k : ℕ+) : genCreate n (ket k) = ket (k * n) := by
  ext m
  by_cases h : (n : ℕ) ∣ (m : ℕ)
  · change genCreate n (ket k) m = ket (k * n) m
    rw [genCreate_apply]; simp only [h, ↓reduceDIte]
    change ket k (pnatQuot n m h) = ket (k * n) m
    rw [ket_apply, ket_apply]
    have hiff : pnatQuot n m h = k ↔ m = k * n :=
      ⟨fun heq ↦ by rw [← heq, pnatQuot_mul], fun heq ↦ by subst heq; exact pnatQuot_mul_self k n⟩
    simp [hiff]
  · have hne : m ≠ k * n := fun heq ↦ h (heq ▸ dvd_mul_left (n : ℕ) (k : ℕ))
    simp [genCreate_apply_of_not_dvd n _ m h, hne]

/-- $\hat{b}_n^\dagger$ is the Hilbert-space adjoint of $\hat{b}_n$. -/
theorem genAnnih_adjoint (n : ℕ+) : (genAnnih n).adjoint = genCreate n := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro ψ φ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hinj : Function.Injective (fun m : ℕ+ ↦ m * n) := fun _ _ h ↦ mul_right_cancel h
  have h1 : (∑' m : ℕ+, ⟪genCreate n ψ (m * n), φ (m * n)⟫_ℂ) =
      ∑' k : ℕ+, ⟪genCreate n ψ k, φ k⟫_ℂ :=
    Function.Injective.tsum_eq (f := fun k ↦ ⟪genCreate n ψ k, φ k⟫_ℂ) hinj fun k hk ↦ by
      by_contra hnr
      have hndvd : ¬ (n : ℕ) ∣ (k : ℕ) := fun hd ↦ hnr ⟨pnatQuot n k hd, pnatQuot_mul n k hd⟩
      exact hk (by simp [genCreate_apply_of_not_dvd n ψ k hndvd])
  rw [← h1]; exact tsum_congr fun m ↦ by simp

/-- $\hat{b}_n$ is the Hilbert-space adjoint of $\hat{b}_n^\dagger$. -/
theorem genCreate_adjoint (n : ℕ+) : (genCreate n).adjoint = genAnnih n := by
  rw [← genAnnih_adjoint, ContinuousLinearMap.adjoint_adjoint]

@[simp]
theorem genAnnih_one : genAnnih 1 = ContinuousLinearMap.id ℂ FockSpace := by ext ψ k; simp

@[simp]
theorem genCreate_one : genCreate 1 = ContinuousLinearMap.id ℂ FockSpace := by
  rw [← genAnnih_adjoint, genAnnih_one, ContinuousLinearMap.adjoint_id]

/-- Multiplicativity $\hat{b}_m \hat{b}_n = \hat{b}_{mn}$. -/
theorem genAnnih_mul (m n : ℕ+) : genAnnih m ∘L genAnnih n = genAnnih (m * n) := by
  ext ψ k; simp [mul_assoc]

/-- Multiplicativity $\hat{b}_m^\dagger \hat{b}_n^\dagger = \hat{b}_{mn}^\dagger$. -/
theorem genCreate_mul (m n : ℕ+) : genCreate m ∘L genCreate n = genCreate (m * n) := by
  rw [← genAnnih_adjoint, ← genAnnih_adjoint, ← genAnnih_adjoint,
    ← ContinuousLinearMap.adjoint_comp, genAnnih_mul, mul_comm]

/-- Generalized annihilation operators commute: $\hat{b}_m \hat{b}_n = \hat{b}_n \hat{b}_m$. -/
theorem genAnnih_comm (m n : ℕ+) : genAnnih m ∘L genAnnih n = genAnnih n ∘L genAnnih m := by
  rw [genAnnih_mul, genAnnih_mul, mul_comm]

/-- Prime-power factorization $\hat{b}_n = \prod_{p \mid n} \hat{b}_p^{a_p(n)}$, well-defined
since all $\hat{b}_p$ commute. -/
theorem genAnnih_eq_prod_prime (n : ℕ+) :
    genAnnih n =
      (n : ℕ).primeFactors.attach.noncommProd
        (fun p ↦ (genAnnih ⟨p.1, (Nat.prime_of_mem_primeFactors p.2).pos⟩) ^
          ((n : ℕ).factorization p.1))
        (fun _ _ _ _ _ ↦ Commute.pow_pow
          (by simp only [Commute, SemiconjBy, ContinuousLinearMap.mul_def]; exact genAnnih_comm _ _)
          _ _) := by
  let f : ℕ+ →* (FockSpace →L[ℂ] FockSpace) :=
    { toFun := genAnnih, map_one' := genAnnih_one, map_mul' := fun a b ↦ (genAnnih_mul a b).symm }
  let g : {p // p ∈ (n : ℕ).primeFactors} → ℕ+ := fun p ↦
    (⟨p.1, (Nat.prime_of_mem_primeFactors p.2).pos⟩ : ℕ+) ^ ((n : ℕ).factorization p.1)
  have hcomm : ((n : ℕ).primeFactors.attach : Set _).Pairwise (Function.onFun Commute g) :=
    fun _ _ _ _ _ ↦ Commute.all _ _
  have hn : n = (n : ℕ).primeFactors.attach.noncommProd g hcomm := by
    rw [Finset.noncommProd_eq_prod]; apply PNat.eq
    change PNat.coeMonoidHom n = PNat.coeMonoidHom (∏ p ∈ (n : ℕ).primeFactors.attach, g p)
    rw [map_prod]
    have hprod := Nat.prod_factorization_pow_eq_self n.ne_zero
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    have hEq : (∏ p ∈ (n : ℕ).primeFactors.attach, PNat.coeMonoidHom (g p)) =
        ∏ p ∈ (n : ℕ).primeFactors, p ^ (n : ℕ).factorization p := by
      rw [Finset.prod_congr rfl fun p _ ↦
        PNat.pow_coe (⟨p.1, (Nat.prime_of_mem_primeFactors p.2).pos⟩ : ℕ+)
          ((n : ℕ).factorization p.1)]
      exact Finset.prod_attach (n : ℕ).primeFactors (fun p ↦ p ^ (n : ℕ).factorization p)
    rw [hEq, PNat.coe_coeMonoidHom, hprod]
  conv_lhs => rw [hn]
  exact (Finset.map_noncommProd (n : ℕ).primeFactors.attach g hcomm f).trans
    (Finset.noncommProd_congr rfl (fun p _ ↦ map_pow f _ _) _)

/-- Isometry identity $\hat{b}_n \hat{b}_n^\dagger = I$. -/
theorem genAnnih_comp_genCreate_self (n : ℕ+) :
    genAnnih n ∘L genCreate n = ContinuousLinearMap.id ℂ FockSpace := by ext ψ k; simp

/-- Every $\hat{b}_n^\dagger$ is a linear isometry on `FockSpace`. -/
theorem norm_genCreate_apply (n : ℕ+) (ψ : FockSpace) : ‖genCreate n ψ‖ = ‖ψ‖ := by
  have h := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left (genCreate n) ψ
  rw [genCreate_adjoint, genAnnih_comp_genCreate_self, ContinuousLinearMap.id_apply,
    inner_self_eq_norm_sq_to_K] at h
  have hreal : ‖genCreate n ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (genCreate n ψ), norm_nonneg ψ]

/-- Operator norm $\|\hat{b}_n^\dagger\| = 1$ for all $n \in \mathbb{N}^+$. -/
theorem norm_genCreate (n : ℕ+) : ‖genCreate n‖ = 1 :=
  le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ by
      rw [one_mul, norm_genCreate_apply])
    (by simpa [norm_genCreate_apply] using ContinuousLinearMap.le_opNorm (genCreate n) (ket 1))

/-- Operator norm $\|\hat{b}_n\| = 1$ for all $n \in \mathbb{N}^+$. -/
theorem norm_genAnnih (n : ℕ+) : ‖genAnnih n‖ = 1 := by
  rw [← genCreate_adjoint, LinearIsometryEquiv.norm_map, norm_genCreate]


/-! ### Section 2: Almost-CCR Projections and Generalized Number Operators -/

/-- Orthogonal projection $\pi_p = I - \hat{b}_p^\dagger \hat{b}_p$ onto states whose
indices are not divisible by the prime $p$. -/
noncomputable def genNotDivProj (p : Nat.Primes) : FockSpace →L[ℂ] FockSpace :=
  ContinuousLinearMap.id ℂ FockSpace - genCreate (p : ℕ+) ∘L genAnnih (p : ℕ+)

theorem genNotDivProj_apply (p : Nat.Primes) (ψ : FockSpace) (k : ℕ+) :
    genNotDivProj p ψ k = if (p : ℕ) ∣ (k : ℕ) then 0 else ψ k := by
  change ψ k - genCreate (p : ℕ+) (genAnnih (p : ℕ+) ψ) k = _
  rw [genCreate_apply]; simp only [prime_val_eq]
  by_cases h : (p : ℕ) ∣ (k : ℕ)
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    change ψ k - genAnnih (p : ℕ+) ψ (pnatQuot (p : ℕ+) k h) = 0
    rw [genAnnih_apply, pnatQuot_mul (p : ℕ+) k h, sub_self]
  · simp [h]

theorem genNotDivProj_ket (p : Nat.Primes) (n : ℕ+) :
    genNotDivProj p (ket n) = if (p : ℕ) ∣ (n : ℕ) then 0 else ket n := by
  ext k; rw [genNotDivProj_apply]
  by_cases h1 : (p : ℕ) ∣ (k : ℕ) <;> by_cases h2 : (p : ℕ) ∣ (n : ℕ)
  · simp [h1, h2]
  · simp [h1, h2, show k ≠ n from fun hkn ↦ h2 (hkn ▸ h1)]
  · simp [h1, h2, show k ≠ n from fun hkn ↦ h1 (hkn.symm ▸ h2)]
  · simp [h1, h2]

/-- Almost-CCR for distinct primes $p \ne q$: $[\hat{b}_p, \hat{b}_q^\dagger] = 0$. -/
theorem genAnnih_genCreate_comm_of_ne {p q : Nat.Primes} (hpq : p ≠ q) :
    genAnnih (p : ℕ+) ∘L genCreate (q : ℕ+) - genCreate (q : ℕ+) ∘L genAnnih (p : ℕ+) = 0 := by
  ext ψ k
  have hsub : (genAnnih (p : ℕ+) ∘L genCreate (q : ℕ+) -
      genCreate (q : ℕ+) ∘L genAnnih (p : ℕ+)) ψ k =
      genAnnih (p : ℕ+) (genCreate (q : ℕ+) ψ) k -
        genCreate (q : ℕ+) (genAnnih (p : ℕ+) ψ) k := rfl
  rw [hsub, genAnnih_apply, genCreate_apply, genCreate_apply]
  simp only [prime_val_eq, zero_apply, lp.coeFn_zero, Pi.zero_apply]
  have hcop : Nat.Coprime (q : ℕ) (p : ℕ) :=
    (Nat.coprime_primes q.prop p.prop).mpr (fun h ↦ hpq (Subtype.ext h.symm))
  have hdvd : (q : ℕ) ∣ ((k * (p : ℕ+) : ℕ+) : ℕ) ↔ (q : ℕ) ∣ (k : ℕ) := by
    rw [PNat.mul_coe, prime_val_eq]; exact hcop.dvd_mul_right
  by_cases h2 : (q : ℕ) ∣ (k : ℕ)
  · have h1 := hdvd.mpr h2
    simp only [h1, h2, ↓reduceDIte]
    change ψ (pnatQuot (q : ℕ+) (k * (p : ℕ+)) h1) -
      genAnnih (p : ℕ+) ψ (pnatQuot (q : ℕ+) k h2) = 0
    have hdiv : pnatQuot (q : ℕ+) (k * (p : ℕ+)) h1 = pnatQuot (q : ℕ+) k h2 * (p : ℕ+) :=
      PNat.eq (Nat.div_mul_right_comm h2 (p : ℕ)).symm
    rw [genAnnih_apply, hdiv, sub_self]
  · have h1 : ¬ (q : ℕ) ∣ ((k * (p : ℕ+) : ℕ+) : ℕ) := fun h ↦ h2 (hdvd.mp h)
    simp only [h1, h2, ↓reduceDIte, sub_self]

/-- Almost-CCR for equal primes: $[\hat{b}_p, \hat{b}_p^\dagger] = \pi_p$. -/
theorem genAnnih_genCreate_comm_self (p : Nat.Primes) :
    genAnnih (p : ℕ+) ∘L genCreate (p : ℕ+) - genCreate (p : ℕ+) ∘L genAnnih (p : ℕ+) =
      genNotDivProj p := by rw [genAnnih_comp_genCreate_self]; rfl

/-- Generalized bosonic site number operator $\hat{M}_p = \hat{b}_p^\dagger \hat{b}_p$. -/
noncomputable def genSiteNumberOp (p : Nat.Primes) : FockSpace →L[ℂ] FockSpace :=
  genCreate (p : ℕ+) ∘L genAnnih (p : ℕ+)

/-- Action of $\hat{M}_p$ on a basis ket $|n\rangle$: equals $|n\rangle$ if $p \mid n$, else $0$. -/
theorem genSiteNumberOp_ket (p : Nat.Primes) (n : ℕ+) :
    genSiteNumberOp p (ket n) = if (p : ℕ) ∣ (n : ℕ) then ket n else 0 := by
  ext k
  have hsub : genSiteNumberOp p (ket n) k = ket n k - genNotDivProj p (ket n) k := by
    have : genSiteNumberOp p = ContinuousLinearMap.id ℂ FockSpace - genNotDivProj p := by
      simp [genNotDivProj, genSiteNumberOp]
    rw [this]; rfl
  rw [hsub, genNotDivProj_ket]; by_cases h : (p : ℕ) ∣ (n : ℕ) <;> simp [h]

/-- Idempotency $\hat{M}_p^2 = \hat{M}_p$ of the generalized bosonic site number operator. -/
theorem genSiteNumberOp_sq (p : Nat.Primes) :
    genSiteNumberOp p ∘L genSiteNumberOp p = genSiteNumberOp p := by
  calc genSiteNumberOp p ∘L genSiteNumberOp p
      = genCreate (p : ℕ+) ∘L (genAnnih (p : ℕ+) ∘L genCreate (p : ℕ+)) ∘L genAnnih (p : ℕ+) := by
        simp [genSiteNumberOp, ContinuousLinearMap.comp_assoc]
    _ = genSiteNumberOp p := by rw [genAnnih_comp_genCreate_self]; simp [genSiteNumberOp]

/-- The generalized total number expectation on a basis ket $|n\rangle$ equals $\omega(n)$. -/
theorem genTotalNumber_expect (n : ℕ+) :
    ∑' p : Nat.Primes, ⟪ket n, genSiteNumberOp p (ket n)⟫_ℂ = (omegaDistinct n : ℂ) := by
  rw [tsum_eq_sum (s := primeFinset n)]
  · have h1 : ∀ p ∈ primeFinset n, ⟪ket n, genSiteNumberOp p (ket n)⟫_ℂ = 1 := fun p hp ↦ by
      simp [genSiteNumberOp_ket, (mem_primeFinset_iff n p).mp hp]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, card_primeFinset,
      omegaDistinct_eq_card_primeFactors]
  · intro p hp
    simp [genSiteNumberOp_ket, show ¬ (p : ℕ) ∣ (n : ℕ) from fun hd ↦
      hp ((mem_primeFinset_iff n p).mpr hd)]

/-- Eigenvalue of the reduced generalized-boson Hamiltonian
$\mathcal{H}_o^b = -\mu \sum_p \hat{M}_p$ on $|n\rangle$, namely $-\mu \omega(n)$. -/
noncomputable def reducedBoseHubbardCoeff (μ : ℝ) (n : ℕ+) : ℝ := -μ * (omegaDistinct n : ℝ)

theorem reducedBoseHubbardCoeff_def (μ : ℝ) (n : ℕ+) :
    reducedBoseHubbardCoeff μ n = -μ * (omegaDistinct n : ℝ) := by rfl

/-- Replacing $\hat{N}_p$ by the idempotent $\hat{M}_p$ eliminates the Coulomb term
$\frac{U}{2} \hat{M}_p(\hat{M}_p - 1) = 0$. -/
theorem reducedBoseHubbardCoeff_eq_sum_primes (U μ : ℝ) (n : ℕ+) :
    reducedBoseHubbardCoeff μ n =
      ∑ _p ∈ (n : ℕ).primeFactors, ((U / 2) * (1 : ℝ) * ((1 : ℝ) - 1) - μ * (1 : ℝ)) := by
  simp [reducedBoseHubbardCoeff, omegaDistinct_eq_card_primeFactors, mul_comm]

/-! ### Section 3: Single-Particle Commutator Identity (Lemma 2) -/

/-- Pointwise action of $X = \sum_r x_r \hat{b}_r$ on a sequence $\psi : \mathbb{N}^+ \to
\mathbb{C}$, reducing to $\sum_p x_p \hat{b}_p$ when $x \in \mathbb{H}_{\mathrm{SP}}$. -/
noncomputable def singleParticleAnnihAction (x ψ : ℕ+ → ℂ) (k : ℕ+) : ℂ :=
  ∑' r : ℕ+, x r * ψ (k * r)

/-- Pointwise action of $X^\dagger = \sum_r \overline{x_r} \hat{b}_r^\dagger$ on a sequence
$\psi : \mathbb{N}^+ \to \mathbb{C}$. -/
def singleParticleCreateAction (x ψ : ℕ+ → ℂ) (k : ℕ+) : ℂ :=
  ∑ d ∈ (k : ℕ).divisors,
    if h : 0 < d ∧ 0 < (k : ℕ) / d then
      star (x ⟨d, h.1⟩) * ψ ⟨(k : ℕ) / d, h.2⟩
    else 0

private lemma singleParticleAnnih_eq_tsum_primes {x : FockSpace} (hx : x ∈ singleParticleSubspace)
    (ψ : ℕ+ → ℂ) (k : ℕ+) :
    singleParticleAnnihAction x ψ k = ∑' p : Nat.Primes, x (p : ℕ+) * ψ (k * (p : ℕ+)) := by
  rw [singleParticleAnnihAction]; symm
  refine Function.Injective.tsum_eq (f := fun r : ℕ+ ↦ x r * ψ (k * r)) prime_inj fun r hr ↦ ?_
  by_contra hnr
  have hnp : ¬ (r : ℕ).Prime := fun hp ↦ hnr ⟨⟨(r : ℕ), hp⟩, PNat.eq rfl⟩
  have h0 := (mem_particleSubspace_iff 1 x).mp hx r fun h1 ↦ hnp ((omegaTotal_eq_one_iff r).mp h1)
  exact hr (by simp [h0])

private lemma singleParticleCreate_eq_sum_primes {x : FockSpace} (hx : x ∈ singleParticleSubspace)
    (ψ : ℕ+ → ℂ) (k : ℕ+) :
    singleParticleCreateAction x ψ k =
      ∑ q ∈ primeFinset k,
        if h : ((q : ℕ+) : ℕ) ∣ (k : ℕ) then star (x (q : ℕ+)) * ψ (pnatQuot (q : ℕ+) k h)
        else 0 := by
  classical
  rw [singleParticleCreateAction, primeFinset,
    Finset.sum_image (fun _ _ _ _ h ↦ toPrime_inj h)]
  have hsub : (k : ℕ).primeFactors ⊆ (k : ℕ).divisors :=
    fun d hd ↦ Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hd, k.ne_zero⟩
  rw [← Finset.sum_subset hsub, ← Finset.sum_attach (k : ℕ).primeFactors]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp := Nat.prime_of_mem_primeFactors p.2; have hd := Nat.dvd_of_mem_primeFactors p.2
    have hq : 0 < (k : ℕ) / p.1 := Nat.div_pos (Nat.le_of_dvd k.pos hd) hp.pos
    have hd' : ((toPrime p : ℕ+) : ℕ) ∣ (k : ℕ) := hd
    simp only [hp.pos, hq, and_self, hd', ↓reduceDIte]; rfl
  · intro d hd hnp
    split_ifs with hpos
    · have hnotp : ¬ d.Prime :=
        fun hp ↦ hnp (Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_of_mem_divisors hd, k.ne_zero⟩)
      have h0 := (mem_particleSubspace_iff 1 x).mp hx ⟨d, hpos.1⟩ fun h1 ↦
        hnotp ((omegaTotal_eq_one_iff ⟨d, hpos.1⟩).mp h1)
      simp [h0]
    · rfl

private lemma singleParticleCreate_fock {x : FockSpace} (hx : x ∈ singleParticleSubspace)
    (ψ : FockSpace) (k : ℕ+) :
    singleParticleCreateAction x ψ k =
      ∑ q ∈ primeFinset k, star (x (q : ℕ+)) * genCreate (q : ℕ+) ψ k := by
  rw [singleParticleCreate_eq_sum_primes hx]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hd : ((q : ℕ+) : ℕ) ∣ (k : ℕ) := (mem_primeFinset_iff k q).mp hq
  rw [genCreate_apply]; simp only [hd, ↓reduceDIte]; rfl

private lemma summable_norm_sq_primes (x : FockSpace) :
    Summable fun p : Nat.Primes ↦ ‖x (p : ℕ+)‖ ^ 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  exact (((lp.memℓp x).summable hp).comp_injective prime_inj).congr fun _ ↦ by simp

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [show star z = starRingEnd ℂ z from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Single-particle commutator identity on basis kets: for $x \in \mathbb{H}_{\mathrm{SP}}$,
$([X, X^\dagger] |n\rangle)_k = \left(\sum_{p \nmid n} |x_p|^2\right) \delta_{k,n}$. -/
theorem lemma_commut_X (x : FockSpace) (hx : x ∈ singleParticleSubspace) (n : ℕ+) :
    (fun k : ℕ+ ↦
      singleParticleAnnihAction x (singleParticleCreateAction x (ket n)) k -
        singleParticleCreateAction x (singleParticleAnnihAction x (ket n)) k) =
      ((∑' p : Nat.Primes, if (p : ℕ) ∣ (n : ℕ) then (0 : ℝ) else ‖x (p : ℕ+)‖ ^ 2 : ℝ) : ℂ) •
        (ket n : ℕ+ → ℂ) := by
  classical
  ext k; simp only [Pi.smul_apply, smul_eq_mul, ket_apply]
  by_cases hkn : k = n
  · subst hkn; simp only [↓reduceIte, mul_one]
    have h1 : singleParticleAnnihAction x (singleParticleCreateAction x (ket k)) k =
        ∑' p : Nat.Primes, ((‖x (p : ℕ+)‖ ^ 2 : ℝ) : ℂ) := by
      rw [singleParticleAnnih_eq_tsum_primes hx]
      refine tsum_congr fun p ↦ ?_
      rw [singleParticleCreate_fock hx, Finset.sum_eq_single p]
      · rw [genCreate_ket, ket_apply]; simp only [↓reduceIte, mul_one]; exact mul_star_eq_norm_sq _
      · intro q _ hqp
        have hne : k * (p : ℕ+) ≠ k * (q : ℕ+) := fun h ↦ hqp (prime_inj (mul_left_cancel h)).symm
        simp [hne]
      · intro habs
        exact absurd ((mem_primeFinset_iff _ p).mpr (by rw [PNat.mul_coe]; exact dvd_mul_left _ _))
          habs
    have h2 : singleParticleCreateAction x (singleParticleAnnihAction x (ket k)) k =
        ∑' p : Nat.Primes, if (p : ℕ) ∣ (k : ℕ) then ((‖x (p : ℕ+)‖ ^ 2 : ℝ) : ℂ) else 0 := by
      rw [singleParticleCreate_eq_sum_primes hx, tsum_eq_sum (s := primeFinset k)]
      · refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hd : ((q : ℕ+) : ℕ) ∣ (k : ℕ) := (mem_primeFinset_iff k q).mp hq
        have hd0 : (q : ℕ) ∣ (k : ℕ) := hd
        simp only [hd, hd0, ↓reduceDIte, ↓reduceIte, singleParticleAnnih_eq_tsum_primes hx]
        rw [tsum_eq_single q]
        · rw [pnatQuot_mul (q : ℕ+) k hd, ket_apply]
          simp only [↓reduceIte, mul_one]; rw [mul_comm]; exact mul_star_eq_norm_sq _
        · intro p hpq
          have hne : pnatQuot (q : ℕ+) k hd * (p : ℕ+) ≠ k := fun h ↦
            hpq (prime_inj (mul_left_cancel (h.trans (pnatQuot_mul (q : ℕ+) k hd).symm)))
          simp [hne]
      · intro p hp
        simp [show ¬ (p : ℕ) ∣ (k : ℕ) from fun hd ↦ hp ((mem_primeFinset_iff k p).mpr hd)]
    have hs1 : Summable fun p : Nat.Primes ↦ ((‖x (p : ℕ+)‖ ^ 2 : ℝ) : ℂ) :=
      Complex.summable_ofReal.mpr (summable_norm_sq_primes x)
    have hs2 : Summable fun p : Nat.Primes ↦
        if (p : ℕ) ∣ (k : ℕ) then ((‖x (p : ℕ+)‖ ^ 2 : ℝ) : ℂ) else 0 :=
      summable_of_ne_finset_zero (s := primeFinset k) fun p hp ↦ by
        simp [show ¬ (p : ℕ) ∣ (k : ℕ) from fun hd ↦ hp ((mem_primeFinset_iff k p).mpr hd)]
    rw [h1, h2, ← hs1.tsum_sub hs2, Complex.ofReal_tsum]
    exact tsum_congr fun p ↦ by by_cases h : (p : ℕ) ∣ (k : ℕ) <;> simp [h]
  · simp only [hkn, ↓reduceIte, mul_zero, sub_eq_zero]
    have hmul_mem : ∀ p q : Nat.Primes, k * (p : ℕ+) = n * (q : ℕ+) →
        p ∈ primeFinset n ∧ q ∈ primeFinset k := fun p q heq ↦ by
      have hpq : p ≠ q := fun h ↦ hkn (mul_right_cancel (h ▸ heq))
      have hcop : Nat.Coprime (p : ℕ) (q : ℕ) :=
        (Nat.coprime_primes p.prop q.prop).mpr (fun h ↦ hpq (Subtype.ext h))
      have hv : (k : ℕ) * (p : ℕ) = (n : ℕ) * (q : ℕ) := congrArg PNat.val heq
      exact ⟨(mem_primeFinset_iff n p).mpr (hcop.dvd_of_dvd_mul_right ⟨(k : ℕ), by linarith⟩),
        (mem_primeFinset_iff k q).mpr (hcop.symm.dvd_of_dvd_mul_right ⟨(n : ℕ), by linarith⟩)⟩
    have hlhs : singleParticleAnnihAction x (singleParticleCreateAction x (ket n)) k =
        ∑ p ∈ primeFinset n, ∑ q ∈ primeFinset k,
          x (p : ℕ+) * (star (x (q : ℕ+)) * ket (n * (q : ℕ+)) (k * (p : ℕ+))) := by
      rw [singleParticleAnnih_eq_tsum_primes hx, tsum_eq_sum (s := primeFinset n)]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [singleParticleCreate_fock hx, Finset.mul_sum]
        have hsub : primeFinset k ⊆ primeFinset (k * (p : ℕ+)) := fun q hq ↦
          (mem_primeFinset_iff _ q).mpr (dvd_mul_of_dvd_left ((mem_primeFinset_iff k q).mp hq) _)
        rw [← Finset.sum_subset hsub]
        · exact Finset.sum_congr rfl fun _ _ ↦ by simp
        · intro q _ hqk
          have hne : k * (p : ℕ+) ≠ n * (q : ℕ+) := fun h ↦ hqk (hmul_mem p q h).2
          simp [hne]
      · intro p hp
        rw [singleParticleCreate_fock hx, Finset.sum_eq_zero, mul_zero]
        intro q _
        have hne : k * (p : ℕ+) ≠ n * (q : ℕ+) := fun h ↦ hp (hmul_mem p q h).1
        simp [hne]
    have hrhs : singleParticleCreateAction x (singleParticleAnnihAction x (ket n)) k =
        ∑ q ∈ primeFinset k, ∑ p ∈ primeFinset n,
          star (x (q : ℕ+)) * (x (p : ℕ+) * ket (n * (q : ℕ+)) (k * (p : ℕ+))) := by
      rw [singleParticleCreate_eq_sum_primes hx]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hd : ((q : ℕ+) : ℕ) ∣ (k : ℕ) := (mem_primeFinset_iff k q).mp hq
      have hiff : ∀ p : Nat.Primes,
          pnatQuot (q : ℕ+) k hd * (p : ℕ+) = n ↔ k * (p : ℕ+) = n * (q : ℕ+) := fun p ↦
        ⟨fun h ↦ by
            calc k * (p : ℕ+) = pnatQuot (q : ℕ+) k hd * (q : ℕ+) * (p : ℕ+) := by
                  rw [pnatQuot_mul]
              _ = pnatQuot (q : ℕ+) k hd * (p : ℕ+) * (q : ℕ+) := by ring
              _ = n * (q : ℕ+) := by rw [h],
          fun h ↦ mul_right_cancel (b := (q : ℕ+)) (by
            calc pnatQuot (q : ℕ+) k hd * (p : ℕ+) * (q : ℕ+)
                = pnatQuot (q : ℕ+) k hd * (q : ℕ+) * (p : ℕ+) := by ring
              _ = k * (p : ℕ+) := by rw [pnatQuot_mul]
              _ = n * (q : ℕ+) := h)⟩
      simp only [hd, ↓reduceDIte, singleParticleAnnih_eq_tsum_primes hx]
      rw [tsum_eq_sum (s := primeFinset n), Finset.mul_sum]
      · exact Finset.sum_congr rfl fun p _ ↦ by simp only [ket_apply, hiff p]
      · intro p hp
        have hne : pnatQuot (q : ℕ+) k hd * (p : ℕ+) ≠ n := fun h ↦
          hp (hmul_mem p q ((hiff p).mp h)).1
        simp [hne]
    rw [hlhs, hrhs, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact $0^{a_p(n)}$ coefficient identity matching $\sum_p |x_p|^2 0^{a_p(n)}$. -/
theorem lemma_commut_X_coeff_eq_pow_zero (x : FockSpace) (n : ℕ+) :
    (∑' p : Nat.Primes, if (p : ℕ) ∣ (n : ℕ) then (0 : ℝ) else ‖x (p : ℕ+)‖ ^ 2) =
      ∑' p : Nat.Primes, ‖x (p : ℕ+)‖ ^ 2 * (0 : ℝ) ^ ((n : ℕ).factorization p) := by
  refine tsum_congr fun p ↦ ?_
  by_cases h : (p : ℕ) ∣ (n : ℕ)
  · have hpos : (n : ℕ).factorization p ≠ 0 :=
      Nat.pos_iff_ne_zero.mp ((Nat.Prime.dvd_iff_one_le_factorization p.prop n.ne_zero).mp h)
    simp [h, zero_pow hpos]
  · have h0 : (n : ℕ).factorization p = 0 := by
      by_contra hne; exact h (Nat.dvd_of_factorization_pos hne)
    simp [h, h0]

/-- Bounded single-particle generalized annihilation operator
$X = \sum_p x_p \hat{b}_p \in \mathcal{B}(\mathbb{H}^\odot)$ (convergent in operator norm when
$\sum_p |x_p| < \infty$). -/
noncomputable def singleParticleOp (x : FockSpace) : FockSpace →L[ℂ] FockSpace :=
  ∑' p : Nat.Primes, x (p : ℕ+) • genAnnih (p : ℕ+)

private lemma fock_clm_ext {A B : FockSpace →L[ℂ] FockSpace}
    (h : ∀ n : ℕ+, A (ket n) = B (ket n)) : A = B := by
  ext ψ : 1
  have hA : HasSum (fun n : ℕ+ ↦ ψ n • A (ket n)) (A ψ) := by
    simpa [map_smul] using (hasSum_ket_repr ψ).mapL A
  have hB : HasSum (fun n : ℕ+ ↦ ψ n • B (ket n)) (B ψ) := by
    simpa [map_smul] using (hasSum_ket_repr ψ).mapL B
  simp_rw [h] at hA; exact hA.unique hB

/-- Bounded-operator version of Lemma 2: if $x \in \mathbb{H}_{\mathrm{SP}}$ satisfies
$\sum_p |x_p| < \infty$, then $[X, X^\dagger] = \sum_p |x_p|^2 \pi_p$ in
$\mathcal{B}(\mathbb{H}^\odot)$. -/
theorem lemma_commut_X_bounded (x : FockSpace) (hx : x ∈ singleParticleSubspace)
    (hx1 : Summable fun p : Nat.Primes ↦ ‖x (p : ℕ+)‖) :
    singleParticleOp x ∘L (singleParticleOp x).adjoint -
        (singleParticleOp x).adjoint ∘L singleParticleOp x =
      ∑' p : Nat.Primes, ((‖x (p : ℕ+)‖ ^ 2 : ℝ) : ℂ) • genNotDivProj p := by
  have hsum_op : Summable fun p : Nat.Primes ↦ x (p : ℕ+) • genAnnih (p : ℕ+) :=
    Summable.of_norm (by simpa [norm_smul, norm_genAnnih] using hx1)
  have hsum_adj : Summable fun p : Nat.Primes ↦ star (x (p : ℕ+)) • genCreate (p : ℕ+) :=
    Summable.of_norm (by simpa [norm_smul, norm_genCreate] using hx1)
  have hsum_proj : Summable fun p : Nat.Primes ↦
      ((‖x (p : ℕ+)‖ ^ 2 : ℝ) : ℂ) • genNotDivProj p := by
    refine Summable.of_norm_bounded ((summable_norm_sq_primes x).mul_left 2) fun p ↦ ?_
    have hpi : ‖genNotDivProj p‖ ≤ 2 :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ by
        have hdef : genNotDivProj p ψ = ψ - (genCreate (p : ℕ+) ∘L genAnnih (p : ℕ+)) ψ := rfl
        have h1 := norm_sub_le ψ ((genCreate (p : ℕ+) ∘L genAnnih (p : ℕ+)) ψ)
        have h2 : ‖(genCreate (p : ℕ+) ∘L genAnnih (p : ℕ+)) ψ‖ ≤ ‖ψ‖ := by
          rw [ContinuousLinearMap.comp_apply, norm_genCreate_apply]
          simpa [norm_genAnnih] using ContinuousLinearMap.le_opNorm (genAnnih (p : ℕ+)) ψ
        rw [hdef]; linarith
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg ‖x (p : ℕ+)‖]
  have hadj : (singleParticleOp x).adjoint =
      ∑' p : Nat.Primes, star (x (p : ℕ+)) • genCreate (p : ℕ+) := by
    let adjHom : (FockSpace →L[ℂ] FockSpace) →+ (FockSpace →L[ℂ] FockSpace) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := FockSpace)
        (F := FockSpace)).toLinearMap.toAddMonoidHom
    have hhs := hsum_op.hasSum.map adjHom (LinearIsometryEquiv.continuous _)
    rw [singleParticleOp]
    change adjHom (∑' p : Nat.Primes, x (p : ℕ+) • genAnnih (p : ℕ+)) = _
    rw [← hhs.tsum_eq]
    exact tsum_congr fun p ↦ by simp [adjHom, map_smulₛₗ, genAnnih_adjoint]
  have hX_eval : ∀ ψ : FockSpace, ∀ k : ℕ+,
      singleParticleOp x ψ k = singleParticleAnnihAction x ψ k := fun ψ k ↦ by
    let ev := (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 k).comp (ContinuousLinearMap.apply ℂ FockSpace ψ)
    rw [singleParticleOp]
    change ev (∑' p : Nat.Primes, x (p : ℕ+) • genAnnih (p : ℕ+)) = _
    rw [← (hsum_op.hasSum.mapL ev).tsum_eq, singleParticleAnnih_eq_tsum_primes hx]
    exact tsum_congr fun p ↦ by simp [ev, evalCLM_apply]
  have hXdag_eval : ∀ ψ : FockSpace, ∀ k : ℕ+,
      (singleParticleOp x).adjoint ψ k = singleParticleCreateAction x ψ k := fun ψ k ↦ by
    let ev := (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 k).comp (ContinuousLinearMap.apply ℂ FockSpace ψ)
    rw [hadj]
    change ev (∑' p : Nat.Primes, star (x (p : ℕ+)) • genCreate (p : ℕ+)) = _
    rw [← (hsum_adj.hasSum.mapL ev).tsum_eq, singleParticleCreate_fock hx,
      tsum_eq_sum (s := primeFinset k)]
    · exact Finset.sum_congr rfl fun p _ ↦ by simp [ev, evalCLM_apply]
    · intro p hp
      have hnd : ¬ ((p : ℕ+) : ℕ) ∣ (k : ℕ) := fun hd ↦ hp ((mem_primeFinset_iff k p).mpr hd)
      simp [ev, evalCLM_apply, genCreate_apply_of_not_dvd (p : ℕ+) ψ k hnd]
  refine fock_clm_ext fun n ↦ ?_
  ext k
  have h1 : (singleParticleOp x ((singleParticleOp x).adjoint (ket n))) k =
      singleParticleAnnihAction x (singleParticleCreateAction x (ket n)) k := by
    rw [hX_eval]; exact tsum_congr fun r ↦ by rw [hXdag_eval]
  have h2 : ((singleParticleOp x).adjoint (singleParticleOp x (ket n))) k =
      singleParticleCreateAction x (singleParticleAnnihAction x (ket n)) k := by
    rw [hXdag_eval, singleParticleCreateAction, singleParticleCreateAction]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with hpos
    · congr 1; exact hX_eval (ket n) ⟨(k : ℕ) / d, hpos.2⟩
    · rfl
  let ev := (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 k).comp
    (ContinuousLinearMap.apply ℂ FockSpace (ket n))
  have hrhs : (∑' p : Nat.Primes, ((‖x (p : ℕ+)‖ ^ 2 : ℝ) : ℂ) • genNotDivProj p) (ket n) k =
      ((∑' p : Nat.Primes, if (p : ℕ) ∣ (n : ℕ) then (0 : ℝ) else ‖x (p : ℕ+)‖ ^ 2 : ℝ) : ℂ) *
        ket n k := by
    change ev (∑' p : Nat.Primes, ((‖x (p : ℕ+)‖ ^ 2 : ℝ) : ℂ) • genNotDivProj p) = _
    rw [← (hsum_proj.hasSum.mapL ev).tsum_eq, Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun p ↦ ?_
    have hev : ev (((‖x (p : ℕ+)‖ ^ 2 : ℝ) : ℂ) • genNotDivProj p) =
        ((‖x (p : ℕ+)‖ ^ 2 : ℝ) : ℂ) * genNotDivProj p (ket n) k := by simp [ev, evalCLM_apply]
    rw [hev, genNotDivProj_ket]; by_cases h : (p : ℕ) ∣ (n : ℕ) <;> simp [h]
  change (singleParticleOp x ((singleParticleOp x).adjoint (ket n))) k -
      ((singleParticleOp x).adjoint (singleParticleOp x (ket n))) k = _
  rw [h1, h2, hrhs]; simpa using congrFun (lemma_commut_X x hx n) k


end Papers.arxiv_2609_21438
