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

public import Papers.arxiv_2609_21438.GenBoson

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Gen-Boson Transform, Dirichlet Convolution, and Fixed-Particle Nonlinear Dynamics

This module formalizes Sections 3.5 and 3.6 of J. Fransson and A. P. Sowa: the sequence-level
Dirichlet convolution (symmetric product) $\odot$, adjoint gen-boson multiplication
$\mathcal{B}_x$, cubic nonlinearity $\mathcal{B}_x \mathcal{B}_x^\dagger x$, fixed
particle-number identities, explicit two-site entanglement generation, Euler-product
factorization across prime sectors, and the single-prime cubic Szegő reduction.

## Main declarations

- `dirichletProd`, `dirichletAdjMul`, `cubicNonlinSeq`, `dirichletProd_comm`,
  `dirichletProd_assoc`, `dirichletProd_eq_tsum_genCreate_apply`,
  `dirichletProd_eq_tsum_genCreate`, `dirichletProd_ket_one`, `dirichletProd_ket`:
  symmetric product and gen-boson transform.
- `dirichletAdjMul_self_of_particleSubspace`,
  `dirichletProd_dirichletAdjMul_self_of_particleSubspace`,
  `cubicNonlinSeq_mem_particleSubspace`: fixed particle-number preservation and trivial ordering.
- `cubicNonlinSeq_two_site_example`, `two_site_entanglement_generation`: explicit two-site
  entanglement generation under $\mathcal{B}_\psi \mathcal{B}_\psi^\dagger |\psi\rangle$.
- `eulerProd`, `szegoCubic`, `dirichletProd_eulerProd`, `cubicNonlinSeq_eulerProd`,
  `cubicNonlinSeq_single_prime`, `cubicNonlinSeq_single_prime_off`: Euler-product factorization
  and single-prime cubic Szegő reduction.

## Source correspondence

Formalizes Sections 3.5 and 3.6 of J. Fransson and A. P. Sowa, *Entanglement-Inducing Quantum
Markov Processes*, `arXiv:2609.21438v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21438

open scoped InnerProductSpace BigOperators

private lemma prime_val_eq (p : Nat.Primes) : ((p : ℕ+) : ℕ) = (p : ℕ) := rfl

private lemma evalCLM_apply (k : ℕ+) (ψ : FockSpace) :
    lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 k ψ = ψ k := rfl

private lemma tsum_zero_of_forall {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {f : α → β} (h : ∀ a, f a = 0) : ∑' a, f a = 0 := by simp [h]

/-! ### Section 1: Dirichlet Convolution, Gen-Boson Transform, and Fixed-Particle Subspaces -/


/-- Sequence-level Dirichlet convolution (symmetric product)
$(x \odot y)_r = \sum_{d \mid r} x_d y_{r/d}$. -/
def dirichletProd (x y : ℕ+ → ℂ) (r : ℕ+) : ℂ :=
  ∑ d ∈ (r : ℕ).divisors,
    if h : 0 < d ∧ 0 < (r : ℕ) / d then x ⟨d, h.1⟩ * y ⟨(r : ℕ) / d, h.2⟩ else 0

theorem dirichletProd_def (x y : ℕ+ → ℂ) (r : ℕ+) :
    dirichletProd x y r =
      ∑ d ∈ (r : ℕ).divisors,
        if h : 0 < d ∧ 0 < (r : ℕ) / d then x ⟨d, h.1⟩ * y ⟨(r : ℕ) / d, h.2⟩ else 0 := by rfl

/-- Sequence-level adjoint gen-boson multiplication
$(\mathcal{B}_x y)_n = \sum_{r \in \mathbb{N}^+} \overline{x_r} y_{rn}$. -/
noncomputable def dirichletAdjMul (x y : ℕ+ → ℂ) (n : ℕ+) : ℂ :=
  ∑' r : ℕ+, star (x r) * y (r * n)

theorem dirichletAdjMul_def (x y : ℕ+ → ℂ) (n : ℕ+) :
    dirichletAdjMul x y n = ∑' r : ℕ+, star (x r) * y (r * n) := by rfl

/-- Sequence-level cubic nonlinearity $\mathcal{B}_x \mathcal{B}_x^\dagger x = X^\dagger X x$. -/
noncomputable def cubicNonlinSeq (x : ℕ+ → ℂ) : ℕ+ → ℂ :=
  dirichletAdjMul x (dirichletProd x x)

theorem cubicNonlinSeq_def (x : ℕ+ → ℂ) (n : ℕ+) :
    cubicNonlinSeq x n = dirichletAdjMul x (dirichletProd x x) n := by rfl

private def toArith (x : ℕ+ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if h : 0 < n then x ⟨n, h⟩ else 0, by simp⟩

private lemma dirichletProd_eq_arith_mul (x y : ℕ+ → ℂ) (r : ℕ+) :
    dirichletProd x y r = (toArith x * toArith y) (r : ℕ) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun a b ↦ toArith x a * toArith y b), dirichletProd]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdvd := Nat.dvd_of_mem_divisors hd
  have h1 : 0 < d := Nat.pos_of_dvd_of_pos hdvd r.pos
  have h2 : 0 < (r : ℕ) / d := Nat.div_pos (Nat.le_of_dvd r.pos hdvd) h1
  simp [toArith, h1, h2]

/-- Dirichlet product is commutative: $x \odot y = y \odot x$. -/
theorem dirichletProd_comm (x y : ℕ+ → ℂ) : dirichletProd x y = dirichletProd y x := by
  ext r; rw [dirichletProd_eq_arith_mul, dirichletProd_eq_arith_mul, mul_comm]

/-- Dirichlet product is associative: $(x \odot y) \odot z = x \odot (y \odot z)$. -/
theorem dirichletProd_assoc (x y z : ℕ+ → ℂ) :
    dirichletProd (dirichletProd x y) z = dirichletProd x (dirichletProd y z) := by
  ext r
  have hto : ∀ u v : ℕ+ → ℂ, toArith (dirichletProd u v) = toArith u * toArith v := fun u v ↦ by
    ext n; by_cases hn : 0 < n
    · simpa [toArith, hn] using dirichletProd_eq_arith_mul u v ⟨n, hn⟩
    · simp [Nat.eq_zero_of_not_pos hn, toArith]
  rw [dirichletProd_eq_arith_mul, dirichletProd_eq_arith_mul, hto, hto, mul_assoc]

private def toDiv {r : ℕ+} (d : {m // m ∈ (r : ℕ).divisors}) : ℕ+ :=
  ⟨d.1, Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors d.2) r.pos⟩

private lemma toDiv_inj {r : ℕ+} : Function.Injective (toDiv (r := r)) :=
  fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)

/-- Pointwise expansion of the gen-boson transform:
$(x \odot \psi)_r = \sum_{n \in \mathbb{N}^+} x_n (\hat{b}_n^\dagger \psi)_r$. -/
theorem dirichletProd_eq_tsum_genCreate_apply (x : ℕ+ → ℂ) (ψ : FockSpace) (r : ℕ+) :
    dirichletProd x ψ r = ∑' n : ℕ+, x n * genCreate n ψ r := by
  classical
  let S : Finset ℕ+ := (r : ℕ).divisors.attach.image toDiv
  rw [tsum_eq_sum (s := S)]
  · dsimp only [S]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ toDiv_inj h), dirichletProd,
      ← Finset.sum_attach (r : ℕ).divisors]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hdvd := Nat.dvd_of_mem_divisors d.2
    have h1 : 0 < d.1 := Nat.pos_of_dvd_of_pos hdvd r.pos
    have h2 : 0 < (r : ℕ) / d.1 := Nat.div_pos (Nat.le_of_dvd r.pos hdvd) h1
    have hdvd' : (toDiv d : ℕ) ∣ (r : ℕ) := hdvd
    rw [genCreate_apply]; simp only [h1, h2, and_self, hdvd', ↓reduceDIte]; rfl
  · intro n hn
    have hnd : ¬ (n : ℕ) ∣ (r : ℕ) := fun hd ↦ hn (Finset.mem_image.mpr
      ⟨⟨(n : ℕ), Nat.mem_divisors.mpr ⟨hd, r.ne_zero⟩⟩, Finset.mem_attach _ _, PNat.eq rfl⟩)
    simp [genCreate_apply_of_not_dvd n ψ r hnd]

/-- When $\sum_n |x_n| < \infty$, $\mathcal{B}_x^\dagger \psi = \sum_n x_n \hat{b}_n^\dagger \psi$
converges in `FockSpace` and has coordinates `dirichletProd x ψ`. -/
theorem dirichletProd_eq_tsum_genCreate (x : ℕ+ → ℂ) (hx : Summable fun n : ℕ+ ↦ ‖x n‖)
    (ψ : FockSpace) (r : ℕ+) :
    dirichletProd x ψ r = (∑' n : ℕ+, x n • genCreate n ψ) r := by
  have hsum : Summable fun n : ℕ+ ↦ x n • genCreate n ψ :=
    Summable.of_norm (by simpa [norm_smul, norm_genCreate_apply] using hx.mul_right ‖ψ‖)
  rw [dirichletProd_eq_tsum_genCreate_apply]
  change _ = lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 r (∑' n : ℕ+, x n • genCreate n ψ)
  rw [← (hsum.hasSum.mapL (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 r)).tsum_eq]
  exact tsum_congr fun n ↦ by simp [evalCLM_apply]

/-- Action of the gen-boson transform on the vacuum:
$\mathcal{B}_\psi^\dagger |1\rangle = |\psi\rangle$. -/
theorem dirichletProd_ket_one (x : ℕ+ → ℂ) : dirichletProd x (ket 1) = x := by
  ext r; rw [dirichletProd_eq_tsum_genCreate_apply, tsum_eq_single r]
  · simp
  · intro n hnr; simp [Ne.symm hnr]

/-- On basis kets, $|m\rangle \odot |n\rangle = |mn\rangle$. -/
theorem dirichletProd_ket (m n : ℕ+) : dirichletProd (ket m) (ket n) = (ket (m * n) : ℕ+ → ℂ) := by
  ext r; rw [dirichletProd_eq_tsum_genCreate_apply, tsum_eq_single m]
  · simp [mul_comm]
  · intro k hkm; simp [hkm]

/-- In a fixed particle-number subspace $\mathbb{H}_{\mathrm{SP}}^{\odot N}$,
$\mathcal{B}_\psi |\psi\rangle = \|\psi\|^2 |1\rangle$. -/
theorem dirichletAdjMul_self_of_particleSubspace {N : ℕ} {ψ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) :
    dirichletAdjMul ψ ψ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) • (ket 1 : ℕ+ → ℂ) := by
  rw [mem_particleSubspace_iff] at hψ
  ext n
  by_cases hn : n = 1
  · subst hn
    have hinner : ⟪ψ, ψ⟫_ℂ = ∑' r : ℕ+, star (ψ r) * ψ r := by
      rw [lp.inner_eq_tsum]; exact tsum_congr fun r ↦ by rw [RCLike.inner_apply, mul_comm]; rfl
    simp only [dirichletAdjMul, mul_one, Pi.smul_apply, ket_apply, ↓reduceIte, smul_eq_mul]
    rw [← hinner, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  · simp only [dirichletAdjMul, Pi.smul_apply, ket_apply, hn, ↓reduceIte, smul_eq_mul, mul_zero]
    refine tsum_zero_of_forall fun r ↦ ?_
    have hnpos : omegaTotal n ≠ 0 := fun h0 ↦ hn ((omegaTotal_eq_zero_iff n).mp h0)
    by_cases hr : omegaTotal r = N
    · simp [hψ (r * n) (by rw [omegaTotal_mul, hr]; omega)]
    · simp [hψ r hr]

/-- Trivial ordering identity in fixed particle-number subspaces: for normalized
$\psi \in \mathbb{H}_{\mathrm{SP}}^{\odot N}$,
$\mathcal{B}_\psi^\dagger \mathcal{B}_\psi |\psi\rangle = |\psi\rangle$. -/
theorem dirichletProd_dirichletAdjMul_self_of_particleSubspace {N : ℕ} {ψ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hnorm : ‖ψ‖ = 1) :
    dirichletProd ψ (dirichletAdjMul ψ ψ) = (ψ : ℕ+ → ℂ) := by
  rw [dirichletAdjMul_self_of_particleSubspace hψ, hnorm]; simpa using dirichletProd_ket_one ψ

/-- The cubic nonlinearity $\mathcal{B}_\psi \mathcal{B}_\psi^\dagger |\psi\rangle$ preserves
each fixed particle-number subspace $\mathbb{H}_{\mathrm{SP}}^{\odot N}$. -/
theorem cubicNonlinSeq_mem_particleSubspace {N : ℕ} {ψ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) {n : ℕ+} (hn : omegaTotal n ≠ N) :
    cubicNonlinSeq ψ n = 0 := by
  rw [mem_particleSubspace_iff] at hψ
  rw [cubicNonlinSeq, dirichletAdjMul]
  refine tsum_zero_of_forall fun r ↦ ?_
  by_cases hr : omegaTotal r = N
  · have h2 : dirichletProd ψ ψ (r * n) = 0 := by
      rw [dirichletProd]; refine Finset.sum_eq_zero fun d hd ↦ ?_
      split_ifs with hpos
      · let a : ℕ+ := ⟨d, hpos.1⟩
        let b : ℕ+ := ⟨((r * n : ℕ+) : ℕ) / d, hpos.2⟩
        have hmul : a * b = r * n := PNat.eq (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd))
        have hom : omegaTotal a + omegaTotal b = N + omegaTotal n := by
          rw [← omegaTotal_mul, hmul, omegaTotal_mul, hr]
        change ψ a * ψ b = 0
        by_cases hdN : omegaTotal a = N
        · rw [hψ b (by omega), mul_zero]
        · rw [hψ a hdN, zero_mul]
      · rfl
    simp [h2]
  · simp [hψ r hr]

private lemma dirichletProd_add_left (x₁ x₂ y : ℕ+ → ℂ) :
    dirichletProd (x₁ + x₂) y = dirichletProd x₁ y + dirichletProd x₂ y := by
  ext r; simp only [dirichletProd, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs with hpos
  · exact add_mul (x₁ ⟨d, hpos.1⟩) (x₂ ⟨d, hpos.1⟩) (y ⟨(r : ℕ) / d, hpos.2⟩)
  · ring

private lemma dirichletProd_add_right (x y₁ y₂ : ℕ+ → ℂ) :
    dirichletProd x (y₁ + y₂) = dirichletProd x y₁ + dirichletProd x y₂ := by
  rw [dirichletProd_comm, dirichletProd_add_left, dirichletProd_comm, dirichletProd_comm y₂]

private lemma dirichletProd_smul_left (c : ℂ) (x y : ℕ+ → ℂ) :
    dirichletProd (c • x) y = c • dirichletProd x y := by
  ext r; simp only [dirichletProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs with hpos
  · exact mul_assoc c (x ⟨d, hpos.1⟩) (y ⟨(r : ℕ) / d, hpos.2⟩)
  · ring

private lemma dirichletProd_smul_right (c : ℂ) (x y : ℕ+ → ℂ) :
    dirichletProd x (c • y) = c • dirichletProd x y := by
  rw [dirichletProd_comm, dirichletProd_smul_left, dirichletProd_comm]

private lemma prime_pow_mul_eq_iff {p q : Nat.Primes} (hpq : p ≠ q) {a b c d : ℕ} {n : ℕ+} :
    (p : ℕ+) ^ a * (q : ℕ+) ^ b * n = (p : ℕ+) ^ c * (q : ℕ+) ^ d ↔
      a ≤ c ∧ b ≤ d ∧ n = (p : ℕ+) ^ (c - a) * (q : ℕ+) ^ (d - b) := by
  have hval : (p : ℕ) ≠ (q : ℕ) := fun h ↦ hpq (Subtype.ext h)
  constructor
  · intro h
    have hv := congrArg PNat.val h
    have hfp := congrArg (fun m : ℕ ↦ m.factorization p) hv
    have hfq := congrArg (fun m : ℕ ↦ m.factorization q) hv
    simp only [PNat.mul_coe, PNat.pow_coe, prime_val_eq,
      Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ p.prop.ne_zero)
        (pow_ne_zero _ q.prop.ne_zero)) n.ne_zero,
      Nat.factorization_mul (pow_ne_zero _ p.prop.ne_zero) (pow_ne_zero _ q.prop.ne_zero),
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      p.prop.factorization, q.prop.factorization, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hval, Finsupp.single_eq_of_ne hval.symm, mul_one, mul_zero,
      add_zero, zero_add] at hfp hfq
    refine ⟨by omega, by omega, mul_left_cancel (a := (p : ℕ+) ^ a * (q : ℕ+) ^ b) ?_⟩
    calc (p : ℕ+) ^ a * (q : ℕ+) ^ b * n = (p : ℕ+) ^ c * (q : ℕ+) ^ d := h
      _ = (p : ℕ+) ^ (a + (c - a)) * (q : ℕ+) ^ (b + (d - b)) := by
          rw [Nat.add_sub_of_le (by omega), Nat.add_sub_of_le (by omega)]
      _ = (p : ℕ+) ^ a * (q : ℕ+) ^ b * ((p : ℕ+) ^ (c - a) * (q : ℕ+) ^ (d - b)) := by
          rw [pow_add, pow_add]; ring
  · rintro ⟨ha, hb, rfl⟩
    calc (p : ℕ+) ^ a * (q : ℕ+) ^ b * ((p : ℕ+) ^ (c - a) * (q : ℕ+) ^ (d - b))
        = (p : ℕ+) ^ (a + (c - a)) * (q : ℕ+) ^ (b + (d - b)) := by rw [pow_add, pow_add]; ring
      _ = (p : ℕ+) ^ c * (q : ℕ+) ^ d := by rw [Nat.add_sub_of_le ha, Nat.add_sub_of_le hb]

private lemma prime_pow_pair_eq_iff {p q : Nat.Primes} (hpq : p ≠ q) {a b c d : ℕ} :
    (p : ℕ+) ^ a * (q : ℕ+) ^ b = (p : ℕ+) ^ c * (q : ℕ+) ^ d ↔ a = c ∧ b = d :=
  ⟨fun h ↦ by
    have h1 := (prime_pow_mul_eq_iff hpq (n := 1)).mp (by simpa using h)
    have h2 := (prime_pow_mul_eq_iff hpq (n := 1)).mp (by simpa using h.symm)
    omega, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

/-- Explicit two-site entanglement-generation computation: for distinct primes $p \ne q$ and
$|\psi\rangle = |p^2\rangle + 2|pq\rangle + |q^2\rangle$,
$\mathcal{B}_\psi \mathcal{B}_\psi^\dagger |\psi\rangle =
15|p^2\rangle + 20|pq\rangle + 15|q^2\rangle$. -/
theorem cubicNonlinSeq_two_site_example {p q : Nat.Primes} (hpq : p ≠ q) :
    let ψ : FockSpace :=
      ket ((p : ℕ+) ^ 2) + (2 : ℂ) • ket ((p : ℕ+) * (q : ℕ+)) + ket ((q : ℕ+) ^ 2)
    cubicNonlinSeq ψ =
      (((15 : ℂ) • ket ((p : ℕ+) ^ 2) + (20 : ℂ) • ket ((p : ℕ+) * (q : ℕ+)) +
        (15 : ℂ) • ket ((q : ℕ+) ^ 2) : FockSpace) : ℕ+ → ℂ) := by
  intro ψ; let v : ℕ → ℕ → ℕ+ := fun a b ↦ (p : ℕ+) ^ a * (q : ℕ+) ^ b
  have hv_mul : ∀ a b c d, v a b * v c d = v (a + c) (b + d) := fun _ _ _ _ ↦ by
    simp only [v, pow_add]; ring
  have hveq : ∀ a b c d, v a b = v c d ↔ a = c ∧ b = d := fun _ _ _ _ ↦ prime_pow_pair_eq_iff hpq
  have hv_ket : ∀ a b c d n, ket (v c d) (v a b * n) =
      if a ≤ c ∧ b ≤ d ∧ n = v (c - a) (d - b) then 1 else 0 := fun _ _ _ _ _ ↦ by
    simp only [ket_apply, v, prime_pow_mul_eq_iff hpq]
  have hv20 : (p : ℕ+) ^ 2 = v 2 0 := by simp [v]
  have hv11 : (p : ℕ+) * (q : ℕ+) = v 1 1 := by simp [v]
  have hv02 : (q : ℕ+) ^ 2 = v 0 2 := by simp [v]
  have hψ_fn : (ψ : ℕ+ → ℂ) =
      (ket (v 2 0) : ℕ+ → ℂ) + (2 : ℂ) • (ket (v 1 1) : ℕ+ → ℂ) + (ket (v 0 2) : ℕ+ → ℂ) := by
    simp [ψ, v]; rfl
  have hsq : dirichletProd ψ ψ =
      (ket (v 4 0) : ℕ+ → ℂ) + (4 : ℂ) • (ket (v 3 1) : ℕ+ → ℂ) +
        (6 : ℂ) • (ket (v 2 2) : ℕ+ → ℂ) + (4 : ℂ) • (ket (v 1 3) : ℕ+ → ℂ) +
        (ket (v 0 4) : ℕ+ → ℂ) := by
    rw [hψ_fn]; simp only [dirichletProd_add_left, dirichletProd_add_right, dirichletProd_smul_left,
      dirichletProd_smul_right, dirichletProd_ket, hv_mul]
    ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  ext n
  rw [cubicNonlinSeq, dirichletAdjMul, tsum_eq_sum (s := ({v 2 0, v 1 1, v 0 2} : Finset ℕ+))]
  · rw [Finset.sum_insert (by simp [hveq]), Finset.sum_insert (by simp [hveq]),
      Finset.sum_singleton]
    have hψ1 : ψ (v 2 0) = 1 := by simp [congrFun hψ_fn (v 2 0), hveq]
    have hψ2 : ψ (v 1 1) = 2 := by simp [congrFun hψ_fn (v 1 1), hveq]
    have hψ3 : ψ (v 0 2) = 1 := by simp [congrFun hψ_fn (v 0 2), hveq]
    rw [hψ1, hψ2, hψ3, hsq, hv20, hv11, hv02]
    change star (1 : ℂ) * _ + (star (2 : ℂ) * _ + star (1 : ℂ) * _) =
      (15 : ℂ) * ket (v 2 0) n + (20 : ℂ) * ket (v 1 1) n + (15 : ℂ) * ket (v 0 2) n
    simp only [star_one, one_mul, star_ofNat, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv_ket,
      ket_apply]
    by_cases h1 : n = v 2 0
    · subst h1; simp [hveq]; norm_num
    · by_cases h2 : n = v 1 1
      · subst h2; simp [hveq]; norm_num
      · by_cases h3 : n = v 0 2
        · subst h3; simp [hveq]; norm_num
        · simp [h1, h2, h3]
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    have h0 : ψ r = 0 := by simp [congrFun hψ_fn r, hr.1, hr.2.1, hr.2.2]
    simp [h0]

/-- Entanglement generation: $|\psi\rangle = (|p\rangle + |q\rangle)^{\odot 2}$ satisfies
$B^2 = 4AC$, whereas $\mathcal{B}_\psi \mathcal{B}_\psi^\dagger |\psi\rangle$ violates $B^2 = 4AC$
and cannot be written as $(\alpha |p\rangle + \beta |q\rangle)^{\odot 2}$. -/
theorem two_site_entanglement_generation {p q : Nat.Primes} (hpq : p ≠ q) :
    let ψ : FockSpace :=
      ket ((p : ℕ+) ^ 2) + (2 : ℂ) • ket ((p : ℕ+) * (q : ℕ+)) + ket ((q : ℕ+) ^ 2)
    (ψ : ℕ+ → ℂ) = dirichletProd ((ket (p : ℕ+) + ket (q : ℕ+) : FockSpace) : ℕ+ → ℂ)
        ((ket (p : ℕ+) + ket (q : ℕ+) : FockSpace) : ℕ+ → ℂ) ∧
      (ψ ((p : ℕ+) * (q : ℕ+))) ^ 2 = 4 * ψ ((p : ℕ+) ^ 2) * ψ ((q : ℕ+) ^ 2) ∧
      (cubicNonlinSeq ψ ((p : ℕ+) * (q : ℕ+))) ^ 2 ≠
        4 * cubicNonlinSeq ψ ((p : ℕ+) ^ 2) * cubicNonlinSeq ψ ((q : ℕ+) ^ 2) ∧
      ¬ ∃ α β : ℂ, cubicNonlinSeq ψ =
        dirichletProd ((α • ket (p : ℕ+) + β • ket (q : ℕ+) : FockSpace) : ℕ+ → ℂ)
          ((α • ket (p : ℕ+) + β • ket (q : ℕ+) : FockSpace) : ℕ+ → ℂ) := by
  intro ψ; let v : ℕ → ℕ → ℕ+ := fun a b ↦ (p : ℕ+) ^ a * (q : ℕ+) ^ b
  have hveq : ∀ a b c d, v a b = v c d ↔ a = c ∧ b = d := fun _ _ _ _ ↦ prime_pow_pair_eq_iff hpq
  have hsym : ∀ α β : ℂ,
      dirichletProd ((α • ket (p : ℕ+) + β • ket (q : ℕ+) : FockSpace) : ℕ+ → ℂ)
        ((α • ket (p : ℕ+) + β • ket (q : ℕ+) : FockSpace) : ℕ+ → ℂ) =
        (((α ^ 2) • ket ((p : ℕ+) ^ 2) + (2 * α * β) • ket ((p : ℕ+) * (q : ℕ+)) +
          (β ^ 2) • ket ((q : ℕ+) ^ 2) : FockSpace) : ℕ+ → ℂ) := fun α β ↦ by
    have hfn : ((α • ket (p : ℕ+) + β • ket (q : ℕ+) : FockSpace) : ℕ+ → ℂ) =
        α • (ket (p : ℕ+) : ℕ+ → ℂ) + β • (ket (q : ℕ+) : ℕ+ → ℂ) := rfl
    rw [hfn]; simp only [dirichletProd_add_left, dirichletProd_add_right, dirichletProd_smul_left,
      dirichletProd_smul_right, dirichletProd_ket, ← pow_two, mul_comm (q : ℕ+) (p : ℕ+)]
    ext r; simp only [Pi.add_apply, Pi.smul_apply, lp.coeFn_add, lp.coeFn_smul, smul_eq_mul]; ring
  have hlin : ∀ A B C : ℂ,
      let f : FockSpace :=
        A • ket ((p : ℕ+) ^ 2) + B • ket ((p : ℕ+) * (q : ℕ+)) + C • ket ((q : ℕ+) ^ 2)
      f ((p : ℕ+) ^ 2) = A ∧ f ((p : ℕ+) * (q : ℕ+)) = B ∧ f ((q : ℕ+) ^ 2) = C := fun A B C ↦ by
    have h1 : (p : ℕ+) ^ 2 = v 2 0 := by simp [v]
    have h2 : (p : ℕ+) * (q : ℕ+) = v 1 1 := by simp [v]
    have h3 : (q : ℕ+) ^ 2 = v 0 2 := by simp [v]
    rw [h1, h2, h3]
    exact ⟨by change A * ket (v 2 0) (v 2 0) + B * ket (v 1 1) (v 2 0) + C * ket (v 0 2) (v 2 0) = A
              simp [hveq],
           by change A * ket (v 2 0) (v 1 1) + B * ket (v 1 1) (v 1 1) + C * ket (v 0 2) (v 1 1) = B
              simp [hveq],
           by change A * ket (v 2 0) (v 0 2) + B * ket (v 1 1) (v 0 2) + C * ket (v 0 2) (v 0 2) = C
              simp [hveq]⟩
  have hne_rel : (cubicNonlinSeq ψ ((p : ℕ+) * (q : ℕ+))) ^ 2 ≠
      4 * cubicNonlinSeq ψ ((p : ℕ+) ^ 2) * cubicNonlinSeq ψ ((q : ℕ+) ^ 2) := by
    rw [cubicNonlinSeq_two_site_example hpq]
    obtain ⟨hA, hB, hC⟩ := hlin 15 20 15; rw [hA, hB, hC]; norm_num
  refine ⟨by simpa [ψ] using (hsym 1 1).symm, ?_, hne_rel, ?_⟩
  · obtain ⟨hA, hB, hC⟩ := hlin 1 2 1
    have hψ' : ψ = (1 : ℂ) • ket ((p : ℕ+) ^ 2) + (2 : ℂ) • ket ((p : ℕ+) * (q : ℕ+)) +
        (1 : ℂ) • ket ((q : ℕ+) ^ 2) := by simp [ψ]
    rw [hψ', hA, hB, hC]; norm_num
  · rintro ⟨α, β, h⟩
    have h2 := h.trans (hsym α β)
    obtain ⟨hA, hB, hC⟩ := hlin (α ^ 2) (2 * α * β) (β ^ 2)
    have hA' := congrFun h2 ((p : ℕ+) ^ 2); rw [hA] at hA'
    have hB' := congrFun h2 ((p : ℕ+) * (q : ℕ+)); rw [hB] at hB'
    have hC' := congrFun h2 ((q : ℕ+) ^ 2); rw [hC] at hC'
    exact hne_rel (by rw [hA', hB', hC']; ring)

/-- Euler-product state across a finite set $S$ of prime sectors:
$(\bigodot_{p \in S} f_p)_n = \prod_{p \in S} f_p(a_p(n))$ if all prime factors of $n$ lie in $S$,
and $0$ otherwise. -/
def eulerProd (S : Finset Nat.Primes) (f : Nat.Primes → ℕ → ℂ) (n : ℕ+) : ℂ :=
  if (n : ℕ).primeFactors ⊆ S.image Subtype.val then
    ∏ p ∈ S, f p ((n : ℕ).factorization p)
  else 0

/-- Single-prime cubic Szegő nonlinearity on Fourier coefficients $z : \mathbb{N} \to \mathbb{C}$:
$k \mapsto \sum_{m \ge 0} \overline{z_m} \sum_{j = 0}^{k + m} z_j z_{k + m - j}$. -/
noncomputable def szegoCubic (z : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑' m : ℕ, star (z m) * ∑ j ∈ Finset.range (k + m + 1), z j * z (k + m - j)

private def pnatOfExp (S : Finset Nat.Primes) (e : S → ℕ) : ℕ+ := ∏ p : S, (p.1 : ℕ+) ^ (e p)

private lemma pnatOfExp_val (S : Finset Nat.Primes) (e : S → ℕ) :
    (pnatOfExp S e : ℕ) = ∏ p : S, (p.1 : ℕ) ^ (e p) := by
  change PNat.coeMonoidHom (pnatOfExp S e) = _
  rw [pnatOfExp, map_prod]
  exact Finset.prod_congr rfl fun p _ ↦ PNat.pow_coe (p.1 : ℕ+) (e p)

private lemma pnatOfExp_primeFactors_subset (S : Finset Nat.Primes) (e : S → ℕ) :
    (pnatOfExp S e : ℕ).primeFactors ⊆ S.image Subtype.val := fun q hq ↦ by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  obtain ⟨p, -, hp⟩ := (Nat.Prime.prime hqp).exists_mem_finset_dvd
    (pnatOfExp_val S e ▸ Nat.dvd_of_mem_primeFactors hq)
  exact Finset.mem_image.mpr
    ⟨p.1, p.2, ((Nat.prime_dvd_prime_iff_eq hqp p.1.prop).mp (hqp.dvd_of_dvd_pow hp)).symm⟩

private lemma pnatOfExp_factorization (S : Finset Nat.Primes) (e : S → ℕ) (p : S) :
    (pnatOfExp S e : ℕ).factorization p.1 = e p := by
  rw [pnatOfExp_val, Nat.factorization_prod_apply (fun q _ ↦ pow_ne_zero _ q.1.prop.ne_zero),
    Finset.sum_eq_single p]
  · exact Nat.factorization_pow_self p.1.prop
  · intro q _ hqp
    have hne : (p.1 : ℕ) ≠ (q.1 : ℕ) := fun h ↦ hqp (Subtype.ext (Subtype.ext h.symm))
    simp [Nat.factorization_pow, q.1.prop.factorization, Finsupp.single_eq_of_ne hne]
  · intro habs; exact absurd (Finset.mem_univ p) habs

private lemma pnatOfExp_eq_of_subset (S : Finset Nat.Primes) {n : ℕ+}
    (hn : (n : ℕ).primeFactors ⊆ S.image Subtype.val) :
    pnatOfExp S (fun p ↦ (n : ℕ).factorization p.1) = n := by
  apply PNat.eq; rw [pnatOfExp_val, Finset.univ_eq_attach]
  have hprod := Nat.prod_factorization_pow_eq_self n.ne_zero
  rw [Finsupp.prod, Nat.support_factorization] at hprod
  have heq : (∏ p ∈ S.attach, (p.1 : ℕ) ^ (n : ℕ).factorization p.1) =
      ∏ q ∈ S.image Subtype.val, q ^ (n : ℕ).factorization q :=
    Finset.prod_bij (fun p _ ↦ (p.1 : ℕ))
      (fun p _ ↦ Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
      (fun q hq ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsub : (∏ q ∈ (n : ℕ).primeFactors, q ^ (n : ℕ).factorization q) =
      ∏ q ∈ S.image Subtype.val, q ^ (n : ℕ).factorization q :=
    Finset.prod_subset hn fun q _ hq ↦ by
      have h0 : (n : ℕ).factorization q = 0 := by
        by_contra hne
        exact hq (Nat.support_factorization (n : ℕ) ▸ Finsupp.mem_support_iff.mpr hne)
      simp [h0]
  rw [heq, ← hsub, hprod]

private lemma pnatOfExp_injective (S : Finset Nat.Primes) : Function.Injective (pnatOfExp S) :=
  fun _ _ h ↦ funext fun p ↦ by
    simpa [pnatOfExp_factorization] using congrArg (fun m : ℕ+ ↦ (m : ℕ).factorization p.1) h

/-- Dirichlet product of Euler-product states factorizes prime-by-prime into single-prime
Cauchy products. -/
theorem dirichletProd_eulerProd (S : Finset Nat.Primes) (f g : Nat.Primes → ℕ → ℂ) :
    dirichletProd (eulerProd S f) (eulerProd S g) =
      eulerProd S (fun p k ↦ ∑ j ∈ Finset.range (k + 1), f p j * g p (k - j)) := by
  classical
  ext r
  by_cases hr : (r : ℕ).primeFactors ⊆ S.image Subtype.val
  · simp only [eulerProd, hr, ↓reduceIte]; rw [dirichletProd]
    have hps : (∏ p ∈ S, ∑ j ∈ Finset.range ((r : ℕ).factorization p + 1),
          f p j * g p ((r : ℕ).factorization p - j)) =
        ∑ e ∈ Fintype.piFinset (fun p : S ↦ Finset.range ((r : ℕ).factorization p.1 + 1)),
          ∏ p : S, (f p.1 (e p) * g p.1 ((r : ℕ).factorization p.1 - e p)) := by
      rw [← Finset.prod_attach S, ← Finset.univ_eq_attach, Finset.prod_sum]
      exact Finset.sum_bij (fun e _ p ↦ e p (Finset.mem_univ p))
        (fun _ he ↦ Fintype.mem_piFinset.mpr fun p ↦ Finset.mem_pi.mp he p (Finset.mem_univ p))
        (fun _ _ _ _ h ↦ by ext p _; exact congrFun h p)
        (fun e he ↦ ⟨fun p _ ↦ e p, Finset.mem_pi.mpr fun p _ ↦ Fintype.mem_piFinset.mp he p, rfl⟩)
        (fun e _ ↦ Finset.prod_attach Finset.univ
          (fun p : S ↦ f p.1 (e p (Finset.mem_univ p)) *
            g p.1 ((r : ℕ).factorization p.1 - e p (Finset.mem_univ p))))
    rw [hps]; symm
    have he_dvd : ∀ e ∈ Fintype.piFinset (fun p : S ↦ Finset.range ((r : ℕ).factorization p.1 + 1)),
        (pnatOfExp S e : ℕ) ∣ (r : ℕ) := fun e he ↦ by
      rw [← Nat.factorization_le_iff_dvd (pnatOfExp S e).ne_zero r.ne_zero]; intro q
      by_cases hq : q ∈ S.image Subtype.val
      · obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hq
        rw [pnatOfExp_factorization S e ⟨p, hpS⟩]
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp he ⟨p, hpS⟩))
      · have h0 : (pnatOfExp S e : ℕ).factorization q = 0 := by
          by_contra hne
          exact hq (pnatOfExp_primeFactors_subset S e
            (Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr hne))
        omega
    refine Finset.sum_bij (fun e _ ↦ (pnatOfExp S e : ℕ))
      (fun e he ↦ Nat.mem_divisors.mpr ⟨he_dvd e he, r.ne_zero⟩)
      (fun _ _ _ _ h ↦ pnatOfExp_injective S (PNat.eq h)) (fun d hd ↦ ?_) (fun e he ↦ ?_)
    · have hdvd := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd r.pos
      exact ⟨fun p ↦ d.factorization p.1, Fintype.mem_piFinset.mpr fun p ↦
        Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
          ((Nat.factorization_le_iff_dvd hd_pos.ne' r.ne_zero).mpr hdvd p.1)),
        congrArg PNat.val (pnatOfExp_eq_of_subset S (n := ⟨d, hd_pos⟩)
          ((Nat.primeFactors_mono hdvd r.ne_zero).trans hr))⟩
    · have hdvd := he_dvd e he
      have hpos2 : 0 < (r : ℕ) / (pnatOfExp S e : ℕ) :=
        Nat.div_pos (Nat.le_of_dvd r.pos hdvd) (pnatOfExp S e).pos
      have hq_sub : ((r : ℕ) / (pnatOfExp S e : ℕ)).primeFactors ⊆ S.image Subtype.val :=
        (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdvd) r.ne_zero).trans hr
      simp only [(pnatOfExp S e).pos, hpos2, and_self, ↓reduceDIte]
      have h1 : eulerProd S f (⟨(pnatOfExp S e : ℕ), (pnatOfExp S e).pos⟩ : ℕ+) =
          ∏ p ∈ S, f p ((pnatOfExp S e : ℕ).factorization p) := by
        rw [show (⟨(pnatOfExp S e : ℕ), (pnatOfExp S e).pos⟩ : ℕ+) = pnatOfExp S e from rfl,
          eulerProd]
        simp only [pnatOfExp_primeFactors_subset S e, ↓reduceIte]
      let q : ℕ+ := ⟨(r : ℕ) / (pnatOfExp S e : ℕ), hpos2⟩
      have h2 : eulerProd S g q = ∏ p ∈ S, g p ((q : ℕ).factorization p) := by
        rw [eulerProd]; simp only [show (q : ℕ).primeFactors ⊆ S.image Subtype.val from hq_sub,
          ↓reduceIte]
      change _ = eulerProd S f (⟨(pnatOfExp S e : ℕ), (pnatOfExp S e).pos⟩ : ℕ+) * eulerProd S g q
      rw [h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_attach S, ← Finset.univ_eq_attach]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [pnatOfExp_factorization S e p]
      change f p.1 (e p) * g p.1 ((r : ℕ).factorization p.1 - e p) =
        f p.1 (e p) * g p.1 (((r : ℕ) / (pnatOfExp S e : ℕ)).factorization p.1)
      rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, pnatOfExp_factorization S e p]
  · simp only [eulerProd, hr, ↓reduceIte]; rw [dirichletProd]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    split_ifs with hpos
    · by_cases h1 : d.primeFactors ⊆ S.image Subtype.val
      · have h2 : ¬ ((r : ℕ) / d).primeFactors ⊆ S.image Subtype.val := fun h2 ↦ hr <| by
          rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),
            Nat.primeFactors_mul hpos.1.ne' hpos.2.ne']
          exact Finset.union_subset h1 h2
        simp [eulerProd, h2]
      · simp [eulerProd, h1]
    · rfl

private lemma prod_tsum_eq_tsum_pi {ι : Type*} (S : Finset ι) (F : ι → ℕ → ℂ)
    (hF : ∀ i ∈ S, Summable fun m ↦ ‖F i m‖) :
    (∏ i ∈ S, ∑' m : ℕ, F i m) = (∑' e : S → ℕ, ∏ i : S, F i.1 (e i)) ∧
      Summable (fun e : S → ℕ ↦ ‖∏ i : S, F i.1 (e i)‖) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.prod_empty, tsum_fintype]; simp, (hasSum_fintype _).summable⟩
  | @insert a s ha ih =>
    have hFa : Summable fun m ↦ ‖F a m‖ := hF a (Finset.mem_insert_self a s)
    obtain ⟨heq, hsum⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    let aMem : ↥(insert a s) := ⟨a, Finset.mem_insert_self a s⟩
    let emb : ↥s → ↥(insert a s) := fun i ↦ ⟨i.1, Finset.mem_insert_of_mem i.2⟩
    let eEquiv : (↥(insert a s) → ℕ) ≃ ℕ × (↥s → ℕ) :=
      { toFun := fun e ↦ (e aMem, fun i ↦ e (emb i))
        invFun := fun p i ↦
          if h : i.1 = a then p.1 else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun e ↦ funext fun i ↦ by
          dsimp only; by_cases h : i.1 = a
          · simp only [h, ↓reduceDIte]; congr; exact Subtype.ext h.symm
          · simp only [h, ↓reduceDIte]; rfl
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp [aMem]) (funext fun i ↦ by
          have hne : i.1 ≠ a := fun h ↦ ha (h ▸ i.2)
          simp only [emb, hne, ↓reduceDIte]) }
    have hprod_eq : ∀ e : ↥(insert a s) → ℕ,
        (∏ i : ↥(insert a s), F i.1 (e i)) =
          F a (eEquiv e).1 * ∏ i : ↥s, F i.1 ((eEquiv e).2 i) := fun e ↦ by
      have hemb : Set.InjOn emb s.attach :=
        fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : ↥(insert a s) ↦ x.1) h)
      rw [Finset.univ_eq_attach, Finset.attach_insert, Finset.prod_insert (by simp [ha])]
      change F a (e aMem) * ∏ x ∈ s.attach.image emb, F x.1 (e x) = _
      rw [Finset.prod_image hemb]; rfl
    refine ⟨?_, ((hFa.mul_norm hsum).comp_injective eEquiv.injective).congr fun e ↦ by
      simp only [Function.comp_apply, hprod_eq e]⟩
    rw [Finset.prod_insert ha, heq, tsum_mul_tsum_of_summable_norm hFa hsum, ← eEquiv.tsum_eq]
    exact tsum_congr fun e ↦ (hprod_eq e).symm

private lemma cubicNonlinSeq_eulerProd_of_not_subset (S : Finset Nat.Primes)
    (f : Nat.Primes → ℕ → ℂ) {n : ℕ+} (hn : ¬ (n : ℕ).primeFactors ⊆ S.image Subtype.val) :
    cubicNonlinSeq (eulerProd S f) n = 0 := by
  rw [cubicNonlinSeq, dirichletProd_eulerProd, dirichletAdjMul]
  refine tsum_zero_of_forall fun r ↦ ?_
  have hrn : ¬ ((r * n : ℕ+) : ℕ).primeFactors ⊆ S.image Subtype.val := fun hsub ↦
    hn ((Nat.primeFactors_mono (dvd_mul_left (n : ℕ) (r : ℕ)) (r * n).ne_zero).trans hsub)
  simp only [eulerProd, hrn, ↓reduceIte, mul_zero]

/-- Completely multiplicative Euler-product factorization: for a finite set $S$ of primes and
absolutely summable prime-sector sequences $f_p$, the cubic nonlinearity factorizes across prime
sectors as $\mathcal{B}_\psi \mathcal{B}_\psi^\dagger |\psi\rangle =
\bigodot_{p \in S} \mathcal{B}_{\psi_p} \mathcal{B}_{\psi_p}^\dagger |\psi_p\rangle$. -/
theorem cubicNonlinSeq_eulerProd (S : Finset Nat.Primes) (f : Nat.Primes → ℕ → ℂ)
    (hf : ∀ p ∈ S, Summable fun m ↦ ‖f p m‖) :
    cubicNonlinSeq (eulerProd S f) = eulerProd S (fun p ↦ szegoCubic (f p)) := by
  classical
  ext n
  by_cases hn : (n : ℕ).primeFactors ⊆ S.image Subtype.val
  · rw [cubicNonlinSeq, dirichletProd_eulerProd, dirichletAdjMul]
    have hFsum : ∀ p ∈ S, Summable fun m : ℕ ↦
        ‖star (f p m) * ∑ j ∈ Finset.range ((n : ℕ).factorization p + m + 1),
          f p j * f p ((n : ℕ).factorization p + m - j)‖ := fun p hp ↦ by
      set M : ℝ := ∑' i : ℕ, ‖f p i‖
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        ((hf p hp).mul_right (M ^ 2))
      rw [norm_mul, norm_star]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖∑ j ∈ Finset.range ((n : ℕ).factorization p + m + 1),
              f p j * f p ((n : ℕ).factorization p + m - j)‖
          ≤ ∑ j ∈ Finset.range ((n : ℕ).factorization p + m + 1),
              ‖f p j * f p ((n : ℕ).factorization p + m - j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range ((n : ℕ).factorization p + m + 1), ‖f p j‖ * M :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left
                (Summable.le_tsum (hf p hp) _ fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
        _ = (∑ j ∈ Finset.range ((n : ℕ).factorization p + m + 1), ‖f p j‖) * M :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ M * M := mul_le_mul_of_nonneg_right
            (Summable.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _) (hf p hp))
            (tsum_nonneg fun _ ↦ norm_nonneg _)
        _ = M ^ 2 := (sq M).symm
    have hpi := (prod_tsum_eq_tsum_pi S
      (fun p m ↦ star (f p m) * ∑ j ∈ Finset.range ((n : ℕ).factorization p + m + 1),
        f p j * f p ((n : ℕ).factorization p + m - j)) hFsum).1
    have htsum := Function.Injective.tsum_eq
      (f := fun r : ℕ+ ↦ star (eulerProd S f r) *
        eulerProd S (fun p k ↦ ∑ j ∈ Finset.range (k + 1), f p j * f p (k - j)) (r * n))
      (pnatOfExp_injective S) fun r hr ↦ by
        by_contra hnr
        have hnot : ¬ (r : ℕ).primeFactors ⊆ S.image Subtype.val := fun hsub ↦
          hnr ⟨fun p ↦ (r : ℕ).factorization p.1, pnatOfExp_eq_of_subset S hsub⟩
        exact hr (by simp [eulerProd, hnot])
    rw [← htsum]
    conv_rhs => rw [eulerProd]; simp only [hn, ↓reduceIte]
    rw [show (∏ p ∈ S, szegoCubic (f p) ((n : ℕ).factorization p)) =
        ∏ p ∈ S, ∑' m : ℕ, star (f p m) * ∑ j ∈ Finset.range ((n : ℕ).factorization p + m + 1),
          f p j * f p ((n : ℕ).factorization p + m - j) from rfl, hpi]
    refine tsum_congr fun e ↦ ?_
    have hrn_sub : ((pnatOfExp S e * n : ℕ+) : ℕ).primeFactors ⊆ S.image Subtype.val := by
      rw [PNat.mul_coe, Nat.primeFactors_mul (pnatOfExp S e).ne_zero n.ne_zero]
      exact Finset.union_subset (pnatOfExp_primeFactors_subset S e) hn
    rw [eulerProd, eulerProd]
    simp only [pnatOfExp_primeFactors_subset S e, hrn_sub, ↓reduceIte]
    rw [star_prod, ← Finset.prod_mul_distrib, ← Finset.prod_attach S, ← Finset.univ_eq_attach]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [pnatOfExp_factorization S e p, PNat.mul_coe,
      Nat.factorization_mul (pnatOfExp S e).ne_zero n.ne_zero, Finsupp.add_apply,
      pnatOfExp_factorization S e p, add_comm (e p)]
  · simp only [eulerProd, hn, ↓reduceIte, cubicNonlinSeq_eulerProd_of_not_subset S f hn]

private lemma primeFactors_subset_singleton_iff (p : Nat.Primes) (n : ℕ+) :
    (n : ℕ).primeFactors ⊆ ({p} : Finset Nat.Primes).image Subtype.val ↔
      ∃ k : ℕ, n = (p : ℕ+) ^ k := by
  constructor
  · intro hn
    refine ⟨(n : ℕ).factorization (p : ℕ), PNat.eq ?_⟩
    rw [PNat.pow_coe, prime_val_eq]
    refine Nat.eq_pow_of_factorization_eq_single n.ne_zero ?_
    ext q; by_cases hqp : q = (p : ℕ)
    · subst hqp; simp only [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hqp]; by_contra hne
      have hmem := hn (Nat.support_factorization (n : ℕ) ▸ Finsupp.mem_support_iff.mpr hne)
      obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hmem
      rw [Finset.mem_singleton.mp hr] at hreq
      exact hqp hreq.symm
  · rintro ⟨k, rfl⟩ q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hd : q ∣ (p : ℕ) ^ k := by
      simpa [PNat.pow_coe, prime_val_eq] using Nat.dvd_of_mem_primeFactors hq
    have heq := (Nat.prime_dvd_prime_iff_eq hqp p.prop).mp (hqp.dvd_of_dvd_pow hd)
    exact Finset.mem_image.mpr ⟨p, Finset.mem_singleton_self p, heq.symm⟩

private lemma single_prime_eq_eulerProd (p : Nat.Primes) (ψ : ℕ+ → ℂ) (z : ℕ → ℂ)
    (hsupp : ∀ n : ℕ+, (∀ k : ℕ, n ≠ (p : ℕ+) ^ k) → ψ n = 0)
    (hz : ∀ k : ℕ, ψ ((p : ℕ+) ^ k) = z k) : ψ = eulerProd {p} (fun _ ↦ z) := by
  ext n
  by_cases hn : (n : ℕ).primeFactors ⊆ ({p} : Finset Nat.Primes).image Subtype.val
  · obtain ⟨k, rfl⟩ := (primeFactors_subset_singleton_iff p n).mp hn
    rw [eulerProd]; simp only [hn, ↓reduceIte, Finset.prod_singleton]
    rw [hz, PNat.pow_coe, prime_val_eq, Nat.factorization_pow_self p.prop]
  · simp only [eulerProd, hn, ↓reduceIte]
    exact hsupp n fun k hk ↦ hn ((primeFactors_subset_singleton_iff p n).mpr ⟨k, hk⟩)

/-- Single-prime cubic Szegő reduction: if $\psi$ is supported on $\{p^k : k \in \mathbb{N}\}$
with $\psi(p^k) = z_k$, then the $p^k$-th coordinate of
$\mathcal{B}_\psi \mathcal{B}_\psi^\dagger |\psi\rangle$ equals the $k$-th cubic Szegő
coefficient $\sum_{m \ge 0} \overline{z_m} \sum_{j = 0}^{k + m} z_j z_{k + m - j}$. -/
theorem cubicNonlinSeq_single_prime (p : Nat.Primes) (ψ : ℕ+ → ℂ) (z : ℕ → ℂ)
    (hsupp : ∀ n : ℕ+, (∀ k : ℕ, n ≠ (p : ℕ+) ^ k) → ψ n = 0)
    (hz : ∀ k : ℕ, ψ ((p : ℕ+) ^ k) = z k) (k : ℕ) :
    cubicNonlinSeq ψ ((p : ℕ+) ^ k) = szegoCubic z k := by
  rw [single_prime_eq_eulerProd p ψ z hsupp hz, cubicNonlinSeq, dirichletProd_eulerProd,
    dirichletAdjMul, szegoCubic]
  have hinj : Function.Injective (fun m : ℕ ↦ (p : ℕ+) ^ m) := fun _ _ h ↦ by
    have h1 := congrArg (fun n : ℕ+ ↦ (n : ℕ).factorization (p : ℕ)) h
    rw [PNat.pow_coe, PNat.pow_coe, prime_val_eq, Nat.factorization_pow_self p.prop,
      Nat.factorization_pow_self p.prop] at h1
    exact h1
  have htsum := Function.Injective.tsum_eq
    (f := fun r : ℕ+ ↦ star (eulerProd {p} (fun _ ↦ z) r) *
      eulerProd {p} (fun _ l ↦ ∑ j ∈ Finset.range (l + 1), z j * z (l - j)) (r * (p : ℕ+) ^ k))
    hinj fun r hr ↦ by
      by_contra hnr
      have hnot : ¬ (r : ℕ).primeFactors ⊆ ({p} : Finset Nat.Primes).image Subtype.val :=
        fun hsub ↦ by obtain ⟨m, hm⟩ := (primeFactors_subset_singleton_iff p r).mp hsub
                      exact hnr ⟨m, hm.symm⟩
      exact hr (by simp [eulerProd, hnot])
  rw [← htsum]; refine tsum_congr fun m ↦ ?_
  have hmul : (p : ℕ+) ^ m * (p : ℕ+) ^ k = (p : ℕ+) ^ (k + m) := by rw [← pow_add, add_comm]
  have hm1 := (primeFactors_subset_singleton_iff p ((p : ℕ+) ^ m)).mpr ⟨m, rfl⟩
  have hm2 := (primeFactors_subset_singleton_iff p ((p : ℕ+) ^ (k + m))).mpr ⟨k + m, rfl⟩
  rw [hmul, eulerProd, eulerProd]; simp only [hm1, hm2, ↓reduceIte, Finset.prod_singleton]
  rw [PNat.pow_coe, PNat.pow_coe, prime_val_eq, Nat.factorization_pow_self p.prop,
    Nat.factorization_pow_self p.prop]

/-- A state supported on a single prime sector $\{p^k : k \in \mathbb{N}\}$ remains supported on
that same prime sector under the cubic nonlinearity. -/
theorem cubicNonlinSeq_single_prime_off (p : Nat.Primes) (ψ : ℕ+ → ℂ)
    (hsupp : ∀ n : ℕ+, (∀ k : ℕ, n ≠ (p : ℕ+) ^ k) → ψ n = 0) {n : ℕ+}
    (hn : ∀ k : ℕ, n ≠ (p : ℕ+) ^ k) : cubicNonlinSeq ψ n = 0 := by
  have hnot : ¬ (n : ℕ).primeFactors ⊆ ({p} : Finset Nat.Primes).image Subtype.val := fun hsub ↦ by
    obtain ⟨k, hk⟩ := (primeFactors_subset_singleton_iff p n).mp hsub; exact hn k hk
  rw [single_prime_eq_eulerProd p ψ (fun k ↦ ψ ((p : ℕ+) ^ k)) hsupp (fun _ ↦ rfl)]
  exact cubicNonlinSeq_eulerProd_of_not_subset {p} _ hnot

end Papers.arxiv_2609_21438
