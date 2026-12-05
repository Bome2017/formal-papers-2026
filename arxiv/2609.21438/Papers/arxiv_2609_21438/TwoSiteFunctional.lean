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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2609_21438.CoprimeVeronese

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Real.Sqrt

/-!
# Two-Site Two-Particle Functional, Global Maximum, Erratum 8, and Critical-Point System

This module formalizes the first half of Appendix Subsection 7.3 of J. Fransson and A. P. Sowa:
two-particle states $\ket{\psi} = x_0 \ket{p^2} + x_1 \ket{pq} + x_2 \ket{q^2}$ on two distinct
prime sites $p \ne q$, the five-term symmetric product $\ket{\psi} \odot \ket{\psi}$, the
functional $F(x_0, x_1, x_2) = \|\psi \odot \psi\|^2$, its sharp global bounds $1 \le F \le 15/7$,
Erratum 8 on the quarter-circle auxiliary expression, the Wirtinger/Fréchet critical-point system
on $S^5$, and the interior phase dichotomy reducing to $F_\pm$.

## Main declarations

- `twoSiteState`, `twoSiteState_apply`, `twoSiteState_mem_particleSubspace`,
  `norm_sq_twoSiteState`, `dirichletProd_twoSiteState_eq`, `dirichletProd_twoSiteState_coords`:
  two-site state and its five-term symmetric self-product.
- `twoSiteF`, `symProdSqNorm_twoSiteState`, `twoSiteF_phase_invariant`, `twoSiteF_eq_expanded`,
  `twoSiteF_eq_modified`, `one_le_twoSiteF`: explicit forms and lower bound $F \ge 1$.
- `FPlus`, `FMinus`, `twoSiteF_le_fifteen_div_seven`, `twoSiteF_eq_fifteen_div_seven_iff`:
  reduced functionals and sharp global maximum $F \le 15/7$ with exact maximizers.
- `twoSiteQuarterCircleAux`, `erratum_quarter_circle_not_max`,
  `twoSiteQuarterCircleAux_min_at_diag`: Erratum 8 counterexample and sharp quarter-circle bounds.
- `IsTwoSiteCP`, `isTwoSiteCP_complex_lam_eq`, `isTwoSiteCP_lam_eq`, `twoSiteFDeriv`,
  `twoSiteFDeriv_apply`, `hasFDerivAt_twoSiteF`, `exists_isTwoSiteCP_iff_tangent_fderiv_eq_zero`:
  critical-point system, reality of $\lambda$, and equivalence with Fréchet stationarity on $S^5$.
- `IsFPlusCP`, `IsFMinusCP`, `isTwoSiteCP_interior_phase_dichotomy`: phase dichotomy and
  reduction to the two-variable critical-point equations of $F_\pm$.

## Source correspondence

Formalizes Appendix Subsection 7.3 (first part) of J. Fransson and A. P. Sowa,
*Entanglement-Inducing Quantum Markov Processes*, `arXiv:2609.21438v1`.

## Formalization Notes

- **Erratum 8** (`arXiv:2609.21438v1`, Appendix Subsection 7.3, direct maximum argument): on a
  quarter-circle $r_0^2 + r_2^2 = r^2$, the auxiliary expression
  $r_0^4 + 4(1 - r_0^2 - r_2^2)(r_0^2 + r_2^2) + r_2^4$ attains its *minimum* (not maximum) at
  $r_0 = r_2$ (`erratum_quarter_circle_not_max`, `twoSiteQuarterCircleAux_min_at_diag`). The
  claimed global maximum $F \le 15/7$ at $(r_0, r_1, r_2) = (\sqrt{2/7}, \sqrt{3/7}, \sqrt{2/7})$
  remains true unconditionally (`twoSiteF_le_fifteen_div_seven`,
  `twoSiteF_eq_fifteen_div_seven_iff`).
-/

public section

namespace Papers.arxiv_2609_21438

open scoped BigOperators

private lemma prime_val_coe (p : Nat.Primes) : ((p : ℕ+) : ℕ) = (p : ℕ) := rfl

private lemma prime_pow_pair_eq_iff {p q : Nat.Primes} (hpq : p ≠ q) {a b c d : ℕ} :
    (p : ℕ+) ^ a * (q : ℕ+) ^ b = (p : ℕ+) ^ c * (q : ℕ+) ^ d ↔ a = c ∧ b = d := by
  have hval : (p : ℕ) ≠ (q : ℕ) := fun h ↦ hpq (Subtype.ext h)
  constructor
  · intro h
    have hv := congrArg PNat.val h
    have hfp := congrArg (fun m : ℕ ↦ m.factorization p) hv
    have hfq := congrArg (fun m : ℕ ↦ m.factorization q) hv
    simp only [PNat.mul_coe, PNat.pow_coe, prime_val_coe,
      Nat.factorization_mul (pow_ne_zero _ p.prop.ne_zero) (pow_ne_zero _ q.prop.ne_zero),
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      p.prop.factorization, q.prop.factorization, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hval, Finsupp.single_eq_of_ne hval.symm, mul_one, mul_zero,
      add_zero, zero_add] at hfp hfq
    exact ⟨hfp, hfq⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma norm_sq_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.mul_re]

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [← norm_sq_eq_re_mul_star, Complex.ofReal_re]
  · rw [Complex.ofReal_im]; simp [Complex.mul_im]; ring

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm]; exact mul_star_self_eq_norm_sq z

private lemma add_star_eq_two_re (w : ℂ) : w + star w = ((2 * w.re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp; ring
  · simp

private lemma summable_genCreate_mul (x : ℕ+ → ℂ) (ψ : FockSpace) (r : ℕ+) :
    Summable fun n : ℕ+ ↦ x n * genCreate n ψ r := by
  classical
  let S : Finset ℕ+ := (r : ℕ).divisors.attach.image fun d ↦
    ⟨d.1, Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors d.2) r.pos⟩
  refine summable_of_ne_finset_zero (s := S) fun n hn ↦ ?_
  have hnd : ¬ (n : ℕ) ∣ (r : ℕ) := fun hd ↦ hn (Finset.mem_image.mpr
    ⟨⟨(n : ℕ), Nat.mem_divisors.mpr ⟨hd, r.ne_zero⟩⟩, Finset.mem_attach _ _, PNat.eq rfl⟩)
  rw [genCreate_apply_of_not_dvd n ψ r hnd, mul_zero]

private lemma dirichletProd_fock_add_left (x y : ℕ+ → ℂ) (ψ : FockSpace) :
    dirichletProd (x + y) ψ = dirichletProd x ψ + dirichletProd y ψ := by
  ext r; simp only [dirichletProd_eq_tsum_genCreate_apply, Pi.add_apply, add_mul]
  exact (summable_genCreate_mul x ψ r).tsum_add (summable_genCreate_mul y ψ r)

private lemma dirichletProd_fock_smul_left (c : ℂ) (x : ℕ+ → ℂ) (ψ : FockSpace) :
    dirichletProd (c • x) ψ = c • dirichletProd x ψ := by
  ext r; simp only [dirichletProd_eq_tsum_genCreate_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

private lemma dirichletProd_fock_add_right (x : ℕ+ → ℂ) (ψ φ : FockSpace) :
    dirichletProd x ((ψ + φ : FockSpace) : ℕ+ → ℂ) = dirichletProd x ψ + dirichletProd x φ := by
  ext r
  rw [Pi.add_apply, dirichletProd_eq_tsum_genCreate_apply, dirichletProd_eq_tsum_genCreate_apply,
    dirichletProd_eq_tsum_genCreate_apply]
  simp only [map_add, lp.coeFn_add, Pi.add_apply, mul_add]
  exact (summable_genCreate_mul x ψ r).tsum_add (summable_genCreate_mul x φ r)

private lemma dirichletProd_fock_smul_right (c : ℂ) (x : ℕ+ → ℂ) (ψ : FockSpace) :
    dirichletProd x ((c • ψ : FockSpace) : ℕ+ → ℂ) = c • dirichletProd x ψ := by
  ext r
  rw [Pi.smul_apply, smul_eq_mul, dirichletProd_eq_tsum_genCreate_apply,
    dirichletProd_eq_tsum_genCreate_apply]
  have hmul : (fun n : ℕ+ ↦ x n * genCreate n (c • ψ) r) =
      fun n : ℕ+ ↦ c * (x n * genCreate n ψ r) := funext fun n ↦ by
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [hmul]; exact tsum_mul_left

/-! ### Section 1: Two-Site State, Symmetric Product, and Functional `twoSiteF` -/

/-- Two-particle state supported on two prime sites $p, q$:
$\ket{\psi} = x_0 \ket{p^2} + x_1 \ket{pq} + x_2 \ket{q^2}$. -/
noncomputable def twoSiteState (p q : Nat.Primes) (x₀ x₁ x₂ : ℂ) : FockSpace :=
  x₀ • ket ((p : ℕ+) ^ 2) + x₁ • ket ((p : ℕ+) * (q : ℕ+)) + x₂ • ket ((q : ℕ+) ^ 2)

@[simp]
theorem twoSiteState_apply (p q : Nat.Primes) (x₀ x₁ x₂ : ℂ) (m : ℕ+) :
    twoSiteState p q x₀ x₁ x₂ m =
      x₀ * ket ((p : ℕ+) ^ 2) m + x₁ * ket ((p : ℕ+) * (q : ℕ+)) m + x₂ * ket ((q : ℕ+) ^ 2) m := by
  rfl

/-- Every two-site state lies in the two-particle subspace $\mathbb{H}_{\mathrm{SP}}^{\odot 2}$. -/
theorem twoSiteState_mem_particleSubspace (p q : Nat.Primes) (x₀ x₁ x₂ : ℂ) :
    twoSiteState p q x₀ x₁ x₂ ∈ particleSubspace 2 := by
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ ((ket_mem_particleSubspace_iff _ 2).mpr (omegaTotal_prime_pow p 2))
  · exact Submodule.smul_mem _ _ ((ket_mem_particleSubspace_iff _ 2).mpr
      (by rw [omegaTotal_mul, omegaTotal_prime, omegaTotal_prime]))
  · exact Submodule.smul_mem _ _ ((ket_mem_particleSubspace_iff _ 2).mpr (omegaTotal_prime_pow q 2))

/-- Squared norm of a two-site state for distinct primes $p \ne q$:
$\|\ket{\psi}\|^2 = |x_0|^2 + |x_1|^2 + |x_2|^2$. -/
theorem norm_sq_twoSiteState {p q : Nat.Primes} (hpq : p ≠ q) (x₀ x₁ x₂ : ℂ) :
    ‖twoSiteState p q x₀ x₁ x₂‖ ^ 2 = ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  let v : ℕ → ℕ → ℕ+ := fun a b ↦ (p : ℕ+) ^ a * (q : ℕ+) ^ b
  have hveq : ∀ a b c d, v a b = v c d ↔ a = c ∧ b = d := fun _ _ _ _ ↦ prime_pow_pair_eq_iff hpq
  have hp2 : (p : ℕ+) ^ 2 = v 2 0 := by simp [v]
  have hpq' : (p : ℕ+) * (q : ℕ+) = v 1 1 := by simp [v]
  have hq2 : (q : ℕ+) ^ 2 = v 0 2 := by simp [v]
  have hnorm_tsum : ‖twoSiteState p q x₀ x₁ x₂‖ ^ 2 =
      ∑' m : ℕ+, ‖twoSiteState p q x₀ x₁ x₂ m‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (twoSiteState p q x₀ x₁ x₂)
  rw [hnorm_tsum, tsum_eq_sum (s := ({v 2 0, v 1 1, v 0 2} : Finset ℕ+))]
  · rw [Finset.sum_insert (by simp [hveq]), Finset.sum_insert (by simp [hveq]),
      Finset.sum_singleton]
    simp only [twoSiteState_apply, hp2, hpq', hq2, ket_apply, hveq]; norm_num; ring
  · intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [twoSiteState_apply, hp2, hpq', hq2, ket_apply, hm.1, hm.2.1, hm.2.2]

/-- Exact five-term expansion of the symmetric self-product $\ket{\psi} \odot \ket{\psi}$ for a
two-site state $\ket{\psi} = x_0 \ket{p^2} + x_1 \ket{pq} + x_2 \ket{q^2}$. -/
theorem dirichletProd_twoSiteState_eq (p q : Nat.Primes) (x₀ x₁ x₂ : ℂ) :
    dirichletProd (twoSiteState p q x₀ x₁ x₂) (twoSiteState p q x₀ x₁ x₂) =
      ((x₀ ^ 2 • ket ((p : ℕ+) ^ 4) +
        (2 * x₀ * x₁) • ket ((p : ℕ+) ^ 3 * (q : ℕ+)) +
        (2 * x₀ * x₂ + x₁ ^ 2) • ket ((p : ℕ+) ^ 2 * (q : ℕ+) ^ 2) +
        (2 * x₁ * x₂) • ket ((p : ℕ+) * (q : ℕ+) ^ 3) +
        x₂ ^ 2 • ket ((q : ℕ+) ^ 4) : FockSpace) : ℕ+ → ℂ) := by
  have h1 : (p : ℕ+) ^ 2 * (p : ℕ+) ^ 2 = (p : ℕ+) ^ 4 := by ring
  have h2 : (p : ℕ+) ^ 2 * ((p : ℕ+) * (q : ℕ+)) = (p : ℕ+) ^ 3 * (q : ℕ+) := by ring
  have h3 : (p : ℕ+) * (q : ℕ+) * (p : ℕ+) ^ 2 = (p : ℕ+) ^ 3 * (q : ℕ+) := by ring
  have h5 : (q : ℕ+) ^ 2 * (p : ℕ+) ^ 2 = (p : ℕ+) ^ 2 * (q : ℕ+) ^ 2 := by ring
  have h6 : (p : ℕ+) * (q : ℕ+) * ((p : ℕ+) * (q : ℕ+)) = (p : ℕ+) ^ 2 * (q : ℕ+) ^ 2 := by ring
  have h7 : (p : ℕ+) * (q : ℕ+) * (q : ℕ+) ^ 2 = (p : ℕ+) * (q : ℕ+) ^ 3 := by ring
  have h8 : (q : ℕ+) ^ 2 * ((p : ℕ+) * (q : ℕ+)) = (p : ℕ+) * (q : ℕ+) ^ 3 := by ring
  have h9 : (q : ℕ+) ^ 2 * (q : ℕ+) ^ 2 = (q : ℕ+) ^ 4 := by ring
  have hcoe : ∀ (ψ φ : FockSpace), ((ψ + φ : FockSpace) : ℕ+ → ℂ) = (ψ : ℕ+ → ℂ) + (φ : ℕ+ → ℂ) :=
    fun _ _ ↦ rfl
  have hsm : ∀ (c : ℂ) (ψ : FockSpace), ((c • ψ : FockSpace) : ℕ+ → ℂ) = c • (ψ : ℕ+ → ℂ) :=
    fun _ _ ↦ rfl
  unfold twoSiteState
  rw [dirichletProd_fock_add_right, dirichletProd_fock_add_right, dirichletProd_fock_smul_right,
    dirichletProd_fock_smul_right, dirichletProd_fock_smul_right]
  simp only [hcoe, hsm, dirichletProd_fock_add_left, dirichletProd_fock_smul_left,
    dirichletProd_ket, h1, h2, h3, h5, h6, h7, h8, h9]
  ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Coordinate evaluations of $\ket{\psi} \odot \ket{\psi}$ at $p^4, p^3 q, p^2 q^2, p q^3, q^4$
and vanishing outside those five indices for distinct primes $p \ne q$. -/
theorem dirichletProd_twoSiteState_coords {p q : Nat.Primes} (hpq : p ≠ q) (x₀ x₁ x₂ : ℂ) :
    let ψ := twoSiteState p q x₀ x₁ x₂
    dirichletProd ψ ψ ((p : ℕ+) ^ 4) = x₀ ^ 2 ∧
    dirichletProd ψ ψ ((p : ℕ+) ^ 3 * (q : ℕ+)) = 2 * x₀ * x₁ ∧
    dirichletProd ψ ψ ((p : ℕ+) ^ 2 * (q : ℕ+) ^ 2) = 2 * x₀ * x₂ + x₁ ^ 2 ∧
    dirichletProd ψ ψ ((p : ℕ+) * (q : ℕ+) ^ 3) = 2 * x₁ * x₂ ∧
    dirichletProd ψ ψ ((q : ℕ+) ^ 4) = x₂ ^ 2 ∧
    ∀ m : ℕ+, m ∉ ({(p : ℕ+) ^ 4, (p : ℕ+) ^ 3 * (q : ℕ+), (p : ℕ+) ^ 2 * (q : ℕ+) ^ 2,
      (p : ℕ+) * (q : ℕ+) ^ 3, (q : ℕ+) ^ 4} : Finset ℕ+) → dirichletProd ψ ψ m = 0 := by
  let v : ℕ → ℕ → ℕ+ := fun a b ↦ (p : ℕ+) ^ a * (q : ℕ+) ^ b
  have hveq : ∀ a b c d, v a b = v c d ↔ a = c ∧ b = d := fun _ _ _ _ ↦ prime_pow_pair_eq_iff hpq
  have h40 : (p : ℕ+) ^ 4 = v 4 0 := by simp [v]
  have h31 : (p : ℕ+) ^ 3 * (q : ℕ+) = v 3 1 := by simp [v]
  have h22 : (p : ℕ+) ^ 2 * (q : ℕ+) ^ 2 = v 2 2 := by simp [v]
  have h13 : (p : ℕ+) * (q : ℕ+) ^ 3 = v 1 3 := by simp [v]
  have h04 : (q : ℕ+) ^ 4 = v 0 4 := by simp [v]
  have hpt : ∀ m : ℕ+,
      dirichletProd (twoSiteState p q x₀ x₁ x₂) (twoSiteState p q x₀ x₁ x₂) m =
        x₀ ^ 2 * ket (v 4 0) m + (2 * x₀ * x₁) * ket (v 3 1) m +
          (2 * x₀ * x₂ + x₁ ^ 2) * ket (v 2 2) m + (2 * x₁ * x₂) * ket (v 1 3) m +
          x₂ ^ 2 * ket (v 0 4) m := fun m ↦ by
    rw [dirichletProd_twoSiteState_eq, h40, h31, h22, h13, h04]; rfl
  dsimp only
  refine ⟨by rw [hpt, h40]; simp [ket_apply, hveq], by rw [hpt, h31]; simp [ket_apply, hveq],
    by rw [hpt, h22]; simp [ket_apply, hveq], by rw [hpt, h13]; simp [ket_apply, hveq],
    by rw [hpt, h04]; simp [ket_apply, hveq], fun m hm ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, h40, h31, h22, h13, h04] at hm
  rw [hpt]; simp [ket_apply, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]

/-- Explicit squared-norm functional on two-site two-particle states:
$F(x_0, x_1, x_2) = |x_0|^4 + 4|x_1|^2(|x_0|^2 + |x_2|^2) + |x_2|^4 + |2 x_0 x_2 + x_1^2|^2$. -/
noncomputable def twoSiteF (x₀ x₁ x₂ : ℂ) : ℝ :=
  ‖x₀‖ ^ 4 + 4 * ‖x₁‖ ^ 2 * (‖x₀‖ ^ 2 + ‖x₂‖ ^ 2) + ‖x₂‖ ^ 4 + ‖2 * x₀ * x₂ + x₁ ^ 2‖ ^ 2

/-- For distinct primes $p \ne q$, $\|\ket{\psi} \odot \ket{\psi}\|^2 = F(x_0, x_1, x_2)$. -/
theorem symProdSqNorm_twoSiteState {p q : Nat.Primes} (hpq : p ≠ q) (x₀ x₁ x₂ : ℂ) :
    ∑' m : ℕ+, ‖dirichletProd (twoSiteState p q x₀ x₁ x₂) (twoSiteState p q x₀ x₁ x₂) m‖ ^ 2 =
      twoSiteF x₀ x₁ x₂ := by
  let v : ℕ → ℕ → ℕ+ := fun a b ↦ (p : ℕ+) ^ a * (q : ℕ+) ^ b
  have hveq : ∀ a b c d, v a b = v c d ↔ a = c ∧ b = d := fun _ _ _ _ ↦ prime_pow_pair_eq_iff hpq
  have h40 : (p : ℕ+) ^ 4 = v 4 0 := by simp [v]
  have h31 : (p : ℕ+) ^ 3 * (q : ℕ+) = v 3 1 := by simp [v]
  have h22 : (p : ℕ+) ^ 2 * (q : ℕ+) ^ 2 = v 2 2 := by simp [v]
  have h13 : (p : ℕ+) * (q : ℕ+) ^ 3 = v 1 3 := by simp [v]
  have h04 : (q : ℕ+) ^ 4 = v 0 4 := by simp [v]
  obtain ⟨c40, c31, c22, c13, c04, coff⟩ := dirichletProd_twoSiteState_coords hpq x₀ x₁ x₂
  rw [tsum_eq_sum (s := ({(p : ℕ+) ^ 4, (p : ℕ+) ^ 3 * (q : ℕ+), (p : ℕ+) ^ 2 * (q : ℕ+) ^ 2,
    (p : ℕ+) * (q : ℕ+) ^ 3, (q : ℕ+) ^ 4} : Finset ℕ+))]
  · rw [Finset.sum_insert (by rw [h40, h31, h22, h13, h04]; simp [hveq]),
      Finset.sum_insert (by rw [h31, h22, h13, h04]; simp [hveq]),
      Finset.sum_insert (by rw [h22, h13, h04]; simp [hveq]),
      Finset.sum_insert (by rw [h13, h04]; simp [hveq]),
      Finset.sum_singleton, c40, c31, c22, c13, c04, twoSiteF]
    simp only [norm_pow, norm_mul, Complex.norm_ofNat]; ring
  · intro m hm; simp [coff m hm]

/-- Uniform phase-shift invariance of $F$:
$F(e^{i\phi} x_0, e^{i\phi} x_1, e^{i\phi} x_2) = F(x_0, x_1, x_2)$. -/
theorem twoSiteF_phase_invariant (φ : ℝ) (x₀ x₁ x₂ : ℂ) :
    twoSiteF (Complex.exp (Complex.I * φ) * x₀) (Complex.exp (Complex.I * φ) * x₁)
      (Complex.exp (Complex.I * φ) * x₂) = twoSiteF x₀ x₁ x₂ := by
  have he : ‖Complex.exp (Complex.I * φ)‖ = 1 := by simp
  have hlast : 2 * (Complex.exp (Complex.I * φ) * x₀) * (Complex.exp (Complex.I * φ) * x₂) +
      (Complex.exp (Complex.I * φ) * x₁) ^ 2 =
      Complex.exp (Complex.I * φ) ^ 2 * (2 * x₀ * x₂ + x₁ ^ 2) := by ring
  unfold twoSiteF
  rw [hlast, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, he]; ring

/-- Expanded form of $F$, noting that
$4 \mathrm{Re}(x_0 x_2 \overline{x_1}^2) = 2(x_0 \overline{x_1}^2 x_2 +
\overline{x_0} x_1^2 \overline{x_2})$. -/
theorem twoSiteF_eq_expanded (x₀ x₁ x₂ : ℂ) :
    twoSiteF x₀ x₁ x₂ =
      ‖x₀‖ ^ 4 + ‖x₁‖ ^ 4 + ‖x₂‖ ^ 4 +
        4 * (‖x₀‖ ^ 2 * ‖x₁‖ ^ 2 + ‖x₁‖ ^ 2 * ‖x₂‖ ^ 2 + ‖x₂‖ ^ 2 * ‖x₀‖ ^ 2) +
        4 * (x₀ * x₂ * star (x₁ ^ 2)).re := by
  have hmid : ‖2 * x₀ * x₂ + x₁ ^ 2‖ ^ 2 =
      4 * ‖x₀‖ ^ 2 * ‖x₂‖ ^ 2 + ‖x₁‖ ^ 4 + 4 * (x₀ * x₂ * star (x₁ ^ 2)).re := by
    rw [norm_sq_eq_re_mul_star]
    have hst : (2 * x₀ * x₂ + x₁ ^ 2) * star (2 * x₀ * x₂ + x₁ ^ 2) =
        4 * (x₀ * star x₀) * (x₂ * star x₂) + (x₁ * star x₁) ^ 2 +
          2 * (x₀ * x₂ * star (x₁ ^ 2) + star (x₀ * x₂ * star (x₁ ^ 2))) := by
      simp only [star_add, star_mul, star_pow, star_ofNat, star_star]; ring
    rw [hst, mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq,
      add_star_eq_two_re]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, sq]
    norm_num; ring
  unfold twoSiteF; rw [hmid]; ring

/-- Modified form of $F$ on the unit sphere $|x_0|^2 + |x_1|^2 + |x_2|^2 = 1$. -/
theorem twoSiteF_eq_modified {x₀ x₁ x₂ : ℂ} (hnorm : ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = 1) :
    twoSiteF x₀ x₁ x₂ =
      1 + 2 * (‖x₀‖ ^ 2 * ‖x₁‖ ^ 2 + ‖x₁‖ ^ 2 * ‖x₂‖ ^ 2 + ‖x₂‖ ^ 2 * ‖x₀‖ ^ 2) +
        4 * (x₀ * x₂ * star (x₁ ^ 2)).re := by
  rw [twoSiteF_eq_expanded]
  have hsq : (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) ^ 2 = 1 := by rw [hnorm]; norm_num
  linarith

/-! ### Section 2: Reduced Functionals, Global Maximum, and Erratum 8 -/

/-- Reduced Case-$+$ amplitude functional
$F_+(r_0, r_2) = (1 - r_0^2 - r_2^2)(r_0 + r_2)^2 + r_0^2 r_2^2$. -/
def FPlus (r₀ r₂ : ℝ) : ℝ :=
  (1 - r₀ ^ 2 - r₂ ^ 2) * (r₀ + r₂) ^ 2 + r₀ ^ 2 * r₂ ^ 2

theorem FPlus_eq (r₀ r₂ : ℝ) :
    FPlus r₀ r₂ = (1 - r₀ ^ 2 - r₂ ^ 2) * (r₀ + r₂) ^ 2 + r₀ ^ 2 * r₂ ^ 2 := by rfl

/-- Reduced Case-$-$ amplitude functional
$F_-(r_0, r_2) = (1 - r_0^2 - r_2^2)(r_0 - r_2)^2 + r_0^2 r_2^2$. -/
def FMinus (r₀ r₂ : ℝ) : ℝ :=
  (1 - r₀ ^ 2 - r₂ ^ 2) * (r₀ - r₂) ^ 2 + r₀ ^ 2 * r₂ ^ 2

theorem FMinus_eq (r₀ r₂ : ℝ) :
    FMinus r₀ r₂ = (1 - r₀ ^ 2 - r₂ ^ 2) * (r₀ - r₂) ^ 2 + r₀ ^ 2 * r₂ ^ 2 := by rfl

private lemma twoSiteF_eq_one_add_two_FPlus_sub {x₀ x₁ x₂ : ℂ}
    (hnorm : ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = 1) :
    twoSiteF x₀ x₁ x₂ = 1 + 2 * FPlus ‖x₀‖ ‖x₂‖ -
      4 * (‖x₀‖ * ‖x₂‖ * ‖x₁‖ ^ 2 - (x₀ * x₂ * star (x₁ ^ 2)).re) := by
  rw [twoSiteF_eq_modified hnorm, FPlus_eq]
  have hr1 : 1 - ‖x₀‖ ^ 2 - ‖x₂‖ ^ 2 = ‖x₁‖ ^ 2 := by linarith
  rw [hr1]; ring

private lemma twoSiteF_eq_one_add_two_FMinus_add {x₀ x₁ x₂ : ℂ}
    (hnorm : ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = 1) :
    twoSiteF x₀ x₁ x₂ = 1 + 2 * FMinus ‖x₀‖ ‖x₂‖ +
      4 * (‖x₀‖ * ‖x₂‖ * ‖x₁‖ ^ 2 + (x₀ * x₂ * star (x₁ ^ 2)).re) := by
  rw [twoSiteF_eq_modified hnorm, FMinus_eq]
  have hr1 : 1 - ‖x₀‖ ^ 2 - ‖x₂‖ ^ 2 = ‖x₁‖ ^ 2 := by linarith
  rw [hr1]; ring

private lemma abs_re_phaseTerm_le (x₀ x₁ x₂ : ℂ) :
    |(x₀ * x₂ * star (x₁ ^ 2)).re| ≤ ‖x₀‖ * ‖x₂‖ * ‖x₁‖ ^ 2 := by
  have h1 : |(x₀ * x₂ * star (x₁ ^ 2)).re| ≤ ‖x₀ * x₂ * star (x₁ ^ 2)‖ := Complex.abs_re_le_norm _
  simpa [norm_mul, norm_star, norm_pow] using h1

/-- Global lower bound: $F(x_0, x_1, x_2) \ge 1$ on the unit sphere
$|x_0|^2 + |x_1|^2 + |x_2|^2 = 1$. -/
theorem one_le_twoSiteF {x₀ x₁ x₂ : ℂ} (hnorm : ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = 1) :
    1 ≤ twoSiteF x₀ x₁ x₂ := by
  rw [twoSiteF_eq_one_add_two_FMinus_add hnorm]
  have hFm : 0 ≤ FMinus ‖x₀‖ ‖x₂‖ := by
    rw [FMinus_eq]; have hr1 : 0 ≤ 1 - ‖x₀‖ ^ 2 - ‖x₂‖ ^ 2 := by nlinarith [sq_nonneg ‖x₁‖]
    positivity
  linarith [(abs_le.mp (abs_re_phaseTerm_le x₀ x₁ x₂)).1]

private lemma four_div_seven_sub_FPlus (r₀ r₂ : ℝ) :
    4 / 7 - FPlus r₀ r₂ =
      7 / 16 * ((r₀ + r₂) ^ 2 - 8 / 7) ^ 2 +
        (r₀ - r₂) ^ 2 * (9 / 16 * (r₀ + r₂) ^ 2 + 1 / 4 * r₀ * r₂) := by
  rw [FPlus_eq]; ring

/-- Sharp global maximum: $F(x_0, x_1, x_2) \le 15/7$ on the unit sphere
$|x_0|^2 + |x_1|^2 + |x_2|^2 = 1$. -/
theorem twoSiteF_le_fifteen_div_seven {x₀ x₁ x₂ : ℂ}
    (hnorm : ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = 1) :
    twoSiteF x₀ x₁ x₂ ≤ 15 / 7 := by
  rw [twoSiteF_eq_one_add_two_FPlus_sub hnorm]
  have hFp : 0 ≤ 4 / 7 - FPlus ‖x₀‖ ‖x₂‖ := by rw [four_div_seven_sub_FPlus]; positivity
  linarith [(abs_le.mp (abs_re_phaseTerm_le x₀ x₁ x₂)).2]

/-- Exact global maximizer characterization: on the unit sphere $|x_0|^2 + |x_1|^2 + |x_2|^2 = 1$,
$F(x_0, x_1, x_2) = 15/7$ if and only if $|x_0|^2 = |x_2|^2 = 2/7$, $|x_1|^2 = 3/7$, and
$x_0 x_2 \overline{x_1^2} = 6/49$ (equivalently $2\theta_1 \equiv \theta_0 + \theta_2 \pmod{2\pi}$).
-/
theorem twoSiteF_eq_fifteen_div_seven_iff {x₀ x₁ x₂ : ℂ}
    (hnorm : ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = 1) :
    twoSiteF x₀ x₁ x₂ = 15 / 7 ↔
      ‖x₀‖ ^ 2 = 2 / 7 ∧ ‖x₁‖ ^ 2 = 3 / 7 ∧ ‖x₂‖ ^ 2 = 2 / 7 ∧
        x₀ * x₂ * star (x₁ ^ 2) = ((6 / 49 : ℝ) : ℂ) := by
  constructor
  · intro heq
    rw [twoSiteF_eq_one_add_two_FPlus_sub hnorm] at heq
    have hFp_nn : 0 ≤ 4 / 7 - FPlus ‖x₀‖ ‖x₂‖ := by rw [four_div_seven_sub_FPlus]; positivity
    have hph_nn : 0 ≤ ‖x₀‖ * ‖x₂‖ * ‖x₁‖ ^ 2 - (x₀ * x₂ * star (x₁ ^ 2)).re := by
      linarith [(abs_le.mp (abs_re_phaseTerm_le x₀ x₁ x₂)).2]
    have hFp0 : 4 / 7 - FPlus ‖x₀‖ ‖x₂‖ = 0 := by linarith
    have hph0 : (x₀ * x₂ * star (x₁ ^ 2)).re = ‖x₀‖ * ‖x₂‖ * ‖x₁‖ ^ 2 := by linarith
    rw [four_div_seven_sub_FPlus] at hFp0
    have ht1 : 0 ≤ 7 / 16 * ((‖x₀‖ + ‖x₂‖) ^ 2 - 8 / 7) ^ 2 := by positivity
    have ht2 : 0 ≤ (‖x₀‖ - ‖x₂‖) ^ 2 * (9 / 16 * (‖x₀‖ + ‖x₂‖) ^ 2 + 1 / 4 * ‖x₀‖ * ‖x₂‖) := by
      positivity
    have hsum_sq : (‖x₀‖ + ‖x₂‖) ^ 2 = 8 / 7 := by nlinarith
    have hpos_fac : 0 < 9 / 16 * (‖x₀‖ + ‖x₂‖) ^ 2 + 1 / 4 * ‖x₀‖ * ‖x₂‖ := by
      rw [hsum_sq]; positivity
    have hdiff0 : (‖x₀‖ - ‖x₂‖) ^ 2 = 0 := by nlinarith
    have h02 : ‖x₀‖ = ‖x₂‖ := by nlinarith
    have hr0_sq : ‖x₀‖ ^ 2 = 2 / 7 := by nlinarith
    have hr2_sq : ‖x₂‖ ^ 2 = 2 / 7 := by rw [← h02]; exact hr0_sq
    have hr1_sq : ‖x₁‖ ^ 2 = 3 / 7 := by linarith
    let z : ℂ := x₀ * x₂ * star (x₁ ^ 2)
    have hprod_re : z.re = 6 / 49 := by rw [hph0, ← h02, ← sq, hr0_sq, hr1_sq]; norm_num
    have hnorm_z : ‖z‖ ^ 2 = (6 / 49 : ℝ) ^ 2 := by
      simp only [z, norm_mul, norm_star, norm_pow]
      calc (‖x₀‖ * ‖x₂‖ * ‖x₁‖ ^ 2) ^ 2 = ‖x₀‖ ^ 2 * ‖x₂‖ ^ 2 * (‖x₁‖ ^ 2) ^ 2 := by ring
        _ = (6 / 49 : ℝ) ^ 2 := by rw [hr0_sq, hr2_sq, hr1_sq]; norm_num
    have him0 : z.im = 0 := by
      have hsq : z.re * z.re + z.im * z.im = (6 / 49 : ℝ) ^ 2 := by
        rw [← Complex.normSq_apply, ← Complex.sq_norm, hnorm_z]
      rw [hprod_re] at hsq; nlinarith
    refine ⟨hr0_sq, hr1_sq, hr2_sq,
      Complex.ext (by rw [hprod_re, Complex.ofReal_re]) (by rw [him0, Complex.ofReal_im])⟩
  · rintro ⟨hr0, hr1, hr2, hph⟩
    rw [twoSiteF_eq_modified hnorm, hr0, hr1, hr2, hph]; simp; norm_num

/-- Auxiliary quarter-circle expression from the direct-maximum argument of Appendix Subsection
7.3: $g(r_0, r_2) = r_0^4 + 4(1 - r_0^2 - r_2^2)(r_0^2 + r_2^2) + r_2^4$. -/
def twoSiteQuarterCircleAux (r₀ r₂ : ℝ) : ℝ :=
  r₀ ^ 4 + 4 * (1 - r₀ ^ 2 - r₂ ^ 2) * (r₀ ^ 2 + r₂ ^ 2) + r₂ ^ 4

/-- Erratum 8 counterexample (`arXiv:2609.21438v1`, Appendix Subsection 7.3): on the quarter-circle
$r_0^2 + r_2^2 = 1/2$, the auxiliary expression evaluates to $9/8$ at $(1/2, 1/2)$ and $5/4$ at
$(1/\sqrt{2}, 0)$, so it is not maximized at $r_0 = r_2$. -/
theorem erratum_quarter_circle_not_max :
    (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 / 2 ∧
    (1 / Real.sqrt 2) ^ 2 + (0 : ℝ) ^ 2 = 1 / 2 ∧
    twoSiteQuarterCircleAux (1 / 2) (1 / 2) = 9 / 8 ∧
    twoSiteQuarterCircleAux (1 / Real.sqrt 2) 0 = 5 / 4 ∧
    twoSiteQuarterCircleAux (1 / 2) (1 / 2) < twoSiteQuarterCircleAux (1 / Real.sqrt 2) 0 := by
  have hs : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [one_div_pow, Real.sq_sqrt (by norm_num)]
  have hs4 : (1 / Real.sqrt 2) ^ 4 = 1 / 4 := by
    calc (1 / Real.sqrt 2) ^ 4 = ((1 / Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 1 / 4 := by rw [hs]; norm_num
  unfold twoSiteQuarterCircleAux
  refine ⟨by norm_num, by rw [hs]; norm_num, by norm_num, by rw [hs4, hs]; norm_num, ?_⟩
  rw [hs4, hs]; norm_num

/-- Sharp behavior of `twoSiteQuarterCircleAux` on any quarter-circle $r_0^2 + r_2^2 = r^2$: it
attains its *minimum* at $r_0 = r_2 = r/\sqrt{2}$ and its *maximum* at $(r, 0)$ and $(0, r)$. -/
theorem twoSiteQuarterCircleAux_min_at_diag {r₀ r₂ r : ℝ} (hr : r₀ ^ 2 + r₂ ^ 2 = r ^ 2) :
    twoSiteQuarterCircleAux (r / Real.sqrt 2) (r / Real.sqrt 2) ≤ twoSiteQuarterCircleAux r₀ r₂ ∧
      twoSiteQuarterCircleAux r₀ r₂ ≤ twoSiteQuarterCircleAux r 0 := by
  have hs2 : (r / Real.sqrt 2) ^ 2 = r ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hs4 : (r / Real.sqrt 2) ^ 4 = r ^ 4 / 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]; ring
  have hr4 : r ^ 4 = (r₀ ^ 2 + r₂ ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← hr]
  unfold twoSiteQuarterCircleAux; rw [hs4, hs2, hr]
  constructor <;> nlinarith [sq_nonneg (r₀ ^ 2 - r₂ ^ 2), sq_nonneg (r₀ * r₂), hr, hr4]

/-! ### Section 3: Critical-Point System, Fréchet Stationarity, and Phase Dichotomy -/

/-- Critical-point system for `twoSiteF` on the unit sphere $S^5$. -/
def IsTwoSiteCP (x₀ x₁ x₂ : ℂ) (lam : ℝ) : Prop :=
  ((‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₀ + x₁ ^ 2 * star x₂ = (lam : ℂ) * x₀ ∧
  ((‖x₀‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₁ + 2 * x₀ * star x₁ * x₂ = (lam : ℂ) * x₁ ∧
  ((‖x₁‖ ^ 2 + ‖x₀‖ ^ 2 : ℝ) : ℂ) * x₂ + x₁ ^ 2 * star x₀ = (lam : ℂ) * x₂

theorem isTwoSiteCP_iff (x₀ x₁ x₂ : ℂ) (lam : ℝ) :
    IsTwoSiteCP x₀ x₁ x₂ lam ↔
      ((‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₀ + x₁ ^ 2 * star x₂ = (lam : ℂ) * x₀ ∧
      ((‖x₀‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₁ + 2 * x₀ * star x₁ * x₂ = (lam : ℂ) * x₁ ∧
      ((‖x₁‖ ^ 2 + ‖x₀‖ ^ 2 : ℝ) : ℂ) * x₂ + x₁ ^ 2 * star x₀ = (lam : ℂ) * x₂ := by rfl

/-- Any complex Lagrange multiplier $\lambda \in \mathbb{C}$ satisfying on
the unit sphere is automatically real and equals $F(x_0, x_1, x_2) - 1$. -/
theorem isTwoSiteCP_complex_lam_eq {x₀ x₁ x₂ lam : ℂ}
    (hnorm : ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = 1)
    (h1 : ((‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₀ + x₁ ^ 2 * star x₂ = lam * x₀)
    (h2 : ((‖x₀‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₁ + 2 * x₀ * star x₁ * x₂ = lam * x₁)
    (h3 : ((‖x₁‖ ^ 2 + ‖x₀‖ ^ 2 : ℝ) : ℂ) * x₂ + x₁ ^ 2 * star x₀ = lam * x₂) :
    lam = ((twoSiteF x₀ x₁ x₂ - 1 : ℝ) : ℂ) ∧ lam.im = 0 := by
  have hcomb :
      star x₀ * (((‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₀ + x₁ ^ 2 * star x₂) +
      star x₁ * (((‖x₀‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₁ + 2 * x₀ * star x₁ * x₂) +
      star x₂ * (((‖x₁‖ ^ 2 + ‖x₀‖ ^ 2 : ℝ) : ℂ) * x₂ + x₁ ^ 2 * star x₀) =
      lam * (star x₀ * x₀ + star x₁ * x₁ + star x₂ * x₂) := by rw [h1, h2, h3]; ring
  have hrhs : star x₀ * x₀ + star x₁ * x₁ + star x₂ * x₂ = 1 := by
    rw [star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq]
    exact_mod_cast hnorm
  have hlam : lam = ((twoSiteF x₀ x₁ x₂ - 1 : ℝ) : ℂ) := by
    rw [hrhs, mul_one] at hcomb; rw [← hcomb, twoSiteF_eq_modified hnorm]
    have hrearr :
        star x₀ * (((‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₀ + x₁ ^ 2 * star x₂) +
        star x₁ * (((‖x₀‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₁ + 2 * x₀ * star x₁ * x₂) +
        star x₂ * (((‖x₁‖ ^ 2 + ‖x₀‖ ^ 2 : ℝ) : ℂ) * x₂ + x₁ ^ 2 * star x₀) =
        ((‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * (star x₀ * x₀) +
        ((‖x₀‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * (star x₁ * x₁) +
        ((‖x₁‖ ^ 2 + ‖x₀‖ ^ 2 : ℝ) : ℂ) * (star x₂ * x₂) +
        2 * (x₀ * x₂ * star (x₁ ^ 2) + star (x₀ * x₂ * star (x₁ ^ 2))) := by
      simp only [star_mul, star_pow, star_star]; ring
    rw [hrearr, star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq,
      add_star_eq_two_re]
    push_cast; ring
  exact ⟨hlam, by rw [hlam, Complex.ofReal_im]⟩

/-- For any critical point on the unit sphere, $\lambda = F(x_0, x_1, x_2) - 1$. -/
theorem isTwoSiteCP_lam_eq {x₀ x₁ x₂ : ℂ} {lam : ℝ}
    (hnorm : ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = 1) (hcp : IsTwoSiteCP x₀ x₁ x₂ lam) :
    lam = twoSiteF x₀ x₁ x₂ - 1 := by
  exact_mod_cast (isTwoSiteCP_complex_lam_eq hnorm hcp.1 hcp.2.1 hcp.2.2).1

private noncomputable def proj₀ : (ℂ × ℂ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)
private noncomputable def proj₁ : (ℂ × ℂ × ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))
private noncomputable def proj₂ : (ℂ × ℂ × ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))
private lemma proj₀_apply (w : ℂ × ℂ × ℂ) : proj₀ w = w.1 := rfl
private lemma proj₁_apply (w : ℂ × ℂ × ℂ) : proj₁ w = w.2.1 := rfl
private lemma proj₂_apply (w : ℂ × ℂ × ℂ) : proj₂ w = w.2.2 := rfl

private noncomputable def reInner (c : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) (star c))
private lemma reInner_apply (c v : ℂ) : reInner c v = (star c * v).re := rfl

private lemma re_star_ofReal_mul (r : ℝ) (c v : ℂ) :
    (star ((r : ℂ) * c) * v).re = r * (star c * v).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma hasFDerivAt_norm_sq_proj (L : (ℂ × ℂ × ℂ) →L[ℝ] ℂ) (y : ℂ × ℂ × ℂ) :
    HasFDerivAt (fun w ↦ ‖L w‖ ^ 2) ((2 : ℝ) • (reInner (L y)).comp L) y := by
  have heq : (fun w ↦ ‖L w‖ ^ 2) = fun w ↦ Complex.reCLM (L w * Complex.conjCLE (L w)) :=
    funext fun w ↦ norm_sq_eq_re_mul_star (L w)
  rw [heq]
  have h := Complex.reCLM.hasFDerivAt.comp y
    (L.hasFDerivAt.mul (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp y L.hasFDerivAt))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [reInner_apply, Complex.mul_re]; ring

private noncomputable def twoSiteGrad0 (x₀ x₁ x₂ : ℂ) : ℂ :=
  ((‖x₀‖ ^ 2 + 2 * ‖x₁‖ ^ 2 + 2 * ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₀ + x₁ ^ 2 * star x₂
private noncomputable def twoSiteGrad1 (x₀ x₁ x₂ : ℂ) : ℂ :=
  ((2 * ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + 2 * ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₁ + 2 * x₀ * star x₁ * x₂
private noncomputable def twoSiteGrad2 (x₀ x₁ x₂ : ℂ) : ℂ :=
  ((2 * ‖x₀‖ ^ 2 + 2 * ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₂ + x₁ ^ 2 * star x₀

/-- Real Fréchet derivative linear functional $D F(x_0, x_1, x_2) : \mathbb{C}^3 \to \mathbb{R}$. -/
noncomputable def twoSiteFDeriv (x₀ x₁ x₂ : ℂ) : (ℂ × ℂ × ℂ) →L[ℝ] ℝ :=
  (4 : ℝ) • ((reInner (twoSiteGrad0 x₀ x₁ x₂)).comp proj₀ +
    (reInner (twoSiteGrad1 x₀ x₁ x₂)).comp proj₁ +
    (reInner (twoSiteGrad2 x₀ x₁ x₂)).comp proj₂)

/-- Explicit evaluation of `twoSiteFDeriv` at a tangent vector $(v_0, v_1, v_2)$. -/
theorem twoSiteFDeriv_apply (x₀ x₁ x₂ v₀ v₁ v₂ : ℂ) :
    twoSiteFDeriv x₀ x₁ x₂ (v₀, v₁, v₂) =
      4 * (star (((‖x₀‖ ^ 2 + 2 * ‖x₁‖ ^ 2 + 2 * ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₀ + x₁ ^ 2 * star x₂) * v₀ +
        star (((2 * ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + 2 * ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₁ +
          2 * x₀ * star x₁ * x₂) * v₁ +
        star (((2 * ‖x₀‖ ^ 2 + 2 * ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₂ +
          x₁ ^ 2 * star x₀) * v₂).re := by
  simp [twoSiteFDeriv, twoSiteGrad0, twoSiteGrad1, twoSiteGrad2, reInner_apply,
    proj₀_apply, proj₁_apply, proj₂_apply]; ring

private lemma hasFDerivAt_twoSite_cross (x₀ x₁ x₂ : ℂ) :
    HasFDerivAt (fun w : ℂ × ℂ × ℂ ↦ 4 * (w.1 * w.2.2 * star (w.2.1 ^ 2)).re)
      ((4 : ℝ) • ((reInner (x₁ ^ 2 * star x₂)).comp proj₀ +
        (reInner (2 * x₀ * star x₁ * x₂)).comp proj₁ +
        (reInner (x₁ ^ 2 * star x₀)).comp proj₂)) (x₀, x₁, x₂) := by
  let y : ℂ × ℂ × ℂ := (x₀, x₁, x₂)
  have hc1 := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp y proj₁.hasFDerivAt
  have hmul := (proj₀.hasFDerivAt.mul proj₂.hasFDerivAt).mul (hc1.mul hc1)
  have hre := (Complex.reCLM.hasFDerivAt.comp y hmul).const_mul (4 : ℝ)
  have hfn : (fun w : ℂ × ℂ × ℂ ↦ 4 * (w.1 * w.2.2 * star (w.2.1 ^ 2)).re) =
      fun w ↦ 4 * Complex.reCLM (proj₀ w * proj₂ w *
        (Complex.conjCLE (proj₁ w) * Complex.conjCLE (proj₁ w))) :=
    funext fun w ↦ by simp [proj₀_apply, proj₁_apply, proj₂_apply, sq, star_mul]
  rw [hfn]
  refine hre.congr_fderiv (ContinuousLinearMap.ext fun ⟨v₀, v₁, v₂⟩ ↦ ?_)
  simp [reInner_apply, proj₀_apply, proj₁_apply, proj₂_apply, Complex.mul_re, sq, y]; ring

/-- Explicit real Fréchet derivative of `twoSiteF` on $\mathbb{C}^3$. -/
theorem hasFDerivAt_twoSiteF (x₀ x₁ x₂ : ℂ) :
    HasFDerivAt (fun y : ℂ × ℂ × ℂ ↦ twoSiteF y.1 y.2.1 y.2.2)
      (twoSiteFDeriv x₀ x₁ x₂) (x₀, x₁, x₂) := by
  let y : ℂ × ℂ × ℂ := (x₀, x₁, x₂)
  have h0 := hasFDerivAt_norm_sq_proj proj₀ y
  have h1 := hasFDerivAt_norm_sq_proj proj₁ y
  have h2 := hasFDerivAt_norm_sq_proj proj₂ y
  have hnorm_part := ((((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)).add
    ((((h0.mul h1).add (h1.mul h2)).add (h2.mul h0)).const_mul (4 : ℝ)))
  have htot := hnorm_part.add (hasFDerivAt_twoSite_cross x₀ x₁ x₂)
  have hfn : (fun w : ℂ × ℂ × ℂ ↦ twoSiteF w.1 w.2.1 w.2.2) =
      fun w ↦ (‖proj₀ w‖ ^ 2) ^ 2 + (‖proj₁ w‖ ^ 2) ^ 2 + (‖proj₂ w‖ ^ 2) ^ 2 +
        4 * (‖proj₀ w‖ ^ 2 * ‖proj₁ w‖ ^ 2 + ‖proj₁ w‖ ^ 2 * ‖proj₂ w‖ ^ 2 +
          ‖proj₂ w‖ ^ 2 * ‖proj₀ w‖ ^ 2) +
        4 * (w.1 * w.2.2 * star (w.2.1 ^ 2)).re :=
    funext fun w ↦ by
      rw [twoSiteF_eq_expanded]; simp only [proj₀_apply, proj₁_apply, proj₂_apply]; ring
  rw [hfn]
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun ⟨v₀, v₁, v₂⟩ ↦ ?_)
  simp only [twoSiteFDeriv, twoSiteGrad0, twoSiteGrad1, twoSiteGrad2,
    add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat, smul_eq_mul,
    reInner_apply, proj₀_apply, proj₁_apply, proj₂_apply,
    star_add, add_mul, Complex.add_re, re_star_ofReal_mul, y]
  ring

/-- Exact Wirtinger / Fréchet Lagrange-multiplier equivalence on the unit sphere $S^5$:
$(x_0, x_1, x_2)$ satisfies for some $\lambda \in \mathbb{R}$ if and only if
$D F(x_0, x_1, x_2)$ vanishes on the tangent space
$\{(v_0, v_1, v_2) \in \mathbb{C}^3 : \mathrm{Re}(\overline{x_0} v_0 + \overline{x_1} v_1 +
\overline{x_2} v_2) = 0\}$. -/
theorem exists_isTwoSiteCP_iff_tangent_fderiv_eq_zero {x₀ x₁ x₂ : ℂ}
    (hnorm : ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = 1) :
    (∃ lam : ℝ, IsTwoSiteCP x₀ x₁ x₂ lam) ↔
      ∀ v₀ v₁ v₂ : ℂ, (star x₀ * v₀ + star x₁ * v₁ + star x₂ * v₂).re = 0 →
        fderiv ℝ (fun y : ℂ × ℂ × ℂ ↦ twoSiteF y.1 y.2.1 y.2.2) (x₀, x₁, x₂) (v₀, v₁, v₂) = 0 := by
  have hgrad_eval : ∀ v₀ v₁ v₂ : ℂ,
      fderiv ℝ (fun y : ℂ × ℂ × ℂ ↦ twoSiteF y.1 y.2.1 y.2.2) (x₀, x₁, x₂) (v₀, v₁, v₂) =
        4 * (star (twoSiteGrad0 x₀ x₁ x₂) * v₀ + star (twoSiteGrad1 x₀ x₁ x₂) * v₁ +
          star (twoSiteGrad2 x₀ x₁ x₂) * v₂).re := fun v₀ v₁ v₂ ↦ by
    rw [(hasFDerivAt_twoSiteF x₀ x₁ x₂).fderiv]
    simp [twoSiteFDeriv, reInner_apply, proj₀_apply, proj₁_apply, proj₂_apply]; ring
  have hg0 : twoSiteGrad0 x₀ x₁ x₂ =
      x₀ + (((‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₀ + x₁ ^ 2 * star x₂) := by
    unfold twoSiteGrad0
    rw [show ‖x₀‖ ^ 2 + 2 * ‖x₁‖ ^ 2 + 2 * ‖x₂‖ ^ 2 = 1 + (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) by linarith]
    push_cast; ring
  have hg1 : twoSiteGrad1 x₀ x₁ x₂ =
      x₁ + (((‖x₀‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₁ + 2 * x₀ * star x₁ * x₂) := by
    unfold twoSiteGrad1
    rw [show 2 * ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + 2 * ‖x₂‖ ^ 2 = 1 + (‖x₀‖ ^ 2 + ‖x₂‖ ^ 2) by linarith]
    push_cast; ring
  have hg2 : twoSiteGrad2 x₀ x₁ x₂ =
      x₂ + (((‖x₁‖ ^ 2 + ‖x₀‖ ^ 2 : ℝ) : ℂ) * x₂ + x₁ ^ 2 * star x₀) := by
    unfold twoSiteGrad2
    rw [show 2 * ‖x₀‖ ^ 2 + 2 * ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = 1 + (‖x₁‖ ^ 2 + ‖x₀‖ ^ 2) by linarith]
    push_cast; ring
  constructor
  · rintro ⟨lam, h1, h2, h3⟩ v₀ v₁ v₂ htan
    rw [hgrad_eval, hg0, hg1, hg2, h1, h2, h3]
    have hcomb : star (x₀ + (lam : ℂ) * x₀) * v₀ + star (x₁ + (lam : ℂ) * x₁) * v₁ +
        star (x₂ + (lam : ℂ) * x₂) * v₂ =
        ((1 + lam : ℝ) : ℂ) * (star x₀ * v₀ + star x₁ * v₁ + star x₂ * v₂) := by
      simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [hcomb, Complex.re_ofReal_mul, htan, mul_zero, mul_zero]
  · intro hvan
    let μ : ℝ := (star (twoSiteGrad0 x₀ x₁ x₂) * x₀ + star (twoSiteGrad1 x₀ x₁ x₂) * x₁ +
      star (twoSiteGrad2 x₀ x₁ x₂) * x₂).re
    let w₀ : ℂ := twoSiteGrad0 x₀ x₁ x₂ - (μ : ℂ) * x₀
    let w₁ : ℂ := twoSiteGrad1 x₀ x₁ x₂ - (μ : ℂ) * x₁
    let w₂ : ℂ := twoSiteGrad2 x₀ x₁ x₂ - (μ : ℂ) * x₂
    have hre_sym : ∀ a b : ℂ, (star a * b).re = (star b * a).re := fun a b ↦ by
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have htan_w : (star x₀ * w₀ + star x₁ * w₁ + star x₂ * w₂).re = 0 := by
      have hmul : ∀ c : ℂ, (star c * ((μ : ℂ) * c)).re = μ * ‖c‖ ^ 2 := fun c ↦ by
        rw [mul_left_comm, Complex.re_ofReal_mul, star_mul_self_eq_norm_sq, Complex.ofReal_re]
      have h1 : (star x₀ * w₀ + star x₁ * w₁ + star x₂ * w₂).re =
          (star x₀ * twoSiteGrad0 x₀ x₁ x₂ + star x₁ * twoSiteGrad1 x₀ x₁ x₂ +
            star x₂ * twoSiteGrad2 x₀ x₁ x₂).re - μ * (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by
        simp only [w₀, w₁, w₂, mul_sub, Complex.add_re, Complex.sub_re, hmul]; ring
      rw [h1, hnorm, mul_one]
      simp only [μ, Complex.add_re, hre_sym x₀, hre_sym x₁, hre_sym x₂]; ring
    have h0 := hvan w₀ w₁ w₂ htan_w; rw [hgrad_eval] at h0
    have hnorm_w : ‖w₀‖ ^ 2 + ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 = 0 := by
      have hdecomp : ∀ g x w : ℂ, w = g - (μ : ℂ) * x →
          (star g * w).re = ‖w‖ ^ 2 + μ * (star x * w).re := fun g x w hw ↦ by
        have hg : g = w + (μ : ℂ) * x := by rw [hw]; ring
        rw [hg, star_add, add_mul, Complex.add_re, star_mul_self_eq_norm_sq,
          Complex.ofReal_re, re_star_ofReal_mul]
      have hsplit : (star (twoSiteGrad0 x₀ x₁ x₂) * w₀ + star (twoSiteGrad1 x₀ x₁ x₂) * w₁ +
          star (twoSiteGrad2 x₀ x₁ x₂) * w₂).re = ‖w₀‖ ^ 2 + ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 +
            μ * (star x₀ * w₀ + star x₁ * w₁ + star x₂ * w₂).re := by
        simp only [Complex.add_re]
        rw [hdecomp _ _ w₀ rfl, hdecomp _ _ w₁ rfl, hdecomp _ _ w₂ rfl]; ring
      rw [hsplit, htan_w] at h0; linarith
    have hw0 : w₀ = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg w₀, norm_nonneg w₁, norm_nonneg w₂])
    have hw1 : w₁ = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg w₀, norm_nonneg w₁, norm_nonneg w₂])
    have hw2 : w₂ = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg w₀, norm_nonneg w₁, norm_nonneg w₂])
    refine ⟨μ - 1, ?_, ?_, ?_⟩
    · have h : twoSiteGrad0 x₀ x₁ x₂ = (μ : ℂ) * x₀ := sub_eq_zero.mp hw0
      rw [hg0] at h; rw [Complex.ofReal_sub, Complex.ofReal_one]; linear_combination h
    · have h : twoSiteGrad1 x₀ x₁ x₂ = (μ : ℂ) * x₁ := sub_eq_zero.mp hw1
      rw [hg1] at h; rw [Complex.ofReal_sub, Complex.ofReal_one]; linear_combination h
    · have h : twoSiteGrad2 x₀ x₁ x₂ = (μ : ℂ) * x₂ := sub_eq_zero.mp hw2
      rw [hg2] at h; rw [Complex.ofReal_sub, Complex.ofReal_one]; linear_combination h

/-- Reduced Case-$+$ critical-point equations (`\label{array_4}`, $+$ sign). -/
def IsFPlusCP (r₀ r₂ : ℝ) : Prop :=
  -(r₀ + r₂) ^ 2 * r₀ + (1 - r₀ ^ 2 - r₂ ^ 2) * (r₀ + r₂) + r₀ * r₂ ^ 2 = 0 ∧
  -(r₀ + r₂) ^ 2 * r₂ + (1 - r₀ ^ 2 - r₂ ^ 2) * (r₀ + r₂) + r₀ ^ 2 * r₂ = 0

theorem isFPlusCP_iff (r₀ r₂ : ℝ) :
    IsFPlusCP r₀ r₂ ↔
      -(r₀ + r₂) ^ 2 * r₀ + (1 - r₀ ^ 2 - r₂ ^ 2) * (r₀ + r₂) + r₀ * r₂ ^ 2 = 0 ∧
      -(r₀ + r₂) ^ 2 * r₂ + (1 - r₀ ^ 2 - r₂ ^ 2) * (r₀ + r₂) + r₀ ^ 2 * r₂ = 0 := by rfl

/-- Reduced Case-$-$ critical-point equations (`\label{array_4}`, $-$ sign). -/
def IsFMinusCP (r₀ r₂ : ℝ) : Prop :=
  -(r₀ - r₂) ^ 2 * r₀ + (1 - r₀ ^ 2 - r₂ ^ 2) * (r₀ - r₂) + r₀ * r₂ ^ 2 = 0 ∧
  -(r₀ - r₂) ^ 2 * r₂ - (1 - r₀ ^ 2 - r₂ ^ 2) * (r₀ - r₂) + r₀ ^ 2 * r₂ = 0

theorem isFMinusCP_iff (r₀ r₂ : ℝ) :
    IsFMinusCP r₀ r₂ ↔
      -(r₀ - r₂) ^ 2 * r₀ + (1 - r₀ ^ 2 - r₂ ^ 2) * (r₀ - r₂) + r₀ * r₂ ^ 2 = 0 ∧
      -(r₀ - r₂) ^ 2 * r₂ - (1 - r₀ ^ 2 - r₂ ^ 2) * (r₀ - r₂) + r₀ ^ 2 * r₂ = 0 := by rfl

/-- Phase dichotomy and reduction to: every
interior critical point ($x_0, x_1, x_2 \ne 0$) on the unit sphere has real phase product
$x_0 x_2 \overline{x_1^2} \in \mathbb{R} \setminus \{0\}$, with positive sign yielding
`IsFPlusCP ‖x₀‖ ‖x₂‖` and negative sign yielding `IsFMinusCP ‖x₀‖ ‖x₂‖`. -/
theorem isTwoSiteCP_interior_phase_dichotomy {x₀ x₁ x₂ : ℂ} {lam : ℝ}
    (hnorm : ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = 1)
    (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hcp : IsTwoSiteCP x₀ x₁ x₂ lam) :
    ((x₀ * x₂ * star (x₁ ^ 2)).im = 0 ∧ 0 < (x₀ * x₂ * star (x₁ ^ 2)).re ∧
      IsFPlusCP ‖x₀‖ ‖x₂‖) ∨
    ((x₀ * x₂ * star (x₁ ^ 2)).im = 0 ∧ (x₀ * x₂ * star (x₁ ^ 2)).re < 0 ∧
      IsFMinusCP ‖x₀‖ ‖x₂‖) := by
  let z : ℂ := x₀ * x₂ * star (x₁ ^ 2)
  have h1m : ((‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * ((‖x₀‖ ^ 2 : ℝ) : ℂ) + star z =
      (lam : ℂ) * ((‖x₀‖ ^ 2 : ℝ) : ℂ) := by
    have h := congrArg (star x₀ * ·) hcp.1
    rw [show star x₀ * (((‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₀ + x₁ ^ 2 * star x₂) =
        ((‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * (star x₀ * x₀) + star z by
      simp only [z, star_mul, star_pow, star_star]; ring,
      show star x₀ * ((lam : ℂ) * x₀) = (lam : ℂ) * (star x₀ * x₀) by ring,
      star_mul_self_eq_norm_sq] at h; exact h
  have h2m : ((‖x₀‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * ((‖x₁‖ ^ 2 : ℝ) : ℂ) + 2 * z =
      (lam : ℂ) * ((‖x₁‖ ^ 2 : ℝ) : ℂ) := by
    have h := congrArg (star x₁ * ·) hcp.2.1
    rw [show star x₁ * (((‖x₀‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * x₁ + 2 * x₀ * star x₁ * x₂) =
        ((‖x₀‖ ^ 2 + ‖x₂‖ ^ 2 : ℝ) : ℂ) * (star x₁ * x₁) + 2 * z by
      simp only [z, star_pow]; ring,
      show star x₁ * ((lam : ℂ) * x₁) = (lam : ℂ) * (star x₁ * x₁) by ring,
      star_mul_self_eq_norm_sq] at h; exact h
  have h3m : ((‖x₁‖ ^ 2 + ‖x₀‖ ^ 2 : ℝ) : ℂ) * ((‖x₂‖ ^ 2 : ℝ) : ℂ) + star z =
      (lam : ℂ) * ((‖x₂‖ ^ 2 : ℝ) : ℂ) := by
    have h := congrArg (star x₂ * ·) hcp.2.2
    rw [show star x₂ * (((‖x₁‖ ^ 2 + ‖x₀‖ ^ 2 : ℝ) : ℂ) * x₂ + x₁ ^ 2 * star x₀) =
        ((‖x₁‖ ^ 2 + ‖x₀‖ ^ 2 : ℝ) : ℂ) * (star x₂ * x₂) + star z by
      simp only [z, star_mul, star_pow, star_star]; ring,
      show star x₂ * ((lam : ℂ) * x₂) = (lam : ℂ) * (star x₂ * x₂) by ring,
      star_mul_self_eq_norm_sq] at h; exact h
  have hzim : z.im = 0 := by
    have him := congrArg Complex.im h2m
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat] at him; linarith
  have hre_sq : z.re ^ 2 = (‖x₀‖ * ‖x₂‖ * ‖x₁‖ ^ 2) ^ 2 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply, hzim, show ‖z‖ = ‖x₀‖ * ‖x₂‖ * ‖x₁‖ ^ 2 by simp [z, norm_pow]] at h
    nlinarith
  have hr0_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hr1_pos : 0 < ‖x₁‖ := norm_pos_iff.mpr hx₁
  have hr2_pos : 0 < ‖x₂‖ := norm_pos_iff.mpr hx₂
  have hr1_sq : ‖x₁‖ ^ 2 = 1 - ‖x₀‖ ^ 2 - ‖x₂‖ ^ 2 := by linarith
  have hre1 : (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) * ‖x₀‖ ^ 2 + z.re = lam * ‖x₀‖ ^ 2 := by
    have h := congrArg Complex.re h1m
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re] at h; linarith
  have hre2 : (‖x₀‖ ^ 2 + ‖x₂‖ ^ 2) * ‖x₁‖ ^ 2 + 2 * z.re = lam * ‖x₁‖ ^ 2 := by
    have h := congrArg Complex.re h2m
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat] at h; linarith
  have hre3 : (‖x₁‖ ^ 2 + ‖x₀‖ ^ 2) * ‖x₂‖ ^ 2 + z.re = lam * ‖x₂‖ ^ 2 := by
    have h := congrArg Complex.re h3m
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re] at h; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hre_sq with hpos | hneg
  · left
    have hlam : lam = (‖x₀‖ + ‖x₂‖) ^ 2 := by
      have : (lam - (‖x₀‖ + ‖x₂‖) ^ 2) * ‖x₁‖ ^ 2 = 0 := by rw [hpos] at hre2; linarith
      nlinarith [sq_pos_of_pos hr1_pos]
    refine ⟨hzim, by rw [hpos]; positivity, ?_, ?_⟩
    · have : (-(‖x₀‖ + ‖x₂‖) ^ 2 * ‖x₀‖ + (1 - ‖x₀‖ ^ 2 - ‖x₂‖ ^ 2) * (‖x₀‖ + ‖x₂‖) +
          ‖x₀‖ * ‖x₂‖ ^ 2) * ‖x₀‖ = 0 := by rw [hpos, hlam] at hre1; rw [← hr1_sq]; linarith
      nlinarith
    · have : (-(‖x₀‖ + ‖x₂‖) ^ 2 * ‖x₂‖ + (1 - ‖x₀‖ ^ 2 - ‖x₂‖ ^ 2) * (‖x₀‖ + ‖x₂‖) +
          ‖x₀‖ ^ 2 * ‖x₂‖) * ‖x₂‖ = 0 := by rw [hpos, hlam] at hre3; rw [← hr1_sq]; linarith
      nlinarith
  · right
    have hlam : lam = (‖x₀‖ - ‖x₂‖) ^ 2 := by
      have : (lam - (‖x₀‖ - ‖x₂‖) ^ 2) * ‖x₁‖ ^ 2 = 0 := by rw [hneg] at hre2; linarith
      nlinarith [sq_pos_of_pos hr1_pos]
    have hneg_lt : z.re < 0 := by
      rw [hneg]; nlinarith [mul_pos (mul_pos hr0_pos hr2_pos) (sq_pos_of_pos hr1_pos)]
    refine ⟨hzim, hneg_lt, ?_, ?_⟩
    · have : (-(‖x₀‖ - ‖x₂‖) ^ 2 * ‖x₀‖ + (1 - ‖x₀‖ ^ 2 - ‖x₂‖ ^ 2) * (‖x₀‖ - ‖x₂‖) +
          ‖x₀‖ * ‖x₂‖ ^ 2) * ‖x₀‖ = 0 := by rw [hneg, hlam] at hre1; rw [← hr1_sq]; linarith
      nlinarith
    · have : (-(‖x₀‖ - ‖x₂‖) ^ 2 * ‖x₂‖ - (1 - ‖x₀‖ ^ 2 - ‖x₂‖ ^ 2) * (‖x₀‖ - ‖x₂‖) +
          ‖x₀‖ ^ 2 * ‖x₂‖) * ‖x₂‖ = 0 := by rw [hneg, hlam] at hre3; rw [← hr1_sq]; linarith
      nlinarith

end Papers.arxiv_2609_21438
