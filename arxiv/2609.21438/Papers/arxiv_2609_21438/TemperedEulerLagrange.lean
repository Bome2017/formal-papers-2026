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

public import Papers.arxiv_2609_21438.TemperedMinimizer

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tempered Formal Adjoint, Euler--Lagrange Equation, and Weak Localization

Formalization of Section 7.4 and the first part of Section 5.5 of
J. Fransson and A. P. Sowa, *Entanglement-Inducing Quantum Markov Processes* (`arXiv:2609.21438v1`):
the formal adjoint $A_\sigma^\dagger$ in the $h^{-\sigma}$ inner product, the coordinate formula
for $X_\sigma^\dagger X\psi$, the first-variation derivation of the repaired tempered
Euler--Lagrange equation (with nonlinear coupling $-t/2$, cf. Erratum 4b), the Cauchy--Schwarz
decay estimate for the nonlinear term, and weak $O(n^{-\sigma})$ localization of solutions with
$\lambda \neq 0$.
-/

public section

namespace Papers.arxiv_2609_21438

open Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Real Topology

private lemma rpow_cancel_two_complex (n : ℕ+) (σ : ℝ) :
    (((n : ℝ) ^ (2 * σ) : ℝ) : ℂ) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add (Nat.cast_pos.mpr n.pos),
    show 2 * σ + -2 * σ = 0 by ring, Real.rpow_zero, Complex.ofReal_one]

private lemma rpow_mul_pnat (a b : ℕ+) (r : ℝ) :
    ((((a * b : ℕ+) : ℝ) ^ r : ℝ) : ℂ) =
      (((a : ℝ) ^ r : ℝ) : ℂ) * (((b : ℝ) ^ r : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, PNat.mul_coe, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

private lemma mul_right_pnat_inj (k : ℕ+) : Function.Injective fun l : ℕ+ ↦ l * k :=
  fun _ _ h ↦ PNat.eq (Nat.eq_of_mul_eq_mul_right k.pos (congrArg PNat.val h))

private lemma mem_range_mul_right_pnat {k n : ℕ+} :
    n ∈ Set.range (fun l : ℕ+ ↦ l * k) ↔ (k : ℕ) ∣ (n : ℕ) := by
  constructor
  · rintro ⟨l, rfl⟩; exact dvd_mul_left (k : ℕ) (l : ℕ)
  · intro hd
    refine ⟨⟨(n : ℕ) / (k : ℕ), Nat.div_pos (Nat.le_of_dvd n.pos hd) k.pos⟩,
      PNat.eq (Nat.div_mul_cancel hd)⟩

/-! ### Section 1: Formal Adjoint in Tempered Norms (Section 7.4) -/

/-- Formal adjoint matrix $(A_\sigma^\dagger)_{kn} = k^{2\sigma} A_{nk}^* n^{-2\sigma}$ with
respect to the $h^{-\sigma}$ inner product (Section 7.4). -/
noncomputable def temperedFormalAdjoint (σ : ℝ) (A : ℕ+ → ℕ+ → ℂ) (k n : ℕ+) : ℂ :=
  (((k : ℝ) ^ (2 * σ) : ℝ) : ℂ) * star (A n k) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ)

theorem temperedFormalAdjoint_def (σ : ℝ) (A : ℕ+ → ℕ+ → ℂ) (k n : ℕ+) :
    temperedFormalAdjoint σ A k n =
      (((k : ℝ) ^ (2 * σ) : ℝ) : ℂ) * star (A n k) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) := by rfl

/-- Formal adjoint identity in $h^{-\sigma}$ on finitely supported states (Section 7.4):
$\langle \psi | A | \phi \rangle_{-\sigma} =
\langle \phi | A_\sigma^\dagger | \psi \rangle_{-\sigma}^*$. -/
theorem temperedFormalAdjoint_inner (σ : ℝ) (A : ℕ+ → ℕ+ → ℂ) (x y : ℕ+ →₀ ℂ) :
    (∑' n : ℕ+, star (x n) * (∑' k : ℕ+, A n k * y k) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ)) =
      star (∑' k : ℕ+, star (y k) *
        (∑' n : ℕ+, temperedFormalAdjoint σ A k n * x n) * (((k : ℝ) ^ (-2 * σ) : ℝ) : ℂ)) := by
  have hlhs_inner : ∀ n : ℕ+, (∑' k : ℕ+, A n k * y k) = ∑ k ∈ y.support, A n k * y k := fun n ↦
    tsum_eq_sum fun k hk ↦ by rw [Finsupp.notMem_support_iff.mp hk, mul_zero]
  have hrhs_inner : ∀ k : ℕ+,
      (∑' n : ℕ+, temperedFormalAdjoint σ A k n * x n) =
        ∑ n ∈ x.support, temperedFormalAdjoint σ A k n * x n := fun k ↦
    tsum_eq_sum fun n hn ↦ by rw [Finsupp.notMem_support_iff.mp hn, mul_zero]
  simp_rw [hlhs_inner, hrhs_inner]
  rw [tsum_eq_sum (s := x.support) (fun n hn ↦ by
        rw [Finsupp.notMem_support_iff.mp hn, star_zero, zero_mul, zero_mul]),
      tsum_eq_sum (s := y.support) (fun k hk ↦ by
        rw [Finsupp.notMem_support_iff.mp hk, star_zero, zero_mul, zero_mul]),
      star_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [temperedFormalAdjoint_def, star_mul, star_mul, star_mul, star_mul, star_mul,
    star_star, star_star, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_ofReal]
  calc (starRingEnd ℂ) (x n) * (A n k * y k) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ)
      = (starRingEnd ℂ) (x n) * (A n k * y k) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) *
          ((((k : ℝ) ^ (2 * σ) : ℝ) : ℂ) * (((k : ℝ) ^ (-2 * σ) : ℝ) : ℂ)) := by
        rw [rpow_cancel_two_complex, mul_one]
    _ = (((k : ℝ) ^ (-2 * σ) : ℝ) : ℂ) *
          ((starRingEnd ℂ) (x n) *
            ((((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * (A n k * (((k : ℝ) ^ (2 * σ) : ℝ) : ℂ))) *
            y k) := by ring

/-- Every diagonal matrix with real entries is formally self-adjoint in $h^{-\sigma}$ for all
$\sigma \in \mathbb{R}$ (Section 7.4). -/
theorem temperedFormalAdjoint_diag_real (σ : ℝ) (d : ℕ+ → ℝ) :
    temperedFormalAdjoint σ (fun n k ↦ if n = k then (d n : ℂ) else 0) =
      fun n k ↦ if n = k then (d n : ℂ) else 0 := by
  ext k n
  rw [temperedFormalAdjoint_def]
  by_cases h : k = n
  · subst h
    simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    calc (((k : ℝ) ^ (2 * σ) : ℝ) : ℂ) * (d k : ℂ) * (((k : ℝ) ^ (-2 * σ) : ℝ) : ℂ)
        = (d k : ℂ) *
            ((((k : ℝ) ^ (2 * σ) : ℝ) : ℂ) * (((k : ℝ) ^ (-2 * σ) : ℝ) : ℂ)) := by ring
      _ = (d k : ℂ) := by rw [rpow_cancel_two_complex, mul_one]
  · have h' : n ≠ k := Ne.symm h
    simp [h, h']

/-- Dirichlet multiplication matrix $X_{nk} = x_{n/k}$ if $k \mid n$ and $0$ otherwise. -/
def dirichletMat (x : ℕ+ → ℂ) (n k : ℕ+) : ℂ :=
  if h : (k : ℕ) ∣ (n : ℕ) then
    x ⟨(n : ℕ) / (k : ℕ), Nat.div_pos (Nat.le_of_dvd n.pos h) k.pos⟩
  else 0

theorem dirichletMat_apply_mul (x : ℕ+ → ℂ) (l k : ℕ+) :
    dirichletMat x (l * k) k = x l := by
  unfold dirichletMat
  have hd : (k : ℕ) ∣ ((l * k : ℕ+) : ℕ) := by rw [PNat.mul_coe]; exact dvd_mul_left _ _
  simp only [hd, ↓reduceDIte]
  congr 1; exact PNat.eq (Nat.mul_div_cancel (l : ℕ) k.pos)

theorem dirichletMat_apply_of_not_dvd (x : ℕ+ → ℂ) {n k : ℕ+} (h : ¬ (k : ℕ) ∣ (n : ℕ)) :
    dirichletMat x n k = 0 := by
  unfold dirichletMat; simp only [h, ↓reduceDIte]

/-- Tempered nonlinear coordinate operator
$(X_\sigma^\dagger (x \odot x))_k = \sum_{l \in \mathbb{N}^+} x_l^* (x \odot x)_{lk} l^{-2\sigma}$
(Section 7.4). -/
noncomputable def temperedNonlinCoord (σ : ℝ) (x : ℕ+ → ℂ) (k : ℕ+) : ℂ :=
  ∑' l : ℕ+, star (x l) * dirichletProd x x (l * k) * (((l : ℝ) ^ (-2 * σ) : ℝ) : ℂ)

theorem temperedNonlinCoord_def (σ : ℝ) (x : ℕ+ → ℂ) (k : ℕ+) :
    temperedNonlinCoord σ x k =
      ∑' l : ℕ+, star (x l) * dirichletProd x x (l * k) * (((l : ℝ) ^ (-2 * σ) : ℝ) : ℂ) := by rfl

/-- Coordinate evaluation of $X_\sigma^\dagger (X\psi)$ in Section 7.4 (line 1779):
$\sum_n (X_\sigma^\dagger)_{kn} (x \odot x)_n =
\sum_l x_l^* (x \odot x)_{lk} l^{-2\sigma}$. -/
theorem temperedFormalAdjoint_dirichletMat_apply (σ : ℝ) (x : ℕ+ → ℂ) (k : ℕ+) :
    (∑' n : ℕ+, temperedFormalAdjoint σ (dirichletMat x) k n * dirichletProd x x n) =
      temperedNonlinCoord σ x k := by
  rw [temperedNonlinCoord_def, ← (mul_right_pnat_inj k).tsum_eq (fun n hn ↦ by
    by_contra hnot
    apply hn; dsimp only
    rw [temperedFormalAdjoint_def,
      dirichletMat_apply_of_not_dvd x (mem_range_mul_right_pnat.not.mp hnot)]
    simp)]
  refine tsum_congr fun l ↦ ?_
  rw [temperedFormalAdjoint_def, dirichletMat_apply_mul, rpow_mul_pnat]
  calc (((k : ℝ) ^ (2 * σ) : ℝ) : ℂ) * star (x l) *
          ((((l : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * (((k : ℝ) ^ (-2 * σ) : ℝ) : ℂ)) *
          dirichletProd x x (l * k)
      = star (x l) * dirichletProd x x (l * k) * (((l : ℝ) ^ (-2 * σ) : ℝ) : ℂ) *
          ((((k : ℝ) ^ (2 * σ) : ℝ) : ℂ) * (((k : ℝ) ^ (-2 * σ) : ℝ) : ℂ)) := by ring
    _ = star (x l) * dirichletProd x x (l * k) * (((l : ℝ) ^ (-2 * σ) : ℝ) : ℂ) := by
        rw [rpow_cancel_two_complex, mul_one]

/-- Weighted inner product with a basis ket:
$\langle \delta_k | f \rangle_{-\sigma} = k^{-2\sigma} f_k$. -/
theorem inner_fockToWeightedNeg_ket_left {σ : ℝ} (hσ : 0 ≤ σ) (k : ℕ+) (f : WeightedSpace (-σ)) :
    ⟪fockToWeightedNeg hσ (ket k), f⟫_ℂ = (((k : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * (f k).val := by
  rw [weightedSpace_inner, tsum_eq_single k]
  · rw [fockToWeightedNeg_apply, ket_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, star_one,
      one_mul, show 2 * -σ = -2 * σ by ring, mul_comm]
  · intro m hm; rw [fockToWeightedNeg_apply, ket_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hm, star_zero, zero_mul, zero_mul]

/-- Weighted inner-product identity in Section 7.4 (line 1784): if $f \in h^{-\sigma}$ has
$k$-th coordinate $\sum_n (X_\sigma^\dagger)_{kn} (x \odot x)_n$, then
$\langle \delta_k | f \rangle_{-\sigma} =
k^{-2\sigma} \sum_l x_l^* (x \odot x)_{lk} l^{-2\sigma}$. -/
theorem temperedFormalAdjoint_dirichletMat_weightedInner {σ : ℝ} (hσ : 0 ≤ σ) (x : ℕ+ → ℂ)
    (k : ℕ+) (f : WeightedSpace (-σ))
    (hf : (f k).val =
      ∑' n : ℕ+, temperedFormalAdjoint σ (dirichletMat x) k n * dirichletProd x x n) :
    ⟪fockToWeightedNeg hσ (ket k), f⟫_ℂ =
      (((k : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * temperedNonlinCoord σ x k := by
  rw [inner_fockToWeightedNeg_ket_left, hf, temperedFormalAdjoint_dirichletMat_apply]

private lemma dirichletProd_ket_left (n : ℕ+) (ψ : FockSpace) (m : ℕ+) :
    dirichletProd (ket n) ψ m = dirichletMat ψ m n := by
  rw [dirichletProd_fock_apply]
  unfold dirichletMat
  by_cases hd : (n : ℕ) ∣ (m : ℕ)
  · simp only [hd, ↓reduceDIte]
    rw [Finset.sum_eq_single (n : ℕ)]
    · have h1 : 0 < (n : ℕ) := n.pos
      have h2 : 0 < (m : ℕ) / (n : ℕ) := Nat.div_pos (Nat.le_of_dvd m.pos hd) n.pos
      simp only [h1, h2, and_self, ↓reduceDIte, ket_apply]
      have heq : toPNat (n : ℕ) h1 = n := PNat.eq (toPNat_coe _ _)
      have hq : toPNat ((m : ℕ) / (n : ℕ)) h2 = ⟨(m : ℕ) / (n : ℕ), h2⟩ := PNat.eq (toPNat_coe _ _)
      rw [heq, hq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul]
    · intro d _ hdn
      split_ifs with hpos
      · have hne : toPNat d hpos.1 ≠ n := fun h ↦
          hdn (by simpa [toPNat_coe] using congrArg PNat.val h)
        rw [ket_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
      · rfl
    · intro hmem; exact absurd (Nat.mem_divisors.mpr ⟨hd, m.ne_zero⟩) hmem
  · simp only [hd, ↓reduceDIte]
    refine Finset.sum_eq_zero fun d hdm ↦ ?_
    split_ifs with hpos
    · have hne : toPNat d hpos.1 ≠ n := fun h ↦ by
        have hdn : d = (n : ℕ) := by simpa [toPNat_coe] using congrArg PNat.val h
        exact hd (hdn ▸ Nat.dvd_of_mem_divisors hdm)
      rw [ket_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
    · rfl

/-- Hilbert-space adjoint identity on $\mathbb{H}_{\mathrm{SP}}^{\odot N}$: for $\Omega(k) = N$,
$\langle |k\rangle \odot \psi, \psi \odot \psi \rangle_{-\sigma} =
k^{-2\sigma} \sum_l \psi_l^* (\psi \odot \psi)_{lk} l^{-2\sigma}$. -/
theorem inner_temperedSymMul_ket {σ : ℝ} (hσ : 0 ≤ σ) {N : ℕ} {ψ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) {k : ℕ+} (hk : omegaTotal k = N) :
    ⟪temperedSymMul hσ ((ket_mem_particleSubspace_iff k N).mpr hk) hψ,
      temperedSymMul hσ hψ hψ⟫_ℂ =
      (((k : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * temperedNonlinCoord σ ψ k := by
  rw [weightedSpace_inner, temperedNonlinCoord_def, ← tsum_mul_left]
  simp_rw [temperedSymMul_apply, dirichletProd_ket_left]
  rw [← (mul_right_pnat_inj k).tsum_eq (fun m hm ↦ by
    by_contra hnot
    apply hm; dsimp only
    rw [dirichletMat_apply_of_not_dvd ψ (mem_range_mul_right_pnat.not.mp hnot)]
    simp)]
  refine tsum_congr fun l ↦ ?_
  rw [dirichletMat_apply_mul, show 2 * -σ = -2 * σ by ring, rpow_mul_pnat]; ring

/-- On $\mathbb{H}_{\mathrm{SP}}^{\odot N}$, `temperedNonlinCoord σ ψ k` vanishes whenever
$\Omega(k) \neq N$. -/
theorem temperedNonlinCoord_eq_zero_of_ne {σ : ℝ} {N : ℕ} {ψ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) {k : ℕ+} (hk : omegaTotal k ≠ N) :
    temperedNonlinCoord σ ψ k = 0 := by
  rw [temperedNonlinCoord_def]
  refine (tsum_congr fun l ↦ ?_).trans tsum_zero
  by_cases hl : omegaTotal l = N
  · have hlk : omegaTotal (l * k) ≠ 2 * N := by rw [omegaTotal_mul, hl]; omega
    rw [dirichletProd_eq_zero_of_ne_two_mul hψ hψ hlk, mul_zero, zero_mul]
  · rw [(mem_particleSubspace_iff N ψ).mp hψ l hl, star_zero, zero_mul, zero_mul]

/-! ### Section 2: Tempered Euler--Lagrange Equation and First-Variation Theorem (Section 5.5) -/

/-- Repaired tempered Euler--Lagrange equation for $\mathcal{E}_\sigma$ on the unit sphere
(nonlinear coupling coefficient $-t/2$, cf. Section 5.5 and Erratum 4b). -/
def SatisfiesTemperedEL (U μ t σ lam : ℝ) (ψ : FockSpace) : Prop :=
  ∀ n : ℕ+,
    ((boseHubbardDiagCoeff U μ n : ℂ) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * ψ n -
      ((t / 2 : ℝ) : ℂ) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * temperedNonlinCoord σ ψ n) =
    (lam : ℂ) * ψ n

/-- Paper's stated tempered Euler--Lagrange equation with unscaled
nonlinear coefficient $-t$ (refuted for minimizers in Erratum 4b). -/
def SatisfiesPaperTemperedEL (U μ t σ lam : ℝ) (ψ : FockSpace) : Prop :=
  ∀ n : ℕ+,
    ((boseHubbardDiagCoeff U μ n : ℂ) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * ψ n -
      (t : ℂ) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * temperedNonlinCoord σ ψ n) =
    (lam : ℂ) * ψ n

theorem satisfiesTemperedEL_iff (U μ t σ lam : ℝ) (ψ : FockSpace) :
    SatisfiesTemperedEL U μ t σ lam ψ ↔
      ∀ n : ℕ+,
        ((boseHubbardDiagCoeff U μ n : ℂ) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * ψ n -
          ((t / 2 : ℝ) : ℂ) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * temperedNonlinCoord σ ψ n) =
        (lam : ℂ) * ψ n := by rfl

theorem satisfiesPaperTemperedEL_iff (U μ t σ lam : ℝ) (ψ : FockSpace) :
    SatisfiesPaperTemperedEL U μ t σ lam ψ ↔
      ∀ n : ℕ+,
        ((boseHubbardDiagCoeff U μ n : ℂ) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * ψ n -
          (t : ℂ) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * temperedNonlinCoord σ ψ n) =
        (lam : ℂ) * ψ n := by rfl

private lemma inner_fockToWeightedNeg_boseHubbard_symm (U μ σ : ℝ) (hσ : 0 ≤ σ) (N : ℕ)
    (u w : particleSubspace N) :
    ⟪fockToWeightedNeg hσ u.1, fockToWeightedNeg hσ (boseHubbardOnParticle U μ N w).1⟫_ℂ =
      ⟪fockToWeightedNeg hσ (boseHubbardOnParticle U μ N u).1, fockToWeightedNeg hσ w.1⟫_ℂ := by
  rw [weightedSpace_inner, weightedSpace_inner]
  refine tsum_congr fun n ↦ ?_
  rw [fockToWeightedNeg_apply, fockToWeightedNeg_apply, fockToWeightedNeg_apply,
    fockToWeightedNeg_apply, boseHubbardOnParticle_apply, boseHubbardOnParticle_apply,
    star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

private lemma norm_sq_three_real_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b c : ℝ) (A B C : E) :
    ‖(a : ℂ) • A + (b : ℂ) • B + (c : ℂ) • C‖ ^ 2 =
      a ^ 2 * ‖A‖ ^ 2 + b ^ 2 * ‖B‖ ^ 2 + c ^ 2 * ‖C‖ ^ 2 +
        2 * a * b * (⟪B, A⟫_ℂ).re + 2 * a * c * (⟪C, A⟫_ℂ).re + 2 * b * c * (⟪C, B⟫_ℂ).re := by
  have hre : ∀ x : E, (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := fun x ↦ by
    rw [inner_self_eq_norm_sq_to_K, ← map_pow]; exact Complex.ofReal_re _
  have hsym : ∀ x y : E, (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := fun x y ↦ by
    rw [← inner_conj_symm x y, Complex.conj_re]
  rw [← hre]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    hre, hsym A B, hsym A C, hsym B C]
  ring

private lemma hasDerivAt_sq_aux {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f 0 * f') 0 := by
  have h := (hf.fun_mul hf).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ pow_two (f s))
  convert h using 1; ring

private lemma hasDerivAt_trig_energy (h1 h2 h3 q1 q2 q3 q12 q13 q23 t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        (Real.cos s ^ 2 * h1 + Real.sin s ^ 2 * h2 + 2 * Real.cos s * Real.sin s * h3) -
          (t / 4) *
            ((Real.cos s ^ 2) ^ 2 * q1 + (2 * Real.cos s * Real.sin s) ^ 2 * q2 +
              (Real.sin s ^ 2) ^ 2 * q3 +
              2 * (Real.cos s ^ 2) * (2 * Real.cos s * Real.sin s) * q12 +
              2 * (Real.cos s ^ 2) * (Real.sin s ^ 2) * q13 +
              2 * (2 * Real.cos s * Real.sin s) * (Real.sin s ^ 2) * q23))
      (2 * (h3 - (t / 2) * q12)) 0 := by
  have hcos : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hcos2 : HasDerivAt (fun s ↦ Real.cos s ^ 2) 0 0 := by
    have := hasDerivAt_sq_aux hcos; simpa using this
  have hsin2 : HasDerivAt (fun s ↦ Real.sin s ^ 2) 0 0 := by
    have := hasDerivAt_sq_aux hsin; simpa using this
  have hcs : HasDerivAt (fun s ↦ 2 * Real.cos s * Real.sin s) 2 0 := by
    have := (hcos.const_mul 2).fun_mul hsin; simpa using this
  have hH : HasDerivAt
      (fun s ↦ Real.cos s ^ 2 * h1 + Real.sin s ^ 2 * h2 + 2 * Real.cos s * Real.sin s * h3)
      (2 * h3) 0 := by
    have := ((hcos2.mul_const h1).fun_add (hsin2.mul_const h2)).fun_add (hcs.mul_const h3)
    simpa using this
  have hq1 : HasDerivAt (fun s ↦ (Real.cos s ^ 2) ^ 2 * q1) 0 0 := by
    have := (hasDerivAt_sq_aux hcos2).mul_const q1; simpa using this
  have hq2 : HasDerivAt (fun s ↦ (2 * Real.cos s * Real.sin s) ^ 2 * q2) 0 0 := by
    have := (hasDerivAt_sq_aux hcs).mul_const q2; simpa using this
  have hq3 : HasDerivAt (fun s ↦ (Real.sin s ^ 2) ^ 2 * q3) 0 0 := by
    have := (hasDerivAt_sq_aux hsin2).mul_const q3; simpa using this
  have hq12 : HasDerivAt
      (fun s ↦ 2 * Real.cos s ^ 2 * (2 * Real.cos s * Real.sin s) * q12) (4 * q12) 0 := by
    have h' := ((hcos2.const_mul 2).fun_mul hcs).mul_const q12
    convert h' using 1; rw [Real.cos_zero, Real.sin_zero]; ring
  have hq13 : HasDerivAt (fun s ↦ 2 * Real.cos s ^ 2 * Real.sin s ^ 2 * q13) 0 0 := by
    have := ((hcos2.const_mul 2).fun_mul hsin2).mul_const q13; simpa using this
  have hq23 : HasDerivAt
      (fun s ↦ 2 * (2 * Real.cos s * Real.sin s) * Real.sin s ^ 2 * q23) 0 0 := by
    have := ((hcs.const_mul 2).fun_mul hsin2).mul_const q23; simpa using this
  have hQ := ((((hq1.fun_add hq2).fun_add hq3).fun_add hq12).fun_add hq13).fun_add hq23
  have hcomb := hH.fun_sub (hQ.const_mul (t / 4))
  convert hcomb using 1
  ring

/-- **First-variation / tempered Euler--Lagrange theorem (Section 5.5, repaired)**: every unit-norm
minimizer $\psi \in \mathbb{H}_{\mathrm{SP}}^{\odot N}$ of $\mathcal{E}_\sigma$ satisfies the
repaired tempered Euler--Lagrange equation `SatisfiesTemperedEL U μ t σ lam ψ.1` with explicit
Lagrange multiplier $\lambda = \langle \psi | \mathcal{H}_0 | \psi \rangle_{-\sigma} -
\frac{t}{2}\|\psi \odot \psi\|_{-\sigma}^2$. -/
theorem satisfiesTemperedEL_of_isMinimizer {U μ t σ : ℝ} (hσ : 0 ≤ σ) {N : ℕ}
    (ψ : particleSubspace N) (hnorm : ‖ψ.1‖ = 1)
    (hmin : ∀ φ : particleSubspace N, ‖φ.1‖ = 1 →
      temperedEnergy U μ t σ hσ N ψ ≤ temperedEnergy U μ t σ hσ N φ) :
    SatisfiesTemperedEL U μ t σ
      (temperedBoseHubbard U μ σ hσ N ψ - (t / 2) * ‖temperedSymMul hσ ψ.2 ψ.2‖ ^ 2) ψ.1 := by
  let lam : ℝ := temperedBoseHubbard U μ σ hσ N ψ - (t / 2) * ‖temperedSymMul hσ ψ.2 ψ.2‖ ^ 2
  let L : particleSubspace N → ℂ := fun v ↦
    ⟪fockToWeightedNeg hσ v.1, fockToWeightedNeg hσ (boseHubbardOnParticle U μ N ψ).1⟫_ℂ -
      ((t / 2 : ℝ) : ℂ) * ⟪temperedSymMul hσ v.2 ψ.2, temperedSymMul hσ ψ.2 ψ.2⟫_ℂ
  have hL_add : ∀ u v : particleSubspace N, L (u + v) = L u + L v := fun u v ↦ by
    dsimp only [L]
    have h1 : fockToWeightedNeg hσ (u + v).1 =
        fockToWeightedNeg hσ u.1 + fockToWeightedNeg hσ v.1 := map_add _ u.1 v.1
    have h2 : temperedSymMul hσ (u + v).2 ψ.2 =
        temperedSymMul hσ u.2 ψ.2 + temperedSymMul hσ v.2 ψ.2 :=
      temperedSymMul_add_left hσ u.2 v.2 ψ.2
    rw [h1, h2, inner_add_left, inner_add_left]; ring
  have hL_smul : ∀ (c : ℂ) (v : particleSubspace N), L (c • v) = star c * L v := fun c v ↦ by
    dsimp only [L]
    have h1 : fockToWeightedNeg hσ (c • v).1 = c • fockToWeightedNeg hσ v.1 := map_smul _ c v.1
    have h2 : temperedSymMul hσ (c • v).2 ψ.2 = c • temperedSymMul hσ v.2 ψ.2 :=
      temperedSymMul_smul_left hσ c v.2 ψ.2
    rw [h1, h2, inner_smul_left, inner_smul_left, Complex.star_def]; ring
  have hL_sub : ∀ u v : particleSubspace N, L (u - v) = L u - L v := fun u v ↦ by
    have hneg : u - v = u + (-1 : ℂ) • v := by simp [sub_eq_add_neg]
    rw [hneg, hL_add, hL_smul]; simp [sub_eq_add_neg]
  have hL_psi : L ψ = (lam : ℂ) := by
    dsimp only [L, lam]
    rw [inner_fockToWeightedNeg_boseHubbard, inner_self_eq_norm_sq_to_K]
    simp [Complex.ofReal_sub, Complex.ofReal_mul]
  have hL_orth_unit : ∀ v : particleSubspace N, ‖v.1‖ = 1 → ⟪ψ.1, v.1⟫_ℂ = 0 → (L v).re = 0 := by
    intro v hv_norm horth
    let γ : ℝ → particleSubspace N := fun s ↦
      ((Real.cos s : ℝ) : ℂ) • ψ + ((Real.sin s : ℝ) : ℂ) • v
    have hγ_norm : ∀ s : ℝ, ‖(γ s).1‖ = 1 := fun s ↦ by
      have hre : ‖(γ s).1‖ ^ 2 = (⟪(γ s).1, (γ s).1⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K, ← map_pow]; exact (Complex.ofReal_re _).symm
      have hψψ : ⟪ψ.1, ψ.1⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num
      have hvv : ⟪v.1, v.1⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv_norm]; norm_num
      have hvψ : ⟪v.1, ψ.1⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
      have hsq : ‖(γ s).1‖ ^ 2 = 1 := by
        rw [hre]
        change (⟪((Real.cos s : ℝ) : ℂ) • ψ.1 + ((Real.sin s : ℝ) : ℂ) • v.1,
          ((Real.cos s : ℝ) : ℂ) • ψ.1 + ((Real.sin s : ℝ) : ℂ) • v.1⟫_ℂ).re = 1
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, hψψ, hvv, horth, hvψ, mul_zero, mul_one, add_zero, zero_add,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        nlinarith [Real.cos_sq_add_sin_sq s]
      nlinarith [norm_nonneg (γ s).1]
    have hγ0 : γ 0 = ψ := by simp [γ]
    have hloc : IsLocalMin (fun s ↦ temperedEnergy U μ t σ hσ N (γ s)) 0 :=
      (isMinOn_univ_iff.mpr fun s ↦ by rw [hγ0]; exact hmin (γ s) (hγ_norm s)).isLocalMin
        Filter.univ_mem
    have hH_exp : ∀ s : ℝ, temperedBoseHubbard U μ σ hσ N (γ s) =
        Real.cos s ^ 2 * temperedBoseHubbard U μ σ hσ N ψ +
          Real.sin s ^ 2 * temperedBoseHubbard U μ σ hσ N v +
          2 * Real.cos s * Real.sin s *
            (⟪fockToWeightedNeg hσ v.1,
              fockToWeightedNeg hσ (boseHubbardOnParticle U μ N ψ).1⟫_ℂ).re := fun s ↦ by
      rw [temperedBoseHubbard_def]
      have hlin1 : fockToWeightedNeg hσ (γ s).1 =
          ((Real.cos s : ℝ) : ℂ) • fockToWeightedNeg hσ ψ.1 +
            ((Real.sin s : ℝ) : ℂ) • fockToWeightedNeg hσ v.1 := by
        change fockToWeightedNeg hσ (((Real.cos s : ℝ) : ℂ) • ψ.1 +
          ((Real.sin s : ℝ) : ℂ) • v.1) = _
        rw [map_add, map_smul, map_smul]
      have hlin2 : fockToWeightedNeg hσ (boseHubbardOnParticle U μ N (γ s)).1 =
          ((Real.cos s : ℝ) : ℂ) • fockToWeightedNeg hσ (boseHubbardOnParticle U μ N ψ).1 +
            ((Real.sin s : ℝ) : ℂ) • fockToWeightedNeg hσ (boseHubbardOnParticle U μ N v).1 := by
        have hb : boseHubbardOnParticle U μ N (γ s) =
            ((Real.cos s : ℝ) : ℂ) • boseHubbardOnParticle U μ N ψ +
              ((Real.sin s : ℝ) : ℂ) • boseHubbardOnParticle U μ N v := by
          dsimp only [γ]; rw [map_add, map_smul, map_smul]
        rw [hb]
        change fockToWeightedNeg hσ (((Real.cos s : ℝ) : ℂ) •
            (boseHubbardOnParticle U μ N ψ).1 +
          ((Real.sin s : ℝ) : ℂ) • (boseHubbardOnParticle U μ N v).1) = _
        rw [map_add, map_smul, map_smul]
      have hcross : (⟪fockToWeightedNeg hσ ψ.1,
            fockToWeightedNeg hσ (boseHubbardOnParticle U μ N v).1⟫_ℂ).re =
          (⟪fockToWeightedNeg hσ v.1,
            fockToWeightedNeg hσ (boseHubbardOnParticle U μ N ψ).1⟫_ℂ).re := by
        rw [inner_fockToWeightedNeg_boseHubbard_symm, ← inner_conj_symm, Complex.conj_re]
      rw [hlin1, hlin2, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        Complex.conj_ofReal, Complex.conj_ofReal, Complex.add_re, Complex.add_re, Complex.add_re,
        Complex.mul_re, Complex.mul_re, Complex.mul_re, Complex.mul_re,
        Complex.mul_re, Complex.mul_re, Complex.mul_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
        hcross, temperedBoseHubbard_def, temperedBoseHubbard_def]
      ring
    have hQ_exp : ∀ s : ℝ, ‖temperedSymMul hσ (γ s).2 (γ s).2‖ ^ 2 =
        (Real.cos s ^ 2) ^ 2 * ‖temperedSymMul hσ ψ.2 ψ.2‖ ^ 2 +
          (2 * Real.cos s * Real.sin s) ^ 2 * ‖temperedSymMul hσ v.2 ψ.2‖ ^ 2 +
          (Real.sin s ^ 2) ^ 2 * ‖temperedSymMul hσ v.2 v.2‖ ^ 2 +
          2 * Real.cos s ^ 2 * (2 * Real.cos s * Real.sin s) *
            (⟪temperedSymMul hσ v.2 ψ.2, temperedSymMul hσ ψ.2 ψ.2⟫_ℂ).re +
          2 * Real.cos s ^ 2 * Real.sin s ^ 2 *
            (⟪temperedSymMul hσ v.2 v.2, temperedSymMul hσ ψ.2 ψ.2⟫_ℂ).re +
          2 * (2 * Real.cos s * Real.sin s) * Real.sin s ^ 2 *
            (⟪temperedSymMul hσ v.2 v.2, temperedSymMul hσ v.2 ψ.2⟫_ℂ).re := fun s ↦ by
      let c : ℂ := ((Real.cos s : ℝ) : ℂ)
      let d : ℂ := ((Real.sin s : ℝ) : ℂ)
      have hcψ : c • ψ.1 ∈ particleSubspace N := (particleSubspace N).smul_mem c ψ.2
      have hdv : d • v.1 ∈ particleSubspace N := (particleSubspace N).smul_mem d v.2
      have hmul : temperedSymMul hσ (γ s).2 (γ s).2 =
          ((Real.cos s ^ 2 : ℝ) : ℂ) • temperedSymMul hσ ψ.2 ψ.2 +
            ((2 * Real.cos s * Real.sin s : ℝ) : ℂ) • temperedSymMul hσ v.2 ψ.2 +
            ((Real.sin s ^ 2 : ℝ) : ℂ) • temperedSymMul hσ v.2 v.2 := by
        calc temperedSymMul hσ (γ s).2 (γ s).2
            = temperedSymMul hσ hcψ ((particleSubspace N).add_mem hcψ hdv) +
                temperedSymMul hσ hdv ((particleSubspace N).add_mem hcψ hdv) :=
              temperedSymMul_add_left hσ hcψ hdv ((particleSubspace N).add_mem hcψ hdv)
          _ = (temperedSymMul hσ hcψ hcψ + temperedSymMul hσ hcψ hdv) +
                (temperedSymMul hσ hdv hcψ + temperedSymMul hσ hdv hdv) := by
              rw [temperedSymMul_add_right hσ hcψ hcψ hdv,
                temperedSymMul_add_right hσ hdv hcψ hdv]
          _ = ((c * c) • temperedSymMul hσ ψ.2 ψ.2 + (c * d) • temperedSymMul hσ ψ.2 v.2) +
                ((d * c) • temperedSymMul hσ v.2 ψ.2 + (d * d) • temperedSymMul hσ v.2 v.2) := by
              rw [temperedSymMul_smul_left hσ c ψ.2 hcψ, temperedSymMul_smul_right hσ c ψ.2 ψ.2,
                temperedSymMul_smul_left hσ c ψ.2 hdv, temperedSymMul_smul_right hσ d ψ.2 v.2,
                temperedSymMul_smul_left hσ d v.2 hcψ, temperedSymMul_smul_right hσ c v.2 ψ.2,
                temperedSymMul_smul_left hσ d v.2 hdv, temperedSymMul_smul_right hσ d v.2 v.2,
                smul_smul, smul_smul, smul_smul, smul_smul]
          _ = ((Real.cos s ^ 2 : ℝ) : ℂ) • temperedSymMul hσ ψ.2 ψ.2 +
                ((2 * Real.cos s * Real.sin s : ℝ) : ℂ) • temperedSymMul hσ v.2 ψ.2 +
                ((Real.sin s ^ 2 : ℝ) : ℂ) • temperedSymMul hσ v.2 v.2 := by
              rw [temperedSymMul_comm hσ ψ.2 v.2]
              have hcc : c * c = ((Real.cos s ^ 2 : ℝ) : ℂ) := by dsimp [c]; push_cast; ring
              have hdd : d * d = ((Real.sin s ^ 2 : ℝ) : ℂ) := by dsimp [d]; push_cast; ring
              have hcd : c * d + d * c = ((2 * Real.cos s * Real.sin s : ℝ) : ℂ) := by
                dsimp [c, d]; push_cast; ring
              rw [hcc, hdd, add_assoc, ← add_assoc ((c * d) • _), ← add_smul, hcd, ← add_assoc]
      rw [hmul, norm_sq_three_real_smul]
    have hderiv : HasDerivAt (fun s ↦ temperedEnergy U μ t σ hσ N (γ s)) (2 * (L v).re) 0 := by
      have heq : (fun s ↦ temperedEnergy U μ t σ hσ N (γ s)) = fun s ↦
          (Real.cos s ^ 2 * temperedBoseHubbard U μ σ hσ N ψ +
            Real.sin s ^ 2 * temperedBoseHubbard U μ σ hσ N v +
            2 * Real.cos s * Real.sin s *
              (⟪fockToWeightedNeg hσ v.1,
                fockToWeightedNeg hσ (boseHubbardOnParticle U μ N ψ).1⟫_ℂ).re) -
          (t / 4) *
            ((Real.cos s ^ 2) ^ 2 * ‖temperedSymMul hσ ψ.2 ψ.2‖ ^ 2 +
              (2 * Real.cos s * Real.sin s) ^ 2 * ‖temperedSymMul hσ v.2 ψ.2‖ ^ 2 +
              (Real.sin s ^ 2) ^ 2 * ‖temperedSymMul hσ v.2 v.2‖ ^ 2 +
              2 * Real.cos s ^ 2 * (2 * Real.cos s * Real.sin s) *
                (⟪temperedSymMul hσ v.2 ψ.2, temperedSymMul hσ ψ.2 ψ.2⟫_ℂ).re +
              2 * Real.cos s ^ 2 * Real.sin s ^ 2 *
                (⟪temperedSymMul hσ v.2 v.2, temperedSymMul hσ ψ.2 ψ.2⟫_ℂ).re +
              2 * (2 * Real.cos s * Real.sin s) * Real.sin s ^ 2 *
                (⟪temperedSymMul hσ v.2 v.2, temperedSymMul hσ v.2 ψ.2⟫_ℂ).re) := by
        ext s; rw [temperedEnergy_def, hH_exp, hQ_exp]
      rw [heq]
      have hLre : (L v).re =
          (⟪fockToWeightedNeg hσ v.1,
              fockToWeightedNeg hσ (boseHubbardOnParticle U μ N ψ).1⟫_ℂ).re -
            (t / 2) * (⟪temperedSymMul hσ v.2 ψ.2, temperedSymMul hσ ψ.2 ψ.2⟫_ℂ).re := by
        dsimp only [L]; simp [Complex.sub_re, Complex.mul_re]
      rw [hLre]
      exact hasDerivAt_trig_energy _ _ _ _ _ _ _ _ _ t
    linarith [hloc.hasDerivAt_eq_zero hderiv]
  have hL_orth_re : ∀ v : particleSubspace N, ⟪ψ.1, v.1⟫_ℂ = 0 → (L v).re = 0 := fun v horth ↦ by
    by_cases hv0 : v.1 = 0
    · have : v = 0 := Subtype.ext hv0
      have h0 : L 0 = 0 := by simpa using hL_smul 0 0
      rw [this, h0, Complex.zero_re]
    · have hvpos : 0 < ‖v.1‖ := norm_pos_iff.mpr hv0
      let u : particleSubspace N := ((‖v.1‖⁻¹ : ℝ) : ℂ) • v
      have hu_norm : ‖u.1‖ = 1 := by
        change ‖((‖v.1‖⁻¹ : ℝ) : ℂ) • v.1‖ = 1
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le),
          inv_mul_cancel₀ hvpos.ne']
      have hu_orth : ⟪ψ.1, u.1⟫_ℂ = 0 := by
        change ⟪ψ.1, ((‖v.1‖⁻¹ : ℝ) : ℂ) • v.1⟫_ℂ = 0
        rw [inner_smul_right, horth, mul_zero]
      have hre0 := hL_orth_unit u hu_norm hu_orth
      have hLu : (L u).re = ‖v.1‖⁻¹ * (L v).re := by
        dsimp only [u]; rw [hL_smul, Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hLu] at hre0
      exact (mul_eq_zero.mp hre0).resolve_left (inv_ne_zero hvpos.ne')
  have hL_orth : ∀ v : particleSubspace N, ⟪ψ.1, v.1⟫_ℂ = 0 → L v = 0 := fun v horth ↦ by
    have hre := hL_orth_re v horth
    have him : (L v).im = 0 := by
      have hIorth : ⟪ψ.1, (Complex.I • v).1⟫_ℂ = 0 := by
        change ⟪ψ.1, Complex.I • v.1⟫_ℂ = 0
        rw [inner_smul_right, horth, mul_zero]
      have hIre := hL_orth_re (Complex.I • v) hIorth
      rw [hL_smul, Complex.star_def, Complex.conj_I, neg_mul, Complex.neg_re,
        Complex.I_mul_re, neg_neg] at hIre
      exact hIre
    exact Complex.ext hre him
  rw [satisfiesTemperedEL_iff]
  intro n
  by_cases hn : omegaTotal n = N
  · let kn : particleSubspace N := ⟨ket n, (ket_mem_particleSubspace_iff n N).mpr hn⟩
    let v : particleSubspace N := kn - ⟪ψ.1, kn.1⟫_ℂ • ψ
    have hv_orth : ⟪ψ.1, v.1⟫_ℂ = 0 := by
      change ⟪ψ.1, ket n - ⟪ψ.1, ket n⟫_ℂ • ψ.1⟫_ℂ = 0
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm]
      simp
    have hLv : L v = 0 := hL_orth v hv_orth
    rw [hL_sub, hL_smul, hL_psi] at hLv
    have hstar : star ⟪ψ.1, kn.1⟫_ℂ = ψ.1 n := by
      change star ⟪ψ.1, ket n⟫_ℂ = ψ.1 n
      rw [inner_ket_right, star_star]
    rw [hstar] at hLv
    have hLkn : L kn =
        (boseHubbardDiagCoeff U μ n : ℂ) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * ψ.1 n -
          ((t / 2 : ℝ) : ℂ) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * temperedNonlinCoord σ ψ.1 n := by
      dsimp only [L]
      have h1 : ⟪fockToWeightedNeg hσ kn.1,
          fockToWeightedNeg hσ (boseHubbardOnParticle U μ N ψ).1⟫_ℂ =
          (boseHubbardDiagCoeff U μ n : ℂ) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * ψ.1 n := by
        change ⟪fockToWeightedNeg hσ (ket n),
          fockToWeightedNeg hσ (boseHubbardOnParticle U μ N ψ).1⟫_ℂ = _
        rw [inner_fockToWeightedNeg_ket_left, fockToWeightedNeg_apply,
          boseHubbardOnParticle_apply]
        ring
      have h2 : ⟪temperedSymMul hσ kn.2 ψ.2, temperedSymMul hσ ψ.2 ψ.2⟫_ℂ =
          (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * temperedNonlinCoord σ ψ.1 n :=
        inner_temperedSymMul_ket hσ ψ.2 hn
      rw [h1, h2]; ring
    rw [hLkn] at hLv
    calc _ = ψ.1 n * (lam : ℂ) := sub_eq_zero.mp hLv
      _ = (lam : ℂ) * ψ.1 n := mul_comm _ _
  · rw [(mem_particleSubspace_iff N ψ.1).mp ψ.2 n hn,
      temperedNonlinCoord_eq_zero_of_ne ψ.2 hn]
    simp

/-- Existence of a unit-norm minimizer in $\mathbb{H}_{\mathrm{SP}}^{\odot N}$ satisfying the
repaired tempered Euler--Lagrange equation (combining Theorem 2 with the first-variation
condition). -/
theorem exists_minimizer_satisfiesTemperedEL {U μ t σ : ℝ} (hU : 0 ≤ U) (hμ : 0 ≤ μ)
    (ht : 0 < t) (hσ : 0 < σ) (N : ℕ) :
    ∃ (ψ : particleSubspace N) (lam : ℝ), ‖ψ.1‖ = 1 ∧
      (∀ φ : particleSubspace N, ‖φ.1‖ = 1 →
        temperedEnergy U μ t σ hσ.le N ψ ≤ temperedEnergy U μ t σ hσ.le N φ) ∧
      SatisfiesTemperedEL U μ t σ lam ψ.1 := by
  obtain ⟨ψ, hnorm, hmin⟩ := theorem_minimizer_le hU hμ ht hσ N
  exact ⟨ψ, _, hnorm, hmin, satisfiesTemperedEL_of_isMinimizer hσ.le ψ hnorm hmin⟩

/-! ### Section 3: Cauchy--Schwarz Decay Bound and Weak Localization (Section 5.5) -/

/-- **Cauchy--Schwarz decay estimate (Section 5.5, lines 1256--1261)**: for
$\psi \in \mathbb{H}_{\mathrm{SP}}^{\odot N}$, $\sigma \ge 0$, and $n \in \mathbb{N}^+$,
$|(X_\sigma^\dagger(\psi \odot \psi))_n| \le \|\psi\|_{-\sigma} \|\psi \odot \psi\|_{-\sigma}
n^\sigma$. -/
theorem norm_temperedNonlinCoord_le {σ : ℝ} (hσ : 0 ≤ σ) {N : ℕ} {ψ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (n : ℕ+) :
    ‖temperedNonlinCoord σ ψ n‖ ≤
      ‖fockToWeightedNeg hσ ψ‖ * ‖temperedSymMul hσ hψ hψ‖ * (n : ℝ) ^ σ := by
  classical
  let a : ℕ+ → ℝ := fun l ↦ ‖ψ l‖ * (l : ℝ) ^ (-σ)
  let b : ℕ+ → ℝ := fun l ↦ ‖dirichletProd ψ ψ (l * n)‖ * ((l * n : ℕ+) : ℝ) ^ (-σ)
  have ha_sq : ∀ l : ℕ+, a l ^ 2 = ‖ψ l‖ ^ 2 * (l : ℝ) ^ (-2 * σ) := fun l ↦ by
    dsimp only [a]
    rw [mul_pow, ← Real.rpow_natCast ((l : ℝ) ^ (-σ)) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
      show -σ * ((2 : ℕ) : ℝ) = -2 * σ by push_cast; ring]
  have hb_sq : ∀ l : ℕ+, b l ^ 2 =
      ‖dirichletProd ψ ψ (l * n)‖ ^ 2 * ((l * n : ℕ+) : ℝ) ^ (-2 * σ) := fun l ↦ by
    dsimp only [b]
    rw [mul_pow, ← Real.rpow_natCast (((l * n : ℕ+) : ℝ) ^ (-σ)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg _), show -σ * ((2 : ℕ) : ℝ) = -2 * σ by push_cast; ring]
  have ha_sum : Summable fun l : ℕ+ ↦ a l ^ 2 :=
    (weightedSpace_summable_norm_sq (-σ) (fockToWeightedNeg hσ ψ)).congr fun l ↦ by
      rw [fockToWeightedNeg_apply, ha_sq]; ring_nf
  have ha_tsum : ∑' l : ℕ+, a l ^ 2 = ‖fockToWeightedNeg hσ ψ‖ ^ 2 := by
    rw [norm_fockToWeightedNeg_sq]; exact tsum_congr ha_sq
  have hprod_sum : Summable fun m : ℕ+ ↦ ‖dirichletProd ψ ψ m‖ ^ 2 * (m : ℝ) ^ (-2 * σ) :=
    (weightedSpace_summable_norm_sq (-σ) (temperedSymMul hσ hψ hψ)).congr fun m ↦ by
      rw [temperedSymMul_apply]; ring_nf
  have hprod_tsum : ∑' m : ℕ+, ‖dirichletProd ψ ψ m‖ ^ 2 * (m : ℝ) ^ (-2 * σ) =
      ‖temperedSymMul hσ hψ hψ‖ ^ 2 := by
    rw [weightedSpace_norm_sq]
    exact tsum_congr fun m ↦ by rw [temperedSymMul_apply]; ring_nf
  have hb_sum : Summable fun l : ℕ+ ↦ b l ^ 2 :=
    (hprod_sum.comp_injective (mul_right_pnat_inj n)).congr fun l ↦ (hb_sq l).symm
  have hb_tsum_le : ∑' l : ℕ+, b l ^ 2 ≤ ‖temperedSymMul hσ hψ hψ‖ ^ 2 := by
    let g : ℕ+ → ℝ := fun m ↦ if m ∈ Set.range (fun l : ℕ+ ↦ l * n) then
      ‖dirichletProd ψ ψ m‖ ^ 2 * (m : ℝ) ^ (-2 * σ) else 0
    have hg_le : ∀ m : ℕ+, g m ≤ ‖dirichletProd ψ ψ m‖ ^ 2 * (m : ℝ) ^ (-2 * σ) := fun m ↦ by
      dsimp only [g]; split_ifs
      · exact le_rfl
      · positivity
    have hg_sum : Summable g :=
      Summable.of_nonneg_of_le (fun m ↦ by dsimp only [g]; split_ifs <;> positivity) hg_le hprod_sum
    have hgeq : ∑' l : ℕ+, b l ^ 2 = ∑' m : ℕ+, g m := by
      have hg_tsum : ∑' l : ℕ+, g (l * n) = ∑' m : ℕ+, g m :=
        (mul_right_pnat_inj n).tsum_eq fun m hm ↦ by
          by_contra hnot; apply hm; dsimp only [g]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      rw [← hg_tsum]
      refine tsum_congr fun l ↦ ?_
      dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨l, rfl⟩ h, hb_sq]
    rw [hgeq, ← hprod_tsum]
    exact Summable.tsum_le_tsum hg_le hg_sum hprod_sum
  have hcs_fin : ∀ S : Finset ℕ+,
      ∑ l ∈ S, a l * b l ≤ ‖fockToWeightedNeg hσ ψ‖ * ‖temperedSymMul hσ hψ hψ‖ := fun S ↦ by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq S a b
    have h2 : ∑ l ∈ S, a l ^ 2 ≤ ‖fockToWeightedNeg hσ ψ‖ ^ 2 :=
      ha_tsum ▸ ha_sum.sum_le_tsum S fun _ _ ↦ sq_nonneg _
    have h3 : ∑ l ∈ S, b l ^ 2 ≤ ‖temperedSymMul hσ hψ hψ‖ ^ 2 :=
      (hb_sum.sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans hb_tsum_le
    have hsq : (∑ l ∈ S, a l * b l) ^ 2 ≤
        (‖fockToWeightedNeg hσ ψ‖ * ‖temperedSymMul hσ hψ hψ‖) ^ 2 := by
      rw [mul_pow]
      exact h1.trans (mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
    have hnnL : 0 ≤ ∑ l ∈ S, a l * b l :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (by positivity) (by positivity)
    have hnnR : 0 ≤ ‖fockToWeightedNeg hσ ψ‖ * ‖temperedSymMul hσ hψ hψ‖ := by positivity
    nlinarith
  have hab_sum : Summable fun l : ℕ+ ↦ a l * b l :=
    summable_of_sum_le (fun l ↦ mul_nonneg (by positivity) (by positivity)) hcs_fin
  have hab_tsum : ∑' l : ℕ+, a l * b l ≤ ‖fockToWeightedNeg hσ ψ‖ * ‖temperedSymMul hσ hψ hψ‖ :=
    le_of_tendsto hab_sum.hasSum (Eventually.of_forall hcs_fin)
  have hterm_norm : ∀ l : ℕ+,
      ‖star (ψ l) * dirichletProd ψ ψ (l * n) * (((l : ℝ) ^ (-2 * σ) : ℝ) : ℂ)‖ =
        a l * b l * (n : ℝ) ^ σ := fun l ↦ by
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    dsimp only [a, b]
    rw [PNat.mul_coe, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hpow : (l : ℝ) ^ (-2 * σ) = (l : ℝ) ^ (-σ) * (l : ℝ) ^ (-σ) *
        ((n : ℝ) ^ (-σ) * (n : ℝ) ^ σ) := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr l.pos), ← Real.rpow_add (Nat.cast_pos.mpr n.pos),
        neg_add_cancel, Real.rpow_zero, mul_one, show -σ + -σ = -2 * σ by ring]
    rw [hpow]; ring
  have hnorm_sum : Summable fun l : ℕ+ ↦
      ‖star (ψ l) * dirichletProd ψ ψ (l * n) * (((l : ℝ) ^ (-2 * σ) : ℝ) : ℂ)‖ :=
    (hab_sum.mul_right ((n : ℝ) ^ σ)).congr fun l ↦ (hterm_norm l).symm
  calc ‖temperedNonlinCoord σ ψ n‖
      ≤ ∑' l : ℕ+, ‖star (ψ l) * dirichletProd ψ ψ (l * n) * (((l : ℝ) ^ (-2 * σ) : ℝ) : ℂ)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ = (∑' l : ℕ+, a l * b l) * (n : ℝ) ^ σ := by
        simp_rw [hterm_norm]; exact tsum_mul_right
    _ ≤ ‖fockToWeightedNeg hσ ψ‖ * ‖temperedSymMul hσ hψ hψ‖ * (n : ℝ) ^ σ :=
        mul_le_mul_of_nonneg_right hab_tsum (by positivity)

/-- **Weak localization of tempered E--L solutions (Section 5.5, line 1262)**: if
$\psi \in \mathbb{H}_{\mathrm{SP}}^{\odot N}$ satisfies `SatisfiesTemperedEL U μ t σ lam ψ` with
$\sigma \ge 0$ and $\lambda \neq 0$, then $|\psi_n| = O(n^{-\sigma})$. -/
theorem weak_localization_of_temperedEL {U μ t σ lam : ℝ} (hσ : 0 ≤ σ) (hlam : lam ≠ 0)
    {N : ℕ} {ψ : FockSpace} (hψ : ψ ∈ particleSubspace N)
    (hEL : SatisfiesTemperedEL U μ t σ lam ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ+, ‖ψ n‖ ≤ C * (n : ℝ) ^ (-σ) := by
  let K0 : ℝ := (|U| / 2) * (N : ℝ) ^ 2 + (|U| / 2 + |μ|) * (N : ℝ)
  let C : ℝ := (K0 * ‖ψ‖ + (|t| / 2) * ‖fockToWeightedNeg hσ ψ‖ * ‖temperedSymMul hσ hψ hψ‖) / |lam|
  have hlam_pos : 0 < |lam| := abs_pos.mpr hlam
  refine ⟨C, by positivity, fun n ↦ ?_⟩
  by_cases hn : omegaTotal n = N
  · have hEq := (satisfiesTemperedEL_iff U μ t σ lam ψ).mp hEL n
    have hnorm_eq : |lam| * ‖ψ n‖ =
        ‖(boseHubbardDiagCoeff U μ n : ℂ) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * ψ n -
          ((t / 2 : ℝ) : ℂ) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * temperedNonlinCoord σ ψ n‖ := by
      rw [hEq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have habs_h : |boseHubbardDiagCoeff U μ n| ≤ K0 := by
      have hq : (factorSqSum n : ℝ) ≤ (N : ℝ) ^ 2 := by
        exact_mod_cast hn ▸ factorSqSum_le_sq_omegaTotal n
      have h1 : |U / 2 + μ| ≤ |U| / 2 + |μ| := by
        simpa [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)] using abs_add_le (U / 2) μ
      have hcoeff : boseHubbardDiagCoeff U μ n =
          (U / 2) * (factorSqSum n : ℝ) - (U / 2 + μ) * (N : ℝ) := by
        rw [boseHubbardDiagCoeff_eq_sum_primes, factorSqSum_eq_sum_primeFactors,
          ← hn, omegaTotal_eq_sum_factorization, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
      rw [hcoeff]
      have htri := abs_sub ((U / 2) * (factorSqSum n : ℝ)) ((U / 2 + μ) * (N : ℝ))
      rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
        Nat.abs_cast, Nat.abs_cast] at htri
      dsimp only [K0]; nlinarith [abs_nonneg U, Nat.cast_nonneg (α := ℝ) N]
    have hpow_le : (n : ℝ) ^ (-2 * σ) ≤ (n : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast n.pos) (by linarith)
    have hψn_le : ‖ψ n‖ ≤ ‖ψ‖ := lp.norm_apply_le_norm (by norm_num) ψ n
    have hterm1 : ‖(boseHubbardDiagCoeff U μ n : ℂ) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * ψ n‖ ≤
        K0 * ‖ψ‖ * (n : ℝ) ^ (-σ) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      have h1 : |boseHubbardDiagCoeff U μ n| * (n : ℝ) ^ (-2 * σ) ≤ K0 * (n : ℝ) ^ (-σ) :=
        mul_le_mul habs_h hpow_le (by positivity) (by positivity)
      calc |boseHubbardDiagCoeff U μ n| * (n : ℝ) ^ (-2 * σ) * ‖ψ n‖
          ≤ (K0 * (n : ℝ) ^ (-σ)) * ‖ψ‖ := mul_le_mul h1 hψn_le (norm_nonneg _) (by positivity)
        _ = K0 * ‖ψ‖ * (n : ℝ) ^ (-σ) := by ring
    have hterm2 : ‖((t / 2 : ℝ) : ℂ) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) *
        temperedNonlinCoord σ ψ n‖ ≤
        (|t| / 2) * ‖fockToWeightedNeg hσ ψ‖ * ‖temperedSymMul hσ hψ hψ‖ * (n : ℝ) ^ (-σ) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      have hcs := norm_temperedNonlinCoord_le hσ hψ n
      have hpow_id : (n : ℝ) ^ (-2 * σ) * (n : ℝ) ^ σ = (n : ℝ) ^ (-σ) := by
        rw [← Real.rpow_add (Nat.cast_pos.mpr n.pos)]; congr 1; ring
      calc |t| / 2 * (n : ℝ) ^ (-2 * σ) * ‖temperedNonlinCoord σ ψ n‖
          ≤ |t| / 2 * (n : ℝ) ^ (-2 * σ) *
              (‖fockToWeightedNeg hσ ψ‖ * ‖temperedSymMul hσ hψ hψ‖ * (n : ℝ) ^ σ) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (|t| / 2) * ‖fockToWeightedNeg hσ ψ‖ * ‖temperedSymMul hσ hψ hψ‖ *
              ((n : ℝ) ^ (-2 * σ) * (n : ℝ) ^ σ) := by ring
        _ = _ := by rw [hpow_id]
    have hsum_bound : |lam| * ‖ψ n‖ ≤
        (K0 * ‖ψ‖ + (|t| / 2) * ‖fockToWeightedNeg hσ ψ‖ * ‖temperedSymMul hσ hψ hψ‖) *
          (n : ℝ) ^ (-σ) := by
      rw [hnorm_eq]
      exact (norm_sub_le _ _).trans (by linarith)
    dsimp only [C]
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam_pos]
    linarith
  · rw [(mem_particleSubspace_iff N ψ).mp hψ n hn, norm_zero]
    positivity

end Papers.arxiv_2609_21438
