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

public import Papers.arxiv_2609_21438.FockSpace
public import Papers.arxiv_2609_21438.GenBosonTransform

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Sqrt

/-!
# Pairwise Coprime Support and the Veronese Functional

This module formalizes Appendix Subsection 7.2 of J. Fransson and A. P. Sowa: the symmetric
product $\ket{\psi} \odot \ket{\psi}$ and squared-norm functional $F(\psi) = \|\psi \odot \psi\|^2$
for states supported on a pairwise coprime subset $S \subseteq \mathbb{N}^+$.

## Main declarations

- `IsPairwiseCoprime`, `coprime_mul_eq_iff`: pairwise coprimality on $\mathbb{N}^+$ and
  uniqueness of unordered products $ab = cd$ for $a, b, c, d \in S$.
- `dirichletProd_coprime_sq`, `dirichletProd_coprime_mul`, `dirichletProd_coprime_eq_zero`:
  Veronese-type expansion of $\psi \odot \psi$ on pairwise coprime support.
- `summable_norm_sq_dirichletProd_coprime`, `symProdSqNorm_coprime_eq`,
  `symProdSqNorm_coprime_eq_two_sub`, `symProdSqNorm_coprime_finset_eq`: exact $\ell^2$ norm
  formulas $F = 2 - \sum_n |x_n|^4$ and the finite-support matrix sum expansion.
- `one_le_symProdSqNorm_coprime`, `symProdSqNorm_coprime_eq_one_iff`,
  `symProdSqNorm_coprime_finset_le`, `one_lt_symProdSqNorm_coprime_finset`,
  `symProdSqNorm_coprime_finset_eq_max_iff`, `coprime_positive_critical_point_unique`,
  `symProdSqNorm_coprime_lt_two`, `exists_symProdSqNorm_coprime_gt_of_infinite`: sharp bounds,
  unique maximizer, boundary minimizers, and infinite-support supremum $2$ (unattained).

## Source correspondence

Formalizes Appendix Subsection 7.2 of J. Fransson and A. P. Sowa, *Entanglement-Inducing Quantum
Markov Processes*, `arXiv:2609.21438v1`.
-/

public section

namespace Papers.arxiv_2609_21438

open scoped BigOperators

private lemma tsum_zero_of_forall {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {f : α → β} (h : ∀ a, f a = 0) : ∑' a, f a = 0 := by simp [h]

private lemma summable_norm_sq_fock (ψ : FockSpace) : Summable fun n : ℕ+ ↦ ‖ψ n‖ ^ 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp ψ).summable hp

private lemma norm_sq_fock_eq_tsum (ψ : FockSpace) : ‖ψ‖ ^ 2 = ∑' n : ℕ+, ‖ψ n‖ ^ 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum hp ψ

private lemma summable_norm_pow_four_fock (ψ : FockSpace) : Summable fun n : ℕ+ ↦ ‖ψ n‖ ^ 4 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_norm_sq_fock ψ).mul_left (‖ψ‖ ^ 2))
  have hle : ‖ψ n‖ ≤ ‖ψ‖ := lp.norm_apply_le_norm (by simp) ψ n
  have hsq : ‖ψ n‖ ^ 2 ≤ ‖ψ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  calc ‖ψ n‖ ^ 4 = ‖ψ n‖ ^ 2 * ‖ψ n‖ ^ 2 := by ring
    _ ≤ ‖ψ‖ ^ 2 * ‖ψ n‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-! ### Section 1: Pairwise Coprime Support and Veronese Expansion -/

/-- A subset $S \subseteq \mathbb{N}^+$ is pairwise coprime if any two distinct $m, n \in S$
satisfy $\gcd(m, n) = 1$. -/
def IsPairwiseCoprime (S : Set ℕ+) : Prop :=
  S.Pairwise fun m n ↦ Nat.Coprime (m : ℕ) (n : ℕ)

@[simp]
theorem isPairwiseCoprime_iff (S : Set ℕ+) :
    IsPairwiseCoprime S ↔ S.Pairwise fun m n ↦ Nat.Coprime (m : ℕ) (n : ℕ) := Iff.rfl

/-- On a pairwise coprime subset $S \subseteq \mathbb{N}^+$ (even if $1 \in S$), two products of
pairs from $S$ coincide if and only if they have the same unordered factors. -/
theorem coprime_mul_eq_iff {S : Set ℕ+} (hS : IsPairwiseCoprime S) {a b c d : ℕ+}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    a * b = c * d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro hab
    by_cases hac : a = c
    · exact Or.inl ⟨hac, mul_left_cancel (hac ▸ hab)⟩
    · by_cases had : a = d
      · exact Or.inr ⟨had, mul_left_cancel (by rwa [mul_comm c d, ← had] at hab)⟩
      · exfalso
        have hcop_cd : Nat.Coprime (a : ℕ) ((c : ℕ) * (d : ℕ)) :=
          (hS ha hc hac).mul_right (hS ha hd had)
        have hdvd_a : (a : ℕ) ∣ (c : ℕ) * (d : ℕ) :=
          ⟨(b : ℕ), by simpa [PNat.mul_coe] using (congrArg PNat.val hab).symm⟩
        have ha1 : a = 1 := PNat.eq (Nat.eq_one_of_dvd_one (hcop_cd.dvd_of_dvd_mul_left
          (by simpa using hdvd_a)))
        have hb_eq : b = c * d := by simpa [ha1] using hab
        by_cases hbc : b = c
        · have hd1 : d = 1 := by
            have h1 : c * 1 = c * d := by simpa [hbc] using hb_eq
            exact (mul_left_cancel h1).symm
          exact had (ha1.trans hd1.symm)
        · have hcop_cb : Nat.Coprime (c : ℕ) (b : ℕ) := hS hc hb (Ne.symm hbc)
          have hdvd_c : (c : ℕ) ∣ (b : ℕ) :=
            ⟨(d : ℕ), by simpa [PNat.mul_coe] using congrArg PNat.val hb_eq⟩
          have hc1 : c = 1 := PNat.eq (Nat.eq_one_of_dvd_one (hcop_cb.dvd_of_dvd_mul_left
            (by simpa using hdvd_c)))
          exact hac (ha1.trans hc1.symm)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact mul_comm a b

private lemma genCreate_mul_eq_zero_of_not_factor {S : Set ℕ+} {ψ : FockSpace}
    (hsupp : ∀ k, k ∉ S → ψ k = 0) {a r : ℕ+}
    (h : ∀ b ∈ S, a ∈ S → a * b ≠ r) : ψ a * genCreate a ψ r = 0 := by
  by_cases ha : a ∈ S
  · by_cases hd : (a : ℕ) ∣ (r : ℕ)
    · rw [genCreate_apply]; simp only [hd, ↓reduceDIte]
      let b : ℕ+ := ⟨(r : ℕ) / (a : ℕ), Nat.div_pos (Nat.le_of_dvd r.pos hd) a.pos⟩
      have hmul : a * b = r := PNat.eq (Nat.mul_div_cancel' hd)
      have hb : b ∉ S := fun hbS ↦ h b hbS ha hmul
      change ψ a * ψ b = 0
      rw [hsupp b hb, mul_zero]
    · rw [genCreate_apply_of_not_dvd a ψ r hd, mul_zero]
  · rw [hsupp a ha, zero_mul]

/-- Veronese diagonal coefficient: for $\psi \in \mathbb{H}^\odot$ supported on a pairwise coprime
set $S$ and $n \in S$, $(\psi \odot \psi)_{n^2} = \psi_n^2$. -/
theorem dirichletProd_coprime_sq {S : Set ℕ+} (hS : IsPairwiseCoprime S) {ψ : FockSpace}
    (hsupp : ∀ k, k ∉ S → ψ k = 0) {n : ℕ+} (hn : n ∈ S) :
    dirichletProd ψ ψ (n * n) = (ψ n) ^ 2 := by
  rw [dirichletProd_eq_tsum_genCreate_apply, tsum_eq_single n]
  · rw [genCreate_apply_mul, sq]
  · intro a han
    refine genCreate_mul_eq_zero_of_not_factor hsupp fun b hb ha hmul ↦ ?_
    rcases (coprime_mul_eq_iff hS ha hb hn hn).mp hmul with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact han h1

/-- Veronese off-diagonal coefficient: for $\psi \in \mathbb{H}^\odot$ supported on a pairwise
coprime set $S$ and distinct $m, n \in S$, $(\psi \odot \psi)_{mn} = 2 \psi_m \psi_n$. -/
theorem dirichletProd_coprime_mul {S : Set ℕ+} (hS : IsPairwiseCoprime S) {ψ : FockSpace}
    (hsupp : ∀ k, k ∉ S → ψ k = 0) {m n : ℕ+} (hm : m ∈ S) (hn : n ∈ S) (hmn : m ≠ n) :
    dirichletProd ψ ψ (m * n) = 2 * ψ m * ψ n := by
  rw [dirichletProd_eq_tsum_genCreate_apply, tsum_eq_sum (s := ({m, n} : Finset ℕ+))]
  · rw [Finset.sum_pair hmn, genCreate_apply_mul]
    have hcomm : m * n = n * m := mul_comm m n
    rw [hcomm, genCreate_apply_mul]; ring
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    refine genCreate_mul_eq_zero_of_not_factor hsupp fun b hb haS hmul ↦ ?_
    rcases (coprime_mul_eq_iff hS haS hb hm hn).mp hmul with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ha.1 h1
    · exact ha.2 h1

/-- Outside $\{ab : a, b \in S\}$, the Dirichlet self-product of a state supported on $S$
vanishes identically. -/
theorem dirichletProd_coprime_eq_zero {S : Set ℕ+} {ψ : FockSpace}
    (hsupp : ∀ k, k ∉ S → ψ k = 0) {r : ℕ+} (hr : ∀ a ∈ S, ∀ b ∈ S, a * b ≠ r) :
    dirichletProd ψ ψ r = 0 := by
  rw [dirichletProd_eq_tsum_genCreate_apply]
  exact tsum_zero_of_forall fun a ↦ genCreate_mul_eq_zero_of_not_factor hsupp fun b hb ha ↦
    hr a ha b hb

/-! ### Section 2: Exact Norm Formulas via the Matrix Sum Decomposition -/

private noncomputable def veroneseMatrix (ψ : FockSpace) (p : ℕ+ × ℕ+) : ℝ :=
  if p.1 = p.2 then ‖ψ p.1‖ ^ 4 else 2 * ‖ψ p.1‖ ^ 2 * ‖ψ p.2‖ ^ 2

private lemma veroneseMatrix_eq_sub (ψ : FockSpace) (p : ℕ+ × ℕ+) :
    veroneseMatrix ψ p =
      2 * ‖ψ p.1‖ ^ 2 * ‖ψ p.2‖ ^ 2 - if p.1 = p.2 then ‖ψ p.1‖ ^ 4 else 0 := by
  unfold veroneseMatrix; split_ifs with h
  · rw [h]; ring
  · ring

private lemma veroneseMatrix_eq_zero_of_not_mem {S : Set ℕ+} {ψ : FockSpace}
    (hsupp : ∀ k, k ∉ S → ψ k = 0) {c d : ℕ+} (hnot : c ∉ S ∨ d ∉ S) :
    veroneseMatrix ψ (c, d) = 0 := by
  unfold veroneseMatrix
  rcases hnot with hc | hd
  · split_ifs <;> simp [hsupp c hc]
  · split_ifs with h
    · dsimp only at h; rw [h]; simp [hsupp d hd]
    · simp [hsupp d hd]

private lemma hasSum_diag_pow_four (ψ : FockSpace) :
    HasSum (fun p : ℕ+ × ℕ+ ↦ if p.1 = p.2 then ‖ψ p.1‖ ^ 4 else 0)
      (∑' n : ℕ+, ‖ψ n‖ ^ 4) := by
  have hinj : Function.Injective (fun n : ℕ+ ↦ (n, n)) := fun _ _ h ↦ (Prod.mk.inj h).1
  refine (hinj.hasSum_iff fun p hp ↦ ?_).mp (by
    simpa only [Function.comp_def, ↓reduceIte] using (summable_norm_pow_four_fock ψ).hasSum)
  have hne : p.1 ≠ p.2 := fun h ↦ hp ⟨p.1, Prod.ext rfl h⟩
  simp [hne]

private lemma hasSum_veroneseMatrix (ψ : FockSpace) :
    HasSum (veroneseMatrix ψ) (2 * ‖ψ‖ ^ 4 - ∑' n : ℕ+, ‖ψ n‖ ^ 4) := by
  have hnorm_sum : Summable fun n : ℕ+ ↦ ‖‖ψ n‖ ^ 2‖ := (summable_norm_sq_fock ψ).norm
  have hprod_sum : Summable fun p : ℕ+ × ℕ+ ↦ ‖ψ p.1‖ ^ 2 * ‖ψ p.2‖ ^ 2 :=
    (summable_norm_sq_fock ψ).mul_of_nonneg (summable_norm_sq_fock ψ)
      (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
  have hprod_tsum :
      ∑' p : ℕ+ × ℕ+, ‖ψ p.1‖ ^ 2 * ‖ψ p.2‖ ^ 2 =
        (∑' n : ℕ+, ‖ψ n‖ ^ 2) * (∑' n : ℕ+, ‖ψ n‖ ^ 2) := by
    rw [tsum_mul_tsum_of_summable_norm hnorm_sum hnorm_sum]
  have hprod : HasSum (fun p : ℕ+ × ℕ+ ↦ ‖ψ p.1‖ ^ 2 * ‖ψ p.2‖ ^ 2) (‖ψ‖ ^ 4) := by
    have h := hprod_sum.hasSum
    rw [hprod_tsum, ← norm_sq_fock_eq_tsum ψ] at h
    convert h using 1; ring
  have h1 : HasSum (fun p : ℕ+ × ℕ+ ↦ 2 * ‖ψ p.1‖ ^ 2 * ‖ψ p.2‖ ^ 2) (2 * ‖ψ‖ ^ 4) := by
    convert hprod.mul_left 2 using 1; funext p; ring
  exact (h1.sub (hasSum_diag_pow_four ψ)).congr_fun fun p ↦ veroneseMatrix_eq_sub ψ p

private lemma tsum_fiber_veroneseMatrix {S : Set ℕ+} (hS : IsPairwiseCoprime S) {ψ : FockSpace}
    (hsupp : ∀ k, k ∉ S → ψ k = 0) (r : ℕ+) :
    ∑' p : {p : ℕ+ × ℕ+ // p.1 * p.2 = r}, veroneseMatrix ψ p.1 =
      ‖dirichletProd ψ ψ r‖ ^ 2 := by
  classical
  by_cases hr : ∃ a ∈ S, ∃ b ∈ S, a * b = r
  · obtain ⟨a, ha, b, hb, rfl⟩ := hr
    by_cases hab : a = b
    · subst hab
      rw [dirichletProd_coprime_sq hS hsupp ha, norm_pow,
        tsum_eq_single (⟨(a, a), rfl⟩ : {p : ℕ+ × ℕ+ // p.1 * p.2 = a * a})]
      · simp [veroneseMatrix]; ring
      · rintro ⟨⟨c, d⟩, hcd⟩ hne
        refine veroneseMatrix_eq_zero_of_not_mem hsupp ?_
        by_contra hboth; push Not at hboth
        rcases (coprime_mul_eq_iff hS hboth.1 hboth.2 ha ha).mp hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne (Subtype.ext rfl)
        · exact hne (Subtype.ext rfl)
    · rw [dirichletProd_coprime_mul hS hsupp ha hb hab]
      let p₁ : {p : ℕ+ × ℕ+ // p.1 * p.2 = a * b} := ⟨(a, b), rfl⟩
      let p₂ : {p : ℕ+ × ℕ+ // p.1 * p.2 = a * b} := ⟨(b, a), mul_comm b a⟩
      have hp12 : p₁ ≠ p₂ := fun h ↦ hab (congrArg (fun x ↦ x.1.1) h)
      rw [tsum_eq_sum (s := ({p₁, p₂} : Finset _))]
      · rw [Finset.sum_pair hp12]
        simp only [p₁, p₂, veroneseMatrix, hab, Ne.symm hab, ↓reduceIte, norm_mul,
          Complex.norm_ofNat]
        ring
      · rintro ⟨⟨c, d⟩, hcd⟩ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        refine veroneseMatrix_eq_zero_of_not_mem hsupp ?_
        by_contra hboth; push Not at hboth
        rcases (coprime_mul_eq_iff hS hboth.1 hboth.2 ha hb).mp hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnot.1 (Subtype.ext rfl)
        · exact hnot.2 (Subtype.ext rfl)
  · push Not at hr
    rw [dirichletProd_coprime_eq_zero hsupp hr, norm_zero, zero_pow two_ne_zero]
    refine tsum_zero_of_forall ?_
    rintro ⟨⟨c, d⟩, hcd⟩
    refine veroneseMatrix_eq_zero_of_not_mem hsupp ?_
    by_contra hboth; push Not at hboth
    exact hr c hboth.1 d hboth.2 hcd

private lemma hasSum_symProdSqNorm_coprime {S : Set ℕ+} (hS : IsPairwiseCoprime S) {ψ : FockSpace}
    (hsupp : ∀ k, k ∉ S → ψ k = 0) :
    HasSum (fun r : ℕ+ ↦ ‖dirichletProd ψ ψ r‖ ^ 2) (2 * ‖ψ‖ ^ 4 - ∑' n : ℕ+, ‖ψ n‖ ^ 4) := by
  let e := Equiv.sigmaFiberEquiv (fun p : ℕ+ × ℕ+ ↦ p.1 * p.2)
  have hσ : HasSum (fun s : (Σ r : ℕ+, {p : ℕ+ × ℕ+ // p.1 * p.2 = r}) ↦ veroneseMatrix ψ s.2.1)
      (2 * ‖ψ‖ ^ 4 - ∑' n : ℕ+, ‖ψ n‖ ^ 4) :=
    (e.hasSum_iff).mpr (hasSum_veroneseMatrix ψ)
  have hfib : ∀ r : ℕ+, HasSum (fun p : {p : ℕ+ × ℕ+ // p.1 * p.2 = r} ↦ veroneseMatrix ψ p.1)
      (‖dirichletProd ψ ψ r‖ ^ 2) := fun r ↦ by
    rw [← tsum_fiber_veroneseMatrix hS hsupp r]
    exact (hσ.summable.comp_injective (sigma_mk_injective (i := r))).hasSum
  exact hσ.sigma hfib

/-- For any Fock-space state supported on a pairwise coprime set, $\psi \odot \psi$ lies in
$\ell^2(\mathbb{N}^+)$. -/
theorem summable_norm_sq_dirichletProd_coprime {S : Set ℕ+} (hS : IsPairwiseCoprime S)
    {ψ : FockSpace} (hsupp : ∀ k, k ∉ S → ψ k = 0) :
    Summable fun m : ℕ+ ↦ ‖dirichletProd ψ ψ m‖ ^ 2 :=
  (hasSum_symProdSqNorm_coprime hS hsupp).summable

/-- General norm identity for pairwise coprime support:
$\|\psi \odot \psi\|^2 = 2 \|\psi\|^4 - \sum_{n \in \mathbb{N}^+} |\psi_n|^4$. -/
theorem symProdSqNorm_coprime_eq {S : Set ℕ+} (hS : IsPairwiseCoprime S)
    {ψ : FockSpace} (hsupp : ∀ k, k ∉ S → ψ k = 0) :
    ∑' m : ℕ+, ‖dirichletProd ψ ψ m‖ ^ 2 = 2 * ‖ψ‖ ^ 4 - ∑' n : ℕ+, ‖ψ n‖ ^ 4 :=
  (hasSum_symProdSqNorm_coprime hS hsupp).tsum_eq

/-- Normalized Veronese norm formula: for $\|\psi\| = 1$ supported on a pairwise coprime set,
$\|\psi \odot \psi\|^2 = 2 - \sum_{n \in \mathbb{N}^+} |\psi_n|^4$. -/
theorem symProdSqNorm_coprime_eq_two_sub {S : Set ℕ+} (hS : IsPairwiseCoprime S)
    {ψ : FockSpace} (hsupp : ∀ k, k ∉ S → ψ k = 0) (hnorm : ‖ψ‖ = 1) :
    ∑' m : ℕ+, ‖dirichletProd ψ ψ m‖ ^ 2 = 2 - ∑' n : ℕ+, ‖ψ n‖ ^ 4 := by
  rw [symProdSqNorm_coprime_eq hS hsupp, hnorm]; ring

/-- Finite-support Veronese expansion: for $\psi$ supported on a finite pairwise coprime set $S$,
$\|\psi \odot \psi\|^2 = \sum_{n \in S} |\psi_n|^4 + 4 \sum_{m < n \in S} |\psi_m|^2 |\psi_n|^2$. -/
theorem symProdSqNorm_coprime_finset_eq {S : Finset ℕ+} (hS : IsPairwiseCoprime (S : Set ℕ+))
    {ψ : FockSpace} (hsupp : ∀ k, k ∉ S → ψ k = 0) :
    ∑' m : ℕ+, ‖dirichletProd ψ ψ m‖ ^ 2 =
      ∑ n ∈ S, ‖ψ n‖ ^ 4 + 4 * ∑ m ∈ S, ∑ n ∈ S.filter (m < ·), ‖ψ m‖ ^ 2 * ‖ψ n‖ ^ 2 := by
  rw [symProdSqNorm_coprime_eq hS (fun k hk ↦ hsupp k hk)]
  have hsq : ‖ψ‖ ^ 2 = ∑ n ∈ S, ‖ψ n‖ ^ 2 := by
    rw [norm_sq_fock_eq_tsum, tsum_eq_sum (s := S)]
    intro k hk; simp [hsupp k hk]
  have h4 : ∑' n : ℕ+, ‖ψ n‖ ^ 4 = ∑ n ∈ S, ‖ψ n‖ ^ 4 :=
    tsum_eq_sum fun k hk ↦ by simp [hsupp k hk]
  have hsplit : ∀ m ∈ S,
      ∑ n ∈ S, ‖ψ m‖ ^ 2 * ‖ψ n‖ ^ 2 =
        ‖ψ m‖ ^ 4 + ∑ n ∈ S.filter (m < ·), ‖ψ m‖ ^ 2 * ‖ψ n‖ ^ 2 +
          ∑ n ∈ S.filter (· < m), ‖ψ m‖ ^ 2 * ‖ψ n‖ ^ 2 := fun m hm ↦ by
    have hpart : S = insert m (S.filter (m < ·) ∪ S.filter (· < m)) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hk; rcases lt_trichotomy m k with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨hk, hlt⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hk, hgt⟩)
      · rintro (rfl | ⟨hk, _⟩ | ⟨hk, _⟩) <;> assumption
    have hdisj : Disjoint (S.filter (m < ·)) (S.filter (· < m)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hnotmem : m ∉ S.filter (m < ·) ∪ S.filter (· < m) := by simp
    conv_lhs => rw [hpart]
    rw [Finset.sum_insert hnotmem, Finset.sum_union hdisj]; ring
  have hswap : ∑ m ∈ S, ∑ n ∈ S.filter (· < m), ‖ψ m‖ ^ 2 * ‖ψ n‖ ^ 2 =
      ∑ m ∈ S, ∑ n ∈ S.filter (m < ·), ‖ψ m‖ ^ 2 * ‖ψ n‖ ^ 2 := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    split_ifs <;> ring
  have hsq2 : (∑ n ∈ S, ‖ψ n‖ ^ 2) ^ 2 =
      ∑ n ∈ S, ‖ψ n‖ ^ 4 + 2 * ∑ m ∈ S, ∑ n ∈ S.filter (m < ·), ‖ψ m‖ ^ 2 * ‖ψ n‖ ^ 2 := by
    calc (∑ n ∈ S, ‖ψ n‖ ^ 2) ^ 2
        = ∑ m ∈ S, ∑ n ∈ S, ‖ψ m‖ ^ 2 * ‖ψ n‖ ^ 2 := by rw [sq, Finset.sum_mul_sum]
      _ = ∑ m ∈ S, (‖ψ m‖ ^ 4 + ∑ n ∈ S.filter (m < ·), ‖ψ m‖ ^ 2 * ‖ψ n‖ ^ 2 +
            ∑ n ∈ S.filter (· < m), ‖ψ m‖ ^ 2 * ‖ψ n‖ ^ 2) := Finset.sum_congr rfl hsplit
      _ = ∑ n ∈ S, ‖ψ n‖ ^ 4 + ∑ m ∈ S, ∑ n ∈ S.filter (m < ·), ‖ψ m‖ ^ 2 * ‖ψ n‖ ^ 2 +
            ∑ m ∈ S, ∑ n ∈ S.filter (· < m), ‖ψ m‖ ^ 2 * ‖ψ n‖ ^ 2 := by
          simp only [Finset.sum_add_distrib]
      _ = ∑ n ∈ S, ‖ψ n‖ ^ 4 + 2 * ∑ m ∈ S, ∑ n ∈ S.filter (m < ·), ‖ψ m‖ ^ 2 * ‖ψ n‖ ^ 2 := by
          rw [hswap]; ring
  have hnorm4 : ‖ψ‖ ^ 4 = (∑ n ∈ S, ‖ψ n‖ ^ 2) ^ 2 := by
    calc ‖ψ‖ ^ 4 = (‖ψ‖ ^ 2) ^ 2 := by ring
      _ = (∑ n ∈ S, ‖ψ n‖ ^ 2) ^ 2 := by rw [hsq]
  rw [hnorm4, h4, hsq2]; ring

/-! ### Section 3: Sharp Bounds, Extremizers, and Infinite-Support Supremum -/

/-- Lower bound $F(\psi) \ge 1$ for any unit vector $\psi$ supported on a pairwise coprime set. -/
theorem one_le_symProdSqNorm_coprime {S : Set ℕ+} (hS : IsPairwiseCoprime S) {ψ : FockSpace}
    (hsupp : ∀ k, k ∉ S → ψ k = 0) (hnorm : ‖ψ‖ = 1) :
    1 ≤ ∑' m : ℕ+, ‖dirichletProd ψ ψ m‖ ^ 2 := by
  rw [symProdSqNorm_coprime_eq_two_sub hS hsupp hnorm]
  have hle : ∑' n : ℕ+, ‖ψ n‖ ^ 4 ≤ ∑' n : ℕ+, ‖ψ n‖ ^ 2 := by
    refine (summable_norm_pow_four_fock ψ).tsum_le_tsum (fun n ↦ ?_) (summable_norm_sq_fock ψ)
    have h1 : ‖ψ n‖ ≤ 1 := hnorm ▸ lp.norm_apply_le_norm (by simp) ψ n
    have hsq : ‖ψ n‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ψ n)]
    nlinarith [sq_nonneg ‖ψ n‖]
  have hsum : ∑' n : ℕ+, ‖ψ n‖ ^ 2 = 1 := by rw [← norm_sq_fock_eq_tsum, hnorm]; norm_num
  linarith

/-- Boundary minimum characterization: for $\|\psi\| = 1$ supported on pairwise coprime $S$,
$\|\psi \odot \psi\|^2 = 1$ if and only if $\psi$ is concentrated on a single basis ket
($\exists n \in S, |\psi_n| = 1$). -/
theorem symProdSqNorm_coprime_eq_one_iff {S : Set ℕ+} (hS : IsPairwiseCoprime S) {ψ : FockSpace}
    (hsupp : ∀ k, k ∉ S → ψ k = 0) (hnorm : ‖ψ‖ = 1) :
    ∑' m : ℕ+, ‖dirichletProd ψ ψ m‖ ^ 2 = 1 ↔ ∃ n ∈ S, ‖ψ n‖ = 1 := by
  rw [symProdSqNorm_coprime_eq_two_sub hS hsupp hnorm]
  have hsum2 : ∑' n : ℕ+, ‖ψ n‖ ^ 2 = 1 := by rw [← norm_sq_fock_eq_tsum, hnorm]; norm_num
  have hle1 : ∀ n : ℕ+, ‖ψ n‖ ^ 2 ≤ 1 := fun n ↦ by
    have h1 : ‖ψ n‖ ≤ 1 := hnorm ▸ lp.norm_apply_le_norm (by simp) ψ n
    nlinarith [norm_nonneg (ψ n)]
  constructor
  · intro hF
    have hsum4 : ∑' n : ℕ+, ‖ψ n‖ ^ 4 = 1 := by linarith
    have hdiff_sum : Summable fun n : ℕ+ ↦ ‖ψ n‖ ^ 2 - ‖ψ n‖ ^ 4 :=
      (summable_norm_sq_fock ψ).sub (summable_norm_pow_four_fock ψ)
    have hdiff_nn : ∀ n : ℕ+, 0 ≤ ‖ψ n‖ ^ 2 - ‖ψ n‖ ^ 4 := fun n ↦ by
      nlinarith [hle1 n, sq_nonneg ‖ψ n‖]
    have hdiff_tsum : ∑' n : ℕ+, (‖ψ n‖ ^ 2 - ‖ψ n‖ ^ 4) = 0 := by
      rw [(summable_norm_sq_fock ψ).tsum_sub (summable_norm_pow_four_fock ψ), hsum2, hsum4,
        sub_self]
    have hzero_all : ∀ n : ℕ+, ‖ψ n‖ ^ 2 - ‖ψ n‖ ^ 4 = 0 := fun n ↦
      le_antisymm (hdiff_tsum ▸ hdiff_sum.le_tsum n fun k _ ↦ hdiff_nn k) (hdiff_nn n)
    have hex : ∃ n : ℕ+, ψ n ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ψ = 0 := by ext n; exact hall n
      simp [h0] at hnorm
    obtain ⟨n, hn⟩ := hex
    have hns : n ∈ S := by by_contra hnot; exact hn (hsupp n hnot)
    have hsq1 : ‖ψ n‖ ^ 2 = 1 := by
      have hpos : 0 < ‖ψ n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
      have hz := hzero_all n
      nlinarith
    exact ⟨n, hns, by nlinarith [norm_nonneg (ψ n)]⟩
  · rintro ⟨n, -, hn1⟩
    have hother : ∀ k : ℕ+, k ≠ n → ψ k = 0 := fun k hkn ↦ by
      have hle := Summable.sum_le_tsum ({n, k} : Finset ℕ+) (fun _ _ ↦ sq_nonneg _)
        (summable_norm_sq_fock ψ)
      rw [Finset.sum_pair hkn.symm, hn1, hsum2] at hle
      simpa using hle
    have h4 : ∑' k : ℕ+, ‖ψ k‖ ^ 4 = 1 := by
      rw [tsum_eq_single n]
      · rw [hn1]; norm_num
      · intro k hkn; simp [hother k hkn]
    linarith

private lemma finset_nonempty_of_norm_one {S : Finset ℕ+} {ψ : FockSpace}
    (hsupp : ∀ k, k ∉ S → ψ k = 0) (hnorm : ‖ψ‖ = 1) : S.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h0 : ψ = 0 := by ext k; exact hsupp k (by simp [h])
  simp [h0] at hnorm

private lemma finset_sum_norm_sq_eq_one {S : Finset ℕ+} {ψ : FockSpace}
    (hsupp : ∀ k, k ∉ S → ψ k = 0) (hnorm : ‖ψ‖ = 1) : ∑ n ∈ S, ‖ψ n‖ ^ 2 = 1 := by
  have htsum : ∑' k : ℕ+, ‖ψ k‖ ^ 2 = ∑ k ∈ S, ‖ψ k‖ ^ 2 :=
    tsum_eq_sum fun k hk ↦ by simp [hsupp k hk]
  rw [← htsum, ← norm_sq_fock_eq_tsum, hnorm]; norm_num

private lemma finset_max_gap_identity {S : Finset ℕ+} (hS : IsPairwiseCoprime (S : Set ℕ+))
    {ψ : FockSpace} (hsupp : ∀ k, k ∉ S → ψ k = 0) (hnorm : ‖ψ‖ = 1) :
    2 - 1 / (S.card : ℝ) - ∑' m : ℕ+, ‖dirichletProd ψ ψ m‖ ^ 2 =
      ∑ n ∈ S, (‖ψ n‖ ^ 2 - 1 / (S.card : ℝ)) ^ 2 := by
  have hSne : S.Nonempty := finset_nonempty_of_norm_one hsupp hnorm
  have hcard_ne : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hSne.card_pos).ne'
  rw [symProdSqNorm_coprime_eq_two_sub hS (fun k hk ↦ hsupp k hk) hnorm]
  have hsum2 : ∑ n ∈ S, ‖ψ n‖ ^ 2 = 1 := finset_sum_norm_sq_eq_one hsupp hnorm
  have hsum4 : ∑' n : ℕ+, ‖ψ n‖ ^ 4 = ∑ n ∈ S, ‖ψ n‖ ^ 4 :=
    tsum_eq_sum fun k hk ↦ by simp [hsupp k hk]
  rw [hsum4]
  have hexp : ∑ n ∈ S, (‖ψ n‖ ^ 2 - 1 / (S.card : ℝ)) ^ 2 =
      ∑ n ∈ S, ‖ψ n‖ ^ 4 - 2 / (S.card : ℝ) * (∑ n ∈ S, ‖ψ n‖ ^ 2) +
        (S.card : ℝ) * (1 / (S.card : ℝ)) ^ 2 := by
    have hpt : ∀ n ∈ S, (‖ψ n‖ ^ 2 - 1 / (S.card : ℝ)) ^ 2 =
        ‖ψ n‖ ^ 4 - 2 / (S.card : ℝ) * ‖ψ n‖ ^ 2 + (1 / (S.card : ℝ)) ^ 2 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hexp, hsum2]; field_simp; ring

/-- Upper bound $F(\psi) \le 2 - 1/|S|$ for any unit vector supported on a finite pairwise coprime
set $S$. -/
theorem symProdSqNorm_coprime_finset_le {S : Finset ℕ+} (hS : IsPairwiseCoprime (S : Set ℕ+))
    {ψ : FockSpace} (hsupp : ∀ k, k ∉ S → ψ k = 0) (hnorm : ‖ψ‖ = 1) :
    ∑' m : ℕ+, ‖dirichletProd ψ ψ m‖ ^ 2 ≤ 2 - 1 / (S.card : ℝ) := by
  have hgap := finset_max_gap_identity hS hsupp hnorm
  have hnn : 0 ≤ ∑ n ∈ S, (‖ψ n‖ ^ 2 - 1 / (S.card : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Strict lower bound $1 < F(\psi)$ when $|S| \ge 2$ and all amplitudes on $S$ are nonzero. -/
theorem one_lt_symProdSqNorm_coprime_finset {S : Finset ℕ+} (hS : IsPairwiseCoprime (S : Set ℕ+))
    (hcard : 2 ≤ S.card) {ψ : FockSpace} (hsupp : ∀ k, k ∉ S → ψ k = 0)
    (hpos : ∀ n ∈ S, ψ n ≠ 0) (hnorm : ‖ψ‖ = 1) :
    1 < ∑' m : ℕ+, ‖dirichletProd ψ ψ m‖ ^ 2 := by
  have hge := one_le_symProdSqNorm_coprime hS (fun k hk ↦ hsupp k hk) hnorm
  refine lt_of_le_of_ne hge (Ne.symm fun heq ↦ ?_)
  obtain ⟨n, hnS, hn1⟩ :=
    (symProdSqNorm_coprime_eq_one_iff hS (fun k hk ↦ hsupp k hk) hnorm).mp heq
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hex_other : ∃ m ∈ S, m ≠ n := by
    by_cases h : a = n
    · exact ⟨b, hb, fun hb' ↦ hab (h.trans hb'.symm)⟩
    · exact ⟨a, ha, h⟩
  obtain ⟨m, hmS, hmn⟩ := hex_other
  have hsum2 : ∑ k ∈ S, ‖ψ k‖ ^ 2 = 1 := finset_sum_norm_sq_eq_one hsupp hnorm
  have hsub : ({n, m} : Finset ℕ+) ⊆ S := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hle : ∑ k ∈ ({n, m} : Finset ℕ+), ‖ψ k‖ ^ 2 ≤ ∑ k ∈ S, ‖ψ k‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  rw [Finset.sum_pair hmn.symm, hn1, hsum2] at hle
  exact hpos m hmS (by simpa using hle)

/-- Unique maximizer characterization: for $\|\psi\| = 1$ supported on a finite pairwise coprime
set $S$, $\|\psi \odot \psi\|^2 = 2 - 1/|S|$ if and only if $|\psi_n|^2 = 1/|S|$ for all
$n \in S$. -/
theorem symProdSqNorm_coprime_finset_eq_max_iff {S : Finset ℕ+}
    (hS : IsPairwiseCoprime (S : Set ℕ+)) {ψ : FockSpace} (hsupp : ∀ k, k ∉ S → ψ k = 0)
    (hnorm : ‖ψ‖ = 1) :
    ∑' m : ℕ+, ‖dirichletProd ψ ψ m‖ ^ 2 = 2 - 1 / (S.card : ℝ) ↔
      ∀ n ∈ S, ‖ψ n‖ ^ 2 = 1 / (S.card : ℝ) := by
  have hgap := finset_max_gap_identity hS hsupp hnorm
  constructor
  · intro heq
    have h0 : ∑ n ∈ S, (‖ψ n‖ ^ 2 - 1 / (S.card : ℝ)) ^ 2 = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0
    intro n hn
    have hsq0 := hall n hn
    nlinarith
  · intro hall
    have h0 : ∑ n ∈ S, (‖ψ n‖ ^ 2 - 1 / (S.card : ℝ)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by rw [hall n hn, sub_self, zero_pow two_ne_zero]
    linarith

/-- On the open positive orthant of the unit sphere ($\sum_{n \in S} r_n^2 = 1$, $r_n > 0$),
the Lagrange stationarity system $-4 r_n^3 = 2 \lambda r_n$ of $F = 2 - \sum_{n \in S} r_n^4$ has
the unique solution $r_n = 1/\sqrt{|S|}$. -/
theorem coprime_positive_critical_point_unique {S : Finset ℕ+} {r : ℕ+ → ℝ}
    (hrpos : ∀ n ∈ S, 0 < r n) (hnorm : ∑ n ∈ S, r n ^ 2 = 1) {lam : ℝ}
    (hcp : ∀ n ∈ S, -4 * r n ^ 3 = 2 * lam * r n) :
    ∀ n ∈ S, r n = 1 / Real.sqrt (S.card : ℝ) := by
  have hsq : ∀ n ∈ S, r n ^ 2 = -lam / 2 := fun n hn ↦ by
    have h := hcp n hn; have hp := hrpos n hn; nlinarith
  have hsum : (S.card : ℝ) * (-lam / 2) = 1 := by
    calc (S.card : ℝ) * (-lam / 2) = ∑ _n ∈ S, (-lam / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ n ∈ S, r n ^ 2 := Finset.sum_congr rfl fun n hn ↦ (hsq n hn).symm
      _ = 1 := hnorm
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : S.card = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
    rw [h0] at hsum; norm_num at hsum
  have hlam : -lam / 2 = 1 / (S.card : ℝ) := by
    have hne : (S.card : ℝ) ≠ 0 := hcard_pos.ne'
    field_simp at hsum ⊢; linarith
  intro n hn
  have hr2 : r n ^ 2 = (1 / Real.sqrt (S.card : ℝ)) ^ 2 := by
    rw [hsq n hn, hlam, one_div_pow, Real.sq_sqrt hcard_pos.le]
  have hpos_rhs : 0 < 1 / Real.sqrt (S.card : ℝ) := by positivity
  nlinarith [hrpos n hn]

/-- Strict upper bound $F(\psi) < 2$ for every unit vector supported on a pairwise coprime set
(so the supremum $2$ is never attained). -/
theorem symProdSqNorm_coprime_lt_two {S : Set ℕ+} (hS : IsPairwiseCoprime S) {ψ : FockSpace}
    (hsupp : ∀ k, k ∉ S → ψ k = 0) (hnorm : ‖ψ‖ = 1) :
    ∑' m : ℕ+, ‖dirichletProd ψ ψ m‖ ^ 2 < 2 := by
  rw [symProdSqNorm_coprime_eq_two_sub hS hsupp hnorm]
  have hex : ∃ n : ℕ+, ψ n ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ψ = 0 := by ext n; exact hall n
    simp [h0] at hnorm
  obtain ⟨n, hn⟩ := hex
  have hpos : 0 < ‖ψ n‖ ^ 4 := pow_pos (norm_pos_iff.mpr hn) 4
  have hle : ‖ψ n‖ ^ 4 ≤ ∑' k : ℕ+, ‖ψ k‖ ^ 4 :=
    (summable_norm_pow_four_fock ψ).le_tsum n fun _ _ ↦ by positivity
  linarith

/-- For an infinite pairwise coprime set $S$, $F(\psi)$ approaches $2$ arbitrarily closely on unit
states supported on $S$. -/
theorem exists_symProdSqNorm_coprime_gt_of_infinite {S : Set ℕ+} (hS : IsPairwiseCoprime S)
    (hinf : S.Infinite) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : FockSpace, (∀ k, k ∉ S → ψ k = 0) ∧ ‖ψ‖ = 1 ∧
      2 - ε < ∑' m : ℕ+, ‖dirichletProd ψ ψ m‖ ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hNpos : 0 < N := by
    by_contra h0
    have hNz : N = 0 := by omega
    rw [hNz, Nat.cast_zero] at hN
    linarith [one_div_pos.mpr hε]
  obtain ⟨T, hTS, hTcard⟩ := hinf.exists_subset_card_eq N
  let c : ℂ := ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)
  let ψ : FockSpace := ∑ n ∈ T, c • ket n
  have hψ_apply : ∀ k : ℕ+, ψ k = if k ∈ T then c else 0 := fun k ↦ by
    have hev : ψ k = ∑ n ∈ T, (c • ket n) k := by
      change lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 k (∑ n ∈ T, c • ket n) = _
      rw [map_sum]; rfl
    rw [hev]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
    by_cases hk : k ∈ T
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [Ne.symm hbk]
      · intro habs; exact absurd hk habs
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hne : k ≠ b := fun h ↦ hk (h ▸ hb)
      simp [hne]
  have hsuppT : ∀ k, k ∉ T → ψ k = 0 := fun k hk ↦ by rw [hψ_apply]; simp [hk]
  have hsuppS : ∀ k, k ∉ S → ψ k = 0 := fun k hk ↦ hsuppT k fun hkT ↦ hk (hTS hkT)
  have hc_norm_sq : ‖c‖ ^ 2 = 1 / (N : ℝ) := by
    have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ 1 / Real.sqrt (N : ℝ)), one_div_pow, Real.sq_sqrt hNreal.le]
  have hnorm_sq : ‖ψ‖ ^ 2 = 1 := by
    rw [norm_sq_fock_eq_tsum, tsum_eq_sum (s := T) (fun k hk ↦ by simp [hsuppT k hk])]
    have hpt : ∀ n ∈ T, ‖ψ n‖ ^ 2 = 1 / (N : ℝ) := fun n hn ↦ by
      rw [hψ_apply n]; simp [hn, hc_norm_sq]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, hTcard]
    have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNpos).ne'
    field_simp
  have hnorm : ‖ψ‖ = 1 := by nlinarith [norm_nonneg ψ]
  have hTS_cop : IsPairwiseCoprime (T : Set ℕ+) := hS.mono hTS
  have hF_eq : ∑' m : ℕ+, ‖dirichletProd ψ ψ m‖ ^ 2 = 2 - 1 / (T.card : ℝ) :=
    (symProdSqNorm_coprime_finset_eq_max_iff hTS_cop hsuppT hnorm).mpr fun n hn ↦ by
      rw [hψ_apply n]; simp [hn, hc_norm_sq, hTcard]
  have hinv_lt : 1 / (N : ℝ) < ε := by
    have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    rw [div_lt_iff₀ hNreal]
    have h1 := (div_lt_iff₀ hε).mp hN
    linarith
  refine ⟨ψ, hsuppS, hnorm, ?_⟩
  rw [hF_eq, hTcard]; linarith

end Papers.arxiv_2609_21438
