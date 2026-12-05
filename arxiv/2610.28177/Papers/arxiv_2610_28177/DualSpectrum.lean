module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan-Hong Bao, Yi-Zheng Fan, Lili Liao,
   "Fourier Decomposition and E-Eigenvalues of Hypergraph Polynomials over Finite Abelian
   Groups", arXiv:2610.28177v1, https://arxiv.org/abs/2610.28177v1. Original paper copyright (c)
   2026 Yan-Hong Bao, Yi-Zheng Fan, and Lili Liao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2610_28177.Defs

import Papers.arxiv_2610_28177.AbelianFourier
import Papers.arxiv_2610_28177.Preliminaries

/-!
# E-Spectrum and Z-Spectrum of the Fourier-Dual Hypergraph $\widetilde{K}$

This module computes the complete complex E-spectrum and real Z-spectrum of the adjacency tensor of
the Fourier-dual $k$-partite $k$-uniform hypergraph `Hypergraph.kCayFourier G S k` ($3 \le k$) from
Section 4 of Bao–Fan–Liao, *Fourier Decomposition and E-Eigenvalues of Hypergraph Polynomials over
Finite Abelian Groups* (`arXiv:2610.28177v1`).

## Main declarations

- `Hypergraph.eval_pderiv_poly_kCayFourier`, `Hypergraph.isEEigenpair_adjTensor_kCayFourier_iff`,
  `Hypergraph.isZEigenpair_adjTensor_kCayFourier_iff`:
  explicit partial-derivative gradient formula and E- and Z-eigenpair equations for
  `kCayFourier G S k`.
- `Hypergraph.zero_mem_specZ_adjTensor_kCayFourier`,
  `Hypergraph.zero_mem_specE_adjTensor_kCayFourier`:
  membership of `0` in the Z-spectrum and complex E-spectrum for `3 ≤ k`.
- `Hypergraph.specE_adjTensor_kCayFourier`, `Hypergraph.specE_adjTensor_kCayFourier_inv_pow`:
  complete complex E-spectrum of `((kCayFourier G S k).adjTensor k).toComplex` for `3 ≤ k` in terms
  of `(k - 2)`-th root-of-unity sums `AddChar.rootOfUnitySums`.
- `Hypergraph.specZ_adjTensor_kCayFourier`, `Hypergraph.rpow_three_mul_eq_inv_sqrt`,
  `Hypergraph.specZ_adjTensor_kCayFourier_three`:
  complete real Z-spectrum of `(kCayFourier G S k).adjTensor k` for `3 ≤ k` and its `k = 3` inverse
  square-root form.
- `Hypergraph.specE_eq_specZ_adjTensor_kCayFourier_three`,
  `Hypergraph.specE_adjTensor_kCayFourier_three`:
  coincidence of the complex E-spectrum and real Z-spectrum of `kCayFourier G S 3` and explicit
  `k = 3` spectrum formula.

## Source correspondence

- `arXiv:2610.28177v1` (Section 4):
  - Equations (4.4)–(4.6): `Hypergraph.eval_pderiv_poly_kCayFourier`,
    `Hypergraph.isEEigenpair_adjTensor_kCayFourier_iff`,
    `Hypergraph.isZEigenpair_adjTensor_kCayFourier_iff`.
  - Theorem 4.2 (Equation (4.3)) for $\mathcal{A}_{\widetilde{K}}$:
    `Hypergraph.zero_mem_specE_adjTensor_kCayFourier`,
    `Hypergraph.specE_adjTensor_kCayFourier`, `Hypergraph.specE_adjTensor_kCayFourier_inv_pow`.
  - Corollary 4.3 (Equation (4.7)) for $\mathcal{A}_{\widetilde{K}}$:
    `Hypergraph.zero_mem_specZ_adjTensor_kCayFourier`, `Hypergraph.specZ_adjTensor_kCayFourier`.
  - Corollary 4.4(2) for $\mathcal{A}_{\widetilde{K}}$:
    `Hypergraph.specZ_adjTensor_kCayFourier_three`,
    `Hypergraph.specE_eq_specZ_adjTensor_kCayFourier_three`,
    `Hypergraph.specE_adjTensor_kCayFourier_three`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2610_28177

namespace Hypergraph

/-! ### Section 1: Gradient and Eigenpair Equations for `kCayFourier G S k` -/

section GradientAndEigenpairs

private lemma pderiv_prod_eq_zero_of_ne {G : Type*} [AddCommGroup G] {k : ℕ}
    (i : Fin k) (χ ψ : AddChar G ℂ) (s : Finset (Fin k))
    (hs : ∀ l ∈ s, (i, χ) ≠ (l, ψ)) :
    MvPolynomial.pderiv (i, χ) (∏ l ∈ s, MvPolynomial.X (R := ℂ) (l, ψ)) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_of_ne (hs a (Finset.mem_insert_self a s)).symm,
      ih fun l hl ↦ hs l (Finset.mem_insert_of_mem hl)]
    simp

private lemma pderiv_prod_kCayFourier {G : Type*} [AddCommGroup G] {k : ℕ}
    (i : Fin k) (χ ψ : AddChar G ℂ) [DecidableEq (AddChar G ℂ)] :
    MvPolynomial.pderiv (i, χ) (∏ l : Fin k, MvPolynomial.X (R := ℂ) (l, ψ)) =
      if ψ = χ then ∏ l ∈ Finset.univ.erase i, MvPolynomial.X (R := ℂ) (l, χ) else 0 := by
  by_cases h : ψ = χ
  · subst h
    simp only [↓reduceIte]
    rw [← Finset.mul_prod_erase Finset.univ
        (fun l : Fin k ↦ MvPolynomial.X (R := ℂ) (l, ψ)) (Finset.mem_univ i),
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul,
      pderiv_prod_eq_zero_of_ne i ψ ψ (Finset.univ.erase i) fun l hl hEq ↦
        (Finset.mem_erase.mp hl).1 (congrArg Prod.fst hEq).symm,
      mul_zero, add_zero]
  · simp only [h, ↓reduceIte]
    exact pderiv_prod_eq_zero_of_ne i χ ψ Finset.univ fun _ _ hEq ↦
      h (congrArg Prod.snd hEq).symm

/-- Partial-derivative evaluation for the hypergraph polynomial of `kCayFourier G S k` (`1 ≤ k`):
$\partial_{y_{i,\chi}} f_{\widetilde{K}}(\bm{y}) = \prod_{\ell \ne i} y_{\ell,\chi}$ if
$\chi \in S^\perp$, and $0$ otherwise. -/
theorem eval_pderiv_poly_kCayFourier {G : Type*} [AddCommGroup G] [Finite G] (S : AddSubgroup G)
    {k : ℕ} (hk : 1 ≤ k) (y : Fin k × AddChar G ℂ → ℂ) (i : Fin k) (χ : AddChar G ℂ)
    [Decidable (χ ∈ S.orthogonalAnnihilator)] :
    MvPolynomial.eval y (MvPolynomial.pderiv (i, χ) (poly ℂ (kCayFourier G S k))) =
      if χ ∈ S.orthogonalAnnihilator then ∏ l ∈ Finset.univ.erase i, y (l, χ) else 0 := by
  classical
  rw [poly_kCayFourier G S hk ℂ, map_sum]
  have hsum :
      (∑ ψ ∈ (by classical exact Finset.univ.filter (· ∈ S.orthogonalAnnihilator)),
          MvPolynomial.pderiv (i, χ) (∏ l : Fin k, MvPolynomial.X (R := ℂ) (l, ψ))) =
        if χ ∈ S.orthogonalAnnihilator then
          ∏ l ∈ Finset.univ.erase i, MvPolynomial.X (R := ℂ) (l, χ)
        else 0 := by
    simp_rw [pderiv_prod_kCayFourier]
    rw [Finset.sum_ite_eq']
    by_cases hχ : χ ∈ S.orthogonalAnnihilator
    · have hmem :
          χ ∈ (by classical exact Finset.univ.filter (· ∈ S.orthogonalAnnihilator)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩
      simp only [hmem, hχ, ↓reduceIte]
    · have hnmem :
          χ ∉ (by classical exact Finset.univ.filter (· ∈ S.orthogonalAnnihilator)) :=
        fun h ↦ hχ (Finset.mem_filter.mp h).2
      simp only [hnmem, hχ, ↓reduceIte]
  rw [hsum]
  by_cases hχ : χ ∈ S.orthogonalAnnihilator <;> simp [hχ]

/-- Explicit E-eigenpair equations for `((kCayFourier G S k).adjTensor k).toComplex` (`1 ≤ k`). -/
theorem isEEigenpair_adjTensor_kCayFourier_iff {G : Type*} [AddCommGroup G] [Finite G]
    (S : AddSubgroup G) {k : ℕ} (hk : 1 ≤ k) [DecidablePred (· ∈ S.orthogonalAnnihilator)]
    (lam : ℂ) (y : Fin k × AddChar G ℂ → ℂ) :
    Hypermatrix.IsEEigenpair ((kCayFourier G S k).adjTensor k).toComplex lam y ↔
      y ≠ 0 ∧
        (∀ (i : Fin k) (χ : AddChar G ℂ),
          (if χ ∈ S.orthogonalAnnihilator then ∏ l ∈ Finset.univ.erase i, y (l, χ) else 0) =
            lam * y (i, χ)) ∧
        ∑ p : Fin k × AddChar G ℂ, y p ^ 2 = 1 := by
  rw [isEEigenpair_adjTensor_iff_pderiv hk (kCayFourier_isUniform G S k) lam y]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [Prod.forall]
  refine forall₂_congr fun i χ ↦ ?_
  rw [eval_pderiv_poly_kCayFourier S hk y i χ]

/-- Explicit Z-eigenpair equations for `(kCayFourier G S k).adjTensor k` (`1 ≤ k`). -/
theorem isZEigenpair_adjTensor_kCayFourier_iff {G : Type*} [AddCommGroup G] [Finite G]
    (S : AddSubgroup G) {k : ℕ} (hk : 1 ≤ k) [DecidablePred (· ∈ S.orthogonalAnnihilator)]
    (lam : ℝ) (y : Fin k × AddChar G ℂ → ℝ) :
    Hypermatrix.IsZEigenpair ((kCayFourier G S k).adjTensor k) lam y ↔
      y ≠ 0 ∧
        (∀ (i : Fin k) (χ : AddChar G ℂ),
          (if χ ∈ S.orthogonalAnnihilator then ∏ l ∈ Finset.univ.erase i, y (l, χ) else 0) =
            lam * y (i, χ)) ∧
        ∑ p : Fin k × AddChar G ℂ, y p ^ 2 = 1 := by
  rw [Hypermatrix.isZEigenpair_iff_toComplex, isEEigenpair_adjTensor_kCayFourier_iff S hk]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · intro hne h0
      exact hne (funext fun p ↦ by simp [congrFun h0 p])
    · intro hne h0
      exact hne (funext fun p ↦ Complex.ofReal_injective (by simpa using congrFun h0 p))
  · refine forall₂_congr fun i χ ↦ ?_
    have hcast :
        (if χ ∈ S.orthogonalAnnihilator then ∏ l ∈ Finset.univ.erase i, (y (l, χ) : ℂ) else 0) =
          (((if χ ∈ S.orthogonalAnnihilator then ∏ l ∈ Finset.univ.erase i, y (l, χ)
            else 0 : ℝ) : ℂ)) := by
      by_cases hχ : χ ∈ S.orthogonalAnnihilator <;> simp [hχ]
    rw [hcast, ← Complex.ofReal_mul]
    exact Complex.ofReal_inj
  · have hsum : (∑ p : Fin k × AddChar G ℂ, (y p : ℂ) ^ 2) =
        ((∑ p : Fin k × AddChar G ℂ, y p ^ 2 : ℝ) : ℂ) := by
      simp
    rw [hsum, ← Complex.ofReal_one]
    exact Complex.ofReal_inj

end GradientAndEigenpairs

/-! ### Section 2: Algebraic Eigenpair Analysis and Zero Eigenvalue -/

section AlgebraicStructure

private lemma mem_specE_of_mem_specZ {r : ℕ} {V : Type*} [Fintype V]
    {A : Hypermatrix r V ℝ} {lam : ℝ} (h : lam ∈ Hypermatrix.specZ A) :
    (lam : ℂ) ∈ Hypermatrix.specE A.toComplex := by
  obtain ⟨x, hx⟩ := Hypermatrix.mem_specZ_iff.mp h
  exact Hypermatrix.mem_specE_iff.mpr ⟨fun v ↦ (x v : ℂ),
    Hypermatrix.isZEigenpair_iff_toComplex.mp hx⟩

private lemma nonzero_eigenpair_kCayFourier_structure {G : Type*} [AddCommGroup G] [Finite G]
    (S : AddSubgroup G) {k : ℕ} (hk : 3 ≤ k) {K : Type*} [Field K]
    [DecidablePred (· ∈ S.orthogonalAnnihilator)]
    {lam : K} (hlam : lam ≠ 0) {y : Fin k × AddChar G ℂ → K} (hy_ne : y ≠ 0)
    (hy_eq : ∀ (i : Fin k) (χ : AddChar G ℂ),
      (if χ ∈ S.orthogonalAnnihilator then ∏ l ∈ Finset.univ.erase i, y (l, χ) else 0) =
        lam * y (i, χ))
    (hy_norm : ∑ p : Fin k × AddChar G ℂ, y p ^ 2 = 1) :
    ∃ B : Finset (AddChar G ℂ),
      (∀ χ ∈ B, χ ∈ S.orthogonalAnnihilator) ∧
      1 ≤ B.card ∧ B.card ≤ S.index ∧
      (∀ χ ∈ B, y (⟨0, by omega⟩, χ) ≠ 0 ∧
        (∀ i : Fin k, y (i, χ) ^ 2 = y (⟨0, by omega⟩, χ) ^ 2) ∧
        lam ^ 2 = (y (⟨0, by omega⟩, χ) ^ 2) ^ (k - 2)) ∧
      ∑ χ ∈ B, (k : K) * y (⟨0, by omega⟩, χ) ^ 2 = 1 := by
  classical
  have hnot_mem : ∀ (i : Fin k) (χ : AddChar G ℂ),
      χ ∉ S.orthogonalAnnihilator → y (i, χ) = 0 := by
    intro i χ hχ
    have heq := hy_eq i χ
    simp only [hχ, ↓reduceIte] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left hlam
  have hblock_nz : ∀ χ ∈ S.orthogonalAnnihilator,
      (∃ i : Fin k, y (i, χ) ≠ 0) → ∀ j : Fin k, y (j, χ) ≠ 0 := by
    intro χ hχ ⟨i, hi⟩ j hj
    have hij : j ≠ i := fun h ↦ hi (h ▸ hj)
    have heq := hy_eq i χ
    simp only [hχ, ↓reduceIte] at heq
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩) hj] at heq
    exact mul_ne_zero hlam hi heq.symm
  let i₀ : Fin k := ⟨0, by omega⟩
  let B : Finset (AddChar G ℂ) :=
    Finset.univ.filter fun χ : AddChar G ℂ ↦ χ ∈ S.orthogonalAnnihilator ∧ y (i₀, χ) ≠ 0
  have hB_ann : ∀ χ ∈ B, χ ∈ S.orthogonalAnnihilator :=
    fun χ hχ ↦ (Finset.mem_filter.mp hχ).2.1
  have hB_sub : B ⊆ Finset.univ.filter (· ∈ S.orthogonalAnnihilator) := fun χ hχ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hB_ann χ hχ⟩
  have hB_le : B.card ≤ S.index := by
    calc
      B.card ≤ (Finset.univ.filter (· ∈ S.orthogonalAnnihilator)).card :=
        Finset.card_le_card hB_sub
      _ = S.index := AddSubgroup.card_filter_orthogonalAnnihilator_eq_index S
  have hB_pos : 1 ≤ B.card := by
    refine Finset.card_pos.mpr ?_
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    apply hy_ne
    funext ⟨i, χ⟩
    by_cases hχ : χ ∈ S.orthogonalAnnihilator
    · by_contra hyi
      have h0 : y (i₀, χ) ≠ 0 := hblock_nz χ hχ ⟨i, hyi⟩ i₀
      have hmem : χ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχ, h0⟩
      rw [hEmpty] at hmem
      exact Finset.notMem_empty χ hmem
    · exact hnot_mem i χ hχ
  have hB_prop : ∀ χ ∈ B, y (i₀, χ) ≠ 0 ∧
      (∀ i : Fin k, y (i, χ) ^ 2 = y (i₀, χ) ^ 2) ∧
      lam ^ 2 = (y (i₀, χ) ^ 2) ^ (k - 2) := by
    intro χ hχ
    have hχS : χ ∈ S.orthogonalAnnihilator := hB_ann χ hχ
    have hy0 : y (i₀, χ) ≠ 0 := (Finset.mem_filter.mp hχ).2.2
    let P : K := ∏ j : Fin k, y (j, χ)
    have hP_eq : ∀ i : Fin k, lam * y (i, χ) ^ 2 = P := fun i ↦ by
      have heq := hy_eq i χ
      simp only [hχS, ↓reduceIte] at heq
      calc
        lam * y (i, χ) ^ 2 = y (i, χ) * (lam * y (i, χ)) := by ring
        _ = y (i, χ) * ∏ l ∈ Finset.univ.erase i, y (l, χ) := by rw [heq]
        _ = P := Finset.mul_prod_erase Finset.univ (fun l : Fin k ↦ y (l, χ)) (Finset.mem_univ i)
    have hsq_eq : ∀ i : Fin k, y (i, χ) ^ 2 = y (i₀, χ) ^ 2 := fun i ↦
      mul_left_cancel₀ hlam ((hP_eq i).trans (hP_eq i₀).symm)
    have hP_sq : P ^ 2 = (y (i₀, χ) ^ 2) ^ k := by
      calc
        P ^ 2 = ∏ i : Fin k, y (i, χ) ^ 2 := (Finset.prod_pow Finset.univ 2 (fun i ↦ y (i, χ))).symm
        _ = ∏ _i : Fin k, y (i₀, χ) ^ 2 := Finset.prod_congr rfl fun i _ ↦ hsq_eq i
        _ = (y (i₀, χ) ^ 2) ^ k := by simp
    have hlam_sq : lam ^ 2 = (y (i₀, χ) ^ 2) ^ (k - 2) := by
      have ha_ne : (y (i₀, χ) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hy0)
      have hmul : lam ^ 2 * (y (i₀, χ) ^ 2) ^ 2 =
          (y (i₀, χ) ^ 2) ^ (k - 2) * (y (i₀, χ) ^ 2) ^ 2 := by
        calc
          lam ^ 2 * (y (i₀, χ) ^ 2) ^ 2 = (lam * y (i₀, χ) ^ 2) ^ 2 := by ring
          _ = P ^ 2 := by rw [hP_eq i₀]
          _ = (y (i₀, χ) ^ 2) ^ k := hP_sq
          _ = (y (i₀, χ) ^ 2) ^ ((k - 2) + 2) := by rw [show (k - 2) + 2 = k by omega]
          _ = (y (i₀, χ) ^ 2) ^ (k - 2) * (y (i₀, χ) ^ 2) ^ 2 := pow_add _ _ _
      exact mul_right_cancel₀ ha_ne hmul
    exact ⟨hy0, hsq_eq, hlam_sq⟩
  have hnorm_sum : ∑ χ ∈ B, (k : K) * y (i₀, χ) ^ 2 = 1 := by
    have hnot_B : ∀ χ : AddChar G ℂ, χ ∉ B → ∀ i : Fin k, y (i, χ) = 0 := by
      intro χ hχB i
      by_cases hχS : χ ∈ S.orthogonalAnnihilator
      · by_contra hyi
        exact hχB (Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχS, hblock_nz χ hχS ⟨i, hyi⟩ i₀⟩)
      · exact hnot_mem i χ hχS
    rw [Fintype.sum_prod_type, Finset.sum_comm] at hy_norm
    have hsub : ∑ χ ∈ B, ∑ i : Fin k, y (i, χ) ^ 2 =
        ∑ χ : AddChar G ℂ, ∑ i : Fin k, y (i, χ) ^ 2 := by
      refine Finset.sum_subset (Finset.subset_univ B) fun χ _ hχB ↦ ?_
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [hnot_B χ hχB i]
    calc
      ∑ χ ∈ B, (k : K) * y (i₀, χ) ^ 2
          = ∑ χ ∈ B, ∑ _i : Fin k, y (i₀, χ) ^ 2 := by simp
      _ = ∑ χ ∈ B, ∑ i : Fin k, y (i, χ) ^ 2 :=
          Finset.sum_congr rfl fun χ hχ ↦
            Finset.sum_congr rfl fun i _ ↦ ((hB_prop χ hχ).2.1 i).symm
      _ = ∑ χ : AddChar G ℂ, ∑ i : Fin k, y (i, χ) ^ 2 := hsub
      _ = 1 := hy_norm
  exact ⟨B, hB_ann, hB_pos, hB_le, hB_prop, hnorm_sum⟩

private lemma exists_eigenpair_kCayFourier_of_data {G : Type*} [AddCommGroup G] [Finite G]
    (S : AddSubgroup G) {k : ℕ} (hk : 3 ≤ k) {K : Type*} [Field K]
    [DecidablePred (· ∈ S.orthogonalAnnihilator)]
    {lam : K} {B : Finset (AddChar G ℂ)} (hB_sub : ∀ χ ∈ B, χ ∈ S.orthogonalAnnihilator)
    (t δ : AddChar G ℂ → K) (hδ : ∀ χ ∈ B, δ χ ^ 2 = 1)
    (hlam : ∀ χ ∈ B, δ χ * t χ ^ (k - 2) = lam) (hnorm : ∑ χ ∈ B, (k : K) * t χ ^ 2 = 1) :
    ∃ y : Fin k × AddChar G ℂ → K,
      y ≠ 0 ∧
      (∀ (i : Fin k) (χ : AddChar G ℂ),
        (if χ ∈ S.orthogonalAnnihilator then ∏ l ∈ Finset.univ.erase i, y (l, χ) else 0) =
          lam * y (i, χ)) ∧
      ∑ p : Fin k × AddChar G ℂ, y p ^ 2 = 1 := by
  classical
  let i₀ : Fin k := ⟨0, by omega⟩
  let ε : AddChar G ℂ → Fin k → K := fun χ i ↦ if i = i₀ then δ χ else 1
  let y : Fin k × AddChar G ℂ → K := fun p ↦ if p.2 ∈ B then ε p.2 p.1 * t p.2 else 0
  have hε_sq : ∀ χ ∈ B, ∀ i : Fin k, ε χ i ^ 2 = 1 := fun χ hχ i ↦ by
    by_cases hi : i = i₀ <;> simp [ε, hi, hδ χ hχ]
  have hy_norm : ∑ p : Fin k × AddChar G ℂ, y p ^ 2 = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hsplit : ∑ χ : AddChar G ℂ, ∑ i : Fin k, y (i, χ) ^ 2 =
        ∑ χ ∈ B, ∑ i : Fin k, y (i, χ) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ B) fun χ _ hχB ↦ ?_
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [y, hχB]
    rw [hsplit, ← hnorm]
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    have hterm : ∑ i : Fin k, y (i, χ) ^ 2 = ∑ _i : Fin k, t χ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hsq : ε χ i ^ 2 = 1 := hε_sq χ hχ i
        calc
          y (i, χ) ^ 2 = (ε χ i * t χ) ^ 2 := by simp [y, hχ]
          _ = ε χ i ^ 2 * t χ ^ 2 := by ring
          _ = t χ ^ 2 := by rw [hsq, one_mul]
    rw [hterm]
    simp
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    have hsum0 : ∑ p : Fin k × AddChar G ℂ, y p ^ 2 = 0 := by simp [h0]
    exact zero_ne_one (hsum0.symm.trans hy_norm)
  have hy_eq : ∀ (i : Fin k) (χ : AddChar G ℂ),
      (if χ ∈ S.orthogonalAnnihilator then ∏ l ∈ Finset.univ.erase i, y (l, χ) else 0) =
        lam * y (i, χ) := by
    intro i χ
    by_cases hχB : χ ∈ B
    · simp only [hB_sub χ hχB, ↓reduceIte]
      have hprod_all : ∏ l : Fin k, ε χ l = δ χ := by
        rw [← Finset.mul_prod_erase Finset.univ (fun l : Fin k ↦ ε χ l) (Finset.mem_univ i₀)]
        have hrest : ∏ l ∈ Finset.univ.erase i₀, ε χ l = 1 :=
          Finset.prod_eq_one fun l hl ↦ by simp [ε, (Finset.mem_erase.mp hl).1]
        simp [ε, hrest]
      have hprod_erase : ∏ l ∈ Finset.univ.erase i, ε χ l = δ χ * ε χ i := by
        have hsq : ε χ i * ε χ i = 1 := by simpa [sq] using hε_sq χ hχB i
        calc
          ∏ l ∈ Finset.univ.erase i, ε χ l
              = (∏ l ∈ Finset.univ.erase i, ε χ l) * (ε χ i * ε χ i) := by rw [hsq, mul_one]
          _ = ((∏ l ∈ Finset.univ.erase i, ε χ l) * ε χ i) * ε χ i := by ring
          _ = (∏ l : Fin k, ε χ l) * ε χ i := by
              rw [Finset.prod_erase_mul Finset.univ (fun l : Fin k ↦ ε χ l) (Finset.mem_univ i)]
          _ = δ χ * ε χ i := by rw [hprod_all]
      have hcard_erase : (Finset.univ.erase i).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      calc
        ∏ l ∈ Finset.univ.erase i, y (l, χ)
            = ∏ l ∈ Finset.univ.erase i, (ε χ l * t χ) :=
          Finset.prod_congr rfl fun l _ ↦ by simp [y, hχB]
        _ = (∏ l ∈ Finset.univ.erase i, ε χ l) * ∏ _l ∈ Finset.univ.erase i, t χ :=
          Finset.prod_mul_distrib
        _ = (δ χ * ε χ i) * t χ ^ (k - 1) := by
          rw [hprod_erase, Finset.prod_const, hcard_erase]
        _ = (δ χ * ε χ i) * (t χ ^ (k - 2) * t χ) := by
          rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
        _ = (δ χ * t χ ^ (k - 2)) * (ε χ i * t χ) := by ring
        _ = lam * y (i, χ) := by simp [y, hχB, hlam χ hχB]
    · have hy0 : y (i, χ) = 0 := by simp [y, hχB]
      rw [hy0, mul_zero]
      by_cases hχS : χ ∈ S.orthogonalAnnihilator
      · simp only [hχS, ↓reduceIte]
        have hne_erase : (Finset.univ.erase i).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨l, hl⟩ := hne_erase
        exact Finset.prod_eq_zero hl (by simp [y, hχB])
      · simp only [hχS, ↓reduceIte]
  exact ⟨y, hy_ne, hy_eq, hy_norm⟩

/-- For `3 ≤ k`, `0` belongs to the Z-spectrum of `(kCayFourier G S k).adjTensor k`. -/
theorem zero_mem_specZ_adjTensor_kCayFourier {G : Type*} [AddCommGroup G] [Finite G]
    (S : AddSubgroup G) {k : ℕ} (hk : 3 ≤ k) :
    (0 : ℝ) ∈ Hypermatrix.specZ ((kCayFourier G S k).adjTensor k) := by
  classical
  rw [Hypermatrix.mem_specZ_iff]
  let i₀ : Fin k := ⟨0, by omega⟩
  let y : Fin k × AddChar G ℂ → ℝ := Pi.single (i₀, (0 : AddChar G ℂ)) 1
  refine ⟨y, (isZEigenpair_adjTensor_kCayFourier_iff S (by omega) 0 y).mpr ⟨?_, ?_, ?_⟩⟩
  · intro h0
    have hval := congrFun h0 (i₀, (0 : AddChar G ℂ))
    simp [y] at hval
  · intro i χ
    rw [zero_mul]
    by_cases hχ : χ ∈ S.orthogonalAnnihilator
    · simp only [hχ, ↓reduceIte]
      have hcard : 0 < ((Finset.univ.erase i).erase i₀).card := by
        have hle : (Finset.univ.erase i).card - 1 ≤ ((Finset.univ.erase i).erase i₀).card :=
          Finset.pred_card_le_card_erase
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
        omega
      obtain ⟨l, hl⟩ := Finset.card_pos.mp hcard
      have hl_ne : l ≠ i₀ := (Finset.mem_erase.mp hl).1
      have hl_er : l ∈ Finset.univ.erase i := (Finset.mem_erase.mp hl).2
      refine Finset.prod_eq_zero hl_er ?_
      simp [y, hl_ne]
    · simp only [hχ, ↓reduceIte]
  · rw [Finset.sum_eq_single (i₀, (0 : AddChar G ℂ))]
    · simp [y]
    · intro p _ hp
      simp [y, hp]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim

/-- For `3 ≤ k`, `0` belongs to the complex E-spectrum of
`((kCayFourier G S k).adjTensor k).toComplex`. -/
theorem zero_mem_specE_adjTensor_kCayFourier {G : Type*} [AddCommGroup G] [Finite G]
    (S : AddSubgroup G) {k : ℕ} (hk : 3 ≤ k) :
    (0 : ℂ) ∈ Hypermatrix.specE ((kCayFourier G S k).adjTensor k).toComplex := by
  simpa using mem_specE_of_mem_specZ (zero_mem_specZ_adjTensor_kCayFourier S hk)

end AlgebraicStructure

/-! ### Section 3: Complete Complex E-Spectrum of `kCayFourier G S k` (`3 ≤ k`) -/

section ComplexESpectrum

private lemma exists_pow_eq_of_ne_zero_complex {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    ∃ w : ℂ, w ≠ 0 ∧ w ^ n = z := by
  refine ⟨Complex.exp (Complex.log z / (n : ℂ)), Complex.exp_ne_zero _, ?_⟩
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hn_ne, Complex.exp_log hz]

private lemma inv_pow_eq_zpow_neg_sub {k : ℕ} (hk : 3 ≤ k) (z : ℂ) :
    (z ^ (k - 2))⁻¹ = z ^ (-(k - 2 : ℤ)) := by
  have hexp : (-(k - 2 : ℤ)) = -((k - 2 : ℕ) : ℤ) := by
    rw [Int.ofNat_sub (by omega)]
    rfl
  rw [hexp, zpow_neg, zpow_natCast]

/-- Complete complex E-spectrum of `((kCayFourier G S k).adjTensor k).toComplex` for `3 ≤ k`:
$\mathrm{Spec}_E(\mathcal{A}_{\widetilde{K}}) = \{0\} \cup \bigcup_{s=1}^{[G:S]}
\{\lambda \in \mathbb{C} : \lambda^2 = (k\zeta)^{-(k-2)},\ \zeta \in \Sigma_s(k-2)\}$. -/
theorem specE_adjTensor_kCayFourier {G : Type*} [AddCommGroup G] [Finite G]
    (S : AddSubgroup G) {k : ℕ} (hk : 3 ≤ k) :
    Hypermatrix.specE ((kCayFourier G S k).adjTensor k).toComplex =
      {0} ∪ ⋃ s ∈ Finset.Icc 1 S.index,
        {lam : ℂ | ∃ ζ ∈ AddChar.rootOfUnitySums (k - 2) s,
          lam ^ 2 = ((k : ℂ) * ζ) ^ (-(k - 2 : ℤ))} := by
  classical
  ext lam
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    Finset.mem_Icc, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro hlam
    by_cases h0 : lam = 0
    · exact Or.inl h0
    · right
      obtain ⟨y, hy⟩ := Hypermatrix.mem_specE_iff.mp hlam
      obtain ⟨hy_ne, hy_eq, hy_norm⟩ :=
        (isEEigenpair_adjTensor_kCayFourier_iff S (by omega) lam y).mp hy
      obtain ⟨B, _, hB_pos, hB_le, hB_prop, hnorm_sum⟩ :=
        nonzero_eigenpair_kCayFourier_structure S hk h0 hy_ne hy_eq hy_norm
      obtain ⟨ρ, hρ_ne, hρ_pow⟩ :=
        exists_pow_eq_of_ne_zero_complex (by omega : 1 ≤ k - 2) (pow_ne_zero 2 h0)
      let i₀ : Fin k := ⟨0, by omega⟩
      let ω₀ : AddChar G ℂ → ℂ := fun χ ↦ y (i₀, χ) ^ 2 / ρ
      let ζ : ℂ := ∑ χ ∈ B, ω₀ χ
      have hζ_mul : (k : ℂ) * ρ * ζ = 1 := by
        calc
          (k : ℂ) * ρ * ζ = ∑ χ ∈ B, (k : ℂ) * (ρ * ω₀ χ) := by
            simp only [ζ, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = ∑ χ ∈ B, (k : ℂ) * y (i₀, χ) ^ 2 := by
            refine Finset.sum_congr rfl fun χ _ ↦ ?_
            simp only [ω₀, mul_div_cancel₀ _ hρ_ne]
          _ = 1 := hnorm_sum
      have hζ_ne : ζ ≠ 0 := fun h0ζ ↦ by
        rw [h0ζ, mul_zero] at hζ_mul
        exact zero_ne_one hζ_mul
      have hρ_eq : ρ = ((k : ℂ) * ζ)⁻¹ := by
        have hmul : ((k : ℂ) * ζ) * ρ = 1 := by
          calc
            ((k : ℂ) * ζ) * ρ = (k : ℂ) * ρ * ζ := by ring
            _ = 1 := hζ_mul
        exact eq_inv_of_mul_eq_one_right hmul
      let e : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (by simp)).symm
      let ω : Fin B.card → ℂ := fun j ↦ ω₀ (e j).1
      have hω_pow : ∀ j : Fin B.card, ω j ^ (k - 2) = 1 := fun j ↦ by
        dsimp only [ω, ω₀]
        rw [div_pow, ← (hB_prop (e j).1 (e j).2).2.2, hρ_pow, div_self (pow_ne_zero 2 h0)]
      have hζ_sum : ζ = ∑ j : Fin B.card, ω j := by
        dsimp only [ζ, ω]
        rw [← Finset.sum_coe_sort B (fun χ ↦ ω₀ χ)]
        exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
      have hζ_mem : ζ ∈ AddChar.rootOfUnitySums (k - 2) B.card :=
        AddChar.mem_rootOfUnitySums_iff.mpr ⟨ω, hω_pow, hζ_sum, hζ_ne⟩
      refine ⟨B.card, ⟨hB_pos, hB_le⟩, ζ, hζ_mem, ?_⟩
      rw [← hρ_pow, hρ_eq, inv_pow, inv_pow_eq_zpow_neg_sub hk]
  · rintro (rfl | ⟨s, ⟨hs1, hs_le⟩, ζ, hζ, hlam_sq⟩)
    · exact zero_mem_specE_adjTensor_kCayFourier S hk
    · obtain ⟨ω, hω, rfl, hζ_ne⟩ := AddChar.mem_rootOfUnitySums_iff.mp hζ
      have hsub_ex :
          ∃ B : Finset (AddChar G ℂ),
            B ⊆ (by classical exact Finset.univ.filter (· ∈ S.orthogonalAnnihilator)) ∧
              B.card = s := by
        refine Finset.exists_subset_card_eq ?_
        rw [AddSubgroup.card_filter_orthogonalAnnihilator_eq_index S]
        exact hs_le
      obtain ⟨B, hB_sub, hB_card⟩ := hsub_ex
      have hB_ann : ∀ χ ∈ B, χ ∈ S.orthogonalAnnihilator :=
        fun χ hχ ↦ (Finset.mem_filter.mp (hB_sub hχ)).2
      let e : B ≃ Fin s := Fintype.equivFinOfCardEq (by simp [hB_card])
      let ζ₀ : ℂ := ∑ j : Fin s, ω j
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkζ_ne : (k : ℂ) * ζ₀ ≠ 0 := mul_ne_zero hk_ne hζ_ne
      let ρ : ℂ := ((k : ℂ) * ζ₀)⁻¹
      have hρ_ne : ρ ≠ 0 := inv_ne_zero hkζ_ne
      have hρ_pow : ρ ^ (k - 2) = lam ^ 2 := by
        rw [hlam_sq, ← inv_pow_eq_zpow_neg_sub hk, inv_pow]
      have ht_ex : ∀ j : Fin s, ∃ tj : ℂ, tj ≠ 0 ∧ tj ^ 2 = ρ * ω j := fun j ↦ by
        have hωj_ne : ω j ≠ 0 := fun h0 ↦ by
          have h1 : (0 : ℂ) ^ (k - 2) = 1 := by simpa [h0] using hω j
          rw [zero_pow (by omega)] at h1
          exact zero_ne_one h1
        exact exists_pow_eq_of_ne_zero_complex (by decide) (mul_ne_zero hρ_ne hωj_ne)
      choose t₀ ht₀_ne ht₀_sq using ht_ex
      let t : AddChar G ℂ → ℂ := fun χ ↦ if hχ : χ ∈ B then t₀ (e ⟨χ, hχ⟩) else 0
      let δ : AddChar G ℂ → ℂ := fun χ ↦ lam / t χ ^ (k - 2)
      have ht_sq : ∀ χ (hχ : χ ∈ B), t χ ^ 2 = ρ * ω (e ⟨χ, hχ⟩) := fun χ hχ ↦ by
        simp only [t, hχ, ↓reduceDIte]
        exact ht₀_sq (e ⟨χ, hχ⟩)
      have ht_pow_ne : ∀ χ ∈ B, t χ ^ (k - 2) ≠ 0 := fun χ hχ ↦ by
        simp only [t, hχ, ↓reduceDIte]
        exact pow_ne_zero (k - 2) (ht₀_ne (e ⟨χ, hχ⟩))
      have hδ_sq : ∀ χ ∈ B, δ χ ^ 2 = 1 := fun χ hχ ↦ by
        have htpow2 : (t χ ^ (k - 2)) ^ 2 = lam ^ 2 := by
          calc
            (t χ ^ (k - 2)) ^ 2 = (t χ ^ 2) ^ (k - 2) := by ring
            _ = (ρ * ω (e ⟨χ, hχ⟩)) ^ (k - 2) := by rw [ht_sq χ hχ]
            _ = ρ ^ (k - 2) * ω (e ⟨χ, hχ⟩) ^ (k - 2) := mul_pow _ _ _
            _ = lam ^ 2 * 1 := by rw [hρ_pow, hω (e ⟨χ, hχ⟩)]
            _ = lam ^ 2 := mul_one _
        dsimp only [δ]
        rw [div_pow, htpow2, div_self (hρ_pow ▸ pow_ne_zero (k - 2) hρ_ne)]
      have hδ_mul : ∀ χ ∈ B, δ χ * t χ ^ (k - 2) = lam := fun χ hχ ↦
        div_mul_cancel₀ lam (ht_pow_ne χ hχ)
      have hnorm : ∑ χ ∈ B, (k : ℂ) * t χ ^ 2 = 1 := by
        calc
          ∑ χ ∈ B, (k : ℂ) * t χ ^ 2
              = ∑ χ : B, (k : ℂ) * (ρ * ω (e χ)) := by
            rw [← Finset.sum_coe_sort B]
            refine Finset.sum_congr rfl fun χ _ ↦ ?_
            rw [ht_sq χ.1 χ.2]
          _ = (k : ℂ) * ρ * ∑ χ : B, ω (e χ) := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (k : ℂ) * ρ * ∑ j : Fin s, ω j := by
            rw [Fintype.sum_equiv e]
            intro _; rfl
          _ = ((k : ℂ) * ζ₀) * ρ := by ring
          _ = 1 := mul_inv_cancel₀ hkζ_ne
      obtain ⟨y, hy_ne, hy_eq, hy_norm⟩ :=
        exists_eigenpair_kCayFourier_of_data S hk hB_ann t δ hδ_sq hδ_mul hnorm
      exact Hypermatrix.mem_specE_iff.mpr
        ⟨y, (isEEigenpair_adjTensor_kCayFourier_iff S (by omega) lam y).mpr
          ⟨hy_ne, hy_eq, hy_norm⟩⟩

/-- Inverse-power variant of `Hypergraph.specE_adjTensor_kCayFourier` (`3 ≤ k`), writing
`lam ^ 2 = (((k : ℂ) * ζ) ^ (k - 2))⁻¹`. -/
theorem specE_adjTensor_kCayFourier_inv_pow {G : Type*} [AddCommGroup G] [Finite G]
    (S : AddSubgroup G) {k : ℕ} (hk : 3 ≤ k) :
    Hypermatrix.specE ((kCayFourier G S k).adjTensor k).toComplex =
      {0} ∪ ⋃ s ∈ Finset.Icc 1 S.index,
        {lam : ℂ | ∃ ζ ∈ AddChar.rootOfUnitySums (k - 2) s,
          lam ^ 2 = (((k : ℂ) * ζ) ^ (k - 2))⁻¹} := by
  rw [specE_adjTensor_kCayFourier S hk]
  simp_rw [inv_pow_eq_zpow_neg_sub hk]

end ComplexESpectrum

/-! ### Section 4: Complete Real Z-Spectrum of `kCayFourier G S k` (`3 ≤ k`) -/

section RealZSpectrum

private lemma rpow_neg_half_mul_sub_two_sq {s k : ℕ} (hk : 3 ≤ k) :
    (((s * k : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2))) ^ 2 =
      (((s * k : ℕ) : ℝ)⁻¹) ^ (k - 2) := by
  have hnonneg : (0 : ℝ) ≤ ((s * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hexp : (-(((k : ℝ) - 2) / 2)) * 2 = -((k - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [← Real.rpow_two, ← Real.rpow_mul hnonneg, hexp, Real.rpow_neg hnonneg,
    Real.rpow_natCast, inv_pow]

/-- Complete real Z-spectrum of `(kCayFourier G S k).adjTensor k` for `3 ≤ k`:
$\mathrm{Spec}_Z(\mathcal{A}_{\widetilde{K}}) = \{0\} \cup \bigcup_{s=1}^{[G:S]}
\{\pm (sk)^{-(k-2)/2}\}$. -/
theorem specZ_adjTensor_kCayFourier {G : Type*} [AddCommGroup G] [Finite G]
    (S : AddSubgroup G) {k : ℕ} (hk : 3 ≤ k) :
    Hypermatrix.specZ ((kCayFourier G S k).adjTensor k) =
      {0} ∪ ⋃ s ∈ Finset.Icc 1 S.index,
        {((s * k : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2)),
          -(((s * k : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2)))} := by
  classical
  ext lam
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    Finset.mem_Icc, Set.mem_insert_iff, exists_prop]
  constructor
  · intro hlam
    by_cases h0 : lam = 0
    · exact Or.inl h0
    · right
      obtain ⟨y, hy⟩ := Hypermatrix.mem_specZ_iff.mp hlam
      obtain ⟨hy_ne, hy_eq, hy_norm⟩ :=
        (isZEigenpair_adjTensor_kCayFourier_iff S (by omega) lam y).mp hy
      obtain ⟨B, _, hB_pos, hB_le, hB_prop, hnorm_sum⟩ :=
        nonzero_eigenpair_kCayFourier_structure S hk h0 hy_ne hy_eq hy_norm
      let i₀ : Fin k := ⟨0, by omega⟩
      obtain ⟨χ₀, hχ₀⟩ := Finset.card_pos.mp hB_pos
      let a : ℝ := y (i₀, χ₀) ^ 2
      have ha_eq : ∀ χ ∈ B, y (i₀, χ) ^ 2 = a := fun χ hχ ↦ by
        have hpow : (y (i₀, χ) ^ 2) ^ (k - 2) = a ^ (k - 2) :=
          (hB_prop χ hχ).2.2.symm.trans (hB_prop χ₀ hχ₀).2.2
        exact (pow_left_inj₀ (sq_nonneg _) (sq_nonneg _) (by omega)).mp hpow
      have ha_mul : ((B.card * k : ℕ) : ℝ) * a = 1 := by
        calc
          ((B.card * k : ℕ) : ℝ) * a = ∑ _χ ∈ B, (k : ℝ) * a := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
          _ = ∑ χ ∈ B, (k : ℝ) * y (i₀, χ) ^ 2 :=
            Finset.sum_congr rfl fun χ hχ ↦ by rw [ha_eq χ hχ]
          _ = 1 := hnorm_sum
      have ha_inv : a = (((B.card * k : ℕ) : ℝ))⁻¹ := eq_inv_of_mul_eq_one_right ha_mul
      have hlam_sq : lam ^ 2 = (((B.card * k : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2))) ^ 2 := by
        calc
          lam ^ 2 = a ^ (k - 2) := (hB_prop χ₀ hχ₀).2.2
          _ = (((B.card * k : ℕ) : ℝ)⁻¹) ^ (k - 2) := by rw [ha_inv]
          _ = (((B.card * k : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2))) ^ 2 :=
              (rpow_neg_half_mul_sub_two_sq hk).symm
      exact ⟨B.card, ⟨hB_pos, hB_le⟩, sq_eq_sq_iff_eq_or_eq_neg.mp hlam_sq⟩
  · rintro (rfl | ⟨s, ⟨hs1, hs_le⟩, hlam⟩)
    · exact zero_mem_specZ_adjTensor_kCayFourier S hk
    · have hsub_ex :
          ∃ B : Finset (AddChar G ℂ),
            B ⊆ (by classical exact Finset.univ.filter (· ∈ S.orthogonalAnnihilator)) ∧
              B.card = s := by
        refine Finset.exists_subset_card_eq ?_
        rw [AddSubgroup.card_filter_orthogonalAnnihilator_eq_index S]
        exact hs_le
      obtain ⟨B, hB_sub, hB_card⟩ := hsub_ex
      have hB_ann : ∀ χ ∈ B, χ ∈ S.orthogonalAnnihilator :=
        fun χ hχ ↦ (Finset.mem_filter.mp (hB_sub hχ)).2
      let μ : ℝ := ((s * k : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2))
      let δ₀ : ℝ := if lam = μ then 1 else -1
      have hδ₀_sq : δ₀ ^ 2 = 1 := by
        by_cases h : lam = μ <;> simp [δ₀, h]
      have hlam_eq : lam = δ₀ * μ := by
        rcases hlam with hpos | hneg
        · have h1 : lam = μ := hpos
          simp only [δ₀, h1, ↓reduceIte, one_mul]
        · have h1 : lam = -μ := hneg
          by_cases h : lam = μ
          · simp only [δ₀, h, ↓reduceIte, one_mul]
          · simp only [δ₀, h, ↓reduceIte]
            rw [h1, neg_mul, one_mul]
      let c : ℝ := (Real.sqrt ((s * k : ℕ) : ℝ))⁻¹
      have hsk_pos : (0 : ℝ) < ((s * k : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hs1 (by omega)
      have hc_sq : c ^ 2 = (((s * k : ℕ) : ℝ))⁻¹ := by
        dsimp only [c]
        rw [inv_pow, Real.sq_sqrt hsk_pos.le]
      have hc_pow : c ^ (k - 2) = μ := by
        have hc_rpow : c = ((s * k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
          dsimp only [c]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hsk_pos.le]
        dsimp only [μ]
        rw [hc_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hsk_pos.le]
        congr 1
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have hnorm : ∑ _χ ∈ B, (k : ℝ) * c ^ 2 = 1 := by
        have hsk_ne : ((s * k : ℕ) : ℝ) ≠ 0 := hsk_pos.ne'
        rw [Finset.sum_const, hB_card, nsmul_eq_mul, hc_sq]
        calc
          (s : ℝ) * ((k : ℝ) * (((s * k : ℕ) : ℝ))⁻¹)
              = ((s * k : ℕ) : ℝ) * (((s * k : ℕ) : ℝ))⁻¹ := by push_cast; ring
          _ = 1 := mul_inv_cancel₀ hsk_ne
      obtain ⟨y, hy_ne, hy_eq, hy_norm⟩ := exists_eigenpair_kCayFourier_of_data S hk hB_ann
        (lam := lam) (fun _ ↦ c) (fun _ ↦ δ₀) (fun _ _ ↦ hδ₀_sq)
        (fun _ _ ↦ by rw [hc_pow, ← hlam_eq]) hnorm
      exact Hypermatrix.mem_specZ_iff.mpr
        ⟨y, (isZEigenpair_adjTensor_kCayFourier_iff S (by omega) lam y).mpr
          ⟨hy_ne, hy_eq, hy_norm⟩⟩

/-- Scalar identity converting the `k = 3` real Z-eigenvalue formula
`((s * 3 : ℕ) : ℝ) ^ (-(((3 : ℝ) - 2) / 2))` to `(Real.sqrt (3 * s : ℝ))⁻¹`. -/
theorem rpow_three_mul_eq_inv_sqrt (s : ℕ) :
    ((s * 3 : ℕ) : ℝ) ^ (-(((3 : ℝ) - 2) / 2)) = (Real.sqrt (3 * s : ℝ))⁻¹ := by
  have hnonneg : (0 : ℝ) ≤ (3 * s : ℝ) := by positivity
  have hcast : ((s * 3 : ℕ) : ℝ) = (3 * s : ℝ) := by push_cast; ring
  have hexp : -(((3 : ℝ) - 2) / 2) = -(1 / 2 : ℝ) := by norm_num
  rw [hcast, hexp, Real.rpow_neg hnonneg, ← Real.sqrt_eq_rpow]

/-- Explicit inverse square-root form of `Hypergraph.specZ_adjTensor_kCayFourier` at `k = 3`. -/
theorem specZ_adjTensor_kCayFourier_three {G : Type*} [AddCommGroup G] [Finite G]
    (S : AddSubgroup G) :
    Hypermatrix.specZ ((kCayFourier G S 3).adjTensor 3) =
      {0} ∪ ⋃ s ∈ Finset.Icc 1 S.index,
        {(Real.sqrt (3 * s : ℝ))⁻¹, -(Real.sqrt (3 * s : ℝ))⁻¹} := by
  rw [specZ_adjTensor_kCayFourier S (le_refl 3)]
  have hrpow (s : ℕ) :
      ((s * 3 : ℕ) : ℝ) ^ (-((((3 : ℕ) : ℝ) - 2) / 2)) = (Real.sqrt (3 * s : ℝ))⁻¹ := by
    simpa using rpow_three_mul_eq_inv_sqrt s
  simp_rw [hrpow]

end RealZSpectrum

/-! ### Section 5: Coincidence of Complex E-Spectrum and Real Z-Spectrum at `k = 3` -/

section CoincidenceAtThree

private lemma rootOfUnitySums_one {s : ℕ} (hs : 1 ≤ s) :
    AddChar.rootOfUnitySums 1 s = {(s : ℂ)} := by
  ext ζ
  rw [AddChar.mem_rootOfUnitySums_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ω, hω, rfl, _⟩
    have h1 : ∀ i : Fin s, ω i = 1 := fun i ↦ by simpa using hω i
    calc
      ∑ i : Fin s, ω i = ∑ _i : Fin s, (1 : ℂ) := Finset.sum_congr rfl fun i _ ↦ h1 i
      _ = (s : ℂ) := by simp
  · rintro rfl
    refine ⟨fun _ ↦ 1, fun _ ↦ pow_one 1, by simp, Nat.cast_ne_zero.mpr (by omega)⟩

/-- Explicit complex E-spectrum of `((kCayFourier G S 3).adjTensor 3).toComplex`:
$\mathrm{Spec}_E(\mathcal{A}_{\widetilde{K}}) = \{0\} \cup \bigcup_{s=1}^{[G:S]}
\{\pm (3s)^{-1/2}\}$. -/
theorem specE_adjTensor_kCayFourier_three {G : Type*} [AddCommGroup G] [Finite G]
    (S : AddSubgroup G) :
    Hypermatrix.specE ((kCayFourier G S 3).adjTensor 3).toComplex =
      {0} ∪ ⋃ s ∈ Finset.Icc 1 S.index,
        {((Real.sqrt (3 * s : ℝ))⁻¹ : ℂ), -((Real.sqrt (3 * s : ℝ))⁻¹ : ℂ)} := by
  rw [specE_adjTensor_kCayFourier_inv_pow S (le_refl 3)]
  congr 1
  ext lam
  simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff, exists_prop]
  refine exists_congr fun s ↦ and_congr_right fun ⟨hs1, _⟩ ↦ ?_
  rw [rootOfUnitySums_one hs1]
  simp only [Set.mem_singleton_iff, exists_eq_left, Nat.reduceSub, pow_one]
  have hsq : (((Real.sqrt (3 * s : ℝ))⁻¹ : ℂ)) ^ 2 = (((3 : ℕ) : ℂ) * (s : ℂ))⁻¹ := by
    have hnonneg : (0 : ℝ) ≤ (3 * s : ℝ) := by positivity
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt hnonneg,
      Complex.ofReal_inv]
    push_cast
    ring
  rw [← hsq, sq_eq_sq_iff_eq_or_eq_neg]

/-- For `k = 3`, the complex E-spectrum of `((kCayFourier G S 3).adjTensor 3).toComplex`
coincides with the image of the real Z-spectrum of `(kCayFourier G S 3).adjTensor 3` in `ℂ`. -/
theorem specE_eq_specZ_adjTensor_kCayFourier_three {G : Type*} [AddCommGroup G] [Finite G]
    (S : AddSubgroup G) :
    Hypermatrix.specE ((kCayFourier G S 3).adjTensor 3).toComplex =
      ((↑) : ℝ → ℂ) '' Hypermatrix.specZ ((kCayFourier G S 3).adjTensor 3) := by
  rw [specE_adjTensor_kCayFourier_three S, specZ_adjTensor_kCayFourier_three S]
  simp [Set.image_iUnion, Complex.ofReal_inv]

end CoincidenceAtThree

end Hypergraph

end Papers.arxiv_2610_28177
