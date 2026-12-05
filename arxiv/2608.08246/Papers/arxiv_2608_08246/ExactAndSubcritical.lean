module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Pellegrino, Anselmo Raposo,
   "Hilbertian Kahane--Salem--Zygmund Inequalities: Extremizers and Quantitative Gaps",
   arXiv:2608.08246, https://arxiv.org/abs/2608.08246. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2608_08246.FourthMoment
public import Papers.arxiv_2608_08246.HurwitzRadon

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exact Square Extremizers, Discrete Spectral Gap, and Subcritical Asymptotic Constructions

This module formalizes the complete classification of square-slice trilinear Hilbertian
Kahane--Salem--Zygmund extremizers via Hadamard orders and Hurwitz--Radon numbers, the
slice-independent discrete spectral gap $(n^2 + 2 / n)^{1/4}$ above $\sqrt{n}$ in the square case,
the exact rectangular row-projection construction, the irrational-semigroup approximation of
target dimensions by Hadamard orders of the form $2^a 4^u 12^v$ with prescribed Hurwitz--Radon
growth, and the subcritical $(1 + o(1)) \sqrt{n}$ asymptotic construction for $r_n$ below
$2 \log_2 n$, all proved in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2608_08246.exists_square_signMatrices_iff_isHadamardOrder_and_le_hurwitzRadon`,
  `Papers.arxiv_2608_08246.kszLambda_diag_eq_sqrt_iff_isHadamardOrder_and_le_hurwitzRadon`,
  `Papers.arxiv_2608_08246.exact_square_extremizers`,
  `Papers.arxiv_2608_08246.kszKDiag_eq_one_iff`: three-way characterization of exact square
  extremizers $\Lambda(r, n, n) = \sqrt{n}$ (equivalently $K_{r, n} = 1$) via Hadamard orders and
  $r \le \rho(n)$.
* `Papers.arxiv_2608_08246.pairSpan`, `Papers.arxiv_2608_08246.pairSubmodules`,
  `Papers.arxiv_2608_08246.pairRestriction`, `Papers.arxiv_2608_08246.pairRestrictionNorm`,
  `Papers.arxiv_2608_08246.pairRestrictionNorm_le_norm`,
  `Papers.arxiv_2608_08246.slice_opNorm_pow_four_ge_diagDefect`,
  `Papers.arxiv_2608_08246.pairRestrictionNorm_pow_four_ge_pairDefect`,
  `Papers.arxiv_2608_08246.square_gap_estimates`: two-slice restriction norms and quantitative
  lower bounds in terms of the diagonal and off-diagonal Gram defects $C_i$ and $D_{ij}$.
* `Papers.arxiv_2608_08246.norm_eq_sqrt_or_ge_fourth_root_gap`,
  `Papers.arxiv_2608_08246.kszLambda_diag_eq_sqrt_or_ge_fourth_root_gap`,
  `Papers.arxiv_2608_08246.discrete_spectral_gap`,
  `Papers.arxiv_2608_08246.kszLambda_diag_eq_sqrt_of_lt_gap`,
  `Papers.arxiv_2608_08246.kszLambda_diag_eq_sqrt_of_rel_error`,
  `Papers.arxiv_2608_08246.kszLambda_cube_eq_sqrt_iff`,
  `Papers.arxiv_2608_08246.main_theorem_A_i`: discrete spectral gap $(n^2 + 2 / n)^{1/4}$ above
  $\sqrt{n}$, rigidity under small relative error, cubic characterization $n \in \{1, 2, 4, 8\}$,
  and the first part of the main trilinear theorem.
* `Papers.arxiv_2608_08246.kszLambda_eq_sqrt_of_isHadamardOrder`,
  `Papers.arxiv_2608_08246.kszLambda_n_one_n_eq_sqrt`: exact rectangular construction for
  $m \le n$ with $r \le \rho(n)$ and the $n \times 1 \times n$ Hadamard-row construction.
* `Papers.arxiv_2608_08246.tendsto_sInf_semigroup_gaps`,
  `Papers.arxiv_2608_08246.exists_isHadamardOrder_tendsto_div_one`,
  `Papers.arxiv_2608_08246.exists_isHadamardOrder_ge_and_hurwitzRadon_ge`,
  `Papers.arxiv_2608_08246.exists_isHadamardOrder_hurwitzRadon_ge_logb`: vanishing asymptotic
  gaps in irrational two-generator additive semigroups and relative approximation of sequences by
  Hadamard orders with controlled Hurwitz--Radon numbers.
* `Papers.arxiv_2608_08246.subcritical_asymptotic_construction`,
  `Papers.arxiv_2608_08246.exists_unimodularTrilinearForm_norm_le_one_add_mul_max`,
  `Papers.arxiv_2608_08246.tendsto_kszLambda_floor_logb_div_sqrt`,
  `Papers.arxiv_2608_08246.main_theorem_A_ii`: subcritical $(1 + o(1)) \sqrt{n}$ trilinear
  construction below $2 \log_2 n$ and its specializations.

## Source correspondence

* Section 1 (`mainA`(i) and `mainA`(ii)): exact equality characterization, discrete spectral gap,
  and asymptotic optimality below $2 \log_2 n$.
* Section 3 (`thm:exact-square`, `lem:square-gap-estimates`, `thm:square-gap`, and corollaries):
  exact square extremizers, one- and two-slice defect lower bounds, discrete gap above $\sqrt{n}$,
  and classification of $\Lambda(n, n, n) = \sqrt{n}$.
* Sections 5.1--5.3 (`lem:semigroup-gaps`, `prop:hadamard-relative-approximation`,
  `prop:hadamard-rho-approximation`, `thm:subcritical-asymptotic`, corollaries, and Hadamard-row
  remark): exact rectangular construction, Hadamard-order approximation, and subcritical asymptotic
  construction.

## Formalization Notes

None.
-/

public section

open scoped Matrix InnerProductSpace Topology

namespace Papers.arxiv_2608_08246

/-! ### 1. Exact square extremizers and classification of $K_{r, n} = 1$ -/

section ExactSquareExtremizers

/-- Existence of $r$ square $n \times n$ sign matrices satisfying the anticommuting Gram relations
$M_i M_j^T + M_j M_i^T = 2 n \delta_{ij} I_n$ ($r, n > 0$) is equivalent to $n$ being a Hadamard
order with $r \le \rho(n)$. -/
theorem exists_square_signMatrices_iff_isHadamardOrder_and_le_hurwitzRadon
    {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    (∃ M : Fin r → Matrix (Fin n) (Fin n) ℝ,
      (∀ i, IsSignMatrix (M i)) ∧
        ∀ i j : Fin r,
          M i * (M j)ᵀ + M j * (M i)ᵀ =
            (if i = j then 2 * (n : ℝ) else 0) • (1 : Matrix (Fin n) (Fin n) ℝ)) ↔
      IsHadamardOrder n ∧ r ≤ TauCeti.radonHurwitz n := by
  constructor
  · rintro ⟨M, hM, hrel⟩
    let i₀ : Fin r := ⟨0, hr⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiag : ∀ i : Fin r, M i * (M i)ᵀ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := fun i ↦ by
      have hii := hrel i i; simp only [ite_true] at hii
      ext a b; have hab := congrFun (congrFun hii a) b
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hab ⊢; linarith
    have hH : IsHadamardOrder n :=
      isHadamardOrder_iff_exists_real_signMatrix.mpr ⟨hn, M i₀, hM i₀, hdiag i₀⟩
    let U : Fin r → Matrix (Fin n) (Fin n) ℝ := fun i ↦ (√(n : ℝ))⁻¹ • M i
    have hinv_sq : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ * (n : ℝ) = 1 := by
      have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [hne]; linarith
    have hU_mul_tr : ∀ i : Fin r, U i * (U i)ᵀ = 1 := fun i ↦ by
      dsimp only [U]
      rw [Matrix.transpose_smul, smul_mul_smul_comm, hdiag i, smul_smul, hinv_sq, one_smul]
    have hU_tr_mul : ∀ i : Fin r, (U i)ᵀ * U i = 1 := fun i ↦ mul_eq_one_comm.mp (hU_mul_tr i)
    have hU_cross : ∀ {i j : Fin r}, i ≠ j → U i * (U j)ᵀ + U j * (U i)ᵀ = 0 := fun {i j} hij ↦ by
      have hij_rel := hrel i j; simp only [hij, ite_false, zero_smul] at hij_rel; dsimp only [U]
      rw [Matrix.transpose_smul, Matrix.transpose_smul, smul_mul_smul_comm, smul_mul_smul_comm,
        ← smul_add, hij_rel, smul_zero]
    have hU_skew : ∀ {i j : Fin r}, i ≠ j → ((U i)ᵀ * U j)ᵀ = -((U i)ᵀ * U j) := fun {i j} hij ↦ by
      have h1 := congrArg (fun X ↦ (U i)ᵀ * X * U j) (hU_cross hij)
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul] at h1
      have hterm1 : (U i)ᵀ * (U i * (U j)ᵀ) * U j = 1 := by
        calc (U i)ᵀ * (U i * (U j)ᵀ) * U j = ((U i)ᵀ * U i) * ((U j)ᵀ * U j) := by
              simp [Matrix.mul_assoc]
          _ = 1 := by rw [hU_tr_mul i, hU_tr_mul j, Matrix.mul_one]
      have hterm2 : (U i)ᵀ * (U j * (U i)ᵀ) * U j = ((U i)ᵀ * U j) * ((U i)ᵀ * U j) := by
        simp [Matrix.mul_assoc]
      rw [hterm1, hterm2] at h1
      have hsq : ((U i)ᵀ * U j) * ((U i)ᵀ * U j) = -1 :=
        add_eq_zero_iff_eq_neg.mp (by rwa [add_comm] at h1)
      have horth : ((U i)ᵀ * U j)ᵀ * ((U i)ᵀ * U j) = 1 := by
        calc ((U i)ᵀ * U j)ᵀ * ((U i)ᵀ * U j) = (U j)ᵀ * (U i * (U i)ᵀ) * U j := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hU_mul_tr i, Matrix.mul_one, hU_tr_mul j]
      have hmul : ((U i)ᵀ * U j)ᵀ * (((U i)ᵀ * U j) * ((U i)ᵀ * U j)) =
          ((U i)ᵀ * U j)ᵀ * (-1) := congrArg (((U i)ᵀ * U j)ᵀ * ·) hsq
      rw [← Matrix.mul_assoc, horth, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one] at hmul
      exact neg_eq_iff_eq_neg.mp hmul.symm
    let idx : Fin (r - 1) → Fin r := fun k ↦ ⟨k.val + 1, by omega⟩
    let E : Fin (r - 1) → Matrix (Fin n) (Fin n) ℝ := fun k ↦ (U i₀)ᵀ * U (idx k)
    have hE_skew : ∀ k : Fin (r - 1), (E k)ᵀ = -E k := fun k ↦
      hU_skew (by intro heq; have hv := congrArg Fin.val heq; simp [i₀, idx] at hv)
    have hE : IsHurwitzRadonFamily E :=
      { transpose_eq_neg := hE_skew
        transpose_mul_self := fun k ↦ by
          dsimp only [E]
          calc ((U i₀)ᵀ * U (idx k))ᵀ * ((U i₀)ᵀ * U (idx k))
              = (U (idx k))ᵀ * (U i₀ * (U i₀)ᵀ) * U (idx k) := by
                simp [Matrix.transpose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hU_mul_tr i₀, Matrix.mul_one, hU_tr_mul (idx k)]
        mul_anticomm := fun k₁ k₂ hk ↦ by
          have hidx_ne : idx k₁ ≠ idx k₂ := fun heq ↦
            hk (Fin.ext (by have hv := congrArg Fin.val heq; simp [idx] at hv; omega))
          have hprod : ∀ a b : Fin (r - 1), (E a)ᵀ * E b = (U (idx a))ᵀ * U (idx b) := fun a b ↦ by
            dsimp only [E]
            calc ((U i₀)ᵀ * U (idx a))ᵀ * ((U i₀)ᵀ * U (idx b))
                = (U (idx a))ᵀ * (U i₀ * (U i₀)ᵀ) * U (idx b) := by
                  simp [Matrix.transpose_mul, Matrix.mul_assoc]
              _ = (U (idx a))ᵀ * U (idx b) := by rw [hU_mul_tr i₀, Matrix.mul_one]
          have hrel_ab : (E k₁)ᵀ * E k₂ = -((E k₂)ᵀ * E k₁) := by
            rw [hprod k₁ k₂, hprod k₂ k₁]
            have hs := hU_skew hidx_ne
            rw [Matrix.transpose_mul, Matrix.transpose_transpose] at hs
            exact neg_eq_iff_eq_neg.mp hs.symm
          rw [hE_skew k₁, hE_skew k₂, Matrix.neg_mul, Matrix.neg_mul, neg_neg] at hrel_ab
          exact neg_eq_iff_eq_neg.mp hrel_ab }
    have hle := card_le_hurwitzRadon_sub_one_of_isHurwitzRadonFamily hn hE
    have hrho_pos := TauCeti.one_le_radonHurwitz hn
    exact ⟨hH, by omega⟩
  · rintro ⟨hH, hrho⟩
    obtain ⟨_, H, hHsign, hHorth⟩ := isHadamardOrder_iff_exists_real_signMatrix.mp hH
    obtain ⟨E, hE⟩ := exists_isIntegralHurwitzRadonFamily_of_le (s := r - 1) hn (by omega)
    let ER : Fin (r - 1) → Matrix (Fin n) (Fin n) ℝ := fun k ↦ (E k).map (Int.castRingHom ℝ)
    have hER : IsHurwitzRadonFamily ER := hE.toReal
    let F : Fin r → Matrix (Fin n) (Fin n) ℤ := fun i ↦
      if hi : i.val = 0 then 1 else E ⟨i.val - 1, by omega⟩
    let FR : Fin r → Matrix (Fin n) (Fin n) ℝ := fun i ↦ (F i).map (Int.castRingHom ℝ)
    have hFR_eq : ∀ i : Fin r, FR i =
        if hi : i.val = 0 then 1 else ER ⟨i.val - 1, by omega⟩ := fun i ↦ by
      dsimp only [FR, F, ER]; split_ifs with hi
      · ext a b; simp [Matrix.one_apply]
      · rfl
    refine ⟨fun i ↦ H * FR i, fun i ↦ isSignMatrix_mul_int_orthogonal hHsign ?_, fun i j ↦ ?_⟩
    · dsimp only [F]; split_ifs with hi
      · simp
      · exact hE.transpose_mul_self _
    · have hinner : FR i * (FR j)ᵀ + FR j * (FR i)ᵀ =
          (if i = j then (2 : ℝ) else 0) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        by_cases hij : i = j
        · subst hij; simp only [ite_true, two_smul]; rw [hFR_eq i]; split_ifs with hi
          · simp
          · rw [hER.mul_transpose_self]
        · simp only [hij, ite_false, zero_smul]; rw [hFR_eq i, hFR_eq j]; split_ifs with hi hj
          · exfalso; exact hij (Fin.ext (by omega))
          · simp [hER.transpose_eq_neg]
          · simp [hER.transpose_eq_neg]
          · have hkne : (⟨i.val - 1, by omega⟩ : Fin (r - 1)) ≠ ⟨j.val - 1, by omega⟩ :=
              fun heq ↦ hij (Fin.ext (by have hv := congrArg Fin.val heq; dsimp at hv; omega))
            rw [hER.transpose_eq_neg, hER.transpose_eq_neg, Matrix.mul_neg, Matrix.mul_neg,
              hER.mul_anticomm hkne, neg_neg, add_neg_cancel]
      calc (H * FR i) * (H * FR j)ᵀ + (H * FR j) * (H * FR i)ᵀ
          = H * (FR i * (FR j)ᵀ + FR j * (FR i)ᵀ) * Hᵀ := by
            simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = H * ((if i = j then (2 : ℝ) else 0) • (1 : Matrix (Fin n) (Fin n) ℝ)) * Hᵀ := by
            rw [hinner]
        _ = (if i = j then 2 * (n : ℝ) else 0) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hHorth, smul_smul]
            split_ifs <;> simp

/-- For $r, n > 0$, the square trilinear constant satisfies $\Lambda(r, n, n) = \sqrt{n}$ if and
only if $n$ is a Hadamard order and $r \le \rho(n)$. -/
theorem kszLambda_diag_eq_sqrt_iff_isHadamardOrder_and_le_hurwitzRadon
    {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    kszLambda r n n = √(n : ℝ) ↔ IsHadamardOrder n ∧ r ≤ TauCeti.radonHurwitz n :=
  (kszLambda_eq_sqrt_iff_exists_signMatrices hr hn).trans
    (exists_square_signMatrices_iff_isHadamardOrder_and_le_hurwitzRadon hr hn)

/-- Three-way characterization of exact square trilinear extremizers ($r, n > 0$):
$\Lambda(r, n, n) = \sqrt{n}$ holds if and only if there exist $r$ sign matrices of order $n$
satisfying $M_i M_j^T + M_j M_i^T = 2 n \delta_{ij} I_n$, which holds if and only if $n$ is a
Hadamard order and $r \le \rho(n)$. -/
theorem exact_square_extremizers {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    (kszLambda r n n = √(n : ℝ) ↔
      ∃ M : Fin r → Matrix (Fin n) (Fin n) ℝ,
        (∀ i, IsSignMatrix (M i)) ∧
          ∀ i j : Fin r,
            M i * (M j)ᵀ + M j * (M i)ᵀ =
              (if i = j then 2 * (n : ℝ) else 0) • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
    ((∃ M : Fin r → Matrix (Fin n) (Fin n) ℝ,
        (∀ i, IsSignMatrix (M i)) ∧
          ∀ i j : Fin r,
            M i * (M j)ᵀ + M j * (M i)ᵀ =
              (if i = j then 2 * (n : ℝ) else 0) • (1 : Matrix (Fin n) (Fin n) ℝ)) ↔
      IsHadamardOrder n ∧ r ≤ TauCeti.radonHurwitz n) :=
  ⟨kszLambda_eq_sqrt_iff_exists_signMatrices hr hn,
    exists_square_signMatrices_iff_isHadamardOrder_and_le_hurwitzRadon hr hn⟩

/-- For $r, n > 0$, the normalized square trilinear constant satisfies $K_{r, n} = 1$ if and only
if $n$ is a Hadamard order and $r \le \rho(n)$. -/
theorem kszKDiag_eq_one_iff {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    kszKDiag r n = 1 ↔ IsHadamardOrder n ∧ r ≤ TauCeti.radonHurwitz n := by
  rw [kszKDiag_def, kszK_def, div_eq_one_iff_eq (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn))]
  exact kszLambda_diag_eq_sqrt_iff_isHadamardOrder_and_le_hurwitzRadon hr hn

end ExactSquareExtremizers

/-! ### 2. Pair-span restriction norm and square gap defect estimates -/

section SquareGapEstimates

/-- The subspace $\mathrm{Span}\{e_i, e_j\} \subseteq \ell_2^r$ generated by two canonical basis
vectors. -/
noncomputable def pairSpan (r : ℕ) (i j : Fin r) : Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
  Submodule.span ℝ {EuclideanSpace.single i 1, EuclideanSpace.single j 1}

theorem pairSpan_def (r : ℕ) (i j : Fin r) :
    pairSpan r i j = Submodule.span ℝ {EuclideanSpace.single i 1, EuclideanSpace.single j 1} := by
  rfl

/-- Mode submodule tuple $(\mathrm{Span}\{e_i, e_j\}, \ell_2^m, \ell_2^n)$ for restricting the
first variable of a trilinear form to $\mathrm{Span}\{e_i, e_j\}$. -/
noncomputable def pairSubmodules (r m n : ℕ) (i j : Fin r) :
    ∀ k : Fin 3, Submodule ℝ (EuclideanSpace ℝ (Fin (![r, m, n] k))) :=
  Fin.cons (α := fun k : Fin 3 ↦ Submodule ℝ (EuclideanSpace ℝ (Fin (![r, m, n] k))))
    (pairSpan r i j)
    (Fin.cons (α := fun k : Fin 2 ↦ Submodule ℝ (EuclideanSpace ℝ (Fin (![m, n] k)))) ⊤
      (Fin.cons (α := fun k : Fin 1 ↦ Submodule ℝ (EuclideanSpace ℝ (Fin (![n] k)))) ⊤
        finZeroElim))

/-- Restriction of a trilinear form $A$ to $\mathrm{Span}\{e_i, e_j\} \times \ell_2^m \times
\ell_2^n$, defined via `compContinuousLinearMap` with `(pairSpan r i j).subtypeL` on the first
mode. -/
noncomputable def pairRestriction {r m n : ℕ} (A : TrilinearForm r m n) (i j : Fin r) :
    ContinuousMultilinearMap ℝ (fun k ↦ pairSubmodules r m n i j k) ℝ :=
  A.compContinuousLinearMap (fun k ↦ (pairSubmodules r m n i j k).subtypeL)

theorem pairRestriction_def {r m n : ℕ} (A : TrilinearForm r m n) (i j : Fin r) :
    pairRestriction A i j =
      A.compContinuousLinearMap (fun k ↦ (pairSubmodules r m n i j k).subtypeL) := by rfl

/-- Operator norm $L_{ij} = \|A|_{\mathrm{Span}\{e_i, e_j\} \times \ell_2^m \times \ell_2^n}\|$ of
the restriction of $A$ to $\mathrm{Span}\{e_i, e_j\}$ in the first coordinate. -/
noncomputable def pairRestrictionNorm {r m n : ℕ} (A : TrilinearForm r m n) (i j : Fin r) : ℝ :=
  ‖pairRestriction A i j‖

theorem pairRestrictionNorm_def {r m n : ℕ} (A : TrilinearForm r m n) (i j : Fin r) :
    pairRestrictionNorm A i j = ‖pairRestriction A i j‖ := by rfl

/-- Restricting a trilinear form $A$ to $\mathrm{Span}\{e_i, e_j\}$ does not increase its operator
norm: $L_{ij} \le \|A\|$. -/
theorem pairRestrictionNorm_le_norm {r m n : ℕ} (A : TrilinearForm r m n) (i j : Fin r) :
    pairRestrictionNorm A i j ≤ ‖A‖ := by
  rw [pairRestrictionNorm_def, pairRestriction_def]
  have hsub : ∀ k : Fin 3, ‖(pairSubmodules r m n i j k).subtypeL‖ ≤ 1 := fun k ↦
    ((pairSubmodules r m n i j k).subtypeL).opNorm_le_bound zero_le_one fun x ↦ by simp
  have hprod : (∏ k : Fin 3, ‖(pairSubmodules r m n i j k).subtypeL‖) ≤ 1 := by
    rw [Fin.prod_univ_three]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hsub 2)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hsub 1)).trans (hsub 0))
  exact (A.norm_compContinuousLinearMap_le _).trans (mul_le_of_le_one_right (norm_nonneg A) hprod)

private theorem matrixOpNorm_slicePencil_le_pairRestrictionNorm {r m n : ℕ}
    (A : TrilinearForm r m n) {i j : Fin r} {x : EuclideanSpace ℝ (Fin r)}
    (hx : x ∈ pairSpan r i j) :
    matrixOpNorm (slicePencil A x) ≤ pairRestrictionNorm A i j * ‖x‖ := by
  have hnn : 0 ≤ pairRestrictionNorm A i j := by rw [pairRestrictionNorm_def]; exact norm_nonneg _
  rw [matrixOpNorm_le_iff (mul_nonneg hnn (norm_nonneg x))]
  intro z
  set w := Matrix.toEuclideanLin (slicePencil A x) z
  by_cases hw : w = 0
  · rw [hw, norm_zero]; positivity
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let y : EuclideanSpace ℝ (Fin m) := ‖w‖⁻¹ • w
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
    have hinner : ⟪w, y⟫_ℝ = ‖w‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hw_pos.ne', one_mul]
    let v : ∀ k : Fin 3, pairSubmodules r m n i j k :=
      Fin.cons (α := fun k : Fin 3 ↦ pairSubmodules r m n i j k) ⟨x, hx⟩
        (Fin.cons (α := fun k : Fin 2 ↦
            (Fin.cons (α := fun k : Fin 2 ↦ Submodule ℝ (EuclideanSpace ℝ (Fin (![m, n] k)))) ⊤
              (Fin.cons (α := fun k : Fin 1 ↦ Submodule ℝ (EuclideanSpace ℝ (Fin (![n] k)))) ⊤
                finZeroElim) k)) ⟨y, Submodule.mem_top⟩
          (Fin.cons (α := fun k : Fin 1 ↦
              (Fin.cons (α := fun k : Fin 1 ↦ Submodule ℝ (EuclideanSpace ℝ (Fin (![n] k)))) ⊤
                finZeroElim k)) ⟨z, Submodule.mem_top⟩ finZeroElim))
    have hv_sub : (fun k ↦ (pairSubmodules r m n i j k).subtypeL (v k)) =
        trilinearArgs x y z := by
      funext k
      refine Fin.cases ?_ (fun k₁ ↦ Fin.cases ?_ (fun k₂ ↦ Fin.cases ?_ finZeroElim k₂) k₁) k
      · exact (trilinearArgs_zero x y z).symm
      · exact (trilinearArgs_one x y z).symm
      · exact (trilinearArgs_two x y z).symm
    have hv_prod : (∏ k : Fin 3, ‖v k‖) = ‖x‖ * ‖z‖ := by
      rw [Fin.prod_univ_three]
      have h0 : ‖v 0‖ = ‖x‖ := Submodule.norm_coe ⟨x, hx⟩
      have h1 : ‖v 1‖ = ‖y‖ := Submodule.norm_coe (⟨y, Submodule.mem_top⟩ :
        (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin m))))
      have h2 : ‖v 2‖ = ‖z‖ := Submodule.norm_coe (⟨z, Submodule.mem_top⟩ :
        (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))))
      rw [h0, h1, h2, hy_norm, mul_one]
    have hle := (pairRestriction A i j).le_opNorm v
    rw [← pairRestrictionNorm_def, hv_prod, Real.norm_eq_abs, pairRestriction_def,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, hv_sub,
      trilinearForm_apply_eq_inner_slicePencil, hinner] at hle
    exact (le_abs_self ‖w‖).trans (hle.trans_eq (by ring))

/-- Single-slice fourth-power operator-norm defect bound: for $n > 0$ and any unimodular trilinear
form $A$ on $\ell_2^r \times \ell_2^n \times \ell_2^n$ with slices $M_i$ and diagonal defects
$C_i = M_i M_i^T - n I_n$, $\|M_i\|_{\mathrm{op}}^4 \ge n^2 + \|C_i\|_{\mathrm{HS}}^2 / n$. -/
theorem slice_opNorm_pow_four_ge_diagDefect {r n : ℕ} (hn : 0 < n)
    {A : TrilinearForm r n n} (hA : IsUnimodularTrilinearForm A) (i : Fin r) :
    (n : ℝ) ^ 2 + matrixHSNorm (diagDefect n (sliceMatrix A i)) ^ 2 / (n : ℝ) ≤
      matrixOpNorm (sliceMatrix A i) ^ 4 := by
  let M := sliceMatrix A i; let C := diagDefect n M
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsign : IsSignMatrix M :=
    isUnimodularTrilinearForm_iff_forall_isSignMatrix_sliceMatrix.mp hA i
  have hMM : M * Mᵀ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + C := by
    dsimp only [C]; rw [diagDefect_def, add_sub_cancel]
  have htrC : C.trace = 0 := by
    dsimp only [C]
    rw [diagDefect_def, Matrix.trace_sub, ← matrixHSNorm_sq_eq_trace_mul_transpose,
      hsign.matrixHSNorm_sq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring
  have hCC : (C * C).trace = matrixHSNorm C ^ 2 := by
    rw [matrixHSNorm_sq_eq_trace_transpose_mul, (isSymm_diagDefect n M).eq]
  have htr_sq : ((M * Mᵀ) * (M * Mᵀ)).trace = (n : ℝ) ^ 3 + matrixHSNorm C ^ 2 := by
    rw [hMM]
    have hexp : ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + C) *
        ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + C) =
        ((n : ℝ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + (2 * (n : ℝ)) • C + C * C := by
      ext a b; simp [Matrix.add_apply, Matrix.mul_add, Matrix.add_mul]; ring
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, htrC, hCC, smul_eq_mul, smul_eq_mul]; ring
  have hle := trace_sq_mul_transpose_le_card_mul_matrixOpNorm_pow_four M
  rw [Fintype.card_fin, htr_sq] at hle
  have hdiv : ((n : ℝ) ^ 3 + matrixHSNorm C ^ 2) / (n : ℝ) =
      (n : ℝ) ^ 2 + matrixHSNorm C ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
  rw [← hdiv]; exact (div_le_iff₀ hn_pos).mpr (by linarith)

/-- Pair-restriction fourth-power norm defect bound: when $n > 0$, $i \ne j$, and the two slices
$M_i, M_j$ of $A$ satisfy $C_i = C_j = 0$, the restriction norm $L_{ij}$ satisfies
$L_{ij}^4 \ge n^2 + \|D_{ij}\|_{\mathrm{HS}}^2 / (4 n)$. -/
theorem pairRestrictionNorm_pow_four_ge_pairDefect {r n : ℕ} (hn : 0 < n)
    {A : TrilinearForm r n n} {i j : Fin r} (hij : i ≠ j)
    (hCi : diagDefect n (sliceMatrix A i) = 0)
    (hCj : diagDefect n (sliceMatrix A j) = 0) :
    (n : ℝ) ^ 2 + matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ^ 2 /
        (4 * (n : ℝ)) ≤
      pairRestrictionNorm A i j ^ 4 := by
  let Mᵢ := sliceMatrix A i; let Mⱼ := sliceMatrix A j; let D := pairDefect Mᵢ Mⱼ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hMi : Mᵢ * Mᵢᵀ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    sub_eq_zero.mp (by rwa [← diagDefect_def])
  have hMj : Mⱼ * Mⱼᵀ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    sub_eq_zero.mp (by rwa [← diagDefect_def])
  let eᵢ : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single i 1
  let eⱼ : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single j 1
  have hei_mem : eᵢ ∈ pairSpan r i j := Submodule.subset_span (by simp [eᵢ])
  have hej_mem : eⱼ ∈ pairSpan r i j := Submodule.subset_span (by simp [eⱼ])
  have hij0 : ⟪eᵢ, eⱼ⟫_ℝ = 0 := by simp [eᵢ, eⱼ, PiLp.inner_apply, hij]
  have hbranch : ∀ {s : ℝ}, s ^ 2 = 1 →
      (((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + (s / 2 : ℝ) • D) *
        ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + (s / 2 : ℝ) • D)).trace ≤
        (n : ℝ) * pairRestrictionNorm A i j ^ 4 := fun {s} hs ↦ by
    let xs : EuclideanSpace ℝ (Fin r) := (√(2 : ℝ))⁻¹ • (eᵢ + s • eⱼ)
    have hxs_mem : xs ∈ pairSpan r i j :=
      Submodule.smul_mem _ _ (Submodule.add_mem _ hei_mem (Submodule.smul_mem _ s hej_mem))
    have hxs_norm : ‖xs‖ = 1 := by
      have hinner : ⟪eᵢ, s • eⱼ⟫_ℝ = 0 := by rw [real_inner_smul_right, hij0, mul_zero]
      have hsej : ‖s • eⱼ‖ ^ 2 = 1 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hs]; simp [eⱼ]
      have hsq : ‖xs‖ ^ 2 = 1 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num),
          @norm_add_sq_real (EuclideanSpace ℝ (Fin r)), hinner, hsej]
        have hei_norm : ‖eᵢ‖ = 1 := by simp [eᵢ]
        rw [hei_norm]; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    have hpencil : slicePencil A xs * (slicePencil A xs)ᵀ =
        (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + (s / 2 : ℝ) • D := by
      have hp : slicePencil A xs = (√(2 : ℝ))⁻¹ • (Mᵢ + s • Mⱼ) := by
        dsimp only [xs, eᵢ, eⱼ, Mᵢ, Mⱼ]
        rw [slicePencil_smul, slicePencil_add, slicePencil_smul, slicePencil_single,
          slicePencil_single]
      rw [hp, Matrix.transpose_smul, smul_mul_smul_comm, ← inv_mul_eq_div,
        ← mul_inv, Real.mul_self_sqrt (by norm_num), Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        smul_mul_smul_comm, ← sq, hs, one_smul, hMi, hMj]
      ext a b; dsimp only [D]; rw [pairDefect_def]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hop : matrixOpNorm (slicePencil A xs) ≤ pairRestrictionNorm A i j := by
      simpa [hxs_norm] using matrixOpNorm_slicePencil_le_pairRestrictionNorm A hxs_mem
    rw [← hpencil]
    have htr := trace_sq_mul_transpose_le_card_mul_matrixOpNorm_pow_four (slicePencil A xs)
    rw [Fintype.card_fin] at htr
    exact htr.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (matrixOpNorm_nonneg _) hop 4) (Nat.cast_nonneg n))
  have htr_pos := hbranch (s := 1) (by norm_num)
  have htr_neg := hbranch (s := -1) (by norm_num)
  have hDD : (D * D).trace = matrixHSNorm D ^ 2 := by
    rw [matrixHSNorm_sq_eq_trace_transpose_mul, (isSymm_pairDefect Mᵢ Mⱼ).eq]
  have hsum_tr : (((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + ((1 : ℝ) / 2) • D) *
        ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + ((1 : ℝ) / 2) • D)).trace +
      (((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + ((-1 : ℝ) / 2) • D) *
        ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + ((-1 : ℝ) / 2) • D)).trace =
      2 * (n : ℝ) ^ 3 + (1 / 2 : ℝ) * matrixHSNorm D ^ 2 := by
    rw [← Matrix.trace_add]
    have hcomb : ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + ((1 : ℝ) / 2) • D) *
          ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + ((1 : ℝ) / 2) • D) +
        ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + ((-1 : ℝ) / 2) • D) *
          ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + ((-1 : ℝ) / 2) • D) =
        (2 * (n : ℝ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • (D * D) := by
      ext a b; simp [Matrix.add_apply, Matrix.mul_add, Matrix.add_mul]; ring
    rw [hcomb, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, hDD, smul_eq_mul, smul_eq_mul]; ring
  have hsum_le : 2 * (n : ℝ) ^ 3 + (1 / 2 : ℝ) * matrixHSNorm D ^ 2 ≤
      2 * (n : ℝ) * pairRestrictionNorm A i j ^ 4 := by linarith [htr_pos, htr_neg, hsum_tr]
  have hdiv : (2 * (n : ℝ) ^ 3 + (1 / 2 : ℝ) * matrixHSNorm D ^ 2) / (2 * (n : ℝ)) =
      (n : ℝ) ^ 2 + matrixHSNorm D ^ 2 / (4 * (n : ℝ)) := by field_simp [hn_pos.ne']; ring
  rw [← hdiv]; exact (div_le_iff₀ (by positivity)).mpr (by linarith [hsum_le])

/-- Combined one-slice and two-slice quantitative gap estimates for unimodular trilinear forms on
$\ell_2^r \times \ell_2^n \times \ell_2^n$ ($n > 0$). -/
theorem square_gap_estimates {r n : ℕ} (hn : 0 < n)
    {A : TrilinearForm r n n} (hA : IsUnimodularTrilinearForm A) :
    (∀ i : Fin r,
      (n : ℝ) ^ 2 + matrixHSNorm (diagDefect n (sliceMatrix A i)) ^ 2 / (n : ℝ) ≤
        matrixOpNorm (sliceMatrix A i) ^ 4) ∧
    (∀ ⦃i j : Fin r⦄, i ≠ j →
      diagDefect n (sliceMatrix A i) = 0 →
      diagDefect n (sliceMatrix A j) = 0 →
      (n : ℝ) ^ 2 + matrixHSNorm (pairDefect (sliceMatrix A i) (sliceMatrix A j)) ^ 2 /
          (4 * (n : ℝ)) ≤
        pairRestrictionNorm A i j ^ 4) :=
  ⟨slice_opNorm_pow_four_ge_diagDefect hn hA,
    fun _ _ hij hCi hCj ↦ pairRestrictionNorm_pow_four_ge_pairDefect hn hij hCi hCj⟩

end SquareGapEstimates

/-! ### 3. Discrete spectral gap, corollaries, and Main Theorem A(i) -/

section DiscreteSpectralGap

private theorem sqrt_pow_four {x : ℝ} (hx : 0 ≤ x) : √x ^ 4 = x ^ 2 := by
  calc √x ^ 4 = (√x ^ 2) ^ 2 := by ring
    _ = x ^ 2 := by rw [Real.sq_sqrt hx]

private theorem sqrt_eq_sq_rpow_quarter {x : ℝ} (hx : 0 ≤ x) :
    √x = (x ^ 2) ^ ((1 : ℝ) / 4) := by
  rw [← sqrt_pow_four hx, ← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg x)]; norm_num

private theorem rpow_quarter_le_of_le_pow_four {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ y ^ 4) : x ^ ((1 : ℝ) / 4) ≤ y := by
  have hr := Real.rpow_le_rpow hx h (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hy4 : (y ^ 4) ^ ((1 : ℝ) / 4) = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  rwa [hy4] at hr

private theorem one_le_sq_of_ne_zero {z : ℤ} (hz : z ≠ 0) : (1 : ℤ) ≤ z ^ 2 := by
  rcases lt_or_gt_of_ne hz with hlt | hgt <;> nlinarith

private theorem exists_int_dot_of_sign_rows {n : ℕ}
    {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : IsSignMatrix M₁) (h₂ : IsSignMatrix M₂)
    (a b : Fin n) :
    ∃ B : ℤ, (M₁ * M₂ᵀ) a b = ((2 * B - (n : ℤ) : ℤ) : ℝ) := by
  classical
  let bit : Fin n → ℤ := fun k ↦ if M₁ a k * M₂ b k = 1 then 1 else 0
  refine ⟨∑ k : Fin n, bit k, ?_⟩
  have hterm : ∀ k : Fin n, M₁ a k * M₂ b k = ((2 * bit k - 1 : ℤ) : ℝ) := fun k ↦ by
    have hpm : M₁ a k * M₂ b k = 1 ∨ M₁ a k * M₂ b k = -1 := by
      rcases isSignMatrix_iff.mp h₁ a k with ha | ha <;>
        rcases isSignMatrix_iff.mp h₂ b k with hb | hb <;> simp [ha, hb]
    rcases hpm with h | h
    · simp [bit, h]
    · simp [bit, h, (by norm_num : (-1 : ℝ) ≠ 1)]
  rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply]; simp_rw [hterm]
  push_cast; simp [Finset.sum_sub_distrib, ← Finset.mul_sum]

private theorem two_le_hsNorm_sq_of_symm_offDiag {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) {a b : Fin n} (hab : a ≠ b) {c : ℝ} (hle : c ≤ X a b ^ 2) :
    2 * c ≤ matrixHSNorm X ^ 2 := by
  have hp_ne : (a, b) ≠ (b, a) := fun heq ↦ hab (Prod.mk.inj heq).1
  have hba : X b a = X a b := (congrFun (congrFun hX b) a).symm
  have hsum_univ : matrixHSNorm X ^ 2 = ∑ p : Fin n × Fin n, X p.1 p.2 ^ 2 := by
    rw [matrixHSNorm_sq, Fintype.sum_prod_type]; simp [Real.norm_eq_abs, sq_abs]
  rw [hsum_univ]
  have hpair : ∑ p ∈ ({(a, b), (b, a)} : Finset (Fin n × Fin n)), X p.1 p.2 ^ 2 ≤
      ∑ p : Fin n × Fin n, X p.1 p.2 ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  rw [Finset.sum_pair hp_ne, hba] at hpair; linarith

/-- Discrete spectral gap for square unimodular trilinear forms ($r, n > 0$): every unimodular
trilinear form $A$ on $\ell_2^r \times \ell_2^n \times \ell_2^n$ satisfies either
$\|A\| = \sqrt{n}$ or $\|A\| \ge (n^2 + 2 / n)^{1/4}$. -/
theorem norm_eq_sqrt_or_ge_fourth_root_gap {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    {A : TrilinearForm r n n} (hA : IsUnimodularTrilinearForm A) :
    ‖A‖ = √(n : ℝ) ∨ ((n : ℝ) ^ 2 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 4) ≤ ‖A‖ := by
  by_cases hEq : ‖A‖ = √(n : ℝ)
  · exact Or.inl hEq
  · right
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine rpow_quarter_le_of_le_pow_four (by positivity) (norm_nonneg A) ?_
    by_cases hn1 : n = 1
    · subst hn1
      by_cases hr1 : r = 1
      · subst hr1; exfalso; apply hEq
        have hsign := isUnimodularTrilinearForm_iff_forall_isSignMatrix_sliceMatrix.mp hA
        refine (norm_eq_sqrt_iff_slice_relations hr hn hA).mpr fun i j ↦ ?_
        ext a b; have hsq := (hsign i).sq_apply a 0
        fin_cases i; fin_cases j; fin_cases a; fin_cases b
        simp only [ite_true, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Nat.cast_one]
        nlinarith [hsq]
      · have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
        have hd : ∀ k : Fin 3, 0 < ![r, 1, 1] k := fun k ↦ by fin_cases k <;> simp [hr]
        have hsqrt_r : √(r : ℝ) ≤ ‖A‖ := sqrt_le_norm_of_isUnimodularForm hd hA 0
        have hr_pow : (r : ℝ) ^ 2 ≤ ‖A‖ ^ 4 := by
          rw [← sqrt_pow_four (Nat.cast_nonneg r)]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_r 4
        norm_num; nlinarith
    · have hn2 : 2 ≤ n := by omega
      have hsign : ∀ i, IsSignMatrix (sliceMatrix A i) :=
        isUnimodularTrilinearForm_iff_forall_isSignMatrix_sliceMatrix.mp hA
      have hdef_ne : sliceDefect (sliceMatrix A) ≠ 0 := by
        intro hdef0; apply hEq; rw [norm_eq_sqrt_iff_slice_relations hr hn hA]
        rcases sliceDefect_eq_zero_iff.mp hdef0 with ⟨hdiag, hpair⟩
        intro i j; rcases lt_trichotomy i j with hij | rfl | hji
        · have hp := hpair i j hij; rw [pairDefect_def] at hp; simp [hij.ne, hp]
        · have hd := hdiag i; rw [diagDefect_def, sub_eq_zero] at hd
          simp only [ite_true]; rw [hd, ← add_smul]; ring_nf
        · have hp := hpair j i hji; rw [pairDefect_comm, pairDefect_def] at hp; simp [hji.ne', hp]
      by_cases hsomeC : ∃ i : Fin r, diagDefect n (sliceMatrix A i) ≠ 0
      · rcases hsomeC with ⟨i, hCi_ne⟩
        let C := diagDefect n (sliceMatrix A i)
        have hC_diag : ∀ a : Fin n, C a a = 0 := fun a ↦ by
          dsimp only [C]; rw [diagDefect_def, Matrix.sub_apply, Matrix.mul_apply]
          simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, ite_true,
            smul_eq_mul, mul_one]
          have hsq : ∀ k : Fin n, sliceMatrix A i a k * sliceMatrix A i a k = 1 := fun k ↦ by
            simpa [sq] using (hsign i).sq_apply a k
          simp_rw [hsq]; simp
        obtain ⟨a, b, hab_ne⟩ : ∃ a b : Fin n, C a b ≠ 0 := by
          by_contra! hall; exact hCi_ne (Matrix.ext hall)
        have hab : a ≠ b := fun heq ↦ hab_ne (heq ▸ hC_diag a)
        obtain ⟨B, hB⟩ := exists_int_dot_of_sign_rows (hsign i) (hsign i) a b
        have hCab_int : C a b = ((2 * B - (n : ℤ) : ℤ) : ℝ) := by
          dsimp only [C]; rw [diagDefect_def, Matrix.sub_apply, hB, Matrix.smul_apply,
            Matrix.one_apply]; simp [hab]
        have hCab_sq : 1 ≤ C a b ^ 2 := by
          have hz_ne : (2 * B - (n : ℤ) : ℤ) ≠ 0 :=
            fun hz0 ↦ hab_ne (by rw [hCab_int]; exact_mod_cast hz0)
          rw [hCab_int]; exact_mod_cast one_le_sq_of_ne_zero hz_ne
        have hC_hs : 2 ≤ matrixHSNorm C ^ 2 := by
          have h2 := two_le_hsNorm_sq_of_symm_offDiag
            (isSymm_diagDefect n (sliceMatrix A i)) hab hCab_sq
          dsimp only [C]; linarith
        have hop := pow_le_pow_left₀ (matrixOpNorm_nonneg (sliceMatrix A i))
          (matrixOpNorm_sliceMatrix_le_norm A i) 4
        calc (n : ℝ) ^ 2 + 2 / (n : ℝ) ≤ (n : ℝ) ^ 2 + matrixHSNorm C ^ 2 / (n : ℝ) := by gcongr
          _ ≤ matrixOpNorm (sliceMatrix A i) ^ 4 := slice_opNorm_pow_four_ge_diagDefect hn hA i
          _ ≤ ‖A‖ ^ 4 := hop
      · push Not at hsomeC
        have hexD : ∃ i j : Fin r, i < j ∧
            pairDefect (sliceMatrix A i) (sliceMatrix A j) ≠ 0 := by
          by_contra! hallD; exact hdef_ne (sliceDefect_eq_zero_iff.mpr ⟨hsomeC, hallD⟩)
        rcases hexD with ⟨i, j, hij_lt, hD_ne⟩
        have hij : i ≠ j := hij_lt.ne; let D := pairDefect (sliceMatrix A i) (sliceMatrix A j)
        have hMi : sliceMatrix A i * (sliceMatrix A i)ᵀ =
            (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
          sub_eq_zero.mp (by rw [← diagDefect_def, hsomeC i])
        let r₀ : Fin n := ⟨0, by omega⟩; let r₁ : Fin n := ⟨1, by omega⟩
        have hr01 : r₀ ≠ r₁ := by intro heq; have hv := congrArg Fin.val heq; simp [r₀, r₁] at hv
        obtain ⟨B₀, hB₀⟩ := exists_int_dot_of_sign_rows (hsign i) (hsign i) r₀ r₁
        have hn_even : (n : ℤ) = 2 * B₀ := by
          have h0 : (sliceMatrix A i * (sliceMatrix A i)ᵀ) r₀ r₁ = 0 := by rw [hMi]; simp [hr01]
          rw [hB₀] at h0; have hz0 : (2 * B₀ - (n : ℤ) : ℤ) = 0 := Int.cast_eq_zero.mp h0; omega
        have hdot_even : ∀ (u v : Fin r) (a b : Fin n),
            ∃ c : ℤ, (sliceMatrix A u * (sliceMatrix A v)ᵀ) a b = ((2 * c : ℤ) : ℝ) :=
          fun u v a b ↦ by
            obtain ⟨B, hB⟩ := exists_int_dot_of_sign_rows (hsign u) (hsign v) a b
            exact ⟨B - B₀, by rw [hB, hn_even]; push_cast; ring⟩
        obtain ⟨a, b, hab_ne⟩ : ∃ a b : Fin n, D a b ≠ 0 := by
          by_contra! hall; exact hD_ne (Matrix.ext hall)
        have hD_hs : 8 ≤ matrixHSNorm D ^ 2 := by
          by_cases hab : a = b
          · subst hab; obtain ⟨c, hc⟩ := hdot_even i j a a
            have hsym_aa : (sliceMatrix A j * (sliceMatrix A i)ᵀ) a a =
                (sliceMatrix A i * (sliceMatrix A j)ᵀ) a a := by simp [Matrix.mul_apply, mul_comm]
            have hDaa : D a a = ((4 * c : ℤ) : ℝ) := by
              dsimp only [D]; rw [pairDefect_def, Matrix.add_apply, hsym_aa, hc]; push_cast; ring
            have hc_sq := one_le_sq_of_ne_zero (z := c) fun hc0 ↦ hab_ne (by rw [hDaa, hc0]; simp)
            have h16 : (16 : ℝ) ≤ D a a ^ 2 := by
              rw [hDaa]; exact_mod_cast (show (16 : ℤ) ≤ (4 * c) ^ 2 by nlinarith)
            have hle_hs : D a a ^ 2 ≤ matrixHSNorm D ^ 2 := by
              rw [matrixHSNorm_sq]
              have h1 : ‖D a a‖ ^ 2 ≤ ∑ y : Fin n, ‖D a y‖ ^ 2 :=
                Finset.single_le_sum (f := fun y : Fin n ↦ ‖D a y‖ ^ 2)
                  (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
              have h2 : ∑ y : Fin n, ‖D a y‖ ^ 2 ≤ ∑ x : Fin n, ∑ y : Fin n, ‖D x y‖ ^ 2 :=
                Finset.single_le_sum (f := fun x : Fin n ↦ ∑ y : Fin n, ‖D x y‖ ^ 2)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
              simpa [Real.norm_eq_abs, sq_abs] using h1.trans h2
            linarith
          · obtain ⟨c₁, hc₁⟩ := hdot_even i j a b; obtain ⟨c₂, hc₂⟩ := hdot_even j i a b
            let c : ℤ := c₁ + c₂
            have hDab : D a b = ((2 * c : ℤ) : ℝ) := by
              dsimp only [D, c]; rw [pairDefect_def, Matrix.add_apply, hc₁, hc₂]; push_cast; ring
            have hc_sq := one_le_sq_of_ne_zero (z := c) fun hc0 ↦ hab_ne (by rw [hDab, hc0]; simp)
            have h4 : (4 : ℝ) ≤ D a b ^ 2 := by
              rw [hDab]; exact_mod_cast (show (4 : ℤ) ≤ (2 * c) ^ 2 by nlinarith)
            have h8 := two_le_hsNorm_sq_of_symm_offDiag
              (isSymm_pairDefect (sliceMatrix A i) (sliceMatrix A j)) hab h4
            dsimp only [D]; linarith
        have hpair_le := pow_le_pow_left₀ (norm_nonneg (pairRestriction A i j))
          (pairRestrictionNorm_le_norm A i j) 4
        have hgap := pairRestrictionNorm_pow_four_ge_pairDefect hn hij (hsomeC i) (hsomeC j)
        have h8_div : (8 : ℝ) / (4 * (n : ℝ)) = 2 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
        calc (n : ℝ) ^ 2 + 2 / (n : ℝ) = (n : ℝ) ^ 2 + 8 / (4 * (n : ℝ)) := by rw [h8_div]
          _ ≤ (n : ℝ) ^ 2 + matrixHSNorm D ^ 2 / (4 * (n : ℝ)) := by gcongr
          _ ≤ pairRestrictionNorm A i j ^ 4 := hgap
          _ ≤ ‖A‖ ^ 4 := hpair_le

/-- Discrete spectral gap for the square trilinear constant ($r, n > 0$): either
$\Lambda(r, n, n) = \sqrt{n}$ or $\Lambda(r, n, n) \ge (n^2 + 2 / n)^{1/4}$. -/
theorem kszLambda_diag_eq_sqrt_or_ge_fourth_root_gap {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    kszLambda r n n = √(n : ℝ) ∨
      ((n : ℝ) ^ 2 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 4) ≤ kszLambda r n n := by
  rcases exists_isUnimodularTrilinearForm_norm_eq_kszLambda r n n with ⟨A, hA, hnorm⟩
  exact hnorm ▸ norm_eq_sqrt_or_ge_fourth_root_gap hr hn hA

/-- Bundled discrete spectral gap theorem in the square case ($r, n > 0$), covering both
individual unimodular trilinear forms and the extremal constant $\Lambda(r, n, n)$. -/
theorem discrete_spectral_gap {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    (∀ A : TrilinearForm r n n, IsUnimodularTrilinearForm A →
      ‖A‖ = √(n : ℝ) ∨ ((n : ℝ) ^ 2 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 4) ≤ ‖A‖) ∧
    (kszLambda r n n = √(n : ℝ) ∨
      ((n : ℝ) ^ 2 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 4) ≤ kszLambda r n n) :=
  ⟨fun _ hA ↦ norm_eq_sqrt_or_ge_fourth_root_gap hr hn hA,
    kszLambda_diag_eq_sqrt_or_ge_fourth_root_gap hr hn⟩

/-- Rigidity below the discrete gap: if $r, n > 0$ and
$\Lambda(r, n, n) < (n^2 + 2 / n)^{1/4}$, then $\Lambda(r, n, n) = \sqrt{n}$, $n$ is a Hadamard
order, and $r \le \rho(n)$. -/
theorem kszLambda_diag_eq_sqrt_of_lt_gap {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    (hlt : kszLambda r n n < ((n : ℝ) ^ 2 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 4)) :
    kszLambda r n n = √(n : ℝ) ∧ IsHadamardOrder n ∧ r ≤ TauCeti.radonHurwitz n := by
  rcases kszLambda_diag_eq_sqrt_or_ge_fourth_root_gap hr hn with hEq | hge
  · exact ⟨hEq, (kszLambda_diag_eq_sqrt_iff_isHadamardOrder_and_le_hurwitzRadon hr hn).mp hEq⟩
  · exact absurd hlt (not_lt_of_ge hge)

/-- Rigidity under small relative error: if $r, n > 0$, $\varepsilon \ge 0$,
$\Lambda(r, n, n) \le (1 + \varepsilon) \sqrt{n}$, and $(1 + \varepsilon)^4 - 1 < 2 / n^3$, then
$\Lambda(r, n, n) = \sqrt{n}$, $n$ is a Hadamard order, and $r \le \rho(n)$. -/
theorem kszLambda_diag_eq_sqrt_of_rel_error {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    {ε : ℝ} (hε : 0 ≤ ε) (hle : kszLambda r n n ≤ (1 + ε) * √(n : ℝ))
    (herr : (1 + ε) ^ 4 - 1 < 2 / (n : ℝ) ^ 3) :
    kszLambda r n n = √(n : ℝ) ∧ IsHadamardOrder n ∧ r ≤ TauCeti.radonHurwitz n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrhs_nn : 0 ≤ (1 + ε) * √(n : ℝ) := by positivity
  have hlt4 : ((1 + ε) * √(n : ℝ)) ^ 4 < (n : ℝ) ^ 2 + 2 / (n : ℝ) := by
    rw [mul_pow, sqrt_pow_four hn_pos.le]
    have h1 : (1 + ε) ^ 4 < 1 + 2 / (n : ℝ) ^ 3 := by linarith
    calc (1 + ε) ^ 4 * (n : ℝ) ^ 2 < (1 + 2 / (n : ℝ) ^ 3) * (n : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_right h1 (pow_pos hn_pos 2)
      _ = (n : ℝ) ^ 2 + 2 / (n : ℝ) := by field_simp [hn_pos.ne']
  have hrpow_lhs : (((1 + ε) * √(n : ℝ)) ^ 4) ^ ((1 : ℝ) / 4) = (1 + ε) * √(n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrhs_nn]; norm_num
  have hlt_gap : (1 + ε) * √(n : ℝ) < ((n : ℝ) ^ 2 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
    rw [← hrpow_lhs]; exact Real.rpow_lt_rpow (pow_nonneg hrhs_nn 4) hlt4 (by norm_num)
  exact kszLambda_diag_eq_sqrt_of_lt_gap hr hn (hle.trans_lt hlt_gap)

/-- Cubic dimension classification ($n > 0$): $\Lambda(n, n, n) = \sqrt{n}$ holds if and only if
$n \in \{1, 2, 4, 8\}$, and for every other positive $n$,
$\Lambda(n, n, n) \ge (n^2 + 2 / n)^{1/4} > \sqrt{n}$. -/
theorem kszLambda_cube_eq_sqrt_iff {n : ℕ} (hn : 0 < n) :
    (kszLambda n n n = √(n : ℝ) ↔ n ∈ ({1, 2, 4, 8} : Finset ℕ)) ∧
    (n ∉ ({1, 2, 4, 8} : Finset ℕ) →
      ((n : ℝ) ^ 2 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 4) ≤ kszLambda n n n ∧
        √(n : ℝ) < ((n : ℝ) ^ 2 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 4)) := by
  have hiff : kszLambda n n n = √(n : ℝ) ↔ n ∈ ({1, 2, 4, 8} : Finset ℕ) := by
    rw [kszLambda_diag_eq_sqrt_iff_isHadamardOrder_and_le_hurwitzRadon hn hn]
    refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun hmem ↦ ⟨isHadamardOrder_of_mem_one_two_four_eight hmem, ?_⟩⟩
    · have heq := (TauCeti.radonHurwitz_eq_self_iff hn.ne').mp
        (le_antisymm (TauCeti.radonHurwitz_le_self n) hle)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using heq
    · have hmem' : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
      exact ((TauCeti.radonHurwitz_eq_self_iff hn.ne').mpr hmem').ge
  refine ⟨hiff, fun hnot ↦ ?_⟩
  have hne : kszLambda n n n ≠ √(n : ℝ) := fun hEq ↦ hnot (hiff.mp hEq)
  refine ⟨(kszLambda_diag_eq_sqrt_or_ge_fourth_root_gap hn hn).resolve_left hne, ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [sqrt_eq_sq_rpow_quarter hn_pos.le]
  refine Real.rpow_lt_rpow (sq_nonneg _) ?_ (by norm_num)
  have h2_pos : 0 < 2 / (n : ℝ) := div_pos two_pos hn_pos
  linarith

/-- Exact equality and discrete gap for square trilinear Hilbertian KSZ constants ($r, n > 0$):
$K_{r, n} = 1 \iff (\mathrm{IsHadamardOrder}\ n \wedge r \le \rho(n))$, and every unimodular
trilinear form $A$ on $\ell_2^r \times \ell_2^n \times \ell_2^n$ with $\|A\| > \sqrt{n}$ satisfies
$\|A\| / \sqrt{n} \ge (1 + 2 / n^3)^{1/4}$. -/
theorem main_theorem_A_i {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    (kszKDiag r n = 1 ↔ IsHadamardOrder n ∧ r ≤ TauCeti.radonHurwitz n) ∧
    ∀ A : TrilinearForm r n n, IsUnimodularTrilinearForm A → √(n : ℝ) < ‖A‖ →
      (1 + 2 / (n : ℝ) ^ 3) ^ ((1 : ℝ) / 4) ≤ ‖A‖ / √(n : ℝ) := by
  refine ⟨kszKDiag_eq_one_iff hr hn, fun A hA hlt ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgap := (norm_eq_sqrt_or_ge_fourth_root_gap hr hn hA).resolve_left hlt.ne'
  have hdiv := div_le_div_of_nonneg_right hgap (Real.sqrt_nonneg (n : ℝ))
  have hquot : ((n : ℝ) ^ 2 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 4) / √(n : ℝ) =
      (1 + 2 / (n : ℝ) ^ 3) ^ ((1 : ℝ) / 4) := by
    rw [sqrt_eq_sq_rpow_quarter hn_pos.le, ← Real.div_rpow (by positivity) (sq_nonneg _)]
    congr 1; field_simp [hn_pos.ne']
  rwa [hquot] at hdiv

end DiscreteSpectralGap

/-! ### 4. Exact rectangular construction and Hadamard-row specialization -/

section ExactRectangularConstruction

/-- Exact rectangular construction: for $r, m > 0$ with $m \le n$, if $n$ is a Hadamard order and
$r \le \rho(n)$, then $\Lambda(r, m, n) = \sqrt{n}$. -/
theorem kszLambda_eq_sqrt_of_isHadamardOrder {r m n : ℕ} (hr : 0 < r) (hm : 0 < m)
    (hmn : m ≤ n) (hH : IsHadamardOrder n) (hrho : r ≤ TauCeti.radonHurwitz n) :
    kszLambda r m n = √(n : ℝ) := by
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  obtain ⟨S, hSsign, hSrel⟩ :=
    (exists_square_signMatrices_iff_isHadamardOrder_and_le_hurwitzRadon hr hn).mpr ⟨hH, hrho⟩
  let M : Fin r → Matrix (Fin m) (Fin n) ℝ := fun i ↦ (S i).submatrix (Fin.castLE hmn) id
  refine (kszLambda_eq_sqrt_iff_exists_signMatrices hr hm).mpr
    ⟨M, fun i ↦ (hSsign i).submatrix (Fin.castLE hmn) id, fun i j ↦ ?_⟩
  ext a b
  have hab := congrFun (congrFun (hSrel i j) (Fin.castLE hmn a)) (Fin.castLE hmn b)
  have hinj : Fin.castLE hmn a = Fin.castLE hmn b ↔ a = b := (Fin.castLE_injective hmn).eq_iff
  simpa [M, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, hinj] using hab

/-- When $n$ is a Hadamard order, viewing the $n$ rows of an $n \times n$ Hadamard matrix as
$1 \times n$ sign matrices yields $\Lambda(n, 1, n) = \sqrt{n}$. -/
theorem kszLambda_n_one_n_eq_sqrt {n : ℕ} (hH : IsHadamardOrder n) :
    kszLambda n 1 n = √(n : ℝ) := by
  obtain ⟨hn, H, hHsign, hHorth⟩ := isHadamardOrder_iff_exists_real_signMatrix.mp hH
  let M : Fin n → Matrix (Fin 1) (Fin n) ℝ := fun i ↦ Matrix.of fun _ k ↦ H i k
  refine (kszLambda_eq_sqrt_iff_exists_signMatrices hn Nat.zero_lt_one).mpr
    ⟨M, fun i ↦ isSignMatrix_iff.mpr fun _ k ↦ isSignMatrix_iff.mp hHsign i k, fun i j ↦ ?_⟩
  ext a b; fin_cases a; fin_cases b
  have hij := congrFun (congrFun hHorth i) j; have hji := congrFun (congrFun hHorth j) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at hij hji ⊢
  simp only [M, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [hij, hji]
  by_cases h : i = j
  · subst h; simp; ring
  · simp [h, Ne.symm h]

end ExactRectangularConstruction

/-! ### 5. Additive semigroup gaps and Hadamard-order approximation -/

section HadamardOrderApproximation

private theorem exists_pos_step_of_irrational {θ : ℝ} (hirr : Irrational θ) {M : ℕ}
    (hM : 2 ≤ M) :
    ∃ (u₀ : ℕ) (p₀ : ℤ) (δ : ℝ),
      1 ≤ u₀ ∧ 0 < δ ∧ δ < 1 / (M : ℝ) ∧ (u₀ : ℝ) * θ = (p₀ : ℝ) + δ := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  let bin : Fin (M + 1) → Fin M := fun k ↦
    ⟨⌊(M : ℝ) * Int.fract ((k : ℝ) * θ)⌋₊, by
      have hf_nn : 0 ≤ Int.fract ((k : ℝ) * θ) := Int.fract_nonneg _
      have hf_lt : Int.fract ((k : ℝ) * θ) < 1 := Int.fract_lt_one _
      exact (Nat.floor_lt (mul_nonneg hM_pos.le hf_nn)).mpr (by nlinarith)⟩
  obtain ⟨k₁, k₂, hk_ne, hk_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by simp)
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this k₂ k₁ hk_ne.symm hk_eq.symm (lt_of_le_of_ne (not_lt.mp hlt) hk_ne.symm)
  let d : ℕ := k₂.val - k₁.val
  have hd_pos : 1 ≤ d := by have : k₁.val < k₂.val := hlt; omega
  let f₁ := Int.fract ((k₁ : ℝ) * θ); let f₂ := Int.fract ((k₂ : ℝ) * θ)
  let q : ℤ := ⌊(k₂ : ℝ) * θ⌋ - ⌊(k₁ : ℝ) * θ⌋
  have hd_eq : (d : ℝ) * θ = (q : ℝ) + (f₂ - f₁) := by
    have hk_sub : (d : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := by simp [d, Nat.cast_sub hlt.le]
    have h1 := Int.floor_add_fract ((k₁ : ℝ) * θ); have h2 := Int.floor_add_fract ((k₂ : ℝ) * θ)
    rw [hk_sub, sub_mul]; push_cast [q]; linarith
  have hf_diff_ne : f₂ - f₁ ≠ 0 := by
    intro h0; rw [h0, add_zero, mul_comm] at hd_eq
    have hd_ne : ((d : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : (d : ℤ) ≠ 0)
    exact hirr.ne_rational q d (eq_div_of_mul_eq hd_ne (by simpa using hd_eq))
  have hbin_bounds : ∀ k : Fin (M + 1),
      ((bin k).val : ℝ) ≤ (M : ℝ) * Int.fract ((k : ℝ) * θ) ∧
        (M : ℝ) * Int.fract ((k : ℝ) * θ) < ((bin k).val : ℝ) + 1 := fun k ↦
    ⟨Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg _)), Nat.lt_floor_add_one _⟩
  have hb₁ := hbin_bounds k₁; have hb₂ := hbin_bounds k₂; rw [hk_eq] at hb₁
  have habs_lt : |f₂ - f₁| < 1 / (M : ℝ) := by
    have hlo : (-1 : ℝ) / (M : ℝ) < f₂ - f₁ :=
      (div_lt_iff₀ hM_pos).mpr (by dsimp only [f₁, f₂]; linarith [hb₁.2, hb₂.1])
    have hhi : f₂ - f₁ < 1 / (M : ℝ) :=
      (lt_div_iff₀ hM_pos).mpr (by dsimp only [f₁, f₂]; linarith [hb₁.1, hb₂.2])
    rw [abs_lt]; exact ⟨by linarith [show -(1 / (M : ℝ)) = (-1 : ℝ) / (M : ℝ) by ring], hhi⟩
  rcases lt_or_gt_of_ne hf_diff_ne with hneg | hpos
  · let η : ℝ := f₁ - f₂; have hη_pos : 0 < η := by dsimp [η]; linarith
    have hη_lt : η < 1 / (M : ℝ) := by
      have : |f₂ - f₁| = η := by dsimp [η]; rw [abs_of_neg hneg]; ring
      rwa [← this]
    let L : ℕ := ⌊(1 : ℝ) / η⌋₊
    have hL_ge : 2 ≤ L := by
      have hη_half : η < 1 / 2 :=
        hη_lt.trans_le (one_div_le_one_div_of_le two_pos (by exact_mod_cast hM))
      exact Nat.le_floor (((lt_div_iff₀ hη_pos).mpr (by push_cast; linarith) :
        ((2 : ℕ) : ℝ) < (1 : ℝ) / η)).le
    have hLη_le : (L : ℝ) * η ≤ 1 :=
      (le_div_iff₀ hη_pos).mp (Nat.floor_le (div_nonneg zero_le_one hη_pos.le))
    have hLη_gt : 1 < ((L : ℝ) + 1) * η :=
      (div_lt_iff₀ hη_pos).mp (Nat.lt_floor_add_one ((1 : ℝ) / η))
    have hd_η : (d : ℝ) * θ = (q : ℝ) - η := by dsimp [η]; linarith [hd_eq]
    have hLη_ne : (L : ℝ) * η ≠ 1 := fun h1 ↦ by
      have hLd_eq : θ * (((L : ℤ) * (d : ℤ) : ℤ) : ℝ) = ((L * q - 1 : ℤ) : ℝ) := by
        push_cast; rw [mul_comm θ, mul_assoc (L : ℝ), hd_η]; linarith
      have hLd_ne : (((L : ℤ) * (d : ℤ) : ℤ) : ℝ) ≠ 0 := by
        exact_mod_cast (show ((L : ℤ) * (d : ℤ)) ≠ 0 by positivity)
      exact hirr.ne_rational (L * q - 1) (L * d) (eq_div_of_mul_eq hLd_ne hLd_eq)
    have hLη_lt : (L : ℝ) * η < 1 := lt_of_le_of_ne hLη_le hLη_ne
    refine ⟨L * d, L * q - 1, 1 - (L : ℝ) * η, by nlinarith, by linarith, by linarith, ?_⟩
    push_cast; rw [mul_assoc, hd_η]; ring
  · exact ⟨d, q, f₂ - f₁, hd_pos, hpos, (abs_of_pos hpos) ▸ habs_lt, hd_eq⟩

/-- For positive reals $\alpha, \beta > 0$ with $\alpha / \beta \notin \mathbb{Q}$ and additive
semigroup $\mathcal{S} = \{u \alpha + v \beta : u, v \in \mathbb{N}\}$, the forward gap
$\inf \{s - x : s \in \mathcal{S}, s \ge x\}$ tends to $0$ as $x \to \infty$. -/
theorem tendsto_sInf_semigroup_gaps {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hirr : Irrational (α / β)) :
    Filter.Tendsto
      (fun x : ℝ ↦ sInf ((fun s ↦ s - x) ''
        {s : ℝ | (∃ u v : ℕ, s = (u : ℝ) * α + (v : ℝ) * β) ∧ x ≤ s}))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let M : ℕ := max 2 (⌊β / ε⌋₊ + 1)
  have hM_gt : β / ε < (M : ℝ) :=
    (Nat.lt_floor_add_one (β / ε)).trans_le (by exact_mod_cast le_max_right 2 (⌊β / ε⌋₊ + 1))
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by have := le_max_left 2 (⌊β / ε⌋₊ + 1); omega)
  have hβ_div_M : β / (M : ℝ) < ε :=
    (div_lt_iff₀ hM_pos).mpr (by have := (div_lt_iff₀ hε).mp hM_gt; linarith)
  obtain ⟨u₀, p₀, δ, _, hδ_pos, hδ_lt, hu₀_eq⟩ :=
    exists_pos_step_of_irrational hirr (le_max_left 2 (⌊β / ε⌋₊ + 1))
  have hδβ_lt : δ * β < ε := by
    have h1 : δ * β < (1 / (M : ℝ)) * β := mul_lt_mul_of_pos_right hδ_lt hβ
    rw [one_div_mul_eq_div] at h1; exact h1.trans hβ_div_M
  have hu₀α : (u₀ : ℝ) * α = (p₀ : ℝ) * β + δ * β := by
    have hmul : ((u₀ : ℝ) * (α / β)) * β = ((p₀ : ℝ) + δ) * β := congrArg (· * β) hu₀_eq
    rwa [mul_assoc, div_mul_cancel₀ α hβ.ne', add_mul] at hmul
  let J : ℕ := ⌈(1 : ℝ) / δ⌉₊
  refine ⟨((J * u₀ : ℕ) : ℝ) * α, fun x hx ↦ ?_⟩
  let D : Set ℝ := (fun s ↦ s - x) ''
    {s : ℝ | (∃ u v : ℕ, s = (u : ℝ) * α + (v : ℝ) * β) ∧ x ≤ s}
  have hbdd : BddBelow D := ⟨0, by rintro _ ⟨s, ⟨_, hxs⟩, rfl⟩; linarith⟩
  let q : ℤ := ⌊x / β⌋; let t : ℝ := Int.fract (x / β)
  have ht_nn : 0 ≤ t := Int.fract_nonneg _; have ht_lt1 : t < 1 := Int.fract_lt_one _
  have hx_decomp : x = (q : ℝ) * β + t * β := by
    have h : ((q : ℝ) + t) * β = (x / β) * β := congrArg (· * β) (Int.floor_add_fract (x / β))
    rw [div_mul_cancel₀ x hβ.ne', add_mul] at h; exact h.symm
  let j : ℕ := ⌈t / δ⌉₊
  have hj_le_J : j ≤ J := Nat.ceil_mono ((div_le_div_iff_of_pos_right hδ_pos).mpr ht_lt1.le)
  have ht_le_jδ : t ≤ (j : ℝ) * δ := (div_le_iff₀ hδ_pos).mp (Nat.le_ceil (t / δ))
  have hjδ_lt : (j : ℝ) * δ < t + δ := by
    have hlt : (j : ℝ) < t / δ + 1 := Nat.ceil_lt_add_one (div_nonneg ht_nn hδ_pos.le)
    have heq : t / δ + 1 = (t + δ) / δ := by rw [add_div, div_self hδ_pos.ne']
    exact (lt_div_iff₀ hδ_pos).mp (hlt.trans_eq heq)
  let w : ℤ := q - (j : ℤ) * p₀; let s : ℝ := ((j * u₀ : ℕ) : ℝ) * α + (w : ℝ) * β
  have hs_eq : s = x + ((j : ℝ) * δ - t) * β := by
    dsimp only [s, w]; push_cast; rw [mul_assoc (j : ℝ) (u₀ : ℝ) α, hu₀α]
    linarith [hx_decomp]
  have hju_le : ((j * u₀ : ℕ) : ℝ) * α ≤ x :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right u₀ hj_le_J) hα.le).trans hx
  have hη_nn : 0 ≤ ((j : ℝ) * δ - t) * β := mul_nonneg (by linarith) hβ.le
  have hw_nn : 0 ≤ w := by
    have hwβ_nn : 0 ≤ (w : ℝ) * β := by linarith [hs_eq]
    exact_mod_cast nonneg_of_mul_nonneg_left hwβ_nn hβ
  let v : ℕ := w.toNat
  have hv_cast : (v : ℝ) = (w : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hw_nn
  have hs_mem : s - x ∈ D :=
    ⟨s, ⟨⟨j * u₀, v, by dsimp only [s]; rw [hv_cast]⟩, by linarith [hs_eq]⟩, rfl⟩
  have hsInf_nn : 0 ≤ sInf D :=
    le_csInf ⟨s - x, hs_mem⟩ (by rintro _ ⟨s', ⟨_, hx'⟩, rfl⟩; linarith)
  have hsInf_lt : sInf D < ε := by
    refine (csInf_le hbdd hs_mem).trans_lt ?_
    have : ((j : ℝ) * δ - t) * β < δ * β := mul_lt_mul_of_pos_right (by linarith) hβ
    linarith [hs_eq]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsInf_nn]; exact hsInf_lt

private theorem irrational_log_four_div_log_twelve :
    Irrational (Real.log 4 / Real.log 12) := by
  rintro ⟨q, hq⟩
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have hq_rat_pos : 0 < q := Rat.cast_pos.mp (by rw [hq]; positivity)
  let a : ℕ := q.num.toNat; let b : ℕ := q.den
  have ha_pos : 0 < a := Int.lt_toNat.mpr (Rat.num_pos.mpr hq_rat_pos)
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hq_eq : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [← q.num_div_den, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]; congr 1
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_pos.mpr hq_rat_pos).le).symm
  have hmul : (b : ℝ) * Real.log 4 = (a : ℝ) * Real.log 12 := by
    have h1 := (div_eq_div_iff hb_ne hlog12.ne').mp (hq_eq ▸ hq); linarith
  have hpow_real : (4 : ℝ) ^ b = (12 : ℝ) ^ a :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
      (by rw [Real.log_pow, Real.log_pow, hmul])
  have hpow_nat : 4 ^ b = 12 ^ a := by exact_mod_cast hpow_real
  have hdvd12 : 3 ∣ 12 ^ a := (dvd_pow_self 3 ha_pos.ne').trans (pow_dvd_pow_of_dvd (by decide) a)
  have hdvd4 : 3 ∣ 4 := Nat.Prime.dvd_of_dvd_pow (by decide) (hpow_nat ▸ hdvd12)
  omega

/-- Relative approximation by Hadamard orders: for any sequence of positive reals $x_n \to \infty$,
there exist Hadamard orders $h_n \ge x_n$ such that $h_n / x_n \to 1$. -/
theorem exists_isHadamardOrder_tendsto_div_one {x : ℕ → ℝ}
    (hx_pos : ∀ n, 0 < x n) (hx : Filter.Tendsto x Filter.atTop Filter.atTop) :
    ∃ h : ℕ → ℕ, (∀ n, IsHadamardOrder (h n)) ∧ (∀ n, x n ≤ (h n : ℝ)) ∧
      Filter.Tendsto (fun n ↦ (h n : ℝ) / x n) Filter.atTop (nhds 1) := by
  classical
  have hex : ∀ n : ℕ, ∃ k : ℕ, (∃ u v : ℕ, k = 4 ^ u * 12 ^ v) ∧ x n ≤ (k : ℝ) := fun n ↦ by
    let u := ⌈x n⌉₊
    refine ⟨4 ^ u * 12 ^ 0, ⟨u, 0, rfl⟩, ?_⟩
    have hu_le : u ≤ 4 ^ u * 12 ^ 0 := by simpa using (Nat.lt_pow_self (n := u) (by decide)).le
    exact (Nat.le_ceil (x n)).trans (by exact_mod_cast hu_le)
  let h : ℕ → ℕ := fun n ↦ Nat.find (hex n)
  have hh_spec : ∀ n, (∃ u v : ℕ, h n = 4 ^ u * 12 ^ v) ∧ x n ≤ (h n : ℝ) :=
    fun n ↦ Nat.find_spec (hex n)
  have hh_had : ∀ n, IsHadamardOrder (h n) := fun n ↦ by
    rcases (hh_spec n).1 with ⟨u, v, huv⟩
    rw [huv]; exact isHadamardOrder_four_pow_mul_twelve_pow u v
  have hh_ge : ∀ n, x n ≤ (h n : ℝ) := fun n ↦ (hh_spec n).2
  refine ⟨h, hh_had, hh_ge, ?_⟩
  let g : ℝ → ℝ := fun y ↦ sInf ((fun s ↦ s - y) ''
    {s : ℝ | (∃ u v : ℕ, s = (u : ℝ) * Real.log 4 + (v : ℝ) * Real.log 12) ∧ y ≤ s})
  have hlog_lim : Filter.Tendsto (fun n ↦ g (Real.log (x n))) Filter.atTop (nhds 0) :=
    (tendsto_sInf_semigroup_gaps (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
      irrational_log_four_div_log_twelve).comp (Real.tendsto_log_atTop.comp hx)
  have hdiff_nn : ∀ n, 0 ≤ Real.log (h n : ℝ) - Real.log (x n) := fun n ↦
    sub_nonneg.mpr (Real.log_le_log (hx_pos n) (hh_ge n))
  have hdiff_le : ∀ n, Real.log (h n : ℝ) - Real.log (x n) ≤ g (Real.log (x n)) := fun n ↦ by
    rcases (hh_spec n).1 with ⟨u₀, v₀, huv₀⟩
    have hlog_uv : ∀ u v : ℕ,
        Real.log ((4 ^ u * 12 ^ v : ℕ) : ℝ) = (u : ℝ) * Real.log 4 + (v : ℝ) * Real.log 12 :=
      fun u v ↦ by
        push_cast; rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hne : ((fun s ↦ s - Real.log (x n)) ''
        {s : ℝ | (∃ u v : ℕ, s = (u : ℝ) * Real.log 4 + (v : ℝ) * Real.log 12) ∧
          Real.log (x n) ≤ s}).Nonempty :=
      ⟨Real.log (h n : ℝ) - Real.log (x n), Real.log (h n : ℝ),
        ⟨⟨u₀, v₀, by rw [huv₀, hlog_uv]⟩, Real.log_le_log (hx_pos n) (hh_ge n)⟩, rfl⟩
    refine le_csInf hne ?_; rintro _ ⟨s, ⟨⟨u, v, rfl⟩, hle_s⟩, rfl⟩
    rw [← hlog_uv u v] at hle_s ⊢
    have hx_le_k : x n ≤ ((4 ^ u * 12 ^ v : ℕ) : ℝ) :=
      (Real.log_le_log_iff (hx_pos n) (by positivity)).mp hle_s
    have hh_le_k : h n ≤ 4 ^ u * 12 ^ v := Nat.find_min' (hex n) ⟨⟨u, v, rfl⟩, hx_le_k⟩
    have hlog_le : Real.log (h n : ℝ) ≤ Real.log ((4 ^ u * 12 ^ v : ℕ) : ℝ) :=
      Real.log_le_log (lt_of_lt_of_le (hx_pos n) (hh_ge n)) (by exact_mod_cast hh_le_k)
    linarith
  have hlog_div_lim : Filter.Tendsto (fun n ↦ Real.log (h n : ℝ) - Real.log (x n))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlog_lim hdiff_nn hdiff_le
  have hexp_lim : Filter.Tendsto (fun n ↦ Real.exp (Real.log (h n : ℝ) - Real.log (x n)))
      Filter.atTop (nhds 1) := by
    have h1 := (Real.continuous_exp.tendsto 0).comp hlog_div_lim; rwa [Real.exp_zero] at h1
  refine hexp_lim.congr fun n ↦ ?_
  rw [Real.exp_sub, Real.exp_log (lt_of_lt_of_le (hx_pos n) (hh_ge n)), Real.exp_log (hx_pos n)]

/-- Approximation by Hadamard orders with prescribed Hurwitz--Radon growth: if $a_n \in \mathbb{N}$
satisfies $n / 2^{a_n} \to \infty$, then there exist Hadamard orders $t_n \ge n$ with
$t_n / n \to 1$ and $\rho(t_n) \ge 2 a_n$ for all $n$. -/
theorem exists_isHadamardOrder_ge_and_hurwitzRadon_ge {a : ℕ → ℕ}
    (ha : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 : ℝ) ^ (a n)) Filter.atTop Filter.atTop) :
    ∃ t : ℕ → ℕ, (∀ n, IsHadamardOrder (t n)) ∧ (∀ n, n ≤ t n) ∧
      Filter.Tendsto (fun n : ℕ ↦ (t n : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) ∧
      ∀ n, 2 * a n ≤ TauCeti.radonHurwitz (t n) := by
  let x : ℕ → ℝ := fun n ↦ if n = 0 then 1 else (n : ℝ) / (2 : ℝ) ^ (a n)
  have hx_pos : ∀ n, 0 < x n := fun n ↦ by
    dsimp [x]; split_ifs with hn
    · exact zero_lt_one
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn); positivity
  have hx_lim : Filter.Tendsto x Filter.atTop Filter.atTop := by
    refine ha.congr' ?_; filter_upwards [Filter.eventually_ne_atTop 0] with n hn; simp [x, hn]
  obtain ⟨h, hh_had, hh_ge, hh_lim⟩ := exists_isHadamardOrder_tendsto_div_one hx_pos hx_lim
  let t : ℕ → ℕ := fun n ↦ 2 ^ (a n) * h n
  refine ⟨t, fun n ↦ (isHadamardOrder_two_pow (a n)).mul (hh_had n), fun n ↦ ?_, ?_, fun n ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.zero_le _
    · have hle : (n : ℝ) / (2 : ℝ) ^ (a n) ≤ (h n : ℝ) := by simpa [x, hn.ne'] using hh_ge n
      have hreal : (n : ℝ) ≤ (t n : ℝ) := by
        dsimp [t]; push_cast
        exact ((div_le_iff₀ (by positivity)).mp hle).trans_eq (mul_comm _ _)
      exact_mod_cast hreal
  · refine hh_lim.congr' ?_; filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    have hpow_ne : ((2 : ℝ) ^ (a n)) ≠ 0 := by positivity
    dsimp [t, x]; simp only [hn, ↓reduceIte]; push_cast; field_simp [hpow_ne]
  · obtain ⟨k, u, hu, hhu⟩ := Nat.exists_eq_two_pow_mul_odd (hh_had n).pos.ne'
    let v := a n + k
    have ht_eq : t n = 2 ^ (4 * (v / 4) + v % 4) * u := by
      dsimp [t, v]; rw [Nat.div_add_mod, pow_add, mul_assoc, hhu]
    have hmod : v % 4 < 4 := Nat.mod_lt v (by decide)
    rw [ht_eq, radonHurwitz_eq_of_two_pow_mul_odd hmod hu]
    have hdiv : v = 4 * (v / 4) + v % 4 := (Nat.div_add_mod v 4).symm
    have hpow : 2 * (v % 4) ≤ 2 ^ (v % 4) := by interval_cases v % 4 <;> decide
    have hv_ge : a n ≤ v := Nat.le_add_right _ _
    omega

private theorem tendsto_div_two_pow_atTop_of_eventually_le {a : ℕ → ℕ} {c : ℝ}
    (hc2 : c < 2)
    (ha_le : ∀ᶠ n : ℕ in Filter.atTop, (a n : ℝ) ≤ (c / 2) * Real.logb 2 (n : ℝ) + 1) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 : ℝ) ^ (a n)) Filter.atTop Filter.atTop := by
  have hrpow_lim : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ) ^ (1 - c / 2))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_rpow_atTop (by linarith : 0 < 1 - c / 2)).comp tendsto_natCast_atTop_atTop)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hrpow_lim
  filter_upwards [ha_le, Filter.eventually_ge_atTop 1] with n han hn1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2pow_le : (2 : ℝ) ^ (a n) ≤ 2 * (n : ℝ) ^ (c / 2) := by
    calc (2 : ℝ) ^ (a n) = (2 : ℝ) ^ (a n : ℝ) := (Real.rpow_natCast 2 (a n)).symm
      _ ≤ (2 : ℝ) ^ ((c / 2) * Real.logb 2 (n : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) han
      _ = 2 * ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (c / 2) := by
          rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm (c / 2), Real.rpow_mul two_pos.le,
            mul_comm]
      _ = 2 * (n : ℝ) ^ (c / 2) := by rw [Real.rpow_logb two_pos (by norm_num) hn_pos]
  calc (1 / 2 : ℝ) * (n : ℝ) ^ (1 - c / 2)
      = (n : ℝ) / (2 * (n : ℝ) ^ (c / 2)) := by
          rw [Real.rpow_sub hn_pos, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos hn_pos (c / 2)).ne']
    _ ≤ (n : ℝ) / (2 : ℝ) ^ (a n) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity) h2pow_le

/-- Logarithmic Hurwitz--Radon approximation: for every $0 < c < 2$, there exists a sequence of
Hadamard orders $t_n \ge n$ such that $t_n / n \to 1$ and $\rho(t_n) \ge c \log_2 n$ eventually
(in fact for all $n$). -/
theorem exists_isHadamardOrder_hurwitzRadon_ge_logb {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    ∃ t : ℕ → ℕ, (∀ n, IsHadamardOrder (t n)) ∧ (∀ n, n ≤ t n) ∧
      Filter.Tendsto (fun n : ℕ ↦ (t n : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) ∧
      ∀ᶠ n : ℕ in Filter.atTop, c * Real.logb 2 (n : ℝ) ≤ (TauCeti.radonHurwitz (t n) : ℝ) := by
  let a : ℕ → ℕ := fun n ↦ ⌈(c / 2) * Real.logb 2 (n : ℝ)⌉₊
  have ha_ev : ∀ᶠ n : ℕ in Filter.atTop, (a n : ℝ) ≤ (c / 2) * Real.logb 2 (n : ℝ) + 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
    exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hc0]) hlog_nn)).le
  obtain ⟨t, ht_had, ht_ge, ht_lim, ht_rho⟩ :=
    exists_isHadamardOrder_ge_and_hurwitzRadon_ge
      (tendsto_div_two_pow_atTop_of_eventually_le hc2 ha_ev)
  refine ⟨t, ht_had, ht_ge, ht_lim, Filter.Eventually.of_forall fun n : ℕ ↦ ?_⟩
  have hceil : (c / 2) * Real.logb 2 (n : ℝ) ≤ (a n : ℝ) := Nat.le_ceil _
  have hrho_real : 2 * (a n : ℝ) ≤ (TauCeti.radonHurwitz (t n) : ℝ) := by exact_mod_cast ht_rho n
  linarith

end HadamardOrderApproximation

/-! ### 6. Subcritical asymptotic construction and Main Theorem A(ii) -/

section SubcriticalAsymptotic

private theorem sum_fin_eq_sum_castLE {n t : ℕ} (hnt : n ≤ t) (f : Fin t → ℝ)
    (hf : ∀ k : Fin t, ¬ k.val < n → f k = 0) :
    (∑ k : Fin t, f k) = ∑ l : Fin n, f (Fin.castLE hnt l) := by
  have hsub : (∑ k : Fin t, f k) = ∑ k ∈ Finset.univ.image (Fin.castLE hnt), f k :=
    (Finset.sum_subset (Finset.subset_univ _) fun k _ hnot ↦
      hf k fun hk_lt ↦ hnot (Finset.mem_image.mpr ⟨⟨k.val, hk_lt⟩, Finset.mem_univ _, rfl⟩)).symm
  rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hnt h)]

private theorem prod_norm_trilinearArgs' {r m n : ℕ} (x : EuclideanSpace ℝ (Fin r))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    (∏ k : Fin 3, ‖trilinearArgs x y z k‖) = ‖x‖ * ‖y‖ * ‖z‖ := by
  rw [Fin.prod_univ_three]
  change ‖(trilinearArgs x y z 0 : EuclideanSpace ℝ (Fin r))‖ *
      ‖(trilinearArgs x y z 1 : EuclideanSpace ℝ (Fin m))‖ *
      ‖(trilinearArgs x y z 2 : EuclideanSpace ℝ (Fin n))‖ = _
  rw [trilinearArgs_zero, trilinearArgs_one, trilinearArgs_two]; rfl

private theorem exists_isUnimodularTrilinearForm_norm_le_sqrt_of_isHadamardOrder
    {r m n t : ℕ} (hr : 0 < r) (hm : 0 < m) (hmn : m ≤ n) (hnt : n ≤ t)
    (ht : IsHadamardOrder t) (hrho : r ≤ TauCeti.radonHurwitz t) :
    ∃ A : TrilinearForm r m n,
      IsUnimodularTrilinearForm A ∧ √(n : ℝ) ≤ ‖A‖ ∧ ‖A‖ ≤ √(t : ℝ) := by
  obtain ⟨S, hSsign, hSrel⟩ := (kszLambda_eq_sqrt_iff_exists_signMatrices hr hm).mp
    (kszLambda_eq_sqrt_of_isHadamardOrder hr hm (hmn.trans hnt) ht hrho)
  let B : TrilinearForm r m t := trilinearFormOfSlices S
  have hB_uni : IsUnimodularTrilinearForm B :=
    isUnimodularTrilinearForm_trilinearFormOfSlices.mpr hSsign
  have hB_norm : ‖B‖ = √(t : ℝ) :=
    (norm_eq_sqrt_iff_slice_relations hr hm hB_uni).mpr fun i j ↦ by simpa [B] using hSrel i j
  let M : Fin r → Matrix (Fin m) (Fin n) ℝ := fun i ↦ (S i).submatrix id (Fin.castLE hnt)
  let A : TrilinearForm r m n := trilinearFormOfSlices M
  have hA_uni : IsUnimodularTrilinearForm A :=
    isUnimodularTrilinearForm_trilinearFormOfSlices.mpr fun i ↦
      (hSsign i).submatrix id (Fin.castLE hnt)
  refine ⟨A, hA_uni, sqrt_le_norm_of_isUnimodularTrilinearForm hr hm hA_uni, ?_⟩
  refine A.opNorm_le_bound (Real.sqrt_nonneg _) (forall_trilinearArgs.mpr fun x y z ↦ ?_)
  let z' : EuclideanSpace ℝ (Fin t) :=
    WithLp.toLp 2 (fun k : Fin t ↦ if hk : k.val < n then z.ofLp ⟨k.val, hk⟩ else 0)
  have hz'_norm : ‖z'‖ = ‖z‖ := by
    have hsq : ‖z'‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        sum_fin_eq_sum_castLE hnt _ (fun k hk ↦ by simp [z', hk])]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [z', l.isLt]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have heval : A (trilinearArgs x y z) = B (trilinearArgs x y z') := by
    dsimp only [A, B]; rw [trilinearFormOfSlices_trilinearArgs, trilinearFormOfSlices_trilinearArgs]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_fin_eq_sum_castLE hnt _ (fun k hk ↦ by simp [z', hk])]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [M, z', l.isLt]
  have hB_le := B.le_opNorm (trilinearArgs x y z')
  rw [prod_norm_trilinearArgs'] at hB_le ⊢
  rwa [← heval, hB_norm, hz'_norm] at hB_le

private theorem exists_between_limsup_two {u : ℕ → ℝ}
    (hlim : Filter.limsup (fun n : ℕ ↦ (u n : EReal)) Filter.atTop < 2) :
    ∃ c : ℝ, 0 < c ∧ c < 2 ∧ ∀ᶠ n : ℕ in Filter.atTop, u n < c := by
  have hchoose : ∀ L : EReal, L < 2 → ∃ c : ℝ, 0 < c ∧ c < 2 ∧ L < (c : EReal) := by
    intro L hL; cases L using EReal.rec with
    | bot => exact ⟨1, zero_lt_one, by norm_num, EReal.bot_lt_coe 1⟩
    | coe l =>
      have hl2 : l < 2 := EReal.coe_lt_coe_iff.mp hL
      refine ⟨max 1 ((l + 2) / 2), by positivity, max_lt (by norm_num) (by linarith), ?_⟩
      exact EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le (by linarith) (le_max_right 1 _))
    | top => exact absurd hL not_top_lt
  obtain ⟨c, hc0, hc2, hLc⟩ := hchoose _ hlim
  refine ⟨c, hc0, hc2, ?_⟩
  filter_upwards [Filter.eventually_lt_of_limsup_lt hLc] with n hn
  exact EReal.coe_lt_coe_iff.mp hn

/-- Subcritical asymptotic construction below $2 \log_2 n$: if $r_n > 0$ and $1 \le m_n \le n$ for
all $n \ge 1$, and $\limsup_{n \to \infty} r_n / \log_2 n < 2$ in $\overline{\mathbb{R}}$, then
$\Lambda(r_n, m_n, n) / \sqrt{n} \to 1$ (equivalently $K(r_n, m_n, n) \to 1$), witnessed by a
sequence of unimodular trilinear forms $A_n$ satisfying $\sqrt{n} \le \|A_n\|$ ($n \ge 1$) and
$\|A_n\| / \sqrt{n} \to 1$. -/
theorem subcritical_asymptotic_construction
    {r m : ℕ → ℕ} (hr : ∀ n, 1 ≤ n → 0 < r n) (hm : ∀ n, 1 ≤ n → 1 ≤ m n ∧ m n ≤ n)
    (hlim : Filter.limsup (fun n : ℕ ↦ (((r n : ℝ) / Real.logb 2 (n : ℝ)) : EReal))
      Filter.atTop < 2) :
    Filter.Tendsto (fun n : ℕ ↦ kszLambda (r n) (m n) n / √(n : ℝ)) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n : ℕ ↦ kszK (r n) (m n) n) Filter.atTop (nhds 1) ∧
    ∃ A : ∀ n : ℕ, TrilinearForm (r n) (m n) n,
      (∀ n : ℕ, IsUnimodularTrilinearForm (A n)) ∧
      (∀ n : ℕ, 1 ≤ n → √(n : ℝ) ≤ ‖A n‖) ∧
      Filter.Tendsto (fun n : ℕ ↦ ‖A n‖ / √(n : ℝ)) Filter.atTop (nhds 1) := by
  classical
  obtain ⟨c, _, hc2, hev_c⟩ := exists_between_limsup_two hlim
  let a : ℕ → ℕ := fun n ↦ (r n + 1) / 2
  have ha_ev : ∀ᶠ n : ℕ in Filter.atTop, (a n : ℝ) ≤ (c / 2) * Real.logb 2 (n : ℝ) + 1 := by
    filter_upwards [hev_c, Filter.eventually_ge_atTop 2] with n hrc hn2
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hrn_lt : (r n : ℝ) < c * Real.logb 2 (n : ℝ) := (div_lt_iff₀ hlog_pos).mp hrc
    have han_real : 2 * (a n : ℝ) ≤ (r n : ℝ) + 1 := by exact_mod_cast Nat.mul_div_le (r n + 1) 2
    linarith
  obtain ⟨t, ht_had, ht_ge, ht_lim, ht_rho⟩ :=
    exists_isHadamardOrder_ge_and_hurwitzRadon_ge
      (tendsto_div_two_pow_atTop_of_eventually_le hc2 ha_ev)
  have hexA : ∀ n : ℕ, ∃ B : TrilinearForm (r n) (m n) n,
      IsUnimodularTrilinearForm B ∧ (1 ≤ n → √(n : ℝ) ≤ ‖B‖ ∧ ‖B‖ ≤ √(t n : ℝ)) := fun n ↦ by
    by_cases hn1 : 1 ≤ n
    · have hrho_n : r n ≤ TauCeti.radonHurwitz (t n) :=
        (show r n ≤ 2 * a n by dsimp [a]; omega).trans (ht_rho n)
      obtain ⟨B, hB_uni, hB_lo, hB_hi⟩ :=
        exists_isUnimodularTrilinearForm_norm_le_sqrt_of_isHadamardOrder
          (hr n hn1) (hm n hn1).1 (hm n hn1).2 (ht_ge n) (ht_had n) hrho_n
      exact ⟨B, hB_uni, fun _ ↦ ⟨hB_lo, hB_hi⟩⟩
    · obtain ⟨B, hB_uni, _⟩ := exists_isUnimodularTrilinearForm_norm_eq_kszLambda (r n) (m n) n
      exact ⟨B, hB_uni, fun h ↦ absurd h hn1⟩
  choose A hA_uni hA_bounds using hexA
  have hsqrt_lim : Filter.Tendsto (fun n : ℕ ↦ √((t n : ℝ) / (n : ℝ))) Filter.atTop (nhds 1) := by
    have h1 := (Real.continuous_sqrt.tendsto 1).comp ht_lim; rwa [Real.sqrt_one] at h1
  have hA_div_lim : Filter.Tendsto (fun n : ℕ ↦ ‖A n‖ / √(n : ℝ)) Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_lim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      exact (one_le_div (Real.sqrt_pos.mpr hn_pos)).mpr (hA_bounds n hn1).1
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      rw [Real.sqrt_div (Nat.cast_nonneg (t n))]
      exact div_le_div_of_nonneg_right (hA_bounds n hn1).2 (Real.sqrt_nonneg _)
  have hlam_div_lim : Filter.Tendsto (fun n : ℕ ↦ kszLambda (r n) (m n) n / √(n : ℝ))
      Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA_div_lim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      exact (one_le_div (Real.sqrt_pos.mpr hn_pos)).mpr (sqrt_le_kszLambda (hr n hn1) (hm n hn1).1)
    · filter_upwards [Filter.eventually_ge_atTop 1] with n _
      exact div_le_div_of_nonneg_right (kszLambda_le_norm (hA_uni n)) (Real.sqrt_nonneg _)
  exact ⟨hlam_div_lim, hlam_div_lim.congr fun n ↦ (kszK_def (r n) (m n) n).symm,
    A, hA_uni, fun n hn1 ↦ (hA_bounds n hn1).1, hA_div_lim⟩

/-- Under the subcritical assumptions $r_n > 0$, $1 \le m_n \le n$ ($n \ge 1$), and
$\limsup_{n \to \infty} r_n / \log_2 n < 2$, for every $\varepsilon > 0$ and all sufficiently large
$n$ there exists a unimodular trilinear form $A$ on $\ell_2^{r_n} \times \ell_2^{m_n} \times
\ell_2^n$ satisfying $\|A\| \le (1 + \varepsilon) \max\{\sqrt{r_n}, \sqrt{m_n}, \sqrt{n}\}$ with
$\max\{\sqrt{r_n}, \sqrt{m_n}, \sqrt{n}\} = \sqrt{n}$. -/
theorem exists_unimodularTrilinearForm_norm_le_one_add_mul_max
    {r m : ℕ → ℕ} (hr : ∀ n, 1 ≤ n → 0 < r n) (hm : ∀ n, 1 ≤ n → 1 ≤ m n ∧ m n ≤ n)
    (hlim : Filter.limsup (fun n : ℕ ↦ (((r n : ℝ) / Real.logb 2 (n : ℝ)) : EReal))
      Filter.atTop < 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ A : TrilinearForm (r n) (m n) n,
      IsUnimodularTrilinearForm A ∧
      ‖A‖ ≤ (1 + ε) * max (√(r n : ℝ)) (max (√(m n : ℝ)) (√(n : ℝ))) ∧
      max (√(r n : ℝ)) (max (√(m n : ℝ)) (√(n : ℝ))) = √(n : ℝ) := by
  obtain ⟨_, _, A, hA_uni, _, hA_lim⟩ := subcritical_asymptotic_construction hr hm hlim
  obtain ⟨c, _, hc2, hev_c⟩ := exists_between_limsup_two hlim
  have hlog_over_id : Filter.Tendsto (fun y : ℝ ↦ Real.log y / y) Filter.atTop (nhds 0) := by
    refine (((tendsto_exp_div_rpow_atTop 1).comp Real.tendsto_log_atTop).inv_tendsto_atTop).congr'
      ?_
    filter_upwards [Filter.eventually_gt_atTop 1] with y hy
    dsimp only [Pi.inv_apply, Function.comp_apply]
    rw [Real.exp_log (zero_lt_one.trans hy), Real.rpow_one, inv_div]
  have hlogb_over_n : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.logb 2 (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto
        (fun n : ℕ ↦ (2 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ))) Filter.atTop (nhds 0) := by
      simpa using (hlog_over_id.comp tendsto_natCast_atTop_atTop).const_mul (2 / Real.log 2)
    exact hmul.congr fun n ↦ by dsimp only [Real.logb]; ring
  have hev_logb : ∀ᶠ n : ℕ in Filter.atTop, 2 * Real.logb 2 (n : ℝ) / (n : ℝ) < 1 :=
    hlogb_over_n.eventually (gt_mem_nhds zero_lt_one)
  have hev_A : ∀ᶠ n : ℕ in Filter.atTop, ‖A n‖ / √(n : ℝ) < 1 + ε :=
    hA_lim.eventually (gt_mem_nhds (by linarith))
  rcases Filter.eventually_atTop.mp
      ((Filter.eventually_ge_atTop 2).and (hev_c.and (hev_logb.and hev_A))) with ⟨N, hN⟩
  refine ⟨N, fun n hnN ↦ ?_⟩
  rcases hN n hnN with ⟨hn2, hrc, hlog_lt, hAn_lt⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hr_le_n : (r n : ℝ) ≤ n := by
    have h1 : (r n : ℝ) < c * Real.logb 2 (n : ℝ) := (div_lt_iff₀ hlog_pos).mp hrc
    have h2 : c * Real.logb 2 (n : ℝ) < 2 * Real.logb 2 (n : ℝ) :=
      mul_lt_mul_of_pos_right hc2 hlog_pos
    have h3 : 2 * Real.logb 2 (n : ℝ) < 1 * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hlog_lt
    linarith
  have hm_le_n : (m n : ℝ) ≤ n := by exact_mod_cast (hm n (by omega)).2
  have hmax_eq : max (√(r n : ℝ)) (max (√(m n : ℝ)) (√(n : ℝ))) = √(n : ℝ) := by
    rw [max_eq_right (Real.sqrt_le_sqrt hm_le_n), max_eq_right (Real.sqrt_le_sqrt hr_le_n)]
  refine ⟨A n, hA_uni n, ?_, hmax_eq⟩
  rw [hmax_eq]; exact ((div_lt_iff₀ (Real.sqrt_pos.mpr hn_pos)).mp hAn_lt).le

/-- Fixed-slope subcritical specialization: for every $0 < c < 2$ and every sequence $m_n$ with
$1 \le m_n \le n$ ($n \ge 1$), $\Lambda(\max(1, \lfloor c \log_2 n \rfloor), m_n, n) / \sqrt{n}
\to 1$. -/
theorem tendsto_kszLambda_floor_logb_div_sqrt {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2)
    {m : ℕ → ℕ} (hm : ∀ n, 1 ≤ n → 1 ≤ m n ∧ m n ≤ n) :
    Filter.Tendsto
      (fun n : ℕ ↦ kszLambda (max 1 ⌊c * Real.logb 2 (n : ℝ)⌋₊) (m n) n / √(n : ℝ))
      Filter.atTop (nhds 1) := by
  let r : ℕ → ℕ := fun n ↦ max 1 ⌊c * Real.logb 2 (n : ℝ)⌋₊
  have hr_pos : ∀ n, 1 ≤ n → 0 < r n := fun n _ ↦ lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hlogb_atTop : Filter.Tendsto (fun n : ℕ ↦ c * Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (c / Real.log 2) * Real.log (n : ℝ))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (div_pos hc0 (Real.log_pos (by norm_num)))
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact h1.congr fun n ↦ by dsimp [Real.logb]; ring
  have hev_le : ∀ᶠ n : ℕ in Filter.atTop,
      (((r n : ℝ) / Real.logb 2 (n : ℝ)) : EReal) ≤ (c : EReal) := by
    filter_upwards [hlogb_atTop.eventually_ge_atTop (1 : ℝ), Filter.eventually_ge_atTop 2]
      with n hge1 hn2
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hfl_ge1 : 1 ≤ ⌊c * Real.logb 2 (n : ℝ)⌋₊ := Nat.le_floor (by simpa using hge1)
    have hr_le : (r n : ℝ) ≤ c * Real.logb 2 (n : ℝ) := by
      dsimp [r]; rw [max_eq_right hfl_ge1]; exact Nat.floor_le (zero_le_one.trans hge1)
    exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hlog_pos).mpr hr_le)
  have hlim_lt : Filter.limsup (fun n : ℕ ↦ (((r n : ℝ) / Real.logb 2 (n : ℝ)) : EReal))
      Filter.atTop < 2 :=
    (Filter.limsup_le_of_le (by isBoundedDefault) hev_le).trans_lt (EReal.coe_lt_coe_iff.mpr hc2)
  exact (subcritical_asymptotic_construction hr_pos hm hlim_lt).1

/-- Subcritical asymptotic optimality of the normalized trilinear KSZ constant: if $0 < \delta < 2$,
and $0 < r_n$, $0 < m_n$, $m_n \le n$, and $r_n \le (2 - \delta) \log_2 n$ hold for all
sufficiently large $n$, then $K(r_n, m_n, n) \to 1$. -/
theorem main_theorem_A_ii {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) {r m : ℕ → ℕ}
    (hr : ∀ᶠ n : ℕ in Filter.atTop, 0 < r n) (hm : ∀ᶠ n : ℕ in Filter.atTop, 0 < m n)
    (hmn : ∀ᶠ n : ℕ in Filter.atTop, m n ≤ n)
    (hrn : ∀ᶠ n : ℕ in Filter.atTop, (r n : ℝ) ≤ (2 - δ) * Real.logb 2 (n : ℝ)) :
    Filter.Tendsto (fun n : ℕ ↦ kszK (r n) (m n) n) Filter.atTop (nhds 1) := by
  obtain ⟨t, ht_had, ht_ge, ht_lim, ht_rho⟩ :=
    exists_isHadamardOrder_hurwitzRadon_ge_logb (c := 2 - δ) (by linarith [hδ2]) (by linarith [hδ0])
  have hsqrt_lim : Filter.Tendsto (fun n : ℕ ↦ √((t n : ℝ) / (n : ℝ))) Filter.atTop (nhds 1) := by
    have h1 := (Real.continuous_sqrt.tendsto 1).comp ht_lim; rwa [Real.sqrt_one] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1, hr, hm] with n hn1 hr_n hm_n
    exact one_le_kszK hr_n hm_n hn1
  · filter_upwards [hr, hm, hmn, hrn, ht_rho] with n hr_n hm_n hmn_n hrn_n hrho_n
    have hrho_nat : r n ≤ TauCeti.radonHurwitz (t n) := by
      exact_mod_cast (hrn_n.trans hrho_n : (r n : ℝ) ≤ (TauCeti.radonHurwitz (t n) : ℝ))
    obtain ⟨A, hA_uni, _, hA_hi⟩ :=
      exists_isUnimodularTrilinearForm_norm_le_sqrt_of_isHadamardOrder
        hr_n hm_n hmn_n (ht_ge n) (ht_had n) hrho_nat
    rw [kszK_def, Real.sqrt_div (Nat.cast_nonneg (t n))]
    exact div_le_div_of_nonneg_right ((kszLambda_le_norm hA_uni).trans hA_hi) (Real.sqrt_nonneg _)

end SubcriticalAsymptotic

end Papers.arxiv_2608_08246
