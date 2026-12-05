module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Durán, Mario Pérez, Juan L.
   Varona, "Zeros of GKP sequences of polynomials", arXiv:2607.06578 (v1),
   https://arxiv.org/abs/2607.06578. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06578.Defs
public import Papers.arxiv_2607_06578.ZerosAndInterlacing
public import Papers.arxiv_2607_06578.OperatorSymmetry

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Dependence on Parameters and Monotonicity of Zeros

Formalizes the remainder of Section 4 (`\label{sec4}`, lines 697–814) of Durán, Pérez, and
Varona: elementary symmetric expansion (`\eqref{dpbg}`, Lemma 4.1 `\label{lrch}`), permutation
invariance for constant `ψ`, deletion recurrence (`\eqref{rrgpl}`), interlacing and monotonicity
of zeros under coordinate perturbations (Theorem 4.2), and counting of zeros in `(-1, 1)` when
finitely many parameters exceed `-u` (Corollaries 4.3 `\label{ptc2}` and 4.4 `\label{ptc3}`).
Operator composition (`\eqref{Omegacdab}`), commutation criteria, and converse permutation
symmetry characterizations are in `Papers.«arxiv-2607.06578».OperatorSymmetry`. The
characterization of eventually constant parameter sequences (`\label{eqp}`) is formalized in
`Papers.«arxiv-2607.06578».EventuallyConstantParams`.

## Main declarations

* `Papers.«arxiv-2607.06578».elemSymmSeq`, `Papers.«arxiv-2607.06578».seqDelete`: elementary
  symmetric polynomial coefficients and sequence index deletion.
* `Papers.«arxiv-2607.06578».gkpSeq_const_psi_eq_sum_elemSymmSeq`,
  `Papers.«arxiv-2607.06578».gkpSeq_const_psi_perm`,
  `Papers.«arxiv-2607.06578».gkpSeq_const_psi_succ_eq_gkpStepOp_seqDelete`: expansion
  `\eqref{dpbg}`, permutation invariance for constant `ψ`, and recurrence `\eqref{rrgpl}`
  (Lemma 4.1).
* `Papers.«arxiv-2607.06578».seqPointUpdate`,
  `Papers.«arxiv-2607.06578».gkpSeq_const_psi_allRealSimpleZeros_interlaces_seqDelete`,
  `Papers.«arxiv-2607.06578».gkpSeq_const_psi_interlaces_pointUpdate`,
  `Papers.«arxiv-2607.06578».gkpSeq_const_psi_nthAscZero_mono`: Theorem 4.2 interlacing and
  monotonicity of ordered real zeros.
* `Papers.«arxiv-2607.06578».gkpSeq_const_psi_allRealSimpleZeros_interlaces_of_abs_lt`,
  `Papers.«arxiv-2607.06578».gkpSeq_const_psi_card_roots_Ioo_ge`: zero-location and counting
  Corollaries 4.3 (`\label{ptc2}`) and 4.4 (`\label{ptc3}`).

## Source correspondence

* `GKP-pol-para-arxiv.tex`:
  - Section 4 (`\label{sec4}`): Lemma 4.1 (`\label{lrch}`), Theorem 4.2, and Corollaries 4.3
    (`\label{ptc2}`) and 4.4 (`\label{ptc3}`).

## Formalization notes

None (see `OperatorSymmetry.lean` and `README.md#formalization-notes` for `\eqref{Omegacdab}`).
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace Papers.arxiv_2607_06578

section ElementarySymmetricAndLemma41

/-- Elementary symmetric polynomial coefficients `Φ_i^n(φ)` defined via
`∏_{k=1}^n (X + C (φ k)) = ∑_{j=0}^n Φ_{n-j}^n(φ) X^j`, i.e., `Φ_i^n(φ)` is the coefficient
of `X^{n - i}` in `∏_{k=1}^n (X + C (φ k))`. -/
def elemSymmSeq (φ : ℕ → ℝ) (n i : ℕ) : ℝ :=
  (∏ k ∈ Icc 1 n, (X + C (φ k))).coeff (n - i)

/-- Definitional unfolding of `elemSymmSeq`. -/
theorem elemSymmSeq_def (φ : ℕ → ℝ) (n i : ℕ) :
    elemSymmSeq φ n i = (∏ k ∈ Icc 1 n, (X + C (φ k))).coeff (n - i) := rfl

private lemma prod_X_add_C_monic (φ : ℕ → ℝ) (S : Finset ℕ) :
    (∏ k ∈ S, (X + C (φ k))).Monic :=
  monic_prod_of_monic S _ fun _ _ ↦ monic_X_add_C _

private lemma prod_X_add_C_natDegree (φ : ℕ → ℝ) (n : ℕ) :
    (∏ k ∈ Icc 1 n, (X + C (φ k))).natDegree = n := by
  have hicc : ∀ m, Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := fun m ↦ by ext k; simp; omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hicc n, prod_insert (by simp), natDegree_mul (X_add_C_ne_zero _)
      (prod_X_add_C_monic φ (Icc 1 n)).ne_zero, natDegree_X_add_C, ih, add_comm]

/-- Base case `elemSymmSeq φ n 0 = 1`. -/
@[simp]
theorem elemSymmSeq_zero (φ : ℕ → ℝ) (n : ℕ) : elemSymmSeq φ n 0 = 1 := by
  rw [elemSymmSeq_def, Nat.sub_zero]; nth_rw 2 [← prod_X_add_C_natDegree φ n]
  exact prod_X_add_C_monic φ (Icc 1 n)

/-- Product expansion `∏_{k=1}^n (X + C (φ k)) = ∑_{j=0}^n C (elemSymmSeq φ n (n - j)) * X ^ j`. -/
theorem prod_X_add_C_eq_sum_elemSymmSeq (φ : ℕ → ℝ) (n : ℕ) :
    ∏ k ∈ Icc 1 n, (X + C (φ k)) =
      ∑ j ∈ range (n + 1), C (elemSymmSeq φ n (n - j)) * X ^ j := by
  set P := ∏ k ∈ Icc 1 n, (X + C (φ k))
  have hdeg : P.natDegree < n + 1 := by rw [prod_X_add_C_natDegree]; omega
  rw [P.as_sum_range' (n + 1) hdeg]; refine sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [← C_mul_X_pow_eq_monomial, elemSymmSeq_def, Nat.sub_sub_self hj_le]

/-- Explicit Finset powerset formula: for `i ≤ n`, `elemSymmSeq φ n i` equals the sum of
`∏ k ∈ s, φ k` over all `i`-element subsets `s ⊆ Icc 1 n`. -/
theorem elemSymmSeq_eq_sum_powersetCard (φ : ℕ → ℝ) {n i : ℕ} (hi : i ≤ n) :
    elemSymmSeq φ n i = ∑ s ∈ (Icc 1 n).powersetCard i, ∏ k ∈ s, φ k := by
  rw [elemSymmSeq_def]; set S := Icc 1 n; have hS_card : S.card = n := by simp [S]
  have hprod : ∏ k ∈ S, (X + C (φ k)) =
      ∑ s ∈ S.powerset, X ^ (n - s.card) * C (∏ k ∈ s, φ k) := by
    rw [prod_add]; refine sum_bij (fun s _ ↦ S \ s) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_powerset.mpr sdiff_subset
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [← Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs₁), heq,
        Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs₂)]
    · intro t ht
      refine ⟨S \ t, mem_powerset.mpr sdiff_subset,
        Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht)⟩
    · intro s hs
      have hsub : s ⊆ S := mem_powerset.mp hs
      have hs_le : s.card ≤ n := hS_card ▸ card_le_card hsub
      rw [prod_const, card_sdiff_of_subset hsub, hS_card, Nat.sub_sub_self hs_le, map_prod]
  rw [hprod]
  change (Polynomial.lcoeff ℝ (n - i)) (∑ s ∈ S.powerset, X ^ (n - s.card) * C (∏ k ∈ s, φ k)) = _
  rw [map_sum, powersetCard_eq_filter, sum_filter]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs_le : s.card ≤ n := hS_card ▸ card_le_card (mem_powerset.mp hs)
  simp only [lcoeff_apply, mul_comm (X ^ (n - s.card)), coeff_C_mul, coeff_X_pow]
  split_ifs with h1 h2 h2
  · simp
  · omega
  · omega
  · simp

/-- Sequence deletion `φ^{\{l\}}` removing the `l`-th term from `φ`. -/
def seqDelete (φ : ℕ → ℝ) (l : ℕ) : ℕ → ℝ :=
  fun i ↦ if i < l then φ i else φ (i + 1)

/-- Definitional unfolding of `seqDelete`. -/
theorem seqDelete_def (φ : ℕ → ℝ) (l : ℕ) :
    seqDelete φ l = fun i ↦ if i < l then φ i else φ (i + 1) := rfl

@[simp]
theorem seqDelete_of_lt (φ : ℕ → ℝ) {l i : ℕ} (hi : i < l) :
    seqDelete φ l i = φ i :=
  ite_eq_left_iff.mpr fun h ↦ absurd hi h

@[simp]
theorem seqDelete_of_ge (φ : ℕ → ℝ) {l i : ℕ} (hi : l ≤ i) :
    seqDelete φ l i = φ (i + 1) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hi)

/-- Private helper: linear map sending `∑_j a_j X^j` to `∑_j a_j s_j^{0, u}`. -/
private def evalGkpZero (u : ℝ) (P : ℝ[X]) : ℝ[X] :=
  P.sum fun j a ↦ C a * gkpSeq (fun _ ↦ 0) (fun _ ↦ u) j

private lemma evalGkpZero_zero (u : ℝ) : evalGkpZero u 0 = 0 := by
  simp [evalGkpZero]

private lemma evalGkpZero_add (u : ℝ) (P Q : ℝ[X]) :
    evalGkpZero u (P + Q) = evalGkpZero u P + evalGkpZero u Q :=
  sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add, add_mul])

private lemma evalGkpZero_C_mul (u c : ℝ) (P : ℝ[X]) :
    evalGkpZero u (C c * P) = C c * evalGkpZero u P := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [mul_add, evalGkpZero_add, evalGkpZero_add, ihP, ihQ, mul_add]
  | monomial n a =>
    rw [C_mul_monomial, evalGkpZero, evalGkpZero,
      sum_monomial_index _ (fun j b ↦ C b * gkpSeq (fun _ ↦ 0) (fun _ ↦ u) j) (by simp),
      sum_monomial_index _ (fun j b ↦ C b * gkpSeq (fun _ ↦ 0) (fun _ ↦ u) j) (by simp),
      map_mul, mul_assoc]

private lemma evalGkpZero_X_mul (u : ℝ) (P : ℝ[X]) :
    evalGkpZero u (X * P) = gkpStepOp 0 u (evalGkpZero u P) := by
  have hgkp_add : ∀ p q : ℝ[X], gkpStepOp 0 u (p + q) = gkpStepOp 0 u p + gkpStepOp 0 u q := by
    intro p q; simp only [gkpStepOp_def, derivative_add]; ring
  have hgkp_smul : ∀ (a : ℝ) (p : ℝ[X]), gkpStepOp 0 u (C a * p) = C a * gkpStepOp 0 u p := by
    intro a p; simp only [gkpStepOp_def, derivative_C_mul]; ring
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [mul_add, evalGkpZero_add, evalGkpZero_add, ihP, ihQ, hgkp_add]
  | monomial n a =>
    have hmul : X * monomial n a = monomial (n + 1) a := by
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, pow_succ']
      ring
    rw [hmul, evalGkpZero, evalGkpZero,
      sum_monomial_index _ (fun j b ↦ C b * gkpSeq (fun _ ↦ 0) (fun _ ↦ u) j) (by simp),
      sum_monomial_index _ (fun j b ↦ C b * gkpSeq (fun _ ↦ 0) (fun _ ↦ u) j) (by simp),
      hgkp_smul, gkpSeq_succ_eq_gkpStepOp]

private lemma evalGkpZero_X_add_C_mul (u c : ℝ) (P : ℝ[X]) :
    evalGkpZero u ((X + C c) * P) = gkpStepOp c u (evalGkpZero u P) := by
  rw [add_mul, evalGkpZero_add, evalGkpZero_X_mul, evalGkpZero_C_mul]
  simp only [gkpStepOp_def, map_zero]
  ring

private lemma evalGkpZero_prod_X_add_C (φ : ℕ → ℝ) (u : ℝ) (n : ℕ) :
    evalGkpZero u (∏ k ∈ Icc 1 n, (X + C (φ k))) = gkpSeq φ (fun _ ↦ u) n := by
  have hicc : ∀ m, Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := fun m ↦ by
    ext k; simp; omega
  induction n with
  | zero =>
    rw [Icc_eq_empty_of_lt zero_lt_one, prod_empty, evalGkpZero, ← map_one C,
      ← monomial_zero_left,
      sum_monomial_index _ (fun j b ↦ C b * gkpSeq (fun _ ↦ 0) (fun _ ↦ u) j) (by simp),
      map_one, gkpSeq_zero, one_mul, gkpSeq_zero]
  | succ n ih =>
    rw [hicc n, prod_insert (by simp), evalGkpZero_X_add_C_mul, ih, gkpSeq_succ_eq_gkpStepOp]

private lemma prod_X_add_C_eq_mul_seqDelete (φ : ℕ → ℝ) {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n + 1) :
    ∏ k ∈ Icc 1 (n + 1), (X + C (φ k)) =
      (X + C (φ l)) * ∏ k ∈ Icc 1 n, (X + C (seqDelete φ l k)) := by
  have hl_mem : l ∈ Icc 1 (n + 1) := mem_Icc.mpr ⟨hl, hln⟩
  rw [← mul_prod_erase (Icc 1 (n + 1)) _ hl_mem]
  congr 1
  refine (prod_bij (fun k _ ↦ if k < l then k else k + 1) ?_ ?_ ?_ ?_).symm
  · intro k hk
    obtain ⟨hk1, hkn⟩ := mem_Icc.mp hk
    rw [mem_erase, mem_Icc]
    split_ifs <;> omega
  · intro k₁ _ k₂ _ heq
    split_ifs at heq <;> omega
  · intro m hm
    rw [mem_erase, mem_Icc] at hm
    obtain ⟨hm_ne, hm1, hmn⟩ := hm
    by_cases hml : m < l
    · refine ⟨m, mem_Icc.mpr ⟨hm1, by omega⟩, ite_eq_left_iff.mpr fun h ↦ absurd hml h⟩
    · refine ⟨m - 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [ite_eq_right_iff.mpr (by omega)]
      omega
  · intro k _
    by_cases hkl : k < l
    · rw [seqDelete_of_lt φ hkl, ite_eq_left_iff.mpr fun h ↦ absurd hkl h]
    · rw [seqDelete_of_ge φ (not_lt.mp hkl), ite_eq_right_iff.mpr fun h ↦ absurd h hkl]

/-- **Lemma 4.1, Part 1** (`\eqref{dpbg}`): when `ψ_i = u` for all `i`, `s_n^{φ, u}` expands in
terms of `s_j^{0, u}` with elementary symmetric polynomial coefficients
`elemSymmSeq φ n (n - j)`. -/
theorem gkpSeq_const_psi_eq_sum_elemSymmSeq (φ : ℕ → ℝ) (u : ℝ) (n : ℕ) :
    gkpSeq φ (fun _ ↦ u) n =
      ∑ j ∈ range (n + 1),
        C (elemSymmSeq φ n (n - j)) * gkpSeq (fun _ ↦ 0) (fun _ ↦ u) j := by
  rw [← evalGkpZero_prod_X_add_C, prod_X_add_C_eq_sum_elemSymmSeq]
  induction range (n + 1) using Finset.induction_on with
  | empty => simp [evalGkpZero_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, evalGkpZero_add, ih]
    congr 1
    rw [evalGkpZero, C_mul_X_pow_eq_monomial,
      sum_monomial_index _ (fun j b ↦ C b * gkpSeq (fun _ ↦ 0) (fun _ ↦ u) j) (by simp)]

/-- **Section 4 (forward permutation invariance)**: when `ψ` is constant (`ψ = fun _ ↦ u`),
`gkpSeq φ (fun _ ↦ u) n` is invariant under every permutation `σ` preserving `Icc 1 n`. -/
theorem gkpSeq_const_psi_perm (φ : ℕ → ℝ) (u : ℝ) {n : ℕ} (σ : Equiv.Perm ℕ)
    (hσ : ∀ k ∈ Icc 1 n, σ k ∈ Icc 1 n) :
    gkpSeq (fun k ↦ φ (σ k)) (fun _ ↦ u) n = gkpSeq φ (fun _ ↦ u) n := by
  rw [← evalGkpZero_prod_X_add_C, ← evalGkpZero_prod_X_add_C]
  have himg : (Icc 1 n).image σ = Icc 1 n :=
    eq_of_subset_of_card_le (image_subset_iff.mpr hσ)
      (by rw [card_image_of_injective _ σ.injective])
  congr 1
  simpa [himg] using (prod_image (f := fun k ↦ X + C (φ k)) (g := σ)
    (s := Icc 1 n) (fun _ _ _ _ h ↦ σ.injective h)).symm

/-- **Lemma 4.1, Part 2** (`\eqref{rrgpl}`): for all `l ≥ 1` and `n ≥ l - 1`,
`s_{n+1}^{φ, u} = gkpStepOp (φ l) u (s_n^{φ^{\{l\}}, u})`. -/
theorem gkpSeq_const_psi_succ_eq_gkpStepOp_seqDelete (φ : ℕ → ℝ) (u : ℝ) {l n : ℕ}
    (hl : 1 ≤ l) (hln : l - 1 ≤ n) :
    gkpSeq φ (fun _ ↦ u) (n + 1) =
      gkpStepOp (φ l) u (gkpSeq (seqDelete φ l) (fun _ ↦ u) n) := by
  rw [← evalGkpZero_prod_X_add_C, ← evalGkpZero_prod_X_add_C,
    prod_X_add_C_eq_mul_seqDelete φ hl (by omega), evalGkpZero_X_add_C_mul]

end ElementarySymmetricAndLemma41

section PerturbationInterlacingAndMonotonicity

/-- Single-coordinate perturbation `φ^{l, M}` adding `M` to the `l`-th entry of `φ`
(`\eqref{sph}`). -/
def seqPointUpdate (φ : ℕ → ℝ) (l : ℕ) (M : ℝ) : ℕ → ℝ :=
  fun i ↦ if i = l then φ i + M else φ i

/-- Definitional unfolding of `seqPointUpdate`. -/
theorem seqPointUpdate_def (φ : ℕ → ℝ) (l : ℕ) (M : ℝ) :
    seqPointUpdate φ l M = fun i ↦ if i = l then φ i + M else φ i := rfl

@[simp]
theorem seqPointUpdate_self (φ : ℕ → ℝ) (l : ℕ) (M : ℝ) :
    seqPointUpdate φ l M l = φ l + M :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem seqPointUpdate_of_ne (φ : ℕ → ℝ) {l i : ℕ} (hi : i ≠ l) (M : ℝ) :
    seqPointUpdate φ l M i = φ i :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hi

private lemma prod_X_add_C_seqPointUpdate (φ : ℕ → ℝ) {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (M : ℝ) :
    ∏ k ∈ Icc 1 n, (X + C (seqPointUpdate φ l M k)) =
      (∏ k ∈ Icc 1 n, (X + C (φ k))) + C M * ∏ k ∈ Icc 1 (n - 1), (X + C (seqDelete φ l k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_eq_add_one] at hln ⊢
  rw [Nat.add_sub_cancel, prod_X_add_C_eq_mul_seqDelete (seqPointUpdate φ l M) hl hln,
    prod_X_add_C_eq_mul_seqDelete φ hl hln]
  have hdel : seqDelete (seqPointUpdate φ l M) l = seqDelete φ l := by
    ext k
    by_cases hkl : k < l
    · simp [seqDelete_of_lt, hkl, show k ≠ l by omega]
    · simp [seqDelete_of_ge, not_lt.mp hkl, show k + 1 ≠ l by omega]
  rw [hdel, seqPointUpdate_self, map_add]
  ring

/-- Additive decomposition `\eqref{mcc}` under a single-coordinate perturbation `seqPointUpdate`:
for `1 ≤ l ≤ n`, `s_n^{φ^{l, M}, u} = s_n^{φ, u} + M s_{n-1}^{φ^{\{l\}}, u}`. -/
theorem gkpSeq_const_psi_pointUpdate_eq (φ : ℕ → ℝ) (u : ℝ) {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (M : ℝ) :
    gkpSeq (seqPointUpdate φ l M) (fun _ ↦ u) n =
      gkpSeq φ (fun _ ↦ u) n + C M * gkpSeq (seqDelete φ l) (fun _ ↦ u) (n - 1) := by
  rw [← evalGkpZero_prod_X_add_C, ← evalGkpZero_prod_X_add_C, ← evalGkpZero_prod_X_add_C,
    prod_X_add_C_seqPointUpdate φ hl hln M, evalGkpZero_add, evalGkpZero_C_mul]

/-- **Theorem 4.2, Part 1**: if `|φ j| + u < 0` for all `j ≥ 1`, then for every `n ≥ 1`
(indeed every `n : ℕ`), all zeros of `s_{n+1}^{φ, u}` are real, simple, lie in `(-1, 1)`, and
interlace the zeros of `s_n^{φ^{\{l\}}, u}` for every `l ≥ 1`. -/
theorem gkpSeq_const_psi_allRealSimpleZeros_interlaces_seqDelete {φ : ℕ → ℝ} {u : ℝ}
    (hφ : ∀ j ≥ 1, |φ j| + u < 0) (n : ℕ) :
    AllRealSimpleZeros (gkpSeq φ (fun _ ↦ u) (n + 1)) ∧
      (∀ x ∈ realZeroSet (gkpSeq φ (fun _ ↦ u) (n + 1)), x ∈ Set.Ioo (-1) 1) ∧
      ∀ l ≥ 1,
        Interlaces (realZeroSet (gkpSeq φ (fun _ ↦ u) (n + 1)))
          (realZeroSet (gkpSeq (seqDelete φ l) (fun _ ↦ u) n)) := by
  have hmain := gkpSeq_allRealSimpleZeros_Ioo_interlaces (ψ := fun _ ↦ u) hφ
  refine ⟨(hmain.1 (n + 1) (by omega)).1, (hmain.1 (n + 1) (by omega)).2, ?_⟩
  intro l hl
  rcases n with _ | m
  · simpa using hmain.2 0
  · by_cases hln : l ≤ m + 2
    · have hdel_hyp : ∀ j ≥ 1, |seqDelete φ l j| + u < 0 := by
        intro j hj
        by_cases hjl : j < l
        · rw [seqDelete_of_lt φ hjl]; exact hφ j hj
        · rw [seqDelete_of_ge φ (not_lt.mp hjl)]; exact hφ (j + 1) (by omega)
      have hdel_thm := (gkpSeq_allRealSimpleZeros_Ioo_interlaces (ψ := fun _ ↦ u) hdel_hyp).1
      have hstep := gkpStepOp_allRealSimpleZeros_Ioo_interlaces (a := φ l) (b := u) (hφ l hl)
        (hdel_thm (m + 1) (by omega)).1 (hdel_thm (m + 1) (by omega)).2
      rw [gkpSeq_const_psi_succ_eq_gkpStepOp_seqDelete φ u hl (by omega)]
      exact hstep.2.2
    · have heq : gkpSeq (seqDelete φ l) (fun _ ↦ u) (m + 1) = gkpSeq φ (fun _ ↦ u) (m + 1) := by
        have hlt : ∀ k ≤ m + 1, gkpSeq (seqDelete φ l) (fun _ ↦ u) k = gkpSeq φ (fun _ ↦ u) k := by
          intro k hk
          induction k with
          | zero => rfl
          | succ k ih =>
            have hkl : k + 1 < l := by omega
            simp [gkpSeq_succ, ih (by omega), seqDelete_of_lt φ hkl]
        exact hlt (m + 1) le_rfl
      rw [heq]
      exact hmain.2 (m + 1)

private lemma splits_nodup_eq_C_mul_prod {p : ℝ[X]} (hsp : p.Splits)
    (hnodup : p.roots.Nodup) :
    p = C p.leadingCoeff * ∏ i : Fin (realZeroSet p).card, (X - C (nthAscZero p i.1)) := by
  have hprod_roots : p = C p.leadingCoeff * (p.roots.map fun a ↦ X - C a).prod :=
    hsp.eq_prod_roots
  have hval : (realZeroSet p).val = p.roots := Multiset.dedup_eq_self.mpr hnodup
  have hmap_prod : (p.roots.map fun a ↦ X - C a).prod =
      ∏ i : Fin (realZeroSet p).card, (X - C (nthAscZero p i.1)) := by
    rw [← hval]
    refine (prod_bij (fun (i : Fin (realZeroSet p).card) _ ↦ nthAscZero p i.1) ?_ ?_ ?_ ?_).symm
    · intro i _
      simp only [nthAscZero_def, i.2, ↓reduceDIte]
      exact orderEmbOfFin_mem _ _ _
    · intro i₁ _ i₂ _ heq
      simp only [nthAscZero_def, i₁.2, i₂.2, ↓reduceDIte] at heq
      exact Fin.ext (Fin.mk.inj (((realZeroSet p).orderEmbOfFin rfl).injective heq))
    · intro a ha
      have hmem : a ∈ Set.range ((realZeroSet p).orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]; exact ha
      obtain ⟨i, rfl⟩ := hmem
      exact ⟨i, mem_univ _, by simp [nthAscZero_def, i.2]⟩
    · intro _ _; rfl
  nth_rw 1 [hprod_roots, hmap_prod]

private lemma sign_eval_between_zeros {p : ℝ[X]} (hsp : p.Splits)
    (hnodup : p.roots.Nodup) (hm1_pos : 0 < p.eval (-1))
    {k : ℕ} (hk : k ≤ (realZeroSet p).card) {x : ℝ}
    (hlow : ∀ i : Fin (realZeroSet p).card, i.1 < k → nthAscZero p i.1 < x)
    (hhigh : ∀ i : Fin (realZeroSet p).card, k ≤ i.1 → x < nthAscZero p i.1)
    (hroots_gt_m1 : ∀ i : Fin (realZeroSet p).card, -1 < nthAscZero p i.1) :
    0 < (-1 : ℝ) ^ k * p.eval x := by
  set d := (realZeroSet p).card
  have hkd : k ≤ d := hk
  have hp_eq := splits_nodup_eq_C_mul_prod hsp hnodup
  have hev_m1 : p.eval (-1) = p.leadingCoeff * ∏ i : Fin d, (-1 - nthAscZero p i.1) := by
    nth_rw 1 [hp_eq]
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rfl
  have hev_x : p.eval x = p.leadingCoeff * ∏ i : Fin d, (x - nthAscZero p i.1) := by
    nth_rw 1 [hp_eq]
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rfl
  have hprod_m1 : ∏ i : Fin d, (-1 - nthAscZero p i.1) =
      (-1 : ℝ) ^ d * ∏ i : Fin d, (nthAscZero p i.1 + 1) := by
    have hterm : ∀ i : Fin d, -1 - nthAscZero p i.1 = (-1) * (nthAscZero p i.1 + 1) := fun i ↦ by
      ring
    simp_rw [hterm, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hpos_m1_factors : 0 < ∏ i : Fin d, (nthAscZero p i.1 + 1) :=
    prod_pos fun i _ ↦ by linarith [hroots_gt_m1 i]
  have hlc_sign : 0 < (-1 : ℝ) ^ d * p.leadingCoeff := by
    rw [hev_m1, hprod_m1] at hm1_pos
    have hrearr : p.leadingCoeff * ((-1 : ℝ) ^ d * ∏ i : Fin d, (nthAscZero p i.1 + 1)) =
        ((-1 : ℝ) ^ d * p.leadingCoeff) * ∏ i : Fin d, (nthAscZero p i.1 + 1) := by ring
    rw [hrearr] at hm1_pos
    exact pos_of_mul_pos_left hm1_pos hpos_m1_factors.le
  set S_lt := univ.filter (fun i : Fin d ↦ i.1 < k)
  set S_ge := univ.filter (fun i : Fin d ↦ k ≤ i.1)
  have hS_union : S_lt ∪ S_ge = univ := by
    ext i
    simp only [S_lt, S_ge, mem_union, mem_filter, mem_univ, true_and]
    exact iff_true_intro (lt_or_ge i.1 k)
  have hS_disj : Disjoint S_lt S_ge := by
    rw [disjoint_left]; intro i h1 h2
    simp only [S_lt, S_ge, mem_filter] at h1 h2; omega
  have hS_ge_card : S_ge.card = d - k := by
    have hlt_card : S_lt.card = k := by
      have hcard_eq : S_lt.card = (range k).card := by
        refine Finset.card_bij (fun (i : Fin d) (_ : i ∈ S_lt) ↦ i.1) ?_ ?_ ?_
        · intro i hi; exact mem_range.mpr (mem_filter.mp hi).2
        · intro i₁ _ i₂ _ heq; exact Fin.ext heq
        · intro j hj
          have hjk := mem_range.mp hj
          exact ⟨⟨j, by omega⟩, mem_filter.mpr ⟨mem_univ _, hjk⟩, rfl⟩
      rw [hcard_eq, card_range]
    have hsum := card_union_of_disjoint hS_disj
    rw [hS_union, card_univ, Fintype.card_fin, hlt_card] at hsum
    omega
  have hprod_x : ∏ i : Fin d, (x - nthAscZero p i.1) =
      (∏ i ∈ S_lt, (x - nthAscZero p i.1)) *
        ((-1 : ℝ) ^ (d - k) * ∏ i ∈ S_ge, (nthAscZero p i.1 - x)) := by
    rw [← hS_union, prod_union hS_disj]
    congr 1
    have hterm : ∀ i : Fin d, x - nthAscZero p i.1 = (-1) * (nthAscZero p i.1 - x) := fun i ↦ by
      ring
    simp_rw [hterm, prod_mul_distrib, prod_const, hS_ge_card]
  have hpos_lt : 0 < ∏ i ∈ S_lt, (x - nthAscZero p i.1) :=
    prod_pos fun i hi ↦ by linarith [hlow i (mem_filter.mp hi).2]
  have hpos_ge : 0 < ∏ i ∈ S_ge, (nthAscZero p i.1 - x) :=
    prod_pos fun i hi ↦ by linarith [hhigh i (mem_filter.mp hi).2]
  have hpow_eq : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - k)) = 1 := by
    rw [← pow_add, ← pow_add, show k + (d + (d - k)) = 2 * d by omega, pow_mul]
    norm_num
  have hdd : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hcalc : (-1 : ℝ) ^ k * p.eval x =
      ((-1 : ℝ) ^ d * p.leadingCoeff) *
        (∏ i ∈ S_lt, (x - nthAscZero p i.1)) *
        (∏ i ∈ S_ge, (nthAscZero p i.1 - x)) := by
    calc (-1 : ℝ) ^ k * p.eval x
        = ((-1 : ℝ) ^ d * (-1 : ℝ) ^ d) *
            ((-1 : ℝ) ^ k * (p.leadingCoeff *
              ((∏ i ∈ S_lt, (x - nthAscZero p i.1)) *
                ((-1 : ℝ) ^ (d - k) * ∏ i ∈ S_ge, (nthAscZero p i.1 - x))))) := by
          rw [hdd, one_mul, hev_x, hprod_x]
      _ = ((-1 : ℝ) ^ k * ((-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - k))) *
            (((-1 : ℝ) ^ d * p.leadingCoeff) *
              (∏ i ∈ S_lt, (x - nthAscZero p i.1)) *
              (∏ i ∈ S_ge, (nthAscZero p i.1 - x))) := by ring
      _ = ((-1 : ℝ) ^ d * p.leadingCoeff) *
            (∏ i ∈ S_lt, (x - nthAscZero p i.1)) *
            (∏ i ∈ S_ge, (nthAscZero p i.1 - x)) := by rw [hpow_eq, one_mul]
  rw [hcalc]
  positivity

private lemma exists_root_Ioo_of_eval_mul_lt_zero' {s : ℝ[X]} {c d : ℝ} (hcd : c < d)
    (hsign : s.eval c * s.eval d < 0) : ∃ r ∈ Set.Ioo c d, s.eval r = 0 := by
  have hc_ne : s.eval c ≠ 0 := by intro h; simp [h] at hsign
  have hd_ne : s.eval d ≠ 0 := by intro h; simp [h] at hsign
  rcases mul_neg_iff.mp hsign with ⟨hc_pos, hd_neg⟩ | ⟨hc_neg, hd_pos⟩
  · have h0 : (0 : ℝ) ∈ Set.Icc (s.eval d) (s.eval c) := ⟨by linarith, by linarith⟩
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hcd.le s.continuousOn h0
    refine ⟨r, ⟨?_, ?_⟩, hr_eq⟩
    · exact lt_of_le_of_ne hr_mem.1 (by rintro rfl; exact hc_ne hr_eq)
    · exact lt_of_le_of_ne hr_mem.2 (by rintro rfl; exact hd_ne hr_eq)
  · have h0 : (0 : ℝ) ∈ Set.Icc (s.eval c) (s.eval d) := ⟨by linarith, by linarith⟩
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hcd.le s.continuousOn h0
    refine ⟨r, ⟨?_, ?_⟩, hr_eq⟩
    · exact lt_of_le_of_ne hr_mem.1 (by rintro rfl; exact hc_ne hr_eq)
    · exact lt_of_le_of_ne hr_mem.2 (by rintro rfl; exact hd_ne hr_eq)

private lemma zeros_in_fence {u v : ℝ[X]} {m : ℕ} (hu_card : (realZeroSet u).card = m + 1)
    (hv_card : (realZeroSet v).card = m) (hu_Ioo : ∀ x ∈ realZeroSet u, x ∈ Set.Ioo (-1) 1)
    (huv : Interlaces (realZeroSet u) (realZeroSet v)) (k : Fin (m + 1)) :
    (if k.1 = 0 then -1 else if k.1 ≤ m then nthAscZero v (k.1 - 1) else 1) <
      nthAscZero u k.1 ∧
    nthAscZero u k.1 <
      (if k.1 + 1 = 0 then -1 else if k.1 + 1 ≤ m then nthAscZero v k.1 else 1) := by
  obtain ⟨_, hu_lt_v, hv_lt_u⟩ := huv
  constructor
  · rcases eq_or_ne k.1 0 with hk0 | hk0
    · simp only [hk0, ↓reduceIte]
      have hmem : nthAscZero u 0 ∈ realZeroSet u := by
        simp only [nthAscZero_def, show 0 < (realZeroSet u).card by omega, ↓reduceDIte]
        exact orderEmbOfFin_mem _ _ _
      exact (hu_Ioo _ hmem).1
    · simp only [hk0, ↓reduceIte, show k.1 ≤ m by omega]
      have hlt := hv_lt_u ⟨k.1 - 1, by rw [hu_card]; omega⟩
      simp only [nthAscZero_def, show k.1 - 1 < (realZeroSet v).card by omega,
        show k.1 < (realZeroSet u).card by omega, ↓reduceDIte] at hlt ⊢
      have hidx : (⟨k.1 - 1 + 1, by omega⟩ : Fin (realZeroSet u).card) = ⟨k.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hidx] at hlt
  · by_cases hkm : k.1 < m
    · simp only [show k.1 + 1 ≠ 0 by omega, ↓reduceIte, show k.1 + 1 ≤ m by omega]
      have hlt := hu_lt_v ⟨k.1, by rw [hv_card]; omega⟩
      simp only [nthAscZero_def, show k.1 < (realZeroSet u).card by omega,
        show k.1 < (realZeroSet v).card by omega, ↓reduceDIte]
      exact hlt
    · simp only [show k.1 + 1 ≠ 0 by omega, ↓reduceIte, show ¬(k.1 + 1 ≤ m) by omega]
      have hmem : nthAscZero u k.1 ∈ realZeroSet u := by
        simp only [nthAscZero_def, show k.1 < (realZeroSet u).card by omega, ↓reduceDIte]
        exact orderEmbOfFin_mem _ _ _
      exact (hu_Ioo _ hmem).2

/-- **Theorem 4.2, Part 3**: under `|φ j| + u < 0` for all `j ≥ 1`, for `1 ≤ l ≤ n` and `M > 0`
with `|φ l + M| + u < 0`, the zeros of `s_n^{φ, u}` interlace the zeros of `s_n^{φ^{l, M}, u}`,
and every `k`-th smallest zero strictly increases
(`nthAscZero s_n^{φ, u} k < nthAscZero s_n^{φ^{l, M}, u} k`). -/
theorem gkpSeq_const_psi_interlaces_pointUpdate {φ : ℕ → ℝ} {u : ℝ}
    (hφ : ∀ j ≥ 1, |φ j| + u < 0) {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    {M : ℝ} (hM : 0 < M) (hφM : |φ l + M| + u < 0) :
    Interlaces (realZeroSet (gkpSeq φ (fun _ ↦ u) n))
      (realZeroSet (gkpSeq (seqPointUpdate φ l M) (fun _ ↦ u) n)) ∧
    ∀ k < n, nthAscZero (gkpSeq φ (fun _ ↦ u) n) k <
      nthAscZero (gkpSeq (seqPointUpdate φ l M) (fun _ ↦ u) n) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_eq_add_one] at hln ⊢
  set φ' := seqPointUpdate φ l M
  have hφ'_hyp : ∀ j ≥ 1, |φ' j| + u < 0 := fun j hj ↦ by
    by_cases hjl : j = l
    · rw [hjl]; simpa [φ'] using hφM
    · simp [φ', hjl, hφ j hj]
  set s := gkpSeq φ (fun _ ↦ u) (m + 1)
  set t := gkpSeq φ' (fun _ ↦ u) (m + 1)
  set v := gkpSeq (seqDelete φ l) (fun _ ↦ u) m
  have ht_eq : t = s + C M * v := by
    simpa [s, t, v, φ'] using gkpSeq_const_psi_pointUpdate_eq φ u hl hln M
  have hs_props := gkpSeq_const_psi_allRealSimpleZeros_interlaces_seqDelete hφ m
  have ht_props := gkpSeq_const_psi_allRealSimpleZeros_interlaces_seqDelete hφ'_hyp m
  have hs_simple := hs_props.1
  have ht_simple := ht_props.1
  have hs_Ioo := hs_props.2.1
  have ht_Ioo := ht_props.2.1
  have hsv_int := hs_props.2.2 l hl
  have htv_int : Interlaces (realZeroSet t) (realZeroSet v) := by
    have hdel_eq : seqDelete φ' l = seqDelete φ l := by
      ext k
      by_cases hkl : k < l
      · simp [φ', seqDelete_of_lt, hkl, show k ≠ l by omega]
      · simp [φ', seqDelete_of_ge, not_lt.mp hkl, show k + 1 ≠ l by omega]
    simpa [t, v, hdel_eq] using ht_props.2.2 l hl
  have hv_hyp : ∀ j ≥ 1, |seqDelete φ l j| + u < 0 := fun j hj ↦ by
    by_cases hjl : j < l
    · rw [seqDelete_of_lt φ hjl]; exact hφ j hj
    · rw [seqDelete_of_ge φ (not_lt.mp hjl)]; exact hφ (j + 1) (by omega)
  have hv_all := (gkpSeq_allRealSimpleZeros_Ioo_interlaces (ψ := fun _ ↦ u) hv_hyp).1
  have hs_card : (realZeroSet s).card = m + 1 := by
    rw [(allRealSimpleZeros_iff_card_eq_natDegree.mp hs_simple).2,
      natDegree_gkpSeq_of_abs_add_lt hφ (m + 1)]
  have ht_card : (realZeroSet t).card = m + 1 := by
    rw [(allRealSimpleZeros_iff_card_eq_natDegree.mp ht_simple).2,
      natDegree_gkpSeq_of_abs_add_lt hφ'_hyp (m + 1)]
  have hv_card : (realZeroSet v).card = m := by
    rcases m with _ | m'
    · simp [v, realZeroSet_def]
    · rw [(allRealSimpleZeros_iff_card_eq_natDegree.mp (hv_all (m' + 1) (by omega)).1).2,
        natDegree_gkpSeq_of_abs_add_lt hv_hyp (m' + 1)]
  have hs_m1_pos : 0 < s.eval (-1) := by
    rw [eval_neg_one_gkpSeq]
    exact prod_pos fun j hj ↦ by
      have := hφ j (mem_Icc.mp hj).1; have := neg_abs_le (φ j); linarith
  have hv_m1_pos : 0 < v.eval (-1) := by
    rw [eval_neg_one_gkpSeq]
    exact prod_pos fun j hj ↦ by
      have := hv_hyp j (mem_Icc.mp hj).1; have := neg_abs_le (seqDelete φ l j); linarith
  have ht_p1_sign : 0 < (-1 : ℝ) ^ (m + 1) * t.eval 1 := by
    rw [eval_one_gkpSeq]
    have hprod : (-1 : ℝ) ^ (m + 1) * ∏ j ∈ Icc 1 (m + 1), (φ' j + u) =
        ∏ j ∈ Icc 1 (m + 1), (-(φ' j + u)) := by
      rw [show (-1 : ℝ) ^ (m + 1) = ∏ _j ∈ Icc 1 (m + 1), (-1 : ℝ) by simp, ← prod_mul_distrib]
      exact prod_congr rfl fun j _ ↦ by ring
    rw [hprod]
    exact prod_pos fun j hj ↦ by
      have := hφ'_hyp j (mem_Icc.mp hj).1; have := le_abs_self (φ' j); linarith
  -- Fence `w : Fin (m + 2) → ℝ` with `w 0 = -1`, `w (k + 1) = nthAscZero v k`, `w (m + 1) = 1`
  let w : Fin (m + 2) → ℝ := fun k ↦
    if k.1 = 0 then -1 else if k.1 ≤ m then nthAscZero v (k.1 - 1) else 1
  have hv_Ioo : ∀ x ∈ realZeroSet v, x ∈ Set.Ioo (-1) 1 := by
    rcases m with _ | m'
    · simp [v, realZeroSet_def]
    · exact (hv_all (m' + 1) (by omega)).2
  have hw_strict : StrictMono w := fun i j hij ↦ by
    have hij' : i.1 < j.1 := hij
    rcases eq_or_ne i.1 0 with hi0 | hi0
    · have hj0 : j.1 ≠ 0 := by omega
      simp only [w, hi0, hj0, ↓reduceIte]
      split_ifs with hjm
      · have hmem : nthAscZero v (j.1 - 1) ∈ realZeroSet v := by
          simp only [nthAscZero_def, show j.1 - 1 < (realZeroSet v).card by omega, ↓reduceDIte]
          exact orderEmbOfFin_mem _ _ _
        exact (hv_Ioo _ hmem).1
      · norm_num
    · have hj0 : j.1 ≠ 0 := by omega
      simp only [w, hi0, hj0, ↓reduceIte]
      split_ifs with him hjm hjm
      · exact strictMonoOn_nthAscZero v (show i.1 - 1 < (realZeroSet v).card by omega)
          (show j.1 - 1 < (realZeroSet v).card by omega) (by omega)
      · have hmem : nthAscZero v (i.1 - 1) ∈ realZeroSet v := by
          simp only [nthAscZero_def, show i.1 - 1 < (realZeroSet v).card by omega, ↓reduceDIte]
          exact orderEmbOfFin_mem _ _ _
        exact (hv_Ioo _ hmem).2
      · omega
      · omega
  have hs_in_fence : ∀ k : Fin (m + 1),
      w ⟨k.1, by omega⟩ < nthAscZero s k.1 ∧ nthAscZero s k.1 < w ⟨k.1 + 1, by omega⟩ :=
    fun k ↦ by
      simpa only [w, Nat.add_sub_cancel] using zeros_in_fence hs_card hv_card hs_Ioo hsv_int k
  have ht_in_fence : ∀ k : Fin (m + 1),
      w ⟨k.1, by omega⟩ < nthAscZero t k.1 ∧ nthAscZero t k.1 < w ⟨k.1 + 1, by omega⟩ :=
    fun k ↦ by
      simpa only [w, Nat.add_sub_cancel] using zeros_in_fence ht_card hv_card ht_Ioo htv_int k
  -- Show `nthAscZero s k < nthAscZero t k` for every `k : Fin (m + 1)`
  have hs_lt_t : ∀ k : Fin (m + 1), nthAscZero s k.1 < nthAscZero t k.1 := by
    intro k
    set σ := nthAscZero s k.1
    set r := w ⟨k.1 + 1, by omega⟩
    have hσ_lt_r : σ < r := (hs_in_fence k).2
    have hσ_root : s.eval σ = 0 :=
      eval_nthAscZero hs_simple.1 (by omega : k.1 < (realZeroSet s).card)
    have hv_sign : 0 < (-1 : ℝ) ^ k.1 * v.eval σ := by
      have hv_ne : v ≠ 0 := by
        rcases m with _ | m'
        · simp [v]
        · exact (hv_all (m' + 1) (by omega)).1.1
      have hv_sp : v.Splits := by
        rcases m with _ | m'
        · simp [v]
        · exact (hv_all (m' + 1) (by omega)).1.2.1
      have hv_nd : v.roots.Nodup := by
        rcases m with _ | m'
        · simp [v]
        · exact (hv_all (m' + 1) (by omega)).1.2.2
      refine sign_eval_between_zeros hv_sp hv_nd hv_m1_pos (by omega) ?_ ?_ ?_
      · intro i hik
        have hi_eq : nthAscZero v i.1 = w ⟨i.1 + 1, by omega⟩ := by
          simp [w, show i.1 + 1 ≤ m by omega]
        rw [hi_eq]
        exact lt_of_le_of_lt (hw_strict.monotone (Fin.mk_le_mk.mpr (by omega))) (hs_in_fence k).1
      · intro i hik
        have hi_eq : nthAscZero v i.1 = w ⟨i.1 + 1, by omega⟩ := by
          simp [w, show i.1 + 1 ≤ m by omega]
        rw [hi_eq]
        exact lt_of_lt_of_le (hs_in_fence k).2 (hw_strict.monotone (Fin.mk_le_mk.mpr (by omega)))
      · intro i
        have hmem : nthAscZero v i.1 ∈ realZeroSet v := by
          simp only [nthAscZero_def, show i.1 < (realZeroSet v).card by omega, ↓reduceDIte]
          exact orderEmbOfFin_mem _ _ _
        exact (hv_Ioo _ hmem).1
    have htσ_sign : 0 < (-1 : ℝ) ^ k.1 * t.eval σ := by
      rw [ht_eq, eval_add, eval_mul, eval_C, hσ_root, zero_add]
      have hrearr : (-1 : ℝ) ^ k.1 * (M * v.eval σ) = M * ((-1 : ℝ) ^ k.1 * v.eval σ) := by ring
      rw [hrearr]
      exact mul_pos hM hv_sign
    have htr_sign : 0 < (-1 : ℝ) ^ (k.1 + 1) * t.eval r := by
      by_cases hkm : k.1 < m
      · have hr_eq : r = nthAscZero v k.1 := by
          simp [r, w, show k.1 + 1 ≤ m by omega]
        have hr_root : v.eval r = 0 := by
          rw [hr_eq]
          exact eval_nthAscZero (by
            rcases m with _ | m'
            · omega
            · exact (hv_all (m' + 1) (by omega)).1.1) (by omega)
        rw [ht_eq, eval_add, eval_mul, eval_C, hr_root, mul_zero, add_zero]
        refine sign_eval_between_zeros hs_simple.2.1 hs_simple.2.2 hs_m1_pos
          (by rw [hs_card]; omega) ?_ ?_ ?_
        · intro i hik
          exact lt_of_le_of_lt
            ((strictMonoOn_nthAscZero s).monotoneOn (by simp [hs_card]; omega)
              (by simp [hs_card]; omega) (by omega : i.1 ≤ k.1)) hσ_lt_r
        · intro i hik
          have hi_lt : i.1 < m + 1 := by
            have h := i.2; change i.1 < (realZeroSet s).card at h; omega
          exact lt_of_le_of_lt (hw_strict.monotone (Fin.mk_le_mk.mpr (by omega)))
            (hs_in_fence ⟨i.1, hi_lt⟩).1
        · intro i
          have hmem : nthAscZero s i.1 ∈ realZeroSet s := by
            have hi : i.1 < (realZeroSet s).card := i.2
            simp only [nthAscZero_def, hi, ↓reduceDIte]
            exact orderEmbOfFin_mem _ _ _
          exact (hs_Ioo _ hmem).1
      · have hk_eq_m : k.1 = m := by omega
        have hr_eq : r = 1 := by
          simp [r, w, show ¬(k.1 + 1 ≤ m) by omega]
        rw [hk_eq_m, hr_eq]
        exact ht_p1_sign
    have hprod_neg : t.eval σ * t.eval r < 0 := by
      have hpos : 0 < ((-1 : ℝ) ^ k.1 * t.eval σ) * ((-1 : ℝ) ^ (k.1 + 1) * t.eval r) :=
        mul_pos htσ_sign htr_sign
      have hpow : ((-1 : ℝ) ^ k.1 * t.eval σ) * ((-1 : ℝ) ^ (k.1 + 1) * t.eval r) =
          -(t.eval σ * t.eval r) := by
        have hp : (-1 : ℝ) ^ k.1 * (-1 : ℝ) ^ (k.1 + 1) = -1 := by
          rw [← pow_add, show k.1 + (k.1 + 1) = 2 * k.1 + 1 by omega, pow_add, pow_mul]
          norm_num
        calc ((-1 : ℝ) ^ k.1 * t.eval σ) * ((-1 : ℝ) ^ (k.1 + 1) * t.eval r)
            = ((-1 : ℝ) ^ k.1 * (-1 : ℝ) ^ (k.1 + 1)) * (t.eval σ * t.eval r) := by ring
          _ = -(t.eval σ * t.eval r) := by rw [hp]; ring
      linarith
    obtain ⟨z, hz_mem, hz_root⟩ := exists_root_Ioo_of_eval_mul_lt_zero' hσ_lt_r hprod_neg
    have hz_in_t : z ∈ realZeroSet t := (mem_realZeroSet_iff ht_simple.1).mpr hz_root
    have h_emb_eq : ∀ i : Fin (realZeroSet t).card,
        (realZeroSet t).orderEmbOfFin rfl i = nthAscZero t i.1 := by
      intro i; simp [nthAscZero_def, i.2]
    have hex_idx : ∃ j : Fin (m + 1), nthAscZero t j.1 = z := by
      have hrange : z ∈ Set.range ((realZeroSet t).orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]; exact hz_in_t
      obtain ⟨j, rfl⟩ := hrange
      refine ⟨⟨j.1, by omega⟩, ?_⟩
      rw [h_emb_eq]
    obtain ⟨j, rfl⟩ := hex_idx
    have hj_eq_k : j = k := by
      rcases lt_trichotomy j.1 k.1 with hjk | hjk | hjk
      · have h1 := (ht_in_fence j).2
        have h2 : w ⟨j.1 + 1, by omega⟩ ≤ w ⟨k.1, by omega⟩ :=
          hw_strict.monotone (Fin.mk_le_mk.mpr (by omega))
        have h3 := (hs_in_fence k).1
        linarith [hz_mem.1]
      · exact Fin.ext hjk
      · have h1 := (ht_in_fence j).1
        have h2 : r ≤ w ⟨j.1, by omega⟩ :=
          hw_strict.monotone (Fin.mk_le_mk.mpr (by omega))
        linarith [hz_mem.2]
    subst hj_eq_k
    exact hz_mem.1
  refine ⟨?_, fun k hk ↦ hs_lt_t ⟨k, hk⟩⟩
  refine ⟨Or.inl (by omega), ?_, ?_⟩
  · intro i
    have h1 := hs_lt_t ⟨i.1, by omega⟩
    simp only [nthAscZero_def, show i.1 < (realZeroSet s).card by omega,
      show i.1 < (realZeroSet t).card by omega, ↓reduceDIte] at h1
    exact h1
  · intro i
    have hi_lt_m : i.1 < m := by omega
    have ht_lt_v : nthAscZero t i.1 < w ⟨i.1 + 1, by omega⟩ := (ht_in_fence ⟨i.1, by omega⟩).2
    have hv_lt_s : w ⟨i.1 + 1, by omega⟩ < nthAscZero s (i.1 + 1) :=
      (hs_in_fence ⟨i.1 + 1, by omega⟩).1
    have h2 : nthAscZero t i.1 < nthAscZero s (i.1 + 1) := lt_trans ht_lt_v hv_lt_s
    simp only [nthAscZero_def, show i.1 < (realZeroSet t).card by omega,
      show i.1 + 1 < (realZeroSet s).card by omega, ↓reduceDIte] at h2
    exact h2

/-- **Theorem 4.2, Part 2**: under `|φ j| + u < 0` and `|ρ j| + u < 0` for all `j ≥ 1`, if
`φ j ≤ ρ j` for all `j ≥ 1`, then
`nthAscZero (gkpSeq φ (fun _ ↦ u) n) k ≤ nthAscZero (gkpSeq ρ (fun _ ↦ u) n) k`
for every `k < n`. -/
theorem gkpSeq_const_psi_nthAscZero_mono {φ ρ : ℕ → ℝ} {u : ℝ}
    (hφ : ∀ j ≥ 1, |φ j| + u < 0) (hρ_ge : ∀ j ≥ 1, φ j ≤ ρ j)
    (hρ : ∀ j ≥ 1, |ρ j| + u < 0) {n k : ℕ} (hk : k < n) :
    nthAscZero (gkpSeq φ (fun _ ↦ u) n) k ≤ nthAscZero (gkpSeq ρ (fun _ ↦ u) n) k := by
  let mix : ℕ → ℕ → ℝ := fun m j ↦ if j ≤ m then ρ j else φ j
  have hmix_hyp : ∀ m j, 1 ≤ j → |mix m j| + u < 0 := by
    intro m j hj
    dsimp only [mix]
    split_ifs
    · exact hρ j hj
    · exact hφ j hj
  have hmix_0 : gkpSeq (mix 0) (fun _ ↦ u) n = gkpSeq φ (fun _ ↦ u) n :=
    gkpSeq_eq_of_eq_on (fun j hj ↦ by
      have := (mem_Icc.mp hj).1; exact ite_eq_right_iff.mpr (by omega)) (fun _ _ ↦ rfl)
  have hmix_n : gkpSeq (mix n) (fun _ ↦ u) n = gkpSeq ρ (fun _ ↦ u) n :=
    gkpSeq_eq_of_eq_on (fun j hj ↦ by
      have := (mem_Icc.mp hj).2; exact ite_eq_left_iff.mpr (by omega)) (fun _ _ ↦ rfl)
  have hstep : ∀ m < n,
      nthAscZero (gkpSeq (mix m) (fun _ ↦ u) n) k ≤
        nthAscZero (gkpSeq (mix (m + 1)) (fun _ ↦ u) n) k := by
    intro m hm
    have hupd : mix (m + 1) = seqPointUpdate (mix m) (m + 1) (ρ (m + 1) - φ (m + 1)) := by
      ext j
      dsimp only [mix, seqPointUpdate]
      by_cases hjm : j = m + 1
      · subst hjm
        simp [show ¬(m + 1 ≤ m) by omega]
      · simp only [hjm, ↓reduceIte]
        by_cases hle : j ≤ m
        · simp [hle, show j ≤ m + 1 by omega]
        · simp [hle, show ¬(j ≤ m + 1) by omega]
    have hle_val := hρ_ge (m + 1) (by omega)
    rcases eq_or_lt_of_le hle_val with heq | hlt
    · have hmix_eq : mix (m + 1) = mix m := by
        rw [hupd, heq, sub_self]
        ext j; simp [seqPointUpdate]
      rw [hmix_eq]
    · have hM : 0 < ρ (m + 1) - φ (m + 1) := sub_pos.mpr hlt
      have hsum_eq : mix m (m + 1) + (ρ (m + 1) - φ (m + 1)) = ρ (m + 1) := by
        simp [mix, show ¬(m + 1 ≤ m) by omega]
      have hM_hyp : |mix m (m + 1) + (ρ (m + 1) - φ (m + 1))| + u < 0 := by
        rw [hsum_eq]; exact hρ (m + 1) (by omega)
      rw [hupd]
      exact le_of_lt ((gkpSeq_const_psi_interlaces_pointUpdate (hmix_hyp m) (by omega : 1 ≤ m + 1)
        (by omega : m + 1 ≤ n) hM hM_hyp).2 k hk)
  have hchain : ∀ m ≤ n,
      nthAscZero (gkpSeq (mix 0) (fun _ ↦ u) n) k ≤
        nthAscZero (gkpSeq (mix m) (fun _ ↦ u) n) k := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (ih (by omega)).trans (hstep m (by omega))
  rw [← hmix_0, ← hmix_n]
  exact hchain n le_rfl

end PerturbationInterlacingAndMonotonicity

section Corollaries43And44

/-- **Corollary 4.3** (`\label{ptc2}`): if `|φ i| < -u` for all `i ≥ 1`, then for
every `n ≥ 1` all zeros of `s_n^{φ, u}` are real, simple, and lie in `(-1, 1)`, and for every
`n : ℕ` the zeros of `s_{n+1}^{φ, u}` interlace the zeros of `s_n^{φ, u}`. -/
theorem gkpSeq_const_psi_allRealSimpleZeros_interlaces_of_abs_lt {φ : ℕ → ℝ} {u : ℝ}
    (hφ : ∀ i ≥ 1, |φ i| < -u) :
    (∀ n ≥ 1, AllRealSimpleZeros (gkpSeq φ (fun _ ↦ u) n) ∧
      ∀ x ∈ realZeroSet (gkpSeq φ (fun _ ↦ u) n), x ∈ Set.Ioo (-1) 1) ∧
    (∀ n : ℕ, Interlaces (realZeroSet (gkpSeq φ (fun _ ↦ u) (n + 1)))
      (realZeroSet (gkpSeq φ (fun _ ↦ u) n))) :=
  gkpSeq_allRealSimpleZeros_Ioo_interlaces (ψ := fun _ ↦ u) fun i hi ↦ by linarith [hφ i hi]

private lemma factor_linear_Ioo' {s : ℝ[X]} {c d r : ℝ} (hs : s ≠ 0) (hr_mem : r ∈ Set.Ioo c d)
    (hr : s.eval r = 0) :
    ∃ s₁ : ℝ[X], s = (X - C r) * s₁ ∧ s₁.natDegree < s.natDegree ∧
      (s.roots.filter (fun x ↦ c < x ∧ x < d)).card =
        (s₁.roots.filter (fun x ↦ c < x ∧ x < d)).card + 1 ∧
      (s.eval c * s.eval d < 0 → 0 < s₁.eval c * s₁.eval d) ∧
      (0 < s.eval c * s.eval d → s₁.eval c * s₁.eval d < 0) := by
  obtain ⟨s₁, hs₁⟩ := dvd_iff_isRoot.mpr hr
  have hs₁_ne : s₁ ≠ 0 := right_ne_zero_of_mul (hs₁ ▸ hs)
  have hdeg : s₁.natDegree < s.natDegree := by
    rw [hs₁, natDegree_mul (X_sub_C_ne_zero r) hs₁_ne, natDegree_X_sub_C]
    omega
  have hroots : s.roots = r ::ₘ s₁.roots := by
    rw [hs₁, roots_mul (hs₁ ▸ hs), roots_X_sub_C, Multiset.singleton_add]
  have hcard : (s.roots.filter (fun x ↦ c < x ∧ x < d)).card =
      (s₁.roots.filter (fun x ↦ c < x ∧ x < d)).card + 1 := by
    classical
    rw [hroots, Multiset.filter_cons_of_pos (p := fun x ↦ c < x ∧ x < d) _
      (show c < r ∧ r < d from hr_mem), Multiset.card_cons]
  have heval_mul : s.eval c * s.eval d = ((c - r) * (d - r)) * (s₁.eval c * s₁.eval d) := by
    rw [hs₁]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    ring
  have hquad_neg : (c - r) * (d - r) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hr_mem.1) (sub_pos.mpr hr_mem.2)
  refine ⟨s₁, hs₁, hdeg, hcard, ?_, ?_⟩ <;> intro hsign <;> rw [heval_mul] at hsign <;> nlinarith

private lemma parity_roots_Ioo_aux' :
    ∀ (k : ℕ) (s : ℝ[X]), s.natDegree = k → ∀ {c d : ℝ}, c < d →
      (s.eval c * s.eval d < 0 → Odd ((s.roots.filter (fun x ↦ c < x ∧ x < d)).card)) ∧
      (0 < s.eval c * s.eval d → Even ((s.roots.filter (fun x ↦ c < x ∧ x < d)).card)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hk c d hcd
    constructor
    · intro hneg
      have hs : s ≠ 0 := by intro h; simp [h] at hneg
      obtain ⟨r, hr_mem, hr⟩ := exists_root_Ioo_of_eval_mul_lt_zero' hcd hneg
      obtain ⟨s₁, _, hdeg, hcard, hsign₁, _⟩ := factor_linear_Ioo' hs hr_mem hr
      have heven := (ih s₁.natDegree (hk ▸ hdeg) s₁ rfl hcd).2 (hsign₁ hneg)
      rw [hcard]
      exact heven.add_one
    · intro hpos
      have hs : s ≠ 0 := by intro h; simp [h] at hpos
      by_cases hex : ∃ r ∈ Set.Ioo c d, s.eval r = 0
      · rcases hex with ⟨r, hr_mem, hr⟩
        obtain ⟨s₁, _, hdeg, hcard, _, hsign₁⟩ := factor_linear_Ioo' hs hr_mem hr
        have hodd := (ih s₁.natDegree (hk ▸ hdeg) s₁ rfl hcd).1 (hsign₁ hpos)
        rw [hcard]
        exact hodd.add_one
      · push Not at hex
        have hnil : s.roots.filter (fun x ↦ c < x ∧ x < d) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro x hx hx_mem
          exact hex x hx_mem ((mem_roots hs).mp hx)
        rw [hnil]
        simp

private lemma odd_roots_Ioo_iff_eval_mul_lt_zero {s : ℝ[X]} (hm1 : s.eval (-1) ≠ 0)
    (hp1 : s.eval 1 ≠ 0) :
    Odd ((s.roots.filter (fun x ↦ -1 < x ∧ x < 1)).card) ↔ s.eval (-1) * s.eval 1 < 0 := by
  have haux := parity_roots_Ioo_aux' s.natDegree s rfl (by norm_num : (-1 : ℝ) < 1)
  constructor
  · intro hodd
    by_contra hle
    push Not at hle
    have hpos : 0 < s.eval (-1) * s.eval 1 := lt_of_le_of_ne hle (mul_ne_zero hm1 hp1).symm
    exact (Nat.not_odd_iff_even.mpr (haux.2 hpos)) hodd
  · exact haux.1

private lemma gkpStepOp_roots_Ioo_card_ge_sub_one {a b : ℝ} {p : ℝ[X]} (hp : p ≠ 0)
    (hq : gkpStepOp a b p ≠ 0) :
    (p.roots.filter (fun x ↦ -1 < x ∧ x < 1)).card - 1 ≤
      ((gkpStepOp a b p).roots.filter (fun x ↦ -1 < x ∧ x < 1)).card := by
  set q := gkpStepOp a b p
  set Z : Finset ℝ := (realZeroSet p).filter (fun x ↦ -1 < x ∧ x < 1)
  rcases eq_or_ne Z.card 0 with hZ0 | hZpos
  · have hnil : p.roots.filter (fun x ↦ -1 < x ∧ x < 1) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro x hx hxIoo
      have hxZ : x ∈ Z :=
        mem_filter.mpr ⟨by rw [realZeroSet_def, Multiset.mem_toFinset]; exact hx, hxIoo⟩
      have hne := card_pos.mpr ⟨x, hxZ⟩
      omega
    simp [hnil]
  · have hZ_pos : 0 < Z.card := Nat.pos_of_ne_zero hZpos
    have hp_Ioo_sum : (p.roots.filter (fun x ↦ -1 < x ∧ x < 1)).card =
        ∑ z ∈ Z, p.rootMultiplicity z := by
      have hsub : ∀ z ∈ Z, z ∈ p.roots.toFinset := fun z hz ↦ by
        rw [← realZeroSet_def]; exact (mem_filter.mp hz).1
      have hfilt_eq : p.roots.filter (fun x ↦ -1 < x ∧ x < 1) =
          p.roots.filter (fun x ↦ x ∈ Z) := by
        refine Multiset.filter_congr fun x hx ↦ ?_
        simp only [Z, mem_filter, realZeroSet_def, Multiset.mem_toFinset]
        exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
      rw [hfilt_eq]
      simp_rw [← count_roots]
      induction Z using Finset.induction_on with
      | empty => simp
      | @insert y T hy ih =>
        rw [sum_insert hy, ← ih]
        have hsplit : p.roots.filter (fun x ↦ x ∈ insert y T) =
            Multiset.replicate (p.roots.count y) y + p.roots.filter (fun x ↦ x ∈ T) := by
          ext w
          simp only [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate,
            mem_insert]
          by_cases hwy : w = y
          · subst hwy; simp [hy]
          · simp [hwy, Ne.symm hwy]
        rw [hsplit, Multiset.card_add, Multiset.card_replicate]
    set emb : Fin Z.card ↪o ℝ := Z.orderEmbOfFin rfl
    let c_i (i : Fin (Z.card - 1)) : ℝ := emb ⟨i.1, by omega⟩
    let d_i (i : Fin (Z.card - 1)) : ℝ := emb ⟨i.1 + 1, by omega⟩
    have hc_lt_d : ∀ i : Fin (Z.card - 1), c_i i < d_i i := fun i ↦
      emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
    have hc_Ioo : ∀ i : Fin (Z.card - 1), c_i i ∈ Set.Ioo (-1) 1 := fun i ↦
      (mem_filter.mp (orderEmbOfFin_mem Z rfl _)).2
    have hd_Ioo : ∀ i : Fin (Z.card - 1), d_i i ∈ Set.Ioo (-1) 1 := fun i ↦
      (mem_filter.mp (orderEmbOfFin_mem Z rfl _)).2
    have h_exists_mid : ∀ i : Fin (Z.card - 1),
        ∃ r ∈ Set.Ioo (c_i i) (d_i i), q.eval r = 0 := by
      intro i
      refine exists_root_gkpStepOp_Ioo_of_consecutive_in_Ioo hp (hc_Ioo i).1 (hc_lt_d i)
        (hd_Ioo i).2
        ((mem_realZeroSet_iff hp).mp (mem_filter.mp (orderEmbOfFin_mem Z rfl _)).1)
        ((mem_realZeroSet_iff hp).mp (mem_filter.mp (orderEmbOfFin_mem Z rfl _)).1)
        fun x hx hpx ↦ ?_
      have hxZ : x ∈ Z := mem_filter.mpr
        ⟨(mem_realZeroSet_iff hp).mpr hpx, ⟨lt_trans (hc_Ioo i).1 hx.1, lt_trans hx.2 (hd_Ioo i).2⟩⟩
      have hrange : x ∈ Set.range emb := by rw [range_orderEmbOfFin]; exact hxZ
      obtain ⟨k, rfl⟩ := hrange
      have hk1 : i.1 < k.1 := Fin.mk_lt_mk.mp (emb.lt_iff_lt.mp hx.1)
      have hk2 : k.1 < i.1 + 1 := Fin.mk_lt_mk.mp (emb.lt_iff_lt.mp hx.2)
      omega
    choose r hr_mem hr_root using h_exists_mid
    have hr_inj : Function.Injective r := by
      intro i j hij
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · have hle : d_i i ≤ c_i j := emb.monotone (Fin.mk_le_mk.mpr (by omega))
        linarith [(hr_mem i).2, (hr_mem j).1, hij]
      · exact Fin.ext heq
      · have hle : d_i j ≤ c_i i := emb.monotone (Fin.mk_le_mk.mpr (by omega))
        linarith [(hr_mem j).2, (hr_mem i).1, hij]
    set M := univ.image r
    have hM_disj_Z : Disjoint Z M := by
      rw [disjoint_left]
      intro z hz hzM
      obtain ⟨i, _, hri⟩ := mem_image.mp hzM
      have hrange : z ∈ Set.range emb := by rw [range_orderEmbOfFin]; exact hz
      obtain ⟨k, hkz⟩ := hrange
      have hk1 : i.1 < k.1 :=
        Fin.mk_lt_mk.mp (emb.lt_iff_lt.mp (by rw [hkz, ← hri]; exact (hr_mem i).1))
      have hk2 : k.1 < i.1 + 1 :=
        Fin.mk_lt_mk.mp (emb.lt_iff_lt.mp (by rw [hkz, ← hri]; exact (hr_mem i).2))
      omega
    have hZM_sub : ∀ x ∈ Z ∪ M, -1 < x ∧ x < 1 := by
      intro x hx
      rcases mem_union.mp hx with hz | hm
      · exact (mem_filter.mp hz).2
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hm
        exact ⟨lt_trans (hc_Ioo i).1 (hr_mem i).1, lt_trans (hr_mem i).2 (hd_Ioo i).2⟩
    have hq_ge_sum : ∑ x ∈ Z ∪ M, q.rootMultiplicity x ≤
        (q.roots.filter (fun x ↦ -1 < x ∧ x < 1)).card := by
      have hfilt : ∑ x ∈ Z ∪ M, q.rootMultiplicity x =
          (q.roots.filter (fun x ↦ x ∈ Z ∪ M)).card := by
        simp_rw [← count_roots]
        induction (Z ∪ M) using Finset.induction_on with
        | empty => simp
        | @insert y T hy ih =>
          rw [sum_insert hy, ih]
          have hsplit : q.roots.filter (fun x ↦ x ∈ insert y T) =
              Multiset.replicate (q.roots.count y) y + q.roots.filter (fun x ↦ x ∈ T) := by
            ext w
            simp only [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate,
              mem_insert]
            by_cases hwy : w = y
            · subst hwy; simp [hy]
            · simp [hwy, Ne.symm hwy]
          rw [hsplit, Multiset.card_add, Multiset.card_replicate]
      rw [hfilt]
      refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun x ↦ ?_)
      simp only [Multiset.count_filter]
      by_cases hx1 : x ∈ Z ∪ M
      · simp [hx1, hZM_sub x hx1]
      · simp [hx1]
    have hZ_sum_rel : (∑ z ∈ Z, (p.rootMultiplicity z - 1)) + Z.card =
        ∑ z ∈ Z, p.rootMultiplicity z := by
      calc (∑ z ∈ Z, (p.rootMultiplicity z - 1)) + Z.card
          = ∑ z ∈ Z, ((p.rootMultiplicity z - 1) + 1) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
        _ = ∑ z ∈ Z, p.rootMultiplicity z := sum_congr rfl fun z hz ↦ by
            have hzp : p.eval z = 0 :=
              (mem_realZeroSet_iff hp).mp (mem_filter.mp hz).1
            have hpos := (rootMultiplicity_pos hp).mpr hzp
            omega
    have hM_sum : Z.card - 1 ≤ ∑ x ∈ M, q.rootMultiplicity x := by
      calc Z.card - 1 = M.card := by
            rw [card_image_of_injective _ hr_inj, card_univ, Fintype.card_fin]
        _ = ∑ _x ∈ M, 1 := by simp
        _ ≤ ∑ x ∈ M, q.rootMultiplicity x := sum_le_sum fun x hx ↦ by
            obtain ⟨i, _, rfl⟩ := mem_image.mp hx
            exact (rootMultiplicity_pos hq).mpr (hr_root i)
    have hZ_q_le : ∑ z ∈ Z, (p.rootMultiplicity z - 1) ≤ ∑ z ∈ Z, q.rootMultiplicity z :=
      sum_le_sum fun z _ ↦ rootMultiplicity_sub_one_le_gkpStepOp a b hq z
    rw [sum_union hM_disj_Z] at hq_ge_sum
    omega

/-- **Corollary 4.4** (`\label{ptc3}`): let `u < 0` and `n : ℕ`. Assume `(gkpSeq φ (fun _ ↦ u) n)`
does not vanish at `±1`, and let `N = ((Finset.Icc 1 n).filter (fun i ↦ -u < |φ i|)).card`. Then
`gkpSeq φ (fun _ ↦ u) n` has at least `n - N` roots (counted with multiplicity) in `(-1, 1)`. -/
theorem gkpSeq_const_psi_card_roots_Ioo_ge {φ : ℕ → ℝ} {u : ℝ} (hu : u < 0) (n : ℕ)
    (hm1 : (gkpSeq φ (fun _ ↦ u) n).eval (-1) ≠ 0)
    (hp1 : (gkpSeq φ (fun _ ↦ u) n).eval 1 ≠ 0) :
    n - ((Icc 1 n).filter (fun i ↦ -u < |φ i|)).card ≤
      ((gkpSeq φ (fun _ ↦ u) n).roots.filter (fun x ↦ -1 < x ∧ x < 1)).card := by
  have hmain : ∀ (N n : ℕ) (φ : ℕ → ℝ),
      ((Icc 1 n).filter (fun i ↦ -u < |φ i|)).card = N →
      (gkpSeq φ (fun _ ↦ u) n).eval (-1) ≠ 0 →
      (gkpSeq φ (fun _ ↦ u) n).eval 1 ≠ 0 →
      n - N ≤ ((gkpSeq φ (fun _ ↦ u) n).roots.filter (fun x ↦ -1 < x ∧ x < 1)).card := by
    intro N
    induction N with
    | zero =>
      intro n φ hN hm1' hp1'
      have hne_u : ∀ i ∈ Icc 1 n, |φ i| ≠ -u := by
        intro i hi habs
        rcases abs_cases (φ i) with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [eval_one_gkpSeq] at hp1'
          have hfac : φ i + u = 0 := by linarith
          exact hp1' (prod_eq_zero hi hfac)
        · rw [eval_neg_one_gkpSeq] at hm1'
          have hfac : φ i - u = 0 := by linarith
          exact hm1' (prod_eq_zero hi hfac)
      have hlt_u : ∀ i ∈ Icc 1 n, |φ i| < -u := by
        intro i hi
        have hnot : ¬(-u < |φ i|) := by
          intro hgt
          have hmem : i ∈ (Icc 1 n).filter (fun j ↦ -u < |φ j|) := mem_filter.mpr ⟨hi, hgt⟩
          have hpos := card_pos.mpr ⟨i, hmem⟩
          omega
        exact lt_of_le_of_ne (not_lt.mp hnot) (hne_u i hi)
      let φ' : ℕ → ℝ := fun i ↦ if i ∈ Icc 1 n then φ i else 0
      have hφ'_lt : ∀ i ≥ 1, |φ' i| < -u := by
        intro i _
        dsimp only [φ']
        split_ifs with hi
        · exact hlt_u i hi
        · simp [hu]
      have hseq_eq : gkpSeq φ (fun _ ↦ u) n = gkpSeq φ' (fun _ ↦ u) n :=
        gkpSeq_eq_of_eq_on (fun i hi ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hi h).symm)
          (fun _ _ ↦ rfl)
      rw [hseq_eq, Nat.sub_zero]
      rcases n with _ | m
      · simp
      · have hthm := (gkpSeq_const_psi_allRealSimpleZeros_interlaces_of_abs_lt hφ'_lt).1
          (m + 1) (by omega)
        have hfilt : (gkpSeq φ' (fun _ ↦ u) (m + 1)).roots.filter (fun x ↦ -1 < x ∧ x < 1) =
            (gkpSeq φ' (fun _ ↦ u) (m + 1)).roots := by
          rw [Multiset.filter_eq_self]
          intro x hx
          exact hthm.2 x (by rw [realZeroSet_def, Multiset.mem_toFinset]; exact hx)
        rw [hfilt, splits_iff_card_roots.mp hthm.1.2.1,
          natDegree_gkpSeq_of_abs_add_lt (fun i hi ↦ by linarith [hφ'_lt i hi]) (m + 1)]
    | succ N ih =>
      intro n φ hN hm1' hp1'
      have hne_filter : ((Icc 1 n).filter (fun i ↦ -u < |φ i|)).Nonempty :=
        card_pos.mp (by omega)
      obtain ⟨l, hl_mem⟩ := hne_filter
      rw [mem_filter, mem_Icc] at hl_mem
      obtain ⟨⟨hl1, hln⟩, hl_gt⟩ := hl_mem
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Nat.succ_eq_add_one] at hN hln hm1' hp1' ⊢
      set φ' := seqDelete φ l
      have hcard_del : ((Icc 1 m).filter (fun i ↦ -u < |φ' i|)).card = N := by
        set A := (Icc 1 (m + 1)).filter (fun i ↦ -u < |φ i|)
        set B := (Icc 1 m).filter (fun i ↦ -u < |φ' i|)
        have hlA : l ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨hl1, hln⟩, hl_gt⟩
        have hbij : B.image (fun i ↦ if i < l then i else i + 1) = A.erase l := by
          ext j
          simp only [B, A, mem_image, mem_filter, mem_Icc, mem_erase]
          constructor
          · rintro ⟨i, ⟨⟨hi1, him⟩, hi_gt⟩, rfl⟩
            dsimp only [φ'] at hi_gt
            by_cases hil : i < l
            · rw [seqDelete_of_lt φ hil] at hi_gt
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hil h]
              exact ⟨by omega, ⟨hi1, by omega⟩, hi_gt⟩
            · rw [seqDelete_of_ge φ (not_lt.mp hil)] at hi_gt
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hil]
              exact ⟨by omega, ⟨by omega, by omega⟩, hi_gt⟩
          · rintro ⟨hjl, ⟨hj1, hjm⟩, hj_gt⟩
            dsimp only [φ']
            by_cases hjl' : j < l
            · refine ⟨j, ⟨⟨hj1, by omega⟩, ?_⟩, ite_eq_left_iff.mpr fun h ↦ absurd hjl' h⟩
              rwa [seqDelete_of_lt φ hjl']
            · refine ⟨j - 1, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
              · rw [seqDelete_of_ge φ (by omega), show j - 1 + 1 = j by omega]
                exact hj_gt
              · rw [ite_eq_right_iff.mpr (by omega)]; omega
        have hinj : Set.InjOn (fun i ↦ if i < l then i else i + 1) B := by
          intro i₁ _ i₂ _ heq
          dsimp only at heq
          split_ifs at heq <;> omega
        have hcard_eq : B.card = (A.erase l).card := by
          rw [← hbij, card_image_of_injOn hinj]
        rw [hcard_eq, card_erase_of_mem hlA, show A.card = N + 1 from hN]
        omega
      have hp_eq : gkpSeq φ (fun _ ↦ u) (m + 1) =
          gkpStepOp (φ l) u (gkpSeq φ' (fun _ ↦ u) m) :=
        gkpSeq_const_psi_succ_eq_gkpStepOp_seqDelete φ u hl1 (by omega)
      set p := gkpSeq φ' (fun _ ↦ u) m
      set q := gkpSeq φ (fun _ ↦ u) (m + 1)
      have hqm1 : q.eval (-1) ≠ 0 := hm1'
      have hqp1 : q.eval 1 ≠ 0 := hp1'
      have hq_ne : q ≠ 0 := fun h ↦ hqp1 (by simp [h])
      have hqm1_rel : q.eval (-1) = (φ l - u) * p.eval (-1) := by
        rw [hp_eq, eval_gkpStepOp]; ring
      have hqp1_rel : q.eval 1 = (φ l + u) * p.eval 1 := by
        rw [hp_eq, eval_gkpStepOp]; ring
      have hpm1 : p.eval (-1) ≠ 0 := right_ne_zero_of_mul (hqm1_rel ▸ hqm1)
      have hpp1 : p.eval 1 ≠ 0 := right_ne_zero_of_mul (hqp1_rel ▸ hqp1)
      have hp_ne : p ≠ 0 := fun h ↦ hpp1 (by simp [h])
      have hih := ih m φ' hcard_del hpm1 hpp1
      rw [show m + 1 - (N + 1) = m - N by omega]
      set cp := (p.roots.filter (fun x ↦ -1 < x ∧ x < 1)).card
      set cq := (q.roots.filter (fun x ↦ -1 < x ∧ x < 1)).card
      have hcq_ge : cp - 1 ≤ cq := by
        have h := gkpStepOp_roots_Ioo_card_ge_sub_one (a := φ l) (b := u) hp_ne
          (hp_eq ▸ hq_ne)
        rwa [← hp_eq] at h
      rcases lt_or_eq_of_le hih with hgt | heq_k
      · omega
      · have hprod_rel : q.eval (-1) * q.eval 1 =
            ((φ l) ^ 2 - u ^ 2) * (p.eval (-1) * p.eval 1) := by
          rw [hqm1_rel, hqp1_rel]; ring
        have hsq_pos : 0 < (φ l) ^ 2 - u ^ 2 := by
          have h1 : (-u) ^ 2 < |φ l| ^ 2 := sq_lt_sq.mpr (by
            rw [abs_of_pos (neg_pos.mpr hu), abs_abs]; exact hl_gt)
          rw [sq_abs] at h1
          linarith [show (-u) ^ 2 = u ^ 2 by ring]
        have hsign_iff : q.eval (-1) * q.eval 1 < 0 ↔ p.eval (-1) * p.eval 1 < 0 := by
          rw [hprod_rel]
          exact ⟨fun h ↦ neg_of_mul_neg_right h hsq_pos.le, fun h ↦ mul_neg_of_pos_of_neg hsq_pos h⟩
        have hparity : Odd cq ↔ Odd cp := by
          rw [odd_roots_Ioo_iff_eval_mul_lt_zero hqm1 hqp1,
            odd_roots_Ioo_iff_eval_mul_lt_zero hpm1 hpp1, hsign_iff]
        rcases eq_or_ne cp 0 with hcp0 | hcp0
        · omega
        · have hne_sub : cq ≠ cp - 1 := by
            intro hbad
            rcases Nat.even_or_odd cp with hev | hodd
            · have hodd_q : Odd (cp - 1) := by
                obtain ⟨r, hr⟩ := hev
                have hr_pos : 1 ≤ r := by omega
                refine ⟨r - 1, by omega⟩
              have hodd_p : Odd cp := hparity.mp (hbad ▸ hodd_q)
              exact (Nat.not_odd_iff_even.mpr hev) hodd_p
            · have hev_q : Even (cp - 1) := by
                obtain ⟨r, hr⟩ := hodd
                refine ⟨r, by omega⟩
              have hodd_q : Odd cq := hparity.mpr hodd
              rw [hbad] at hodd_q
              exact (Nat.not_odd_iff_even.mpr hev_q) hodd_q
          omega
  exact hmain _ n φ rfl hm1 hp1

end Corollaries43And44
end Papers.arxiv_2607_06578
