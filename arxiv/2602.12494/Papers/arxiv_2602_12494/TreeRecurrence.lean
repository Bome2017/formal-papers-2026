module
/- Source paper attribution (adapted work):
   Adapted from: Mario DeFranco, "On recurrence relations arising from NRS(2)
   applied to a cubic polynomial", arXiv:2602.12494 (v1),
   https://arxiv.org/abs/2602.12494. Copyright (c) 2026 Mario DeFranco,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2602_12494.CubicRecurrence
public import Papers.arxiv_2602_12494.RadiusValueTreePartition

/-!
# Combinatorial Tree Expressions for the Modified NRS(2) Recurrence

This module formalizes Section 5 (Part 1) and the degree-$t$ homogeneous polynomial realization
from Section 3 of Mario DeFranco, *"On recurrence relations arising from NRS(2) applied to a cubic
polynomial"* (`arXiv:2602.12494v1`), under standard Lean axioms.

We define the lifted recurrence sequences $\tilde{\mathrm{err}}(n, 0)$ and
$\tilde{\mathrm{err}}(n, 1)$ in the non-commutative non-unital ring $\tilde{\mathrm{CH}}_2$
(`Papers.arxiv_2602_12494.TildeCH2.tildeErrZero`,
`Papers.arxiv_2602_12494.TildeCH2.tildeErrOne`), prove their congruence modulo $\ker(L)$ to the
signed radius-value tree sum $E(n)$ and its shift $S_{-1}(E(n))$, construct the degree-$t$
homogeneous bivariate polynomial realization $\mathrm{CH}_2 \to \mathbb{Z}[u_1, u_2]$
(`Papers.arxiv_2602_12494.CH2.evalHomog`) together with its parity-bounded support invariant
(`Papers.arxiv_2602_12494.CH2.IsSupportedParityLe`) and multiplicative compatibility
(`Papers.arxiv_2602_12494.CH2.evalHomog_mul`), and establish the exact evaluation bridge
identifying the Section 2 leading-coefficient polynomials
`Papers.arxiv_2602_12494.nrs2ErrLeadZero` and `Papers.arxiv_2602_12494.nrs2ErrLeadOne` with
the degree-$(2 \cdot 3^n)$ and degree-$(2 \cdot 3^n - 1)$ realizations of
$L(\tilde{\mathrm{err}}(n, 0)) = L(E(n))$ and $L(\tilde{\mathrm{err}}(n, 1)) = L(S_{-1}(E(n)))$.

## Main declarations

* `Papers.arxiv_2602_12494.TildeCH2.tildeErrZero`,
  `Papers.arxiv_2602_12494.TildeCH2.tildeErrOne`: the lifted recurrence sequences
  $\tilde{\mathrm{err}}(n, 0)$ and $\tilde{\mathrm{err}}(n, 1)$ in $\tilde{\mathrm{CH}}_2$.
* `Papers.arxiv_2602_12494.TildeCH2.not_exists_literal_tildeErr_rec_one`: formalization-note
  counterexample showing that the literal implicit step index on the right-hand side of equation
  `(7)` has no solution in $\tilde{\mathrm{CH}}_2$ compatible with $L(x) = L(E(1))$ at $n = 0$.
* `Papers.arxiv_2602_12494.TildeCH2.projL_tildeErrZero_eq_projL_treeSumE`,
  `Papers.arxiv_2602_12494.TildeCH2.projL_tildeErrZero_sub_treeSumE_eq_zero`,
  `Papers.arxiv_2602_12494.TildeCH2.tildeErrZero_sub_treeSumE_mem_kerLSubmodule`: congruence
  $\tilde{\mathrm{err}}(n, 0) \equiv E(n) \pmod{\ker(L)}$.
* `Papers.arxiv_2602_12494.TildeCH2.projL_tildeErrOne_eq_projL_shift_treeSumE`,
  `Papers.arxiv_2602_12494.TildeCH2.projL_tildeErrOne_sub_shift_treeSumE_eq_zero`,
  `Papers.arxiv_2602_12494.TildeCH2.tildeErrOne_sub_shift_treeSumE_mem_kerLSubmodule`: congruence
  $\tilde{\mathrm{err}}(n, 1) \equiv S_{-1}(E(n)) \pmod{\ker(L)}$.
* `Papers.arxiv_2602_12494.CH2.IsSupportedParityLe`,
  `Papers.arxiv_2602_12494.CH2.evalHomog`, `Papers.arxiv_2602_12494.CH2.evalHomog_mul`,
  `Papers.arxiv_2602_12494.CH2.isHomogeneous_evalHomog`: degree-$t$ parity-bounded support
  predicate, homogeneous polynomial realization
  $h_i \mapsto (u_1 u_2)^{(t - i) / 2} h_i(u_1, u_2)$, multiplicative homomorphism property on
  parity-compatible elements, and total-degree homogeneity.
* `Papers.arxiv_2602_12494.nrs2ErrLeadZero_eq_evalHomog_tildeErrZero`,
  `Papers.arxiv_2602_12494.nrs2ErrLeadOne_eq_evalHomog_tildeErrOne`,
  `Papers.arxiv_2602_12494.nrs2ErrLeadZero_eq_evalHomog_treeSumE`,
  `Papers.arxiv_2602_12494.nrs2ErrLeadOne_eq_evalHomog_shift_treeSumE`: exact polynomial
  identities expressing $\mathrm{err}_0(n, 0)$ and $\mathrm{err}_0(n, 1)$ in
  $\mathbb{Z}[u_1, u_2]$ via `Papers.arxiv_2602_12494.CH2.evalHomog` and $E(n)$.

## Source correspondence

* Section 3 (`\label{ch}`, `arXiv:2602.12494v1`, lines 318–322):
  `Papers.arxiv_2602_12494.CH2.IsSupportedParityLe`,
  `Papers.arxiv_2602_12494.CH2.evalHomog`, `Papers.arxiv_2602_12494.CH2.evalHomog_mul`,
  `Papers.arxiv_2602_12494.CH2.isHomogeneous_evalHomog`.
* Section 5, Definition 7 (`\label{0 rec}`,
  `arXiv:2602.12494v1`, lines 610–621): `Papers.arxiv_2602_12494.TildeCH2.tildeErrZero`,
  `Papers.arxiv_2602_12494.TildeCH2.tildeErrOne`,
  `Papers.arxiv_2602_12494.TildeCH2.not_exists_literal_tildeErr_rec_one`.
* Section 5, Theorem 1 (`\label{t E RV}`,
  `arXiv:2602.12494v1`, lines 623–754):
  `Papers.arxiv_2602_12494.TildeCH2.projL_tildeErrZero_eq_projL_treeSumE`,
  `Papers.arxiv_2602_12494.TildeCH2.projL_tildeErrZero_sub_treeSumE_eq_zero`,
  `Papers.arxiv_2602_12494.TildeCH2.tildeErrZero_sub_treeSumE_mem_kerLSubmodule`,
  `Papers.arxiv_2602_12494.TildeCH2.projL_tildeErrOne_eq_projL_shift_treeSumE`,
  `Papers.arxiv_2602_12494.TildeCH2.projL_tildeErrOne_sub_shift_treeSumE_eq_zero`,
  `Papers.arxiv_2602_12494.TildeCH2.tildeErrOne_sub_shift_treeSumE_mem_kerLSubmodule`.
* Bridge between Section 2 (`\label{l mlcre}`, `arXiv:2602.12494v1`, lines 207–225), Section 3
  (lines 318–322), and Section 5 (lines 608–633):
  `Papers.arxiv_2602_12494.nrs2ErrLeadZero_eq_evalHomog_tildeErrZero`,
  `Papers.arxiv_2602_12494.nrs2ErrLeadOne_eq_evalHomog_tildeErrOne`,
  `Papers.arxiv_2602_12494.nrs2ErrLeadZero_eq_evalHomog_treeSumE`,
  `Papers.arxiv_2602_12494.nrs2ErrLeadOne_eq_evalHomog_shift_treeSumE`.

## Formalization Notes

* Section 5, Definition 7 (`arXiv:2602.12494v1`, equations `(7)`–`(8)` on lines 618–619): the
  step indices on the right-hand side of the recursive definitions of $\tilde{\mathrm{err}}(n + 1,
  0)$ and $\tilde{\mathrm{err}}(n + 1, 1)$ are printed as $n + 1$ rather than $n$, whereas both
  Lemma 2 (lines 218–220, referenced on line 608) and the inductive proof of Theorem 1 (lines
  641–643 and 718–724) evaluate the right-hand side at step $n$. Accordingly,
  `Papers.arxiv_2602_12494.TildeCH2.tildeErrZero` and
  `Papers.arxiv_2602_12494.TildeCH2.tildeErrOne` use step index `n` on the right-hand side. As
  recorded in `Papers.arxiv_2602_12494.TildeCH2.not_exists_literal_tildeErr_rec_one`, the literal
  implicit relation $x = (x^2 - y^2) x$ admits no elements $x, y \in \tilde{\mathrm{CH}}_2$ with
  $L(x) = L(E(1))$ (evaluating at $(1, 1)$ yields $15 = (15^2 - m^2) \cdot 15$, i.e., $m^2 = 224$,
  which has no integer solution).
-/

public section

namespace Papers.arxiv_2602_12494

namespace TildeCH2

/-! ### Lifted Recurrence Sequences in $\tilde{\mathrm{CH}}_2$ -/

private noncomputable def tildeErrPair : ℕ → TildeCH2 × TildeCH2
  | 0 => (tildeH 2, tildeH 1)
  | n + 1 =>
    let p := tildeErrPair n
    ((p.1 * p.1 - p.2 * p.2) * p.1,
      (2 • (p.1 * p.1) - tildeH 1 * p.2 * p.1) * p.2)

/-- First lifted error recurrence sequence $\tilde{\mathrm{err}}(n, 0) \in \tilde{\mathrm{CH}}_2$,
with $\tilde{\mathrm{err}}(0, 0) = \tilde{h}_2$ and
$\tilde{\mathrm{err}}(n + 1, 0) =
(\tilde{\mathrm{err}}(n, 0)^2 - \tilde{\mathrm{err}}(n, 1)^2) \tilde{\mathrm{err}}(n, 0)$. -/
noncomputable def tildeErrZero (n : ℕ) : TildeCH2 := (tildeErrPair n).1

/-- Second lifted error recurrence sequence $\tilde{\mathrm{err}}(n, 1) \in \tilde{\mathrm{CH}}_2$,
with $\tilde{\mathrm{err}}(0, 1) = \tilde{h}_1$ and
$\tilde{\mathrm{err}}(n + 1, 1) = (2 \tilde{\mathrm{err}}(n, 0)^2 -
\tilde{h}_1 \tilde{\mathrm{err}}(n, 1) \tilde{\mathrm{err}}(n, 0)) \tilde{\mathrm{err}}(n, 1)$. -/
noncomputable def tildeErrOne (n : ℕ) : TildeCH2 := (tildeErrPair n).2

/-- Case-split unfolding formula for `TildeCH2.tildeErrZero`. -/
theorem tildeErrZero_def (n : ℕ) :
    tildeErrZero n =
      match n with
      | 0 => tildeH 2
      | m + 1 => (tildeErrZero m * tildeErrZero m - tildeErrOne m * tildeErrOne m) *
          tildeErrZero m := by
  cases n <;> rfl

/-- Case-split unfolding formula for `TildeCH2.tildeErrOne`. -/
theorem tildeErrOne_def (n : ℕ) :
    tildeErrOne n =
      match n with
      | 0 => tildeH 1
      | m + 1 => (2 • (tildeErrZero m * tildeErrZero m) -
          tildeH 1 * tildeErrOne m * tildeErrZero m) * tildeErrOne m := by
  cases n <;> rfl

@[simp, grind =]
theorem tildeErrZero_zero : tildeErrZero 0 = tildeH 2 := by rfl

@[simp, grind =]
theorem tildeErrOne_zero : tildeErrOne 0 = tildeH 1 := by rfl

@[simp, grind =]
theorem tildeErrZero_succ (n : ℕ) :
    tildeErrZero (n + 1) =
      (tildeErrZero n * tildeErrZero n - tildeErrOne n * tildeErrOne n) * tildeErrZero n := by
  rfl

@[simp, grind =]
theorem tildeErrOne_succ (n : ℕ) :
    tildeErrOne (n + 1) =
      (2 • (tildeErrZero n * tildeErrZero n) - tildeH 1 * tildeErrOne n * tildeErrZero n) *
        tildeErrOne n := by rfl

private lemma rvTwoSet_one_eq_triple :
    PlaneTernaryTree.rvTwoSet 1 =
      {.node 2 (.leaf 2) (.leaf 2) (.leaf 2),
       .node 4 (.leaf 2) (.leaf 2) (.leaf 2),
       .node 6 (.leaf 2) (.leaf 2) (.leaf 2)} := by
  have htau : (tau (PlaneTernaryTree.leaf (2 : ℤ)).val).toNat = 2 := by
    rw [PlaneTernaryTree.val_leaf, tau_of_nonneg (by omega)]; rfl
  have hidx : CenteredPath.indexSet 2 = {-2, 0, 2} := by
    rw [CenteredPath.indexSet_def]; decide
  rw [PlaneTernaryTree.rvTwoSet_succ, PlaneTernaryTree.rvTwoSet_zero,
    Finset.singleton_product_singleton, Finset.singleton_product_singleton,
    Finset.singleton_biUnion]
  dsimp only
  rw [htau, hidx]
  simp only [PlaneTernaryTree.val_leaf, Finset.image_insert, Finset.image_singleton]
  norm_num

private lemma evalOnes_projL_treeSumE_one :
    CH2.evalOnes (projL (PlaneTernaryTree.treeSumE 1)) = 15 := by
  let T₂ : PlaneTernaryTree ℤ := .node 2 (.leaf 2) (.leaf 2) (.leaf 2)
  let T₄ : PlaneTernaryTree ℤ := .node 4 (.leaf 2) (.leaf 2) (.leaf 2)
  let T₆ : PlaneTernaryTree ℤ := .node 6 (.leaf 2) (.leaf 2) (.leaf 2)
  have h246 : T₂ ∉ ({T₄, T₆} : Finset (PlaneTernaryTree ℤ)) := by decide
  have h46 : T₄ ∉ ({T₆} : Finset (PlaneTernaryTree ℤ)) := by decide
  rw [PlaneTernaryTree.treeSumE_def, rvTwoSet_one_eq_triple]
  change CH2.evalOnes (projL (∑ T ∈ ({T₂, T₄, T₆} : Finset (PlaneTernaryTree ℤ)),
    T.sgn • tildeH T.val)) = 15
  rw [Finset.sum_insert h246, Finset.sum_insert h46, Finset.sum_singleton]
  have hs₂ : T₂.sgn = 1 := by simp [T₂]
  have hs₄ : T₄.sgn = 1 := by simp [T₄]
  have hs₆ : T₆.sgn = 1 := by simp [T₆]
  have hv₂ : T₂.val = 2 := rfl
  have hv₄ : T₄.val = 4 := rfl
  have hv₆ : T₆.val = 6 := rfl
  rw [hs₂, hs₄, hs₆, hv₂, hv₄, hv₆, one_smul, one_smul, one_smul,
    projL_add, projL_add, projL_tildeH, projL_tildeH, projL_tildeH,
    tau_of_nonneg (by omega : (0 : ℤ) ≤ 2),
    tau_of_nonneg (by omega : (0 : ℤ) ≤ 4),
    tau_of_nonneg (by omega : (0 : ℤ) ≤ 6)]
  simp only [Int.reduceAdd, Int.sign_eq_one_of_pos (by omega : (0 : ℤ) < 3),
    Int.sign_eq_one_of_pos (by omega : (0 : ℤ) < 5),
    Int.sign_eq_one_of_pos (by omega : (0 : ℤ) < 7), one_smul]
  rw [show (2 : ℤ).toNat = 2 by rfl, show (4 : ℤ).toNat = 4 by rfl,
    show (6 : ℤ).toNat = 6 by rfl]
  simp only [map_add, CH2.evalOnes_h]
  norm_num

/-- No pair of elements $x, y \in \tilde{\mathrm{CH}}_2$ can satisfy the literal implicit relation
$x = (x^2 - y^2) x$ while having the same $L$-projection as $E(1)$: specializing at $(1, 1)$
forces $15 = (15^2 - m^2) \cdot 15$ in $\mathbb{Z}$, i.e., $m^2 = 224$, which is impossible. -/
theorem not_exists_literal_tildeErr_rec_one :
    ¬∃ x y : TildeCH2,
      x = (x * x - y * y) * x ∧ projL x = projL (PlaneTernaryTree.treeSumE 1) := by
  rintro ⟨x, y, hrec, hproj⟩
  have hL : projL x = (projL x * projL x - projL y * projL y) * projL x := by
    simpa only [projL_mul, projL_sub] using congrArg projL hrec
  have hev : CH2.evalOnes (projL x) =
      (CH2.evalOnes (projL x) * CH2.evalOnes (projL x) -
        CH2.evalOnes (projL y) * CH2.evalOnes (projL y)) * CH2.evalOnes (projL x) := by
    simpa only [map_mul, map_sub] using congrArg CH2.evalOnes hL
  rw [hproj, evalOnes_projL_treeSumE_one] at hev
  set m : ℤ := CH2.evalOnes (projL y)
  have hm_sq : m * m = 224 := by linarith
  rcases le_or_gt m (-15) with hm1 | hm1
  · nlinarith
  · rcases le_or_gt 15 m with hm2 | hm2
    · nlinarith
    · have hm_lo : -14 ≤ m := by omega
      have hm_hi : m ≤ 14 := by omega
      nlinarith

/-! ### Congruence Between Lifted Recurrences and Signed Radius-Value Tree Sums -/

private lemma eq_zero_of_add_self_eq_zero_ch2 {z : CH2} (hz : z + z = 0) : z = 0 := by
  ext i
  have hi := congrArg (fun w : CH2 ↦ w.coeff i) hz
  rw [CH2.coeff_add, CH2.coeff_zero] at hi
  rw [CH2.coeff_zero]
  omega

private lemma shift_treeSumE_eq_sum (k : ℤ) (n : ℕ) :
    shift k (PlaneTernaryTree.treeSumE n) =
      ∑ T ∈ PlaneTernaryTree.rvTwoSet n, T.sgn • tildeH (T.val + k) := by
  rw [PlaneTernaryTree.treeSumE_def, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [LinearMap.map_smul, shift_tildeH]

private lemma shift_treeSumE_succ (δ : ℤ) (n : ℕ) :
    shift δ (PlaneTernaryTree.treeSumE (n + 1)) =
      ∑ p ∈ PlaneTernaryTree.rvTwoSet n ×ˢ
          (PlaneTernaryTree.rvTwoSet n ×ˢ PlaneTernaryTree.rvTwoSet n),
        (p.1.sgn * p.2.1.sgn * p.2.2.sgn) •
          (tildeH p.2.1.val * tildeH (p.1.val + p.2.2.val + δ)) := by
  let S := PlaneTernaryTree.rvTwoSet n
  let triples := S ×ˢ (S ×ˢ S)
  let nodeFn (p : PlaneTernaryTree ℤ × PlaneTernaryTree ℤ × PlaneTernaryTree ℤ) :
      Finset (PlaneTernaryTree ℤ) :=
    (CenteredPath.indexSet (tau p.2.1.val).toNat).image fun j ↦
      .node (p.1.val + p.2.2.val + j) p.1 p.2.1 p.2.2
  have hdisj : (triples : Set _).PairwiseDisjoint nodeFn := by
    rintro ⟨T₁, T₂, T₃⟩ _ ⟨T₁', T₂', T₃'⟩ _ hne
    change Disjoint (nodeFn (T₁, T₂, T₃)) (nodeFn (T₁', T₂', T₃'))
    rw [Finset.disjoint_left]
    intro T hT hT'
    dsimp only [nodeFn] at hT hT'
    rw [Finset.mem_image] at hT hT'
    rcases hT with ⟨j, -, rfl⟩
    rcases hT' with ⟨j', -, heq⟩
    injection heq with _ h₁ h₂ h₃
    subst h₁ h₂ h₃
    exact hne rfl
  rw [shift_treeSumE_eq_sum δ (n + 1), PlaneTernaryTree.rvTwoSet_succ]
  change ∑ T ∈ triples.biUnion nodeFn, T.sgn • tildeH (T.val + δ) = _
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun ⟨T₁, T₂, T₃⟩ hp ↦ ?_
  rw [Finset.mem_product, Finset.mem_product] at hp
  have hrv₂ : PlaneTernaryTree.IsRVTree n T₂ :=
    (PlaneTernaryTree.mem_rvTwoSet_iff.mp hp.2.1).1
  have htau_nn : 0 ≤ tau T₂.val := hrv₂.tau_val_nonneg
  dsimp only [nodeFn]
  rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ by injection h with hl; omega),
    CenteredPath.indexSet_def,
    Finset.sum_image (fun i₁ _ i₂ _ h ↦ by omega),
    tildeH_mul_unified, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [PlaneTernaryTree.sgn_node, PlaneTernaryTree.val_node,
    Int.toNat_of_nonneg htau_nn]
  congr 1
  · ring
  · congr 1
    ring

private lemma triple_sum_sub_mul (S : Finset (PlaneTernaryTree ℤ))
    (f₁ f₂ g₁ g₂ f₃ : PlaneTernaryTree ℤ → TildeCH2) :
    ((∑ T₁ ∈ S, T₁.sgn • f₁ T₁) * (∑ T₂ ∈ S, T₂.sgn • f₂ T₂) -
        (∑ T₁ ∈ S, T₁.sgn • g₁ T₁) * (∑ T₂ ∈ S, T₂.sgn • g₂ T₂)) *
        (∑ T₃ ∈ S, T₃.sgn • f₃ T₃) =
      ∑ p ∈ S ×ˢ (S ×ˢ S),
        (p.1.sgn * p.2.1.sgn * p.2.2.sgn) •
          ((f₁ p.1 * f₂ p.2.1 - g₁ p.1 * g₂ p.2.1) * f₃ p.2.2) := by
  have hprod : ∀ a b : PlaneTernaryTree ℤ → TildeCH2,
      (∑ T₁ ∈ S, T₁.sgn • a T₁) * (∑ T₂ ∈ S, T₂.sgn • b T₂) =
        ∑ T₁ ∈ S, ∑ T₂ ∈ S, (T₁.sgn * T₂.sgn) • (a T₁ * b T₂) := fun a b ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T₂ _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hprod f₁ f₂, hprod g₁ g₂, ← Finset.sum_sub_distrib, Finset.sum_mul,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_product]
  refine Finset.sum_congr rfl fun T₂ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T₃ _ ↦ ?_
  rw [ ← smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]

private lemma projL_sum_tildeU_zero (n : ℕ) :
    projL (∑ p ∈ PlaneTernaryTree.rvTwoSet n ×ˢ
          (PlaneTernaryTree.rvTwoSet n ×ˢ PlaneTernaryTree.rvTwoSet n),
        (p.1.sgn * p.2.1.sgn * p.2.2.sgn) • tildeU p.1.val p.2.1.val p.2.2.val) = 0 := by
  let S := PlaneTernaryTree.rvTwoSet n
  let triples := S ×ˢ (S ×ˢ S)
  let F (p : PlaneTernaryTree ℤ × PlaneTernaryTree ℤ × PlaneTernaryTree ℤ) : TildeCH2 :=
    (p.1.sgn * p.2.1.sgn * p.2.2.sgn) • tildeU p.1.val p.2.1.val p.2.2.val
  let σ (p : PlaneTernaryTree ℤ × PlaneTernaryTree ℤ × PlaneTernaryTree ℤ) :
      PlaneTernaryTree ℤ × PlaneTernaryTree ℤ × PlaneTernaryTree ℤ :=
    (p.1, p.2.1.inv, p.2.2.inv)
  have hbij : ∑ p ∈ triples, F p = ∑ p ∈ triples, F (σ p) :=
    Finset.sum_nbij' σ σ
      (fun ⟨T₁, T₂, T₃⟩ hp ↦ by
        rw [Finset.mem_product, Finset.mem_product] at hp ⊢
        exact ⟨hp.1, PlaneTernaryTree.inv_mem_rvTwoSet_iff.mpr hp.2.1,
          PlaneTernaryTree.inv_mem_rvTwoSet_iff.mpr hp.2.2⟩)
      (fun ⟨T₁, T₂, T₃⟩ hp ↦ by
        rw [Finset.mem_product, Finset.mem_product] at hp ⊢
        exact ⟨hp.1, PlaneTernaryTree.inv_mem_rvTwoSet_iff.mpr hp.2.1,
          PlaneTernaryTree.inv_mem_rvTwoSet_iff.mpr hp.2.2⟩)
      (fun ⟨T₁, T₂, T₃⟩ _ ↦ by simp [σ])
      (fun ⟨T₁, T₂, T₃⟩ _ ↦ by simp [σ])
      (fun ⟨T₁, T₂, T₃⟩ _ ↦ by simp [σ])
  refine eq_zero_of_add_self_eq_zero_ch2 ?_
  rw [← projL_add]
  nth_rw 2 [hbij]
  rw [← Finset.sum_add_distrib, projL_sum]
  refine Finset.sum_eq_zero fun ⟨T₁, T₂, T₃⟩ hp ↦ ?_
  rw [Finset.mem_product, Finset.mem_product] at hp
  have hv₂ := PlaneTernaryTree.val_inv_add_val_of_mem_rvTwoSet hp.2.1
  have hv₃ := PlaneTernaryTree.val_inv_add_val_of_mem_rvTwoSet hp.2.2
  dsimp only [F, σ]
  rw [PlaneTernaryTree.sgn_inv, PlaneTernaryTree.sgn_inv, ← smul_add, projL_smul,
    show T₂.inv.val = T₃.val + T₃.inv.val - T₂.val by linarith,
    projL_tildeU_add_tildeU_eq_zero, smul_zero]

private lemma projL_sum_tildeU_one (n : ℕ) :
    projL (∑ p ∈ PlaneTernaryTree.rvTwoSet n ×ˢ
          (PlaneTernaryTree.rvTwoSet n ×ˢ PlaneTernaryTree.rvTwoSet n),
        (p.1.sgn * p.2.1.sgn * p.2.2.sgn) • tildeU (p.2.1.val + 1) p.1.val p.2.2.val) = 0 := by
  let S := PlaneTernaryTree.rvTwoSet n
  let triples := S ×ˢ (S ×ˢ S)
  let F (p : PlaneTernaryTree ℤ × PlaneTernaryTree ℤ × PlaneTernaryTree ℤ) : TildeCH2 :=
    (p.1.sgn * p.2.1.sgn * p.2.2.sgn) • tildeU (p.2.1.val + 1) p.1.val p.2.2.val
  let σ (p : PlaneTernaryTree ℤ × PlaneTernaryTree ℤ × PlaneTernaryTree ℤ) :
      PlaneTernaryTree ℤ × PlaneTernaryTree ℤ × PlaneTernaryTree ℤ :=
    (p.1.inv, p.2.1, p.2.2.inv)
  have hbij : ∑ p ∈ triples, F p = ∑ p ∈ triples, F (σ p) :=
    Finset.sum_nbij' σ σ
      (fun ⟨T₁, T₂, T₃⟩ hp ↦ by
        rw [Finset.mem_product, Finset.mem_product] at hp ⊢
        exact ⟨PlaneTernaryTree.inv_mem_rvTwoSet_iff.mpr hp.1, hp.2.1,
          PlaneTernaryTree.inv_mem_rvTwoSet_iff.mpr hp.2.2⟩)
      (fun ⟨T₁, T₂, T₃⟩ hp ↦ by
        rw [Finset.mem_product, Finset.mem_product] at hp ⊢
        exact ⟨PlaneTernaryTree.inv_mem_rvTwoSet_iff.mpr hp.1, hp.2.1,
          PlaneTernaryTree.inv_mem_rvTwoSet_iff.mpr hp.2.2⟩)
      (fun ⟨T₁, T₂, T₃⟩ _ ↦ by simp [σ])
      (fun ⟨T₁, T₂, T₃⟩ _ ↦ by simp [σ])
      (fun ⟨T₁, T₂, T₃⟩ _ ↦ by simp [σ])
  refine eq_zero_of_add_self_eq_zero_ch2 ?_
  rw [← projL_add]
  nth_rw 2 [hbij]
  rw [← Finset.sum_add_distrib, projL_sum]
  refine Finset.sum_eq_zero fun ⟨T₁, T₂, T₃⟩ hp ↦ ?_
  rw [Finset.mem_product, Finset.mem_product] at hp
  have hv₁ := PlaneTernaryTree.val_inv_add_val_of_mem_rvTwoSet hp.1
  have hv₃ := PlaneTernaryTree.val_inv_add_val_of_mem_rvTwoSet hp.2.2
  dsimp only [F, σ]
  rw [PlaneTernaryTree.sgn_inv, PlaneTernaryTree.sgn_inv, ← smul_add, projL_smul,
    show T₁.inv.val = T₃.val + T₃.inv.val - T₁.val by linarith,
    projL_tildeU_add_tildeU_eq_zero, smul_zero]

private lemma projL_treeSumE_step_zero (n : ℕ) :
    projL ((PlaneTernaryTree.treeSumE n * PlaneTernaryTree.treeSumE n -
        shift (-1) (PlaneTernaryTree.treeSumE n) *
          shift (-1) (PlaneTernaryTree.treeSumE n)) *
        PlaneTernaryTree.treeSumE n) =
      projL (PlaneTernaryTree.treeSumE (n + 1)) := by
  have hE0 : PlaneTernaryTree.treeSumE n =
      ∑ T ∈ PlaneTernaryTree.rvTwoSet n, T.sgn • tildeH T.val :=
    PlaneTernaryTree.treeSumE_def n
  have hEm1 : shift (-1) (PlaneTernaryTree.treeSumE n) =
      ∑ T ∈ PlaneTernaryTree.rvTwoSet n, T.sgn • tildeH (T.val - 1) := by
    rw [shift_treeSumE_eq_sum]
    exact Finset.sum_congr rfl fun T _ ↦ by rw [sub_eq_add_neg]
  rw [hEm1]
  nth_rw 1 [hE0]; nth_rw 1 [hE0]; nth_rw 1 [hE0]
  rw [triple_sum_sub_mul]
  have hterm :
      ∀ p : PlaneTernaryTree ℤ × PlaneTernaryTree ℤ × PlaneTernaryTree ℤ,
        (p.1.sgn * p.2.1.sgn * p.2.2.sgn) •
          ((tildeH p.1.val * tildeH p.2.1.val -
              tildeH (p.1.val - 1) * tildeH (p.2.1.val - 1)) * tildeH p.2.2.val) =
        (p.1.sgn * p.2.1.sgn * p.2.2.sgn) •
            (tildeH p.2.1.val * tildeH (p.1.val + p.2.2.val + 0)) +
          (p.1.sgn * p.2.1.sgn * p.2.2.sgn) • tildeU p.1.val p.2.1.val p.2.2.val := fun p ↦ by
    rw [tildeH_mul_sub_pred_mul_pred, add_zero,
      ← sub_add_cancel (tildeH (p.1.val + p.2.1.val) * tildeH p.2.2.val)
        (tildeH p.2.1.val * tildeH (p.1.val + p.2.2.val)),
      tildeH_add_mul_sub_mul_add, add_comm (tildeU _ _ _), smul_add]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← shift_treeSumE_succ 0 n, shift_zero, projL_add,
    projL_sum_tildeU_zero n, add_zero]

private lemma projL_treeSumE_step_one (n : ℕ) :
    projL ((PlaneTernaryTree.treeSumE n * PlaneTernaryTree.treeSumE n -
        shift (-2) (PlaneTernaryTree.treeSumE n) * PlaneTernaryTree.treeSumE n) *
        shift (-1) (PlaneTernaryTree.treeSumE n)) =
      projL (shift (-1) (PlaneTernaryTree.treeSumE (n + 1))) := by
  have hE0 : PlaneTernaryTree.treeSumE n =
      ∑ T ∈ PlaneTernaryTree.rvTwoSet n, T.sgn • tildeH T.val :=
    PlaneTernaryTree.treeSumE_def n
  have hEm1 : shift (-1) (PlaneTernaryTree.treeSumE n) =
      ∑ T ∈ PlaneTernaryTree.rvTwoSet n, T.sgn • tildeH (T.val - 1) := by
    rw [shift_treeSumE_eq_sum]
    exact Finset.sum_congr rfl fun T _ ↦ by rw [sub_eq_add_neg]
  have hEm2 : shift (-2) (PlaneTernaryTree.treeSumE n) =
      ∑ T ∈ PlaneTernaryTree.rvTwoSet n, T.sgn • tildeH (T.val - 2) := by
    rw [shift_treeSumE_eq_sum]
    exact Finset.sum_congr rfl fun T _ ↦ by rw [sub_eq_add_neg]
  rw [hEm1, hEm2]
  nth_rw 1 [hE0]; nth_rw 1 [hE0]; nth_rw 1 [hE0]
  rw [triple_sum_sub_mul]
  have hterm :
      ∀ p : PlaneTernaryTree ℤ × PlaneTernaryTree ℤ × PlaneTernaryTree ℤ,
        (p.1.sgn * p.2.1.sgn * p.2.2.sgn) •
          ((tildeH p.1.val * tildeH p.2.1.val -
              tildeH (p.1.val - 2) * tildeH p.2.1.val) * tildeH (p.2.2.val - 1)) =
        (p.1.sgn * p.2.1.sgn * p.2.2.sgn) •
            (tildeH p.2.1.val * tildeH (p.1.val + p.2.2.val + (-1))) +
          (p.1.sgn * p.2.1.sgn * p.2.2.sgn) •
            tildeU (p.2.1.val + 1) p.1.val p.2.2.val := fun p ↦ by
    rw [tildeH_mul_sub_sub_two_mul,
      ← sub_add_cancel
        ((tildeH (p.2.1.val + p.1.val) + tildeH (p.2.1.val - p.1.val)) * tildeH (p.2.2.val - 1))
        (tildeH p.2.1.val * tildeH (p.1.val + p.2.2.val - 1)),
      tildeH_add_add_sub_mul_sub_mul, ← sub_eq_add_neg, add_comm (tildeU _ _ _), smul_add]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← shift_treeSumE_succ (-1) n, projL_add,
    projL_sum_tildeU_one n, add_zero]

private theorem projL_tildeErr_eq_pair (n : ℕ) :
    projL (tildeErrZero n) = projL (PlaneTernaryTree.treeSumE n) ∧
      projL (tildeErrOne n) = projL (shift (-1) (PlaneTernaryTree.treeSumE n)) := by
  induction n with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [tildeErrOne_zero, PlaneTernaryTree.treeSumE_zero, shift_tildeH]
    norm_num
  | succ n ih =>
    rcases ih with ⟨ih₀, ih₁⟩
    refine ⟨?_, ?_⟩
    · rw [tildeErrZero_succ, projL_mul, projL_sub, projL_mul, projL_mul, ih₀, ih₁,
        ← projL_mul, ← projL_mul, ← projL_sub, ← projL_mul]
      exact projL_treeSumE_step_zero n
    · rw [tildeErrOne_succ, two_nsmul, projL_mul, projL_sub, projL_add, projL_mul,
        projL_mul, projL_mul, ih₀, ih₁, ← projL_mul, ← projL_mul, ← projL_mul,
        ← projL_add, ← projL_sub, ← projL_mul]
      have h1 : tildeH 1 * shift (-1) (PlaneTernaryTree.treeSumE n) =
          shift (-2) (PlaneTernaryTree.treeSumE n) + PlaneTernaryTree.treeSumE n := by
        rw [tildeH_one_mul_eq_shift, shift_shift, shift_shift,
          show (-1 : ℤ) + -1 = -2 by norm_num, show (1 : ℤ) + -1 = 0 by norm_num, shift_zero]
      have halg :
          let E := PlaneTernaryTree.treeSumE n
          (E * E + E * E - (shift (-2) E + E) * E) * shift (-1) E =
            (E * E - shift (-2) E * E) * shift (-1) E := by
        intro E
        rw [add_mul]
        congr 1
        abel
      rw [h1, halg]
      exact projL_treeSumE_step_one n

/-- For every $n \in \mathbb{N}$, the $L$-projection of $\tilde{\mathrm{err}}(n, 0)$ equals the
$L$-projection of the signed radius-value tree sum $E(n)$. -/
theorem projL_tildeErrZero_eq_projL_treeSumE (n : ℕ) :
    projL (tildeErrZero n) = projL (PlaneTernaryTree.treeSumE n) :=
  (projL_tildeErr_eq_pair n).1

/-- For every $n \in \mathbb{N}$, $\tilde{\mathrm{err}}(n, 0) - E(n)$ lies in the kernel of $L$. -/
theorem projL_tildeErrZero_sub_treeSumE_eq_zero (n : ℕ) :
    projL (tildeErrZero n - PlaneTernaryTree.treeSumE n) = 0 := by
  rw [projL_sub, projL_tildeErrZero_eq_projL_treeSumE, sub_self]

/-- Congruence $\tilde{\mathrm{err}}(n, 0) \equiv E(n) \pmod{\ker(L)}$ expressed via membership in
`TildeCH2.kerLSubmodule`. -/
theorem tildeErrZero_sub_treeSumE_mem_kerLSubmodule (n : ℕ) :
    tildeErrZero n - PlaneTernaryTree.treeSumE n ∈ kerLSubmodule :=
  mem_kerLSubmodule_iff.mpr (projL_tildeErrZero_sub_treeSumE_eq_zero n)

/-- For every $n \in \mathbb{N}$, the $L$-projection of $\tilde{\mathrm{err}}(n, 1)$ equals the
$L$-projection of the shifted tree sum $S_{-1}(E(n))$. -/
theorem projL_tildeErrOne_eq_projL_shift_treeSumE (n : ℕ) :
    projL (tildeErrOne n) = projL (shift (-1) (PlaneTernaryTree.treeSumE n)) :=
  (projL_tildeErr_eq_pair n).2

/-- For every $n \in \mathbb{N}$, $\tilde{\mathrm{err}}(n, 1) - S_{-1}(E(n))$ lies in the kernel of
$L$. -/
theorem projL_tildeErrOne_sub_shift_treeSumE_eq_zero (n : ℕ) :
    projL (tildeErrOne n - shift (-1) (PlaneTernaryTree.treeSumE n)) = 0 := by
  rw [projL_sub, projL_tildeErrOne_eq_projL_shift_treeSumE, sub_self]

/-- Congruence $\tilde{\mathrm{err}}(n, 1) \equiv S_{-1}(E(n)) \pmod{\ker(L)}$ expressed via
membership in `TildeCH2.kerLSubmodule`. -/
theorem tildeErrOne_sub_shift_treeSumE_mem_kerLSubmodule (n : ℕ) :
    tildeErrOne n - shift (-1) (PlaneTernaryTree.treeSumE n) ∈ kerLSubmodule :=
  mem_kerLSubmodule_iff.mpr (projL_tildeErrOne_sub_shift_treeSumE_eq_zero n)

end TildeCH2

/-! ### Degree-$t$ Homogeneous Polynomial Realization of $\mathrm{CH}_2$ -/

namespace CH2

/-- Predicate asserting that every nonzero $h_i$-coefficient of $x \in \mathrm{CH}_2$ has index
$i \le t$ with $i \equiv t \pmod{2}$, ensuring that $(u_1 u_2)^{(t - i) / 2} h_i(u_1, u_2)$ has
exact total degree $t$. -/
def IsSupportedParityLe (t : ℕ) (x : CH2) : Prop :=
  ∀ i, x.coeff i ≠ 0 → i ≤ t ∧ i % 2 = t % 2

/-- Definitional expansion of `CH2.IsSupportedParityLe`. -/
theorem isSupportedParityLe_def (t : ℕ) (x : CH2) :
    IsSupportedParityLe t x ↔ ∀ i, x.coeff i ≠ 0 → i ≤ t ∧ i % 2 = t % 2 := Iff.rfl

@[simp]
theorem IsSupportedParityLe.zero (t : ℕ) : IsSupportedParityLe t 0 := fun i h ↦
  False.elim (h (coeff_zero i))

@[simp, grind =]
theorem isSupportedParityLe_h_iff {t i : ℕ} :
    IsSupportedParityLe t (h i) ↔ i ≤ t ∧ i % 2 = t % 2 := by
  constructor
  · intro hx
    exact hx i (by simp)
  · rintro ⟨hle, hpar⟩ j hj
    rw [coeff_h] at hj
    split_ifs at hj with hij
    · subst hij; exact ⟨hle, hpar⟩
    · exact False.elim (hj rfl)

/-- Closure of `CH2.IsSupportedParityLe` under addition. -/
theorem IsSupportedParityLe.add {t : ℕ} {x y : CH2}
    (hx : IsSupportedParityLe t x) (hy : IsSupportedParityLe t y) :
    IsSupportedParityLe t (x + y) := by
  intro i hi
  rw [coeff_add] at hi
  by_cases hxi : x.coeff i = 0
  · rw [hxi, zero_add] at hi; exact hy i hi
  · exact hx i hxi

/-- Closure of `CH2.IsSupportedParityLe` under negation. -/
theorem IsSupportedParityLe.neg {t : ℕ} {x : CH2}
    (hx : IsSupportedParityLe t x) : IsSupportedParityLe t (-x) := by
  intro i hi
  rw [coeff_neg, neg_ne_zero] at hi
  exact hx i hi

/-- Closure of `CH2.IsSupportedParityLe` under subtraction. -/
theorem IsSupportedParityLe.sub {t : ℕ} {x y : CH2}
    (hx : IsSupportedParityLe t x) (hy : IsSupportedParityLe t y) :
    IsSupportedParityLe t (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

/-- Closure of `CH2.IsSupportedParityLe` under $\mathbb{Z}$-scalar multiplication. -/
theorem IsSupportedParityLe.zsmul {t : ℕ} (c : ℤ) {x : CH2}
    (hx : IsSupportedParityLe t x) : IsSupportedParityLe t (c • x) := by
  intro i hi
  rw [coeff_smul] at hi
  exact hx i (right_ne_zero_of_mul hi)

/-- Closure of `CH2.IsSupportedParityLe` under $\mathbb{N}$-scalar multiplication. -/
theorem IsSupportedParityLe.nsmul {t : ℕ} (n : ℕ) {x : CH2}
    (hx : IsSupportedParityLe t x) : IsSupportedParityLe t (n • x) := by
  rw [← natCast_zsmul]
  exact hx.zsmul (n : ℤ)

/-- Closure of `CH2.IsSupportedParityLe` under finite sums. -/
theorem isSupportedParityLe_sum {ι : Type*} {t : ℕ} {s : Finset ι} {f : ι → CH2}
    (hf : ∀ a ∈ s, IsSupportedParityLe t (f a)) :
    IsSupportedParityLe t (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Increasing the target degree by $2$ preserves `CH2.IsSupportedParityLe`. -/
theorem IsSupportedParityLe.add_two {t : ℕ} {x : CH2}
    (hx : IsSupportedParityLe t x) : IsSupportedParityLe (t + 2) x := by
  intro i hi
  rcases hx i hi with ⟨hle, hpar⟩
  exact ⟨by omega, by omega⟩

/-- Multiplicative grading of `CH2.IsSupportedParityLe`: the product of a degree-$t_1$ supported
element and a degree-$t_2$ supported element is supported in degree $t_1 + t_2$ with matching
parity. -/
theorem IsSupportedParityLe.mul {t₁ t₂ : ℕ} {x y : CH2}
    (hx : IsSupportedParityLe t₁ x) (hy : IsSupportedParityLe t₂ y) :
    IsSupportedParityLe (t₁ + t₂) (x * y) := by
  rw [eq_sum_h x, eq_sum_h y, Finset.sum_mul]
  refine isSupportedParityLe_sum fun i hi ↦ ?_
  rcases hx i (mem_support_iff.mp hi) with ⟨hi_le, hi_par⟩
  rw [Finset.mul_sum]
  refine isSupportedParityLe_sum fun j hj ↦ ?_
  rcases hy j (mem_support_iff.mp hj) with ⟨hj_le, hj_par⟩
  rw [smul_mul_smul_comm]
  refine IsSupportedParityLe.zsmul _ ?_
  rw [h_mul_h_min]
  refine isSupportedParityLe_sum fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [isSupportedParityLe_h_iff]
  exact ⟨by omega, by omega⟩

private lemma sum_support_coeff_smul_eq_of_subset {M : Type*} [AddCommGroup M]
    (g : ℕ → M) (x : CH2) {s : Finset ℕ} (hs : x.support ⊆ s) :
    ∑ i ∈ x.support, x.coeff i • g i = ∑ i ∈ s, x.coeff i • g i := by
  refine Finset.sum_subset hs fun i _ hnot ↦ ?_
  have hc : x.coeff i = 0 := by
    by_contra hne
    exact hnot (mem_support_iff.mpr hne)
  rw [hc, zero_smul]

/-- The degree-$t$ homogeneous bivariate polynomial realization
$\mathrm{CH}_2 \to \mathbb{Z}[u_1, u_2]$ sending
$h_i \mapsto (u_1 u_2)^{(t - i) / 2} h_i(u_1, u_2)$. -/
noncomputable def evalHomog (t : ℕ) : CH2 →ₗ[ℤ] MvPolynomial (Fin 2) ℤ where
  toFun x :=
    ∑ i ∈ x.support,
      x.coeff i • ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ ((t - i) / 2) *
        MvPolynomial.hsymm (Fin 2) ℤ i)
  map_add' x y := by
    classical
    let g (i : ℕ) : MvPolynomial (Fin 2) ℤ :=
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ ((t - i) / 2) * MvPolynomial.hsymm (Fin 2) ℤ i
    let s := x.support ∪ y.support
    have hxy : (x + y).support ⊆ s := fun i hi ↦ by
      rw [mem_support_iff, coeff_add] at hi
      rw [Finset.mem_union, mem_support_iff, mem_support_iff]
      by_cases hxi : x.coeff i = 0
      · rw [hxi, zero_add] at hi; exact Or.inr hi
      · exact Or.inl hxi
    rw [sum_support_coeff_smul_eq_of_subset g (x + y) hxy,
      sum_support_coeff_smul_eq_of_subset g x Finset.subset_union_left,
      sum_support_coeff_smul_eq_of_subset g y Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_add, add_smul]
  map_smul' c x := by
    let g (i : ℕ) : MvPolynomial (Fin 2) ℤ :=
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ ((t - i) / 2) * MvPolynomial.hsymm (Fin 2) ℤ i
    have hcx : (c • x).support ⊆ x.support := fun i hi ↦ by
      rw [mem_support_iff, coeff_smul] at hi
      exact mem_support_iff.mpr (right_ne_zero_of_mul hi)
    simp only [RingHom.id_apply]
    rw [sum_support_coeff_smul_eq_of_subset g (c • x) hcx, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_smul, mul_smul]

/-- Explicit support-sum formula for `CH2.evalHomog`. -/
theorem evalHomog_def (t : ℕ) (x : CH2) :
    evalHomog t x =
      ∑ i ∈ x.support,
        x.coeff i • ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ ((t - i) / 2) *
          MvPolynomial.hsymm (Fin 2) ℤ i) := by rfl

@[simp, grind =]
theorem evalHomog_h (t i : ℕ) :
    evalHomog t (h i) =
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ ((t - i) / 2) *
        MvPolynomial.hsymm (Fin 2) ℤ i := by
  have hsup : (h i).support = {i} := by
    ext j
    rw [mem_support_iff, coeff_h, Finset.mem_singleton]
    split_ifs with hij
    · simp [hij]
    · simp [Ne.symm hij]
  rw [evalHomog_def, hsup, Finset.sum_singleton]
  simp

/-- Raising the target degree by $2$ multiplies `CH2.evalHomog` by $u_1 u_2$ on parity-supported
elements. -/
theorem evalHomog_add_two {t : ℕ} {x : CH2} (hx : IsSupportedParityLe t x) :
    evalHomog (t + 2) x = MvPolynomial.X 0 * MvPolynomial.X 1 * evalHomog t x := by
  rw [evalHomog_def, evalHomog_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ t := (hx i (mem_support_iff.mp hi)).1
  have hdiv : (t + 2 - i) / 2 = (t - i) / 2 + 1 := by omega
  rw [hdiv, pow_succ, mul_smul_comm]
  congr 1
  ring

private lemma evalHomog_mul_basis {t₁ t₂ i j : ℕ}
    (hi_le : i ≤ t₁) (hi_par : i % 2 = t₁ % 2)
    (hj_le : j ≤ t₂) (hj_par : j % 2 = t₂ % 2) :
    evalHomog (t₁ + t₂) (h i * h j) = evalHomog t₁ (h i) * evalHomog t₂ (h j) := by
  let P : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 * MvPolynomial.X 1
  rw [h_mul_h_min, map_sum, evalHomog_h, evalHomog_h]
  change ∑ k ∈ Finset.range (min i j + 1),
      evalHomog (t₁ + t₂) (h (Int.natAbs ((j : ℤ) - (i : ℤ)) + 2 * k)) =
    (P ^ ((t₁ - i) / 2) * MvPolynomial.hsymm (Fin 2) ℤ i) *
      (P ^ ((t₂ - j) / 2) * MvPolynomial.hsymm (Fin 2) ℤ j)
  have hrhs :
      (P ^ ((t₁ - i) / 2) * MvPolynomial.hsymm (Fin 2) ℤ i) *
        (P ^ ((t₂ - j) / 2) * MvPolynomial.hsymm (Fin 2) ℤ j) =
      P ^ ((t₁ - i) / 2 + (t₂ - j) / 2) *
        (MvPolynomial.hsymm (Fin 2) ℤ i * MvPolynomial.hsymm (Fin 2) ℤ j) := by
    rw [pow_add]; ring
  rw [hrhs, hsymm_fin_two_mul_min, Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun m ↦ min i j - m) (fun k ↦ min i j - k)
    (fun m hm ↦ by rw [Finset.mem_range] at hm ⊢; omega)
    (fun k hk ↦ by rw [Finset.mem_range] at hk ⊢; omega)
    (fun m hm ↦ by rw [Finset.mem_range] at hm; omega)
    (fun k hk ↦ by rw [Finset.mem_range] at hk; omega) fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  set k := min i j - m
  have hm_eq : m = min i j - k := by omega
  have hdeg : i + j - 2 * m = Int.natAbs ((j : ℤ) - (i : ℤ)) + 2 * k := by omega
  have hexp :
      (t₁ - i) / 2 + (t₂ - j) / 2 + m =
        (t₁ + t₂ - (Int.natAbs ((j : ℤ) - (i : ℤ)) + 2 * k)) / 2 := by omega
  rw [evalHomog_h, hdeg, ← mul_assoc, ← pow_add, hexp]

/-- Multiplicative compatibility of `CH2.evalHomog`: if $x$ is supported in degree $t_1$ and $y$ is
supported in degree $t_2$ with matching parities, then `evalHomog` sends $x y \in \mathrm{CH}_2$ to
the product of their homogeneous polynomial realizations in degree $t_1 + t_2$. -/
theorem evalHomog_mul {t₁ t₂ : ℕ} {x y : CH2}
    (hx : IsSupportedParityLe t₁ x) (hy : IsSupportedParityLe t₂ y) :
    evalHomog (t₁ + t₂) (x * y) = evalHomog t₁ x * evalHomog t₂ y := by
  let sx := x.support
  let sy := y.support
  let cx := x.coeff
  let cy := y.coeff
  have hx_eq : x = ∑ i ∈ sx, cx i • h i := eq_sum_h x
  have hy_eq : y = ∑ j ∈ sy, cy j • h j := eq_sum_h y
  rw [hx_eq, hy_eq, Finset.sum_mul, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases hx i (mem_support_iff.mp hi) with ⟨hi_le, hi_par⟩
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases hy j (mem_support_iff.mp hj) with ⟨hj_le, hj_par⟩
  rw [smul_mul_smul_comm, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
    smul_mul_smul_comm, evalHomog_mul_basis hi_le hi_par hj_le hj_par]

private lemma isHomogeneous_sum_finset {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℤ) (d : ℕ) (hf : ∀ a ∈ s, (f a).IsHomogeneous d) :
    (∑ a ∈ s, f a).IsHomogeneous d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_zero (Fin 2) ℤ d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma isHomogeneous_hsymm_fin_two (i : ℕ) :
    (MvPolynomial.hsymm (Fin 2) ℤ i).IsHomogeneous i := by
  rw [hsymm_fin_two_eq_sum]
  refine isHomogeneous_sum_finset _ _ i fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have h0 : (MvPolynomial.X 0 ^ (i - k) : MvPolynomial (Fin 2) ℤ).IsHomogeneous (i - k) := by
    simpa using (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2)).pow (i - k)
  have h1 : (MvPolynomial.X 1 ^ k : MvPolynomial (Fin 2) ℤ).IsHomogeneous k := by
    simpa using (MvPolynomial.isHomogeneous_X ℤ (1 : Fin 2)).pow k
  have hprod := h0.mul h1
  rwa [show i - k + k = i by omega] at hprod

/-- Whenever $x \in \mathrm{CH}_2$ satisfies `IsSupportedParityLe t x`, its polynomial realization
`evalHomog t x` is homogeneous of total degree $t$ in $(u_1, u_2)$. -/
theorem isHomogeneous_evalHomog {t : ℕ} {x : CH2} (hx : IsSupportedParityLe t x) :
    (evalHomog t x).IsHomogeneous t := by
  rw [evalHomog_def]
  refine isHomogeneous_sum_finset _ _ t fun i hi ↦ ?_
  rcases hx i (mem_support_iff.mp hi) with ⟨hle, hpar⟩
  have hX01 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X ℤ 0).mul (MvPolynomial.isHomogeneous_X ℤ 1)
  have hpow :
      ((MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ ((t - i) / 2)).IsHomogeneous
        (2 * ((t - i) / 2)) := by
    simpa [Nat.mul_comm] using hX01.pow ((t - i) / 2)
  have hmon := hpow.mul (isHomogeneous_hsymm_fin_two i)
  rw [show 2 * ((t - i) / 2) + i = t by omega] at hmon
  rw [show x.coeff i •
        ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ ((t - i) / 2) * MvPolynomial.hsymm (Fin 2) ℤ i) =
      MvPolynomial.C (x.coeff i) *
        ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ ((t - i) / 2) * MvPolynomial.hsymm (Fin 2) ℤ i) by
    rw [MvPolynomial.C_mul']]
  simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (x.coeff i)).mul hmon

/-- The $L$-projection of the signed tree sum $E(n)$ has all nonzero $h_i$-coefficients bounded by
$2 \cdot 3^n$ and of even index. -/
theorem isSupportedParityLe_projL_treeSumE (n : ℕ) :
    IsSupportedParityLe (2 * 3 ^ n) (TildeCH2.projL (PlaneTernaryTree.treeSumE n)) := by
  rw [PlaneTernaryTree.treeSumE_def, TildeCH2.projL_sum]
  refine isSupportedParityLe_sum fun T hT ↦ ?_
  rw [TildeCH2.projL_smul]
  refine IsSupportedParityLe.zsmul _ ?_
  rw [TildeCH2.projL_tildeH]
  refine IsSupportedParityLe.zsmul _ ?_
  have hrv : PlaneTernaryTree.IsRVTree n T := (PlaneTernaryTree.mem_rvTwoSet_iff.mp hT).1
  have habs : |T.val| ≤ (2 * 3 ^ n : ℕ) := by
    exact_mod_cast PlaneTernaryTree.abs_val_le_of_mem_rvTwoSet hT
  have htau_nn : 0 ≤ tau T.val := hrv.tau_val_nonneg
  have htau_le : tau T.val ≤ |T.val| := by
    rw [tau_def, abs_eq_max_neg, abs_eq_max_neg]; omega
  have heven_tau : Even (tau T.val).toNat := by
    rw [← Int.even_natCast, Int.toNat_of_nonneg htau_nn, even_tau_iff]
    exact hrv.even_val
  rcases heven_tau with ⟨m, hm⟩
  rw [isSupportedParityLe_h_iff]
  exact ⟨by omega, by omega⟩

/-- The $L$-projection of the shifted tree sum $S_{-1}(E(n))$ has all nonzero $h_i$-coefficients
bounded by $2 \cdot 3^n - 1$ and of odd index. -/
theorem isSupportedParityLe_projL_shift_treeSumE (n : ℕ) :
    IsSupportedParityLe (2 * 3 ^ n - 1)
      (TildeCH2.projL (TildeCH2.shift (-1) (PlaneTernaryTree.treeSumE n))) := by
  have h3pos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  rw [PlaneTernaryTree.treeSumE_def, map_sum, TildeCH2.projL_sum]
  refine isSupportedParityLe_sum fun T hT ↦ ?_
  rw [LinearMap.map_smul, TildeCH2.shift_tildeH, TildeCH2.projL_smul]
  refine IsSupportedParityLe.zsmul _ ?_
  rw [TildeCH2.projL_tildeH]
  by_cases hv0 : T.val = 0
  · rw [hv0]; simp
  · refine IsSupportedParityLe.zsmul _ ?_
    have hrv : PlaneTernaryTree.IsRVTree n T := (PlaneTernaryTree.mem_rvTwoSet_iff.mp hT).1
    have habs : |T.val| ≤ (2 * 3 ^ n : ℕ) := by
      exact_mod_cast PlaneTernaryTree.abs_val_le_of_mem_rvTwoSet hT
    rcases hrv.even_val with ⟨m, hm⟩
    rw [isSupportedParityLe_h_iff]
    rcases lt_or_gt_of_ne hv0 with hneg | hpos
    · have hlt : T.val + (-1) < -1 := by omega
      rw [tau_of_lt_neg_one hlt]
      rw [abs_of_neg hneg] at habs
      exact ⟨by omega, by omega⟩
    · have hnn : 0 ≤ T.val + (-1) := by omega
      rw [tau_of_nonneg hnn]
      rw [abs_of_pos hpos] at habs
      exact ⟨by omega, by omega⟩

/-- The $L$-projection of $\tilde{\mathrm{err}}(n, 0)$ satisfies
`IsSupportedParityLe (2 * 3 ^ n)`. -/
theorem isSupportedParityLe_projL_tildeErrZero (n : ℕ) :
    IsSupportedParityLe (2 * 3 ^ n) (TildeCH2.projL (TildeCH2.tildeErrZero n)) := by
  rw [TildeCH2.projL_tildeErrZero_eq_projL_treeSumE]
  exact isSupportedParityLe_projL_treeSumE n

/-- The $L$-projection of $\tilde{\mathrm{err}}(n, 1)$ satisfies
`IsSupportedParityLe (2 * 3 ^ n - 1)`. -/
theorem isSupportedParityLe_projL_tildeErrOne (n : ℕ) :
    IsSupportedParityLe (2 * 3 ^ n - 1) (TildeCH2.projL (TildeCH2.tildeErrOne n)) := by
  rw [TildeCH2.projL_tildeErrOne_eq_projL_shift_treeSumE]
  exact isSupportedParityLe_projL_shift_treeSumE n

end CH2

/-! ### Evaluation Bridge to Leading-Coefficient Polynomials in $\mathbb{Z}[u_1, u_2]$ -/

section EvaluationBridge

open MvPolynomial

private lemma evalHomog_two_h_two :
    CH2.evalHomog 2 (CH2.h 2) = X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 := by
  rw [CH2.evalHomog_h, hsymm_fin_two_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_self, Nat.zero_div, pow_zero, one_mul, Nat.reduceSub, pow_one]
  ring

private lemma evalHomog_one_h_one :
    CH2.evalHomog 1 (CH2.h 1) = X 0 + X 1 := by
  rw [CH2.evalHomog_h, hsymm_fin_two_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_self, Nat.zero_div, pow_zero, one_mul, Nat.reduceSub, pow_one]
  ring

private theorem nrs2ErrLead_eq_evalHomog_pair (n : ℕ) :
    nrs2ErrLeadZero n = CH2.evalHomog (2 * 3 ^ n) (TildeCH2.projL (TildeCH2.tildeErrZero n)) ∧
      nrs2ErrLeadOne n =
        CH2.evalHomog (2 * 3 ^ n - 1) (TildeCH2.projL (TildeCH2.tildeErrOne n)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [Nat.reducePow, mul_one, nrs2ErrLeadZero_zero, TildeCH2.tildeErrZero_zero,
        TildeCH2.projL_tildeH, tau_of_nonneg (by omega : (0 : ℤ) ≤ 2), Int.reduceAdd,
        Int.sign_eq_one_of_pos (by omega : (0 : ℤ) < 3), one_smul]
      exact evalHomog_two_h_two.symm
    · simp only [Nat.reducePow, mul_one, Nat.reduceSub, nrs2ErrLeadOne_zero,
        TildeCH2.tildeErrOne_zero, TildeCH2.projL_tildeH,
        tau_of_nonneg (by omega : (0 : ℤ) ≤ 1), Int.reduceAdd,
        Int.sign_eq_one_of_pos (by omega : (0 : ℤ) < 2), one_smul]
      exact evalHomog_one_h_one.symm
  | succ n ih =>
    rcases ih with ⟨ih₀, ih₁⟩
    set k := 2 * 3 ^ n
    have hk_ge : 2 ≤ k := by
      have := Nat.one_le_pow n 3 (by decide)
      omega
    set z₀ := TildeCH2.projL (TildeCH2.tildeErrZero n)
    set z₁ := TildeCH2.projL (TildeCH2.tildeErrOne n)
    have hz₀ : CH2.IsSupportedParityLe k z₀ := CH2.isSupportedParityLe_projL_tildeErrZero n
    have hz₁ : CH2.IsSupportedParityLe (k - 1) z₁ := CH2.isSupportedParityLe_projL_tildeErrOne n
    have hz₀_sq : CH2.IsSupportedParityLe (k + k) (z₀ * z₀) := hz₀.mul hz₀
    have hz₁_sq_sub : CH2.IsSupportedParityLe ((k - 1) + (k - 1)) (z₁ * z₁) := hz₁.mul hz₁
    have hkk_eq : (k - 1) + (k - 1) + 2 = k + k := by omega
    have hz₁_sq : CH2.IsSupportedParityLe (k + k) (z₁ * z₁) := hkk_eq ▸ hz₁_sq_sub.add_two
    refine ⟨?_, ?_⟩
    · have hk_succ : 2 * 3 ^ (n + 1) = (k + k) + k := by simp only [k]; ring
      rw [nrs2ErrLeadZero_succ, TildeCH2.tildeErrZero_succ, TildeCH2.projL_mul,
        TildeCH2.projL_sub, TildeCH2.projL_mul, TildeCH2.projL_mul, hk_succ,
        CH2.evalHomog_mul (hz₀_sq.sub hz₁_sq) hz₀, map_sub, CH2.evalHomog_mul hz₀ hz₀,
        ← hkk_eq, CH2.evalHomog_add_two hz₁_sq_sub, CH2.evalHomog_mul hz₁ hz₁, ← ih₀, ← ih₁]
      ring
    · have hk_succ_one : 2 * 3 ^ (n + 1) - 1 = (k + k) + (k - 1) := by
        have : 2 * 3 ^ (n + 1) = 3 * k := by simp only [k]; ring
        omega
      have hh1_proj : TildeCH2.projL (TildeCH2.tildeH 1) = CH2.h 1 := by
        rw [TildeCH2.projL_tildeH, tau_of_nonneg (by omega : (0 : ℤ) ≤ 1)]
        simp only [Int.reduceAdd, Int.sign_eq_one_of_pos (by omega : (0 : ℤ) < 2), one_smul,
          Int.toNat_one]
      have hh1 : CH2.IsSupportedParityLe 1 (CH2.h 1) := by simp
      have hh1_z₁ : CH2.IsSupportedParityLe k (CH2.h 1 * z₁) := by
        have h1k : 1 + (k - 1) = k := by omega
        exact h1k ▸ hh1.mul hz₁
      have hterm2 : CH2.IsSupportedParityLe (k + k) (CH2.h 1 * z₁ * z₀) := hh1_z₁.mul hz₀
      rw [nrs2ErrLeadOne_succ, TildeCH2.tildeErrOne_succ, TildeCH2.projL_mul,
        TildeCH2.projL_sub, two_nsmul, TildeCH2.projL_add, TildeCH2.projL_mul,
        TildeCH2.projL_mul, TildeCH2.projL_mul, hh1_proj, hk_succ_one,
        CH2.evalHomog_mul ((hz₀_sq.add hz₀_sq).sub hterm2) hz₁, map_sub, map_add,
        CH2.evalHomog_mul hz₀ hz₀, CH2.evalHomog_mul hh1_z₁ hz₀]
      have hev_h1z₁ :
          CH2.evalHomog k (CH2.h 1 * z₁) =
            CH2.evalHomog 1 (CH2.h 1) * CH2.evalHomog (k - 1) z₁ := by
        have h1k : k = 1 + (k - 1) := by omega
        nth_rw 1 [h1k]
        exact CH2.evalHomog_mul hh1 hz₁
      rw [hev_h1z₁, evalHomog_one_h_one, ← ih₀, ← ih₁]
      ring

/-- For every $n \in \mathbb{N}$, the modified leading coefficient polynomial
$\mathrm{err}_0(n, 0) \in \mathbb{Z}[u_1, u_2]$ equals the degree-$(2 \cdot 3^n)$ homogeneous
realization of $L(\tilde{\mathrm{err}}(n, 0))$. -/
theorem nrs2ErrLeadZero_eq_evalHomog_tildeErrZero (n : ℕ) :
    nrs2ErrLeadZero n = CH2.evalHomog (2 * 3 ^ n) (TildeCH2.projL (TildeCH2.tildeErrZero n)) :=
  (nrs2ErrLead_eq_evalHomog_pair n).1

/-- For every $n \in \mathbb{N}$, the modified leading coefficient polynomial
$\mathrm{err}_0(n, 1) \in \mathbb{Z}[u_1, u_2]$ equals the degree-$(2 \cdot 3^n - 1)$ homogeneous
realization of $L(\tilde{\mathrm{err}}(n, 1))$. -/
theorem nrs2ErrLeadOne_eq_evalHomog_tildeErrOne (n : ℕ) :
    nrs2ErrLeadOne n = CH2.evalHomog (2 * 3 ^ n - 1) (TildeCH2.projL (TildeCH2.tildeErrOne n)) :=
  (nrs2ErrLead_eq_evalHomog_pair n).2

/-- Combinatorial tree-sum formula for $\mathrm{err}_0(n, 0) \in \mathbb{Z}[u_1, u_2]$ via the
degree-$(2 \cdot 3^n)$ homogeneous realization of $L(E(n))$. -/
theorem nrs2ErrLeadZero_eq_evalHomog_treeSumE (n : ℕ) :
    nrs2ErrLeadZero n =
      CH2.evalHomog (2 * 3 ^ n) (TildeCH2.projL (PlaneTernaryTree.treeSumE n)) := by
  rw [nrs2ErrLeadZero_eq_evalHomog_tildeErrZero, TildeCH2.projL_tildeErrZero_eq_projL_treeSumE]

/-- Combinatorial tree-sum formula for $\mathrm{err}_0(n, 1) \in \mathbb{Z}[u_1, u_2]$ via the
degree-$(2 \cdot 3^n - 1)$ homogeneous realization of $L(S_{-1}(E(n)))$. -/
theorem nrs2ErrLeadOne_eq_evalHomog_shift_treeSumE (n : ℕ) :
    nrs2ErrLeadOne n =
      CH2.evalHomog (2 * 3 ^ n - 1)
        (TildeCH2.projL (TildeCH2.shift (-1) (PlaneTernaryTree.treeSumE n))) := by
  rw [nrs2ErrLeadOne_eq_evalHomog_tildeErrOne, TildeCH2.projL_tildeErrOne_eq_projL_shift_treeSumE]

end EvaluationBridge

end Papers.arxiv_2602_12494

end
