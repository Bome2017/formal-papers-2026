module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Keshari, Taher I. Mayassi, Madeti
   Prabhakar, Mohamad N. Nasser, "Presentations and Representations of the Multi-Virtual Twin
   Group and Associated Subgroups", arXiv:2605.13090, https://arxiv.org/abs/2605.13090. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.TwinGroup.TwoLocal
public import Papers.arxiv_2605_13090.Classification

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Irreducible

/-!
# Irreducibility of Complex Homogeneous 2-Local Representations of $M_kVT_n$

This module formalizes the irreducibility and reducibility analysis of all complex homogeneous
$2$-local representations $\zeta : M_kVT_n \to^* \mathrm{GL}_n(\mathbb{C})$ for $k \ge 1$ and
$n \ge 3$ from Section 4 of Keshari, Mayassi, Prabhakar, and Nasser (`arXiv:2605.13090`, Theorem
4.4, lines 1146–1380), together with exact repairs and explicit concrete counterexamples for two
statement discrepancies in parts (b) and (c).

## Main declarations

* `Papers.arxiv_2605_13090.isIrreducibleMatrixRep_of_repEquiv`,
  `Papers.arxiv_2605_13090.isIrreducibleMatrixRep_iff_of_repEquiv`: invariance of
  `Representation.IsIrreducibleMatrixRep` under matrix-conjugacy equivalence `RepEquiv`.
* `Papers.arxiv_2605_13090.constVec`, `Papers.arxiv_2605_13090.augHyperplane`,
  `Papers.arxiv_2605_13090.sn_invariant_submodule_cases`,
  `Papers.arxiv_2605_13090.sn_invariant_submodule_dichotomy`: the all-ones vector, the
  zero-coordinate-sum augmentation hyperplane, and the exact $S_n$-swap-invariant proper nonzero
  subspace dichotomy on $\mathbb{C}^n$.
* `Papers.arxiv_2605_13090.not_isIrreducibleMatrixRep_zeta1`: reducibility of $\zeta_1$ for
  $n \ge 2$.
* `Papers.arxiv_2605_13090.not_isIrreducibleMatrixRep_zeta2_iff`,
  `Papers.arxiv_2605_13090.isIrreducibleMatrixRep_zeta2_iff`: exact reducibility and
  irreducibility criteria for $\zeta_2(y)$ ($k \ge 1$, $n \ge 3$).
* `Papers.arxiv_2605_13090.isIrreducibleMatrixRep_zeta3`,
  `Papers.arxiv_2605_13090.isIrreducibleMatrixRep_zeta4`,
  `Papers.arxiv_2605_13090.isIrreducibleMatrixRep_zeta5`,
  `Papers.arxiv_2605_13090.counterexample_theorem_4_4_b_zeta3`,
  `Papers.arxiv_2605_13090.counterexample_theorem_4_4_b_zeta4`,
  `Papers.arxiv_2605_13090.counterexample_theorem_4_4_b_zeta5`: unconditional irreducibility of
  $\zeta_3(y)$, $\zeta_4(y)$, and $\zeta_5(y)$ for all $k \ge 1$, $n \ge 3$, and $y$, plus concrete
  counterexamples at $(k, n) = (1, 3)$ and $y = 1$.
* `Papers.arxiv_2605_13090.not_isIrreducibleMatrixRep_zeta6_iff`,
  `Papers.arxiv_2605_13090.isIrreducibleMatrixRep_zeta6_iff`,
  `Papers.arxiv_2605_13090.not_isIrreducibleMatrixRep_zeta7_iff`,
  `Papers.arxiv_2605_13090.isIrreducibleMatrixRep_zeta7_iff`,
  `Papers.arxiv_2605_13090.zeta6_twinGen_zero_diff_add`,
  `Papers.arxiv_2605_13090.counterexample_theorem_4_4_c_zeta6`,
  `Papers.arxiv_2605_13090.counterexample_theorem_4_4_c_zeta7`: exact irreducibility and
  reducibility criteria for $\zeta_6(z, y)$ and $\zeta_7(z, y)$ ($k \ge 1$, $n \ge 3$), exact
  evaluation on $e_1 - e_2$, plus concrete reducible counterexamples at $(k, n) = (1, 3)$, $y = 1$,
  and $z = 2$.
* `Papers.arxiv_2605_13090.not_isIrreducibleMatrixRep_zeta8_iff`,
  `Papers.arxiv_2605_13090.isIrreducibleMatrixRep_zeta8_iff`: exact reducibility and
  irreducibility criteria for $\zeta_8(a, b, y)$ ($k \ge 1$, $n \ge 3$).
* `Papers.arxiv_2605_13090.theorem_4_4`,
  `Papers.arxiv_2605_13090.irreducibility_of_homogeneous_two_local_rep`: complete repaired
  irreducibility classification across all eight homogeneous $2$-local families under standard Lean
  axioms.

## Source correspondence

* `main.tex` (`arXiv:2605.13090`, Section 4, lines 1146–1380):
  - Theorem 4.4(a) (`not_isIrreducibleMatrixRep_zeta1`, line 1157).
  - Theorem 4.4(b) (`not_isIrreducibleMatrixRep_zeta2_iff`, `isIrreducibleMatrixRep_zeta2_iff`,
    `isIrreducibleMatrixRep_zeta3`, `isIrreducibleMatrixRep_zeta4`,
    `isIrreducibleMatrixRep_zeta5`, lines 1158–1160 and 1171–1235).
  - Theorem 4.4(c) (`not_isIrreducibleMatrixRep_zeta6_iff`, `isIrreducibleMatrixRep_zeta6_iff`,
    `not_isIrreducibleMatrixRep_zeta7_iff`, `isIrreducibleMatrixRep_zeta7_iff`, lines 1161–1162 and
    1236–1305).
  - Theorem 4.4(d) (`not_isIrreducibleMatrixRep_zeta8_iff`, `isIrreducibleMatrixRep_zeta8_iff`,
    lines 1163–1165 and 1307–1379).

## Formalization Notes

Two statement discrepancies occur in Theorem 4.4 of `main.tex`:

1. **Theorem 4.4(b) for $\zeta_3, \zeta_4, \zeta_5$ (`main.tex`, lines 1158–1160 and 1174–1175)**:
   Theorem 4.4(b) states that $\zeta_2, \zeta_3, \zeta_4, \zeta_5$ are reducible if and only if
   $y_{\beta_1} = y_{\beta_2}$ for all $\beta_1, \beta_2$, and lines 1174–1175 state that only
   $\zeta_2$ needs to be checked because $\zeta_3, \zeta_4, \zeta_5$ follow similarly. While
   $\zeta_2$ is indeed reducible when all $y_\beta$ coincide, for $n \ge 3$ the real twin generators
   $s_i$ in $\zeta_3, \zeta_4, \zeta_5$ act on coordinates $\{i, i + 1\}$ via
   $\mathrm{diag}(1, -1)$, $\mathrm{diag}(-1, 1)$, and $\mathrm{diag}(-1, -1)$ respectively, none of
   which preserves either the constant line $\mathbb{C}(1, \dots, 1)^T$ or the augmentation
   hyperplane $\{w \in \mathbb{C}^n \mid \sum_r w_r = 0\}$ after diagonal gauge conjugation. Hence
   $\zeta_3(y)$, $\zeta_4(y)$, and $\zeta_5(y)$ are unconditionally irreducible for all $k \ge 1$,
   $n \ge 3$, and $y$ (`isIrreducibleMatrixRep_zeta3`, `isIrreducibleMatrixRep_zeta4`,
   `isIrreducibleMatrixRep_zeta5`; concrete counterexamples at $(k, n) = (1, 3)$, $y = 1$ in
   `counterexample_theorem_4_4_b_zeta3`, `counterexample_theorem_4_4_b_zeta4`,
   `counterexample_theorem_4_4_b_zeta5`).
2. **Theorem 4.4(c) for $\zeta_6, \zeta_7$ when $y_\beta = y_0$ and $y_0 z = 2$ (`main.tex`, lines
   1161–1162 and 1300)**: Theorem 4.4(c) asserts that $\zeta_6(z, y)$ and $\zeta_7(z, y)$ are
   irreducible for all $z \in \mathbb{C}^\times$ and $y$. On line 1300, the displayed calculation
   writes $\zeta_6'(s_1)(e_2 - e_3) + (e_2 - e_3) = y z e_1$, omitting the $-2 e_3$ term: the actual
   value is $y z e_1 - 2 e_3$ (`zeta6_twinGen_zero_diff_add`). When all $y_\beta$ equal a single
   unit $y_0$ with $y_0 z = 2$, one has $y_0 z e_1 - 2 e_3 = 2(e_1 - e_3) \in H$: $\zeta_6'$
   preserves the augmentation hyperplane $H = \{w \in \mathbb{C}^n \mid \sum_r w_r = 0\}$ (since
   both column sums of $\bigl(\begin{smallmatrix} 1 & 2 \\ 0 & -1 \end{smallmatrix}\bigr)$ equal
   $1$), while $\zeta_7'$ fixes the constant vector $(1, \dots, 1)^T$ (since both row sums of
   $\bigl(\begin{smallmatrix} -1 & 2 \\ 0 & 1 \end{smallmatrix}\bigr)$ equal $1$). Thus $\zeta_6$
   and $\zeta_7$ are reducible if and only if $(\forall \beta_1, \beta_2,\, y_{\beta_1} =
   y_{\beta_2}) \wedge y_0 z = 2$ (`not_isIrreducibleMatrixRep_zeta6_iff`,
   `not_isIrreducibleMatrixRep_zeta7_iff`; concrete counterexamples at $(k, n) = (1, 3)$, $y = 1$,
   $z = 2$ in `counterexample_theorem_4_4_c_zeta6` and `counterexample_theorem_4_4_c_zeta7`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2605_13090

open MultiVirtualTwinGroup

/-! ### Equivalence transfer and diagonal gauge conjugation -/

section GaugeAndEquiv

/-- Matrix-conjugacy equivalence `RepEquiv` transfers irreducibility of complex matrix
representations forward. -/
theorem isIrreducibleMatrixRep_of_repEquiv {G : Type*} [Monoid G] {n : ℕ}
    {ζ₁ ζ₂ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ} (h : RepEquiv ζ₁ ζ₂)
    (h₁ : Representation.IsIrreducibleMatrixRep ζ₁) :
    Representation.IsIrreducibleMatrixRep ζ₂ := by
  rw [repEquiv_def] at h
  obtain ⟨P, hP⟩ := h
  exact Representation.isIrreducibleMatrixRep_of_conj P hP h₁

/-- Equivalent complex matrix representations are simultaneously irreducible or reducible. -/
theorem isIrreducibleMatrixRep_iff_of_repEquiv {G : Type*} [Monoid G] {n : ℕ}
    {ζ₁ ζ₂ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ} (h : RepEquiv ζ₁ ζ₂) :
    Representation.IsIrreducibleMatrixRep ζ₁ ↔ Representation.IsIrreducibleMatrixRep ζ₂ := by
  rw [repEquiv_def] at h
  obtain ⟨P, hP⟩ := h
  exact Representation.isIrreducibleMatrixRep_iff_of_conj P hP

/-- At unit parameter `1`, `virtualSwapTwo 1` coincides with the transposition matrix
`Matrix.GeneralLinearGroup.swapTwo ℂ`. -/
theorem virtualSwapTwo_one : virtualSwapTwo 1 = Matrix.GeneralLinearGroup.swapTwo ℂ := by
  refine Units.ext ?_
  ext a b
  fin_cases a <;> fin_cases b <;> simp

private lemma gaugeDiag_two_conj_eq (y₀ : ℂˣ) (M N : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (h00 : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (N : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
    (h01 : (y₀ : ℂ) * (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (N : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
    (h10 : ((y₀⁻¹ : ℂˣ) : ℂ) * (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      (N : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
    (h11 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (N : Matrix (Fin 2) (Fin 2) ℂ) 1 1) :
    (Matrix.GeneralLinearGroup.gaugeDiag 2 y₀)⁻¹ * M *
      Matrix.GeneralLinearGroup.gaugeDiag 2 y₀ = N := by
  refine Units.ext ?_
  ext a b
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · exact (Matrix.GeneralLinearGroup.gaugeDiag_two_conj_zero_zero y₀ M).trans h00
  · exact (Matrix.GeneralLinearGroup.gaugeDiag_two_conj_zero_one y₀ M).trans h01
  · exact (Matrix.GeneralLinearGroup.gaugeDiag_two_conj_one_zero y₀ M).trans h10
  · exact (Matrix.GeneralLinearGroup.gaugeDiag_two_conj_one_one y₀ M).trans h11

/-- Conjugating `virtualSwapTwo y₁` by `gaugeDiag 2 y₀` rescales its parameter to `y₁ * y₀⁻¹`. -/
theorem gaugeDiag_two_conj_virtualSwapTwo (y₀ y₁ : ℂˣ) :
    (Matrix.GeneralLinearGroup.gaugeDiag 2 y₀)⁻¹ * virtualSwapTwo y₁ *
      Matrix.GeneralLinearGroup.gaugeDiag 2 y₀ = virtualSwapTwo (y₁ * y₀⁻¹) :=
  gaugeDiag_two_conj_eq y₀ _ _ (by simp) (by simp) (by simp [mul_comm]) (by simp)

private lemma gaugeDiag_two_conj_twinMat3 (y₀ : ℂˣ) :
    (Matrix.GeneralLinearGroup.gaugeDiag 2 y₀)⁻¹ * twinMat3 *
      Matrix.GeneralLinearGroup.gaugeDiag 2 y₀ = twinMat3 :=
  gaugeDiag_two_conj_eq y₀ _ _ (by simp) (by simp) (by simp) (by simp)

private lemma gaugeDiag_two_conj_twinMat4 (y₀ : ℂˣ) :
    (Matrix.GeneralLinearGroup.gaugeDiag 2 y₀)⁻¹ * twinMat4 *
      Matrix.GeneralLinearGroup.gaugeDiag 2 y₀ = twinMat4 :=
  gaugeDiag_two_conj_eq y₀ _ _ (by simp) (by simp) (by simp) (by simp)

private lemma gaugeDiag_two_conj_twinMat5 (y₀ : ℂˣ) :
    (Matrix.GeneralLinearGroup.gaugeDiag 2 y₀)⁻¹ * twinMat5 *
      Matrix.GeneralLinearGroup.gaugeDiag 2 y₀ = twinMat5 :=
  gaugeDiag_two_conj_eq y₀ _ _ (by simp) (by simp) (by simp) (by simp)

private lemma gaugeDiag_two_conj_twinMat6 (y₀ z : ℂˣ) :
    (Matrix.GeneralLinearGroup.gaugeDiag 2 y₀)⁻¹ * twinMat6 z *
      Matrix.GeneralLinearGroup.gaugeDiag 2 y₀ = twinMat6 (y₀ * z) :=
  gaugeDiag_two_conj_eq y₀ _ _ (by simp) (by simp) (by simp) (by simp)

private lemma gaugeDiag_two_conj_twinMat7 (y₀ z : ℂˣ) :
    (Matrix.GeneralLinearGroup.gaugeDiag 2 y₀)⁻¹ * twinMat7 z *
      Matrix.GeneralLinearGroup.gaugeDiag 2 y₀ = twinMat7 (y₀ * z) :=
  gaugeDiag_two_conj_eq y₀ _ _ (by simp) (by simp) (by simp) (by simp)

private lemma gaugeDiag_two_conj_twinMat8 (y₀ : ℂˣ) (a : ℂ) (b : ℂˣ) :
    (Matrix.GeneralLinearGroup.gaugeDiag 2 y₀)⁻¹ * twinMat8 a b *
      Matrix.GeneralLinearGroup.gaugeDiag 2 y₀ = twinMat8 a (b * y₀⁻¹) := by
  have hy₀ : (y₀ : ℂ) ≠ 0 := y₀.ne_zero
  have hb : (b : ℂ) ≠ 0 := b.ne_zero
  refine gaugeDiag_two_conj_eq y₀ _ _ (by simp) ?_ (by simp [mul_comm]) (by simp)
  simp only [Fin.isValue, coe_twinMat8, mat2_01, Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp

/-- Diagonal gauge conjugation by `gaugeDiag n y₀` transforms `mkSwapTwoLocal k n S hS y` into
`mkSwapTwoLocal` with twin block `(gaugeDiag 2 y₀)⁻¹ * S * gaugeDiag 2 y₀` and rescaled virtual
parameters `fun α ↦ y α * y₀⁻¹`. -/
theorem repEquiv_mkSwapTwoLocal_gauge (k n : ℕ) (S S' : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hS : S * S = 1) (hS' : S' * S' = 1) (y : Fin k → ℂˣ) (y₀ : ℂˣ)
    (hconj : (Matrix.GeneralLinearGroup.gaugeDiag 2 y₀)⁻¹ * S *
      Matrix.GeneralLinearGroup.gaugeDiag 2 y₀ = S') :
    RepEquiv (mkSwapTwoLocal k n S hS y)
      (mkSwapTwoLocal k n S' hS' (fun α ↦ y α * y₀⁻¹)) := by
  rw [repEquiv_def]
  let P := Matrix.GeneralLinearGroup.gaugeDiag n y₀
  have hhom : (MulAut.conj P⁻¹).toMonoidHom.comp (mkSwapTwoLocal k n S hS y) =
      mkSwapTwoLocal k n S' hS' (fun α ↦ y α * y₀⁻¹) := by
    refine MultiVirtualTwinGroup.hom_ext (fun i ↦ ?_) (fun α i ↦ ?_)
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
        mkSwapTwoLocal_twinGen, P]
      rw [Matrix.GeneralLinearGroup.gaugeDiag_inv_mul_blockTwo_mul_gaugeDiag, hconj]
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
        mkSwapTwoLocal_virtualGen, P]
      rw [Matrix.GeneralLinearGroup.gaugeDiag_inv_mul_blockTwo_mul_gaugeDiag,
        gaugeDiag_two_conj_virtualSwapTwo]
  refine ⟨P, fun g ↦ ?_⟩
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using
    DFunLike.congr_fun hhom g

end GaugeAndEquiv

/-! ### Constant line, augmentation hyperplane, and $S_n$-invariant subspace dichotomy -/

section SwapInvariantSubmodules

/-- The constant all-ones vector `(1, 1, ..., 1)` in `Fin n → ℂ`. -/
def constVec (n : ℕ) : Fin n → ℂ := fun _ ↦ 1

/-- Definitional expansion of `constVec`. -/
theorem constVec_def (n : ℕ) : constVec n = fun _ ↦ 1 := by rfl

@[simp]
theorem constVec_apply (n : ℕ) (r : Fin n) : constVec n r = 1 := by rfl

/-- For `1 ≤ n`, `constVec n` is nonzero. -/
theorem constVec_ne_zero {n : ℕ} (hn : 1 ≤ n) : constVec n ≠ 0 := fun h ↦
  one_ne_zero (congrFun h ⟨0, by omega⟩)

/-- The augmentation hyperplane `{w : Fin n → ℂ | ∑ r, w r = 0}` of vectors with coordinate sum
zero. -/
def augHyperplane (n : ℕ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {w : Fin n → ℂ | ∑ r : Fin n, w r = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change ∑ r : Fin n, (u r + v r) = 0
    rw [Finset.sum_add_distrib, hu, hv, add_zero]
  smul_mem' c {u} hu := by
    change ∑ r : Fin n, c * u r = 0
    rw [← Finset.mul_sum, hu, mul_zero]

/-- Underlying carrier characterization of `augHyperplane`. -/
theorem augHyperplane_def (n : ℕ) :
    (augHyperplane n : Set (Fin n → ℂ)) = {w : Fin n → ℂ | ∑ r : Fin n, w r = 0} := by rfl

@[simp]
theorem mem_augHyperplane_iff {n : ℕ} {w : Fin n → ℂ} :
    w ∈ augHyperplane n ↔ ∑ r : Fin n, w r = 0 := by rfl

/-- For `2 ≤ n`, `augHyperplane n` is nonzero. -/
theorem augHyperplane_ne_bot {n : ℕ} (hn : 2 ≤ n) : augHyperplane n ≠ ⊥ := by
  intro hbot
  let v : Fin n → ℂ := Pi.single ⟨0, by omega⟩ 1 - Pi.single ⟨1, by omega⟩ 1
  have hv_mem : v ∈ augHyperplane n := by
    rw [mem_augHyperplane_iff]
    simp [v]
  rw [hbot, Submodule.mem_bot] at hv_mem
  have hv0 : v ⟨0, by omega⟩ = 0 := congrFun hv_mem ⟨0, by omega⟩
  simp [v, Fin.ext_iff] at hv0

/-- For `1 ≤ n`, `augHyperplane n` is a proper subspace of `Fin n → ℂ`. -/
theorem augHyperplane_ne_top {n : ℕ} (hn : 1 ≤ n) : augHyperplane n ≠ ⊤ := by
  intro htop
  have hmem : (Pi.single ⟨0, by omega⟩ 1 : Fin n → ℂ) ∈ augHyperplane n := by
    rw [htop]
    exact Submodule.mem_top
  rw [mem_augHyperplane_iff] at hmem
  simp at hmem

/-- Action of an adjacent swap `blockTwo n i (swapTwo ℂ)` minus the identity on any vector
`u : Fin n → ℂ`. -/
theorem mulVec_blockTwo_swapTwo_sub {n : ℕ} (i : Fin (n - 1)) (u : Fin n → ℂ) :
    Matrix.blockTwo n i (Matrix.GeneralLinearGroup.swapTwo ℂ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u - u =
      (u ⟨(i : ℕ) + 1, by omega⟩ - u ⟨i, by omega⟩) •
        (Pi.single ⟨i, by omega⟩ (1 : ℂ) - Pi.single ⟨(i : ℕ) + 1, by omega⟩ 1) := by
  let p₀ : Fin n := ⟨i, by omega⟩
  let p₁ : Fin n := ⟨(i : ℕ) + 1, by omega⟩
  have hp : p₀ ≠ p₁ := by
    intro h; have := congrArg Fin.val h; dsimp [p₀, p₁] at this; omega
  ext r
  rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mulVec_blockTwo_apply]
  split_ifs with hr0 hr1
  · have hr_eq : r = p₀ := Fin.ext hr0
    rw [hr_eq]
    simp [p₀, p₁, hp]
  · have hr_eq : r = p₁ := Fin.ext hr1
    rw [hr_eq]
    simp [p₀, p₁, hp.symm]
  · have hr_ne0 : r ≠ p₀ := fun h ↦ hr0 (congrArg Fin.val h)
    have hr_ne1 : r ≠ p₁ := fun h ↦ hr1 (congrArg Fin.val h)
    simp [p₀, p₁, hr_ne0, hr_ne1]

private lemma single_eq_smul_single_one_complex {n : ℕ} (r : Fin n) (c : ℂ) :
    Pi.single r c = c • Pi.single r (1 : ℂ) := by
  ext s
  by_cases h : s = r <;> simp [h]

private lemma mem_diff_basis_step_up {n : ℕ} {U : Submodule ℂ (Fin n → ℂ)}
    (hswap : ∀ i : Fin (n - 1), ∀ u ∈ U,
      Matrix.blockTwo n i (Matrix.GeneralLinearGroup.swapTwo ℂ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u ∈ U)
    {m : ℕ} (hm : m + 2 < n)
    (hmem : Pi.single ⟨m, by omega⟩ (1 : ℂ) - Pi.single ⟨m + 1, by omega⟩ 1 ∈ U) :
    Pi.single ⟨m + 1, by omega⟩ (1 : ℂ) - Pi.single ⟨m + 2, hm⟩ 1 ∈ U := by
  let v : Fin n → ℂ := Pi.single ⟨m, by omega⟩ 1 - Pi.single ⟨m + 1, by omega⟩ 1
  have hsub : Matrix.blockTwo n ⟨m + 1, by omega⟩
      (Matrix.GeneralLinearGroup.swapTwo ℂ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v - v ∈ U :=
    U.sub_mem (hswap ⟨m + 1, by omega⟩ v hmem) hmem
  rw [mulVec_blockTwo_swapTwo_sub] at hsub
  have hv1 : v ⟨m + 1, by omega⟩ = -1 := by
    simp [v, Fin.ext_iff]
  have hv2 : v ⟨m + 1 + 1, by omega⟩ = 0 := by
    have hne0 : (⟨m + 1 + 1, by omega⟩ : Fin n) ≠ ⟨m, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hne1 : (⟨m + 1 + 1, by omega⟩ : Fin n) ≠ ⟨m + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [v, hne0, hne1]
  rw [hv2, hv1] at hsub
  simpa using hsub

private lemma mem_diff_basis_step_down {n : ℕ} {U : Submodule ℂ (Fin n → ℂ)}
    (hswap : ∀ i : Fin (n - 1), ∀ u ∈ U,
      Matrix.blockTwo n i (Matrix.GeneralLinearGroup.swapTwo ℂ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u ∈ U)
    {m : ℕ} (hm : m + 2 < n)
    (hmem : Pi.single ⟨m + 1, by omega⟩ (1 : ℂ) - Pi.single ⟨m + 2, hm⟩ 1 ∈ U) :
    Pi.single ⟨m, by omega⟩ (1 : ℂ) - Pi.single ⟨m + 1, by omega⟩ 1 ∈ U := by
  let v : Fin n → ℂ := Pi.single ⟨m + 1, by omega⟩ 1 - Pi.single ⟨m + 2, hm⟩ 1
  have hsub : Matrix.blockTwo n ⟨m, by omega⟩
      (Matrix.GeneralLinearGroup.swapTwo ℂ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v - v ∈ U :=
    U.sub_mem (hswap ⟨m, by omega⟩ v hmem) hmem
  rw [mulVec_blockTwo_swapTwo_sub] at hsub
  have hv0 : v ⟨m, by omega⟩ = 0 := by
    have hne1 : (⟨m, by omega⟩ : Fin n) ≠ ⟨m + 1, by omega⟩ := by simp [Fin.ext_iff]
    have hne2 : (⟨m, by omega⟩ : Fin n) ≠ ⟨m + 2, hm⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [v, hne1, hne2]
  have hv1 : v ⟨m + 1, by omega⟩ = 1 := by
    have hne2 : (⟨m + 1, by omega⟩ : Fin n) ≠ ⟨m + 2, hm⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [v, hne2]
  rw [hv1, hv0] at hsub
  simpa using hsub

private lemma forall_diff_basis_mem_of_exists {n : ℕ} {U : Submodule ℂ (Fin n → ℂ)}
    (hswap : ∀ i : Fin (n - 1), ∀ u ∈ U,
      Matrix.blockTwo n i (Matrix.GeneralLinearGroup.swapTwo ℂ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u ∈ U)
    (j : Fin (n - 1))
    (hj : Pi.single ⟨j, by omega⟩ (1 : ℂ) - Pi.single ⟨(j : ℕ) + 1, by omega⟩ 1 ∈ U) :
    ∀ i : Fin (n - 1),
      Pi.single ⟨i, by omega⟩ (1 : ℂ) - Pi.single ⟨(i : ℕ) + 1, by omega⟩ 1 ∈ U := by
  intro i
  rcases le_total (j : ℕ) (i : ℕ) with hji | hij
  · obtain ⟨d, hd⟩ := Nat.le.dest hji
    have hup : ∀ d : ℕ, (hd' : (j : ℕ) + d + 1 < n) →
        Pi.single ⟨(j : ℕ) + d, by omega⟩ (1 : ℂ) -
          Pi.single ⟨(j : ℕ) + d + 1, hd'⟩ 1 ∈ U := by
      intro d
      induction d with
      | zero => intro _; simpa using hj
      | succ d ih =>
        intro hlt
        have hstep := mem_diff_basis_step_up hswap (m := (j : ℕ) + d) (by omega) (ih (by omega))
        have heq1 : (⟨(j : ℕ) + (d + 1), by omega⟩ : Fin n) = ⟨(j : ℕ) + d + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have heq2 : (⟨(j : ℕ) + (d + 1) + 1, hlt⟩ : Fin n) = ⟨(j : ℕ) + d + 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq1, heq2]
        exact hstep
    have hi0 : (⟨i, by omega⟩ : Fin n) = ⟨(j : ℕ) + d, by omega⟩ := Fin.ext hd.symm
    have hi1 : (⟨(i : ℕ) + 1, by omega⟩ : Fin n) = ⟨(j : ℕ) + d + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hi0, hi1]
    exact hup d (by omega)
  · obtain ⟨d, hd⟩ := Nat.le.dest hij
    have hdown : ∀ d : ℕ, (hd' : (i : ℕ) + d + 1 < n) →
        Pi.single ⟨(i : ℕ) + d, by omega⟩ (1 : ℂ) -
          Pi.single ⟨(i : ℕ) + d + 1, hd'⟩ 1 ∈ U →
        Pi.single ⟨i, by omega⟩ (1 : ℂ) - Pi.single ⟨(i : ℕ) + 1, by omega⟩ 1 ∈ U := by
      intro d
      induction d with
      | zero => intro _ hmem; simpa using hmem
      | succ d ih =>
        intro hlt hmem
        refine ih (by omega) ?_
        have heq1 : (⟨(i : ℕ) + (d + 1), by omega⟩ : Fin n) = ⟨(i : ℕ) + d + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have heq2 : (⟨(i : ℕ) + (d + 1) + 1, hlt⟩ : Fin n) = ⟨(i : ℕ) + d + 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq1, heq2] at hmem
        exact mem_diff_basis_step_down hswap (m := (i : ℕ) + d) (by omega) hmem
    have hj0 : (⟨(i : ℕ) + d, by omega⟩ : Fin n) = ⟨j, by omega⟩ := Fin.ext hd
    have hj1 : (⟨(i : ℕ) + d + 1, by omega⟩ : Fin n) = ⟨(j : ℕ) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    refine hdown d (by omega) ?_
    rw [hj0, hj1]
    exact hj

private lemma single_zero_sub_single_mem {n : ℕ} (hn : 1 ≤ n) {U : Submodule ℂ (Fin n → ℂ)}
    (hdiff : ∀ i : Fin (n - 1),
      Pi.single ⟨i, by omega⟩ (1 : ℂ) - Pi.single ⟨(i : ℕ) + 1, by omega⟩ 1 ∈ U)
    (r : Fin n) :
    Pi.single ⟨0, by omega⟩ (1 : ℂ) - Pi.single r 1 ∈ U := by
  let e : Fin n → Fin n → ℂ := fun s ↦ Pi.single s 1
  have haux : ∀ m : ℕ, (hm : m < n) → e ⟨0, by omega⟩ - e ⟨m, hm⟩ ∈ U := by
    intro m
    induction m with
    | zero => intro _; simp [e]
    | succ m ih =>
      intro hm
      have h1 : e ⟨0, by omega⟩ - e ⟨m, by omega⟩ ∈ U := ih (by omega)
      have h2 : e ⟨m, by omega⟩ - e ⟨m + 1, hm⟩ ∈ U := hdiff ⟨m, by omega⟩
      have heq : e ⟨0, by omega⟩ - e ⟨m + 1, hm⟩ =
          (e ⟨0, by omega⟩ - e ⟨m, by omega⟩) + (e ⟨m, by omega⟩ - e ⟨m + 1, hm⟩) := by abel
      rw [heq]
      exact U.add_mem h1 h2
  exact haux r.1 r.2

private lemma single_not_mem_and_eq_augHyperplane {n : ℕ} (hn : 1 ≤ n)
    {U : Submodule ℂ (Fin n → ℂ)} (htop : U ≠ ⊤)
    (hdiff : ∀ i : Fin (n - 1),
      Pi.single ⟨i, by omega⟩ (1 : ℂ) - Pi.single ⟨(i : ℕ) + 1, by omega⟩ 1 ∈ U) :
    (∀ r : Fin n, Pi.single r (1 : ℂ) ∉ U) ∧ U = augHyperplane n := by
  let e : Fin n → Fin n → ℂ := fun s ↦ Pi.single s 1
  let e₀ : Fin n → ℂ := e ⟨0, by omega⟩
  have hnot : ∀ r : Fin n, e r ∉ U := by
    intro r hr
    apply htop
    rw [eq_top_iff]
    intro w _
    have he0 : e₀ ∈ U := by
      have h0r : e₀ - e r ∈ U := single_zero_sub_single_mem hn hdiff r
      have heq : e₀ = e r + (e₀ - e r) := by abel
      rw [heq]
      exact U.add_mem hr h0r
    have hall : ∀ s : Fin n, e s ∈ U := fun s ↦ by
      have h0s : e₀ - e s ∈ U := single_zero_sub_single_mem hn hdiff s
      have heq : e s = e₀ - (e₀ - e s) := by abel
      rw [heq]
      exact U.sub_mem he0 h0s
    rw [← Finset.univ_sum_single w]
    refine U.sum_mem fun s _ ↦ ?_
    rw [single_eq_smul_single_one_complex]
    exact U.smul_mem (w s) (hall s)
  refine ⟨hnot, ?_⟩
  ext w
  have hsum_mem : ∑ s : Fin n, w s • (e₀ - e s) ∈ U :=
    U.sum_mem fun s _ ↦ U.smul_mem (w s) (single_zero_sub_single_mem hn hdiff s)
  have hsum_eq : ∑ s : Fin n, w s • (e₀ - e s) = (∑ s : Fin n, w s) • e₀ - w := by
    calc ∑ s : Fin n, w s • (e₀ - e s)
        = ∑ s : Fin n, (w s • e₀ - w s • e s) :=
          Finset.sum_congr rfl fun s _ ↦ smul_sub _ _ _
      _ = (∑ s : Fin n, w s • e₀) - ∑ s : Fin n, w s • e s := Finset.sum_sub_distrib _ _
      _ = (∑ s : Fin n, w s) • e₀ - w := by
          rw [← Finset.sum_smul]
          congr 1
          conv_rhs => rw [← Finset.univ_sum_single w]
          exact Finset.sum_congr rfl fun s _ ↦ (single_eq_smul_single_one_complex s (w s)).symm
  rw [hsum_eq] at hsum_mem
  rw [mem_augHyperplane_iff]
  constructor
  · intro hw
    have hsmul : (∑ s : Fin n, w s) • e₀ ∈ U := by
      have heq : (∑ s : Fin n, w s) • e₀ = ((∑ s : Fin n, w s) • e₀ - w) + w := by abel
      rw [heq]
      exact U.add_mem hsum_mem hw
    by_contra hsum_ne
    have he0 : e₀ ∈ U := by
      have h := U.smul_mem (∑ s : Fin n, w s)⁻¹ hsmul
      rwa [smul_smul, inv_mul_cancel₀ hsum_ne, one_smul] at h
    exact hnot ⟨0, by omega⟩ he0
  · intro hsum_zero
    rw [hsum_zero, zero_smul, zero_sub] at hsum_mem
    exact U.neg_mem_iff.mp hsum_mem

/-- Case dichotomy for any proper nonzero subspace `U` of `Fin n → ℂ` (`2 ≤ n`) invariant under
all adjacent coordinate swaps `blockTwo n i (swapTwo ℂ)`: either `U` contains every adjacent basis
difference `e_i - e_{i+1}` and excludes every standard basis vector `e_r`, or `U` contains
`constVec n` and consists solely of constant vectors. -/
theorem sn_invariant_submodule_cases {n : ℕ} (hn : 2 ≤ n) (U : Submodule ℂ (Fin n → ℂ))
    (hbot : U ≠ ⊥) (htop : U ≠ ⊤)
    (hswap : ∀ i : Fin (n - 1), ∀ u ∈ U,
      Matrix.blockTwo n i
        (Matrix.GeneralLinearGroup.swapTwo ℂ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u ∈ U) :
    ((∀ i : Fin (n - 1),
        Pi.single ⟨i, by omega⟩ (1 : ℂ) - Pi.single ⟨(i : ℕ) + 1, by omega⟩ 1 ∈ U) ∧
      ∀ r : Fin n, Pi.single r (1 : ℂ) ∉ U) ∨
    (constVec n ∈ U ∧ ∀ u ∈ U, ∃ c : ℂ, u = c • constVec n) := by
  by_cases hdiff_ex : ∃ u ∈ U, ∃ j : Fin (n - 1), u ⟨j, by omega⟩ ≠ u ⟨(j : ℕ) + 1, by omega⟩
  · obtain ⟨u, hu, j, huj⟩ := hdiff_ex
    have hsub : Matrix.blockTwo n j
        (Matrix.GeneralLinearGroup.swapTwo ℂ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u - u ∈ U :=
      U.sub_mem (hswap j u hu) hu
    rw [mulVec_blockTwo_swapTwo_sub] at hsub
    have hne : u ⟨(j : ℕ) + 1, by omega⟩ - u ⟨j, by omega⟩ ≠ 0 := sub_ne_zero.mpr huj.symm
    have hj_mem : Pi.single ⟨j, by omega⟩ (1 : ℂ) - Pi.single ⟨(j : ℕ) + 1, by omega⟩ 1 ∈ U := by
      have h := U.smul_mem (u ⟨(j : ℕ) + 1, by omega⟩ - u ⟨j, by omega⟩)⁻¹ hsub
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h
    have hall := forall_diff_basis_mem_of_exists hswap j hj_mem
    have hnot := (single_not_mem_and_eq_augHyperplane (by omega) htop hall).1
    exact Or.inl ⟨hall, hnot⟩
  · push Not at hdiff_ex
    have hconst : ∀ u ∈ U, u = u ⟨0, by omega⟩ • constVec n := by
      intro u hu
      have hstep : ∀ m : ℕ, (hm : m < n) → u ⟨m, hm⟩ = u ⟨0, by omega⟩ := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          rw [← hdiff_ex u hu ⟨m, by omega⟩, ih (by omega)]
      ext r
      simpa [constVec] using hstep r.1 r.2
    obtain ⟨u₀, hu₀, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let c₀ : ℂ := u₀ ⟨0, by omega⟩
    have hu₀_eq : u₀ = c₀ • constVec n := hconst u₀ hu₀
    have hc_ne : c₀ ≠ 0 := fun h0 ↦ hu₀_ne (by rw [hu₀_eq, h0, zero_smul])
    have hones : constVec n ∈ U := by
      have h := U.smul_mem c₀⁻¹ hu₀
      rwa [hu₀_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at h
    exact Or.inr ⟨hones, fun u hu ↦ ⟨u ⟨0, by omega⟩, hconst u hu⟩⟩

/-- Exact submodule dichotomy for adjacent coordinate swaps: for `2 ≤ n`, every proper nonzero
subspace `U` of `Fin n → ℂ` invariant under `blockTwo n i (swapTwo ℂ)` for all `i : Fin (n - 1)` is
either the augmentation hyperplane `augHyperplane n` or the constant line
`Submodule.span ℂ {constVec n}`. -/
theorem sn_invariant_submodule_dichotomy {n : ℕ} (hn : 2 ≤ n) (U : Submodule ℂ (Fin n → ℂ))
    (hbot : U ≠ ⊥) (htop : U ≠ ⊤)
    (hswap : ∀ i : Fin (n - 1), ∀ u ∈ U,
      Matrix.blockTwo n i
        (Matrix.GeneralLinearGroup.swapTwo ℂ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u ∈ U) :
    U = augHyperplane n ∨ U = Submodule.span ℂ {constVec n} := by
  rcases sn_invariant_submodule_cases hn U hbot htop hswap with ⟨hall, _⟩ | ⟨hones, hconst⟩
  · exact Or.inl (single_not_mem_and_eq_augHyperplane (by omega) htop hall).2
  · refine Or.inr ?_
    ext u
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hu
      obtain ⟨c, rfl⟩ := hconst u hu
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact U.smul_mem c hones

end SwapInvariantSubmodules

/-! ### General reducibility and irreducibility criteria for `mkSwapTwoLocal` -/

section MasterSwapTwoLocal

private lemma not_isIrreducibleMatrixRep_iff_exists_proper_submodule {G : Type*} [Monoid G] {n : ℕ}
    (hn : 1 ≤ n) (ζ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ¬ Representation.IsIrreducibleMatrixRep ζ ↔
      ∃ U : Submodule ℂ (Fin n → ℂ), U ≠ ⊥ ∧ U ≠ ⊤ ∧
        ∀ g : G, ∀ u ∈ U, (ζ g : Matrix (Fin n) (Fin n) ℂ) *ᵥ u ∈ U := by
  rw [Representation.isIrreducibleMatrixRep_iff]
  have hnt : Nontrivial (Fin n → ℂ) := ⟨⟨constVec n, 0, constVec_ne_zero hn⟩⟩
  constructor
  · intro hnot
    by_contra! hall
    refine hnot ⟨fun τ ↦ ?_⟩
    by_cases hbot : τ.toSubmodule = ⊥
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        (hbot.trans Subrepresentation.toSubmodule_bot.symm))
    · by_cases htop : τ.toSubmodule = ⊤
      · exact Or.inr (Subrepresentation.toSubmodule_injective
          (htop.trans Subrepresentation.toSubmodule_top.symm))
      · obtain ⟨g, u, hu, hgu⟩ := hall τ.toSubmodule hbot htop
        exact absurd (by simpa only [Representation.ofMatrixGL_apply_apply] using
          τ.apply_mem_toSubmodule g hu) hgu
  · rintro ⟨U, hbot, htop, hinv⟩ hirr
    let τ : Subrepresentation (Representation.ofMatrixGL ζ) :=
      { toSubmodule := U
        apply_mem_toSubmodule g u hu := by
          simpa only [Representation.ofMatrixGL_apply_apply] using hinv g u hu }
    rcases eq_bot_or_eq_top τ with hτ | hτ
    · exact hbot (by simpa [τ] using congrArg Subrepresentation.toSubmodule hτ)
    · exact htop (by simpa [τ] using congrArg Subrepresentation.toSubmodule hτ)

private lemma submodule_invariant_of_gens {k n : ℕ}
    (ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (W : Submodule ℂ (Fin n → ℂ))
    (htwin : ∀ i : Fin (n - 1), ∀ w ∈ W, (ζ (twinGen i) : Matrix (Fin n) (Fin n) ℂ) *ᵥ w ∈ W)
    (hvirt : ∀ (α : Fin k) (i : Fin (n - 1)),
      ∀ w ∈ W, (ζ (virtualGen α i) : Matrix (Fin n) (Fin n) ℂ) *ᵥ w ∈ W) :
    ∀ g : MultiVirtualTwinGroup k n, ∀ w ∈ W, (ζ g : Matrix (Fin n) (Fin n) ℂ) *ᵥ w ∈ W := by
  have hboth : ∀ g : MultiVirtualTwinGroup k n,
      (∀ w ∈ W, (ζ g : Matrix (Fin n) (Fin n) ℂ) *ᵥ w ∈ W) ∧
      (∀ w ∈ W, (ζ g⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ w ∈ W) := by
    intro g
    induction g with
    | twin i =>
      refine ⟨htwin i, ?_⟩
      rw [twinGen_inv]
      exact htwin i
    | virtual α i =>
      refine ⟨hvirt α i, ?_⟩
      rw [virtualGen_inv]
      exact hvirt α i
    | one =>
      refine ⟨fun w hw ↦ by simpa using hw, fun w hw ↦ by simpa using hw⟩
    | mul x y hx hy =>
      refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
      · rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
        exact hx.1 _ (hy.1 w hw)
      · rw [mul_inv_rev, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
        exact hy.2 _ (hx.2 w hw)
    | inv x hx =>
      exact ⟨hx.2, by simpa only [inv_inv] using hx.1⟩
  exact fun g ↦ (hboth g).1

private lemma sum_mulVec_blockTwo_sub {n : ℕ} (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (w : Fin n → ℂ) :
    (∑ r : Fin n, (Matrix.blockTwo n i M *ᵥ w) r) - ∑ r : Fin n, w r =
      (M 0 0 + M 1 0 - 1) * w ⟨i, by omega⟩ +
        (M 0 1 + M 1 1 - 1) * w ⟨(i : ℕ) + 1, by omega⟩ := by
  let p₀ : Fin n := ⟨i, by omega⟩
  let p₁ : Fin n := ⟨(i : ℕ) + 1, by omega⟩
  have hp : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
  have hp₀ : p₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hp₁ : p₁ ∈ (Finset.univ : Finset (Fin n)).erase p₀ :=
    Finset.mem_erase.mpr ⟨hp.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ (fun r ↦ (Matrix.blockTwo n i M *ᵥ w) r) hp₀,
    ← Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase p₀) _ hp₁,
    ← Finset.add_sum_erase Finset.univ w hp₀,
    ← Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase p₀) w hp₁]
  have hrest : ∑ r ∈ ((Finset.univ : Finset (Fin n)).erase p₀).erase p₁,
      (Matrix.blockTwo n i M *ᵥ w) r =
      ∑ r ∈ ((Finset.univ : Finset (Fin n)).erase p₀).erase p₁, w r := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hr
    have hr0 : (r : ℕ) ≠ i := fun h ↦ hr.2.1 (Fin.ext h)
    have hr1 : (r : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hr.1 (Fin.ext h)
    rw [mulVec_blockTwo_apply]
    simp [hr0, hr1]
  have h0 : (Matrix.blockTwo n i M *ᵥ w) p₀ = M 0 0 * w p₀ + M 0 1 * w p₁ := by
    rw [mulVec_blockTwo_apply]
    simp [p₀, p₁]
  have h1 : (Matrix.blockTwo n i M *ᵥ w) p₁ = M 1 0 * w p₀ + M 1 1 * w p₁ := by
    rw [mulVec_blockTwo_apply]
    simp [p₀, p₁]
  rw [hrest, h0, h1]
  ring

private lemma mulVec_blockTwo_constVec {n : ℕ} (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h0 : M 0 0 + M 0 1 = 1) (h1 : M 1 0 + M 1 1 = 1) :
    Matrix.blockTwo n i M *ᵥ constVec n = constVec n := by
  ext r
  rw [mulVec_blockTwo_apply]
  split_ifs
  · simp [constVec, h0]
  · simp [constVec, h1]
  · rfl

/-- If two virtual parameters `y β₁` and `y β₂` are distinct, then `mkSwapTwoLocal k n S hS y` is
irreducible for `3 ≤ n` regardless of the real-twin block `S`. -/
theorem isIrreducibleMatrixRep_mkSwapTwoLocal_of_ne {k n : ℕ} (hn : 3 ≤ n)
    (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hS : S * S = 1) (y : Fin k → ℂˣ)
    (hne : ∃ β₁ β₂ : Fin k, y β₁ ≠ y β₂) :
    Representation.IsIrreducibleMatrixRep (mkSwapTwoLocal k n S hS y) := by
  obtain ⟨β₁, β₂, hβ⟩ := hne
  let g₂ := Matrix.GeneralLinearGroup.gaugeDiag 2 (y β₁)
  let S' := g₂⁻¹ * S * g₂
  have hS' : S' * S' = 1 := by
    dsimp only [S']
    calc (g₂⁻¹ * S * g₂) * (g₂⁻¹ * S * g₂) = g₂⁻¹ * (S * S) * g₂ := by group
      _ = 1 := by rw [hS]; group
  have heq := repEquiv_mkSwapTwoLocal_gauge k n S S' hS hS' y (y β₁) rfl
  rw [isIrreducibleMatrixRep_iff_of_repEquiv heq]
  set ζ' := mkSwapTwoLocal k n S' hS' (fun α ↦ y α * (y β₁)⁻¹)
  set u : ℂˣ := y β₂ * (y β₁)⁻¹
  have hu_ne_one : (u : ℂ) ≠ 1 := by
    intro hu1
    have hu_unit : u = 1 := Units.ext hu1
    exact hβ (eq_of_mul_inv_eq_one hu_unit).symm
  by_contra hred
  obtain ⟨U, hbot, htop, hinv⟩ :=
    (not_isIrreducibleMatrixRep_iff_exists_proper_submodule (by omega) ζ').mp hred
  have hswap : ∀ i : Fin (n - 1), ∀ w ∈ U,
      Matrix.blockTwo n i (Matrix.GeneralLinearGroup.swapTwo ℂ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w ∈
        U := by
    intro i w hw
    have hg := hinv (virtualGen β₁ i) w hw
    simpa [ζ', mul_inv_cancel, virtualSwapTwo_one] using hg
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  rcases sn_invariant_submodule_cases (by omega) U hbot htop hswap with
    ⟨hall, hnot⟩ | ⟨hones, hconst⟩
  · let e₀ : Fin n → ℂ := Pi.single ⟨0, by omega⟩ 1
    let e₁ : Fin n → ℂ := Pi.single ⟨1, by omega⟩ 1
    let e₂ : Fin n → ℂ := Pi.single ⟨2, by omega⟩ 1
    have he01 : e₀ - e₁ ∈ U := hall ⟨0, by omega⟩
    have he12 : e₁ - e₂ ∈ U := hall ⟨1, by omega⟩
    have hv₁_mem : (ζ' (virtualGen β₂ i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ (e₀ - e₁) ∈ U :=
      hinv (virtualGen β₂ i₀) (e₀ - e₁) he01
    have hv₁_eq : (ζ' (virtualGen β₂ i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ (e₀ - e₁) +
        (u : ℂ) • (e₀ - e₁) = ((u : ℂ) - (u : ℂ)⁻¹) • e₀ := by
      ext r
      simp only [ζ', mkSwapTwoLocal_virtualGen, Matrix.GeneralLinearGroup.coe_blockTwo,
        coe_virtualSwapTwo, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        mulVec_blockTwo_apply, i₀, u]
      split_ifs with hr0 hr1
      · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
        rw [hr_eq]
        simp [e₀, e₁, Fin.ext_iff, sub_eq_add_neg, add_comm]
      · have hr_eq : r = ⟨1, by omega⟩ := Fin.ext hr1
        rw [hr_eq]
        simp [e₀, e₁, Fin.ext_iff]
      · have hr_ne0 : r ≠ ⟨0, by omega⟩ := fun h ↦ hr0 (congrArg Fin.val h)
        have hr_ne1 : r ≠ ⟨1, by omega⟩ := fun h ↦ hr1 (congrArg Fin.val h)
        simp [e₀, e₁, hr_ne0, hr_ne1]
    have hcomb₁ : ((u : ℂ) - (u : ℂ)⁻¹) • e₀ ∈ U := by
      rw [← hv₁_eq]
      exact U.add_mem hv₁_mem (U.smul_mem (u : ℂ) he01)
    have hcoeff0 : (u : ℂ) - (u : ℂ)⁻¹ = 0 := by
      by_contra hne0
      have he0_mem := U.smul_mem ((u : ℂ) - (u : ℂ)⁻¹)⁻¹ hcomb₁
      rw [smul_smul, inv_mul_cancel₀ hne0, one_smul] at he0_mem
      exact hnot ⟨0, by omega⟩ he0_mem
    have hu_neg_one : (u : ℂ) = -1 := by
      have hu0 : (u : ℂ) ≠ 0 := u.ne_zero
      have hsq : ((u : ℂ) - 1) * ((u : ℂ) + 1) = 0 := by
        have hmul : (u : ℂ) * ((u : ℂ) - (u : ℂ)⁻¹) = 0 := by rw [hcoeff0, mul_zero]
        rw [mul_sub, mul_inv_cancel₀ hu0] at hmul
        linear_combination hmul
      rcases mul_eq_zero.mp hsq with h1 | h2
      · exact absurd (sub_eq_zero.mp h1) hu_ne_one
      · exact add_eq_zero_iff_eq_neg.mp h2
    have hw₁_mem : (ζ' (virtualGen β₁ i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ (e₁ - e₂) ∈ U :=
      hinv (virtualGen β₁ i₀) (e₁ - e₂) he12
    have hw₂_mem : (ζ' (virtualGen β₂ i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ (e₁ - e₂) ∈ U :=
      hinv (virtualGen β₂ i₀) (e₁ - e₂) he12
    have hw_diff : (ζ' (virtualGen β₁ i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ (e₁ - e₂) -
        (ζ' (virtualGen β₂ i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ (e₁ - e₂) = (2 : ℂ) • e₀ := by
      have hζ₁ : ζ' (virtualGen β₁ i₀) =
          Matrix.GeneralLinearGroup.blockTwo n i₀ (virtualSwapTwo 1) := by
        simp [ζ', mul_inv_cancel]
      have hζ₂ : ζ' (virtualGen β₂ i₀) =
          Matrix.GeneralLinearGroup.blockTwo n i₀ (virtualSwapTwo u) := by
        simp [ζ', u]
      rw [hζ₁, hζ₂]
      ext r
      simp only [Matrix.GeneralLinearGroup.coe_blockTwo, coe_virtualSwapTwo, Units.val_one,
        inv_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_blockTwo_apply, i₀]
      split_ifs with hr0 hr1
      · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
        rw [hr_eq]
        simp [e₀, e₁, e₂, Fin.ext_iff, hu_neg_one, one_add_one_eq_two]
      · have hr_eq : r = ⟨1, by omega⟩ := Fin.ext hr1
        rw [hr_eq]
        simp [e₀, e₁, e₂, Fin.ext_iff, hu_neg_one]
      · have hr_ne0 : r ≠ ⟨0, by omega⟩ := fun h ↦ hr0 (congrArg Fin.val h)
        simp [e₀, hr_ne0]
    have htwo_e0 : (2 : ℂ) • e₀ ∈ U := by
      rw [← hw_diff]
      exact U.sub_mem hw₁_mem hw₂_mem
    have he0_mem := U.smul_mem (2 : ℂ)⁻¹ htwo_e0
    rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at he0_mem
    exact hnot ⟨0, by omega⟩ he0_mem
  · have hw_mem : (ζ' (virtualGen β₂ i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ constVec n ∈ U :=
      hinv (virtualGen β₂ i₀) (constVec n) hones
    obtain ⟨c, hc⟩ := hconst _ hw_mem
    have hc1 : (u : ℂ) = c := by
      have h1 := congrFun hc ⟨1, by omega⟩
      simpa [ζ', i₀, u, mulVec_blockTwo_apply, constVec] using h1
    have hc2 : (1 : ℂ) = c := by
      have h2 := congrFun hc ⟨2, by omega⟩
      simpa [ζ', i₀, mulVec_blockTwo_apply, constVec] using h2
    exact hu_ne_one (hc1.trans hc2.symm)

/-- Exact reducibility criterion for `mkSwapTwoLocal k n S hS (fun _ ↦ 1)` when `1 ≤ k` and
`3 ≤ n`: the representation is reducible if and only if either both row sums of `S` equal `1` or
both column sums of `S` equal `1`. -/
theorem not_isIrreducibleMatrixRep_mkSwapTwoLocal_const_one_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hS : S * S = 1) :
    ¬ Representation.IsIrreducibleMatrixRep (mkSwapTwoLocal k n S hS (fun _ ↦ 1)) ↔
      ((S : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (S : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 1 ∧
        (S : Matrix (Fin 2) (Fin 2) ℂ) 1 0 + (S : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1) ∨
      ((S : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (S : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 ∧
        (S : Matrix (Fin 2) (Fin 2) ℂ) 0 1 + (S : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1) := by
  set ζ := mkSwapTwoLocal k n S hS (fun _ ↦ 1)
  constructor
  · intro hred
    obtain ⟨U, hbot, htop, hinv⟩ :=
      (not_isIrreducibleMatrixRep_iff_exists_proper_submodule (by omega) ζ).mp hred
    let α₀ : Fin k := ⟨0, hk⟩
    have hswap : ∀ i : Fin (n - 1), ∀ u ∈ U,
        Matrix.blockTwo n i
          (Matrix.GeneralLinearGroup.swapTwo ℂ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u ∈ U := by
      intro i u hu
      simpa [ζ, virtualSwapTwo_one] using hinv (virtualGen α₀ i) u hu
    let i₀ : Fin (n - 1) := ⟨0, by omega⟩
    rcases sn_invariant_submodule_dichotomy (by omega) U hbot htop hswap with hU | hU
    · refine Or.inr ⟨?_, ?_⟩
      · let v : Fin n → ℂ := Pi.single ⟨0, by omega⟩ 1 - Pi.single ⟨2, by omega⟩ 1
        have hv : v ∈ U := by
          rw [hU, mem_augHyperplane_iff]
          simp [v]
        have hSv : (ζ (twinGen i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ v ∈ U := hinv (twinGen i₀) v hv
        rw [hU, mem_augHyperplane_iff] at hv hSv
        have hdiff := sum_mulVec_blockTwo_sub i₀ (S : Matrix (Fin 2) (Fin 2) ℂ) v
        have hSv' : ∑ r : Fin n, (Matrix.blockTwo n i₀ (S : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) r =
            0 := by simpa [ζ] using hSv
        rw [hSv', hv, sub_zero] at hdiff
        have hv0 : v ⟨0, by omega⟩ = 1 := by simp [v, Fin.ext_iff]
        have hv1 : v ⟨1, by omega⟩ = 0 := by simp [v, Fin.ext_iff]
        have hlin : ((S : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (S : Matrix (Fin 2) (Fin 2) ℂ) 1 0 - 1) *
            1 + ((S : Matrix (Fin 2) (Fin 2) ℂ) 0 1 + (S : Matrix (Fin 2) (Fin 2) ℂ) 1 1 - 1) *
            0 = 0 := by
          simpa [i₀, hv0, hv1] using hdiff.symm
        linear_combination hlin
      · let v : Fin n → ℂ := Pi.single ⟨1, by omega⟩ 1 - Pi.single ⟨2, by omega⟩ 1
        have hv : v ∈ U := by
          rw [hU, mem_augHyperplane_iff]
          simp [v]
        have hSv : (ζ (twinGen i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ v ∈ U := hinv (twinGen i₀) v hv
        rw [hU, mem_augHyperplane_iff] at hv hSv
        have hdiff := sum_mulVec_blockTwo_sub i₀ (S : Matrix (Fin 2) (Fin 2) ℂ) v
        have hSv' : ∑ r : Fin n, (Matrix.blockTwo n i₀ (S : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) r =
            0 := by simpa [ζ] using hSv
        rw [hSv', hv, sub_zero] at hdiff
        have hv0 : v ⟨0, by omega⟩ = 0 := by simp [v, Fin.ext_iff]
        have hv1 : v ⟨1, by omega⟩ = 1 := by simp [v, Fin.ext_iff]
        have hlin : ((S : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (S : Matrix (Fin 2) (Fin 2) ℂ) 1 0 - 1) *
            0 + ((S : Matrix (Fin 2) (Fin 2) ℂ) 0 1 + (S : Matrix (Fin 2) (Fin 2) ℂ) 1 1 - 1) *
            1 = 0 := by
          simpa [i₀, hv0, hv1] using hdiff.symm
        linear_combination hlin
    · refine Or.inl ?_
      have hones : constVec n ∈ U := by
        rw [hU]
        exact Submodule.subset_span (Set.mem_singleton _)
      have hS_ones : (ζ (twinGen i₀) : Matrix (Fin n) (Fin n) ℂ) *ᵥ constVec n ∈ U :=
        hinv (twinGen i₀) (constVec n) hones
      rw [hU, Submodule.mem_span_singleton] at hS_ones
      obtain ⟨c, hc⟩ := hS_ones
      have hc1 : c = 1 := by
        have h2 := congrFun hc ⟨2, by omega⟩
        simpa [ζ, i₀, mulVec_blockTwo_apply, constVec] using h2
      subst hc1
      have h0 := congrFun hc ⟨0, by omega⟩
      have h1 := congrFun hc ⟨1, by omega⟩
      refine ⟨?_, ?_⟩
      · simpa [ζ, i₀, mulVec_blockTwo_apply, constVec] using h0.symm
      · simpa [ζ, i₀, mulVec_blockTwo_apply, constVec] using h1.symm
  · rintro (⟨hrow0, hrow1⟩ | ⟨hcol0, hcol1⟩)
    · refine Representation.not_isIrreducibleMatrixRep_of_common_eigenvector (by omega) ζ
        ⟨constVec n, constVec_ne_zero (by omega), fun g ↦ ⟨1, ?_⟩⟩
      rw [one_smul]
      induction g with
      | twin i =>
        simpa [ζ] using mulVec_blockTwo_constVec i (S : Matrix (Fin 2) (Fin 2) ℂ) hrow0 hrow1
      | virtual α i =>
        have hv0 : (virtualSwapTwo 1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
            (virtualSwapTwo 1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 1 := by simp
        have hv1 : (virtualSwapTwo 1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 +
            (virtualSwapTwo 1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by simp
        simpa [ζ] using mulVec_blockTwo_constVec i _ hv0 hv1
      | one => simp
      | mul x y hx hy =>
        rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hy, hx]
      | inv x hx =>
        calc (ζ x⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ constVec n
            = (ζ x⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ ((ζ x : Matrix (Fin n) (Fin n) ℂ) *ᵥ
                constVec n) := by rw [hx]
          _ = ((ζ (x⁻¹ * x) : Matrix (Fin n) (Fin n) ℂ)) *ᵥ constVec n := by
              rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]
          _ = constVec n := by simp
    · rw [not_isIrreducibleMatrixRep_iff_exists_proper_submodule (by omega) ζ]
      refine ⟨augHyperplane n, augHyperplane_ne_bot (by omega), augHyperplane_ne_top (by omega),
        submodule_invariant_of_gens ζ (augHyperplane n) (fun i w hw ↦ ?_) (fun α i w hw ↦ ?_)⟩
      · rw [mem_augHyperplane_iff] at hw ⊢
        have hdiff := sum_mulVec_blockTwo_sub i (S : Matrix (Fin 2) (Fin 2) ℂ) w
        have h0 : ∑ r : Fin n, (Matrix.blockTwo n i (S : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) r = 0 := by
          linear_combination hdiff + hw + w ⟨i, by omega⟩ * hcol0 +
            w ⟨(i : ℕ) + 1, by omega⟩ * hcol1
        simpa [ζ] using h0
      · rw [mem_augHyperplane_iff] at hw ⊢
        have hdiff := sum_mulVec_blockTwo_sub i (virtualSwapTwo 1 : Matrix (Fin 2) (Fin 2) ℂ) w
        have hc0 : (virtualSwapTwo 1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
            (virtualSwapTwo 1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by simp
        have hc1 : (virtualSwapTwo 1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 +
            (virtualSwapTwo 1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by simp
        have h0 : ∑ r : Fin n,
            (Matrix.blockTwo n i (virtualSwapTwo 1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) r = 0 := by
          linear_combination hdiff + hw + w ⟨i, by omega⟩ * hc0 +
            w ⟨(i : ℕ) + 1, by omega⟩ * hc1
        simpa [ζ] using h0

/-- Unified reducibility characterization for any `mkSwapTwoLocal k n S hS y` (`1 ≤ k`, `3 ≤ n`)
in terms of its gauge-conjugated block `S'` at `y ⟨0, hk⟩`. -/
private lemma not_isIrreducibleMatrixRep_mkSwapTwoLocal_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (S S' : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hS : S * S = 1) (hS' : S' * S' = 1)
    (y : Fin k → ℂˣ)
    (hconj : (Matrix.GeneralLinearGroup.gaugeDiag 2 (y ⟨0, hk⟩))⁻¹ * S *
      Matrix.GeneralLinearGroup.gaugeDiag 2 (y ⟨0, hk⟩) = S') :
    ¬ Representation.IsIrreducibleMatrixRep (mkSwapTwoLocal k n S hS y) ↔
      (∀ β₁ β₂ : Fin k, y β₁ = y β₂) ∧
      (((S' : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (S' : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 1 ∧
        (S' : Matrix (Fin 2) (Fin 2) ℂ) 1 0 + (S' : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1) ∨
      ((S' : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (S' : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 ∧
        (S' : Matrix (Fin 2) (Fin 2) ℂ) 0 1 + (S' : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1)) := by
  constructor
  · intro hred
    have hy_eq : ∀ β₁ β₂ : Fin k, y β₁ = y β₂ := by
      by_contra hne
      push Not at hne
      exact hred (isIrreducibleMatrixRep_mkSwapTwoLocal_of_ne hn S hS y hne)
    refine ⟨hy_eq, ?_⟩
    have hy_one : (fun α : Fin k ↦ y α * (y ⟨0, hk⟩)⁻¹) = fun _ ↦ 1 := by
      ext α
      rw [hy_eq α ⟨0, hk⟩, mul_inv_cancel]
    have heq := repEquiv_mkSwapTwoLocal_gauge k n S S' hS hS' y (y ⟨0, hk⟩) hconj
    rw [hy_one] at heq
    rw [isIrreducibleMatrixRep_iff_of_repEquiv heq] at hred
    exact (not_isIrreducibleMatrixRep_mkSwapTwoLocal_const_one_iff hk hn S' hS').mp hred
  · rintro ⟨hy_eq, hrc⟩
    have hy_one : (fun α : Fin k ↦ y α * (y ⟨0, hk⟩)⁻¹) = fun _ ↦ 1 := by
      ext α
      rw [hy_eq α ⟨0, hk⟩, mul_inv_cancel]
    have heq := repEquiv_mkSwapTwoLocal_gauge k n S S' hS hS' y (y ⟨0, hk⟩) hconj
    rw [hy_one] at heq
    rw [isIrreducibleMatrixRep_iff_of_repEquiv heq]
    exact (not_isIrreducibleMatrixRep_mkSwapTwoLocal_const_one_iff hk hn S' hS').mpr hrc

end MasterSwapTwoLocal

/-! ### Irreducibility and reducibility across the eight families $\zeta_1, \dots, \zeta_8$ -/

section EightFamiliesIrreducibility

/-- Every complex representation equivalent to `zeta1 k n` is reducible for `2 ≤ n`. -/
theorem not_isIrreducibleMatrixRep_zeta1 {k n : ℕ} (hn : 2 ≤ n)
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hζ : RepEquiv ζ (zeta1 k n)) :
    ¬ Representation.IsIrreducibleMatrixRep ζ := by
  rw [isIrreducibleMatrixRep_iff_of_repEquiv hζ]
  refine Representation.not_isIrreducibleMatrixRep_of_common_eigenvector hn (zeta1 k n)
    ⟨constVec n, constVec_ne_zero (by omega), fun g ↦ ⟨1, by simp⟩⟩

/-- For `1 ≤ k` and `3 ≤ n`, a representation `ζ` equivalent to `zeta2 k n y` is reducible if and
only if all virtual parameters `y β` coincide. -/
theorem not_isIrreducibleMatrixRep_zeta2_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {y : Fin k → ℂˣ} {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hζ : RepEquiv ζ (zeta2 k n y)) :
    ¬ Representation.IsIrreducibleMatrixRep ζ ↔ ∀ β₁ β₂ : Fin k, y β₁ = y β₂ := by
  rw [isIrreducibleMatrixRep_iff_of_repEquiv hζ, zeta2_def]
  rw [not_isIrreducibleMatrixRep_mkSwapTwoLocal_iff hk hn 1 1 (mul_one 1) (mul_one 1) y
    (by group)]
  simp

/-- Dual irreducibility criterion for `zeta2 k n y` (`1 ≤ k`, `3 ≤ n`): a representation `ζ`
equivalent to `zeta2 k n y` is irreducible if and only if `y` takes at least two distinct values. -/
theorem isIrreducibleMatrixRep_zeta2_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {y : Fin k → ℂˣ} {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hζ : RepEquiv ζ (zeta2 k n y)) :
    Representation.IsIrreducibleMatrixRep ζ ↔ ∃ β₁ β₂ : Fin k, y β₁ ≠ y β₂ := by
  rw [← not_iff_not, not_isIrreducibleMatrixRep_zeta2_iff hk hn hζ]
  push Not
  rfl

/-- Unconditional irreducibility of `zeta3 k n y`: for all `1 ≤ k`, `3 ≤ n`, and `y : Fin k → ℂˣ`,
every representation `ζ` equivalent to `zeta3 k n y` is irreducible (even when all `y β` are equal,
since `twinMat3 = diag(1, -1)` preserves neither the constant line nor the augmentation hyperplane
for `3 ≤ n`). -/
theorem isIrreducibleMatrixRep_zeta3 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {y : Fin k → ℂˣ} {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hζ : RepEquiv ζ (zeta3 k n y)) :
    Representation.IsIrreducibleMatrixRep ζ := by
  rw [isIrreducibleMatrixRep_iff_of_repEquiv hζ, zeta3_def]
  by_contra hred
  rw [not_isIrreducibleMatrixRep_mkSwapTwoLocal_iff hk hn twinMat3 twinMat3 twinMat3_mul_self
    twinMat3_mul_self y (gaugeDiag_two_conj_twinMat3 _)] at hred
  rcases hred.2 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> norm_num at h1

/-- Unconditional irreducibility of `zeta4 k n y`: for all `1 ≤ k`, `3 ≤ n`, and `y : Fin k → ℂˣ`,
every representation `ζ` equivalent to `zeta4 k n y` is irreducible (even when all `y β` are equal,
since `twinMat4 = diag(-1, 1)` preserves neither the constant line nor the augmentation hyperplane
for `3 ≤ n`). -/
theorem isIrreducibleMatrixRep_zeta4 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {y : Fin k → ℂˣ} {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hζ : RepEquiv ζ (zeta4 k n y)) :
    Representation.IsIrreducibleMatrixRep ζ := by
  rw [isIrreducibleMatrixRep_iff_of_repEquiv hζ, zeta4_def]
  by_contra hred
  rw [not_isIrreducibleMatrixRep_mkSwapTwoLocal_iff hk hn twinMat4 twinMat4 twinMat4_mul_self
    twinMat4_mul_self y (gaugeDiag_two_conj_twinMat4 _)] at hred
  rcases hred.2 with ⟨h0, _⟩ | ⟨h0, _⟩ <;> norm_num at h0

/-- Unconditional irreducibility of `zeta5 k n y`: for all `1 ≤ k`, `3 ≤ n`, and `y : Fin k → ℂˣ`,
every representation `ζ` equivalent to `zeta5 k n y` is irreducible (even when all `y β` are equal,
since for `3 ≤ n` the `2`-local embedding of `twinMat5 = diag(-1, -1)` acts as `1` on coordinates
`≥ 2` and preserves neither the constant line nor the augmentation hyperplane). -/
theorem isIrreducibleMatrixRep_zeta5 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {y : Fin k → ℂˣ} {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hζ : RepEquiv ζ (zeta5 k n y)) :
    Representation.IsIrreducibleMatrixRep ζ := by
  rw [isIrreducibleMatrixRep_iff_of_repEquiv hζ, zeta5_def]
  by_contra hred
  rw [not_isIrreducibleMatrixRep_mkSwapTwoLocal_iff hk hn twinMat5 twinMat5 twinMat5_mul_self
    twinMat5_mul_self y (gaugeDiag_two_conj_twinMat5 _)] at hred
  rcases hred.2 with ⟨h0, _⟩ | ⟨h0, _⟩ <;> norm_num at h0

/-- Concrete counterexample for `zeta3` at `(k, n) = (1, 3)` and `y = fun _ ↦ 1`: all virtual
parameters coincide, yet `zeta3 1 3 (fun _ ↦ 1)` is irreducible. -/
theorem counterexample_theorem_4_4_b_zeta3 :
    (∀ β₁ β₂ : Fin 1, (fun _ : Fin 1 ↦ (1 : ℂˣ)) β₁ = (fun _ : Fin 1 ↦ (1 : ℂˣ)) β₂) ∧
      Representation.IsIrreducibleMatrixRep (zeta3 1 3 (fun _ ↦ 1)) :=
  ⟨fun _ _ ↦ rfl, isIrreducibleMatrixRep_zeta3 (by omega) (by omega) (RepEquiv.refl _)⟩

/-- Concrete counterexample for `zeta4` at `(k, n) = (1, 3)` and `y = fun _ ↦ 1`: all virtual
parameters coincide, yet `zeta4 1 3 (fun _ ↦ 1)` is irreducible. -/
theorem counterexample_theorem_4_4_b_zeta4 :
    (∀ β₁ β₂ : Fin 1, (fun _ : Fin 1 ↦ (1 : ℂˣ)) β₁ = (fun _ : Fin 1 ↦ (1 : ℂˣ)) β₂) ∧
      Representation.IsIrreducibleMatrixRep (zeta4 1 3 (fun _ ↦ 1)) :=
  ⟨fun _ _ ↦ rfl, isIrreducibleMatrixRep_zeta4 (by omega) (by omega) (RepEquiv.refl _)⟩

/-- Concrete counterexample for `zeta5` at `(k, n) = (1, 3)` and `y = fun _ ↦ 1`: all virtual
parameters coincide, yet `zeta5 1 3 (fun _ ↦ 1)` is irreducible. -/
theorem counterexample_theorem_4_4_b_zeta5 :
    (∀ β₁ β₂ : Fin 1, (fun _ : Fin 1 ↦ (1 : ℂˣ)) β₁ = (fun _ : Fin 1 ↦ (1 : ℂˣ)) β₂) ∧
      Representation.IsIrreducibleMatrixRep (zeta5 1 3 (fun _ ↦ 1)) :=
  ⟨fun _ _ ↦ rfl, isIrreducibleMatrixRep_zeta5 (by omega) (by omega) (RepEquiv.refl _)⟩

/-- Exact reducibility criterion for `zeta6 k n z y` (`1 ≤ k`, `3 ≤ n`): a representation `ζ`
equivalent to `zeta6 k n z y` is reducible if and only if all virtual parameters `y β` coincide and
`(y ⟨0, hk⟩ : ℂ) * (z : ℂ) = 2` (in which case the gauge-conjugated representation preserves the
augmentation hyperplane `augHyperplane n`). -/
theorem not_isIrreducibleMatrixRep_zeta6_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {z : ℂˣ} {y : Fin k → ℂˣ}
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hζ : RepEquiv ζ (zeta6 k n z y)) :
    ¬ Representation.IsIrreducibleMatrixRep ζ ↔
      (∀ β₁ β₂ : Fin k, y β₁ = y β₂) ∧ (y ⟨0, hk⟩ : ℂ) * (z : ℂ) = 2 := by
  rw [isIrreducibleMatrixRep_iff_of_repEquiv hζ, zeta6_def]
  rw [not_isIrreducibleMatrixRep_mkSwapTwoLocal_iff hk hn (twinMat6 z) (twinMat6 (y ⟨0, hk⟩ * z))
    (twinMat6_mul_self z) (twinMat6_mul_self _) y (gaugeDiag_two_conj_twinMat6 _ z)]
  refine and_congr_right fun _ ↦ ?_
  simp only [coe_twinMat6, mat2_00, mat2_01, mat2_10, mat2_11, Units.val_mul]
  constructor
  · rintro (⟨_, hbad⟩ | ⟨_, hcol⟩)
    · norm_num at hbad
    · linear_combination hcol
  · intro hyz
    refine Or.inr ⟨by norm_num, ?_⟩
    linear_combination hyz

/-- Exact irreducibility criterion for `zeta6 k n z y` (`1 ≤ k`, `3 ≤ n`): a representation `ζ`
equivalent to `zeta6 k n z y` is irreducible if and only if either two virtual parameters `y β₁`
and `y β₂` differ or `(y ⟨0, hk⟩ : ℂ) * (z : ℂ) ≠ 2`. -/
theorem isIrreducibleMatrixRep_zeta6_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {z : ℂˣ} {y : Fin k → ℂˣ}
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hζ : RepEquiv ζ (zeta6 k n z y)) :
    Representation.IsIrreducibleMatrixRep ζ ↔
      (∃ β₁ β₂ : Fin k, y β₁ ≠ y β₂) ∨ (y ⟨0, hk⟩ : ℂ) * (z : ℂ) ≠ 2 := by
  rw [← not_iff_not, not_isIrreducibleMatrixRep_zeta6_iff hk hn hζ]
  push Not
  rfl

/-- Exact reducibility criterion for `zeta7 k n z y` (`1 ≤ k`, `3 ≤ n`): a representation `ζ`
equivalent to `zeta7 k n z y` is reducible if and only if all virtual parameters `y β` coincide and
`(y ⟨0, hk⟩ : ℂ) * (z : ℂ) = 2` (in which case the gauge-conjugated representation fixes
`constVec n`). -/
theorem not_isIrreducibleMatrixRep_zeta7_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {z : ℂˣ} {y : Fin k → ℂˣ}
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hζ : RepEquiv ζ (zeta7 k n z y)) :
    ¬ Representation.IsIrreducibleMatrixRep ζ ↔
      (∀ β₁ β₂ : Fin k, y β₁ = y β₂) ∧ (y ⟨0, hk⟩ : ℂ) * (z : ℂ) = 2 := by
  rw [isIrreducibleMatrixRep_iff_of_repEquiv hζ, zeta7_def]
  rw [not_isIrreducibleMatrixRep_mkSwapTwoLocal_iff hk hn (twinMat7 z) (twinMat7 (y ⟨0, hk⟩ * z))
    (twinMat7_mul_self z) (twinMat7_mul_self _) y (gaugeDiag_two_conj_twinMat7 _ z)]
  refine and_congr_right fun _ ↦ ?_
  simp only [coe_twinMat7, mat2_00, mat2_01, mat2_10, mat2_11, Units.val_mul]
  constructor
  · rintro (⟨hrow, _⟩ | ⟨hbad, _⟩)
    · linear_combination hrow
    · norm_num at hbad
  · intro hyz
    refine Or.inl ⟨?_, by norm_num⟩
    linear_combination hyz

/-- Exact irreducibility criterion for `zeta7 k n z y` (`1 ≤ k`, `3 ≤ n`): a representation `ζ`
equivalent to `zeta7 k n z y` is irreducible if and only if either two virtual parameters `y β₁`
and `y β₂` differ or `(y ⟨0, hk⟩ : ℂ) * (z : ℂ) ≠ 2`. -/
theorem isIrreducibleMatrixRep_zeta7_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {z : ℂˣ} {y : Fin k → ℂˣ}
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hζ : RepEquiv ζ (zeta7 k n z y)) :
    Representation.IsIrreducibleMatrixRep ζ ↔
      (∃ β₁ β₂ : Fin k, y β₁ ≠ y β₂) ∨ (y ⟨0, hk⟩ : ℂ) * (z : ℂ) ≠ 2 := by
  rw [← not_iff_not, not_isIrreducibleMatrixRep_zeta7_iff hk hn hζ]
  push Not
  rfl

/-- Exact evaluation of `zeta6 k n z (fun _ ↦ 1) (twinGen ⟨0, _⟩)` on `e₁ - e₂` plus `e₁ - e₂`
(`3 ≤ n`): the result equals `(z : ℂ) • e₀ - (2 : ℂ) • e₂`, which lies in `augHyperplane n`
precisely when `(z : ℂ) = 2`. -/
theorem zeta6_twinGen_zero_diff_add {k n : ℕ} (hn : 3 ≤ n) (z : ℂˣ) :
    (zeta6 k n z (fun _ ↦ 1) (twinGen ⟨0, by omega⟩) : Matrix (Fin n) (Fin n) ℂ) *ᵥ
        (Pi.single ⟨1, by omega⟩ (1 : ℂ) - Pi.single ⟨2, by omega⟩ 1) +
      (Pi.single ⟨1, by omega⟩ (1 : ℂ) - Pi.single ⟨2, by omega⟩ 1) =
    (z : ℂ) • Pi.single ⟨0, by omega⟩ 1 - (2 : ℂ) • Pi.single ⟨2, by omega⟩ 1 := by
  let e₀ : Fin n → ℂ := Pi.single ⟨0, by omega⟩ 1
  let e₁ : Fin n → ℂ := Pi.single ⟨1, by omega⟩ 1
  let e₂ : Fin n → ℂ := Pi.single ⟨2, by omega⟩ 1
  change (zeta6 k n z (fun _ ↦ 1) (twinGen ⟨0, by omega⟩) : Matrix (Fin n) (Fin n) ℂ) *ᵥ
      (e₁ - e₂) + (e₁ - e₂) = (z : ℂ) • e₀ - (2 : ℂ) • e₂
  ext r
  simp only [zeta6_twinGen, Matrix.GeneralLinearGroup.coe_blockTwo, coe_twinMat6, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_blockTwo_apply]
  split_ifs with hr0 hr1
  · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
    rw [hr_eq]
    simp [e₀, e₁, e₂, Fin.ext_iff]
  · have hr_eq : r = ⟨1, by omega⟩ := Fin.ext hr1
    rw [hr_eq]
    simp [e₀, e₁, e₂, Fin.ext_iff]
  · have hr_ne0 : r ≠ ⟨0, by omega⟩ := fun h ↦ hr0 (congrArg Fin.val h)
    have hr_ne1 : r ≠ ⟨1, by omega⟩ := fun h ↦ hr1 (congrArg Fin.val h)
    by_cases hr2 : r = ⟨2, by omega⟩
    · rw [hr2]
      simp [e₀, e₁, e₂, Fin.ext_iff, ← two_mul]
    · simp [e₀, e₁, e₂, hr_ne0, hr_ne1, hr2]

/-- Concrete reducible counterexample for `zeta6` at `(k, n) = (1, 3)`, `y = fun _ ↦ 1`, and
`z = 2`: `zeta6 1 3 (Units.mk0 2 two_ne_zero) (fun _ ↦ 1)` preserves the proper nonzero
augmentation hyperplane `augHyperplane 3` and is therefore reducible. -/
theorem counterexample_theorem_4_4_c_zeta6 :
    ¬ Representation.IsIrreducibleMatrixRep
      (zeta6 1 3 (Units.mk0 (2 : ℂ) two_ne_zero) (fun _ ↦ 1)) := by
  rw [not_isIrreducibleMatrixRep_zeta6_iff (by omega) (by omega) (RepEquiv.refl _)]
  exact ⟨fun _ _ ↦ rfl, by simp⟩

/-- Concrete reducible counterexample for `zeta7` at `(k, n) = (1, 3)`, `y = fun _ ↦ 1`, and
`z = 2`: `zeta7 1 3 (Units.mk0 2 two_ne_zero) (fun _ ↦ 1)` fixes the nonzero vector `constVec 3`
and is therefore reducible. -/
theorem counterexample_theorem_4_4_c_zeta7 :
    ¬ Representation.IsIrreducibleMatrixRep
      (zeta7 1 3 (Units.mk0 (2 : ℂ) two_ne_zero) (fun _ ↦ 1)) := by
  rw [not_isIrreducibleMatrixRep_zeta7_iff (by omega) (by omega) (RepEquiv.refl _)]
  exact ⟨fun _ _ ↦ rfl, by simp⟩

/-- Exact reducibility criterion for `zeta8 k n a b y` (`1 ≤ k`, `3 ≤ n`): a representation `ζ`
equivalent to `zeta8 k n a b y` is reducible if and only if all virtual parameters `y β` coincide
and either `(b : ℂ) / (y ⟨0, hk⟩ : ℂ) = 1 + a` or `(b : ℂ) / (y ⟨0, hk⟩ : ℂ) = 1 - a`. -/
theorem not_isIrreducibleMatrixRep_zeta8_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {a : ℂ} {b : ℂˣ} {y : Fin k → ℂˣ}
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hζ : RepEquiv ζ (zeta8 k n a b y)) :
    ¬ Representation.IsIrreducibleMatrixRep ζ ↔
      (∀ β₁ β₂ : Fin k, y β₁ = y β₂) ∧
      ((b : ℂ) / (y ⟨0, hk⟩ : ℂ) = 1 + a ∨ (b : ℂ) / (y ⟨0, hk⟩ : ℂ) = 1 - a) := by
  rw [isIrreducibleMatrixRep_iff_of_repEquiv hζ, zeta8_def]
  set y₀ : ℂˣ := y ⟨0, hk⟩
  rw [not_isIrreducibleMatrixRep_mkSwapTwoLocal_iff hk hn (twinMat8 a b)
    (twinMat8 a (b * y₀⁻¹)) (twinMat8_mul_self a b) (twinMat8_mul_self a _) y
    (gaugeDiag_two_conj_twinMat8 y₀ a b)]
  refine and_congr_right fun _ ↦ ?_
  set c : ℂ := ((b * y₀⁻¹ : ℂˣ) : ℂ)
  have hc_ne : c ≠ 0 := (b * y₀⁻¹).ne_zero
  have hc_div : c = (b : ℂ) / (y₀ : ℂ) := by
    simp [c, div_eq_mul_inv]
  simp only [coe_twinMat8, mat2_00, mat2_01, mat2_10, mat2_11, ← hc_div]
  constructor
  · rintro (⟨_, hrow1⟩ | ⟨hcol0, _⟩)
    · exact Or.inr (by linear_combination hrow1)
    · exact Or.inl (by linear_combination hcol0)
  · rintro (hplus | hminus)
    · refine Or.inr ⟨by linear_combination hplus, ?_⟩
      field_simp
      linear_combination (a - 1) * hplus
    · refine Or.inl ⟨?_, by linear_combination hminus⟩
      field_simp
      linear_combination (-a - 1) * hminus

/-- Dual irreducibility criterion for `zeta8 k n a b y` (`1 ≤ k`, `3 ≤ n`): a representation `ζ`
equivalent to `zeta8 k n a b y` is irreducible if and only if either two virtual parameters `y β₁`
and `y β₂` differ or `(b : ℂ) / (y ⟨0, hk⟩ : ℂ)` equals neither `1 + a` nor `1 - a`. -/
theorem isIrreducibleMatrixRep_zeta8_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {a : ℂ} {b : ℂˣ} {y : Fin k → ℂˣ}
    {ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hζ : RepEquiv ζ (zeta8 k n a b y)) :
    Representation.IsIrreducibleMatrixRep ζ ↔
      (∃ β₁ β₂ : Fin k, y β₁ ≠ y β₂) ∨
      ((b : ℂ) / (y ⟨0, hk⟩ : ℂ) ≠ 1 + a ∧ (b : ℂ) / (y ⟨0, hk⟩ : ℂ) ≠ 1 - a) := by
  rw [← not_iff_not, not_isIrreducibleMatrixRep_zeta8_iff hk hn hζ]
  push Not
  exact and_congr_right fun _ ↦ Classical.or_iff_not_imp_left

/-- Complete repaired characterization of reducibility and irreducibility for complex
representations `ζ : M_kVT_n →* GL (Fin n) ℂ` (`1 ≤ k`, `3 ≤ n`) equivalent to each of the eight
homogeneous `2`-local families `zeta1` through `zeta8`:
* `(a)` `zeta1` is always reducible;
* `(b)` `zeta2 y` is reducible iff all `y β` coincide, while `zeta3 y`, `zeta4 y`, and `zeta5 y`
  are unconditionally irreducible;
* `(c)` `zeta6 z y` and `zeta7 z y` are reducible iff all `y β` coincide and
  `(y ⟨0, hk⟩ : ℂ) * (z : ℂ) = 2`;
* `(d)` `zeta8 a b y` is reducible iff all `y β` coincide and
  `(b : ℂ) / (y ⟨0, hk⟩ : ℂ) = 1 + a` or `1 - a`. -/
theorem theorem_4_4 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ) :
    (RepEquiv ζ (zeta1 k n) → ¬ Representation.IsIrreducibleMatrixRep ζ) ∧
    (∀ y : Fin k → ℂˣ, RepEquiv ζ (zeta2 k n y) →
      (¬ Representation.IsIrreducibleMatrixRep ζ ↔ ∀ β₁ β₂ : Fin k, y β₁ = y β₂)) ∧
    (∀ y : Fin k → ℂˣ,
      (RepEquiv ζ (zeta3 k n y) ∨ RepEquiv ζ (zeta4 k n y) ∨ RepEquiv ζ (zeta5 k n y)) →
      Representation.IsIrreducibleMatrixRep ζ) ∧
    (∀ (z : ℂˣ) (y : Fin k → ℂˣ),
      (RepEquiv ζ (zeta6 k n z y) ∨ RepEquiv ζ (zeta7 k n z y)) →
      (¬ Representation.IsIrreducibleMatrixRep ζ ↔
        (∀ β₁ β₂ : Fin k, y β₁ = y β₂) ∧ (y ⟨0, hk⟩ : ℂ) * (z : ℂ) = 2)) ∧
    (∀ (a : ℂ) (b : ℂˣ) (y : Fin k → ℂˣ), RepEquiv ζ (zeta8 k n a b y) →
      (¬ Representation.IsIrreducibleMatrixRep ζ ↔
        (∀ β₁ β₂ : Fin k, y β₁ = y β₂) ∧
        ((b : ℂ) / (y ⟨0, hk⟩ : ℂ) = 1 + a ∨ (b : ℂ) / (y ⟨0, hk⟩ : ℂ) = 1 - a))) := by
  refine ⟨not_isIrreducibleMatrixRep_zeta1 (by omega),
    fun y h ↦ not_isIrreducibleMatrixRep_zeta2_iff hk hn h,
    fun y h ↦ ?_,
    fun z y h ↦ ?_,
    fun a b y h ↦ not_isIrreducibleMatrixRep_zeta8_iff hk hn h⟩
  · rcases h with h3 | h4 | h5
    · exact isIrreducibleMatrixRep_zeta3 hk hn h3
    · exact isIrreducibleMatrixRep_zeta4 hk hn h4
    · exact isIrreducibleMatrixRep_zeta5 hk hn h5
  · rcases h with h6 | h7
    · exact not_isIrreducibleMatrixRep_zeta6_iff hk hn h6
    · exact not_isIrreducibleMatrixRep_zeta7_iff hk hn h7

/-- Complete repaired irreducibility classification for arbitrary complex homogeneous `2`-local
representations `ζ : M_kVT_n →* GL (Fin n) ℂ` (`1 ≤ k`, `3 ≤ n`), combining the eight-family
classification with each family's exact reducibility or irreducibility criterion. -/
theorem irreducibility_of_homogeneous_two_local_rep {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hζ : Representation.IsHomogeneousTwoLocalRep n (MultiVirtualTwinGroup.genFamily k n) ζ) :
    (RepEquiv ζ (zeta1 k n) ∧ ¬ Representation.IsIrreducibleMatrixRep ζ) ∨
    (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta2 k n y) ∧
      (¬ Representation.IsIrreducibleMatrixRep ζ ↔ ∀ β₁ β₂ : Fin k, y β₁ = y β₂)) ∨
    (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta3 k n y) ∧ Representation.IsIrreducibleMatrixRep ζ) ∨
    (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta4 k n y) ∧ Representation.IsIrreducibleMatrixRep ζ) ∨
    (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta5 k n y) ∧ Representation.IsIrreducibleMatrixRep ζ) ∨
    (∃ (z : ℂˣ) (y : Fin k → ℂˣ), RepEquiv ζ (zeta6 k n z y) ∧
      (¬ Representation.IsIrreducibleMatrixRep ζ ↔
        (∀ β₁ β₂ : Fin k, y β₁ = y β₂) ∧ (y ⟨0, hk⟩ : ℂ) * (z : ℂ) = 2)) ∨
    (∃ (z : ℂˣ) (y : Fin k → ℂˣ), RepEquiv ζ (zeta7 k n z y) ∧
      (¬ Representation.IsIrreducibleMatrixRep ζ ↔
        (∀ β₁ β₂ : Fin k, y β₁ = y β₂) ∧ (y ⟨0, hk⟩ : ℂ) * (z : ℂ) = 2)) ∨
    (∃ (a : ℂ) (b : ℂˣ) (y : Fin k → ℂˣ), RepEquiv ζ (zeta8 k n a b y) ∧
      (¬ Representation.IsIrreducibleMatrixRep ζ ↔
        (∀ β₁ β₂ : Fin k, y β₁ = y β₂) ∧
        ((b : ℂ) / (y ⟨0, hk⟩ : ℂ) = 1 + a ∨ (b : ℂ) / (y ⟨0, hk⟩ : ℂ) = 1 - a))) := by
  rcases classification_of_homogeneous_two_local_rep hk hn ζ hζ with
    h1 | ⟨y, h2⟩ | ⟨y, h3⟩ | ⟨y, h4⟩ | ⟨y, h5⟩ | ⟨z, y, h6⟩ | ⟨z, y, h7⟩ | ⟨a, b, y, h8⟩
  · exact Or.inl ⟨h1, not_isIrreducibleMatrixRep_zeta1 (by omega) h1⟩
  · exact Or.inr (Or.inl ⟨y, h2, not_isIrreducibleMatrixRep_zeta2_iff hk hn h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨y, h3, isIrreducibleMatrixRep_zeta3 hk hn h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y, h4, isIrreducibleMatrixRep_zeta4 hk hn h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨y, h5, isIrreducibleMatrixRep_zeta5 hk hn h5⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨z, y, h6, not_isIrreducibleMatrixRep_zeta6_iff hk hn h6⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨z, y, h7, not_isIrreducibleMatrixRep_zeta7_iff hk hn h7⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨a, b, y, h8, not_isIrreducibleMatrixRep_zeta8_iff hk hn h8⟩))))))

end EightFamiliesIrreducibility

end Papers.arxiv_2605_13090
