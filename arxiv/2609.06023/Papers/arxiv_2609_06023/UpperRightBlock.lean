module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Ingrosso,
   "A Note on Additive Diameter", arXiv:2609.06023 (v1), https://arxiv.org/abs/2609.06023v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2609_06023.Averaging
public import Papers.arxiv_2609_06023.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.Algebra.Lie.GeneralLinear.Basic

/-!
# Upper Right Block Closed Subspaces of $\mathfrak{sl}_n(\mathbb{C})$

This module formalizes Section 2.3 and the subspace-decomposition and permutation-conjugation
lemmas of Section 3 of Ernesto Ingrosso, "A Note on Additive Diameter" (`arXiv:2609.06023v1`).

## Main declarations

* `upperBorelSL`, `mem_upperBorelSL_iff`, `upperBorelLieSubalgebra`,
  `mem_upperBorelLieSubalgebra_iff`: the standard upper-triangular Borel subgroup
  $B \le \mathrm{SL}_n(\mathbb{C})$ and its Lie algebra $\mathfrak{b} \le
  \mathfrak{sl}_n(\mathbb{C})$.
* `upperRightBlock`, `mem_upperRightBlock_iff`, `mem_upperRightBlock_iff_mem_span_single`,
  `upperRightBlock_mono`, `single_mem_upperRightBlock`, `singleSubSingle_mem_upperRightBlock`:
  the upper-right block subspace $B_{ij} = \langle E_{k\ell} : k \le i,\ \ell \ge j
  \rangle_{\mathbb{C}} \cap \mathfrak{sl}_n(\mathbb{C})$.
* `IsUpperRightBlockClosed`, `isUpperRightBlockClosed_of_borelStable`: characterization of
  upper-right-block-closed subspaces of $\mathfrak{sl}_n(\mathbb{C})$ and proof that every
  $B$-stable subspace of $\mathfrak{sl}_n(\mathbb{C})$ is upper right block closed.
* `offDiagSupport`, `offDiagUnitSpan`, `finrank_offDiagUnitSpan_eq_card`,
  `disjoint_offDiagUnitSpan_diagonalCartan`,
  `eq_sup_offDiagUnitSpan_inter_diagonalCartan_of_isUpperRightBlockClosed`,
  `card_offDiagSupport_gt_of_isUpperRightBlockClosed`: direct-sum decomposition
  $U = \langle E_{ij} : (i, j) \in S \rangle_{\mathbb{C}} \oplus (U \cap D)$, exact dimension of
  off-diagonal coordinate spans, and the lower bound $|S| > \varepsilon n^2 - (n - 1)$ when
  $\dim U > \varepsilon n^2$.
* `exists_sl_conj_offDiagUnitSpan_eq`: realization of any permutation $\sigma \in
  \mathrm{Sym}(n)$ on off-diagonal matrix-unit spans by conjugation in
  $\mathrm{SL}_n(\mathbb{C})$.

## Source correspondence

* Section 2.3: `upperBorelSL`, `upperBorelLieSubalgebra`, `upperRightBlock`,
  `mem_upperRightBlock_iff_mem_span_single`, `IsUpperRightBlockClosed`,
  `isUpperRightBlockClosed_of_borelStable`.
* Section 3, proof of `\label{prop:corrected53}` (support bound and permutation conjugation):
  `offDiagSupport`, `offDiagUnitSpan`, `finrank_offDiagUnitSpan_eq_card`,
  `disjoint_offDiagUnitSpan_diagonalCartan`,
  `eq_sup_offDiagUnitSpan_inter_diagonalCartan_of_isUpperRightBlockClosed`,
  `card_offDiagSupport_gt_of_isUpperRightBlockClosed`, `exists_sl_conj_offDiagUnitSpan_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2609_06023

open LieAlgebra.SpecialLinear Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

section BorelSubgroup

/-- The standard Borel subgroup `B ≤ SL_n(ℂ)` consisting of upper-triangular matrices
(`A_{ij} = 0` whenever `i > j`). -/
def upperBorelSL (n : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℂ) where
  carrier := { g | ∀ i j : Fin n, j < i → (g : Matrix (Fin n) (Fin n) ℂ) i j = 0 }
  one_mem' := by
    intro i j hji
    exact Matrix.one_apply_ne (ne_of_gt hji)
  mul_mem' := by
    intro a b ha hb i j hji
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k < i
    · simp [ha i k hki]
    · have hik : i ≤ k := not_lt.mp hki
      have hjk : j < k := lt_of_lt_of_le hji hik
      simp [hb k j hjk]
  inv_mem' := by
    intro a ha
    have htri : (a : Matrix (Fin n) (Fin n) ℂ).BlockTriangular id := fun i j hji ↦ ha i j hji
    have hdet : (a : Matrix (Fin n) (Fin n) ℂ).det = 1 := a.2
    rw [Matrix.det_of_isUpperTriangular htri] at hdet
    have hdiag_ne : ∀ k : Fin n, (a : Matrix (Fin n) (Fin n) ℂ) k k ≠ 0 := by
      intro k hk0
      have hprod0 : (∏ m : Fin n, (a : Matrix (Fin n) (Fin n) ℂ) m m) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) hk0
      rw [hprod0] at hdet
      exact zero_ne_one hdet
    have hinv_aux : ∀ (d : ℕ) (i j : Fin n),
        n - i.val ≤ d → j < i →
          ((a⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j = 0 := by
      intro d
      induction d with
      | zero =>
        intro i _ hd _
        omega
      | succ d ih =>
        intro i j hd hji
        have hmul0 :
            ((a : Matrix (Fin n) (Fin n) ℂ) *
              ((a⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) i j =
              0 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne (ne_of_gt hji)]
        rw [Matrix.mul_apply, Finset.sum_eq_single i] at hmul0
        · exact (mul_eq_zero.mp hmul0).resolve_left (hdiag_ne i)
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · simp [ha i k hlt]
          · have hjk : j < k := lt_trans hji hgt
            simp [ih k j (by omega) hjk]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
    intro i j hji
    exact hinv_aux (n - i.val) i j le_rfl hji

/-- Membership in `upperBorelSL n` means vanishing strictly below the diagonal. -/
@[simp]
theorem mem_upperBorelSL_iff {n : ℕ} {g : Matrix.SpecialLinearGroup (Fin n) ℂ} :
    g ∈ upperBorelSL n ↔ ∀ i j : Fin n, j < i → (g : Matrix (Fin n) (Fin n) ℂ) i j = 0 :=
  Iff.rfl

/-- The standard Borel subalgebra `𝔟 = {A ∈ sl_n(ℂ) : A_{ij} = 0 whenever i > j}`, coinciding
with `LieAlgebra.SpecialLinear.upperBorel (Fin n) ℂ`. -/
def upperBorelLieSubalgebra (n : ℕ) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  upperBlockParabolic id ℂ

/-- Membership in `upperBorelLieSubalgebra n` means vanishing strictly below the diagonal. -/
@[simp]
theorem mem_upperBorelLieSubalgebra_iff {n : ℕ} {A : sl (Fin n) ℂ} :
    A ∈ upperBorelLieSubalgebra n ↔ ∀ i j : Fin n, j < i → A.1 i j = 0 := by
  simp only [upperBorelLieSubalgebra, mem_upperBlockParabolic_iff, id_eq, not_le]

/-- Upper-triangular elementary transvection `I + c E_{ab}` in `SL_n(ℂ)` for `a < b`. -/
noncomputable def upperTransvectionSL {n : ℕ} (a b : Fin n) (hab : a < b) (c : ℂ) :
    Matrix.SpecialLinearGroup (Fin n) ℂ :=
  ⟨Matrix.transvection a b c, Matrix.det_transvection_of_ne a b (ne_of_lt hab) c⟩

theorem upperTransvectionSL_mem_upperBorelSL {n : ℕ} (a b : Fin n) (hab : a < b) (c : ℂ) :
    upperTransvectionSL a b hab c ∈ upperBorelSL n := by
  rw [mem_upperBorelSL_iff]
  intro i j hji
  change (1 + Matrix.single a b c) i j = 0
  rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hji), zero_add, Matrix.single_apply,
    ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩
  exact False.elim (lt_asymm hab hji)

theorem upperTransvectionSL_inv_coe {n : ℕ} (a b : Fin n) (hab : a < b) (c : ℂ) :
    ((upperTransvectionSL a b hab c)⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.transvection a b (-c) := by
  apply Matrix.inv_eq_right_inv
  change Matrix.transvection a b c * Matrix.transvection a b (-c) = 1
  rw [Matrix.transvection_mul_transvection_same a b (ne_of_lt hab), add_neg_cancel,
    Matrix.transvection_zero]

/-- Diagonal element `diag(t_0, ..., t_{n-1})` in `SL_n(ℂ)` when `∏ k, t k = 1`. -/
def diagSL {n : ℕ} (t : Fin n → ℂ) (ht : ∏ k : Fin n, t k = 1) :
    Matrix.SpecialLinearGroup (Fin n) ℂ :=
  ⟨Matrix.diagonal t, by simp [ht]⟩

theorem diagSL_mem_upperBorelSL {n : ℕ} (t : Fin n → ℂ) (ht : ∏ k : Fin n, t k = 1) :
    diagSL t ht ∈ upperBorelSL n := by
  rw [mem_upperBorelSL_iff]
  intro i j hji
  exact Matrix.diagonal_apply_ne t (ne_of_gt hji)

theorem conj_diagSL_apply {n : ℕ} (t : Fin n → ℂ) (ht : ∏ k : Fin n, t k = 1)
    (X : sl (Fin n) ℂ) (p q : Fin n) :
    (slConjRep n (MulOpposite.op (diagSL t ht)) X).1 p q = (t p)⁻¹ * t q * X.1 p q := by
  have hinv :
      ((diagSL t ht)⁻¹ : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun k ↦ (t k)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    have h1 : (diagSL t ht : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal t := rfl
    rw [h1, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      have hta0 : t a ≠ 0 := by
        intro h0
        have hprod := Finset.prod_eq_zero (Finset.mem_univ a) h0
        rw [hprod] at ht
        exact zero_ne_one ht
      simp [mul_inv_cancel₀ hta0]
    · simp [hab]
  change (((diagSL t ht)⁻¹ : Matrix (Fin n) (Fin n) ℂ) * X.1 *
    (diagSL t ht : Matrix (Fin n) (Fin n) ℂ)) p q = _
  rw [hinv]
  dsimp [diagSL]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

end BorelSubgroup

section UpperRightBlockDef

/-- The upper-right block subspace `B_{ij} = ⟨E_{kℓ} : k ≤ i, ℓ ≥ j⟩_ℂ ∩ sl_n(ℂ)`. -/
def upperRightBlock {n : ℕ} (i j : Fin n) : Submodule ℂ (sl (Fin n) ℂ) where
  carrier := { X | ∀ k l : Fin n, ¬ (k ≤ i ∧ j ≤ l) → X.1 k l = 0 }
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' := fun hX hY k l hkl ↦ by simp [hX k l hkl, hY k l hkl]
  smul_mem' := fun c _ hX k l hkl ↦ by simp [hX k l hkl]

/-- Entrywise characterization of membership in `upperRightBlock i j`. -/
@[simp]
theorem mem_upperRightBlock_iff {n : ℕ} {i j : Fin n} {X : sl (Fin n) ℂ} :
    X ∈ upperRightBlock i j ↔ ∀ k l : Fin n, ¬ (k ≤ i ∧ j ≤ l) → X.1 k l = 0 :=
  Iff.rfl

/-- `upperRightBlock i j` coincides with the intersection of `sl_n(ℂ)` with the `ℂ`-span of
standard matrix units `{E_{kℓ} : k ≤ i, j ≤ ℓ}`. -/
theorem mem_upperRightBlock_iff_mem_span_single {n : ℕ} {i j : Fin n} {X : sl (Fin n) ℂ} :
    X ∈ upperRightBlock i j ↔
      X.1 ∈ Submodule.span ℂ
        { M : Matrix (Fin n) (Fin n) ℂ |
          ∃ k l : Fin n, k ≤ i ∧ j ≤ l ∧ M = Matrix.single k l 1 } := by
  constructor
  · intro hX
    have hexpand :
        X.1 = ∑ k : Fin n, ∑ l : Fin n,
          if k ≤ i ∧ j ≤ l then X.1 k l • Matrix.single k l (1 : ℂ) else 0 := by
      ext p q
      simp only [Matrix.sum_apply]
      rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
      · by_cases hpq : p ≤ i ∧ j ≤ q
        · simp [hpq]
        · simp [hpq, hX p q hpq]
      · intro l _ hlq
        split_ifs
        · simp [hlq]
        · rfl
      · intro hq
        exact absurd (Finset.mem_univ q) hq
      · intro k _ hkp
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        split_ifs
        · simp [hkp]
        · rfl
      · intro hp
        exact absurd (Finset.mem_univ p) hp
    rw [hexpand]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun l _ ↦ ?_
    split_ifs with hkl
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, l, hkl.1, hkl.2, rfl⟩)
    · exact Submodule.zero_mem _
  · intro hmem k l hkl
    let evalKL : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M ↦ M k l
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hle :
        Submodule.span ℂ
          { M : Matrix (Fin n) (Fin n) ℂ |
            ∃ a b : Fin n, a ≤ i ∧ j ≤ b ∧ M = Matrix.single a b 1 } ≤
          LinearMap.ker evalKL := by
      rw [Submodule.span_le]
      rintro _ ⟨a, b, ha, hb, rfl⟩
      change Matrix.single a b (1 : ℂ) k l = 0
      rw [Matrix.single_apply, ite_eq_right_iff]
      rintro ⟨rfl, rfl⟩
      exact False.elim (hkl ⟨ha, hb⟩)
    exact hle hmem

theorem upperRightBlock_mono {n : ℕ} {i₁ i₂ j₁ j₂ : Fin n} (hi : i₁ ≤ i₂) (hj : j₂ ≤ j₁) :
    upperRightBlock i₁ j₁ ≤ upperRightBlock i₂ j₂ := by
  intro X hX k l hkl
  refine hX k l fun ⟨hk, hl⟩ ↦ hkl ⟨le_trans hk hi, le_trans hj hl⟩

theorem single_mem_upperRightBlock {n : ℕ} {i j k l : Fin n} (hkl : k ≠ l)
    (hk : k ≤ i) (hl : j ≤ l) (c : ℂ) :
    single k l hkl c ∈ upperRightBlock i j := by
  intro a b hab
  rw [val_single, Matrix.single_apply, ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩
  exact absurd ⟨hk, hl⟩ hab

theorem singleSubSingle_mem_upperRightBlock {n : ℕ} {i j a b : Fin n}
    (ha1 : j ≤ a) (ha2 : a ≤ i) (hb1 : j ≤ b) (hb2 : b ≤ i) (c : ℂ) :
    singleSubSingle a b c ∈ upperRightBlock i j := by
  intro p q hpq
  rw [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
  have h1 : ¬ (a = p ∧ a = q) := by
    rintro ⟨rfl, rfl⟩
    exact hpq ⟨ha2, ha1⟩
  have h2 : ¬ (b = p ∧ b = q) := by
    rintro ⟨rfl, rfl⟩
    exact hpq ⟨hb2, hb1⟩
  simp [h1, h2]

/-- A subspace `U ≤ sl_n(ℂ)` is *upper right block closed* if `u ∈ U`, `u_{ij} ≠ 0`, `i ≠ j`
implies `B_{ij} ≤ U`. -/
def IsUpperRightBlockClosed {n : ℕ} (U : Submodule ℂ (sl (Fin n) ℂ)) : Prop :=
  ∀ u ∈ U, ∀ i j : Fin n, i ≠ j → u.1 i j ≠ 0 → upperRightBlock i j ≤ U

/-- Unfolding lemma for `IsUpperRightBlockClosed`. -/
theorem isUpperRightBlockClosed_iff {n : ℕ} (U : Submodule ℂ (sl (Fin n) ℂ)) :
    IsUpperRightBlockClosed U ↔
      ∀ u ∈ U, ∀ i j : Fin n, i ≠ j → u.1 i j ≠ 0 → upperRightBlock i j ≤ U :=
  Iff.rfl

end UpperRightBlockDef

section BorelStableToUpperRightBlock

private lemma matrix_mul_single_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (a b p q : Fin n) :
    (M * Matrix.single a b (1 : ℂ)) p q = if q = b then M p a else 0 := by
  rw [Matrix.mul_apply]
  by_cases hqb : q = b
  · subst hqb
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka
      simp [hka.symm]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  · simp only [hqb, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Ne.symm hqb]

private lemma single_mul_matrix_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (a b p q : Fin n) :
    (Matrix.single a b (1 : ℂ) * M) p q = if p = a then M b q else 0 := by
  rw [Matrix.mul_apply]
  by_cases hpa : p = a
  · subst hpa
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hkb
      simp [hkb.symm]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  · simp only [hpa, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Ne.symm hpa]

private lemma conj_upperTransvection_entry {n : ℕ} (a b : Fin n) (hab : a < b)
    (c : ℂ) (X : sl (Fin n) ℂ) (p q : Fin n) :
    (slConjRep n (MulOpposite.op (upperTransvectionSL a b hab c)) X).1 p q =
      X.1 p q + c * ((if q = b then X.1 p a else 0) - (if p = a then X.1 b q else 0)) -
        c ^ 2 * (if p = a ∧ q = b then X.1 b a else 0) := by
  change (((upperTransvectionSL a b hab c)⁻¹ : Matrix (Fin n) (Fin n) ℂ) * X.1 *
    (upperTransvectionSL a b hab c : Matrix (Fin n) (Fin n) ℂ)) p q = _
  rw [upperTransvectionSL_inv_coe]
  dsimp [upperTransvectionSL, Matrix.transvection]
  have hs_neg : Matrix.single a b (-c) = (-c) • Matrix.single a b (1 : ℂ) := by
    ext i j
    simp [Matrix.single_apply]
  have hs_pos : Matrix.single a b c = c • Matrix.single a b (1 : ℂ) := by
    ext i j
    simp [Matrix.single_apply]
  rw [hs_neg, hs_pos]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, matrix_mul_single_apply, single_mul_matrix_apply]
  by_cases hp : p = a
  · by_cases hq : q = b
    · simp [hp, hq]
      ring
    · simp [hp, hq]
  · by_cases hq : q = b
    · simp [hp, hq]
    · simp [hp, hq]

private lemma bracket_upper_single_mem_of_borelStable {n : ℕ}
    {U : Submodule ℂ (sl (Fin n) ℂ)}
    (hU : ∀ b ∈ upperBorelSL n, slConjSubspace U b ≤ U)
    {X : sl (Fin n) ℂ} (hX : X ∈ U) (a b : Fin n) (hab : a < b) :
    (⟨X.1 * Matrix.single a b 1 - Matrix.single a b 1 * X.1, by
      rw [mem_sl_iff, trace_sub, Matrix.trace_mul_comm, sub_self]⟩ : sl (Fin n) ℂ) ∈ U := by
  let g₁ := upperTransvectionSL a b hab 1
  let g₂ := upperTransvectionSL a b hab (-1)
  have hg₁ : slConjRep n (MulOpposite.op g₁) X ∈ U :=
    hU g₁ (upperTransvectionSL_mem_upperBorelSL a b hab 1) (Submodule.mem_map_of_mem hX)
  have hg₂ : slConjRep n (MulOpposite.op g₂) X ∈ U :=
    hU g₂ (upperTransvectionSL_mem_upperBorelSL a b hab (-1)) (Submodule.mem_map_of_mem hX)
  have hmem :
      (1 / 2 : ℂ) • (slConjRep n (MulOpposite.op g₁) X - slConjRep n (MulOpposite.op g₂) X) ∈ U :=
    U.smul_mem _ (U.sub_mem hg₁ hg₂)
  convert hmem using 1
  apply Subtype.ext
  ext p q
  change (X.1 * Matrix.single a b (1 : ℂ) - Matrix.single a b (1 : ℂ) * X.1 :
      Matrix (Fin n) (Fin n) ℂ) p q =
    (1 / 2 : ℂ) * ((slConjRep n (MulOpposite.op g₁) X).1 p q -
      (slConjRep n (MulOpposite.op g₂) X).1 p q)
  rw [Matrix.sub_apply, matrix_mul_single_apply, single_mul_matrix_apply,
    conj_upperTransvection_entry a b hab 1 X p q,
    conj_upperTransvection_entry a b hab (-1) X p q]
  ring

private lemma exists_diag_weights_ne_pm_one {n : ℕ} {i₀ j₀ : Fin n} (hij₀ : i₀ ≠ j₀) :
    ∃ t : Fin n → ℂ, (∏ k : Fin n, t k = 1) ∧
      (t i₀)⁻¹ * t j₀ ≠ 1 ∧ (t i₀)⁻¹ * t j₀ ≠ -1 := by
  classical
  have hn2 : 2 ≤ n := by
    have hlt := Fintype.one_lt_card_iff.mpr ⟨i₀, j₀, hij₀⟩
    rw [Fintype.card_fin] at hlt
    omega
  by_cases hn3 : 3 ≤ n
  · have hcard : ({i₀, j₀} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have hlt : ({i₀, j₀} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    have hri : r ≠ i₀ := hr.1
    have hrj : r ≠ j₀ := hr.2
    let t : Fin n → ℂ := fun k ↦ if k = i₀ then 2 else if k = r then (2 : ℂ)⁻¹ else 1
    refine ⟨t, ?_, ?_, ?_⟩
    · rw [← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase (Finset.univ.erase i₀) t
          (Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩)]
      have hrest : (∏ k ∈ (Finset.univ.erase i₀).erase r, t k) = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        simp only [Finset.mem_erase] at hk
        simp [t, hk.1, hk.2.1]
      rw [hrest]
      have hti : t i₀ = 2 := by simp [t]
      have htr : t r = (2 : ℂ)⁻¹ := by simp [t, hri]
      rw [hti, htr]
      norm_num
    · have hti : t i₀ = 2 := by simp [t]
      have htj : t j₀ = 1 := by simp [t, hij₀.symm, hrj.symm]
      rw [hti, htj]
      norm_num
    · have hti : t i₀ = 2 := by simp [t]
      have htj : t j₀ = 1 := by simp [t, hij₀.symm, hrj.symm]
      rw [hti, htj]
      norm_num
  · have hn_eq : n = 2 := by omega
    let t : Fin n → ℂ := fun k ↦ if k = i₀ then 2 else (2 : ℂ)⁻¹
    have hprod : (∏ k : Fin n, t k) = 1 := by
      have huniv : (Finset.univ : Finset (Fin n)) = {i₀, j₀} := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hk : k.val < 2 := hn_eq ▸ k.2
        have hi : i₀.val < 2 := hn_eq ▸ i₀.2
        have hj : j₀.val < 2 := hn_eq ▸ j₀.2
        have hne : i₀.val ≠ j₀.val := Fin.val_ne_of_ne hij₀
        have hor : k.val = i₀.val ∨ k.val = j₀.val := by omega
        exact hor.imp Fin.ext Fin.ext
      rw [huniv, Finset.prod_pair hij₀]
      simp [t, hij₀.symm]
    refine ⟨t, hprod, ?_, ?_⟩
    · simp only [t, ↓reduceIte, hij₀.symm]
      norm_num
    · simp only [t, ↓reduceIte, hij₀.symm]
      norm_num

private lemma exists_diag_weights_ratio_ne {n : ℕ} {i₀ j₀ a b : Fin n}
    (hij₀ : i₀ ≠ j₀) (hab : a ≠ b) (hne : (a, b) ≠ (i₀, j₀)) :
    ∃ t : Fin n → ℂ, (∏ k : Fin n, t k = 1) ∧ (t a)⁻¹ * t b ≠ (t i₀)⁻¹ * t j₀ := by
  classical
  let t : Fin n → ℂ := fun k ↦ if k = a then 2 else if k = b then (2 : ℂ)⁻¹ else 1
  refine ⟨t, ?_, ?_⟩
  · rw [← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) t
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    have hrest : (∏ k ∈ (Finset.univ.erase a).erase b, t k) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      simp only [Finset.mem_erase] at hk
      simp [t, hk.1, hk.2.1]
    rw [hrest]
    have hta : t a = 2 := by simp [t]
    have htb : t b = (2 : ℂ)⁻¹ := by simp [t, hab.symm]
    rw [hta, htb]
    norm_num
  · have hta : t a = 2 := by simp [t]
    have htb : t b = (2 : ℂ)⁻¹ := by simp [t, hab.symm]
    rw [hta, htb]
    by_cases hi_a : i₀ = a
    · have hj_ne_b : j₀ ≠ b := fun hj_b ↦ hne (Prod.ext hi_a.symm hj_b.symm)
      have hj_ne_a : j₀ ≠ a := hi_a ▸ hij₀.symm
      have hti : t i₀ = 2 := by simp [t, hi_a]
      have htj : t j₀ = 1 := by simp [t, hj_ne_a, hj_ne_b]
      rw [hti, htj]
      norm_num
    · by_cases hi_b : i₀ = b
      · have hti : t i₀ = (2 : ℂ)⁻¹ := hi_b ▸ htb
        have hj_ne_b : j₀ ≠ b := hi_b ▸ hij₀.symm
        by_cases hj_a : j₀ = a
        · have htj : t j₀ = 2 := hj_a ▸ hta
          rw [hti, htj]
          norm_num
        · have htj : t j₀ = 1 := by simp [t, hj_a, hj_ne_b]
          rw [hti, htj]
          norm_num
      · have hti : t i₀ = 1 := by simp [t, hi_a, hi_b]
        by_cases hj_a : j₀ = a
        · have htj : t j₀ = 2 := hj_a ▸ hta
          rw [hti, htj]
          norm_num
        · by_cases hj_b : j₀ = b
          · have htj : t j₀ = (2 : ℂ)⁻¹ := hj_b ▸ htb
            rw [hti, htj]
            norm_num
          · have htj : t j₀ = 1 := by simp [t, hj_a, hj_b]
            rw [hti, htj]
            norm_num

private lemma single_mem_of_borelStable {n : ℕ}
    {U : Submodule ℂ (sl (Fin n) ℂ)}
    (hU : ∀ b ∈ upperBorelSL n, slConjSubspace U b ≤ U)
    {u : sl (Fin n) ℂ} (hu : u ∈ U) {i₀ j₀ : Fin n} (hij₀ : i₀ ≠ j₀)
    (huij : u.1 i₀ j₀ ≠ 0) :
    single i₀ j₀ hij₀ 1 ∈ U := by
  classical
  obtain ⟨t₀, ht₀1, ht₀ne, _⟩ := exists_diag_weights_ne_pm_one hij₀
  let u₀ : sl (Fin n) ℂ := slConjRep n (MulOpposite.op (diagSL t₀ ht₀1)) u - u
  have hu₀_mem : u₀ ∈ U :=
    U.sub_mem (hU _ (diagSL_mem_upperBorelSL t₀ ht₀1) (Submodule.mem_map_of_mem hu)) hu
  have hu₀_diag : ∀ k : Fin n, u₀.1 k k = 0 := by
    intro k
    have htk0 : t₀ k ≠ 0 := by
      intro h0
      have hp := Finset.prod_eq_zero (Finset.mem_univ k) h0
      rw [hp] at ht₀1
      exact zero_ne_one ht₀1
    change (slConjRep n (MulOpposite.op (diagSL t₀ ht₀1)) u).1 k k - u.1 k k = 0
    rw [conj_diagSL_apply, inv_mul_cancel₀ htk0, one_mul, sub_self]
  have hu₀_ij : u₀.1 i₀ j₀ ≠ 0 := by
    change (slConjRep n (MulOpposite.op (diagSL t₀ ht₀1)) u).1 i₀ j₀ - u.1 i₀ j₀ ≠ 0
    rw [conj_diagSL_apply]
    have hsub : (t₀ i₀)⁻¹ * t₀ j₀ - 1 ≠ 0 := sub_ne_zero.mpr ht₀ne
    have hfac : (t₀ i₀)⁻¹ * t₀ j₀ * u.1 i₀ j₀ - u.1 i₀ j₀ =
        ((t₀ i₀)⁻¹ * t₀ j₀ - 1) * u.1 i₀ j₀ := by ring
    rw [hfac]
    exact mul_ne_zero hsub huij
  let suppOff (w : sl (Fin n) ℂ) : Finset (Fin n × Fin n) :=
    (offDiagPairs n).filter fun p ↦ p ≠ (i₀, j₀) ∧ w.1 p.1 p.2 ≠ 0
  have hind : ∀ (m : ℕ) (w : sl (Fin n) ℂ),
      w ∈ U → (∀ k : Fin n, w.1 k k = 0) → w.1 i₀ j₀ ≠ 0 →
      (suppOff w).card ≤ m → single i₀ j₀ hij₀ 1 ∈ U := by
    intro m
    induction m with
    | zero =>
      intro w hw hdiag hwij hcard
      rw [Nat.le_zero, Finset.card_eq_zero] at hcard
      have heq : single i₀ j₀ hij₀ 1 = (w.1 i₀ j₀)⁻¹ • w := by
        apply Subtype.ext
        ext p q
        change (single i₀ j₀ hij₀ 1).1 p q = (w.1 i₀ j₀)⁻¹ * w.1 p q
        rw [val_single, Matrix.single_apply]
        by_cases hpq : p = q
        · subst hpq
          have hnot_eq : ¬ (i₀ = p ∧ j₀ = p) := fun ⟨h1, h2⟩ ↦ hij₀ (h1.trans h2.symm)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_eq, hdiag p, mul_zero]
        · by_cases htarget : i₀ = p ∧ j₀ = q
          · rcases htarget with ⟨rfl, rfl⟩
            simp [inv_mul_cancel₀ hwij]
          · have hnot : (p, q) ∉ suppOff w := by simp [hcard]
            have hpq_ne : (p, q) ≠ (i₀, j₀) := fun h ↦
              htarget ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
            have hw0 : w.1 p q = 0 := by
              by_contra hne0
              exact hnot (Finset.mem_filter.mpr ⟨mem_offDiagPairs_iff.mpr hpq, hpq_ne, hne0⟩)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h htarget, hw0, mul_zero]
      rw [heq]
      exact U.smul_mem _ hw
    | succ m ih =>
      intro w hw hdiag hwij hcard
      by_cases hemp : (suppOff w).Nonempty
      · obtain ⟨⟨a, b⟩, hab_mem⟩ := hemp
        simp only [suppOff, Finset.mem_filter, mem_offDiagPairs_iff] at hab_mem
        rcases hab_mem with ⟨hab, hne_ij, hwab⟩
        obtain ⟨t, ht1, hratio⟩ := exists_diag_weights_ratio_ne hij₀ hab hne_ij
        let c : ℂ := (t a)⁻¹ * t b
        let w' : sl (Fin n) ℂ := slConjRep n (MulOpposite.op (diagSL t ht1)) w - c • w
        have hw'_mem : w' ∈ U := U.sub_mem
          (hU _ (diagSL_mem_upperBorelSL t ht1) (Submodule.mem_map_of_mem hw))
          (U.smul_mem c hw)
        have hw'_diag : ∀ k : Fin n, w'.1 k k = 0 := by
          intro k
          change (slConjRep n (MulOpposite.op (diagSL t ht1)) w).1 k k - c * w.1 k k = 0
          rw [conj_diagSL_apply, hdiag k]
          ring
        have hw'_ij : w'.1 i₀ j₀ ≠ 0 := by
          change (slConjRep n (MulOpposite.op (diagSL t ht1)) w).1 i₀ j₀ - c * w.1 i₀ j₀ ≠ 0
          rw [conj_diagSL_apply]
          have hsub : (t i₀)⁻¹ * t j₀ - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hratio)
          have hfac : (t i₀)⁻¹ * t j₀ * w.1 i₀ j₀ - c * w.1 i₀ j₀ =
              ((t i₀)⁻¹ * t j₀ - c) * w.1 i₀ j₀ := by ring
          rw [hfac]
          exact mul_ne_zero hsub hwij
        have hsub_supp : suppOff w' ⊂ suppOff w := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro p hp
            simp only [suppOff, Finset.mem_filter, mem_offDiagPairs_iff] at hp ⊢
            refine ⟨hp.1, hp.2.1, fun hp0 ↦ hp.2.2 ?_⟩
            change (slConjRep n (MulOpposite.op (diagSL t ht1)) w).1 p.1 p.2 - c * w.1 p.1 p.2 = 0
            rw [conj_diagSL_apply, hp0]
            ring
          · intro heq
            have hab_in : (a, b) ∈ suppOff w' := by
              rw [heq]
              simp [suppOff, hab, hne_ij, hwab]
            simp only [suppOff, Finset.mem_filter] at hab_in
            apply hab_in.2.2
            change (slConjRep n (MulOpposite.op (diagSL t ht1)) w).1 a b - c * w.1 a b = 0
            rw [conj_diagSL_apply]
            dsimp [c]
            ring
        have hcard' : (suppOff w').card ≤ m :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hsub_supp) hcard)
        exact ih w' hw'_mem hw'_diag hw'_ij hcard'
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact ih w hw hdiag hwij (by simp [hemp])
  exact hind (suppOff u₀).card u₀ hu₀_mem hu₀_diag hu₀_ij le_rfl

private lemma sl_val_sum {n ι : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → sl n ℂ) : (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  change (sl n ℂ).incl (∑ i ∈ s, f i) = _
  simp only [map_sum, LieSubalgebra.coe_incl]

private lemma single_bracket_single_eq_left {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (_hbc : b ≠ c) (hac : a ≠ c) :
    (⟨(single a b hab 1).1 * Matrix.single b c 1 - Matrix.single b c 1 * (single a b hab 1).1, by
      rw [mem_sl_iff, trace_sub, Matrix.trace_mul_comm, sub_self]⟩ :
        sl (Fin n) ℂ) =
      single a c hac 1 := by
  apply Subtype.ext
  ext p q
  change ((single a b hab (1 : ℂ)).1 * Matrix.single b c (1 : ℂ) -
    Matrix.single b c (1 : ℂ) * (single a b hab (1 : ℂ)).1 : Matrix (Fin n) (Fin n) ℂ) p q =
    (single a c hac (1 : ℂ)).1 p q
  rw [val_single, val_single, Matrix.sub_apply, matrix_mul_single_apply, single_mul_matrix_apply]
  simp only [Matrix.single_apply]
  have h2 : (if p = b then (if a = c ∧ b = q then (1 : ℂ) else 0) else 0) = 0 := by
    split_ifs with hpb hac_bq
    · exact absurd hac_bq.1 hac
    · rfl
    · rfl
  rw [h2, sub_zero]
  by_cases hqc : q = c
  · subst hqc
    simp
  · simp [hqc, Ne.symm hqc]

private lemma single_bracket_single_eq_right {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (_hca : c ≠ a) (hcb : c ≠ b) :
    (⟨(single a b hab 1).1 * Matrix.single c a 1 - Matrix.single c a 1 * (single a b hab 1).1, by
      rw [mem_sl_iff, trace_sub, Matrix.trace_mul_comm, sub_self]⟩ :
        sl (Fin n) ℂ) =
      -(single c b hcb 1) := by
  apply Subtype.ext
  ext p q
  change ((single a b hab (1 : ℂ)).1 * Matrix.single c a (1 : ℂ) -
    Matrix.single c a (1 : ℂ) * (single a b hab (1 : ℂ)).1 : Matrix (Fin n) (Fin n) ℂ) p q =
    -((single c b hcb (1 : ℂ)).1 p q)
  rw [val_single, val_single, Matrix.sub_apply, matrix_mul_single_apply, single_mul_matrix_apply]
  simp only [Matrix.single_apply]
  have h1 : (if q = a then (if a = p ∧ b = c then (1 : ℂ) else 0) else 0) = 0 := by
    split_ifs with hqa hap_bc
    · exact absurd hap_bc.2.symm hcb
    · rfl
    · rfl
  rw [h1, zero_sub]
  by_cases hpc : p = c
  · subst hpc
    simp
  · simp [hpc, Ne.symm hpc]

private lemma single_bracket_single_eq_diag {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (⟨(single a b hab 1).1 * Matrix.single b a 1 - Matrix.single b a 1 * (single a b hab 1).1, by
      rw [mem_sl_iff, trace_sub, Matrix.trace_mul_comm, sub_self]⟩ :
        sl (Fin n) ℂ) =
      singleSubSingle a b 1 := by
  apply Subtype.ext
  ext p q
  change ((single a b hab (1 : ℂ)).1 * Matrix.single b a (1 : ℂ) -
    Matrix.single b a (1 : ℂ) * (single a b hab (1 : ℂ)).1 : Matrix (Fin n) (Fin n) ℂ) p q =
    (singleSubSingle a b (1 : ℂ)).1 p q
  rw [val_single, val_singleSubSingle, Matrix.sub_apply,
    matrix_mul_single_apply, single_mul_matrix_apply]
  simp only [Matrix.sub_apply, Matrix.single_apply]
  by_cases hqa : q = a
  · subst hqa
    by_cases hpb : p = b
    · subst hpb
      simp [hab, hab.symm]
    · simp [hpb, Ne.symm hpb]
  · by_cases hpb : p = b
    · subst hpb
      simp [hqa, Ne.symm hqa, hab]
    · simp [hqa, hpb, Ne.symm hqa, Ne.symm hpb]

private lemma upperRightBlock_eq_span_units {n : ℕ} {i₀ j₀ : Fin n} (X : sl (Fin n) ℂ)
    (hX : X ∈ upperRightBlock i₀ j₀) :
    X = (∑ k : Fin n, ∑ l : Fin n,
          if h : k ≠ l ∧ k ≤ i₀ ∧ j₀ ≤ l then single k l h.1 (X.1 k l) else 0) +
        (∑ a : Fin n, if j₀ ≤ a ∧ a ≤ i₀ then singleSubSingle a j₀ (X.1 a a) else 0) := by
  apply Subtype.ext
  ext p q
  change X.1 p q = (∑ k : Fin n, ∑ l : Fin n,
      if h : k ≠ l ∧ k ≤ i₀ ∧ j₀ ≤ l then single k l h.1 (X.1 k l) else 0).1 p q +
    (∑ a : Fin n, if j₀ ≤ a ∧ a ≤ i₀ then singleSubSingle a j₀ (X.1 a a) else 0).1 p q
  by_cases hpq : p = q
  · subst hpq
    have hoff0 :
        ((∑ k : Fin n, ∑ l : Fin n,
            if h : k ≠ l ∧ k ≤ i₀ ∧ j₀ ≤ l then single k l h.1 (X.1 k l) else 0).1 p p) = 0 := by
      rw [sl_val_sum]
      simp_rw [sl_val_sum]
      simp only [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs with h
      · rw [val_single, Matrix.single_apply, ite_eq_right_iff]
        rintro ⟨rfl, rfl⟩
        exact absurd rfl h.1
      · rfl
    rw [hoff0, zero_add]
    by_cases hp_in : j₀ ≤ p ∧ p ≤ i₀
    · rw [sl_val_sum]
      simp only [Matrix.sum_apply]
      rcases eq_or_ne p j₀ with rfl | hpj
      · have hdiag0 :
            (∑ a : Fin n,
              (if p ≤ a ∧ a ≤ i₀ then singleSubSingle a p (X.1 a a) else 0).1 p p) =
              - ∑ a ∈ Finset.univ.erase p, X.1 a a := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
          simp only [hp_in, and_self, ↓reduceIte, val_singleSubSingle, Matrix.sub_apply,
            Matrix.single_apply, sub_self, zero_add, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hap : a ≠ p := (Finset.mem_erase.mp ha).1
          split_ifs with ha_in
          · simp [hap]
          · have hXa0 : X.1 a a = 0 := hX a a fun ⟨h1, h2⟩ ↦ ha_in ⟨h2, h1⟩
            simp [hXa0]
        rw [hdiag0]
        have htr : ∑ a : Fin n, X.1 a a = 0 := mem_sl_iff.mp X.2
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)] at htr
        exact eq_neg_of_add_eq_zero_left htr
      · rw [Finset.sum_eq_single p]
        · simp [hp_in, val_singleSubSingle, hpj.symm]
        · intro a _ hap
          split_ifs
          · simp [val_singleSubSingle, hap, hpj.symm]
          · rfl
        · intro hp
          exact absurd (Finset.mem_univ p) hp
    · have hXp0 : X.1 p p = 0 := hX p p fun ⟨h1, h2⟩ ↦ hp_in ⟨h2, h1⟩
      rw [hXp0]
      symm
      rw [sl_val_sum]
      simp only [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      split_ifs with ha_in
      · have hap : a ≠ p := fun h ↦ hp_in (h ▸ ha_in)
        have hjp : j₀ ≠ p := fun h ↦ hp_in ⟨h.le, h ▸ ha_in.1.trans ha_in.2⟩
        simp [val_singleSubSingle, hap, hjp]
      · rfl
  · have hdiag0 :
        ((∑ a : Fin n,
          if j₀ ≤ a ∧ a ≤ i₀ then singleSubSingle a j₀ (X.1 a a) else 0).1 p q) = 0 := by
      rw [sl_val_sum]
      simp only [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      split_ifs
      · rw [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
        have h1 : ¬ (a = p ∧ a = q) := fun ⟨h1, h2⟩ ↦ hpq (h1.symm.trans h2)
        have h2 : ¬ (j₀ = p ∧ j₀ = q) := fun ⟨h1, h2⟩ ↦ hpq (h1.symm.trans h2)
        simp [h1, h2]
      · rfl
    rw [hdiag0, add_zero]
    by_cases hpq_in : p ≤ i₀ ∧ j₀ ≤ q
    · rw [sl_val_sum]
      simp_rw [sl_val_sum]
      simp only [Matrix.sum_apply]
      rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
      · simp [hpq, hpq_in, val_single]
      · intro l _ hlq
        split_ifs
        · simp [val_single, hlq]
        · rfl
      · intro hq
        exact absurd (Finset.mem_univ q) hq
      · intro k _ hkp
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        split_ifs
        · simp [val_single, hkp]
        · rfl
      · intro hp
        exact absurd (Finset.mem_univ p) hp
    · have hXpq0 : X.1 p q = 0 := hX p q hpq_in
      rw [hXpq0]
      symm
      rw [sl_val_sum]
      simp_rw [sl_val_sum]
      simp only [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs with h
      · simp only [val_single, Matrix.single_apply, ite_eq_right_iff]
        rintro ⟨rfl, rfl⟩
        exact absurd ⟨h.2.1, h.2.2⟩ hpq_in
      · rfl

/-- **Section 2.3 (`[JezernikSpenko, Section 2.2.2]`)**: Every subspace of `sl_n(ℂ)` stable under
the standard upper-triangular Borel subgroup `upperBorelSL n` is upper right block closed. -/
theorem isUpperRightBlockClosed_of_borelStable {n : ℕ}
    {U : Submodule ℂ (sl (Fin n) ℂ)}
    (hU : ∀ b ∈ upperBorelSL n, slConjSubspace U b ≤ U) :
    IsUpperRightBlockClosed U := by
  intro u hu i₀ j₀ hij₀ huij
  have hEij₀ : single i₀ j₀ hij₀ 1 ∈ U := single_mem_of_borelStable hU hu hij₀ huij
  have hcol_j₀ : ∀ k : Fin n, (hk : k ≤ i₀) → (hkj : k ≠ j₀) → single k j₀ hkj 1 ∈ U := by
    intro k hk hkj
    rcases lt_or_eq_of_le hk with hlt | rfl
    · have hbr := bracket_upper_single_mem_of_borelStable hU hEij₀ k i₀ hlt
      rw [single_bracket_single_eq_right hij₀ hlt.ne hkj] at hbr
      simpa using U.neg_mem hbr
    · exact hEij₀
  have hrow_k : ∀ k l : Fin n, (hk : k ≤ i₀) → (hl : j₀ ≤ l) → (hkl : k ≠ l) →
      single k l hkl 1 ∈ U := by
    intro k l hk hl hkl
    rcases lt_or_eq_of_le hl with hlt | rfl
    · rcases ne_or_eq k j₀ with hkj | hkeq
      · have hbr := bracket_upper_single_mem_of_borelStable hU (hcol_j₀ k hk hkj) j₀ l hlt
        rw [single_bracket_single_eq_left hkj hlt.ne hkl] at hbr
        exact hbr
      · subst hkeq
        have hji : k < i₀ := lt_of_le_of_ne hk hij₀.symm
        rcases eq_or_ne l i₀ with rfl | hli₀
        · have hdiag_br := bracket_upper_single_mem_of_borelStable hU hEij₀ k l hji
          rw [single_bracket_single_eq_diag hij₀] at hdiag_br
          have hupper_br := bracket_upper_single_mem_of_borelStable hU hdiag_br k l hji
          have hneg2 : (⟨(singleSubSingle l k 1).1 * Matrix.single k l 1 -
              Matrix.single k l 1 * (singleSubSingle l k 1).1, by
              rw [mem_sl_iff, trace_sub, Matrix.trace_mul_comm,
                sub_self]⟩ : sl (Fin n) ℂ) =
              (-2 : ℂ) • single k l hij₀.symm 1 := by
            apply Subtype.ext
            ext p q
            change ((singleSubSingle l k (1 : ℂ)).1 * Matrix.single k l (1 : ℂ) -
              Matrix.single k l (1 : ℂ) * (singleSubSingle l k (1 : ℂ)).1 :
                Matrix (Fin n) (Fin n) ℂ) p q =
              (-2 : ℂ) * (single k l hij₀.symm (1 : ℂ)).1 p q
            simp only [val_singleSubSingle, val_single, Matrix.sub_apply, matrix_mul_single_apply,
              single_mul_matrix_apply, Matrix.single_apply]
            by_cases hqi : q = l
            · subst hqi
              by_cases hpk : p = k
              · subst hpk
                simp [hij₀, hij₀.symm]
                norm_num
              · simp [hpk, Ne.symm hpk, hij₀]
            · by_cases hpk : p = k
              · subst hpk
                simp [hqi, Ne.symm hqi, hij₀.symm]
              · simp [hqi, hpk, Ne.symm hqi, Ne.symm hpk]
          rw [hneg2] at hupper_br
          simpa using U.smul_mem (-2 : ℂ)⁻¹ hupper_br
        · have hEil : single i₀ l hli₀.symm 1 ∈ U := by
            have hbr := bracket_upper_single_mem_of_borelStable hU hEij₀ k l hlt
            rw [single_bracket_single_eq_left hij₀ hlt.ne hli₀.symm] at hbr
            exact hbr
          have hbr2 := bracket_upper_single_mem_of_borelStable hU hEil k i₀ hji
          rw [single_bracket_single_eq_right hli₀.symm hji.ne hkl] at hbr2
          simpa using U.neg_mem hbr2
    · exact hcol_j₀ k hk hkl
  have hdiag_a : ∀ a : Fin n, j₀ ≤ a → a ≤ i₀ → singleSubSingle a j₀ 1 ∈ U := by
    intro a ha1 ha2
    rcases eq_or_lt_of_le ha1 with rfl | hja
    · have h0 : singleSubSingle j₀ j₀ (1 : ℂ) = 0 := Subtype.ext <| by simp [val_singleSubSingle]
      rw [h0]
      exact U.zero_mem
    · have hEaj := hrow_k a j₀ ha2 le_rfl hja.ne'
      have hbr := bracket_upper_single_mem_of_borelStable hU hEaj j₀ a hja
      rw [single_bracket_single_eq_diag hja.ne'] at hbr
      exact hbr
  intro X hX
  rw [upperRightBlock_eq_span_units X hX]
  refine U.add_mem (U.sum_mem fun k _ ↦ U.sum_mem fun l _ ↦ ?_) (U.sum_mem fun a _ ↦ ?_)
  · split_ifs with h
    · have hsmul : single k l h.1 (X.1 k l) = X.1 k l • single k l h.1 1 :=
        Subtype.ext <| by
          ext p q
          change (single k l h.1 (X.1 k l)).1 p q = X.1 k l * (single k l h.1 1).1 p q
          simp [val_single, Matrix.single_apply]
      rw [hsmul]
      exact U.smul_mem _ (hrow_k k l h.2.1 h.2.2 h.1)
    · exact U.zero_mem
  · split_ifs with h
    · have hsmul : singleSubSingle a j₀ (X.1 a a) = X.1 a a • singleSubSingle a j₀ 1 := by
        apply Subtype.ext
        ext p q
        change (singleSubSingle a j₀ (X.1 a a)).1 p q =
          X.1 a a * (singleSubSingle a j₀ 1).1 p q
        simp [val_singleSubSingle, Matrix.single_apply, mul_sub]
      rw [hsmul]
      exact U.smul_mem _ (hdiag_a a h.1 h.2)
    · exact U.zero_mem

end BorelStableToUpperRightBlock

section OffDiagSupportAndPerm

/-- The set `S = {(i, j) ∈ Ω : E_{ij} ∈ U}` of off-diagonal positions whose matrix units
belong to `U ≤ sl_n(ℂ)`. -/
noncomputable def offDiagSupport {n : ℕ} (U : Submodule ℂ (sl (Fin n) ℂ)) :
    Finset (Fin n × Fin n) := by
  classical
  exact (offDiagPairs n).filter fun p ↦
    if h : p.1 ≠ p.2 then single p.1 p.2 h 1 ∈ U else False

theorem mem_offDiagSupport_iff {n : ℕ} {U : Submodule ℂ (sl (Fin n) ℂ)} {p : Fin n × Fin n} :
    p ∈ offDiagSupport U ↔ ∃ h : p.1 ≠ p.2, single p.1 p.2 h 1 ∈ U := by
  classical
  simp only [offDiagSupport, Finset.mem_filter, mem_offDiagPairs_iff]
  constructor
  · rintro ⟨hp, hif⟩
    exact ⟨hp, by simpa [hp] using hif⟩
  · rintro ⟨hp, hmem⟩
    exact ⟨hp, by simpa [hp] using hmem⟩

theorem offDiagSupport_subset_offDiagPairs {n : ℕ} (U : Submodule ℂ (sl (Fin n) ℂ)) :
    offDiagSupport U ⊆ offDiagPairs n := by
  classical
  exact Finset.filter_subset _ _

/-- The subspace `⟨E_{ij} : (i, j) ∈ S⟩_ℂ ≤ sl_n(ℂ)` spanned by off-diagonal matrix units in `S`. -/
noncomputable def offDiagUnitSpan {n : ℕ} (S : Finset (Fin n × Fin n)) :
    Submodule ℂ (sl (Fin n) ℂ) :=
  Submodule.span ℂ
    { X : sl (Fin n) ℂ | ∃ p ∈ S, ∃ h : p.1 ≠ p.2, X = single p.1 p.2 h 1 }

theorem offDiagUnitSpan_mono {n : ℕ} {S₁ S₂ : Finset (Fin n × Fin n)} (hS : S₁ ⊆ S₂) :
    offDiagUnitSpan S₁ ≤ offDiagUnitSpan S₂ := by
  refine Submodule.span_mono ?_
  rintro _ ⟨p, hp, h, rfl⟩
  exact ⟨p, hS hp, h, rfl⟩

theorem offDiagUnitSpan_biUnion {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Finset (Fin n × Fin n)) :
    offDiagUnitSpan (s.biUnion f) = ⨆ i ∈ s, offDiagUnitSpan (f i) := by
  apply le_antisymm
  · rw [offDiagUnitSpan, Submodule.span_le]
    rintro _ ⟨p, hp, h, rfl⟩
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
    have hmem : single p.1 p.2 h 1 ∈ offDiagUnitSpan (f i) :=
      Submodule.subset_span ⟨p, hpi, h, rfl⟩
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi hmem)
  · refine iSup₂_le fun i hi ↦ offDiagUnitSpan_mono ?_
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨i, hi, hp⟩

theorem offDiagUnitSpan_le_of_subset_offDiagSupport {n : ℕ} (U : Submodule ℂ (sl (Fin n) ℂ)) :
    offDiagUnitSpan (offDiagSupport U) ≤ U := by
  rw [offDiagUnitSpan, Submodule.span_le]
  rintro _ ⟨p, hp, h, rfl⟩
  exact (mem_offDiagSupport_iff.mp hp).2

/-- Every matrix in `offDiagUnitSpan S` has vanishing diagonal entries, so `offDiagUnitSpan S`
is disjoint from the diagonal Cartan subalgebra `D`. -/
theorem disjoint_offDiagUnitSpan_diagonalCartan {n : ℕ} (S : Finset (Fin n × Fin n)) :
    Disjoint (offDiagUnitSpan S) (diagonalCartan (Fin n) ℂ).toSubmodule := by
  rw [Submodule.disjoint_def]
  intro X hXoff hXdiag
  have hdiag0 : ∀ k : Fin n, X.1 k k = 0 := by
    intro k
    have hle : offDiagUnitSpan S ≤ LinearMap.ker (entryDual k k) := by
      rw [offDiagUnitSpan, Submodule.span_le]
      rintro _ ⟨p, _, hp_ne, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, entryDual_single, ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (h1.trans h2.symm) hp_ne
    exact hle hXoff
  apply Subtype.ext
  ext i j
  by_cases hij : i = j
  · subst hij
    exact hdiag0 i
  · exact mem_diagonalCartan_iff_apply.mp hXdiag i j hij

/-- For any subset `S ⊆ offDiagPairs n`, the off-diagonal matrix units `{E_{ij} : (i, j) ∈ S}`
are linearly independent, so `dim (offDiagUnitSpan S) = S.card`. -/
theorem finrank_offDiagUnitSpan_eq_card {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : S ⊆ offDiagPairs n) :
    Module.finrank ℂ (offDiagUnitSpan S) = S.card := by
  let gen : S → sl (Fin n) ℂ := fun p ↦
    single p.1.1 p.1.2 (mem_offDiagPairs_iff.mp (hS p.2)) 1
  have hli : LinearIndependent ℂ gen := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hev : entryDual p.1.1 p.1.2 (∑ q : S, c q • gen q) = 0 := by
      rw [hc, map_zero]
    rw [map_sum] at hev
    rw [Finset.sum_eq_single p] at hev
    · simp only [map_smul, gen, entryDual_single, and_self, ↓reduceIte, smul_eq_mul,
        mul_one] at hev
      exact hev
    · intro q _ hqp
      simp only [map_smul, gen, entryDual_single, smul_eq_mul]
      have hnot : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨h1, h2⟩ ↦
        hqp (Subtype.ext (Prod.ext h1 h2))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  have hspan : offDiagUnitSpan S = Submodule.span ℂ (Set.range gen) := by
    apply le_antisymm
    · rw [offDiagUnitSpan, Submodule.span_le]
      rintro _ ⟨p, hp, _, rfl⟩
      exact Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨⟨p, hp⟩, rfl⟩
      exact Submodule.subset_span ⟨p, hp, mem_offDiagPairs_iff.mp (hS hp), rfl⟩
  rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]

/-- If `U ≤ sl_n(ℂ)` is upper right block closed, then `U = ⟨E_{ij} : (i, j) ∈ S⟩_ℂ ⊔ (U ⊓ D)`
where `D = diagonalCartan (Fin n) ℂ`. -/
theorem eq_sup_offDiagUnitSpan_inter_diagonalCartan_of_isUpperRightBlockClosed {n : ℕ}
    {U : Submodule ℂ (sl (Fin n) ℂ)} (hU : IsUpperRightBlockClosed U) :
    U = offDiagUnitSpan (offDiagSupport U) ⊔ (U ⊓ (diagonalCartan (Fin n) ℂ).toSubmodule) := by
  apply le_antisymm
  · intro u hu
    have hdecomp : u = offDiagPart u + diagPart u := by
      rw [add_comm]
      exact (diagPart_add_offDiagPart u).symm
    rw [hdecomp]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [offDiagPart_eq_sum_single]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
      split_ifs with hij
      · by_cases huij : u.1 i j = 0
        · simp [huij, LieAlgebra.SpecialLinear.single]
        · have hblock : upperRightBlock i j ≤ U := hU u hu i j hij huij
          have hEij : single i j hij 1 ∈ U :=
            hblock (single_mem_upperRightBlock hij le_rfl le_rfl 1)
          have hmemS : (i, j) ∈ offDiagSupport U := mem_offDiagSupport_iff.mpr ⟨hij, hEij⟩
          have hunit : single i j hij 1 ∈ offDiagUnitSpan (offDiagSupport U) :=
            Submodule.subset_span ⟨(i, j), hmemS, hij, rfl⟩
          have hsmul : single i j hij (u.1 i j) = u.1 i j • single i j hij 1 :=
            Subtype.ext <| by
              ext p q
              change (single i j hij (u.1 i j)).1 p q = u.1 i j * (single i j hij 1).1 p q
              simp [val_single, Matrix.single_apply]
          rw [hsmul]
          exact Submodule.smul_mem _ _ hunit
      · exact Submodule.zero_mem _
    · refine ⟨?_, diagPart_mem_diagonalCartan u⟩
      have hoff_mem : offDiagPart u ∈ U := by
        rw [offDiagPart_eq_sum_single]
        refine U.sum_mem fun i _ ↦ U.sum_mem fun j _ ↦ ?_
        split_ifs with hij
        · by_cases huij : u.1 i j = 0
          · simp [huij, LieAlgebra.SpecialLinear.single]
          · have hEij : single i j hij 1 ∈ U :=
              (hU u hu i j hij huij) (single_mem_upperRightBlock hij le_rfl le_rfl 1)
            have hsmul : single i j hij (u.1 i j) = u.1 i j • single i j hij 1 :=
              Subtype.ext <| by
                ext p q
                change (single i j hij (u.1 i j)).1 p q = u.1 i j * (single i j hij 1).1 p q
                simp [val_single, Matrix.single_apply]
            rw [hsmul]
            exact U.smul_mem _ hEij
        · exact U.zero_mem
      have hsub : u - offDiagPart u = diagPart u := by
        have h1 : offDiagPart u + diagPart u = u := by
          rw [add_comm]
          exact diagPart_add_offDiagPart u
        exact sub_eq_of_eq_add (h1.symm.trans (add_comm _ _))
      rw [← hsub]
      exact U.sub_mem hu hoff_mem
  · exact sup_le (offDiagUnitSpan_le_of_subset_offDiagSupport U) inf_le_left

/-- Exact upper bound `dim U ≤ |offDiagSupport U| + (n - 1)` for upper-right-block-closed
subspaces `U ≤ sl_n(ℂ)`. -/
theorem finrank_le_card_offDiagSupport_add_of_isUpperRightBlockClosed {n : ℕ}
    {U : Submodule ℂ (sl (Fin n) ℂ)} (hU : IsUpperRightBlockClosed U) :
    Module.finrank ℂ U ≤ (offDiagSupport U).card + (n - 1) := by
  let D : Submodule ℂ (sl (Fin n) ℂ) := (diagonalCartan (Fin n) ℂ).toSubmodule
  let W : Submodule ℂ (sl (Fin n) ℂ) := U ⊓ D
  have heq : U = offDiagUnitSpan (offDiagSupport U) ⊔ W :=
    eq_sup_offDiagUnitSpan_inter_diagonalCartan_of_isUpperRightBlockClosed hU
  have hle_sup :
      Module.finrank ℂ U ≤
        Module.finrank ℂ (offDiagUnitSpan (offDiagSupport U)) + Module.finrank ℂ W := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (offDiagUnitSpan (offDiagSupport U)) W
    rw [← heq] at h
    omega
  have hle_off :
      Module.finrank ℂ (offDiagUnitSpan (offDiagSupport U)) = (offDiagSupport U).card :=
    finrank_offDiagUnitSpan_eq_card (offDiagSupport_subset_offDiagPairs U)
  have hle_diag : Module.finrank ℂ W ≤ n - 1 := by
    calc
      Module.finrank ℂ W
          ≤ Module.finrank ℂ D := Submodule.finrank_mono inf_le_right
      _ = Module.finrank ℂ (diagonalCartan (Fin n) ℂ) := rfl
      _ = Fintype.card (Fin n) - 1 := finrank_diagonalCartan
      _ = n - 1 := by rw [Fintype.card_fin]
  omega

/-- For an upper-right-block-closed subspace `U ≤ sl_n(ℂ)`, `dim U ≤ |S| + (n - 1)`, so
`dim U > ε n^2` implies `|S| > ε n^2 - (n - 1)`. -/
theorem card_offDiagSupport_gt_of_isUpperRightBlockClosed {n : ℕ} {ε : ℝ}
    {U : Submodule ℂ (sl (Fin n) ℂ)} (hU : IsUpperRightBlockClosed U)
    (hdim : ε * (n : ℝ) ^ 2 < (Module.finrank ℂ U : ℝ)) :
    ε * (n : ℝ) ^ 2 - ((n : ℝ) - 1) < ((offDiagSupport U).card : ℝ) := by
  have hnat := finrank_le_card_offDiagSupport_add_of_isUpperRightBlockClosed hU
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : Subsingleton (sl (Fin 0) ℂ) :=
      ⟨fun X Y ↦ Subtype.ext <| Matrix.ext fun i ↦ Fin.elim0 i⟩
    have hU0 : Module.finrank ℂ U = 0 := Module.finrank_zero_of_subsingleton
    rw [hU0] at hdim
    simp at hdim
  · have hcast : (Module.finrank ℂ U : ℝ) ≤ ((offDiagSupport U).card : ℝ) + ((n : ℝ) - 1) := by
      have h1 : (Module.finrank ℂ U : ℝ) ≤ ((offDiagSupport U).card + (n - 1) : ℕ) := by
        exact_mod_cast hnat
      rw [Nat.cast_add, Nat.cast_sub hn, Nat.cast_one] at h1
      exact h1
    linarith

private def permMatrixComplex {n : ℕ} (τ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ if j = τ i then 1 else 0

private lemma permMatrixComplex_mul_symm {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    permMatrixComplex τ * permMatrixComplex τ.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ i)]
  · by_cases hij : i = j
    · subst hij
      simp [permMatrixComplex]
    · simp [permMatrixComplex, hij, Ne.symm hij]
  · intro k _ hki
    simp [permMatrixComplex, hki]
  · intro hi
    exact absurd (Finset.mem_univ (τ i)) hi

/-- For every permutation `σ : Equiv.Perm (Fin n)`, there exists `g : SL (Fin n) ℂ` such that
conjugation `X ↦ g⁻¹ X g` maps `offDiagUnitSpan S` to `offDiagUnitSpan (permMapOffDiagPairs σ S)`
(specifically, `g` is a scalar-rescaled permutation matrix for `σ`). -/
theorem exists_sl_conj_offDiagUnitSpan_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n × Fin n)) :
    ∃ g : Matrix.SpecialLinearGroup (Fin n) ℂ,
      slConjSubspace (offDiagUnitSpan S) g = offDiagUnitSpan (permMapOffDiagPairs σ S) := by
  let M_perm : Matrix (Fin n) (Fin n) ℂ := permMatrixComplex σ
  have hM_det : M_perm.det ≠ 0 := by
    intro h0
    have hmul : (M_perm * permMatrixComplex σ.symm).det = 1 := by
      have hm : M_perm * permMatrixComplex σ.symm = 1 := permMatrixComplex_mul_symm σ
      rw [hm, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at hmul
    exact zero_ne_one hmul
  let g_gl : Matrix.GeneralLinearGroup (Fin n) ℂ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero M_perm hM_det
  obtain ⟨g, hg⟩ := exists_sl_conj_eq_gl_conj g_gl
  refine ⟨g, ?_⟩
  have hconj_single : ∀ {i j : Fin n} (hij : i ≠ j),
      slConjRep n (MulOpposite.op g) (single i j hij 1) =
        single (σ i) (σ j) (σ.injective.ne hij) 1 := by
    intro i j hij
    rw [hg (single i j hij 1)]
    apply Subtype.ext
    change ((g_gl⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (single i j hij 1).1 *
      (g_gl : Matrix (Fin n) (Fin n) ℂ)) = (single (σ i) (σ j) (σ.injective.ne hij) 1).1
    have hginv : (g_gl⁻¹ : Matrix (Fin n) (Fin n) ℂ) = permMatrixComplex σ.symm := by
      apply Matrix.inv_eq_right_inv
      have h1 : (g_gl : Matrix (Fin n) (Fin n) ℂ) = permMatrixComplex σ := rfl
      rw [h1]
      exact permMatrixComplex_mul_symm σ
    have hgcoe : (g_gl : Matrix (Fin n) (Fin n) ℂ) = permMatrixComplex σ := rfl
    rw [hginv, hgcoe, val_single, val_single]
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp only [permMatrixComplex, Matrix.single_apply, and_self, ↓reduceIte, mul_one]
        by_cases ha : i = σ.symm a
        · have hsa : a = σ i := (σ.eq_symm_apply.mp ha).symm
          subst hsa
          by_cases hb : b = σ j
          · simp [hb]
          · simp [hb, Ne.symm hb]
        · have hsa : σ i ≠ a := fun h ↦ ha (σ.eq_symm_apply.mpr h)
          simp [ha, hsa]
      · intro k _ hki
        simp [hki.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · intro k _ hkj
      have h0 : (permMatrixComplex σ.symm * Matrix.single i j (1 : ℂ)) a k = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        simp [hkj.symm]
      rw [h0, zero_mul]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  apply le_antisymm
  · rw [slConjSubspace_def, groupTranslate_def, offDiagUnitSpan, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨p, hp, h, rfl⟩, rfl⟩
    rw [hconj_single h]
    exact Submodule.subset_span ⟨(σ p.1, σ p.2),
      mem_permMapOffDiagPairs_iff_exists.mpr ⟨p, hp, rfl⟩, σ.injective.ne h, rfl⟩
  · rw [offDiagUnitSpan, Submodule.span_le]
    rintro _ ⟨q, hq, hq_ne, rfl⟩
    obtain ⟨p, hp, rfl⟩ := mem_permMapOffDiagPairs_iff_exists.mp hq
    have hp_ne : p.1 ≠ p.2 := fun h ↦ hq_ne (congrArg σ h)
    rw [← hconj_single hp_ne]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨p, hp, hp_ne, rfl⟩)

end OffDiagSupportAndPerm

end Papers.arxiv_2609_06023
