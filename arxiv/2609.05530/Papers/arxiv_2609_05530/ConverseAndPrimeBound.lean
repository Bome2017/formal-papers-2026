module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjit Singh Mehat, "Tensor constructions
   for Euler magic matrices and proper examples of orders 9, 27, 81 and 243", arXiv:2609.05530
   (v1), https://arxiv.org/abs/2609.05530. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05530.FourierCriterion

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Converse Criterion, Prime Bound (`p ≤ 3`), and Orthogonal Latin Squares

Formalization of Sections 3.3 (`thm:converse`) and 3.4 (`prop:whythree`, `cor:whythree`,
`rem:mols`) of S. S. Mehat, *Tensor constructions for Euler magic matrices and proper examples of
orders 9, 27, 81 and 243* (`arXiv:2609.05530v1`).

## Main declarations

- `Papers.«arxiv-2609.05530».semiMagicConst`, `Papers.«arxiv-2609.05530».semiMagicBasisArray`,
  `Papers.«arxiv-2609.05530».semiMagic_eq_sum_basis`: explicit basis expansion of the module of
  $p \times p$ semi-magic arrays.
- `Papers.«arxiv-2609.05530».satisfiesSupportCriterion_iff_universal`: universal
  linear-reindexing characterization over $\mathbb{F}_p$ (Theorem 3.5).
- `Papers.«arxiv-2609.05530».reindexL9`, `Papers.«arxiv-2609.05530».reindexL4`,
  `Papers.«arxiv-2609.05530».exists_gl2_satisfiesSupportCriterion_iff`,
  `Papers.«arxiv-2609.05530».exists_gl2_universal_reindexing_iff`: necessity of $p \le 3$ for
  two-factor linear reindexings (Proposition 3.7 and Corollary 3.8).
- `Papers.«arxiv-2609.05530».gl2_zmod3_satisfiesSupportCriterion_iff`,
  `Papers.«arxiv-2609.05530».reindexL9_coordinate_orth_latin`: entrywise nonvanishing
  characterization in $GL_2(\mathbb{F}_3)$ and orthogonal Latin square property (Remark 3.10).

## Source correspondence

- `thm:converse` (Section 3.3): `satisfiesSupportCriterion_iff_universal`.
- `prop:whythree` and `cor:whythree` (Section 3.4):
  `exists_gl2_satisfiesSupportCriterion_iff`, `exists_gl2_universal_reindexing_iff`.
- `rem:mols` (Section 3.4): `gl2_zmod3_satisfiesSupportCriterion_iff`,
  `reindexL9_coordinate_orth_latin`.
-/

@[expose] public section

namespace Papers.arxiv_2609_05530

open Matrix

private def piProdEquiv {ι : Type*} (α β : ι → Type*) :
    (∀ i, α i × β i) ≃ (∀ i, α i) × (∀ i, β i) where
  toFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem addChar_map_sum {A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) {ι : Type*} (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a s ha ih =>
    simp [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private theorem sum_stdAddChar_mul {p : ℕ} [NeZero p] (u : ZMod p) :
    (∑ x : ZMod p, ZMod.stdAddChar (u * x)) = if u = 0 then (p : ℂ) else 0 := by
  split_ifs with hu
  · subst hu
    simp [ZMod.card]
  · have hu1 : ZMod.stdAddChar u ≠ 1 := by
      intro h1
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff] at h1
      exact hu h1
    have hshift :
        ZMod.stdAddChar u * ∑ x : ZMod p, ZMod.stdAddChar (u * x) =
          ∑ x : ZMod p, ZMod.stdAddChar (u * x) := by
      rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft (1 : ZMod p))
        (fun x : ZMod p ↦ ZMod.stdAddChar (u * x))]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [mul_add, AddChar.map_add_eq_mul]
    have hzero : (ZMod.stdAddChar u - 1) * ∑ x : ZMod p, ZMod.stdAddChar (u * x) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hu1)

private theorem sum_stdAddChar_dotProduct {p k : ℕ} [NeZero p] (u : Fin k → ZMod p) :
    (∑ v : Fin k → ZMod p, ZMod.stdAddChar (∑ i : Fin k, u i * v i)) =
      if u = 0 then (p : ℂ) ^ k else 0 := by
  have hprod :
      (∑ v : Fin k → ZMod p, ZMod.stdAddChar (∑ i : Fin k, u i * v i)) =
        ∏ i : Fin k, ∑ x : ZMod p, ZMod.stdAddChar (u i * x) := by
    simp_rw [addChar_map_sum]
    exact (Fintype.prod_sum fun i x ↦ ZMod.stdAddChar (u i * x)).symm
  rw [hprod]
  simp_rw [sum_stdAddChar_mul]
  by_cases hu : u = 0
  · subst hu
    simp
  · have hex : ∃ i : Fin k, u i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have h0 : (∏ i : Fin k, if u i = 0 then (p : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)
    simp [hu, h0]

private theorem fourierCoeff2D_vanish_of_semiMagic {p : ℕ} [NeZero p]
    (a : ZMod p → ZMod p → ℂ) (γ : ℂ)
    (hrow : ∀ x : ZMod p, ∑ y : ZMod p, a x y = γ)
    (hcol : ∀ y : ZMod p, ∑ x : ZMod p, a x y = γ)
    {s t : ZMod p} (hst : (s = 0 ↔ t ≠ 0)) :
    fourierCoeff2D a s t = 0 := by
  rcases fourierCoeff2D_semiMagic_support a γ hrow hcol with ⟨_, hs0, ht0⟩
  by_cases hs : s = 0
  · subst hs
    exact ht0 t (hst.mp rfl)
  · have ht : t = 0 := by
      by_contra htn
      exact hs (hst.mpr htn)
    subst ht
    exact hs0 s hs

private theorem satisfiesSupportCriterion_iff_exists {p k : ℕ}
    (L : Matrix.GeneralLinearGroup (Fin k) (ZMod p)) :
    satisfiesSupportCriterion L ↔
      ∀ s : Fin k → ZMod p, s ≠ 0 → ∃ i : Fin k, ((L.valᵀ *ᵥ s) i = 0 ↔ s i ≠ 0) := by
  rw [satisfiesSupportCriterion_iff]
  refine forall_congr' fun s ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · intro hsupp
    by_contra hall
    push Not at hall
    apply hsupp
    ext i
    have hi := hall i
    simp only [mem_vecSupport_iff] at hi ⊢
    tauto
  · rintro ⟨i, hi⟩ heq
    have hmem := congrArg (fun S : Set (Fin k) ↦ i ∈ S) heq
    simp only [mem_vecSupport_iff] at hmem
    tauto

/-- Common line sum of a square array, read from row `0` when `n ≠ 0`. -/
def semiMagicConst {n : ℕ} [NeZero n] {R : Type*} [AddCommMonoid R]
    (a : Matrix (Fin n) (Fin n) R) : R :=
  ∑ y : Fin n, a 0 y

theorem IsSemiMagic.semiMagicConst_eq {n : ℕ} [NeZero n] {R : Type*} [AddCommMonoid R]
    {a : Matrix (Fin n) (Fin n) R} {γ : R} (ha : IsSemiMagic a γ) :
    semiMagicConst a = γ :=
  ha.1 0

/-- Basis element of the free module of `p × p` semi-magic arrays: `none` gives the identity
matrix `1` (line sum `1`), and `some (x₀, y₀)` (`x₀, y₀ < p - 1`) gives the rank-one
alternating square at `(x₀, y₀)` and `(p - 1, p - 1)` (line sum `0`). -/
def semiMagicBasisArray (p : ℕ) [NeZero p] {R : Type*} [Ring R]
    (idx : Option (Fin (p - 1) × Fin (p - 1))) : Matrix (Fin p) (Fin p) R :=
  match idx with
  | none => 1
  | some (x₀, y₀) =>
    Matrix.of fun x y ↦
      (if x = ⟨x₀.val, by omega⟩ ∧ y = ⟨y₀.val, by omega⟩ then 1 else 0) +
        (if x = ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩ ∧
          y = ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩ then 1 else 0) -
        (if x = ⟨x₀.val, by omega⟩ ∧
          y = ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩ then 1 else 0) -
        (if x = ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩ ∧
          y = ⟨y₀.val, by omega⟩ then 1 else 0)

theorem isSemiMagic_semiMagicBasisArray (p : ℕ) [NeZero p] (hp : 2 ≤ p)
    (idx : Option (Fin (p - 1) × Fin (p - 1))) :
    IsSemiMagic (semiMagicBasisArray p (R := ℤ) idx) (if idx.isNone then 1 else 0) := by
  rw [isSemiMagic_iff]
  rcases idx with _ | ⟨x₀, y₀⟩
  · refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩ <;> simp [semiMagicBasisArray, Matrix.one_apply]
  · have hxlast : x₀.val ≠ p - 1 := by omega
    have hylast : y₀.val ≠ p - 1 := by omega
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · simp only [semiMagicBasisArray, Matrix.of_apply, Option.isNone_some, Bool.false_eq_true,
        ↓reduceIte]
      by_cases hx1 : x = ⟨x₀.val, by omega⟩
      · subst hx1
        simp [hxlast]
      · by_cases hxl : x = ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩
        · subst hxl
          simp [Ne.symm hxlast]
        · simp [hx1, hxl]
    · simp only [semiMagicBasisArray, Matrix.of_apply, Option.isNone_some, Bool.false_eq_true,
        ↓reduceIte]
      by_cases hy1 : y = ⟨y₀.val, by omega⟩
      · subst hy1
        simp [hylast]
      · by_cases hyl : y = ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩
        · subst hyl
          simp [Ne.symm hylast]
        · simp [hy1, hyl]

private theorem sum_fin_sub_one_eq {p : ℕ} [NeZero p] {R : Type*} [AddCommGroup R]
    (f : Fin p → R) :
    (∑ i : Fin (p - 1), f ⟨i.val, by omega⟩) =
      (∑ i : Fin p, f i) - f ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩ := by
  have hp1 : (p - 1) + 1 = p := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne p))
  have hcast :
      (∑ i : Fin p, f i) = ∑ i : Fin ((p - 1) + 1), f ⟨i.val, by omega⟩ := by
    refine Fintype.sum_equiv (finCongr hp1).symm _ _ fun i ↦ ?_
    congr 1
  rw [hcast, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  abel

/-- Every semi-magic `p × p` array `a` with line sum `γ` over any ring `R` expands as a linear
combination of the integer basis arrays `semiMagicBasisArray p idx`. -/
theorem semiMagic_eq_sum_basis {p : ℕ} [NeZero p] (hp : 2 ≤ p) {R : Type*} [Ring R]
    (a : Matrix (Fin p) (Fin p) R) (γ : R) (ha : IsSemiMagic a γ) :
    a = γ • semiMagicBasisArray p none +
      ∑ u : Fin (p - 1) × Fin (p - 1),
        (a ⟨u.1.val, by omega⟩ ⟨u.2.val, by omega⟩ -
          γ * (if u.1 = u.2 then 1 else 0)) • semiMagicBasisArray p (some u) := by
  let last : Fin p := ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩
  have hlast_eq : (⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩ : Fin p) = last := rfl
  have hlast_ne : ∀ u : Fin (p - 1), (⟨u.val, by omega⟩ : Fin p) ≠ last := fun u ↦
    Fin.ne_of_val_ne (by dsimp [last]; omega)
  have hrow_sub : ∀ x : Fin p,
      (∑ j : Fin (p - 1), a x ⟨j.val, by omega⟩) = γ - a x last := fun x ↦ by
    rw [sum_fin_sub_one_eq (fun j ↦ a x j), ha.1 x]
  have hcol_sub : ∀ y : Fin p,
      (∑ i : Fin (p - 1), a ⟨i.val, by omega⟩ y) = γ - a last y := fun y ↦ by
    rw [sum_fin_sub_one_eq (fun i ↦ a i y), ha.2 y]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  by_cases hx : x = last
  · by_cases hy : y = last
    · subst hx hy
      have hnone : semiMagicBasisArray p (R := R) none last last = 1 := by
        simp [semiMagicBasisArray]
      have hsome : ∀ i j : Fin (p - 1),
          semiMagicBasisArray p (R := R) (some (i, j)) last last = 1 := fun i j ↦ by
        simp [semiMagicBasisArray, hlast_eq, (hlast_ne i).symm, (hlast_ne j).symm]
      simp_rw [hnone, hsome, mul_one, Finset.sum_sub_distrib]
      have hsum_a :
          (∑ i : Fin (p - 1), ∑ j : Fin (p - 1), a ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) =
            ((p - 1 : ℕ) : R) * γ - (γ - a last last) := by
        simp_rw [hrow_sub]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hcol_sub last]
      have hsum_d :
          (∑ i : Fin (p - 1), ∑ j : Fin (p - 1), γ * (if i = j then (1 : R) else 0)) =
            ((p - 1 : ℕ) : R) * γ := by
        simp
      rw [hsum_a, hsum_d]
      abel
    · subst hx
      have hnone : semiMagicBasisArray p (R := R) none last y = 0 := by
        simp [semiMagicBasisArray, Ne.symm hy]
      have hy0 : y.val < p - 1 := by
        have : y.val ≠ p - 1 := fun h ↦ hy (Fin.ext h)
        omega
      let y₀ : Fin (p - 1) := ⟨y.val, hy0⟩
      have hsome : ∀ i j : Fin (p - 1),
          semiMagicBasisArray p (R := R) (some (i, j)) last y = if j = y₀ then -1 else 0 :=
        fun i j ↦ by
          have hj : y = ⟨j.val, by omega⟩ ↔ j = y₀ := by
            simp [Fin.ext_iff, y₀, eq_comm]
          simp only [semiMagicBasisArray, Matrix.of_apply, hlast_eq, (hlast_ne i).symm, hy,
            and_false, false_and, ↓reduceIte, sub_zero, zero_add, hj]
          split_ifs at * <;> simp_all
      simp only [hnone, hsome, mul_zero, zero_add, mul_ite, mul_neg, mul_one, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
      have hy_eq : (⟨y₀.val, by omega⟩ : Fin p) = y := Fin.ext rfl
      simp_rw [hy_eq]
      rw [hcol_sub y]
      abel
  · by_cases hy : y = last
    · subst hy
      have hnone : semiMagicBasisArray p (R := R) none x last = 0 := by
        simp [semiMagicBasisArray, hx]
      have hx0 : x.val < p - 1 := by
        have : x.val ≠ p - 1 := fun h ↦ hx (Fin.ext h)
        omega
      let x₀ : Fin (p - 1) := ⟨x.val, hx0⟩
      have hsome : ∀ i j : Fin (p - 1),
          semiMagicBasisArray p (R := R) (some (i, j)) x last = if i = x₀ then -1 else 0 :=
        fun i j ↦ by
          have hi : x = ⟨i.val, by omega⟩ ↔ i = x₀ := by
            simp [Fin.ext_iff, x₀, eq_comm]
          simp only [semiMagicBasisArray, Matrix.of_apply, hlast_eq, (hlast_ne j).symm, hx,
            and_false, false_and, ↓reduceIte, sub_zero, zero_add, hi]
          split_ifs at * <;> simp_all
      simp only [hnone, hsome, mul_zero, zero_add]
      rw [Finset.sum_comm]
      have hsum_x :
          (∑ j : Fin (p - 1), ∑ i : Fin (p - 1),
            (a ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ - γ * (if i = j then 1 else 0)) *
              if i = x₀ then -1 else 0) =
          -(γ - a x last) + γ := by
        have hinner : ∀ j : Fin (p - 1),
            (∑ i : Fin (p - 1),
              (a ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ - γ * (if i = j then 1 else 0)) *
                if i = x₀ then -1 else 0) =
            -(a x ⟨j.val, by omega⟩ - γ * (if x₀ = j then 1 else 0)) := by
          intro j
          rw [Finset.sum_eq_single x₀]
          · have hx_eq : (⟨x₀.val, by omega⟩ : Fin p) = x := Fin.ext rfl
            rw [hx_eq]
            simp
          · intro i _ hine
            simp [hine]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [Finset.sum_congr rfl fun j _ ↦ hinner j]
        simp only [neg_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq Finset.univ x₀ (fun _ ↦ γ),
          ite_eq_left (Finset.mem_univ x₀), hrow_sub x]
        abel
      rw [hsum_x]
      abel
    · have hx0 : x.val < p - 1 := by
        have : x.val ≠ p - 1 := fun h ↦ hx (Fin.ext h)
        omega
      have hy0 : y.val < p - 1 := by
        have : y.val ≠ p - 1 := fun h ↦ hy (Fin.ext h)
        omega
      let x₀ : Fin (p - 1) := ⟨x.val, hx0⟩
      let y₀ : Fin (p - 1) := ⟨y.val, hy0⟩
      have hnone : semiMagicBasisArray p (R := R) none x y = if x = y then 1 else 0 := by
        simp [semiMagicBasisArray, Matrix.one_apply]
      have hsome : ∀ i j : Fin (p - 1),
          semiMagicBasisArray p (R := R) (some (i, j)) x y =
            if i = x₀ ∧ j = y₀ then 1 else 0 := fun i j ↦ by
        have hij : (x = ⟨i.val, by omega⟩ ∧ y = ⟨j.val, by omega⟩) ↔
            (i = x₀ ∧ j = y₀) := by
          simp [Fin.ext_iff, x₀, y₀, eq_comm]
        simp only [semiMagicBasisArray, Matrix.of_apply, hlast_eq, hx, hy, false_and, and_false,
          ↓reduceIte, sub_zero, add_zero, hij]
      simp_rw [hnone, hsome]
      have hsum_single :
          (∑ i : Fin (p - 1), ∑ j : Fin (p - 1),
            (a ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ - γ * (if i = j then 1 else 0)) *
              if i = x₀ ∧ j = y₀ then 1 else 0) =
          a x y - γ * (if x = y then 1 else 0) := by
        rw [Finset.sum_eq_single x₀]
        · rw [Finset.sum_eq_single y₀]
          · have hx_eq : (⟨x₀.val, by omega⟩ : Fin p) = x := Fin.ext rfl
            have hy_eq : (⟨y₀.val, by omega⟩ : Fin p) = y := Fin.ext rfl
            have hxy : (x₀ = y₀) ↔ (x = y) := by simp [Fin.ext_iff, x₀, y₀]
            simp [hx_eq, hy_eq, hxy]
          · intro j _ hjne
            simp [hjne]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · intro i _ hine
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [hine]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsum_single]
      abel

private noncomputable def complexCharArray (p : ℕ) [NeZero p] (s t : ZMod p) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun x y ↦ ZMod.stdAddChar (s * (zmodFinEquiv p).symm x + t * (zmodFinEquiv p).symm y)

private theorem isSemiMagic_complexCharArray {p : ℕ} [NeZero p] {s t : ZMod p}
    (hst : (s = 0 ∧ t = 0) ∨ (s ≠ 0 ∧ t ≠ 0)) :
    IsSemiMagic (complexCharArray p s t) (if s = 0 ∧ t = 0 then (p : ℂ) else 0) := by
  rw [isSemiMagic_iff]
  rcases hst with ⟨rfl, rfl⟩ | ⟨hs, ht⟩
  · refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩ <;> simp [complexCharArray]
  · refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · simp only [complexCharArray, Matrix.of_apply, hs, false_and, ↓reduceIte]
      rw [Equiv.sum_comp (zmodFinEquiv p).symm
        (fun y' : ZMod p ↦ ZMod.stdAddChar (s * (zmodFinEquiv p).symm x + t * y'))]
      simp_rw [AddChar.map_add_eq_mul]
      rw [← Finset.mul_sum, sum_stdAddChar_mul]
      simp [ht]
    · simp only [complexCharArray, Matrix.of_apply, hs, false_and, ↓reduceIte]
      rw [Equiv.sum_comp (zmodFinEquiv p).symm
        (fun x' : ZMod p ↦ ZMod.stdAddChar (s * x' + t * (zmodFinEquiv p).symm y))]
      simp_rw [AddChar.map_add_eq_mul]
      rw [← Finset.sum_mul, sum_stdAddChar_mul]
      simp [hs]

private theorem multilinear_vanish_of_basis {p : ℕ} [NeZero p] (hp : 2 ≤ p) :
    ∀ (k : ℕ) (Φ : (Fin k → Matrix (Fin p) (Fin p) ℂ) → ℂ)
      (_hlin : ∀ (i : Fin k) (a : Fin k → Matrix (Fin p) (Fin p) ℂ)
        (c₁ c₂ : ℂ) (M₁ M₂ : Matrix (Fin p) (Fin p) ℂ),
        Φ (Function.update a i (c₁ • M₁ + c₂ • M₂)) =
          c₁ * Φ (Function.update a i M₁) + c₂ * Φ (Function.update a i M₂))
      (_hbasis : ∀ idx : Fin k → Option (Fin (p - 1) × Fin (p - 1)),
        Φ (fun i ↦ semiMagicBasisArray p (idx i)) = 0)
      (a : Fin k → Matrix (Fin p) (Fin p) ℂ) (γ : Fin k → ℂ)
      (_ha : ∀ i : Fin k, IsSemiMagic (a i) (γ i)),
      Φ a = 0
  | 0, Φ, _, hbasis, a, _, _ => by
    have ha0 : a = fun _ : Fin 0 ↦ semiMagicBasisArray p none := by
      ext i
      exact Fin.elim0 i
    rw [ha0]
    exact hbasis (fun _ ↦ none)
  | k + 1, Φ, hlin, hbasis, a, γ, ha => by
    have hexp0 := semiMagic_eq_sum_basis hp (a 0) (γ 0) (ha 0)
    have hupd0 : Function.update a 0 (a 0) = a := Function.update_eq_self 0 a
    rw [← hupd0, hexp0]
    have hlin1 :
        Φ (Function.update a 0
            (γ 0 • semiMagicBasisArray p none +
              (1 : ℂ) • ∑ u : Fin (p - 1) × Fin (p - 1),
                ((a 0) ⟨u.1.val, by omega⟩ ⟨u.2.val, by omega⟩ -
                  γ 0 * (if u.1 = u.2 then 1 else 0)) • semiMagicBasisArray p (some u))) =
          γ 0 * Φ (Function.update a 0 (semiMagicBasisArray p none)) +
            1 * Φ (Function.update a 0
              (∑ u : Fin (p - 1) × Fin (p - 1),
                ((a 0) ⟨u.1.val, by omega⟩ ⟨u.2.val, by omega⟩ -
                  γ 0 * (if u.1 = u.2 then 1 else 0)) • semiMagicBasisArray p (some u))) :=
      hlin 0 a (γ 0) 1 _ _
    rw [one_smul] at hlin1
    rw [hlin1, one_mul]
    have hstep : ∀ idx₀ : Option (Fin (p - 1) × Fin (p - 1)),
        Φ (Function.update a 0 (semiMagicBasisArray p idx₀)) = 0 := by
      intro idx₀
      let Φ' : (Fin k → Matrix (Fin p) (Fin p) ℂ) → ℂ := fun b ↦
        Φ (Fin.cons (semiMagicBasisArray p idx₀) b)
      have hlin' : ∀ (j : Fin k) (b : Fin k → Matrix (Fin p) (Fin p) ℂ)
          (c₁ c₂ : ℂ) (M₁ M₂ : Matrix (Fin p) (Fin p) ℂ),
          Φ' (Function.update b j (c₁ • M₁ + c₂ • M₂)) =
            c₁ * Φ' (Function.update b j M₁) + c₂ * Φ' (Function.update b j M₂) := by
        intro j b c₁ c₂ M₁ M₂
        have hcons :
            Fin.cons (semiMagicBasisArray p idx₀) (Function.update b j (c₁ • M₁ + c₂ • M₂)) =
              Function.update
                (Fin.cons (α := fun _ ↦ Matrix (Fin p) (Fin p) ℂ)
                  (semiMagicBasisArray p idx₀) b)
                j.succ (c₁ • M₁ + c₂ • M₂) := by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp [Function.update_apply, (Fin.succ_ne_zero j).symm]
        have hcons1 :
            Fin.cons (semiMagicBasisArray p idx₀) (Function.update b j M₁) =
              Function.update
                (Fin.cons (α := fun _ ↦ Matrix (Fin p) (Fin p) ℂ)
                  (semiMagicBasisArray p idx₀) b)
                j.succ M₁ := by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp [Function.update_apply, (Fin.succ_ne_zero j).symm]
        have hcons2 :
            Fin.cons (semiMagicBasisArray p idx₀) (Function.update b j M₂) =
              Function.update
                (Fin.cons (α := fun _ ↦ Matrix (Fin p) (Fin p) ℂ)
                  (semiMagicBasisArray p idx₀) b)
                j.succ M₂ := by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp [Function.update_apply, (Fin.succ_ne_zero j).symm]
        simp only [Φ', hcons, hcons1, hcons2]
        exact hlin j.succ (Fin.cons (semiMagicBasisArray p idx₀) b) c₁ c₂ M₁ M₂
      have hbasis' : ∀ idx : Fin k → Option (Fin (p - 1) × Fin (p - 1)),
          Φ' (fun j ↦ semiMagicBasisArray p (idx j)) = 0 := by
        intro idx
        have hcons_b :
            Fin.cons (semiMagicBasisArray p (R := ℂ) idx₀)
              (fun j ↦ semiMagicBasisArray p (R := ℂ) (idx j)) =
              fun i ↦ semiMagicBasisArray p (R := ℂ)
                (Fin.cons (α := fun _ ↦ Option (Fin (p - 1) × Fin (p - 1))) idx₀ idx i) := by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp
        simp only [Φ', hcons_b]
        exact hbasis (Fin.cons (α := fun _ ↦ Option (Fin (p - 1) × Fin (p - 1))) idx₀ idx)
      have heq_cons :
          Function.update a 0 (semiMagicBasisArray p idx₀) =
            Fin.cons (semiMagicBasisArray p idx₀) (Fin.tail a) := by
        ext i r c
        refine Fin.cases ?_ ?_ i <;> simp [Fin.tail]
      rw [heq_cons]
      exact multilinear_vanish_of_basis hp k Φ' hlin' hbasis' (Fin.tail a) (Fin.tail γ)
        (fun j ↦ ha j.succ)
    have hsum_zero :
        ∀ (S : Finset (Fin (p - 1) × Fin (p - 1)))
          (c : Fin (p - 1) × Fin (p - 1) → ℂ),
          Φ (Function.update a 0 (∑ u ∈ S, c u • semiMagicBasisArray p (some u))) = 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro c
        simp only [Finset.sum_empty]
        have h0 : (0 : Matrix (Fin p) (Fin p) ℂ) =
            (0 : ℂ) • semiMagicBasisArray p none + (0 : ℂ) • semiMagicBasisArray p none := by
          simp
        rw [h0, hlin 0 a 0 0 _ _]
        simp
      | @insert u S hu ih =>
        intro c
        rw [Finset.sum_insert hu]
        have h1 :
            c u • semiMagicBasisArray p (R := ℂ) (some u) +
                ∑ v ∈ S, c v • semiMagicBasisArray p (R := ℂ) (some v) =
              c u • semiMagicBasisArray p (R := ℂ) (some u) +
                (1 : ℂ) • ∑ v ∈ S, c v • semiMagicBasisArray p (R := ℂ) (some v) := by
          rw [one_smul]
        rw [h1, hlin 0 a (c u) 1 _ _, one_mul, hstep (some u), ih c]
        ring
    rw [hstep none, hsum_zero]
    ring

private theorem semiMagicBasisArray_map_intCast {p : ℕ} [NeZero p]
    (idx : Option (Fin (p - 1) × Fin (p - 1))) :
    (semiMagicBasisArray p (R := ℤ) idx).map Int.cast =
      semiMagicBasisArray p (R := ℂ) idx := by
  ext x y
  rcases idx with _ | ⟨x₀, y₀⟩
  · simp [semiMagicBasisArray, Matrix.one_apply]
  · simp [semiMagicBasisArray]

private theorem multilinear_diag_eval {p k : ℕ} [NeZero p]
    (L : Matrix.GeneralLinearGroup (Fin k) (ZMod p))
    (i : Fin k) (M : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (c₁ c₂ : ℂ) (M₁ M₂ : Matrix (Fin p) (Fin p) ℂ) :
    ((∑ v : Fin k → ZMod p,
        ∏ j : Fin k, Function.update M i (c₁ • M₁ + c₂ • M₂) j
          (zmodFinEquiv p ((L.val *ᵥ v) j)) (zmodFinEquiv p (v j))) -
      ∏ j : Fin k, semiMagicConst (Function.update M i (c₁ • M₁ + c₂ • M₂) j)) =
    c₁ * ((∑ v : Fin k → ZMod p,
        ∏ j : Fin k, Function.update M i M₁ j
          (zmodFinEquiv p ((L.val *ᵥ v) j)) (zmodFinEquiv p (v j))) -
      ∏ j : Fin k, semiMagicConst (Function.update M i M₁ j)) +
    c₂ * ((∑ v : Fin k → ZMod p,
        ∏ j : Fin k, Function.update M i M₂ j
          (zmodFinEquiv p ((L.val *ᵥ v) j)) (zmodFinEquiv p (v j))) -
      ∏ j : Fin k, semiMagicConst (Function.update M i M₂ j)) := by
  have hterm1 :
      (∑ v : Fin k → ZMod p,
        ∏ j : Fin k, Function.update M i (c₁ • M₁ + c₂ • M₂) j
          (zmodFinEquiv p ((L.val *ᵥ v) j)) (zmodFinEquiv p (v j))) =
      c₁ * (∑ v : Fin k → ZMod p,
        ∏ j : Fin k, Function.update M i M₁ j
          (zmodFinEquiv p ((L.val *ᵥ v) j)) (zmodFinEquiv p (v j))) +
      c₂ * (∑ v : Fin k → ZMod p,
        ∏ j : Fin k, Function.update M i M₂ j
          (zmodFinEquiv p ((L.val *ᵥ v) j)) (zmodFinEquiv p (v j))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have herase : ∀ (N : Matrix (Fin p) (Fin p) ℂ),
        (∏ j ∈ Finset.univ.erase i, Function.update M i N j
          (zmodFinEquiv p ((L.val *ᵥ v) j)) (zmodFinEquiv p (v j))) =
        ∏ j ∈ Finset.univ.erase i, M j
          (zmodFinEquiv p ((L.val *ᵥ v) j)) (zmodFinEquiv p (v j)) := fun N ↦
      Finset.prod_congr rfl fun j hj ↦ by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [herase, herase, herase]
    simp only [Function.update_self, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hterm2 :
      (∏ j : Fin k, semiMagicConst (Function.update M i (c₁ • M₁ + c₂ • M₂) j)) =
      c₁ * (∏ j : Fin k, semiMagicConst (Function.update M i M₁ j)) +
      c₂ * (∏ j : Fin k, semiMagicConst (Function.update M i M₂ j)) := by
    simp only [semiMagicConst]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have herase : ∀ (N : Matrix (Fin p) (Fin p) ℂ),
        (∏ j ∈ Finset.univ.erase i, ∑ y : Fin p, Function.update M i N j 0 y) =
        ∏ j ∈ Finset.univ.erase i, ∑ y : Fin p, M j 0 y := fun N ↦
      Finset.prod_congr rfl fun j hj ↦ by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [herase, herase, herase]
    simp only [Function.update_self, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hterm1, hterm2]
  ring

private theorem multilinear_antiDiag_eval {p k : ℕ} [NeZero p]
    (L : Matrix.GeneralLinearGroup (Fin k) (ZMod p))
    (i : Fin k) (M : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (c₁ c₂ : ℂ) (M₁ M₂ : Matrix (Fin p) (Fin p) ℂ) :
    ((∑ v : Fin k → ZMod p,
        ∏ j : Fin k, Function.update M i (c₁ • M₁ + c₂ • M₂) j
          (zmodFinEquiv p ((L.val *ᵥ v) j)) (zmodFinEquiv p (-1 - v j))) -
      ∏ j : Fin k, semiMagicConst (Function.update M i (c₁ • M₁ + c₂ • M₂) j)) =
    c₁ * ((∑ v : Fin k → ZMod p,
        ∏ j : Fin k, Function.update M i M₁ j
          (zmodFinEquiv p ((L.val *ᵥ v) j)) (zmodFinEquiv p (-1 - v j))) -
      ∏ j : Fin k, semiMagicConst (Function.update M i M₁ j)) +
    c₂ * ((∑ v : Fin k → ZMod p,
        ∏ j : Fin k, Function.update M i M₂ j
          (zmodFinEquiv p ((L.val *ᵥ v) j)) (zmodFinEquiv p (-1 - v j))) -
      ∏ j : Fin k, semiMagicConst (Function.update M i M₂ j)) := by
  have hterm1 :
      (∑ v : Fin k → ZMod p,
        ∏ j : Fin k, Function.update M i (c₁ • M₁ + c₂ • M₂) j
          (zmodFinEquiv p ((L.val *ᵥ v) j)) (zmodFinEquiv p (-1 - v j))) =
      c₁ * (∑ v : Fin k → ZMod p,
        ∏ j : Fin k, Function.update M i M₁ j
          (zmodFinEquiv p ((L.val *ᵥ v) j)) (zmodFinEquiv p (-1 - v j))) +
      c₂ * (∑ v : Fin k → ZMod p,
        ∏ j : Fin k, Function.update M i M₂ j
          (zmodFinEquiv p ((L.val *ᵥ v) j)) (zmodFinEquiv p (-1 - v j))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have herase : ∀ (N : Matrix (Fin p) (Fin p) ℂ),
        (∏ j ∈ Finset.univ.erase i, Function.update M i N j
          (zmodFinEquiv p ((L.val *ᵥ v) j)) (zmodFinEquiv p (-1 - v j))) =
        ∏ j ∈ Finset.univ.erase i, M j
          (zmodFinEquiv p ((L.val *ᵥ v) j)) (zmodFinEquiv p (-1 - v j)) := fun N ↦
      Finset.prod_congr rfl fun j hj ↦ by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [herase, herase, herase]
    simp only [Function.update_self, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hterm2 :
      (∏ j : Fin k, semiMagicConst (Function.update M i (c₁ • M₁ + c₂ • M₂) j)) =
      c₁ * (∏ j : Fin k, semiMagicConst (Function.update M i M₁ j)) +
      c₂ * (∏ j : Fin k, semiMagicConst (Function.update M i M₂ j)) := by
    simp only [semiMagicConst]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have herase : ∀ (N : Matrix (Fin p) (Fin p) ℂ),
        (∏ j ∈ Finset.univ.erase i, ∑ y : Fin p, Function.update M i N j 0 y) =
        ∏ j ∈ Finset.univ.erase i, ∑ y : Fin p, M j 0 y := fun N ↦
      Finset.prod_congr rfl fun j hj ↦ by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [herase, herase, herase]
    simp only [Function.update_self, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hterm1, hterm2]
  ring

/-- **Theorem 3.5 (`thm:converse`, universal linear-reindexing criterion)**: For a prime `p`,
`k ≥ 0`, and `L ∈ GL_k(𝔽_p)`, condition `(\star)` is equivalent to the main-diagonal identity
holding universally for all `k`-tuples of semi-magic `p × p` integer arrays, to the
antidiagonal identity holding universally for all `k`-tuples of semi-magic `p × p` integer
arrays, and to both holding simultaneously. -/
theorem satisfiesSupportCriterion_iff_universal {p k : ℕ} [Fact p.Prime]
    (L : Matrix.GeneralLinearGroup (Fin k) (ZMod p)) :
    (satisfiesSupportCriterion L ↔
      ∀ (a : Fin k → Matrix (Fin p) (Fin p) ℤ),
        (∀ i : Fin k, IsSemiMagic (a i) (semiMagicConst (a i))) →
        (∑ v : Fin k → ZMod p,
          ∏ i : Fin k, a i (zmodFinEquiv p ((L.val *ᵥ v) i)) (zmodFinEquiv p (v i))) =
          ∏ i : Fin k, semiMagicConst (a i)) ∧
    (satisfiesSupportCriterion L ↔
      ∀ (a : Fin k → Matrix (Fin p) (Fin p) ℤ),
        (∀ i : Fin k, IsSemiMagic (a i) (semiMagicConst (a i))) →
        (∑ v : Fin k → ZMod p,
          ∏ i : Fin k, a i (zmodFinEquiv p ((L.val *ᵥ v) i)) (zmodFinEquiv p (-1 - v i))) =
          ∏ i : Fin k, semiMagicConst (a i)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hL a ha
    apply Int.cast_injective (α := ℂ)
    let aC : Fin k → ZMod p → ZMod p → ℂ := fun i x y ↦
      ((a i (zmodFinEquiv p x) (zmodFinEquiv p y) : ℤ) : ℂ)
    have ha_semi : ∀ i : Fin k,
        (∀ x : ZMod p, ∑ y : ZMod p, aC i x y = ((semiMagicConst (a i) : ℤ) : ℂ)) ∧
        (∀ y : ZMod p, ∑ x : ZMod p, aC i x y = ((semiMagicConst (a i) : ℤ) : ℂ)) := by
      intro i
      rcases isSemiMagic_iff _ _ |>.mp (ha i) with ⟨hr, hc⟩
      refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
      · simp only [aC]
        rw [← Equiv.sum_comp (zmodFinEquiv p).symm]
        have hx : (∑ y : Fin p, ((a i (zmodFinEquiv p x) y : ℤ) : ℂ)) =
            ((semiMagicConst (a i) : ℤ) : ℂ) := by
          exact_mod_cast hr (zmodFinEquiv p x)
        simpa only [Equiv.apply_symm_apply] using hx
      · simp only [aC]
        rw [← Equiv.sum_comp (zmodFinEquiv p).symm]
        have hy : (∑ x : Fin p, ((a i x (zmodFinEquiv p y) : ℤ) : ℂ)) =
            ((semiMagicConst (a i) : ℤ) : ℂ) := by
          exact_mod_cast hc (zmodFinEquiv p y)
        simpa only [Equiv.apply_symm_apply] using hy
    have h00 : ∀ i : Fin k, fourierCoeff2D (aC i) 0 0 =
        ((semiMagicConst (a i) : ℤ) : ℂ) / (p : ℂ) :=
      fun i ↦ (fourierCoeff2D_semiMagic_support (aC i) ((semiMagicConst (a i) : ℤ) : ℂ)
        (ha_semi i).1 (ha_semi i).2).1
    have hexp :
        (∑ v : Fin k → ZMod p, ∏ i : Fin k, aC i ((L.val *ᵥ v) i) (v i)) =
        ∑ s : Fin k → ZMod p, ∑ t : Fin k → ZMod p,
          (∏ i : Fin k, fourierCoeff2D (aC i) (s i) (t i)) *
            ∑ v : Fin k → ZMod p, ZMod.stdAddChar (∑ j : Fin k, ((L.valᵀ *ᵥ s) j + t j) * v j) := by
      have h1 :
          (∑ v : Fin k → ZMod p, ∏ i : Fin k, aC i ((L.val *ᵥ v) i) (v i)) =
          ∑ v : Fin k → ZMod p,
            ∏ i : Fin k, ∑ p_st : ZMod p × ZMod p,
              fourierCoeff2D (aC i) p_st.1 p_st.2 *
                ZMod.stdAddChar (p_st.1 * (L.val *ᵥ v) i + p_st.2 * v i) := by
        refine Finset.sum_congr rfl fun v _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Fintype.sum_prod_type]
        exact (fourierInversion2D (aC i) ((L.val *ᵥ v) i) (v i)).symm
      rw [h1]
      simp_rw [Fintype.prod_sum]
      rw [Finset.sum_comm]
      have hsplit :
          (∑ st : Fin k → ZMod p × ZMod p, ∑ v : Fin k → ZMod p,
            ∏ i : Fin k, fourierCoeff2D (aC i) (st i).1 (st i).2 *
              ZMod.stdAddChar ((st i).1 * (L.val *ᵥ v) i + (st i).2 * v i)) =
          ∑ s : Fin k → ZMod p, ∑ t : Fin k → ZMod p, ∑ v : Fin k → ZMod p,
            ∏ i : Fin k, fourierCoeff2D (aC i) (s i) (t i) *
              ZMod.stdAddChar (s i * (L.val *ᵥ v) i + t i * v i) := by
        rw [← Equiv.sum_comp (piProdEquiv (fun _ : Fin k ↦ ZMod p) (fun _ : Fin k ↦ ZMod p)).symm,
          Fintype.sum_prod_type]
        rfl
      rw [hsplit]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.prod_mul_distrib, ← addChar_map_sum]
      congr 2
      have hdot :
          (∑ i : Fin k, s i * (L.val *ᵥ v) i) = ∑ j : Fin k, (L.valᵀ *ᵥ s) j * v j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [Finset.sum_add_distrib, hdot, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [sum_stdAddChar_dotProduct] at hexp
    have hcollapse :
        (∑ s : Fin k → ZMod p, ∑ t : Fin k → ZMod p,
          (∏ i : Fin k, fourierCoeff2D (aC i) (s i) (t i)) *
            if (fun j : Fin k ↦ (L.valᵀ *ᵥ s) j + t j) = 0 then (p : ℂ) ^ k else 0) =
        ∑ s : Fin k → ZMod p,
          (∏ i : Fin k, fourierCoeff2D (aC i) (s i) (-(L.valᵀ *ᵥ s) i)) * (p : ℂ) ^ k := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single (-(L.valᵀ *ᵥ s))]
      · simp [Pi.zero_def]
      · intro t _ hne
        have hne' : (fun j : Fin k ↦ (L.valᵀ *ᵥ s) j + t j) ≠ 0 := fun h0 ↦
          hne (eq_neg_of_add_eq_zero_right h0)
        simp [hne']
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hcollapse] at hexp
    have hrhs :
        (∑ s : Fin k → ZMod p,
          (∏ i : Fin k, fourierCoeff2D (aC i) (s i) (-(L.valᵀ *ᵥ s) i)) * (p : ℂ) ^ k) =
        ∏ i : Fin k, ((semiMagicConst (a i) : ℤ) : ℂ) := by
      rw [Finset.sum_eq_single 0]
      · simp only [Matrix.mulVec_zero, Pi.zero_apply, neg_zero]
        rw [Finset.prod_congr rfl fun i _ ↦ h00 i, Finset.prod_div_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        field_simp [pow_ne_zero k hpC]
      · intro s _ hs0
        have hsupp : vecSupport (L.valᵀ *ᵥ s) ≠ vecSupport s := hL s hs0
        have hex_i : ∃ i : Fin k, (s i = 0 ↔ (-(L.valᵀ *ᵥ s) i) ≠ 0) := by
          by_contra hall
          push Not at hall
          apply hsupp
          ext i
          have hi := hall i
          simp only [mem_vecSupport_iff, neg_eq_zero, neg_ne_zero] at hi ⊢
          tauto
        rcases hex_i with ⟨i₀, hi₀⟩
        have hvan0 := fourierCoeff2D_vanish_of_semiMagic (aC i₀) ((semiMagicConst (a i₀) : ℤ) : ℂ)
          (ha_semi i₀).1 (ha_semi i₀).2 hi₀
        have hprod0 : (∏ i : Fin k, fourierCoeff2D (aC i) (s i) (-(L.valᵀ *ᵥ s) i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) hvan0
        rw [hprod0, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hrhs] at hexp
    dsimp only [aC] at hexp
    push_cast
    exact hexp
  · intro huniv σ hσ0 heq_supp
    let Φ : (Fin k → Matrix (Fin p) (Fin p) ℂ) → ℂ := fun M ↦
      (∑ v : Fin k → ZMod p,
        ∏ i : Fin k, M i (zmodFinEquiv p ((L.val *ᵥ v) i)) (zmodFinEquiv p (v i))) -
      ∏ i : Fin k, semiMagicConst (M i)
    have hbasis : ∀ idx : Fin k → Option (Fin (p - 1) × Fin (p - 1)),
        Φ (fun i ↦ semiMagicBasisArray p (idx i)) = 0 := by
      intro idx
      let b : Fin k → Matrix (Fin p) (Fin p) ℤ := fun i ↦ semiMagicBasisArray p (idx i)
      have hb_semi : ∀ i : Fin k, IsSemiMagic (b i) (semiMagicConst (b i)) := by
        intro i
        have h := isSemiMagic_semiMagicBasisArray p hp2 (idx i)
        rwa [← h.semiMagicConst_eq] at h
      have huniv_C :
          ((∑ v : Fin k → ZMod p,
              ∏ i : Fin k, b i (zmodFinEquiv p ((L.val *ᵥ v) i)) (zmodFinEquiv p (v i)) : ℤ) : ℂ) =
            ((∏ i : Fin k, semiMagicConst (b i) : ℤ) : ℂ) :=
        congrArg Int.cast (huniv b hb_semi)
      have hcast_eq : (fun i : Fin k ↦ semiMagicBasisArray p (R := ℂ) (idx i)) =
          fun i ↦ (b i).map Int.cast :=
        funext fun i ↦ (semiMagicBasisArray_map_intCast (idx i)).symm
      rw [hcast_eq]
      simpa [Φ, semiMagicConst, sub_eq_zero] using huniv_C
    let τ : Fin k → ZMod p := -(L.valᵀ *ᵥ σ)
    have hpair : ∀ i : Fin k, (σ i = 0 ∧ τ i = 0) ∨ (σ i ≠ 0 ∧ τ i ≠ 0) := by
      intro i
      have hi := congrArg (fun S : Set (Fin k) ↦ i ∈ S) heq_supp
      simp only [mem_vecSupport_iff] at hi
      by_cases hsi : σ i = 0
      · left
        refine ⟨hsi, ?_⟩
        have hLi : (L.valᵀ *ᵥ σ) i = 0 := by
          by_contra hne
          exact hi.mp hne hsi
        simp [τ, hLi]
      · right
        exact ⟨hsi, by simp [τ, hi.mpr hsi]⟩
    have hvan_char := multilinear_vanish_of_basis hp2 k Φ (multilinear_diag_eval L) hbasis
      (fun i ↦ complexCharArray p (σ i) (τ i))
      (fun i ↦ if σ i = 0 ∧ τ i = 0 then (p : ℂ) else 0)
      (fun i ↦ isSemiMagic_complexCharArray (hpair i))
    have hsum_char :
        (∑ v : Fin k → ZMod p,
          ∏ i : Fin k, complexCharArray p (σ i) (τ i)
            (zmodFinEquiv p ((L.val *ᵥ v) i)) (zmodFinEquiv p (v i))) = (p : ℂ) ^ k := by
      have hrew :
          (∑ v : Fin k → ZMod p,
            ∏ i : Fin k, complexCharArray p (σ i) (τ i)
              (zmodFinEquiv p ((L.val *ᵥ v) i)) (zmodFinEquiv p (v i))) =
          ∑ v : Fin k → ZMod p, ZMod.stdAddChar (∑ j : Fin k, ((L.valᵀ *ᵥ σ) j + τ j) * v j) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [complexCharArray, Matrix.of_apply, Equiv.symm_apply_apply]
        rw [← addChar_map_sum]
        congr 1
        have hdot :
            (∑ i : Fin k, σ i * (L.val *ᵥ v) i) = ∑ j : Fin k, (L.valᵀ *ᵥ σ) j * v j := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [Finset.sum_add_distrib, hdot, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hzero : (fun j : Fin k ↦ (L.valᵀ *ᵥ σ) j + τ j) = 0 := by
        ext j
        simp [τ]
      rw [hrew, sum_stdAddChar_dotProduct, hzero, ite_eq_left_iff]
      intro hne
      exact absurd rfl hne
    have hprod_const :
        (∏ i : Fin k, semiMagicConst (complexCharArray p (σ i) (τ i))) = 0 := by
      have hex : ∃ i : Fin k, σ i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hσ0 (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      have h0 : semiMagicConst (complexCharArray p (σ i₀) (τ i₀)) = 0 := by
        rw [(isSemiMagic_complexCharArray (hpair i₀)).semiMagicConst_eq]
        simp [hi₀]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) h0
    have hcontra : (p : ℂ) ^ k = 0 := by
      have hsub : (p : ℂ) ^ k - 0 = 0 := by
        simpa only [Φ, hsum_char, hprod_const] using hvan_char
      simpa using hsub
    exact pow_ne_zero k hpC hcontra
  · intro hL a ha
    apply Int.cast_injective (α := ℂ)
    let aC : Fin k → ZMod p → ZMod p → ℂ := fun i x y ↦
      ((a i (zmodFinEquiv p x) (zmodFinEquiv p y) : ℤ) : ℂ)
    have ha_semi : ∀ i : Fin k,
        (∀ x : ZMod p, ∑ y : ZMod p, aC i x y = ((semiMagicConst (a i) : ℤ) : ℂ)) ∧
        (∀ y : ZMod p, ∑ x : ZMod p, aC i x y = ((semiMagicConst (a i) : ℤ) : ℂ)) := by
      intro i
      rcases isSemiMagic_iff _ _ |>.mp (ha i) with ⟨hr, hc⟩
      refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
      · simp only [aC]
        rw [← Equiv.sum_comp (zmodFinEquiv p).symm]
        have hx :
            (∑ y : Fin p, ((a i (zmodFinEquiv p x) y : ℤ) : ℂ)) =
              ((semiMagicConst (a i) : ℤ) : ℂ) := by
          exact_mod_cast hr (zmodFinEquiv p x)
        simpa only [Equiv.apply_symm_apply] using hx
      · simp only [aC]
        rw [← Equiv.sum_comp (zmodFinEquiv p).symm]
        have hy :
            (∑ x : Fin p, ((a i x (zmodFinEquiv p y) : ℤ) : ℂ)) =
              ((semiMagicConst (a i) : ℤ) : ℂ) := by
          exact_mod_cast hc (zmodFinEquiv p y)
        simpa only [Equiv.apply_symm_apply] using hy
    have hexp :
        (∑ v : Fin k → ZMod p, ∏ i : Fin k, aC i ((L.val *ᵥ v) i) (-1 - v i)) =
        ∑ s : Fin k → ZMod p, ∑ t : Fin k → ZMod p,
          (∏ i : Fin k, fourierCoeff2D (aC i) (s i) (t i)) *
            ZMod.stdAddChar (-∑ i : Fin k, t i) *
            ∑ v : Fin k → ZMod p, ZMod.stdAddChar (∑ j : Fin k, ((L.valᵀ *ᵥ s) j - t j) * v j) := by
      have h1 :
          (∑ v : Fin k → ZMod p, ∏ i : Fin k, aC i ((L.val *ᵥ v) i) (-1 - v i)) =
          ∑ v : Fin k → ZMod p,
            ∏ i : Fin k, ∑ p_st : ZMod p × ZMod p,
              fourierCoeff2D (aC i) p_st.1 p_st.2 *
                ZMod.stdAddChar (p_st.1 * (L.val *ᵥ v) i + p_st.2 * (-1 - v i)) := by
        refine Finset.sum_congr rfl fun v _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Fintype.sum_prod_type]
        exact (fourierInversion2D (aC i) ((L.val *ᵥ v) i) (-1 - v i)).symm
      rw [h1]
      simp_rw [Fintype.prod_sum]
      rw [Finset.sum_comm]
      have hsplit :
          (∑ st : Fin k → ZMod p × ZMod p, ∑ v : Fin k → ZMod p,
            ∏ i : Fin k, fourierCoeff2D (aC i) (st i).1 (st i).2 *
              ZMod.stdAddChar ((st i).1 * (L.val *ᵥ v) i + (st i).2 * (-1 - v i))) =
          ∑ s : Fin k → ZMod p, ∑ t : Fin k → ZMod p, ∑ v : Fin k → ZMod p,
            ∏ i : Fin k, fourierCoeff2D (aC i) (s i) (t i) *
              ZMod.stdAddChar (s i * (L.val *ᵥ v) i + t i * (-1 - v i)) := by
        rw [← Equiv.sum_comp (piProdEquiv (fun _ : Fin k ↦ ZMod p) (fun _ : Fin k ↦ ZMod p)).symm,
          Fintype.sum_prod_type]
        rfl
      rw [hsplit]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.prod_mul_distrib, ← addChar_map_sum, mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      have hdot :
          (∑ i : Fin k, s i * (L.val *ᵥ v) i) = ∑ j : Fin k, (L.valᵀ *ᵥ s) j * v j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      calc
        (∑ i : Fin k, (s i * (L.val *ᵥ v) i + t i * (-1 - v i)))
          = (∑ i : Fin k, s i * (L.val *ᵥ v) i) + ∑ i : Fin k, t i * (-1 - v i) :=
            Finset.sum_add_distrib
        _ = (∑ j : Fin k, (L.valᵀ *ᵥ s) j * v j) + ∑ j : Fin k, (-t j - t j * v j) := by
            rw [hdot]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (-∑ j : Fin k, t j) + ∑ j : Fin k, ((L.valᵀ *ᵥ s) j - t j) * v j := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [sum_stdAddChar_dotProduct] at hexp
    have hcollapse :
        (∑ s : Fin k → ZMod p, ∑ t : Fin k → ZMod p,
          (∏ i : Fin k, fourierCoeff2D (aC i) (s i) (t i)) *
            ZMod.stdAddChar (-∑ i : Fin k, t i) *
            if (fun j : Fin k ↦ (L.valᵀ *ᵥ s) j - t j) = 0 then (p : ℂ) ^ k else 0) =
        ∑ s : Fin k → ZMod p,
          (∏ i : Fin k, fourierCoeff2D (aC i) (s i) ((L.valᵀ *ᵥ s) i)) *
            ZMod.stdAddChar (-∑ i : Fin k, (L.valᵀ *ᵥ s) i) * (p : ℂ) ^ k := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single (L.valᵀ *ᵥ s)]
      · simp [Pi.zero_def]
      · intro t _ hne
        have hne' : (fun j : Fin k ↦ (L.valᵀ *ᵥ s) j - t j) ≠ 0 := fun h0 ↦
          hne (sub_eq_zero.mp h0).symm
        simp [hne']
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hcollapse] at hexp
    have h00 : ∀ i : Fin k, fourierCoeff2D (aC i) 0 0 =
        ((semiMagicConst (a i) : ℤ) : ℂ) / (p : ℂ) :=
      fun i ↦ (fourierCoeff2D_semiMagic_support (aC i) ((semiMagicConst (a i) : ℤ) : ℂ)
        (ha_semi i).1 (ha_semi i).2).1
    have hrhs :
        (∑ s : Fin k → ZMod p,
          (∏ i : Fin k, fourierCoeff2D (aC i) (s i) ((L.valᵀ *ᵥ s) i)) *
            ZMod.stdAddChar (-∑ i : Fin k, (L.valᵀ *ᵥ s) i) * (p : ℂ) ^ k) =
        ∏ i : Fin k, ((semiMagicConst (a i) : ℤ) : ℂ) := by
      rw [Finset.sum_eq_single 0]
      · simp only [Matrix.mulVec_zero, Pi.zero_apply, Finset.sum_const_zero, neg_zero,
          AddChar.map_zero_eq_one, mul_one]
        rw [Finset.prod_congr rfl fun i _ ↦ h00 i, Finset.prod_div_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        field_simp [pow_ne_zero k hpC]
      · intro s _ hs0
        have hsupp : vecSupport (L.valᵀ *ᵥ s) ≠ vecSupport s := hL s hs0
        have hex_i : ∃ i : Fin k, (s i = 0 ↔ (L.valᵀ *ᵥ s) i ≠ 0) := by
          by_contra hall
          push Not at hall
          apply hsupp
          ext i
          have hi := hall i
          simp only [mem_vecSupport_iff] at hi ⊢
          tauto
        rcases hex_i with ⟨i₀, hi₀⟩
        have hvan0 := fourierCoeff2D_vanish_of_semiMagic (aC i₀) ((semiMagicConst (a i₀) : ℤ) : ℂ)
          (ha_semi i₀).1 (ha_semi i₀).2 hi₀
        have hprod0 : (∏ i : Fin k, fourierCoeff2D (aC i) (s i) ((L.valᵀ *ᵥ s) i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) hvan0
        rw [hprod0, zero_mul, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hrhs] at hexp
    dsimp only [aC] at hexp
    push_cast
    exact hexp
  · intro huniv σ hσ0 heq_supp
    let Φ' : (Fin k → Matrix (Fin p) (Fin p) ℂ) → ℂ := fun M ↦
      (∑ v : Fin k → ZMod p,
        ∏ i : Fin k, M i (zmodFinEquiv p ((L.val *ᵥ v) i)) (zmodFinEquiv p (-1 - v i))) -
      ∏ i : Fin k, semiMagicConst (M i)
    have hbasis : ∀ idx : Fin k → Option (Fin (p - 1) × Fin (p - 1)),
        Φ' (fun i ↦ semiMagicBasisArray p (idx i)) = 0 := by
      intro idx
      let b : Fin k → Matrix (Fin p) (Fin p) ℤ := fun i ↦ semiMagicBasisArray p (idx i)
      have hb_semi : ∀ i : Fin k, IsSemiMagic (b i) (semiMagicConst (b i)) := by
        intro i
        have h := isSemiMagic_semiMagicBasisArray p hp2 (idx i)
        rwa [← h.semiMagicConst_eq] at h
      have huniv_C :
          ((∑ v : Fin k → ZMod p,
              ∏ i : Fin k, b i (zmodFinEquiv p ((L.val *ᵥ v) i))
                (zmodFinEquiv p (-1 - v i)) : ℤ) : ℂ) =
            ((∏ i : Fin k, semiMagicConst (b i) : ℤ) : ℂ) :=
        congrArg Int.cast (huniv b hb_semi)
      have hcast_eq : (fun i : Fin k ↦ semiMagicBasisArray p (R := ℂ) (idx i)) =
          fun i ↦ (b i).map Int.cast :=
        funext fun i ↦ (semiMagicBasisArray_map_intCast (idx i)).symm
      rw [hcast_eq]
      simpa [Φ', semiMagicConst, sub_eq_zero] using huniv_C
    let τ : Fin k → ZMod p := L.valᵀ *ᵥ σ
    have hpair : ∀ i : Fin k, (σ i = 0 ∧ τ i = 0) ∨ (σ i ≠ 0 ∧ τ i ≠ 0) := by
      intro i
      have hi := congrArg (fun S : Set (Fin k) ↦ i ∈ S) heq_supp
      simp only [mem_vecSupport_iff] at hi
      by_cases hsi : σ i = 0
      · left
        refine ⟨hsi, ?_⟩
        by_contra hne
        exact hi.mp hne hsi
      · right
        exact ⟨hsi, hi.mpr hsi⟩
    have hvan_char := multilinear_vanish_of_basis hp2 k Φ' (multilinear_antiDiag_eval L) hbasis
      (fun i ↦ complexCharArray p (σ i) (τ i))
      (fun i ↦ if σ i = 0 ∧ τ i = 0 then (p : ℂ) else 0)
      (fun i ↦ isSemiMagic_complexCharArray (hpair i))
    have hsum_char :
        (∑ v : Fin k → ZMod p,
          ∏ i : Fin k, complexCharArray p (σ i) (τ i)
            (zmodFinEquiv p ((L.val *ᵥ v) i)) (zmodFinEquiv p (-1 - v i))) =
          ZMod.stdAddChar (-∑ i : Fin k, τ i) * (p : ℂ) ^ k := by
      have hrew :
          (∑ v : Fin k → ZMod p,
            ∏ i : Fin k, complexCharArray p (σ i) (τ i)
              (zmodFinEquiv p ((L.val *ᵥ v) i)) (zmodFinEquiv p (-1 - v i))) =
          ZMod.stdAddChar (-∑ i : Fin k, τ i) *
            ∑ v : Fin k → ZMod p, ZMod.stdAddChar (∑ j : Fin k, ((L.valᵀ *ᵥ σ) j - τ j) * v j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [complexCharArray, Matrix.of_apply, Equiv.symm_apply_apply]
        rw [← addChar_map_sum, ← AddChar.map_add_eq_mul]
        congr 1
        have hdot :
            (∑ i : Fin k, σ i * (L.val *ᵥ v) i) = ∑ j : Fin k, (L.valᵀ *ᵥ σ) j * v j := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        calc
          (∑ i : Fin k, (σ i * (L.val *ᵥ v) i + τ i * (-1 - v i)))
            = (∑ i : Fin k, σ i * (L.val *ᵥ v) i) + ∑ i : Fin k, τ i * (-1 - v i) :=
              Finset.sum_add_distrib
          _ = (∑ j : Fin k, (L.valᵀ *ᵥ σ) j * v j) + ∑ j : Fin k, (-τ j - τ j * v j) := by
              rw [hdot]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (-∑ j : Fin k, τ j) + ∑ j : Fin k, ((L.valᵀ *ᵥ σ) j - τ j) * v j := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hzero : (fun j : Fin k ↦ (L.valᵀ *ᵥ σ) j - τ j) = 0 := by
        ext j
        simp [τ]
      rw [hrew, sum_stdAddChar_dotProduct, hzero]
      simp
    have hprod_const :
        (∏ i : Fin k, semiMagicConst (complexCharArray p (σ i) (τ i))) = 0 := by
      have hex : ∃ i : Fin k, σ i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hσ0 (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      have h0 : semiMagicConst (complexCharArray p (σ i₀) (τ i₀)) = 0 := by
        rw [(isSemiMagic_complexCharArray (hpair i₀)).semiMagicConst_eq]
        simp [hi₀]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) h0
    have hcontra : ZMod.stdAddChar (-∑ i : Fin k, τ i) * (p : ℂ) ^ k = 0 := by
      have hsub : ZMod.stdAddChar (-∑ i : Fin k, τ i) * (p : ℂ) ^ k - 0 = 0 := by
        simpa only [Φ', hsum_char, hprod_const] using hvan_char
      simpa using hsub
    rcases mul_eq_zero.mp hcontra with hchar0 | hp0
    · rw [ZMod.stdAddChar_apply] at hchar0
      exact absurd hchar0 (ZMod.toCircle _).coe_ne_zero
    · exact pow_ne_zero k hpC hp0

/-- The $2 \times 2$ reindexing matrix `L_9 = [[1, 1], [2, 1]] ∈ GL_2(𝔽_3)`. -/
def reindexL9 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) where
  val := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 2
    | 1, 1 => 1
  inv := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2
    | 0, 1 => 1
    | 1, 0 => 2
    | 1, 1 => 2
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- The $2 \times 2$ reindexing matrix `L_4 = [[1, 1], [1, 0]] ∈ GL_2(𝔽_2)`. -/
def reindexL4 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) where
  val := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0
  inv := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 1
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide

theorem satisfiesSupportCriterion_reindexL9 : satisfiesSupportCriterion reindexL9 := by
  rw [satisfiesSupportCriterion_iff_exists]
  decide

theorem satisfiesSupportCriterion_reindexL4 : satisfiesSupportCriterion reindexL4 := by
  rw [satisfiesSupportCriterion_iff_exists]
  decide

/-- **Proposition 3.7 (`prop:whythree`)**: For a prime `p`, there exists `L ∈ GL_2(𝔽_p)`
satisfying `(\star)` if and only if `p ≤ 3`. -/
theorem exists_gl2_satisfiesSupportCriterion_iff (p : ℕ) [Fact p.Prime] :
    (∃ L : Matrix.GeneralLinearGroup (Fin 2) (ZMod p), satisfiesSupportCriterion L) ↔ p ≤ 3 := by
  have hp_prime : p.Prime := Fact.out
  constructor
  · rintro ⟨L, hL⟩
    by_contra hgt
    push Not at hgt
    let l11 := L.val 0 0
    let l12 := L.val 0 1
    let l21 := L.val 1 0
    let l22 := L.val 1 1
    have hcol1 : l11 ≠ 0 ∨ l21 ≠ 0 := by
      by_contra h0
      push Not at h0
      have hmul := congrFun (congrFun (Units.inv_mul L) 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte] at hmul
      change L.inv 0 0 * l11 + L.inv 0 1 * l21 = 1 at hmul
      rw [h0.1, h0.2] at hmul
      norm_num at hmul
    have hcol2 : l12 ≠ 0 ∨ l22 ≠ 0 := by
      by_contra h0
      push Not at h0
      have hmul := congrFun (congrFun (Units.inv_mul L) 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte] at hmul
      change L.inv 1 0 * l12 + L.inv 1 1 * l22 = 1 at hmul
      rw [h0.1, h0.2] at hmul
      norm_num at hmul
    have hcover : ∀ r : ZMod p, r ≠ 0 → l11 + l21 * r = 0 ∨ l12 + l22 * r = 0 := by
      intro r hr
      let s : Fin 2 → ZMod p := fun i ↦ if i = 0 then 1 else r
      have hs0 : s ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ZMod p) ≠ 0) (by
        simpa [s] using congrFun h0 0)
      have hsupp_ne : vecSupport (L.valᵀ *ᵥ s) ≠ vecSupport s := hL s hs0
      have hsupp_s : vecSupport s = Set.univ := by
        ext i
        fin_cases i <;> simp [s, hr]
      rw [hsupp_s] at hsupp_ne
      have hex : ∃ i : Fin 2, (L.valᵀ *ᵥ s) i = 0 := by
        by_contra hall
        push Not at hall
        apply hsupp_ne
        ext i
        simp [hall i]
      rcases hex with ⟨i, hi⟩
      fin_cases i
      · left
        simpa [l11, l21, s, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
      · right
        simpa [l12, l22, s, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
    have huniq1 : ∀ r₁ r₂ : ZMod p, l11 + l21 * r₁ = 0 → l11 + l21 * r₂ = 0 → r₁ = r₂ := by
      intro r₁ r₂ h1 h2
      have hb : l21 ≠ 0 := by
        intro hb0
        rw [hb0, zero_mul, add_zero] at h1
        rcases hcol1 with h | h
        · exact h h1
        · exact h hb0
      have hdiff : l21 * (r₁ - r₂) = 0 := by linear_combination h1 - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hb)
    have huniq2 : ∀ r₁ r₂ : ZMod p, l12 + l22 * r₁ = 0 → l12 + l22 * r₂ = 0 → r₁ = r₂ := by
      intro r₁ r₂ h1 h2
      have hb : l22 ≠ 0 := by
        intro hb0
        rw [hb0, zero_mul, add_zero] at h1
        rcases hcol2 with h | h
        · exact h h1
        · exact h hb0
      have hdiff : l22 * (r₁ - r₂) = 0 := by linear_combination h1 - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hb)
    have h1_ne : (1 : ZMod p) ≠ 0 := one_ne_zero
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      have hle2 := Nat.le_of_dvd (by decide : 0 < 2) hdvd
      omega
    have h3_ne : (3 : ZMod p) ≠ 0 := by
      intro h3
      have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
      have hle3 := Nat.le_of_dvd (by decide : 0 < 3) hdvd
      omega
    have h12 : (1 : ZMod p) ≠ 2 := fun h ↦ h1_ne (by linear_combination -h)
    have h13 : (1 : ZMod p) ≠ 3 := fun h ↦ h2_ne (by linear_combination -h)
    have h23 : (2 : ZMod p) ≠ 3 := fun h ↦ h1_ne (by linear_combination -h)
    rcases hcover 1 h1_ne with c1 | c1 <;>
      rcases hcover 2 h2_ne with c2 | c2 <;>
      rcases hcover 3 h3_ne with c3 | c3
    · exact h12 (huniq1 1 2 c1 c2)
    · exact h12 (huniq1 1 2 c1 c2)
    · exact h13 (huniq1 1 3 c1 c3)
    · exact h23 (huniq2 2 3 c2 c3)
    · exact h23 (huniq1 2 3 c2 c3)
    · exact h13 (huniq2 1 3 c1 c3)
    · exact h12 (huniq2 1 2 c1 c2)
    · exact h12 (huniq2 1 2 c1 c2)
  · intro hle
    interval_cases p
    · exact absurd hp_prime (by decide)
    · exact absurd hp_prime (by decide)
    · exact ⟨reindexL4, satisfiesSupportCriterion_reindexL4⟩
    · exact ⟨reindexL9, satisfiesSupportCriterion_reindexL9⟩

/-- **Corollary 3.8 (`cor:whythree`)**: For a prime `p`, there exists `L ∈ GL_2(𝔽_p)` forcing
both diagonal identities for every pair of semi-magic `p × p` integer arrays if and only if
`p ≤ 3`. -/
theorem exists_gl2_universal_reindexing_iff (p : ℕ) [Fact p.Prime] :
    (∃ L : Matrix.GeneralLinearGroup (Fin 2) (ZMod p),
      ∀ (a : Fin 2 → Matrix (Fin p) (Fin p) ℤ),
        (∀ i : Fin 2, IsSemiMagic (a i) (semiMagicConst (a i))) →
        (∑ v : Fin 2 → ZMod p,
          ∏ i : Fin 2, a i (zmodFinEquiv p ((L.val *ᵥ v) i)) (zmodFinEquiv p (v i))) =
          ∏ i : Fin 2, semiMagicConst (a i) ∧
        (∑ v : Fin 2 → ZMod p,
          ∏ i : Fin 2, a i (zmodFinEquiv p ((L.val *ᵥ v) i)) (zmodFinEquiv p (-1 - v i))) =
          ∏ i : Fin 2, semiMagicConst (a i)) ↔ p ≤ 3 := by
  conv_rhs => rw [← exists_gl2_satisfiesSupportCriterion_iff p]
  refine exists_congr fun L ↦ ?_
  have hconv := satisfiesSupportCriterion_iff_universal L
  constructor
  · intro huniv
    exact hconv.1.mpr fun a ha ↦ (huniv a ha).1
  · intro hL a ha
    exact ⟨(hconv.1.mp hL) a ha, (hconv.2.mp hL) a ha⟩

private theorem gl2_zmod3_entrywise_criterion (a b c d : ZMod 3)
    (hdet : a * d - b * c ≠ 0) :
    (∀ s : Fin 2 → ZMod 3, s ≠ 0 →
      ∃ i : Fin 2, (Matrix.of (fun r k : Fin 2 ↦
        match r, k with | 0, 0 => a | 0, 1 => c | 1, 0 => b | 1, 1 => d) *ᵥ s) i = 0 ↔ s i ≠ 0) ↔
    (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0) := by
  revert a b c d
  decide

/-- **Remark 3.10 (`rem:mols`)**: Over `𝔽_3`, a matrix `L ∈ GL_2(𝔽_3)` satisfies `(\star)` if
and only if all four of its entries are nonzero (equivalently, its two coordinate functions form
a pair of orthogonal Latin squares of order `3`). -/
theorem gl2_zmod3_satisfiesSupportCriterion_iff
    (L : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    satisfiesSupportCriterion L ↔
      L.val 0 0 ≠ 0 ∧ L.val 0 1 ≠ 0 ∧ L.val 1 0 ≠ 0 ∧ L.val 1 1 ≠ 0 := by
  have hdet : L.val 0 0 * L.val 1 1 - L.val 0 1 * L.val 1 0 ≠ 0 := by
    have hmul : Matrix.det (L.val * L⁻¹.val) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_fin_two] at hmul
    intro h0
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  rw [satisfiesSupportCriterion_iff_exists]
  have hmat :
      (∀ s : Fin 2 → ZMod 3, s ≠ 0 → ∃ i : Fin 2, ((L.valᵀ *ᵥ s) i = 0 ↔ s i ≠ 0)) ↔
      (∀ s : Fin 2 → ZMod 3, s ≠ 0 →
        ∃ i : Fin 2, (Matrix.of (fun r k : Fin 2 ↦
          match r, k with
          | 0, 0 => L.val 0 0 | 0, 1 => L.val 1 0
          | 1, 0 => L.val 0 1 | 1, 1 => L.val 1 1) *ᵥ s) i = 0 ↔ s i ≠ 0) := by
    refine forall_congr' fun s ↦ imp_congr_right fun _ ↦ exists_congr fun i ↦ ?_
    have heq : (L.valᵀ *ᵥ s) i = (Matrix.of (fun r k : Fin 2 ↦
        match r, k with
        | 0, 0 => L.val 0 0 | 0, 1 => L.val 1 0
        | 1, 0 => L.val 0 1 | 1, 1 => L.val 1 1) *ᵥ s) i := by
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
  rw [hmat]
  exact gl2_zmod3_entrywise_criterion (L.val 0 0) (L.val 0 1) (L.val 1 0) (L.val 1 1) hdet

/-- For `L_9`, the two coordinate maps `(v_1, v_2) ↦ (v_1 + v_2, 2 v_1 + v_2)` form a pair of
orthogonal Latin squares of order `3` (bijecting `𝔽_3 × 𝔽_3 → 𝔽_3 × 𝔽_3` with bijective rows
and columns). -/
theorem reindexL9_coordinate_orth_latin :
    Function.Bijective (fun v : ZMod 3 × ZMod 3 ↦ (v.1 + v.2, 2 * v.1 + v.2)) ∧
      (∀ x : ZMod 3, Function.Bijective (fun y : ZMod 3 ↦ x + y)) ∧
      (∀ y : ZMod 3, Function.Bijective (fun x : ZMod 3 ↦ x + y)) ∧
      (∀ x : ZMod 3, Function.Bijective (fun y : ZMod 3 ↦ 2 * x + y)) ∧
      (∀ y : ZMod 3, Function.Bijective (fun x : ZMod 3 ↦ 2 * x + y)) := by
  decide

end Papers.arxiv_2609_05530
