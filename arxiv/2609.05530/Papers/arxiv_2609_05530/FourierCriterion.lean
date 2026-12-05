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

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Papers.arxiv_2609_05530.OrthogonalityFactors

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Discrete Fourier Criterion for Euler Magic Reindexed Tensor Products

Formalization of Section 3.3 (`thm:criterion`) of S. S. Mehat, *Tensor constructions for Euler
magic matrices and proper examples of orders 9, 27, 81 and 243* (`arXiv:2609.05530v1`).

## Main declarations

- `Papers.«arxiv-2609.05530».fourierCoeff2D`, `Papers.«arxiv-2609.05530».fourierInversion2D`,
  `Papers.«arxiv-2609.05530».fourierCoeff2D_semiMagic_support`: two-dimensional discrete Fourier
  transform on $(\mathbb{Z}/p\mathbb{Z})^2$ and character support of semi-magic arrays.
- `Papers.«arxiv-2609.05530».reindexedTensorProd_mainDiag_sum_eq`,
  `Papers.«arxiv-2609.05530».reindexedTensorProd_antiDiag_sum_eq`,
  `Papers.«arxiv-2609.05530».isEulerMagic_reindexedTensorProd`: sufficiency of the support
  criterion $(\star)$ for the Euler magic property in order $3^k$ (Theorem 3.4).

## Source correspondence

- `thm:criterion` (Section 3.3): `reindexedTensorProd_mainDiag_sum_eq`,
  `reindexedTensorProd_antiDiag_sum_eq`, `isEulerMagic_reindexedTensorProd`.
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

private theorem addChar_map_sum {A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) {ι : Type*} (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a s ha ih =>
    simp [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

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

/-- Two-dimensional discrete Fourier coefficient `\widehat{a}(s, t)` of an array
`a : ZMod p → ZMod p → ℂ`. -/
noncomputable def fourierCoeff2D {p : ℕ} [NeZero p]
    (a : ZMod p → ZMod p → ℂ) (s t : ZMod p) : ℂ :=
  ((p : ℂ) ^ 2)⁻¹ *
    ∑ x : ZMod p, ∑ y : ZMod p, a x y * ZMod.stdAddChar (-(s * x + t * y))

/-- Two-dimensional discrete Fourier inversion formula on `(ZMod p) × (ZMod p)`. -/
theorem fourierInversion2D {p : ℕ} [NeZero p]
    (a : ZMod p → ZMod p → ℂ) (x y : ZMod p) :
    (∑ s : ZMod p, ∑ t : ZMod p, fourierCoeff2D a s t * ZMod.stdAddChar (s * x + t * y)) =
      a x y := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [fourierCoeff2D, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 :
      (∑ t : ZMod p, ∑ s : ZMod p, ∑ x' : ZMod p, ∑ y' : ZMod p,
        ((p : ℂ) ^ 2)⁻¹ * (a x' y' * ZMod.stdAddChar (-(s * x' + t * y'))) *
          ZMod.stdAddChar (s * x + t * y)) =
      ((p : ℂ) ^ 2)⁻¹ * ∑ x' : ZMod p, ∑ y' : ZMod p, a x' y' *
        ((∑ s : ZMod p, ZMod.stdAddChar ((x - x') * s)) *
          (∑ t : ZMod p, ZMod.stdAddChar ((y - y') * t))) := by
    rw [Finset.mul_sum, Finset.sum_comm]
    refine (Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have harg : -(s * x' + t * y') + (s * x + t * y) = (x - x') * s + (y - y') * t := by ring
    calc
      ((p : ℂ) ^ 2)⁻¹ * (a x' y' * ZMod.stdAddChar (-(s * x' + t * y'))) *
          ZMod.stdAddChar (s * x + t * y)
        = ((p : ℂ) ^ 2)⁻¹ * (a x' y' *
            (ZMod.stdAddChar (-(s * x' + t * y')) * ZMod.stdAddChar (s * x + t * y))) := by
          ring
      _ = ((p : ℂ) ^ 2)⁻¹ * (a x' y' *
            (ZMod.stdAddChar ((x - x') * s) * ZMod.stdAddChar ((y - y') * t))) := by
          rw [← AddChar.map_add_eq_mul, harg, AddChar.map_add_eq_mul]
  rw [h1]
  simp_rw [sum_stdAddChar_mul, sub_eq_zero]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  field_simp [hp]

/-- Fourier support characterization for a complex semi-magic array `a`:
`\widehat{a}(0, 0) = γ / p`, `\widehat{a}(s, 0) = 0` for `s ≠ 0`, and
`\widehat{a}(0, t) = 0` for `t ≠ 0`. -/
theorem fourierCoeff2D_semiMagic_support {p : ℕ} [NeZero p]
    (a : ZMod p → ZMod p → ℂ) (γ : ℂ)
    (hrow : ∀ x : ZMod p, ∑ y : ZMod p, a x y = γ)
    (hcol : ∀ y : ZMod p, ∑ x : ZMod p, a x y = γ) :
    fourierCoeff2D a 0 0 = γ / (p : ℂ) ∧
      (∀ s : ZMod p, s ≠ 0 → fourierCoeff2D a s 0 = 0) ∧
      (∀ t : ZMod p, t ≠ 0 → fourierCoeff2D a 0 t = 0) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  refine ⟨?_, ?_, ?_⟩
  · simp only [fourierCoeff2D, zero_mul, add_zero, neg_zero, AddChar.map_zero_eq_one, mul_one,
      hrow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [hp]
  · intro s hs
    simp only [fourierCoeff2D, zero_mul, add_zero, ← Finset.sum_mul, hrow, ← Finset.mul_sum]
    have hneg : -s ≠ 0 := neg_ne_zero.mpr hs
    have hsum : (∑ x : ZMod p, ZMod.stdAddChar (-(s * x))) = 0 := by
      simp_rw [← neg_mul]
      rw [sum_stdAddChar_mul]
      simp [hneg]
    rw [hsum, mul_zero, mul_zero]
  · intro t ht
    rw [fourierCoeff2D, Finset.sum_comm]
    simp only [zero_mul, zero_add, ← Finset.sum_mul, hcol, ← Finset.mul_sum]
    have hneg : -t ≠ 0 := neg_ne_zero.mpr ht
    have hsum : (∑ y : ZMod p, ZMod.stdAddChar (-(t * y))) = 0 := by
      simp_rw [← neg_mul]
      rw [sum_stdAddChar_mul]
      simp [hneg]
    rw [hsum, mul_zero, mul_zero]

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

/-- Character expansion for the main-diagonal sum under condition `(\star)` (Theorem 3.4). -/
theorem reindexedTensorProd_mainDiag_sum_eq {p k : ℕ} [NeZero p]
    (L : Matrix.GeneralLinearGroup (Fin k) (ZMod p))
    (hL : satisfiesSupportCriterion L)
    (A : Fin k → Matrix (Fin p) (Fin p) ℤ) (γ : Fin k → ℤ)
    (hA : ∀ i : Fin k, IsOrthogonalityFactor (A i) (γ i)) :
    ∑ i : Fin (p ^ k), reindexedTensorProd L A i i ^ 2 = ∏ i : Fin k, γ i := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  apply Int.cast_injective (α := ℂ)
  rw [← Equiv.sum_comp (baseDigitsEquiv p k)]
  simp only [reindexedTensorProd_apply_digits, Int.cast_sum, Int.cast_pow, Int.cast_prod,
    ← Finset.prod_pow]
  let aC : Fin k → ZMod p → ZMod p → ℂ := fun i x y ↦
    ((entrySquareArray (A i) (zmodFinEquiv p x) (zmodFinEquiv p y) : ℤ) : ℂ)
  have ha_semi : ∀ i : Fin k,
      (∀ x : ZMod p, ∑ y : ZMod p, aC i x y = (γ i : ℂ)) ∧
      (∀ y : ZMod p, ∑ x : ZMod p, aC i x y = (γ i : ℂ)) := by
    intro i
    rcases isSemiMagic_iff _ _ |>.mp (hA i).isSemiMagic_entrySquareArray with ⟨hr, hc⟩
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · simp only [aC, entrySquareArray_apply, Int.cast_pow]
      rw [← Equiv.sum_comp (zmodFinEquiv p).symm]
      have hx : (∑ y : Fin p, ((A i (zmodFinEquiv p x) y : ℤ) : ℂ) ^ 2) = (γ i : ℂ) := by
        exact_mod_cast hr (zmodFinEquiv p x)
      simpa only [Equiv.apply_symm_apply] using hx
    · simp only [aC, entrySquareArray_apply, Int.cast_pow]
      rw [← Equiv.sum_comp (zmodFinEquiv p).symm]
      have hy : (∑ x : Fin p, ((A i x (zmodFinEquiv p y) : ℤ) : ℂ) ^ 2) = (γ i : ℂ) := by
        exact_mod_cast hc (zmodFinEquiv p y)
      simpa only [Equiv.apply_symm_apply] using hy
  have hrew :
      (∑ v : Fin k → ZMod p,
        ∏ i : Fin k, ((A i (zmodFinEquiv p ((L.val *ᵥ v) i)) (zmodFinEquiv p (v i)) : ℤ) : ℂ) ^ 2) =
      ∑ v : Fin k → ZMod p, ∏ i : Fin k, aC i ((L.val *ᵥ v) i) (v i) := by
    refine Finset.sum_congr rfl fun v _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    simp [aC, entrySquareArray_apply]
  rw [hrew]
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
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [Finset.sum_add_distrib, hdot, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexp]
  simp_rw [sum_stdAddChar_dotProduct]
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
  rw [hcollapse, Finset.sum_eq_single 0]
  · simp only [Matrix.mulVec_zero, Pi.zero_apply, neg_zero]
    have h00 : ∀ i : Fin k, fourierCoeff2D (aC i) 0 0 = (γ i : ℂ) / (p : ℂ) := fun i ↦
      (fourierCoeff2D_semiMagic_support (aC i) (γ i : ℂ) (ha_semi i).1 (ha_semi i).2).1
    simp_rw [h00]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp [pow_ne_zero k hp]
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
    have hvan := fourierCoeff2D_vanish_of_semiMagic (aC i₀) (γ i₀ : ℂ)
      (ha_semi i₀).1 (ha_semi i₀).2 hi₀
    have hprod0 : (∏ i : Fin k, fourierCoeff2D (aC i) (s i) (-(L.valᵀ *ᵥ s) i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hvan
    simp [hprod0]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Character expansion for the antidiagonal sum under condition `(\star)` (Theorem 3.4). -/
theorem reindexedTensorProd_antiDiag_sum_eq {p k : ℕ} [NeZero p]
    (L : Matrix.GeneralLinearGroup (Fin k) (ZMod p))
    (hL : satisfiesSupportCriterion L)
    (A : Fin k → Matrix (Fin p) (Fin p) ℤ) (γ : Fin k → ℤ)
    (hA : ∀ i : Fin k, IsOrthogonalityFactor (A i) (γ i)) :
    ∑ i : Fin (p ^ k), reindexedTensorProd L A i (Fin.rev i) ^ 2 = ∏ i : Fin k, γ i := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  apply Int.cast_injective (α := ℂ)
  rw [← Equiv.sum_comp (baseDigitsEquiv p k)]
  simp_rw [← baseDigitsEquiv_neg_one_sub p k]
  simp only [reindexedTensorProd_apply_digits, Int.cast_sum, Int.cast_pow, Int.cast_prod,
    ← Finset.prod_pow]
  let aC : Fin k → ZMod p → ZMod p → ℂ := fun i x y ↦
    ((entrySquareArray (A i) (zmodFinEquiv p x) (zmodFinEquiv p y) : ℤ) : ℂ)
  have ha_semi : ∀ i : Fin k,
      (∀ x : ZMod p, ∑ y : ZMod p, aC i x y = (γ i : ℂ)) ∧
      (∀ y : ZMod p, ∑ x : ZMod p, aC i x y = (γ i : ℂ)) := by
    intro i
    rcases isSemiMagic_iff _ _ |>.mp (hA i).isSemiMagic_entrySquareArray with ⟨hr, hc⟩
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · simp only [aC, entrySquareArray_apply, Int.cast_pow]
      rw [← Equiv.sum_comp (zmodFinEquiv p).symm]
      have hx : (∑ y : Fin p, ((A i (zmodFinEquiv p x) y : ℤ) : ℂ) ^ 2) = (γ i : ℂ) := by
        exact_mod_cast hr (zmodFinEquiv p x)
      simpa only [Equiv.apply_symm_apply] using hx
    · simp only [aC, entrySquareArray_apply, Int.cast_pow]
      rw [← Equiv.sum_comp (zmodFinEquiv p).symm]
      have hy : (∑ x : Fin p, ((A i x (zmodFinEquiv p y) : ℤ) : ℂ) ^ 2) = (γ i : ℂ) := by
        exact_mod_cast hc (zmodFinEquiv p y)
      simpa only [Equiv.apply_symm_apply] using hy
  have hrew :
      (∑ v : Fin k → ZMod p,
        ∏ i : Fin k,
          ((A i (zmodFinEquiv p ((L.val *ᵥ v) i)) (zmodFinEquiv p (-1 - v i)) : ℤ) : ℂ) ^ 2) =
      ∑ v : Fin k → ZMod p, ∏ i : Fin k, aC i ((L.val *ᵥ v) i) (-1 - v i) := by
    refine Finset.sum_congr rfl fun v _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    simp [aC, entrySquareArray_apply]
  rw [hrew]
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
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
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
  rw [hexp]
  simp_rw [sum_stdAddChar_dotProduct]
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
  rw [hcollapse, Finset.sum_eq_single 0]
  · simp only [Matrix.mulVec_zero, Pi.zero_apply, Finset.sum_const_zero, neg_zero,
      AddChar.map_zero_eq_one, mul_one]
    have h00 : ∀ i : Fin k, fourierCoeff2D (aC i) 0 0 = (γ i : ℂ) / (p : ℂ) := fun i ↦
      (fourierCoeff2D_semiMagic_support (aC i) (γ i : ℂ) (ha_semi i).1 (ha_semi i).2).1
    simp_rw [h00]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp [pow_ne_zero k hp]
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
    have hvan := fourierCoeff2D_vanish_of_semiMagic (aC i₀) (γ i₀ : ℂ)
      (ha_semi i₀).1 (ha_semi i₀).2 hi₀
    have hprod0 : (∏ i : Fin k, fourierCoeff2D (aC i) (s i) ((L.valᵀ *ᵥ s) i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hvan
    simp [hprod0]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Theorem 3.4 (`thm:criterion`)**: Let `k ≥ 1` and `L ∈ GL_k(𝔽_3)` satisfy `(\star)`.
For any orthogonality factors `A_1, ..., A_k ∈ ℤ^{3×3}` with constants `γ_1, ..., γ_k`, the
reindexed tensor product `M_L(A_1, ..., A_k)` is an Euler magic matrix of order `3^k` with
constant `∏ i, γ_i`. -/
theorem isEulerMagic_reindexedTensorProd {k : ℕ}
    (L : Matrix.GeneralLinearGroup (Fin k) (ZMod 3))
    (hL : satisfiesSupportCriterion L)
    (A : Fin k → Matrix (Fin 3) (Fin 3) ℤ) (γ : Fin k → ℤ)
    (hA : ∀ i : Fin k, IsOrthogonalityFactor (A i) (γ i)) :
    IsEulerMagic (reindexedTensorProd L A) (∏ i : Fin k, γ i) := by
  have horth := IsOrthogonalityFactor.reindexedTensorProd L hA
  rw [isEulerMagic_iff]
  exact ⟨horth.1, horth.2,
    reindexedTensorProd_mainDiag_sum_eq L hL A γ hA,
    reindexedTensorProd_antiDiag_sum_eq L hL A γ hA⟩

end Papers.arxiv_2609_05530
