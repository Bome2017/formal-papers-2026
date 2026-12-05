module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanmin Guo and Ruihu Li, "Construction of EAQECCs with imperfect ebits", arXiv:2605.23119 (v1,
2026-05-22), https://arxiv.org/abs/2605.23119. Original paper copyright (c) 2026 Guanmin Guo and
Ruihu Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2605_23119.QuadraticCodes

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Ternary Algebraic Codes for Corollary 4.4 (`arXiv:2605.23119v1`)

Algebraic constructions over `GF9` (`𝔽_9 / 𝔽_3`) for the twisted-pair ternary EAQECC-Ne families
(Codes 2, 3, and 5) in Corollary 4.4 of Guanmin Guo and Ruihu Li, *Construction of EAQECCs with
imperfect ebits* (`arXiv:2605.23119v1`), together with the shared `𝔽_9` field carrier and auxiliary
code `e4Swapped` reused by `Papers.arxiv_2605_23119.TernaryRSConstructions`.

## Main definitions

- `Papers.arxiv_2605_23119.poly9`, `Papers.arxiv_2605_23119.GF9`,
  `Papers.arxiv_2605_23119.ω9`, `Papers.arxiv_2605_23119.gf9Enum`: concrete quadratic field
  `𝔽_9 = 𝔽_3[X] / (X^2 + X + 2)`, primitive root `ω_9`, and enumeration `Fin 9 ≃ GF9`.
- `Papers.arxiv_2605_23119.e4Swapped`: swapped `2 × 4` generator matrix for the `[[4, 2, 3]]_9`
  auxiliary code `E_4`.

## Main results

- `Papers.arxiv_2605_23119.sum_gf9_pow`: power sums over `GF9`.
- `Papers.arxiv_2605_23119.exists_twistedPair_symplecticSubspace`: twisted-pair symplectic
  subspace construction over `𝔽_3` via `phiLinearEquiv`.
- `Papers.arxiv_2605_23119.e4Swapped_minDist`: minimum distance `3` of the `GF9`-linear code
  spanned by `e4Swapped`.
- `Papers.arxiv_2605_23119.exists_cor44_26_symplectic`,
  `Papers.arxiv_2605_23119.exists_cor44_28_4_symplectic`,
  `Papers.arxiv_2605_23119.exists_cor44_28_6_symplectic`: symplectic realizations for
  Corollary 4.4 Codes 2, 3, and 5 (`[[26, 2, 11; 2]]_3`, `[[28, 2, 11; 4]]_3`, and
  `[[28, 2, 13; 6]]_3`).

## References

- Guanmin Guo and Ruihu Li, *Construction of EAQECCs with imperfect ebits*, `arXiv:2605.23119v1`
  (May 2026), Section 4.3, Corollary 4.4 (Codes 2, 3, and 5).
-/

public section

namespace Papers.arxiv_2605_23119

/-! ### 1. Concrete Quadratic Extension `GF9` of `ZMod 3` -/

section GF9Field

/-- Primitive irreducible quadratic `X^2 + X + 2` over `𝔽_3`. -/
@[expose]
noncomputable def poly9 : Polynomial (ZMod 3) := Polynomial.X ^ 2 + Polynomial.X + 2

private lemma poly9_natDegree : poly9.natDegree = 2 := by dsimp [poly9]; compute_degree!
private lemma poly9_monic : poly9.Monic := by dsimp [poly9]; monicity!

/-- `X^2 + X + 2` is irreducible over `ZMod 3`. -/
theorem poly9_irreducible : Irreducible poly9 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [poly9_natDegree]; decide)
    fun x hx ↦ ?_
  rw [Polynomial.IsRoot.def, poly9] at hx
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    at hx
  fin_cases x <;> contradiction

instance instFactIrreduciblePoly9 : Fact (Irreducible poly9) := ⟨poly9_irreducible⟩

/-- Concrete field `𝔽_9 = 𝔽_3[X] / (X^2 + X + 2)`. -/
abbrev GF9 := AdjoinRoot poly9

instance instFiniteGF9 : Finite GF9 :=
  let _ : Module.Finite (ZMod 3) GF9 := poly9_monic.finite_adjoinRoot
  Module.finite_of_finite (ZMod 3)

/-- Primitive element `ω_9` satisfying `ω_9^2 + ω_9 + 2 = 0` in `GF9`. -/
noncomputable def ω9 : GF9 := AdjoinRoot.root poly9

theorem three_eq_zero_gf9 : (3 : GF9) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 3) GF9) 3, show (3 : ZMod 3) = 0 by decide, map_zero]

theorem ω9_sq_add_ω9_add_two : ω9 ^ 2 + ω9 + 2 = 0 := by
  have h : AdjoinRoot.mk poly9 poly9 = 0 := AdjoinRoot.mk_self
  conv_lhs at h => rhs; rw [poly9]
  simpa only [ω9, map_add, map_pow, AdjoinRoot.mk_X, map_ofNat] using h

theorem ω9_sq : ω9 ^ 2 = 2 * ω9 + 1 := by
  linear_combination ω9_sq_add_ω9_add_two - (ω9 + 1) * three_eq_zero_gf9

theorem finrank_gf9 : Module.finrank (ZMod 3) GF9 = 2 := by
  have h := (AdjoinRoot.powerBasis poly9_monic.ne_zero).finrank
  rwa [show (AdjoinRoot.powerBasis poly9_monic.ne_zero).dim = poly9.natDegree from rfl,
    poly9_natDegree] at h

theorem natCard_gf9 : Nat.card GF9 = 9 := by
  let _ := Fintype.ofFinite GF9
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3) (V := GF9),
    ZMod.card, finrank_gf9]; norm_num

theorem ω9_cube : ω9 ^ 3 = 2 * ω9 + 2 := by
  linear_combination (ω9 + 2) * ω9_sq + ω9 * three_eq_zero_gf9

theorem quadConj_ω9 : quadConj (ZMod 3) GF9 ω9 = ω9 ^ 3 := by rw [quadConj_apply, Nat.card_zmod]

theorem ω9_pow_four : ω9 ^ 4 = -1 := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, ω9_cube]
  linear_combination 2 * ω9_sq + (2 * ω9 + 1) * three_eq_zero_gf9

theorem ω9_mul_quadConj_ω9 : ω9 * quadConj (ZMod 3) GF9 ω9 = -1 := by
  rw [quadConj_ω9, ← pow_succ', ω9_pow_four]

theorem ω9_ne_zero : ω9 ≠ 0 := fun h0 ↦
  neg_ne_zero.mpr (one_ne_zero (α := GF9)) (ω9_pow_four.symm.trans (by rw [h0]; norm_num))

private lemma two_ne_zero_gf9 : (2 : GF9) ≠ 0 := by
  rw [show (2 : GF9) = -1 by linear_combination three_eq_zero_gf9]
  exact neg_ne_zero.mpr one_ne_zero

theorem ω9_sq_sub_quadConj_sq_ne_zero : ω9 ^ 2 - (quadConj (ZMod 3) GF9 ω9) ^ 2 ≠ 0 := by
  rw [quadConj_ω9, ← pow_mul,
    show ω9 ^ 2 - ω9 ^ (3 * 2) = 2 * ω9 ^ 2 by linear_combination -ω9 ^ 2 * ω9_pow_four]
  exact mul_ne_zero two_ne_zero_gf9 (pow_ne_zero 2 ω9_ne_zero)

theorem gf9_one_ω9_linearIndependent (a b : ZMod 3)
    (hab : algebraMap (ZMod 3) GF9 a + algebraMap (ZMod 3) GF9 b * ω9 = 0) : a = 0 ∧ b = 0 := by
  have hconj := congrArg (quadConj (ZMod 3) GF9) hab
  simp only [map_add, map_mul, map_zero, quadConj_algebraMap, quadConj_ω9, ω9_cube] at hconj
  have hne : ω9 - (2 * ω9 + 2) ≠ 0 := fun h0 ↦ ω9_sq_sub_quadConj_sq_ne_zero (by
    have hsub : ω9 - quadConj (ZMod 3) GF9 ω9 = 0 := by rw [quadConj_ω9, ω9_cube]; exact h0
    linear_combination (ω9 + quadConj (ZMod 3) GF9 ω9) * hsub)
  have hb : b = 0 := (algebraMap (ZMod 3) GF9).injective (((mul_eq_zero.mp (by
    linear_combination hab - hconj : algebraMap (ZMod 3) GF9 b * (ω9 - (2 * ω9 + 2)) =
      0)).resolve_right hne).trans (map_zero _).symm)
  subst hb; simp only [map_zero, zero_mul, add_zero] at hab
  exact ⟨(algebraMap (ZMod 3) GF9).injective (hab.trans (map_zero _).symm), rfl⟩

theorem gf9Enum_bijective :
    Function.Bijective (fun i : Fin 9 ↦ algebraMap (ZMod 3) GF9 ((i.1 % 3 : ℕ) : ZMod 3) +
      algebraMap (ZMod 3) GF9 ((i.1 / 3 : ℕ) : ZMod 3) * ω9) := by
  let _ := Fintype.ofFinite GF9; rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j hij ↦ ?_, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, natCard_gf9]⟩
  obtain ⟨hmod, hdiv⟩ := gf9_one_ω9_linearIndependent _ _ (by
    rw [map_sub, map_sub]; linear_combination hij :
      algebraMap (ZMod 3) GF9 (((i.1 % 3 : ℕ) : ZMod 3) - ((j.1 % 3 : ℕ) : ZMod 3)) +
        algebraMap (ZMod 3) GF9 (((i.1 / 3 : ℕ) : ZMod 3) - ((j.1 / 3 : ℕ) : ZMod 3)) * ω9 = 0)
  have hm := congrArg ZMod.val (sub_eq_zero.mp hmod)
  have hd := congrArg ZMod.val (sub_eq_zero.mp hdiv)
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)),
    Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))] at hm
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i.1 / 3 < 3),
    Nat.mod_eq_of_lt (by omega : j.1 / 3 < 3)] at hd
  ext; omega

/-- Canonical enumeration `Fin 9 ≃ GF9` given by `i ↦ (i % 3) + (i / 3) * ω_9`. -/
noncomputable def gf9Enum : Fin 9 ≃ GF9 :=
  Equiv.ofBijective (fun i : Fin 9 ↦ algebraMap (ZMod 3) GF9 ((i.1 % 3 : ℕ) : ZMod 3) +
    algebraMap (ZMod 3) GF9 ((i.1 / 3 : ℕ) : ZMod 3) * ω9) gf9Enum_bijective

@[simp]
theorem gf9Enum_apply (i : Fin 9) :
    gf9Enum i = algebraMap (ZMod 3) GF9 ((i.1 % 3 : ℕ) : ZMod 3) +
      algebraMap (ZMod 3) GF9 ((i.1 / 3 : ℕ) : ZMod 3) * ω9 := by rfl

private lemma ω9_ne_one : ω9 ≠ 1 :=
  fun h ↦ one_ne_zero (gf9_one_ω9_linearIndependent (-1) 1 (by simp [h])).2

private lemma ω9_pow_ne_one {r : ℕ} (h1 : 1 ≤ r) (h7 : r ≤ 7) : ω9 ^ r ≠ 1 := by
  have h2 : ω9 ^ 2 ≠ 1 := fun h ↦ ω9_ne_zero ((mul_eq_zero.mp (by
    linear_combination h - ω9_sq : (2 : GF9) * ω9 = 0)).resolve_left two_ne_zero_gf9)
  have h3 : ω9 ^ 3 ≠ 1 := fun h ↦ ω9_ne_zero (eq_zero_of_pow_eq_zero (n := 2)
    (by linear_combination ω9_sq - ω9_cube + h))
  have h8 : ω9 ^ 8 = 1 := by rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, ω9_pow_four]; norm_num
  interval_cases r <;> first | simpa using ω9_ne_one | exact h2 | exact h3 |
    exact fun h ↦ one_ne_zero (by linear_combination three_eq_zero_gf9 + h - ω9_pow_four) |
    exact fun h ↦ h3 (by linear_combination -ω9 ^ 3 * h + h8) |
    exact fun h ↦ h2 (by linear_combination -ω9 ^ 2 * h + h8) |
    exact fun h ↦ ω9_ne_one (by linear_combination -ω9 * h + h8)

/-- Sum of `m`-th powers over `GF9`: `∑ i : Fin 9, (gf9Enum i) ^ m` equals `2` when `0 < m` and
`8 ∣ m`, and `0` otherwise. -/
theorem sum_gf9_pow (m : ℕ) :
    ∑ i : Fin 9, (gf9Enum i) ^ m = if 0 < m ∧ 8 ∣ m then (2 : GF9) else 0 := by
  let _ := Fintype.ofFinite GF9
  have hcard : Fintype.card GF9 = 9 := by rw [← Nat.card_eq_fintype_card, natCard_gf9]
  have hsum_one : ∑ _i : Fin 9, (1 : GF9) = 0 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linear_combination 3 * three_eq_zero_gf9
  by_cases hm0 : m = 0
  · subst hm0; simp [hsum_one]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hpow8 : ∀ x : GF9, x ≠ 0 → x ^ m = x ^ (m % 8) := fun x hx ↦ by
      have hx8 : x ^ 8 = 1 := by simpa [hcard] using FiniteField.pow_card_sub_one_eq_one x hx
      nth_rw 1 [← Nat.div_add_mod m 8]; rw [pow_add, pow_mul, hx8, one_pow, one_mul]
    by_cases hdvd : 8 ∣ m
    · have hterm : ∀ i : Fin 9, (gf9Enum i) ^ m = (1 : GF9) - if i = 0 then 1 else 0 := fun i ↦ by
        by_cases hi : i = 0
        · subst hi; simp [gf9Enum_apply, zero_pow hm0]
        · rw [hpow8 _ fun h0 ↦ hi (gf9Enum.injective (h0.trans (by simp [gf9Enum_apply]))),
            Nat.mod_eq_zero_of_dvd hdvd, pow_zero]; simp [hi]
      simp_rw [hterm]; rw [Finset.sum_sub_distrib, hsum_one, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_univ 0)).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h ⟨hmpos, hdvd⟩).elim)]
      linear_combination -three_eq_zero_gf9
    · have hmod_ne : m % 8 ≠ 0 := fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h)
      have hlt_zero : ∑ i : Fin 9, (gf9Enum i) ^ (m % 8) = 0 := by
        rw [Fintype.sum_equiv gf9Enum _ (fun x ↦ x ^ (m % 8)) fun _ ↦ rfl]
        have hsum : ∑ x : GF9, x ^ (m % 8) = ω9 ^ (m % 8) * ∑ x : GF9, x ^ (m % 8) := by
          calc ∑ x : GF9, x ^ (m % 8) = ∑ x : GF9, (Equiv.mulLeft₀ ω9 ω9_ne_zero x) ^ (m % 8) :=
              (Fintype.sum_equiv (Equiv.mulLeft₀ ω9 ω9_ne_zero) _ _ fun _ ↦ rfl).symm
            _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by simp [mul_pow]
        exact (mul_eq_zero.mp (by linear_combination -hsum : (ω9 ^ (m % 8) - 1) * _ =
          0)).resolve_left (sub_ne_zero.mpr (ω9_pow_ne_one (Nat.pos_of_ne_zero hmod_ne) (by omega)))
      simp_rw [show ∀ i : Fin 9, (gf9Enum i) ^ m = (gf9Enum i) ^ (m % 8) from fun i ↦
        if h0 : gf9Enum i = 0 then by simp [h0, zero_pow hm0, zero_pow hmod_ne] else hpow8 _ h0]
      rw [hlt_zero, ite_eq_right_iff.mpr fun h ↦ (hdvd h.2).elim]

end GF9Field

/-! ### 2. Twisted-Pair Symplectic Subspace Construction -/

section TwistedPair

private lemma finrank_map_of_inj {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Injective f) (p : Submodule R M) :
    Module.finrank R (p.map f) = Module.finrank R p :=
  (Submodule.equivMapOfInjective f hf p).symm.finrank_eq

private lemma hermitianDual_finrank {p : ℕ} (S : Submodule GF9 (Fin p → GF9)) :
    Module.finrank GF9 S + Module.finrank GF9 (hermitianDual (ZMod 3) GF9 S) = p := by
  rw [hermitianDual_def]
  simpa using RingEquiv.finrank_add_finrank_galoisDual (quadConj (ZMod 3) GF9).toRingEquiv S

private lemma hermitianInner_add_right' {J : Type*} [Fintype J] (u v₁ v₂ : J → GF9) :
    hermitianInner (ZMod 3) GF9 u (v₁ + v₂) =
      hermitianInner (ZMod 3) GF9 u v₁ + hermitianInner (ZMod 3) GF9 u v₂ := by
  simp only [hermitianInner_def, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

private lemma hermitianInner_smul_right' {J : Type*} [Fintype J] (c : GF9) (u v : J → GF9) :
    hermitianInner (ZMod 3) GF9 u (c • v) =
      quadConj (ZMod 3) GF9 c * hermitianInner (ZMod 3) GF9 u v := by
  simp only [hermitianInner_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hermitianInner_symm' {J : Type*} [Fintype J] (u v : J → GF9) :
    hermitianInner (ZMod 3) GF9 v u = quadConj (ZMod 3) GF9 (hermitianInner (ZMod 3) GF9 u v) := by
  simp only [hermitianInner_def, map_sum, map_mul, quadConj_quadConj (ZMod 3) GF9 finrank_gf9]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma gf9_pair_det_solve {a1 b1 a2 b2 c1 c2 : GF9}
    (h1 : a1 * c1 + b1 * c2 = 0) (h2 : a2 * c1 + b2 * c2 = 0) (hdet : a1 * b2 - a2 * b1 ≠ 0) :
    c1 = 0 ∧ c2 = 0 :=
  ⟨(mul_eq_zero.mp (by linear_combination b2 * h1 - b1 * h2 :
      (a1 * b2 - a2 * b1) * c1 = 0)).resolve_left hdet,
   (mul_eq_zero.mp (by linear_combination -a2 * h1 + a1 * h2 :
      (a1 * b2 - a2 * b1) * c2 = 0)).resolve_left hdet⟩

private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) (f : Fin (2 * m) → α) :
    ∑ k : Fin (2 * m), f k =
      ∑ i : Fin m, (f ⟨2 * i.1, by omega⟩ + f ⟨2 * i.1 + 1, by omega⟩) := by
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    { toFun := fun ⟨i, b⟩ ↦ ⟨2 * i.1 + b.1, by omega⟩
      invFun := fun k ↦ (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨i, b⟩ ↦ Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
  rw [← Fintype.sum_equiv e _ f fun _ ↦ rfl, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_two]; congr 1

private lemma sum_twistedPair {α : Type*} [AddCommMonoid α] (p t : ℕ) (f : Fin (2 * p + t) → α) :
    ∑ k : Fin (2 * p + t), f k =
      (∑ i : Fin p, (f ⟨2 * i.1, by omega⟩ + f ⟨2 * i.1 + 1, by omega⟩)) +
        ∑ j : Fin t, f ⟨2 * p + j.1, by omega⟩ := by
  rw [Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (by simpa using sum_fin_two_mul p (fun x ↦ f (Fin.castAdd t x)))
    (Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by simp)))

private lemma finrank_restrictScalars_gf9 {V : Type*} [AddCommGroup V] [Module GF9 V]
    [Module (ZMod 3) V] [IsScalarTower (ZMod 3) GF9 V] [FiniteDimensional GF9 V]
    (S : Submodule GF9 V) :
    Module.finrank (ZMod 3) (S.restrictScalars (ZMod 3)) = 2 * Module.finrank GF9 S := by
  let b := Module.finBasis GF9 S
  let e : S.restrictScalars (ZMod 3) ≃ₗ[ZMod 3] (Fin (Module.finrank GF9 S) → GF9) :=
    { toFun := fun x ↦ b.equivFun ⟨x.1, x.2⟩
      invFun := fun y ↦ ⟨(b.equivFun.symm y).1, (b.equivFun.symm y).2⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (congrArg Subtype.val (b.equivFun.left_inv ⟨x, hx⟩))
      right_inv := fun y ↦ b.equivFun.right_inv y
      map_add' := fun x y ↦ by
        have h : (⟨(x + y).1, (x + y).2⟩ : S) = ⟨x.1, x.2⟩ + ⟨y.1, y.2⟩ := rfl
        exact (congrArg b.equivFun h).trans (b.equivFun.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩)
      map_smul' := fun c x ↦ by
        have h : (⟨(c • x).1, (c • x).2⟩ : S) = (algebraMap (ZMod 3) GF9 c) • ⟨x.1, x.2⟩ :=
          Subtype.ext (algebraMap_smul GF9 c x.1).symm
        rw [congrArg b.equivFun h, b.equivFun.map_smul]; ext i; simp [Algebra.smul_def] }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, finrank_gf9, mul_comm]

private noncomputable def twistEmbed (p t : ℕ) : (Fin p → GF9) →ₗ[GF9] (Fin (2 * p + t) → GF9) where
  toFun a k := if h : k.1 < 2 * p then
    if k.1 % 2 = 0 then a ⟨k.1 / 2, by omega⟩ else ω9 * a ⟨k.1 / 2, by omega⟩ else 0
  map_add' _ _ := by
    ext k; by_cases h1 : k.1 < 2 * p
    · by_cases h2 : k.1 % 2 = 0 <;> simp [h1, h2, mul_add]
    · simp [h1]
  map_smul' _ _ := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private lemma twistEmbed_apply (p t : ℕ) (a : Fin p → GF9) (k : Fin (2 * p + t)) :
    twistEmbed p t a k = if h : k.1 < 2 * p then
      if k.1 % 2 = 0 then a ⟨k.1 / 2, by omega⟩ else ω9 * a ⟨k.1 / 2, by omega⟩ else 0 := rfl

private lemma twistEmbed_even (p t : ℕ) (a : Fin p → GF9) (i : Fin p) :
    twistEmbed p t a ⟨2 * i.1, by omega⟩ = a i := by
  rw [twistEmbed_apply]; split_ifs with h1 h2
  · exact congrArg a (Fin.ext (by dsimp; omega))
  · change (2 * i.1) % 2 ≠ 0 at h2; omega
  · change ¬ (2 * i.1 < 2 * p) at h1; omega

private lemma twistEmbed_odd (p t : ℕ) (a : Fin p → GF9) (i : Fin p) :
    twistEmbed p t a ⟨2 * i.1 + 1, by omega⟩ = ω9 * a i := by
  rw [twistEmbed_apply]; split_ifs with h1 h2
  · change (2 * i.1 + 1) % 2 = 0 at h2; omega
  · exact congrArg (ω9 * a ·) (Fin.ext (by dsimp; omega))
  · change ¬ (2 * i.1 + 1 < 2 * p) at h1; omega

private lemma twistEmbed_tail (p t : ℕ) (a : Fin p → GF9) (j : Fin t) :
    twistEmbed p t a ⟨2 * p + j.1, by omega⟩ = 0 := by
  rw [twistEmbed_apply]; split_ifs with h1 <;>
    first | (change 2 * p + j.1 < 2 * p at h1; omega) | rfl

private noncomputable def padPair (p t : ℕ) (b : Fin p → GF9) (e : Fin t → GF9) :
    Fin (2 * p + t) → GF9 := fun k ↦
  if h : k.1 < 2 * p then if k.1 % 2 = 0 then b ⟨k.1 / 2, by omega⟩ else 0
  else e ⟨k.1 - 2 * p, by omega⟩

private lemma padPair_even (p t : ℕ) (b : Fin p → GF9) (e : Fin t → GF9) (i : Fin p) :
    padPair p t b e ⟨2 * i.1, by omega⟩ = b i := by
  dsimp only [padPair]; split_ifs with h1 h2
  · exact congrArg b (Fin.ext (by dsimp; omega))
  · change (2 * i.1) % 2 ≠ 0 at h2; omega
  · change ¬ (2 * i.1 < 2 * p) at h1; omega

private lemma padPair_odd (p t : ℕ) (b : Fin p → GF9) (e : Fin t → GF9) (i : Fin p) :
    padPair p t b e ⟨2 * i.1 + 1, by omega⟩ = 0 := by
  dsimp only [padPair]; split_ifs with h1 h2
  · change (2 * i.1 + 1) % 2 = 0 at h2; omega
  · rfl
  · change ¬ (2 * i.1 + 1 < 2 * p) at h1; omega

private lemma padPair_tail (p t : ℕ) (b : Fin p → GF9) (e : Fin t → GF9) (j : Fin t) :
    padPair p t b e ⟨2 * p + j.1, by omega⟩ = e j := by
  dsimp only [padPair]; split_ifs with h1 <;> first
    | (change 2 * p + j.1 < 2 * p at h1; omega) | exact congrArg e (Fin.ext (by dsimp; omega))

private lemma padPair_comb (p t : ℕ) (c1 c2 : GF9) (b1 b2 : Fin p → GF9) (e1 e2 : Fin t → GF9) :
    c1 • padPair p t b1 e1 + c2 • padPair p t b2 e2 =
      padPair p t (c1 • b1 + c2 • b2) (c1 • e1 + c2 • e2) := by
  ext k; dsimp [padPair]; split_ifs <;> simp

private lemma hermitianInner_twistEmbed (p t : ℕ) (a a' : Fin p → GF9) :
    hermitianInner (ZMod 3) GF9 (twistEmbed p t a) (twistEmbed p t a') = 0 := by
  rw [hermitianInner_def, sum_twistedPair]
  have hp : ∀ i : Fin p, twistEmbed p t a ⟨2 * i.1, by omega⟩ *
      quadConj (ZMod 3) GF9 (twistEmbed p t a' ⟨2 * i.1, by omega⟩) +
      twistEmbed p t a ⟨2 * i.1 + 1, by omega⟩ *
      quadConj (ZMod 3) GF9 (twistEmbed p t a' ⟨2 * i.1 + 1, by omega⟩) = 0 := fun i ↦ by
    rw [twistEmbed_even, twistEmbed_odd, twistEmbed_even, twistEmbed_odd, map_mul]
    rw [show a i * quadConj (ZMod 3) GF9 (a' i) +
        ω9 * a i * (quadConj (ZMod 3) GF9 ω9 * quadConj (ZMod 3) GF9 (a' i)) =
        (a i * quadConj (ZMod 3) GF9 (a' i)) * (1 + ω9 * quadConj (ZMod 3) GF9 ω9) by ring,
      ω9_mul_quadConj_ω9, add_neg_cancel, mul_zero]
  simp [hp, twistEmbed_tail]

private lemma hermitianInner_twistEmbed_padPair (p t : ℕ) (a b : Fin p → GF9) (e : Fin t → GF9) :
    hermitianInner (ZMod 3) GF9 (twistEmbed p t a) (padPair p t b e) =
      hermitianInner (ZMod 3) GF9 a b := by
  rw [hermitianInner_def, hermitianInner_def, sum_twistedPair]
  have hp : ∀ i : Fin p, twistEmbed p t a ⟨2 * i.1, by omega⟩ *
      quadConj (ZMod 3) GF9 (padPair p t b e ⟨2 * i.1, by omega⟩) +
      twistEmbed p t a ⟨2 * i.1 + 1, by omega⟩ *
      quadConj (ZMod 3) GF9 (padPair p t b e ⟨2 * i.1 + 1, by omega⟩) =
      a i * quadConj (ZMod 3) GF9 (b i) := fun i ↦ by
    rw [twistEmbed_even, padPair_even, padPair_odd, map_zero, mul_zero, add_zero]
  simp [hp, twistEmbed_tail]

private lemma hermitianInner_padPair (p t : ℕ) (b b' : Fin p → GF9) (e e' : Fin t → GF9) :
    hermitianInner (ZMod 3) GF9 (padPair p t b e) (padPair p t b' e') =
      hermitianInner (ZMod 3) GF9 b b' + hermitianInner (ZMod 3) GF9 e e' := by
  rw [hermitianInner_def, hermitianInner_def, hermitianInner_def, sum_twistedPair]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by
    rw [padPair_even, padPair_even, padPair_odd, padPair_odd, zero_mul, add_zero])
    (Finset.sum_congr rfl fun j _ ↦ by rw [padPair_tail, padPair_tail])

private lemma hammingNorm_twistedPair_ge (p t : ℕ) (a b : Fin p → GF9) (e : Fin t → GF9) :
    hammingNorm b + hammingNorm e ≤ hammingNorm (twistEmbed p t a + padPair p t b e) := by
  classical
  let w := twistEmbed p t a + padPair p t b e
  rw [show hammingNorm w = (∑ i : Fin p, ((if w ⟨2 * i.1, by omega⟩ ≠ 0 then 1 else 0) +
      (if w ⟨2 * i.1 + 1, by omega⟩ ≠ 0 then 1 else 0))) +
      hammingNorm (fun j : Fin t ↦ w ⟨2 * p + j.1, by omega⟩) from
    by simp only [hammingNorm, Finset.card_filter]; exact sum_twistedPair p t _]
  refine Nat.add_le_add ?_ (le_of_eq (by congr 1; ext j; simp [w, twistEmbed_tail, padPair_tail]))
  simp only [hammingNorm, Finset.card_filter]; refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hbi : b i = 0
  · simp [hbi]
  · simp only [ne_eq, hbi, not_false_eq_true, ↓reduceIte]
    by_cases hai : a i = 0
    · simp [w, twistEmbed_even, padPair_even, hai, hbi]
    · simp [show w ⟨2 * i.1 + 1, by omega⟩ ≠ 0 from by
        simp [w, twistEmbed_odd, padPair_odd, mul_ne_zero ω9_ne_zero hai]]

/-- **Twisted-Pair Symplectic Subspace Construction**: constructs `S ≤ SymplecticSpace (ZMod 3)
(Fin (2 * p + t))` with radical dimension `2 * (p - 2)`, total dimension
`2 * (p - 2) + 2 * (t + 2)`, entanglement-assisted distance at least `dB + dE`, and tightness
witness preservation. -/
theorem exists_twistedPair_symplecticSubspace
    (p t : ℕ) (b1 b2 : Fin p → GF9) (e1 e2 : Fin t → GF9) (dB dE : ℕ) (hdB : 0 < dB)
    (hb : ∀ c1 c2 : GF9, (c1 ≠ 0 ∨ c2 ≠ 0) → dB ≤ hammingNorm (c1 • b1 + c2 • b2))
    (he : ∀ c1 c2 : GF9, (c1 ≠ 0 ∨ c2 ≠ 0) → dE ≤ hammingNorm (c1 • e1 + c2 • e2))
    (hdet :
      let g00 := hermitianInner (ZMod 3) GF9 b1 b1 + hermitianInner (ZMod 3) GF9 e1 e1
      let g01 := hermitianInner (ZMod 3) GF9 b1 b2 + hermitianInner (ZMod 3) GF9 e1 e2
      let g10 := hermitianInner (ZMod 3) GF9 b2 b1 + hermitianInner (ZMod 3) GF9 e2 e1
      let g11 := hermitianInner (ZMod 3) GF9 b2 b2 + hermitianInner (ZMod 3) GF9 e2 e2
      g00 * g11 - g01 * g10 ≠ 0) :
    ∃ S : Submodule (ZMod 3) (SymplecticSpace (ZMod 3) (Fin (2 * p + t))),
      Module.finrank (ZMod 3) (symplecticRadical S) = 2 * (p - 2) ∧
      Module.finrank (ZMod 3) S = 2 * (p - 2) + 2 * (t + 2) ∧
      (∀ w ∈ symplecticDual S, w ∉ symplecticRadical S → dB + dE ≤ symplecticWeight w) ∧
      (∀ c01 c02 : GF9, (c01 ≠ 0 ∨ c02 ≠ 0) →
        hammingNorm (c01 • b1 + c02 • b2) = dB →
        hammingNorm (c01 • e1 + c02 • e2) = dE →
        ∃ w₀ ∈ symplecticDual S, w₀ ∉ symplecticRadical S ∧ symplecticWeight w₀ = dB + dE) := by
  classical
  dsimp only at hdet
  set g00 := hermitianInner (ZMod 3) GF9 b1 b1 + hermitianInner (ZMod 3) GF9 e1 e1
  set g01 := hermitianInner (ZMod 3) GF9 b1 b2 + hermitianInner (ZMod 3) GF9 e1 e2
  set g10 := hermitianInner (ZMod 3) GF9 b2 b1 + hermitianInner (ZMod 3) GF9 e2 e1
  set g11 := hermitianInner (ZMod 3) GF9 b2 b2 + hermitianInner (ZMod 3) GF9 e2 e2
  have hb_li : LinearIndependent GF9 ![b1, b2] := LinearIndependent.pair_iff.mpr fun c1 c2 hc ↦
    by_contra fun hne ↦ absurd (lt_of_lt_of_le hdB (hb c1 c2 (not_and_or.mp hne)))
      (by rw [hc, hammingNorm_zero]; exact lt_irrefl 0)
  let B := Submodule.span GF9 (Set.range ![b1, b2]); let A := hermitianDual (ZMod 3) GF9 B
  have hdimB : Module.finrank GF9 B = 2 := by rw [finrank_span_eq_card hb_li, Fintype.card_fin]
  have h2p : 2 ≤ p := by
    have h := Submodule.finrank_le B
    rwa [hdimB, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  have hdimA : Module.finrank GF9 A = p - 2 := by
    have h := hermitianDual_finrank B
    change Module.finrank GF9 B + Module.finrank GF9 A = p at h; rw [hdimB] at h; omega
  let S_I : Submodule GF9 (Fin (2 * p + t) → GF9) := A.map (twistEmbed p t)
  have htwist_inj : Function.Injective (twistEmbed p t) := fun _ _ h ↦ by
    ext i; simpa [twistEmbed_even] using congrFun h ⟨2 * i.1, by omega⟩
  have hdimSI : Module.finrank GF9 S_I = p - 2 :=
    (finrank_map_of_inj (twistEmbed p t) htwist_inj A).trans hdimA
  let v1 := padPair p t b1 e1; let v2 := padPair p t b2 e2
  let V12 : Submodule GF9 (Fin (2 * p + t) → GF9) := Submodule.span GF9 (Set.range ![v1, v2])
  have hv_li : LinearIndependent GF9 ![v1, v2] := LinearIndependent.pair_iff.mpr fun c1 c2 hc ↦
    LinearIndependent.pair_iff.mp hb_li c1 c2
      (by ext i; simpa [v1, v2, padPair_even] using congrFun hc ⟨2 * i.1, by omega⟩)
  have hdimV12 : Module.finrank GF9 V12 = 2 := by rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  have hdisj : Disjoint S_I V12 := Submodule.disjoint_def.mpr fun w hwSI hwV ↦ by
    obtain ⟨a, _, rfl⟩ := Submodule.mem_map.mp hwSI
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun GF9 |>.mp hwV
    rw [show a = 0 from funext fun i ↦ by
      have hi := congrFun hc ⟨2 * i.1 + 1, by omega⟩
      simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, v1, v2, padPair_odd, mul_zero, add_zero,
        twistEmbed_odd] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left ω9_ne_zero, map_zero]
  let D := S_I ⊔ V12
  have hdimD : Module.finrank GF9 D = p := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S_I V12
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hdimSI, hdimV12] at h
    dsimp only [D]; omega
  have hSI_orth_D : S_I ≤ hermitianDual (ZMod 3) GF9 D := by
    rintro _ ⟨a, haA, rfl⟩; rw [mem_hermitianDual_iff]; intro y hyD
    obtain ⟨y₀, hy₀, yv, hyV, rfl⟩ := Submodule.mem_sup.mp hyD
    obtain ⟨a₀, _, rfl⟩ := Submodule.mem_map.mp hy₀
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun GF9 |>.mp hyV
    have hpair : ∀ b ∈ B, ∀ e,
        hermitianInner (ZMod 3) GF9 (twistEmbed p t a) (padPair p t b e) = 0 := fun b hb e ↦ by
      rw [hermitianInner_twistEmbed_padPair, hermitianInner_symm',
        (mem_hermitianDual_iff (ZMod 3) GF9 B a).mp haA b hb, map_zero]
    rw [hermitianInner_symm', map_eq_zero_iff _ (quadConj (ZMod 3) GF9).injective,
      hermitianInner_add_right', hermitianInner_twistEmbed, zero_add, Fin.sum_univ_two,
      hermitianInner_add_right', hermitianInner_smul_right', hermitianInner_smul_right']
    simp [v1, v2, hpair b1 (Submodule.subset_span ⟨0, rfl⟩) e1,
      hpair b2 (Submodule.subset_span ⟨1, rfl⟩) e2]
  have hradD : hermitianRadical (ZMod 3) GF9 D = S_I := by
    apply le_antisymm
    · intro w hw; obtain ⟨hwD, hwDual⟩ := (mem_hermitianRadical_iff (ZMod 3) GF9 D w).mp hw
      obtain ⟨w₀, hw₀, wv, hwV, rfl⟩ := Submodule.mem_sup.mp hwD
      obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun GF9 |>.mp hwV
      have hrow : ∀ (vi : Fin (2 * p + t) → GF9) (bi : Fin p → GF9) (ei : Fin t → GF9),
          vi ∈ D → vi = padPair p t bi ei →
          (hermitianInner (ZMod 3) GF9 bi b1 + hermitianInner (ZMod 3) GF9 ei e1) *
              quadConj (ZMod 3) GF9 (c 0) +
            (hermitianInner (ZMod 3) GF9 bi b2 + hermitianInner (ZMod 3) GF9 ei e2) *
              quadConj (ZMod 3) GF9 (c 1) = 0 := fun vi bi ei hm hvi ↦ by
        have h := (mem_hermitianDual_iff (ZMod 3) GF9 D _).mp hwDual vi hm
        have h0 := (mem_hermitianDual_iff (ZMod 3) GF9 D w₀).mp (hSI_orth_D hw₀) vi hm
        rw [hermitianInner_add_right', h0, zero_add, Fin.sum_univ_two] at h
        simp only [hermitianInner_add_right', hermitianInner_smul_right', hvi,
          hermitianInner_padPair,
          Matrix.cons_val_zero, Matrix.cons_val_one, v1, v2] at h; linear_combination h
      obtain ⟨hc0', hc1'⟩ := gf9_pair_det_solve
        (hrow v1 b1 e1 (Submodule.mem_sup_right (Submodule.subset_span ⟨0, rfl⟩)) rfl)
        (hrow v2 b2 e2 (Submodule.mem_sup_right (Submodule.subset_span ⟨1, rfl⟩)) rfl)
        (by rw [mul_comm g10 g01]; exact hdet)
      have hc0 := (quadConj (ZMod 3) GF9).injective (hc0'.trans (map_zero _).symm)
      have hc1 := (quadConj (ZMod 3) GF9).injective (hc1'.trans (map_zero _).symm)
      simpa [Fin.sum_univ_two, hc0, hc1] using hw₀
    · rw [hermitianRadical_def]; exact le_inf (fun _ hx ↦ Submodule.mem_sup_left hx) hSI_orth_D
  let eJ := phiLinearEquiv (ZMod 3) GF9 finrank_gf9 ω9_sq_sub_quadConj_sq_ne_zero (Fin (2 * p + t))
  let S : Submodule (ZMod 3) (SymplecticSpace (ZMod 3) (Fin (2 * p + t))) :=
    ((hermitianDual (ZMod 3) GF9 D).restrictScalars (ZMod 3)).comap eJ.toLinearMap
  have hS_map : S.map eJ.toLinearMap = (hermitianDual (ZMod 3) GF9 D).restrictScalars (ZMod 3) :=
    Submodule.map_comap_eq_of_surjective eJ.surjective _
  have hS_dual_map : (symplecticDual S).map eJ.toLinearMap = D.restrictScalars (ZMod 3) := by
    rw [map_symplecticDual_phiLinearEquiv (ZMod 3) GF9 finrank_gf9 ω9_sq_sub_quadConj_sq_ne_zero S,
      hS_map, ← hermitianDual_eq_additiveAltDual (ZMod 3) GF9 ω9_sq_sub_quadConj_sq_ne_zero
      (hermitianDual (ZMod 3) GF9 D), hermitianDual_def, hermitianDual_def]
    congr 1
    exact RingEquiv.galoisDual_galoisDual (quadConj (ZMod 3) GF9).toRingEquiv
      (quadConj_quadConj (ZMod 3) GF9 finrank_gf9) D
  have hS_rad_map : (symplecticRadical S).map eJ.toLinearMap = S_I.restrictScalars (ZMod 3) := by
    rw [symplecticRadical_def, Submodule.map_inf _ eJ.injective, hS_map, hS_dual_map]
    change ((hermitianDual (ZMod 3) GF9 D ⊓ D).restrictScalars (ZMod 3)) = _
    rw [inf_comm, ← hermitianRadical_def, hradD]
  have hl : Module.finrank (ZMod 3) (symplecticRadical S) = 2 * (p - 2) := by
    rw [← LinearEquiv.finrank_map_eq eJ _, hS_rad_map, finrank_restrictScalars_gf9, hdimSI]
  have hdimS : Module.finrank (ZMod 3) S = 2 * (p - 2) + 2 * (t + 2) := by
    have h := hermitianDual_finrank D; rw [hdimD] at h
    rw [← LinearEquiv.finrank_map_eq eJ S, hS_map, finrank_restrictScalars_gf9]; omega
  refine ⟨S, hl, hdimS, fun w hw_dual hw_not_rad ↦ ?_, fun c01 c02 hc_ne hwb hwe ↦ ?_⟩
  · have hw_D : eJ w ∈ D := by
      change eJ w ∈ D.restrictScalars (ZMod 3); rw [← hS_dual_map]; exact ⟨w, hw_dual, rfl⟩
    have hw_not_SI : eJ w ∉ S_I := fun hmem ↦ hw_not_rad (by
      obtain ⟨y, hy, hyw⟩ := show eJ w ∈ (symplecticRadical S).map eJ.toLinearMap by
        rw [hS_rad_map]; exact hmem
      exact eJ.injective hyw ▸ hy)
    obtain ⟨w₀, hw₀, wv, hwV, hw_eq⟩ := Submodule.mem_sup.mp hw_D
    obtain ⟨a, haA, rfl⟩ := Submodule.mem_map.mp hw₀
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun GF9 |>.mp hwV
    have hc_ne : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra! h0; apply hw_not_SI
      rw [← hw_eq, show wv = 0 by rw [← hc]; simp [h0.1, h0.2], add_zero]
      exact Submodule.mem_map.mpr ⟨a, haA, rfl⟩
    have hw_pad : wv = padPair p t (c 0 • b1 + c 1 • b2) (c 0 • e1 + c 1 • e2) := by
      rw [← hc, Fin.sum_univ_two]; exact padPair_comb p t (c 0) (c 1) b1 b2 e1 e2
    rw [← hammingNorm_phiMap (ZMod 3) GF9 finrank_gf9 ω9_sq_sub_quadConj_sq_ne_zero w]
    change _ ≤ hammingNorm (eJ w); rw [← hw_eq, hw_pad]
    exact le_trans (Nat.add_le_add (hb (c 0) (c 1) hc_ne) (he (c 0) (c 1) hc_ne))
      (hammingNorm_twistedPair_ge p t a (c 0 • b1 + c 1 • b2) (c 0 • e1 + c 1 • e2))
  · let w_K := padPair p t (c01 • b1 + c02 • b2) (c01 • e1 + c02 • e2)
    have hw_K_eq : w_K = c01 • v1 + c02 • v2 := (padPair_comb p t c01 c02 b1 b2 e1 e2).symm
    have hw_K_V12 : w_K ∈ V12 := hw_K_eq ▸ V12.add_mem
      (V12.smul_mem c01 (Submodule.subset_span ⟨0, rfl⟩))
      (V12.smul_mem c02 (Submodule.subset_span ⟨1, rfl⟩))
    have hw_K_ne : w_K ≠ 0 := fun h0 ↦ by
      have hc0 := LinearIndependent.pair_iff.mp hv_li c01 c02 (hw_K_eq.symm.trans h0)
      rcases hc_ne with h | h <;> [exact h hc0.1; exact h hc0.2]
    let w₀ := eJ.symm w_K
    refine ⟨w₀, ?_, fun hrad ↦ hw_K_ne (Submodule.disjoint_def.mp hdisj w_K (by
      change w_K ∈ S_I.restrictScalars (ZMod 3)
      rw [← eJ.apply_symm_apply w_K, ← hS_rad_map]; exact ⟨w₀, hrad, rfl⟩) hw_K_V12), ?_⟩
    · obtain ⟨y, hy, hyw⟩ := show eJ w₀ ∈ (symplecticDual S).map eJ.toLinearMap by
        rw [eJ.apply_symm_apply, hS_dual_map]; exact Submodule.mem_sup_right hw_K_V12
      exact eJ.injective hyw ▸ hy
    · rw [← hammingNorm_phiMap (ZMod 3) GF9 finrank_gf9 ω9_sq_sub_quadConj_sq_ne_zero w₀]
      change (Finset.univ.filter fun k ↦ eJ w₀ k ≠ 0).card = dB + dE
      rw [eJ.apply_symm_apply, Finset.card_filter, sum_twistedPair p t, ← hwb, ← hwe]
      simp only [hammingNorm, Finset.card_filter, w_K, padPair_even, padPair_odd, padPair_tail,
        ne_eq, not_true_eq_false, ↓reduceIte, add_zero]

private lemma extendSymplecticEbits {F : Type*} [Field F] {n m : ℕ}
    (S : Submodule F (SymplecticSpace F (Fin n))) :
    ∃ S' : Submodule F (SymplecticSpace F (Fin (n + m))),
      Module.finrank F (symplecticRadical S') = Module.finrank F (symplecticRadical S) ∧
      Module.finrank F S' = Module.finrank F S + 2 * m ∧
      (∀ w ∈ symplecticDual S', w ∉ symplecticRadical S' →
        ∃ u ∈ symplecticDual S, u ∉ symplecticRadical S ∧ symplecticWeight w = symplecticWeight u) ∧
      (∀ u ∈ symplecticDual S, u ∉ symplecticRadical S →
        ∃ w ∈ symplecticDual S', w ∉ symplecticRadical S' ∧
          symplecticWeight w = symplecticWeight u) := by
  let res : SymplecticSpace F (Fin (n + m)) →ₗ[F] SymplecticSpace F (Fin n) :=
    { toFun := fun x ↦ (fun i ↦ x.1 ⟨i.1, by omega⟩, fun i ↦ x.2 ⟨i.1, by omega⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let S' := S.comap res
  let pad : SymplecticSpace F (Fin n) →ₗ[F] SymplecticSpace F (Fin (n + m)) :=
    { toFun := fun x ↦ (fun j ↦ if h : j.1 < n then x.1 ⟨j.1, h⟩ else 0,
        fun j ↦ if h : j.1 < n then x.2 ⟨j.1, h⟩ else 0)
      map_add' := fun _ _ ↦ by ext j <;> by_cases h : j.1 < n <;> simp [h]
      map_smul' := fun _ _ ↦ by ext j <;> by_cases h : j.1 < n <;> simp [h] }
  have hpad_inj : Function.Injective pad := fun _ _ hxy ↦ by
    ext i <;> [have h := congrFun (congrArg Prod.fst hxy) ⟨i.1, by omega⟩;
      have h := congrFun (congrArg Prod.snd hxy) ⟨i.1, by omega⟩] <;> simpa [pad, i.2] using h
  have hres_pad : ∀ x, res (pad x) = x := fun x ↦ by ext i <;> simp [res, pad]
  have hinner_pad : ∀ x y, symplecticInner (pad x) y = symplecticInner x (res y) := fun x y ↦ by
    rw [symplecticInner_def, symplecticInner_def, Fin.sum_univ_add,
      Finset.sum_eq_zero (fun (j : Fin m) _ ↦ by simp [pad]), add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [pad, res, (Fin.ext rfl : (⟨i.1, by omega⟩ : Fin (n + m)) = Fin.castAdd m i)]
  have hwt_pad : ∀ x, symplecticWeight (pad x) = symplecticWeight x := fun x ↦ by
    classical
    simp only [symplecticWeight_def, Finset.card_filter, Fin.sum_univ_add]
    rw [Finset.sum_eq_zero (fun (j : Fin m) _ ↦ by simp [pad]), add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [pad]
  have hdual_eq : symplecticDual S' = (symplecticDual S).map pad := by
    ext w; rw [mem_symplecticDual_iff, Submodule.mem_map]; constructor
    · intro hw
      have htail : ∀ j : Fin m, w.1 (Fin.natAdd n j) = 0 ∧ w.2 (Fin.natAdd n j) = 0 := fun j ↦ by
        have hsing : ∀ f : Fin (n + m) → F, (∑ k, f k *
            (Pi.single (Fin.natAdd n j) (1 : F) : Fin (n + m) → F) k) = f (Fin.natAdd n j) :=
          fun f ↦ (Finset.sum_eq_single (Fin.natAdd n j)
            (fun k _ hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero])
            fun h ↦ (h (Finset.mem_univ _)).elim).trans (by simp)
        have he1 := hw (Pi.single (Fin.natAdd n j) 1, 0) (by
          change res _ ∈ S; rw [show res (Pi.single (Fin.natAdd n j) 1, 0) = 0 from
            Prod.ext (funext fun i ↦ Pi.single_eq_of_ne (Fin.ne_of_val_ne
              (by simp; omega)) _) rfl]; exact S.zero_mem)
        have he2 := hw (0, Pi.single (Fin.natAdd n j) 1) (by
          change res _ ∈ S; rw [show res (0, Pi.single (Fin.natAdd n j) 1) = 0 from
            Prod.ext rfl (funext fun i ↦ Pi.single_eq_of_ne (Fin.ne_of_val_ne
              (by simp; omega)) _)]; exact S.zero_mem)
        rw [symplecticInner_def] at he1 he2
        simp only [Pi.zero_apply, mul_zero, sub_zero, zero_sub, Finset.sum_neg_distrib,
          neg_eq_zero, hsing] at he1 he2; exact ⟨he2, he1⟩
      refine ⟨res w, mem_symplecticDual_iff.mpr fun u huS ↦ ?_, ?_⟩
      · have h0 := hw (pad u) (by change res (pad u) ∈ S; rwa [hres_pad])
        rwa [symplecticInner_neg_swap, hinner_pad, neg_eq_zero, symplecticInner_neg_swap,
          neg_eq_zero] at h0
      · ext k <;> by_cases hk : k.1 < n <;> [simp [pad, res, hk];
          simpa [pad, hk, (Fin.ext (by dsimp; omega) : Fin.natAdd n ⟨k.1 - n, by omega⟩ = k)]
            using (htail ⟨k.1 - n, by omega⟩).1.symm; simp [pad, res, hk];
          simpa [pad, hk, (Fin.ext (by dsimp; omega) : Fin.natAdd n ⟨k.1 - n, by omega⟩ = k)]
            using (htail ⟨k.1 - n, by omega⟩).2.symm]
    · rintro ⟨u, hu, rfl⟩ y hy; rw [hinner_pad]; exact mem_symplecticDual_iff.mp hu _ hy
  have hrad_eq : symplecticRadical S' = (symplecticRadical S).map pad := by
    ext w; rw [symplecticRadical_def, Submodule.mem_inf, hdual_eq, Submodule.mem_map,
      Submodule.mem_map]
    exact ⟨fun ⟨hwS', u, hu, hwu⟩ ↦ ⟨u, by
        rw [symplecticRadical_def]; exact ⟨by simpa [S', hres_pad, ← hwu] using hwS', hu⟩, hwu⟩,
      fun ⟨u, hu, hwu⟩ ↦ by
        rw [symplecticRadical_def, Submodule.mem_inf] at hu
        exact ⟨hwu ▸ by change res (pad u) ∈ S; rw [hres_pad]; exact hu.1, u, hu.2, hwu⟩⟩
  have hS'_dim : Module.finrank F S' = Module.finrank F S + 2 * m := by
    have h1 := finrank_add_finrank_symplecticDual S
    have h2 := finrank_add_finrank_symplecticDual S'
    rw [hdual_eq, finrank_map_of_inj pad hpad_inj] at h2
    simp only [Fintype.card_fin] at h1 h2; omega
  refine ⟨S', by rw [hrad_eq, finrank_map_of_inj pad hpad_inj], hS'_dim, fun w hw hnot ↦ ?_,
    fun u hu hnot ↦ ?_⟩
  · rw [hdual_eq, Submodule.mem_map] at hw; obtain ⟨u, hu, rfl⟩ := hw
    exact ⟨u, hu, fun hur ↦ hnot (hrad_eq ▸ Submodule.mem_map.mpr ⟨u, hur, rfl⟩), hwt_pad u⟩
  · refine ⟨pad u, hdual_eq ▸ Submodule.mem_map.mpr ⟨u, hu, rfl⟩, fun hr ↦ ?_, hwt_pad u⟩
    rw [hrad_eq, Submodule.mem_map] at hr; obtain ⟨v, hv, hveq⟩ := hr
    exact hnot (hpad_inj hveq ▸ hv)

/-- Swapped 2×4 matrix for the `[[4, 2, 3]]_9` Hermitian/alternating auxiliary code `E_4`. -/
noncomputable def e4Swapped : Fin 2 → Fin 4 → GF9 := ![![0, 1, 1, ω9], ![1, 0, 1, 1]]

/-- Definitional expansion of `Papers.arxiv_2605_23119.e4Swapped`. -/
theorem e4Swapped_def : e4Swapped = ![![0, 1, 1, ω9], ![1, 0, 1, 1]] := by rfl

private lemma hammingNorm_add_card_zero {α : Type*} [Fintype α] (w : α → GF9) :
    (Finset.univ.filter fun j : α ↦ w j = 0).card + hammingNorm w = Fintype.card α := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j : α ↦ w j = 0)
  rw [Finset.card_univ] at h; simpa [hammingNorm] using h

/-- Hamming weight of the first row `e4Swapped 0`. -/
theorem e4Swapped0_wt : hammingNorm (e4Swapped 0) = 3 := by
  have hsub : (Finset.univ.filter fun j : Fin 4 ↦ e4Swapped 0 j ≠ 0) = {1, 2, 3} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]; fin_cases j <;> simp [e4Swapped, ω9_ne_zero]
  rw [hammingNorm, hsub]; decide

/-- Hermitian self-inner product `(e4Swapped 0, e4Swapped 0)_h = 1`. -/
theorem e4Swapped_gram00 : hermitianInner (ZMod 3) GF9 (e4Swapped 0) (e4Swapped 0) = 1 := by
  rw [hermitianInner_def, Fin.sum_univ_four]; simp [e4Swapped, ω9_mul_quadConj_ω9]

/-- Hermitian inner product `(e4Swapped 0, e4Swapped 1)_h = ω_9 + 1`. -/
theorem e4Swapped_gram01 :
    hermitianInner (ZMod 3) GF9 (e4Swapped 0) (e4Swapped 1) = ω9 + 1 := by
  rw [hermitianInner_def, Fin.sum_univ_four]; simp [e4Swapped]; ring

/-- Hermitian inner product `(e4Swapped 1, e4Swapped 0)_h = 2 * ω_9`. -/
theorem e4Swapped_gram10 :
    hermitianInner (ZMod 3) GF9 (e4Swapped 1) (e4Swapped 0) = 2 * ω9 := by
  rw [hermitianInner_def, Fin.sum_univ_four]; simp [e4Swapped, quadConj_ω9, ω9_cube]
  linear_combination three_eq_zero_gf9

/-- Hermitian self-inner product `(e4Swapped 1, e4Swapped 1)_h = 0`. -/
theorem e4Swapped_gram11 : hermitianInner (ZMod 3) GF9 (e4Swapped 1) (e4Swapped 1) = 0 := by
  rw [hermitianInner_def, Fin.sum_univ_four]; simp [e4Swapped]; linear_combination three_eq_zero_gf9

private lemma pair_cols_card_le_one {r : ℕ} (f : Fin r → GF9 × GF9)
    (hdet : ∀ j1 j2 : Fin r, j1 ≠ j2 → (f j1).1 * (f j2).2 - (f j2).1 * (f j1).2 ≠ 0)
    (c1 c2 : GF9) (hc : c1 ≠ 0 ∨ c2 ≠ 0) :
    (Finset.univ.filter fun j : Fin r ↦ c1 * (f j).1 + c2 * (f j).2 = 0).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun j1 hj1 j2 hj2 ↦ by_contra fun hne ↦ ?_
  have h1 : (f j1).1 * c1 + (f j1).2 * c2 = 0 := by
    have := (Finset.mem_filter.mp hj1).2; linear_combination this
  have h2 : (f j2).1 * c1 + (f j2).2 * c2 = 0 := by
    have := (Finset.mem_filter.mp hj2).2; linear_combination this
  obtain ⟨hc1, hc2⟩ := gf9_pair_det_solve h1 h2 (hdet j1 j2 hne)
  rcases hc with h | h <;> contradiction

/-- Minimum distance `3` of the `GF9`-linear code spanned by `e4Swapped`. -/
theorem e4Swapped_minDist (c1 c2 : GF9) (hc : c1 ≠ 0 ∨ c2 ≠ 0) :
    3 ≤ hammingNorm (c1 • e4Swapped 0 + c2 • e4Swapped 1) := by
  classical
  let w := c1 • e4Swapped 0 + c2 • e4Swapped 1
  let f : Fin 4 → GF9 × GF9 := fun j ↦ (e4Swapped 0 j, e4Swapped 1 j)
  have hdet : ∀ j1 j2 : Fin 4, j1 ≠ j2 → (f j1).1 * (f j2).2 - (f j2).1 * (f j1).2 ≠ 0 :=
    fun j1 j2 hne ↦ by
      fin_cases j1 <;> fin_cases j2 <;> first | exact absurd rfl hne |
        (dsimp [f, e4Swapped]; simp only [mul_one, mul_zero, zero_sub, sub_zero, neg_eq_zero];
          first | exact one_ne_zero | exact ω9_ne_zero | exact sub_ne_zero.mpr ω9_ne_one.symm |
            exact sub_ne_zero.mpr ω9_ne_one)
  have hZ : (Finset.univ.filter fun j : Fin 4 ↦ w j = 0).card ≤ 1 := by
    simpa [w] using pair_cols_card_le_one f hdet c1 c2 hc
  have hsum := hammingNorm_add_card_zero w
  rw [Fintype.card_fin] at hsum; change _ + hammingNorm w = 4 at hsum; change 3 ≤ hammingNorm w
  omega

private noncomputable def affinePts {r : ℕ} (tail : Fin r → GF9 × GF9) : Fin (9 + r) → GF9 × GF9 :=
  fun i ↦ if h : i.1 < 9 then (1, gf9Enum ⟨i.1, h⟩) else tail ⟨i.1 - 9, by omega⟩

private lemma affinePts_lt {r : ℕ} (tail : Fin r → GF9 × GF9) (i : Fin 9) :
    affinePts tail (Fin.castAdd r i) = (1, gf9Enum i) := by simp [affinePts, Fin.is_lt]

private lemma affinePts_ge {r : ℕ} (tail : Fin r → GF9 × GF9) (j : Fin r) :
    affinePts tail (Fin.natAdd 9 j) = tail j := by simp [affinePts]

private lemma pts_affine_dist {r : ℕ} (tail : Fin r → GF9 × GF9)
    (hdet : ∀ j1 j2 : Fin r, j1 ≠ j2 → (tail j1).1 * (tail j2).2 - (tail j2).1 * (tail j1).2 ≠ 0)
    (c1 c2 : GF9) (hc : c1 ≠ 0 ∨ c2 ≠ 0) :
    (9 + r) - 2 ≤ hammingNorm (c1 • (fun i ↦ (affinePts tail i).1) +
      c2 • (fun i ↦ (affinePts tail i).2)) := by
  classical
  let w := c1 • (fun i ↦ (affinePts tail i).1) + c2 • (fun i ↦ (affinePts tail i).2)
  have hw_eq : ∀ i, w i = c1 * (affinePts tail i).1 + c2 * (affinePts tail i).2 :=
    fun i ↦ by simp [w]
  let Z := Finset.univ.filter fun i : Fin (9 + r) ↦ w i = 0
  let Z0 := Z.filter fun i : Fin (9 + r) ↦ i.1 < 9
  let Z1 := Z.filter fun i : Fin (9 + r) ↦ ¬ i.1 < 9
  have hpart := Finset.card_filter_add_card_filter_not (s := Z) (fun i : Fin (9 + r) ↦ i.1 < 9)
  change Z0.card + Z1.card = Z.card at hpart
  have hZ0 : Z0.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
    have hi9 := (Finset.mem_filter.mp hi).2; have hj9 := (Finset.mem_filter.mp hj).2
    have hi0 := hw_eq i ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have hj0 := hw_eq j ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    simp only [affinePts, hi9, hj9, ↓reduceDIte] at hi0 hj0
    by_cases hc2 : c2 = 0
    · subst hc2; exact absurd (by simpa using hi0) (hc.resolve_right (not_not.mpr rfl))
    · have hdiff : c2 * (gf9Enum ⟨i.1, hi9⟩ - gf9Enum ⟨j.1, hj9⟩) = 0 := by
        linear_combination hi0 - hj0
      exact Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) (gf9Enum.injective
        (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hc2))))
  have hZ1 : Z1.card ≤ 1 := (Finset.card_le_card (fun i hi ↦ by
    have hi9 := (Finset.mem_filter.mp hi).2
    have hi0 := hw_eq i ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    let j : Fin r := ⟨i.1 - 9, by omega⟩
    rw [← show Fin.natAdd 9 j = i from Fin.ext (by dsimp [j]; omega)] at hi0 ⊢
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
      simpa [affinePts_ge] using hi0⟩, rfl⟩ : Z1 ⊆ _)).trans
    (Finset.card_image_le.trans (pair_cols_card_le_one tail hdet c1 c2 hc))
  have hsum := hammingNorm_add_card_zero w
  rw [Fintype.card_fin] at hsum; change Z.card + hammingNorm w = 9 + r at hsum
  change (9 + r) - 2 ≤ hammingNorm w; omega

private lemma pts_gram_entry {r : ℕ} (tail : Fin r → GF9 × GF9) (f1 f2 : GF9 × GF9 → GF9)
    (hsum9 : ∑ i : Fin 9, f1 (1, gf9Enum i) * quadConj (ZMod 3) GF9 (f2 (1, gf9Enum i)) = 0) :
    hermitianInner (ZMod 3) GF9 (fun i ↦ f1 (affinePts tail i)) (fun i ↦ f2 (affinePts tail i)) =
      ∑ j : Fin r, f1 (tail j) * quadConj (ZMod 3) GF9 (f2 (tail j)) := by
  rw [hermitianInner_def, Fin.sum_univ_add (a := 9) (b := r)]
  simp only [affinePts_lt, affinePts_ge, hsum9, zero_add]

private lemma pts_tail_gram {r : ℕ} (tail : Fin r → GF9 × GF9) :
    let b1 : Fin (9 + r) → GF9 := fun i ↦ (affinePts tail i).1
    let b2 : Fin (9 + r) → GF9 := fun i ↦ (affinePts tail i).2
    hermitianInner (ZMod 3) GF9 b1 b1 = ∑ j : Fin r, (tail j).1 * quadConj (ZMod 3) GF9 (tail j).1 ∧
    hermitianInner (ZMod 3) GF9 b1 b2 = ∑ j : Fin r, (tail j).1 * quadConj (ZMod 3) GF9 (tail j).2 ∧
    hermitianInner (ZMod 3) GF9 b2 b1 = ∑ j : Fin r, (tail j).2 * quadConj (ZMod 3) GF9 (tail j).1 ∧
    hermitianInner (ZMod 3) GF9 b2 b2 =
      ∑ j : Fin r, (tail j).2 * quadConj (ZMod 3) GF9 (tail j).2 := by
  have hsum3 : ∑ i : Fin 9, quadConj (ZMod 3) GF9 (gf9Enum i) = 0 := by
    simp_rw [quadConj_apply, Nat.card_zmod]; simpa using sum_gf9_pow 3
  have hsum4 : ∑ i : Fin 9, gf9Enum i * quadConj (ZMod 3) GF9 (gf9Enum i) = 0 := by
    have hp : ∀ i : Fin 9, gf9Enum i * quadConj (ZMod 3) GF9 (gf9Enum i) = (gf9Enum i) ^ 4 :=
      fun i ↦ by rw [quadConj_apply, Nat.card_zmod, ← pow_succ']
    simp_rw [hp]; simpa using sum_gf9_pow 4
  exact ⟨pts_gram_entry tail Prod.fst Prod.fst (by simpa using sum_gf9_pow 0),
    pts_gram_entry tail Prod.fst Prod.snd (by simpa using hsum3),
    pts_gram_entry tail Prod.snd Prod.fst (by simpa using sum_gf9_pow 1),
    pts_gram_entry tail Prod.snd Prod.snd hsum4⟩

private lemma sum_gf9Enum_ne_zero : ∑ i : Fin 9, (if gf9Enum i ≠ 0 then (1 : ℕ) else 0) = 8 := by
  classical
  have hsub : ∀ i : Fin 9, (if gf9Enum i ≠ 0 then (1 : ℕ) else 0) = if i ≠ 0 then 1 else 0 :=
    fun i ↦ by
      by_cases hi : i = 0
      · subst hi; simp [gf9Enum_apply]
      · have hne : gf9Enum i ≠ 0 := fun h0 ↦ hi (gf9Enum.injective
          (h0.trans (show (0 : GF9) = gf9Enum 0 by simp [gf9Enum_apply])))
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hne).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hi).elim)]
  simp_rw [hsub]; decide

private lemma pts_snd_wt {r : ℕ} (tail : Fin r → GF9 × GF9) :
    hammingNorm (fun i ↦ (affinePts tail i).2) = 8 + hammingNorm (fun j ↦ (tail j).2) := by
  classical
  simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_add (a := 9) (b := r),
    affinePts_lt, affinePts_ge, sum_gf9Enum_ne_zero]

private noncomputable def tail4Pts : Fin 4 → GF9 × GF9 := ![(0, 1), (1, 0), (1, 1), (1, ω9)]

private lemma tail4Pts_det : ∀ j1 j2 : Fin 4, j1 ≠ j2 →
    (tail4Pts j1).1 * (tail4Pts j2).2 - (tail4Pts j2).1 * (tail4Pts j1).2 ≠ 0 :=
  fun j1 j2 hne ↦ by
    fin_cases j1 <;> fin_cases j2 <;> first | exact absurd rfl hne |
      (dsimp [tail4Pts]; simp only [mul_one, one_mul, zero_mul, mul_zero, zero_sub, sub_zero,
        neg_eq_zero]; first | exact one_ne_zero | exact ω9_ne_zero |
        exact sub_ne_zero.mpr ω9_ne_one.symm | exact sub_ne_zero.mpr ω9_ne_one)

private lemma tail4Pts_snd_wt : hammingNorm (fun j : Fin 4 ↦ (tail4Pts j).2) = 3 := by
  have hsub : (Finset.univ.filter fun j : Fin 4 ↦ (tail4Pts j).2 ≠ 0) = {0, 2, 3} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]; fin_cases j <;> simp [tail4Pts, ω9_ne_zero]
  rw [hammingNorm, hsub]; decide

private lemma tail3_snd_wt : hammingNorm (fun j : Fin 3 ↦ (tail4Pts j.castSucc).2) = 2 := by
  have hsub : (Finset.univ.filter fun j : Fin 3 ↦ (tail4Pts j.castSucc).2 ≠ 0) = {0, 2} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]; fin_cases j <;> simp [tail4Pts]
  rw [hammingNorm, hsub]; decide

/-- Corollary 4.4, Code 2: existence of a `[[26, 2, 11; 2]]_3` symplectic subspace. -/
theorem exists_cor44_26_symplectic :
    ∃ S : Submodule (ZMod 3) (SymplecticSpace (ZMod 3) (Fin 26)),
      Module.finrank (ZMod 3) (symplecticRadical S) = 22 ∧
      Module.finrank (ZMod 3) S = 26 ∧
      (∀ w ∈ symplecticDual S, w ∉ symplecticRadical S → 11 ≤ symplecticWeight w) ∧
      (∃ w₀ ∈ symplecticDual S, w₀ ∉ symplecticRadical S ∧ symplecticWeight w₀ = 11) := by
  let b1 : Fin 13 → GF9 := fun i ↦ (affinePts tail4Pts i).1
  let b2 : Fin 13 → GF9 := fun i ↦ (affinePts tail4Pts i).2
  let e0 : Fin 0 → GF9 := Fin.elim0
  obtain ⟨hg00, hg01, hg10, _⟩ := pts_tail_gram tail4Pts
  have hdet :
      (hermitianInner (ZMod 3) GF9 b1 b1 + hermitianInner (ZMod 3) GF9 e0 e0) *
        (hermitianInner (ZMod 3) GF9 b2 b2 + hermitianInner (ZMod 3) GF9 e0 e0) -
      (hermitianInner (ZMod 3) GF9 b1 b2 + hermitianInner (ZMod 3) GF9 e0 e0) *
        (hermitianInner (ZMod 3) GF9 b2 b1 + hermitianInner (ZMod 3) GF9 e0 e0) ≠ 0 := by
    rw [show hermitianInner (ZMod 3) GF9 e0 e0 = 0 from by simp [hermitianInner_def],
      show hermitianInner (ZMod 3) GF9 b1 b1 = 0 from by
        rw [hg00, Fin.sum_univ_four]; simp [tail4Pts]; linear_combination three_eq_zero_gf9,
      show hermitianInner (ZMod 3) GF9 b1 b2 = 2 * ω9 from by
        rw [hg01, Fin.sum_univ_four]; simp [tail4Pts, quadConj_ω9, ω9_cube]
        linear_combination three_eq_zero_gf9,
      show hermitianInner (ZMod 3) GF9 b2 b1 = ω9 + 1 from by
        rw [hg10, Fin.sum_univ_four]; simp [tail4Pts]; ring,
      show (0 + 0) * (hermitianInner (ZMod 3) GF9 b2 b2 + 0) -
          (2 * ω9 + 0) * (ω9 + 1 + 0) = 1 from by
        linear_combination -2 * ω9_sq + (-2 * ω9 - 1) * three_eq_zero_gf9]
    exact one_ne_zero
  obtain ⟨S, hl, hdim, hdist, hwit⟩ := exists_twistedPair_symplecticSubspace 13 0 b1 b2 e0 e0 11 0
    (by omega) (fun c1 c2 hc ↦ pts_affine_dist tail4Pts tail4Pts_det c1 c2 hc)
    (fun _ _ _ ↦ by simp) hdet
  obtain ⟨w₀, hw₀_dual, hw₀_not, hw₀_wt⟩ := hwit 0 1 (Or.inr one_ne_zero)
    (by rw [zero_smul, zero_add, one_smul]; change hammingNorm b2 = 11
        rw [pts_snd_wt tail4Pts, tail4Pts_snd_wt]) (by simp)
  exact ⟨S, hl, hdim, fun w hw hnot ↦ by simpa using hdist w hw hnot,
    ⟨w₀, hw₀_dual, hw₀_not, hw₀_wt⟩⟩

/-- Corollary 4.4, Code 3: existence of a `[[28, 2, 11; 4]]_3` symplectic subspace. -/
theorem exists_cor44_28_4_symplectic :
    ∃ S : Submodule (ZMod 3) (SymplecticSpace (ZMod 3) (Fin 28)),
      Module.finrank (ZMod 3) (symplecticRadical S) = 22 ∧
      Module.finrank (ZMod 3) S = 30 ∧
      (∀ w ∈ symplecticDual S, w ∉ symplecticRadical S → 11 ≤ symplecticWeight w) ∧
      (∃ w₀ ∈ symplecticDual S, w₀ ∉ symplecticRadical S ∧ symplecticWeight w₀ = 11) := by
  obtain ⟨S26, hl26, hdim26, hdist26, w26, hw26_dual, hw26_not, hw26_wt⟩ :=
    exists_cor44_26_symplectic
  obtain ⟨S28, hl28, hdim28, hback, hfwd⟩ := extendSymplecticEbits (m := 2) S26
  obtain ⟨w28, hw28_dual, hw28_not, hw28_wt⟩ := hfwd w26 hw26_dual hw26_not
  refine ⟨S28, by rw [hl28, hl26], by rw [hdim28, hdim26], fun w hw hnot ↦ ?_,
    ⟨w28, hw28_dual, hw28_not, by rw [hw28_wt, hw26_wt]⟩⟩
  obtain ⟨u, hu_dual, hu_not, hu_wt⟩ := hback w hw hnot; exact hu_wt ▸ hdist26 u hu_dual hu_not

/-- Corollary 4.4, Code 5: existence of a `[[28, 2, 13; 6]]_3` symplectic subspace. -/
theorem exists_cor44_28_6_symplectic :
    ∃ S : Submodule (ZMod 3) (SymplecticSpace (ZMod 3) (Fin 28)),
      Module.finrank (ZMod 3) (symplecticRadical S) = 20 ∧
      Module.finrank (ZMod 3) S = 32 ∧
      (∀ w ∈ symplecticDual S, w ∉ symplecticRadical S → 13 ≤ symplecticWeight w) ∧
      (∃ w₀ ∈ symplecticDual S, w₀ ∉ symplecticRadical S ∧ symplecticWeight w₀ = 13) := by
  let tail3 : Fin 3 → GF9 × GF9 := fun j ↦ tail4Pts j.castSucc
  let b1 : Fin 12 → GF9 := fun i ↦ (affinePts tail3 i).1
  let b2 : Fin 12 → GF9 := fun i ↦ (affinePts tail3 i).2
  let e1 : Fin 4 → GF9 := e4Swapped 1; let e2 : Fin 4 → GF9 := e4Swapped 0
  have htail3_det : ∀ j1 j2 : Fin 3, j1 ≠ j2 →
      (tail3 j1).1 * (tail3 j2).2 - (tail3 j2).1 * (tail3 j1).2 ≠ 0 :=
    fun j1 j2 hne ↦ tail4Pts_det j1.castSucc j2.castSucc (fun h ↦ hne (Fin.castSucc_injective _ h))
  obtain ⟨hb00, hb01, hb10, hb11⟩ := pts_tail_gram tail3
  have hdet :
      (hermitianInner (ZMod 3) GF9 b1 b1 + hermitianInner (ZMod 3) GF9 e1 e1) *
        (hermitianInner (ZMod 3) GF9 b2 b2 + hermitianInner (ZMod 3) GF9 e2 e2) -
      (hermitianInner (ZMod 3) GF9 b1 b2 + hermitianInner (ZMod 3) GF9 e1 e2) *
        (hermitianInner (ZMod 3) GF9 b2 b1 + hermitianInner (ZMod 3) GF9 e2 e1) ≠ 0 := by
    dsimp only [e1, e2]
    rw [show hermitianInner (ZMod 3) GF9 b1 b1 = 2 from by
        rw [hb00, Fin.sum_univ_three]; simp [tail3, tail4Pts]; norm_num,
      show hermitianInner (ZMod 3) GF9 b1 b2 = 1 from by
        rw [hb01, Fin.sum_univ_three]; simp [tail3, tail4Pts],
      show hermitianInner (ZMod 3) GF9 b2 b1 = 1 from by
        rw [hb10, Fin.sum_univ_three]; simp [tail3, tail4Pts],
      show hermitianInner (ZMod 3) GF9 b2 b2 = 2 from by
        rw [hb11, Fin.sum_univ_three]; simp [tail3, tail4Pts]; norm_num,
      e4Swapped_gram11, e4Swapped_gram10, e4Swapped_gram01, e4Swapped_gram00,
      show (2 + 0) * (2 + 1) - (1 + 2 * ω9) * (1 + (ω9 + 1)) = -1 from by
        linear_combination -2 * ω9_sq + (1 - 3 * ω9) * three_eq_zero_gf9]
    exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨S, hl, hdim, hdist, hwit⟩ := exists_twistedPair_symplecticSubspace 12 4 b1 b2 e1 e2 10 3
    (by omega) (fun c1 c2 hc ↦ pts_affine_dist tail3 htail3_det c1 c2 hc)
    (fun c1 c2 hc ↦ by
      rw [show c1 • e1 + c2 • e2 = c2 • e4Swapped 0 + c1 • e4Swapped 1 by dsimp [e1, e2]; abel]
      exact e4Swapped_minDist c2 c1 hc.symm) hdet
  obtain ⟨w₀, hw₀_dual, hw₀_not, hw₀_wt⟩ := hwit 0 1 (Or.inr one_ne_zero)
    (by rw [zero_smul, zero_add, one_smul]; change hammingNorm b2 = 10
        rw [pts_snd_wt tail3, tail3_snd_wt])
    (by rw [zero_smul, zero_add, one_smul]; exact e4Swapped0_wt)
  exact ⟨S, hl, hdim, fun w hw hnot ↦ by simpa using hdist w hw hnot,
    ⟨w₀, hw₀_dual, hw₀_not, hw₀_wt⟩⟩

end TwistedPair

end Papers.arxiv_2605_23119
