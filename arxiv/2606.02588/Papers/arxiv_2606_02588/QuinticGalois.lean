module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seewoo Lee, Byung-Hak Hwang, Hyojae Lim,
   Jihoon Hyun, Ilkyoo Choi, Yeachan Park, Jineon Baek, Hyukpyo Hong, Keewoo Lee, Jaeseong Heo,
   Hyungryul Baik, Chul-hee Lee, Kyu-Hwan Lee, "Lean-GAP: A Dataset of Formalized Graduate
   Algebra Problems", arXiv:2606.02588, https://arxiv.org/abs/2606.02588. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Papers.arxiv_2606_02588.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Galois Group of `x⁵ + 15x + 12` over `ℚ`

Formal proof of Dummit–Foote Exercise 14.8.6 (`DF_14_8_6`, §5.1.3, `main.tex:766-782`) from
Lee et al., *"Lean-GAP: A Dataset of Formalized Graduate Algebra Problems"* (`arXiv:2606.02588`):
the Galois group of `x⁵ + 15x + 12` over `ℚ` is isomorphic to the presented Frobenius group `F₂₀`
of order 20.

## Proof outline

1. Construct a concrete semidirect product model `ConcreteF20 ≃* F₂₀` of order 20 and embed it as
   the affine group `AGL₁(𝔽₅) ≤ Equiv.Perm (ZMod 5)`.
2. Classify subgroups `H ≤ Equiv.Perm (ZMod 5)` with `5 ∣ Nat.card H`, `Nat.card H ≤ 20`, and an
   odd permutation: any such `H` is conjugate to `AGL₁(𝔽₅)` and hence isomorphic to `F₂₀`.
3. Show `f(X) = X⁵ + 15X + 12` is irreducible over `ℚ` by Eisenstein's criterion at `p = 3` and
   Gauss's lemma, giving `5 ∣ Nat.card f.Gal`.
4. Express the remaining three roots `r₂, r₃, r₄` of `f` explicitly in `ℚ(a, b)` for any two
   distinct roots `a, b` in `f.SplittingField`, proving `f.SplittingField = ℚ(a, b)` and thus
   `Nat.card f.Gal ≤ 20`.
5. Compute `δ² = (∏_{i < j} (rᵢ - rⱼ))² = 5 · 7200²` via `∏ f'(rₖ)` and `rₖ f'(rₖ) = -60(rₖ + 1)`,
   ruling out `δ ∈ ℚ` and yielding an odd permutation in `f.Gal`.

## Main results

- `card_F20`: The presented Frobenius group `F₂₀` has cardinality 20.
- `quintic_irreducible`: `X ^ 5 + 15 * X + 12 : ℚ[X]` is irreducible over `ℚ`.
- `df_14_8_6`: `Nonempty ((X ^ 5 + 15 * X + 12 : ℚ[X]).Gal ≃* F₂₀)` (§5.1.3, `main.tex:781`).
-/

namespace Papers.arxiv_2606_02588

open Polynomial

public section

/-! ### Part 1: Concrete model `ConcreteF20 ≃* F₂₀` and embedding into `Equiv.Perm (ZMod 5)` -/

private def pow2Mod5 : ZMod 4 → ZMod 5
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 3

private lemma pow2Mod5_add (k₁ k₂ : ZMod 4) :
    pow2Mod5 (k₁ + k₂) = pow2Mod5 k₁ * pow2Mod5 k₂ := by
  fin_cases k₁ <;> fin_cases k₂ <;> decide

private lemma pow2Mod5_zero : pow2Mod5 0 = 1 := rfl

private lemma pow2Mod5_neg_mul (k : ZMod 4) : pow2Mod5 (-k) * pow2Mod5 k = 1 := by
  fin_cases k <;> decide

private lemma pow2Mod5_mul_neg (k : ZMod 4) : pow2Mod5 k * pow2Mod5 (-k) = 1 := by
  fin_cases k <;> decide

private lemma pow2Mod5_injective : Function.Injective pow2Mod5 := by
  intro k₁ k₂ h
  fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (exfalso; revert h; decide)

private lemma pow2Mod5_val_eq (k : ZMod 4) : pow2Mod5 k = (2 : ZMod 5) ^ k.val := by
  fin_cases k <;> decide

/-- Concrete semidirect product model `ℤ / 5ℤ ⋊ ℤ / 4ℤ` for `F₂₀`, with `(b, k)` representing
`v ^ b * u ^ k`. -/
@[ext]
private structure ConcreteF20 where
  b : ZMod 5
  k : ZMod 4
  deriving DecidableEq

private def concreteF20EquivProd : ConcreteF20 ≃ ZMod 5 × ZMod 4 where
  toFun x := (x.b, x.k)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeConcreteF20 : Fintype ConcreteF20 :=
  Fintype.ofEquiv (ZMod 5 × ZMod 4) concreteF20EquivProd.symm

private def concreteF20Mul (x y : ConcreteF20) : ConcreteF20 :=
  ⟨x.b + pow2Mod5 x.k * y.b, x.k + y.k⟩

private def concreteF20Inv (x : ConcreteF20) : ConcreteF20 :=
  ⟨-(pow2Mod5 (-x.k) * x.b), -x.k⟩

private lemma concreteF20Mul_assoc (x y z : ConcreteF20) :
    concreteF20Mul (concreteF20Mul x y) z = concreteF20Mul x (concreteF20Mul y z) := by
  apply ConcreteF20.ext
  · simp only [concreteF20Mul, pow2Mod5_add]
    ring
  · simp only [concreteF20Mul, add_assoc]

private lemma concreteF20Mul_one_left (x : ConcreteF20) : concreteF20Mul ⟨0, 0⟩ x = x := by
  apply ConcreteF20.ext <;> simp [concreteF20Mul, pow2Mod5_zero]

private lemma concreteF20Mul_one_right (x : ConcreteF20) : concreteF20Mul x ⟨0, 0⟩ = x := by
  apply ConcreteF20.ext <;> simp [concreteF20Mul]

private lemma concreteF20Inv_mul (x : ConcreteF20) :
    concreteF20Mul (concreteF20Inv x) x = ⟨0, 0⟩ := by
  apply ConcreteF20.ext <;> simp [concreteF20Mul, concreteF20Inv]

private instance instGroupConcreteF20 : Group ConcreteF20 where
  one := ⟨0, 0⟩
  mul := concreteF20Mul
  inv := concreteF20Inv
  mul_assoc := concreteF20Mul_assoc
  one_mul := concreteF20Mul_one_left
  mul_one := concreteF20Mul_one_right
  inv_mul_cancel := concreteF20Inv_mul

private lemma f20_v_pow_mod (m : ℕ) : F₂₀.v ^ (m % 5) = F₂₀.v ^ m := by
  have hdiv : m = 5 * (m / 5) + m % 5 := (Nat.div_add_mod m 5).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, F₂₀.v_pow_five, one_pow, one_mul]

private lemma f20_u_pow_mod (m : ℕ) : F₂₀.u ^ (m % 4) = F₂₀.u ^ m := by
  have hdiv : m = 4 * (m / 4) + m % 4 := (Nat.div_add_mod m 4).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, F₂₀.u_pow_four, one_pow, one_mul]

private lemma f20_u_mul_v_pow (m : ℕ) : F₂₀.u * F₂₀.v ^ m = F₂₀.v ^ (2 * m) * F₂₀.u := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      F₂₀.u * F₂₀.v ^ (m + 1) = (F₂₀.u * F₂₀.v ^ m) * F₂₀.v := by rw [pow_succ, mul_assoc]
      _ = F₂₀.v ^ (2 * m) * (F₂₀.u * F₂₀.v) := by rw [ih, mul_assoc]
      _ = F₂₀.v ^ (2 * m) * (F₂₀.v ^ 2 * F₂₀.u) := by rw [F₂₀.u_mul_v]
      _ = F₂₀.v ^ (2 * (m + 1)) * F₂₀.u := by rw [← mul_assoc, ← pow_add]; congr 2

private lemma f20_u_pow_mul_v_pow (k m : ℕ) :
    F₂₀.u ^ k * F₂₀.v ^ m = F₂₀.v ^ (2 ^ k * m) * F₂₀.u ^ k := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    calc
      F₂₀.u ^ (k + 1) * F₂₀.v ^ m = F₂₀.u ^ k * (F₂₀.u * F₂₀.v ^ m) := by
        rw [pow_succ, mul_assoc]
      _ = F₂₀.u ^ k * (F₂₀.v ^ (2 * m) * F₂₀.u) := by rw [f20_u_mul_v_pow]
      _ = (F₂₀.u ^ k * F₂₀.v ^ (2 * m)) * F₂₀.u := by rw [mul_assoc]
      _ = (F₂₀.v ^ (2 ^ k * (2 * m)) * F₂₀.u ^ k) * F₂₀.u := by rw [ih]
      _ = F₂₀.v ^ (2 ^ (k + 1) * m) * F₂₀.u ^ (k + 1) := by
        rw [mul_assoc, ← pow_succ]
        congr 2
        ring

private def f20ToConcrete : F₂₀ →* ConcreteF20 :=
  F₂₀.toGroup ⟨0, 1⟩ ⟨1, 0⟩ (by decide) (by decide) (by decide)

private def concreteToF20 : ConcreteF20 →* F₂₀ where
  toFun x := F₂₀.v ^ x.b.val * F₂₀.u ^ x.k.val
  map_one' := by
    change F₂₀.v ^ (0 : ZMod 5).val * F₂₀.u ^ (0 : ZMod 4).val = 1
    simp
  map_mul' x y := by
    change F₂₀.v ^ (x.b + pow2Mod5 x.k * y.b).val * F₂₀.u ^ (x.k + y.k).val =
      F₂₀.v ^ x.b.val * F₂₀.u ^ x.k.val * (F₂₀.v ^ y.b.val * F₂₀.u ^ y.k.val)
    have hval_b : (x.b + pow2Mod5 x.k * y.b).val = (x.b.val + 2 ^ x.k.val * y.b.val) % 5 := by
      have hcast : ((x.b.val + 2 ^ x.k.val * y.b.val : ℕ) : ZMod 5) =
          x.b + pow2Mod5 x.k * y.b := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, pow2Mod5_val_eq]
      rw [← hcast, ZMod.val_natCast]
    have hval_k : (x.k + y.k).val = (x.k.val + y.k.val) % 4 := ZMod.val_add x.k y.k
    rw [hval_b, hval_k, f20_v_pow_mod, f20_u_pow_mod, pow_add, pow_add]
    calc
      F₂₀.v ^ x.b.val * F₂₀.v ^ (2 ^ x.k.val * y.b.val) * (F₂₀.u ^ x.k.val * F₂₀.u ^ y.k.val) =
          F₂₀.v ^ x.b.val * (F₂₀.v ^ (2 ^ x.k.val * y.b.val) * F₂₀.u ^ x.k.val) *
            F₂₀.u ^ y.k.val := by simp [mul_assoc]
      _ = F₂₀.v ^ x.b.val * (F₂₀.u ^ x.k.val * F₂₀.v ^ y.b.val) * F₂₀.u ^ y.k.val := by
        rw [f20_u_pow_mul_v_pow]
      _ = F₂₀.v ^ x.b.val * F₂₀.u ^ x.k.val * (F₂₀.v ^ y.b.val * F₂₀.u ^ y.k.val) := by
        simp [mul_assoc]

private def f20EquivConcrete : F₂₀ ≃* ConcreteF20 where
  toFun := f20ToConcrete
  invFun := concreteToF20
  left_inv x := by
    have hcomp : concreteToF20.comp f20ToConcrete = MonoidHom.id F₂₀ := by
      apply F₂₀.hom_ext
      · change concreteToF20 (f20ToConcrete F₂₀.u) = F₂₀.u
        simp only [f20ToConcrete, F₂₀.toGroup_u, concreteToF20, MonoidHom.coe_mk, OneHom.coe_mk,
          ZMod.val_zero, pow_zero, one_mul]
        have h1 : (1 : ZMod 4).val = 1 := rfl
        rw [h1, pow_one]
      · change concreteToF20 (f20ToConcrete F₂₀.v) = F₂₀.v
        simp only [f20ToConcrete, F₂₀.toGroup_v, concreteToF20, MonoidHom.coe_mk, OneHom.coe_mk,
          ZMod.val_zero, pow_zero, mul_one]
        have h1 : (1 : ZMod 5).val = 1 := rfl
        rw [h1, pow_one]
    exact DFunLike.congr_fun hcomp x
  right_inv x := by
    rcases x with ⟨b, k⟩
    have hmul : f20ToConcrete (concreteToF20 ⟨b, k⟩) =
        (⟨1, 0⟩ : ConcreteF20) ^ b.val * (⟨0, 1⟩ : ConcreteF20) ^ k.val := by
      simp only [concreteToF20, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_pow, f20ToConcrete,
        F₂₀.toGroup_v, F₂₀.toGroup_u]
    rw [hmul]
    fin_cases b <;> fin_cases k <;> decide
  map_mul' := map_mul f20ToConcrete

/-- The presented Frobenius group `F₂₀` has cardinality 20. -/
theorem card_F20 : Nat.card F₂₀ = 20 := by
  rw [Nat.card_congr f20EquivConcrete.toEquiv, Nat.card_eq_fintype_card]
  decide

/-- Embedding of `ConcreteF20` into `Equiv.Perm (ZMod 5)` as the affine group `AGL₁(𝔽₅)`. -/
private def concreteF20ToPerm : ConcreteF20 →* Equiv.Perm (ZMod 5) where
  toFun g :=
    { toFun := fun x ↦ pow2Mod5 g.k * x + g.b
      invFun := fun y ↦ pow2Mod5 (-g.k) * (y - g.b)
      left_inv := fun x ↦ by
        dsimp only
        rw [add_sub_cancel_right, ← mul_assoc, pow2Mod5_neg_mul, one_mul]
      right_inv := fun y ↦ by
        dsimp only
        rw [← mul_assoc, pow2Mod5_mul_neg, one_mul, sub_add_cancel] }
  map_one' := by
    ext x
    change pow2Mod5 0 * x + 0 = x
    simp [pow2Mod5_zero]
  map_mul' g h := by
    ext x
    change pow2Mod5 (g.k + h.k) * x + (g.b + pow2Mod5 g.k * h.b) =
      pow2Mod5 g.k * (pow2Mod5 h.k * x + h.b) + g.b
    rw [pow2Mod5_add]
    ring

private lemma concreteF20ToPerm_injective : Function.Injective concreteF20ToPerm := by
  intro g h hgh
  have h0 : concreteF20ToPerm g 0 = concreteF20ToPerm h 0 := congr_arg (fun σ ↦ σ 0) hgh
  have h1 : concreteF20ToPerm g 1 = concreteF20ToPerm h 1 := congr_arg (fun σ ↦ σ 1) hgh
  change pow2Mod5 g.k * 0 + g.b = pow2Mod5 h.k * 0 + h.b at h0
  change pow2Mod5 g.k * 1 + g.b = pow2Mod5 h.k * 1 + h.b at h1
  simp only [mul_zero, zero_add, mul_one] at h0 h1
  rw [h0] at h1
  have hk : g.k = h.k := pow2Mod5_injective (add_right_cancel h1)
  exact ConcreteF20.ext h0 hk

private def agl1Subgroup : Subgroup (Equiv.Perm (ZMod 5)) := concreteF20ToPerm.range

private noncomputable def concreteF20EquivAGL1 : ConcreteF20 ≃* agl1Subgroup :=
  MulEquiv.ofBijective concreteF20ToPerm.rangeRestrict
    ⟨fun _ _ h ↦ concreteF20ToPerm_injective (congr_arg Subtype.val h),
      concreteF20ToPerm.rangeRestrict_surjective⟩

private lemma card_agl1Subgroup : Nat.card agl1Subgroup = 20 := by
  rw [← Nat.card_congr concreteF20EquivAGL1.toEquiv, Nat.card_eq_fintype_card]
  decide

/-! ### Part 2: Classification of odd transitive subgroups of `Equiv.Perm (ZMod 5)` of order ≤ 20 -/

private def c5 : Equiv.Perm (ZMod 5) := concreteF20ToPerm ⟨1, 0⟩

private lemma c5_apply (x : ZMod 5) : c5 x = x + 1 := by
  change pow2Mod5 0 * x + 1 = x + 1
  simp [pow2Mod5_zero]

private lemma c5_pow_apply (n : ℕ) (x : ZMod 5) : (c5 ^ n) x = x + (n : ZMod 5) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, c5_apply]
    push_cast
    ring

private lemma c5_pow_five : c5 ^ 5 = 1 := by
  ext x
  rw [c5_pow_apply]
  have h5 : ((5 : ℕ) : ZMod 5) = 0 := by decide
  rw [h5, add_zero]
  rfl

private lemma orderOf_c5 : orderOf c5 = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h1 : c5 ^ (5 ^ 0) ≠ 1 := by
    intro h
    have h0 := congr_arg (fun σ : Equiv.Perm (ZMod 5) ↦ σ 0) h
    simp [c5_apply] at h0
  exact orderOf_eq_prime_pow h1 (by simpa using c5_pow_five)

private lemma exists_pow_eq_of_pow_five_eq_one {G : Type*} [Group G] {g : G} (hg5 : g ^ 5 = 1)
    {d : ℕ} (hd0 : 0 < d) (hd5 : d < 5) : ∃ m : ℕ, (g ^ d) ^ m = g := by
  have hmod : ∀ k : ℕ, g ^ (k % 5) = g ^ k := fun k ↦ by
    have hdiv : k = 5 * (k / 5) + k % 5 := (Nat.div_add_mod k 5).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, hg5, one_pow, one_mul]
  interval_cases d
  · exact ⟨1, by simp⟩
  · refine ⟨3, ?_⟩
    rw [← pow_mul, ← hmod (2 * 3)]
    norm_num
  · refine ⟨2, ?_⟩
    rw [← pow_mul, ← hmod (3 * 2)]
    norm_num
  · refine ⟨4, ?_⟩
    rw [← pow_mul, ← hmod (4 * 4)]
    norm_num

private lemma exists_conj_eq_c5_of_orderOf_five (γ : Equiv.Perm (ZMod 5)) (hγ : orderOf γ = 5) :
    ∃ τ : Equiv.Perm (ZMod 5), τ⁻¹ * γ * τ = c5 := by
  have hγ5 : γ ^ 5 = 1 := by
    calc
      γ ^ 5 = γ ^ orderOf γ := by rw [hγ]
      _ = 1 := pow_orderOf_eq_one γ
  have hγ_ne : γ ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hγ
    omega
  have hex : ∃ x₀ : ZMod 5, γ x₀ ≠ x₀ := by
    by_contra hall
    push Not at hall
    exact hγ_ne (Equiv.ext hall)
  rcases hex with ⟨x₀, hx₀⟩
  let f : ZMod 5 → ZMod 5 := fun k ↦ (γ ^ k.val) x₀
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hval_ne : i.val ≠ j.val := fun h ↦ hne (ZMod.val_injective 5 h)
    have hfix : ∀ a b : ℕ, a < b → b < 5 → (γ ^ a) x₀ = (γ ^ b) x₀ → False := by
      intro a b hab hb heq
      have hba : (γ ^ (b - a)) x₀ = x₀ := by
        have h1 : (γ ^ a) ((γ ^ (b - a)) x₀) = (γ ^ a) x₀ := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hab), heq]
        exact (γ ^ a).injective h1
      rcases exists_pow_eq_of_pow_five_eq_one hγ5 (by omega : 0 < b - a) (by omega : b - a < 5)
        with ⟨m, hm⟩
      have hpow_fix : ∀ r : ℕ, ((γ ^ (b - a)) ^ r) x₀ = x₀ := by
        intro r
        induction r with
        | zero => rfl
        | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hba]
      have hγx : γ x₀ = x₀ := hm ▸ hpow_fix m
      exact hx₀ hγx
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact hfix i.val j.val hlt j.val_lt hij
    · exact hfix j.val i.val hgt i.val_lt hij.symm
  let τ : Equiv.Perm (ZMod 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨τ, ?_⟩
  ext k
  apply τ.injective
  have h1 : τ ((τ⁻¹ * γ * τ) k) = γ (τ k) := by
    simp [Equiv.Perm.mul_apply]
  rw [h1, c5_apply]
  change γ ((γ ^ k.val) x₀) = (γ ^ (k + 1).val) x₀
  have hmod : ∀ m : ℕ, γ ^ (m % 5) = γ ^ m := fun m ↦ by
    have hdiv : m = 5 * (m / 5) + m % 5 := (Nat.div_add_mod m 5).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, hγ5, one_pow, one_mul]
  have hval : (k + 1).val = (k.val + 1) % 5 := by
    rw [ZMod.val_add]
    rfl
  rw [hval, hmod, pow_succ', Equiv.Perm.mul_apply]

private lemma mem_agl1_of_conj_c5_mem_zpowers (σ : Equiv.Perm (ZMod 5))
    (hconj : σ * c5 * σ⁻¹ ∈ Subgroup.zpowers c5) : σ ∈ agl1Subgroup := by
  have hpow : ∃ a : ℕ, 0 < a ∧ a < 5 ∧ σ * c5 * σ⁻¹ = c5 ^ a := by
    rcases Subgroup.mem_zpowers_iff.mp hconj with ⟨z, hz⟩
    have h5z : c5 ^ (5 : ℤ) = 1 := by exact_mod_cast c5_pow_five
    have hmod : c5 ^ (z % (5 : ℤ)) = c5 ^ z := by
      have hdiv : (5 : ℤ) * (z / 5) + z % 5 = z := Int.mul_ediv_add_emod z 5
      conv_rhs => rw [← hdiv, zpow_add, zpow_mul, h5z, one_zpow, one_mul]
    have hnonneg : 0 ≤ z % 5 := Int.emod_nonneg z (by decide)
    have hlt5 : z % 5 < 5 := Int.emod_lt_of_pos z (by decide)
    let a : ℕ := (z % 5).toNat
    have ha_lt : a < 5 := by omega
    have ha_eq : c5 ^ a = σ * c5 * σ⁻¹ := by
      have ha_z : (a : ℤ) = z % 5 := Int.toNat_of_nonneg hnonneg
      rw [← hz, ← hmod, ← ha_z, zpow_natCast]
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, pow_zero] at ha_eq
      have hc1 : c5 = 1 := by
        have h1 : σ⁻¹ * (σ * c5 * σ⁻¹) * σ = σ⁻¹ * 1 * σ :=
          congr_arg (fun g ↦ σ⁻¹ * g * σ) ha_eq.symm
        simpa [mul_assoc] using h1
      have hord := orderOf_c5
      rw [hc1, orderOf_one] at hord
      omega
    exact ⟨a, ha_pos, ha_lt, ha_eq.symm⟩
  rcases hpow with ⟨a, ha0, ha5, haeq⟩
  have hstep (x : ZMod 5) : σ (x + 1) = σ x + (a : ZMod 5) := by
    have h1 : (σ * c5 * σ⁻¹) (σ x) = (c5 ^ a) (σ x) := congr_arg (fun g ↦ g (σ x)) haeq
    have hl : (σ * c5 * σ⁻¹) (σ x) = σ (x + 1) := by
      simp [Equiv.Perm.mul_apply, c5_apply]
    rw [hl, c5_pow_apply] at h1
    exact h1
  have hformula (m : ℕ) : σ (m : ZMod 5) = (a : ZMod 5) * (m : ZMod 5) + σ 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      rw [hstep, ih]
      ring
  have hex_k : ∃ k : ZMod 4, pow2Mod5 k = (a : ZMod 5) := by
    interval_cases a
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
  rcases hex_k with ⟨k, hk⟩
  refine ⟨⟨σ 0, k⟩, ?_⟩
  ext x
  change pow2Mod5 k * x + σ 0 = σ x
  rw [hk, ← ZMod.natCast_zmod_val x, hformula x.val]

private lemma concreteF20_order_four_of_sign_neg_one (x : ConcreteF20)
    (hsign : Equiv.Perm.sign (concreteF20ToPerm x) = -1) : x ^ 2 ≠ 1 ∧ x ^ 4 = 1 := by
  have hall : ∀ y : ConcreteF20,
      Equiv.Perm.sign (concreteF20ToPerm y) = -1 → y ^ 2 ≠ 1 ∧ y ^ 4 = 1 := by decide
  exact hall x hsign

private lemma exists_mulEquiv_concreteF20_of_subgroup_perm_zmod5
    (H : Subgroup (Equiv.Perm (ZMod 5)))
    (h5 : 5 ∣ Nat.card H)
    (hle : Nat.card H ≤ 20)
    (hodd : ∃ σ ∈ H, Equiv.Perm.sign σ = -1) :
    Nonempty (H ≃* ConcreteF20) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := H) 5 h5
  have hγ : orderOf (g.1 : Equiv.Perm (ZMod 5)) = 5 := by
    simpa [Subgroup.orderOf_coe] using hg
  obtain ⟨τ, hτ⟩ := exists_conj_eq_c5_of_orderOf_five g.1 hγ
  let eConj : Equiv.Perm (ZMod 5) ≃* Equiv.Perm (ZMod 5) := MulAut.conj τ⁻¹
  let K : Subgroup (Equiv.Perm (ZMod 5)) := H.map eConj.toMonoidHom
  let eHK : H ≃* K :=
    MulEquiv.ofBijective ((eConj.toMonoidHom.comp H.subtype).codRestrict K fun x ↦ ⟨x.1, x.2, rfl⟩)
      ⟨fun x y hxy ↦ Subtype.ext (eConj.injective (congr_arg Subtype.val hxy)),
        fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hcardK : Nat.card K = Nat.card H := (Nat.card_congr eHK.toEquiv).symm
  have hc5K : c5 ∈ K := by
    refine ⟨g.1, g.2, ?_⟩
    simpa [eConj, MulAut.conj_apply] using hτ
  have hK_le : K ≤ agl1Subgroup := by
    intro σ hσ
    apply mem_agl1_of_conj_c5_mem_zpowers
    by_contra hnot
    let y : Equiv.Perm (ZMod 5) := σ * c5 * σ⁻¹
    have hyK : y ∈ K := K.mul_mem (K.mul_mem hσ hc5K) (K.inv_mem hσ)
    have hy5 : y ^ 5 = 1 := by
      have : y ^ 5 = σ * c5 ^ 5 * σ⁻¹ := by
        simp [y, conj_pow]
      rw [this, c5_pow_five, mul_one, mul_inv_cancel]
    let prodMap : Fin 5 × Fin 5 → K := fun p ↦
      ⟨c5 ^ p.1.val * y ^ p.2.val, K.mul_mem (K.pow_mem hc5K p.1.val) (K.pow_mem hyK p.2.val)⟩
    have hprod_inj : Function.Injective prodMap := by
      intro p₁ p₂ hp
      have hval : c5 ^ p₁.1.val * y ^ p₁.2.val = c5 ^ p₂.1.val * y ^ p₂.2.val :=
        congr_arg Subtype.val hp
      have hj : p₁.2 = p₂.2 := by
        by_contra hjne
        have hdiff_mem (a b : ℕ) (hab : a < b) (hb : b < 5)
            (hmem : y ^ (b - a) ∈ Subgroup.zpowers c5) : False := by
          rcases exists_pow_eq_of_pow_five_eq_one hy5 (by omega : 0 < b - a) (by omega : b - a < 5)
            with ⟨m, hm⟩
          have hpow : (y ^ (b - a)) ^ m ∈ Subgroup.zpowers c5 := Subgroup.pow_mem _ hmem m
          rw [hm] at hpow
          exact hnot hpow
        have hval_ne : p₁.2.val ≠ p₂.2.val := fun h ↦ hjne (Fin.ext h)
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · apply hdiff_mem p₁.2.val p₂.2.val hlt p₂.2.isLt
          have heq : y ^ (p₂.2.val - p₁.2.val) = (c5 ^ p₂.1.val)⁻¹ * c5 ^ p₁.1.val := by
            have h2 : c5 ^ p₂.1.val * y ^ (p₂.2.val - p₁.2.val) = c5 ^ p₁.1.val := by
              have h1' : (c5 ^ p₂.1.val * y ^ (p₂.2.val - p₁.2.val)) * y ^ p₁.2.val =
                  c5 ^ p₁.1.val * y ^ p₁.2.val := by
                rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_lt hlt), hval]
              exact mul_right_cancel h1'
            calc
              y ^ (p₂.2.val - p₁.2.val) =
                  (c5 ^ p₂.1.val)⁻¹ * (c5 ^ p₂.1.val * y ^ (p₂.2.val - p₁.2.val)) := by
                rw [inv_mul_cancel_left]
              _ = (c5 ^ p₂.1.val)⁻¹ * c5 ^ p₁.1.val := by rw [h2]
          rw [heq]
          exact Subgroup.mul_mem _
            (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers c5) _))
            (Subgroup.pow_mem _ (Subgroup.mem_zpowers c5) _)
        · apply hdiff_mem p₂.2.val p₁.2.val hgt p₁.2.isLt
          have heq : y ^ (p₁.2.val - p₂.2.val) = (c5 ^ p₁.1.val)⁻¹ * c5 ^ p₂.1.val := by
            have h2 : c5 ^ p₁.1.val * y ^ (p₁.2.val - p₂.2.val) = c5 ^ p₂.1.val := by
              have h1' : (c5 ^ p₁.1.val * y ^ (p₁.2.val - p₂.2.val)) * y ^ p₂.2.val =
                  c5 ^ p₂.1.val * y ^ p₂.2.val := by
                rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_lt hgt), ← hval]
              exact mul_right_cancel h1'
            calc
              y ^ (p₁.2.val - p₂.2.val) =
                  (c5 ^ p₁.1.val)⁻¹ * (c5 ^ p₁.1.val * y ^ (p₁.2.val - p₂.2.val)) := by
                rw [inv_mul_cancel_left]
              _ = (c5 ^ p₁.1.val)⁻¹ * c5 ^ p₂.1.val := by rw [h2]
          rw [heq]
          exact Subgroup.mul_mem _
            (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers c5) _))
            (Subgroup.pow_mem _ (Subgroup.mem_zpowers c5) _)
      rw [hj] at hval
      have hc_eq : c5 ^ p₁.1.val = c5 ^ p₂.1.val := mul_right_cancel hval
      have hi : p₁.1 = p₂.1 := by
        have h0 := congr_arg (fun g : Equiv.Perm (ZMod 5) ↦ g 0) hc_eq
        simp only [c5_pow_apply, zero_add] at h0
        have hv : p₁.1.val = p₂.1.val := by
          have := congr_arg ZMod.val h0
          simpa [ZMod.val_natCast, Nat.mod_eq_of_lt p₁.1.isLt,
            Nat.mod_eq_of_lt p₂.1.isLt] using this
        exact Fin.ext hv
      exact Prod.ext hi hj
    have h25 : 25 ≤ Nat.card K := by
      have hcard_le := Nat.card_le_card_of_injective prodMap hprod_inj
      simpa using hcard_le
    omega
  rcases hodd with ⟨σ₀, hσ₀H, hσ₀sign⟩
  let σ : Equiv.Perm (ZMod 5) := eConj σ₀
  have hσK : σ ∈ K := ⟨σ₀, hσ₀H, rfl⟩
  have hσsign : Equiv.Perm.sign σ = -1 := by
    change Equiv.Perm.sign (τ⁻¹ * σ₀ * τ) = -1
    rw [map_mul, map_mul, map_inv, hσ₀sign, mul_right_comm, inv_mul_cancel, one_mul]
  rcases hK_le hσK with ⟨x, hx⟩
  have hx4 := concreteF20_order_four_of_sign_neg_one x (hx.symm ▸ hσsign)
  have hσ_ord : orderOf (⟨σ, hσK⟩ : K) = 4 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hne2 : (⟨σ, hσK⟩ : K) ^ (2 ^ 1) ≠ 1 := by
      intro h
      have hv : σ ^ 2 = 1 := by simpa using congr_arg Subtype.val h
      rw [← hx, ← map_pow] at hv
      exact hx4.1 (concreteF20ToPerm_injective (by simpa using hv))
    have heq4 : (⟨σ, hσK⟩ : K) ^ (2 ^ 2) = 1 := by
      apply Subtype.ext
      change σ ^ 4 = 1
      rw [← hx, ← map_pow, hx4.2, map_one]
    exact orderOf_eq_prime_pow hne2 heq4
  have h4K : 4 ∣ Nat.card K := hσ_ord ▸ orderOf_dvd_natCard (⟨σ, hσK⟩ : K)
  have h5K : 5 ∣ Nat.card K := hcardK ▸ h5
  have h20K : 20 ∣ Nat.card K := (by decide : Nat.Coprime 4 5).mul_dvd_of_dvd_of_dvd h4K h5K
  have hposK : 0 < Nat.card K := Nat.card_pos
  have hcardK20 : Nat.card K = 20 := by
    have hge20 : 20 ≤ Nat.card K := Nat.le_of_dvd hposK h20K
    omega
  have hKeq : K = agl1Subgroup := by
    classical
    let _ : Fintype K := Fintype.ofFinite K
    let _ : Fintype agl1Subgroup := Fintype.ofFinite agl1Subgroup
    have hinj : Function.Injective (Subgroup.inclusion hK_le) := Subgroup.inclusion_injective hK_le
    have hcardEq : Fintype.card K = Fintype.card agl1Subgroup := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardK20, card_agl1Subgroup]
    have hbij : Function.Bijective (Subgroup.inclusion hK_le) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcardEq⟩
    apply le_antisymm hK_le
    intro y hy
    rcases hbij.2 ⟨y, hy⟩ with ⟨⟨z, hz⟩, hzy⟩
    have : z = y := congr_arg Subtype.val hzy
    exact this ▸ hz
  exact ⟨eHK.trans ((MulEquiv.subgroupCongr hKeq).trans concreteF20EquivAGL1.symm)⟩

/-! ### Part 3: Irreducibility of `X⁵ + 15X + 12` via Eisenstein at `p = 3` -/

private noncomputable def fInt : ℤ[X] := X ^ 5 + C 15 * X + C 12

private noncomputable def fRat : ℚ[X] := X ^ 5 + 15 * X + 12

private lemma fInt_map_eq_fRat : fInt.map (Int.castRingHom ℚ) = fRat := by
  simp [fInt, fRat]

private lemma fInt_tail_natDegree_le : (C (15 : ℤ) * X + C 12).natDegree ≤ 1 := by
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  exact Polynomial.natDegree_X_le

private lemma fInt_natDegree : fInt.natDegree = 5 := by
  have hlt : (C (15 : ℤ) * X + C 12).natDegree < (X ^ 5 : ℤ[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have := fInt_tail_natDegree_le
    omega
  have heq : fInt = X ^ 5 + (C 15 * X + C 12) := by simp [fInt, add_assoc]
  rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private lemma fInt_monic : fInt.Monic := by
  have hlt : (C (15 : ℤ) * X + C 12).degree < (X ^ 5 : ℤ[X]).degree := by
    refine Polynomial.degree_lt_degree ?_
    rw [Polynomial.natDegree_X_pow]
    have := fInt_tail_natDegree_le
    omega
  have heq : fInt = X ^ 5 + (C 15 * X + C 12) := by simp [fInt, add_assoc]
  rw [heq]
  exact (Polynomial.monic_X_pow 5).add_of_left hlt

private lemma fInt_coeff (k : ℕ) :
    fInt.coeff k = (if k = 5 then 1 else 0) + (if k = 1 then 15 else 0) +
      (if k = 0 then 12 else 0) := by
  simp only [fInt, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_C]
  by_cases h5 : k = 5 <;> by_cases h1 : k = 1 <;> by_cases h0 : k = 0 <;>
    simp [h5, h1, h0, eq_comm]

private lemma ideal_span_three_isPrime : (Ideal.span {(3 : ℤ)}).IsPrime := by
  have h3 : Prime (3 : ℤ) := by
    refine ⟨by decide, fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · rcases Int.isUnit_iff.mp hu with h | h <;> omega
    · have h3n : (3 : ℕ) ∣ a.natAbs * b.natAbs := by
        have h := Int.natAbs_dvd_natAbs.mpr hab
        simpa [Int.natAbs_mul] using h
      rcases (by decide : Nat.Prime 3).dvd_mul.mp h3n with ha | hb
      · exact Or.inl (Int.natCast_dvd.mpr ha)
      · exact Or.inr (Int.natCast_dvd.mpr hb)
  exact (Ideal.span_singleton_prime h3.ne_zero).mpr h3

/-- `X ^ 5 + 15 * X + 12` is irreducible over `ℚ` by Eisenstein's criterion at `p = 3` and
Gauss's lemma. -/
theorem quintic_irreducible : Irreducible (X ^ 5 + 15 * X + 12 : ℚ[X]) := by
  change Irreducible fRat
  rw [← fInt_map_eq_fRat,
    ← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast fInt_monic.isPrimitive]
  let P : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have hPprime : P.IsPrime := ideal_span_three_isPrime
  have hEis : fInt.IsEisensteinAt P := by
    refine fInt_monic.isEisensteinAt_of_mem_of_notMem hPprime.ne_top ?_ ?_
    · intro k hk
      rw [fInt_natDegree] at hk
      rw [fInt_coeff k, Ideal.mem_span_singleton]
      interval_cases k <;> decide
    · rw [fInt_coeff 0]
      change (12 : ℤ) ∉ P ^ 2
      rw [show P ^ 2 = Ideal.span {(9 : ℤ)} by
        simp [P, Ideal.span_singleton_pow]]
      rw [Ideal.mem_span_singleton]
      decide
  exact hEis.irreducible hPprime fInt_monic.isPrimitive (by rw [fInt_natDegree]; decide)

/-! ### Part 4: Exact 20-dimensional `ℤ[a, b] / (f(a), g(a, b))` evaluator and splitting -/

private structure Slice5 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  deriving DecidableEq

private def Slice5.add (s t : Slice5) : Slice5 :=
  ⟨s.c0 + t.c0, s.c1 + t.c1, s.c2 + t.c2, s.c3 + t.c3, s.c4 + t.c4⟩

private def Slice5.sub (s t : Slice5) : Slice5 :=
  ⟨s.c0 - t.c0, s.c1 - t.c1, s.c2 - t.c2, s.c3 - t.c3, s.c4 - t.c4⟩

private def Slice5.smul (k : ℤ) (s : Slice5) : Slice5 :=
  ⟨k * s.c0, k * s.c1, k * s.c2, k * s.c3, k * s.c4⟩

private def Slice5.mulA (s : Slice5) : Slice5 :=
  ⟨-12 * s.c4, s.c0 - 15 * s.c4, s.c1, s.c2, s.c3⟩

private def Slice5.eval {E : Type*} [CommRing E] (a : E) (s : Slice5) : E :=
  (s.c0 : E) + (s.c1 : E) * a + (s.c2 : E) * a ^ 2 + (s.c3 : E) * a ^ 3 + (s.c4 : E) * a ^ 4

private lemma Slice5.eval_add {E : Type*} [CommRing E] (a : E) (s t : Slice5) :
    (s.add t).eval a = s.eval a + t.eval a := by
  simp only [Slice5.eval, Slice5.add, Int.cast_add]
  ring

private lemma Slice5.eval_sub {E : Type*} [CommRing E] (a : E) (s t : Slice5) :
    (s.sub t).eval a = s.eval a - t.eval a := by
  simp only [Slice5.eval, Slice5.sub, Int.cast_sub]
  ring

private lemma Slice5.eval_smul {E : Type*} [CommRing E] (a : E) (k : ℤ) (s : Slice5) :
    (s.smul k).eval a = (k : E) * s.eval a := by
  simp only [Slice5.eval, Slice5.smul, Int.cast_mul]
  ring

private lemma Slice5.eval_mulA {E : Type*} [CommRing E] {a : E} (ha : a ^ 5 + 15 * a + 12 = 0)
    (s : Slice5) : s.mulA.eval a = a * s.eval a := by
  simp only [Slice5.eval, Slice5.mulA, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  linear_combination -(s.c4 : E) * ha

private structure RedPoly20 where
  s0 : Slice5
  s1 : Slice5
  s2 : Slice5
  s3 : Slice5
  deriving DecidableEq

private def RedPoly20.add (p q : RedPoly20) : RedPoly20 :=
  ⟨p.s0.add q.s0, p.s1.add q.s1, p.s2.add q.s2, p.s3.add q.s3⟩

private def RedPoly20.smul (k : ℤ) (p : RedPoly20) : RedPoly20 :=
  ⟨p.s0.smul k, p.s1.smul k, p.s2.smul k, p.s3.smul k⟩

private def RedPoly20.mulA (p : RedPoly20) : RedPoly20 :=
  ⟨p.s0.mulA, p.s1.mulA, p.s2.mulA, p.s3.mulA⟩

private def RedPoly20.mulB (p : RedPoly20) : RedPoly20 :=
  let a1 := p.s3.mulA
  let a2 := a1.mulA
  let a3 := a2.mulA
  let a4 := a3.mulA
  ⟨(p.s3.smul (-15)).sub a4, p.s0.sub a3, p.s1.sub a2, p.s2.sub a1⟩

private def RedPoly20.mulSlice (s : Slice5) (q : RedPoly20) : RedPoly20 :=
  let q1 := q.mulA
  let q2 := q1.mulA
  let q3 := q2.mulA
  let q4 := q3.mulA
  ((((q.smul s.c0).add (q1.smul s.c1)).add (q2.smul s.c2)).add (q3.smul s.c3)).add (q4.smul s.c4)

private def RedPoly20.mul (p q : RedPoly20) : RedPoly20 :=
  let qb1 := q.mulB
  let qb2 := qb1.mulB
  let qb3 := qb2.mulB
  (((mulSlice p.s0 q).add (mulSlice p.s1 qb1)).add (mulSlice p.s2 qb2)).add (mulSlice p.s3 qb3)

private def RedPoly20.eval {E : Type*} [CommRing E] (a b : E) (p : RedPoly20) : E :=
  p.s0.eval a + p.s1.eval a * b + p.s2.eval a * b ^ 2 + p.s3.eval a * b ^ 3

private lemma RedPoly20.eval_add {E : Type*} [CommRing E] (a b : E) (p q : RedPoly20) :
    (p.add q).eval a b = p.eval a b + q.eval a b := by
  simp only [RedPoly20.eval, RedPoly20.add, Slice5.eval_add]
  ring

private lemma RedPoly20.eval_smul {E : Type*} [CommRing E] (a b : E) (k : ℤ) (p : RedPoly20) :
    (p.smul k).eval a b = (k : E) * p.eval a b := by
  simp only [RedPoly20.eval, RedPoly20.smul, Slice5.eval_smul]
  ring

private lemma RedPoly20.eval_mulA {E : Type*} [CommRing E] {a b : E}
    (ha : a ^ 5 + 15 * a + 12 = 0) (p : RedPoly20) :
    p.mulA.eval a b = a * p.eval a b := by
  simp only [RedPoly20.eval, RedPoly20.mulA, Slice5.eval_mulA ha]
  ring

private lemma RedPoly20.eval_mulB {E : Type*} [CommRing E] {a b : E}
    (ha : a ^ 5 + 15 * a + 12 = 0)
    (hb : b ^ 4 + a * b ^ 3 + a ^ 2 * b ^ 2 + a ^ 3 * b + a ^ 4 + 15 = 0)
    (p : RedPoly20) : p.mulB.eval a b = b * p.eval a b := by
  simp only [RedPoly20.eval, RedPoly20.mulB, Slice5.eval_sub, Slice5.eval_smul,
    Slice5.eval_mulA ha, Int.cast_neg, Int.cast_ofNat]
  linear_combination -(p.s3.eval a) * hb

private lemma RedPoly20.eval_mulSlice {E : Type*} [CommRing E] {a b : E}
    (ha : a ^ 5 + 15 * a + 12 = 0) (s : Slice5) (q : RedPoly20) :
    (RedPoly20.mulSlice s q).eval a b = s.eval a * q.eval a b := by
  simp only [RedPoly20.mulSlice, RedPoly20.eval_add, RedPoly20.eval_smul, RedPoly20.eval_mulA ha,
    Slice5.eval]
  ring

private lemma RedPoly20.eval_mul {E : Type*} [CommRing E] {a b : E}
    (ha : a ^ 5 + 15 * a + 12 = 0)
    (hb : b ^ 4 + a * b ^ 3 + a ^ 2 * b ^ 2 + a ^ 3 * b + a ^ 4 + 15 = 0) (p q : RedPoly20) :
    (p.mul q).eval a b = p.eval a b * q.eval a b := by
  simp only [RedPoly20.mul, RedPoly20.eval_add, RedPoly20.eval_mulSlice ha,
    RedPoly20.eval_mulB ha hb]
  conv_rhs => rw [RedPoly20.eval]
  ring

/-- Explicit integer tables for `120 * r₂`, `120 * r₃`, `120 * r₄` in `ℤ[a, b]`. -/
private def rootP2 : RedPoly20 :=
  ⟨⟨36, 0, -12, -24, 0⟩, ⟨-36, 6, -39, 6, -3⟩, ⟨12, -24, 0, -6, 2⟩, ⟨12, -6, -3, 0, 3⟩⟩

private def rootP3 : RedPoly20 :=
  ⟨⟨-36, -108, -36, 12, 0⟩, ⟨-108, -78, 18, 0, 0⟩, ⟨-36, 18, 0, 6, 0⟩, ⟨12, 0, 6, 2, 0⟩⟩

private def rootP4 : RedPoly20 :=
  ⟨⟨0, -12, 48, 12, 0⟩, ⟨24, 72, 21, -6, 3⟩, ⟨24, 6, 0, 0, -2⟩, ⟨-24, 6, -3, -2, -3⟩⟩

private def targetS1 : RedPoly20 :=
  ⟨⟨0, -120, 0, 0, 0⟩, ⟨-120, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩

private def targetS2 : RedPoly20 :=
  ⟨⟨0, 0, 14400, 0, 0⟩, ⟨0, 14400, 0, 0, 0⟩, ⟨14400, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩

private def targetS3 : RedPoly20 :=
  ⟨⟨0, 0, 0, -1728000, 0⟩, ⟨0, 0, -1728000, 0, 0⟩, ⟨0, -1728000, 0, 0, 0⟩,
    ⟨-1728000, 0, 0, 0, 0⟩⟩

private lemma root_tables_s1 : (rootP2.add rootP3).add rootP4 = targetS1 := by decide

private lemma root_tables_s2 :
    ((rootP2.mul rootP3).add (rootP2.mul rootP4)).add (rootP3.mul rootP4) = targetS2 := by decide

private lemma root_tables_s3 : rootP2.mul (rootP3.mul rootP4) = targetS3 := by decide

private lemma eval_quintic_factors {E : Type*} [Field E] [CharZero E] {a b : E}
    (ha : a ^ 5 + 15 * a + 12 = 0)
    (hb : b ^ 4 + a * b ^ 3 + a ^ 2 * b ^ 2 + a ^ 3 * b + a ^ 4 + 15 = 0) :
    let r₂ : E := rootP2.eval a b / 120
    let r₃ : E := rootP3.eval a b / 120
    let r₄ : E := rootP4.eval a b / 120
    (X ^ 5 + C 15 * X + C 12 : E[X]) =
      (X - C a) * (X - C b) * (X - C r₂) * (X - C r₃) * (X - C r₄) := by
  intro r₂ r₃ r₄
  have h120 : (120 : E) ≠ 0 := by norm_num
  have hs1 : r₂ + r₃ + r₄ = -(a + b) := by
    have h := congr_arg (RedPoly20.eval a b) root_tables_s1
    rw [RedPoly20.eval_add, RedPoly20.eval_add] at h
    have ht : targetS1.eval a b = -120 * (a + b) := by
      simp only [targetS1, RedPoly20.eval, Slice5.eval, Int.cast_zero, Int.cast_neg, Int.cast_ofNat]
      ring
    rw [ht] at h
    dsimp only [r₂, r₃, r₄]
    field_simp [h120]
    linear_combination h
  have hs2 : r₂ * r₃ + r₂ * r₄ + r₃ * r₄ = a ^ 2 + a * b + b ^ 2 := by
    have h := congr_arg (RedPoly20.eval a b) root_tables_s2
    rw [RedPoly20.eval_add, RedPoly20.eval_add, RedPoly20.eval_mul ha hb,
      RedPoly20.eval_mul ha hb, RedPoly20.eval_mul ha hb] at h
    have ht : targetS2.eval a b = 120 ^ 2 * (a ^ 2 + a * b + b ^ 2) := by
      simp only [targetS2, RedPoly20.eval, Slice5.eval, Int.cast_zero, Int.cast_ofNat]
      ring
    rw [ht] at h
    dsimp only [r₂, r₃, r₄]
    field_simp [h120]
    linear_combination h
  have hs3 : r₂ * r₃ * r₄ = -(a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by
    have h := congr_arg (RedPoly20.eval a b) root_tables_s3
    rw [RedPoly20.eval_mul ha hb, RedPoly20.eval_mul ha hb] at h
    have ht : targetS3.eval a b = -(120 ^ 3) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by
      simp only [targetS3, RedPoly20.eval, Slice5.eval, Int.cast_zero, Int.cast_neg, Int.cast_ofNat]
      ring
    rw [ht] at h
    dsimp only [r₂, r₃, r₄]
    field_simp [h120]
    linear_combination h
  have hcub : (X - C r₂) * (X - C r₃) * (X - C r₄) =
      X ^ 3 + C (a + b) * X ^ 2 + C (a ^ 2 + a * b + b ^ 2) * X +
        C (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by
    have hexp : (X - C r₂) * (X - C r₃) * (X - C r₄) =
        X ^ 3 - C (r₂ + r₃ + r₄) * X ^ 2 + C (r₂ * r₃ + r₂ * r₄ + r₃ * r₄) * X -
          C (r₂ * r₃ * r₄) := by
      simp only [map_add, map_mul]
      ring
    rw [hexp, hs1, hs2, hs3, map_neg, map_neg]
    ring
  have hfull : (X - C a) * (X - C b) *
      (X ^ 3 + C (a + b) * X ^ 2 + C (a ^ 2 + a * b + b ^ 2) * X +
        C (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3)) =
      X ^ 5 + C 15 * X + C 12 := by
    have hca : C (a ^ 5 + 15 * a + 12) = 0 := by rw [ha, map_zero]
    have hcb : C (b ^ 4 + a * b ^ 3 + a ^ 2 * b ^ 2 + a ^ 3 * b + a ^ 4 + 15) = 0 := by
      rw [hb, map_zero]
    simp only [map_add, map_mul, map_pow, map_ofNat] at hca hcb ⊢
    linear_combination -(X - C a) * hcb - hca
  calc
    (X ^ 5 + C 15 * X + C 12 : E[X]) =
        (X - C a) * (X - C b) *
          (X ^ 3 + C (a + b) * X ^ 2 + C (a ^ 2 + a * b + b ^ 2) * X +
            C (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3)) := hfull.symm
    _ = (X - C a) * (X - C b) * ((X - C r₂) * (X - C r₃) * (X - C r₄)) := by rw [hcub]
    _ = (X - C a) * (X - C b) * (X - C r₂) * (X - C r₃) * (X - C r₄) := by ring

/-! ### Part 5: Discriminant square identity and odd permutation in `fRat.Gal` -/

private lemma quintic_discriminant_sq {E : Type*} [Field E] [CharZero E] (r : Fin 5 → E)
    (hfac : (X ^ 5 + C 15 * X + C 12 : E[X]) = ∏ k : Fin 5, (X - C (r k))) :
    (∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, (r i - r j)) ^ 2 = 5 * (7200 : E) ^ 2 := by
  have hfac5 : (X ^ 5 + C 15 * X + C 12 : E[X]) =
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) * (X - C (r 3)) * (X - C (r 4)) := by
    rw [hfac, Fin.prod_univ_five]
  have hroot (k : Fin 5) : r k ^ 5 + 15 * r k + 12 = 0 := by
    have h := congr_arg (Polynomial.eval (r k)) hfac
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub] at h
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (sub_self (r k))] at h
    exact h
  have hprod0 : r 0 * r 1 * r 2 * r 3 * r 4 = -12 := by
    have h := congr_arg (Polynomial.eval 0) hfac5
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub] at h
    linear_combination h
  have hprod_add_one : (r 0 + 1) * (r 1 + 1) * (r 2 + 1) * (r 3 + 1) * (r 4 + 1) = 4 := by
    have h := congr_arg (Polynomial.eval (-1)) hfac5
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub] at h
    linear_combination h
  have hderiv : (5 * X ^ 4 + C 15 : E[X]) =
      (X - C (r 1)) * (X - C (r 2)) * (X - C (r 3)) * (X - C (r 4)) +
      (X - C (r 0)) * (X - C (r 2)) * (X - C (r 3)) * (X - C (r 4)) +
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 3)) * (X - C (r 4)) +
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) * (X - C (r 4)) +
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) * (X - C (r 3)) := by
    have hd := congr_arg Polynomial.derivative hfac5
    simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_sub,
      Nat.cast_ofNat, mul_one, zero_mul, add_zero, zero_add, sub_zero] at hd
    have h5 : (C (5 : E) : E[X]) = 5 := map_ofNat C 5
    rw [h5] at hd
    linear_combination hd
  have hd0 : 5 * r 0 ^ 4 + 15 =
      (r 0 - r 1) * (r 0 - r 2) * (r 0 - r 3) * (r 0 - r 4) := by
    have h := congr_arg (Polynomial.eval (r 0)) hderiv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub] at h
    linear_combination h
  have hd1 : 5 * r 1 ^ 4 + 15 =
      (r 1 - r 0) * (r 1 - r 2) * (r 1 - r 3) * (r 1 - r 4) := by
    have h := congr_arg (Polynomial.eval (r 1)) hderiv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub] at h
    linear_combination h
  have hd2 : 5 * r 2 ^ 4 + 15 =
      (r 2 - r 0) * (r 2 - r 1) * (r 2 - r 3) * (r 2 - r 4) := by
    have h := congr_arg (Polynomial.eval (r 2)) hderiv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub] at h
    linear_combination h
  have hd3 : 5 * r 3 ^ 4 + 15 =
      (r 3 - r 0) * (r 3 - r 1) * (r 3 - r 2) * (r 3 - r 4) := by
    have h := congr_arg (Polynomial.eval (r 3)) hderiv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub] at h
    linear_combination h
  have hd4 : 5 * r 4 ^ 4 + 15 =
      (r 4 - r 0) * (r 4 - r 1) * (r 4 - r 2) * (r 4 - r 3) := by
    have h := congr_arg (Polynomial.eval (r 4)) hderiv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub] at h
    linear_combination h
  have hdelta_expand :
      ∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, (r i - r j) =
        (r 0 - r 1) * (r 0 - r 2) * (r 0 - r 3) * (r 0 - r 4) *
        (r 1 - r 2) * (r 1 - r 3) * (r 1 - r 4) *
        (r 2 - r 3) * (r 2 - r 4) * (r 3 - r 4) := by
    rw [Fin.prod_univ_five]
    have h0 : Finset.Ioi (0 : Fin 5) = {1, 2, 3, 4} := by decide
    have h1 : Finset.Ioi (1 : Fin 5) = {2, 3, 4} := by decide
    have h2 : Finset.Ioi (2 : Fin 5) = {3, 4} := by decide
    have h3 : Finset.Ioi (3 : Fin 5) = {4} := by decide
    have h4 : Finset.Ioi (4 : Fin 5) = ∅ := by decide
    rw [h0, h1, h2, h3, h4]
    simp only [Finset.prod_insert (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
      Finset.prod_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
      Finset.prod_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
      Finset.prod_singleton, Finset.prod_empty, mul_one]
    ac_rfl
  have hprod_deriv :
      (5 * r 0 ^ 4 + 15) * (5 * r 1 ^ 4 + 15) * (5 * r 2 ^ 4 + 15) *
        (5 * r 3 ^ 4 + 15) * (5 * r 4 ^ 4 + 15) =
        (∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, (r i - r j)) ^ 2 := by
    rw [hd0, hd1, hd2, hd3, hd4, hdelta_expand]
    have hflip (x y : E) : y - x = -(x - y) := (neg_sub x y).symm
    rw [hflip (r 0) (r 1), hflip (r 0) (r 2), hflip (r 1) (r 2), hflip (r 0) (r 3),
      hflip (r 1) (r 3), hflip (r 2) (r 3), hflip (r 0) (r 4), hflip (r 1) (r 4),
      hflip (r 2) (r 4), hflip (r 3) (r 4)]
    generalize r 0 - r 1 = d01
    generalize r 0 - r 2 = d02
    generalize r 0 - r 3 = d03
    generalize r 0 - r 4 = d04
    generalize r 1 - r 2 = d12
    generalize r 1 - r 3 = d13
    generalize r 1 - r 4 = d14
    generalize r 2 - r 3 = d23
    generalize r 2 - r 4 = d24
    generalize r 3 - r 4 = d34
    ring
  have hterm (k : Fin 5) : r k * (5 * r k ^ 4 + 15) = -60 * (r k + 1) := by
    linear_combination 5 * hroot k
  have hmul_prod :
      (r 0 * r 1 * r 2 * r 3 * r 4) *
        ((5 * r 0 ^ 4 + 15) * (5 * r 1 ^ 4 + 15) * (5 * r 2 ^ 4 + 15) *
          (5 * r 3 ^ 4 + 15) * (5 * r 4 ^ 4 + 15)) = (-60 : E) ^ 5 * 4 := by
    calc
      (r 0 * r 1 * r 2 * r 3 * r 4) *
          ((5 * r 0 ^ 4 + 15) * (5 * r 1 ^ 4 + 15) * (5 * r 2 ^ 4 + 15) *
            (5 * r 3 ^ 4 + 15) * (5 * r 4 ^ 4 + 15)) =
          (r 0 * (5 * r 0 ^ 4 + 15)) * (r 1 * (5 * r 1 ^ 4 + 15)) *
          (r 2 * (5 * r 2 ^ 4 + 15)) * (r 3 * (5 * r 3 ^ 4 + 15)) *
          (r 4 * (5 * r 4 ^ 4 + 15)) := by ring
      _ = (-60 * (r 0 + 1)) * (-60 * (r 1 + 1)) * (-60 * (r 2 + 1)) *
          (-60 * (r 3 + 1)) * (-60 * (r 4 + 1)) := by
        rw [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4]
      _ = (-60 : E) ^ 5 * ((r 0 + 1) * (r 1 + 1) * (r 2 + 1) * (r 3 + 1) * (r 4 + 1)) := by ring
      _ = (-60 : E) ^ 5 * 4 := by rw [hprod_add_one]
  rw [hprod0, hprod_deriv] at hmul_prod
  linear_combination -hmul_prod / 12

private lemma rat_sq_ne_five (q : ℚ) : q ^ 2 ≠ 5 := by
  intro hq
  have hnum : (q.num : ℚ) ^ 2 = 5 * (q.den : ℚ) ^ 2 := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq_eq : q = q.num / q.den := (Rat.num_div_den q).symm
    rw [hq_eq, div_pow] at hq
    exact (div_eq_iff (pow_ne_zero 2 hden)).mp hq
  have hint : q.num ^ 2 = 5 * (q.den : ℤ) ^ 2 := by exact_mod_cast hnum
  have hnat : q.num.natAbs ^ 2 = 5 * q.den ^ 2 := by
    have h := congr_arg Int.natAbs hint
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  have h5_prime : Nat.Prime 5 := by decide
  have h5_dvd_num : 5 ∣ q.num.natAbs :=
    h5_prime.dvd_of_dvd_pow ⟨q.den ^ 2, hnat⟩
  rcases h5_dvd_num with ⟨k, hk⟩
  rw [hk] at hnat
  have hden_sq : q.den ^ 2 = 5 * k ^ 2 := by linarith
  have h5_dvd_den : 5 ∣ q.den :=
    h5_prime.dvd_of_dvd_pow ⟨k ^ 2, hden_sq⟩
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have h5_dvd_one : 5 ∣ 1 := Nat.dvd_gcd (hk ▸ dvd_mul_right 5 k) h5_dvd_den |>.trans
    (by rw [hcop.gcd_eq_one])
  omega

private lemma perm_prod_sub_eq_sign_mul {E : Type*} [CommRing E] (r : Fin 5 → E)
    (π : Equiv.Perm (Fin 5)) :
    ∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, (r (π i) - r (π j)) =
      (Equiv.Perm.sign π : E) * ∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, (r i - r j) := by
  let S : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hprod_S (g : Fin 5 → E) :
      ∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, (g i - g j) = ∏ p ∈ S, (g p.1 - g p.2) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun x _ ↦ (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_Ioi.mp (Finset.mem_sigma.mp hx).2
    · intro x₁ _ x₂ _ h
      cases x₁; cases x₂
      simp only [Prod.mk.injEq] at h
      cases h.1; cases h.2; rfl
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hp⟩, rfl⟩
    · intro x _; rfl
  have hsign_S :
      (Equiv.Perm.sign π : E) =
        ∏ p ∈ S, (if π p.1 < π p.2 then (1 : E) else -1) := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
    push_cast
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun x _ ↦ (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_Ioi.mp (Finset.mem_sigma.mp hx).2
    · intro x₁ _ x₂ _ h
      cases x₁; cases x₂
      simp only [Prod.mk.injEq] at h
      cases h.1; cases h.2; rfl
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hp⟩, rfl⟩
    · intro x _
      split_ifs <;> simp
  rw [hprod_S (fun i ↦ r (π i)), hprod_S r, hsign_S]
  have hswap : ∀ p ∈ S,
      r (π p.1) - r (π p.2) =
        (if π p.1 < π p.2 then (1 : E) else -1) *
          (if π p.1 < π p.2 then r (π p.1) - r (π p.2) else r (π p.2) - r (π p.1)) := by
    intro p _
    split_ifs <;> ring
  rw [Finset.prod_congr rfl hswap, Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_bij (fun p _ ↦ if π p.1 < π p.2 then (π p.1, π p.2) else (π p.2, π p.1))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) (fun heq ↦ ne_of_lt hp (π.injective heq.symm))
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    split_ifs at h with h1 h2 h2
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext (π.injective h.1) (π.injective h.2)
    · simp only [Prod.mk.injEq] at h
      have h1' : p₁.1 = p₂.2 := π.injective h.1
      have h2' : p₁.2 = p₂.1 := π.injective h.2
      exact absurd (lt_trans (h2' ▸ hp₁) (h1' ▸ hp₂)) (lt_irrefl _)
    · simp only [Prod.mk.injEq] at h
      have h1' : p₁.2 = p₂.1 := π.injective h.1
      have h2' : p₁.1 = p₂.2 := π.injective h.2
      exact absurd (lt_trans (h1' ▸ hp₂) (h2' ▸ hp₁)) (lt_irrefl _)
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext (π.injective h.2) (π.injective h.1)
  · intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    by_cases hlt : π.symm q.1 < π.symm q.2
    · refine ⟨(π.symm q.1, π.symm q.2), ?_, ?_⟩
      · simp [S, hlt]
      · simp [hq]
    · have hgt : π.symm q.2 < π.symm q.1 :=
        lt_of_le_of_ne (not_lt.mp hlt) (fun heq ↦ ne_of_lt hq (π.symm.injective heq.symm))
      refine ⟨(π.symm q.2, π.symm q.1), ?_, ?_⟩
      · simp [S, hgt]
      · have hnot : ¬ q.2 < q.1 := not_lt.mpr (le_of_lt hq)
        simp [hnot]
  · intro p _
    split_ifs <;> rfl

/-! ### Part 6: Main theorem `df_14_8_6` -/

/-- Dummit–Foote Exercise 14.8.6 (`DF_14_8_6`, §5.1.3, `main.tex:781`): the Galois group of
`x⁵ + 15x + 12` over `ℚ` is isomorphic to the presented Frobenius group `F₂₀` of order 20. -/
theorem df_14_8_6 : Nonempty ((X ^ 5 + 15 * X + 12 : ℚ[X]).Gal ≃* F₂₀) := by
  change Nonempty (fRat.Gal ≃* F₂₀)
  let E := fRat.SplittingField
  have hirr : Irreducible fRat := quintic_irreducible
  have hsep : fRat.Separable := hirr.separable
  have hmonic : fRat.Monic := by
    rw [← fInt_map_eq_fRat]
    exact fInt_monic.map (Int.castRingHom ℚ)
  have hdeg : fRat.natDegree = 5 := by
    rw [← fInt_map_eq_fRat, fInt_monic.natDegree_map, fInt_natDegree]
  have hsplits : (fRat.map (algebraMap ℚ E)).Splits := Polynomial.SplittingField.splits fRat
  have hcard_roots : (fRat.map (algebraMap ℚ E)).roots.card = 5 := by
    rw [← hsplits.natDegree_eq_card_roots, hmonic.natDegree_map, hdeg]
  have hnodup : (fRat.map (algebraMap ℚ E)).roots.Nodup :=
    Polynomial.nodup_roots hsep.map
  obtain ⟨a, ha_mem⟩ : ∃ a : E, a ∈ (fRat.map (algebraMap ℚ E)).roots := by
    have hne : (fRat.map (algebraMap ℚ E)).roots ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hcard_roots; omega
    exact Multiset.exists_mem_of_ne_zero hne
  obtain ⟨b, hb_mem, hab⟩ : ∃ b : E, b ∈ (fRat.map (algebraMap ℚ E)).roots ∧ b ≠ a := by
    by_contra hall
    push Not at hall
    have hle1 : (fRat.map (algebraMap ℚ E)).roots.card ≤ 1 := by
      have hsub : (fRat.map (algebraMap ℚ E)).roots ≤ {a} := by
        rw [Multiset.le_iff_subset hnodup]
        intro x hx
        simp [hall x hx]
      exact le_trans (Multiset.card_le_card hsub) (by simp)
    omega
  have hf_map : fRat.map (algebraMap ℚ E) = X ^ 5 + C 15 * X + C 12 := by
    have h15 : (15 : E[X]) = C 15 := (map_ofNat C 15).symm
    have h12 : (12 : E[X]) = C 12 := (map_ofNat C 12).symm
    simp only [fRat, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_ofNat, Polynomial.map_X, h15, h12]
  have ha_eq : a ^ 5 + 15 * a + 12 = 0 := by
    have h := (Polynomial.mem_roots (hmonic.map (algebraMap ℚ E)).ne_zero).mp ha_mem
    rw [Polynomial.IsRoot.def, hf_map] at h
    simpa [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] using h
  have hb_eq_5 : b ^ 5 + 15 * b + 12 = 0 := by
    have h := (Polynomial.mem_roots (hmonic.map (algebraMap ℚ E)).ne_zero).mp hb_mem
    rw [Polynomial.IsRoot.def, hf_map] at h
    simpa [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] using h
  have hb_eq : b ^ 4 + a * b ^ 3 + a ^ 2 * b ^ 2 + a ^ 3 * b + a ^ 4 + 15 = 0 := by
    have hdiff : (b - a) * (b ^ 4 + a * b ^ 3 + a ^ 2 * b ^ 2 + a ^ 3 * b + a ^ 4 + 15) = 0 := by
      linear_combination hb_eq_5 - ha_eq
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hab)
  let r₂ : E := rootP2.eval a b / 120
  let r₃ : E := rootP3.eval a b / 120
  let r₄ : E := rootP4.eval a b / 120
  let r : Fin 5 → E := ![a, b, r₂, r₃, r₄]
  have hfac_prod : (X ^ 5 + C 15 * X + C 12 : E[X]) = ∏ k : Fin 5, (X - C (r k)) := by
    have h := eval_quintic_factors ha_eq hb_eq
    rw [Fin.prod_univ_five]
    simpa [r, r₂, r₃, r₄, mul_assoc] using h
  -- Step 1: 5 ∣ Nat.card fRat.Gal and Nat.card fRat.Gal ≤ 20
  have hcard_gal : Nat.card fRat.Gal = Module.finrank ℚ E :=
    Polynomial.Gal.card_of_separable hsep
  let K : IntermediateField ℚ E := IntermediateField.adjoin ℚ {a}
  have ha_int : IsIntegral ℚ a := IsAlgebraic.isIntegral ⟨fRat, hmonic.ne_zero, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hf_map]
    simpa [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] using ha_eq⟩
  have hmin_a : minpoly ℚ a = fRat := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ hmonic).symm
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hf_map]
    simpa [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] using ha_eq
  have hfinK : Module.finrank ℚ K = 5 := by
    rw [IntermediateField.adjoin.finrank ha_int, hmin_a, hdeg]
  have h5_dvd : 5 ∣ Nat.card fRat.Gal := by
    rw [hcard_gal, ← hfinK]
    exact ⟨Module.finrank K E, (Module.finrank_mul_finrank ℚ K E).symm⟩
  -- Adjoin b over K and show L = ⊤ so finrank ℚ E ≤ 20
  let L : IntermediateField K E := IntermediateField.adjoin K {b}
  let aK : K := ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩
  let gK : K[X] :=
    X ^ 4 + C aK * X ^ 3 + C (aK ^ 2) * X ^ 2 + C (aK ^ 3) * X + C (aK ^ 4 + 15)
  have hgK_ne : gK ≠ 0 := by
    intro h0
    have hc4 := congr_arg (fun p : K[X] ↦ p.coeff 4) h0
    have hcoeff : gK.coeff 4 = 1 := by
      simp only [gK, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    rw [hcoeff] at hc4
    exact one_ne_zero hc4
  have hgK_deg : gK.natDegree ≤ 4 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hb_root_gK : Polynomial.aeval b gK = 0 := by
    simp only [gK, map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, Polynomial.aeval_C]
    change b ^ 4 + a * b ^ 3 + a ^ 2 * b ^ 2 + a ^ 3 * b + (a ^ 4 + 15) = 0
    linear_combination hb_eq
  have hb_intK : IsIntegral K b := IsAlgebraic.isIntegral ⟨gK, hgK_ne, hb_root_gK⟩
  have hfinKL : Module.finrank K L ≤ 4 := by
    rw [IntermediateField.adjoin.finrank hb_intK]
    exact le_trans (Polynomial.natDegree_le_of_dvd (minpoly.dvd K b hb_root_gK) hgK_ne) hgK_deg
  have hmemL_a : a ∈ L := L.algebraMap_mem aK
  have hmemL_b : b ∈ L := IntermediateField.mem_adjoin_simple_self K b
  have hmemL_poly (p : RedPoly20) : p.eval a b ∈ L := by
    have hslice (s : Slice5) : s.eval a ∈ L := by
      simp only [Slice5.eval]
      exact L.add_mem (L.add_mem (L.add_mem (L.add_mem (intCast_mem L _)
        (L.mul_mem (intCast_mem L _) hmemL_a))
        (L.mul_mem (intCast_mem L _) (pow_mem hmemL_a 2)))
        (L.mul_mem (intCast_mem L _) (pow_mem hmemL_a 3)))
        (L.mul_mem (intCast_mem L _) (pow_mem hmemL_a 4))
    simp only [RedPoly20.eval]
    exact L.add_mem (L.add_mem (L.add_mem (hslice p.s0)
      (L.mul_mem (hslice p.s1) hmemL_b))
      (L.mul_mem (hslice p.s2) (pow_mem hmemL_b 2)))
      (L.mul_mem (hslice p.s3) (pow_mem hmemL_b 3))
  have hmemL_120 : (120 : E) ∈ L := by
    have h := natCast_mem L 120
    simpa only [Nat.cast_ofNat] using h
  have hmemL_r (k : Fin 5) : r k ∈ L := by
    fin_cases k
    · exact hmemL_a
    · exact hmemL_b
    · exact L.div_mem (hmemL_poly rootP2) hmemL_120
    · exact L.div_mem (hmemL_poly rootP3) hmemL_120
    · exact L.div_mem (hmemL_poly rootP4) hmemL_120
  have hrootSet_sub : fRat.rootSet E ⊆ (L.restrictScalars ℚ : Set E) := by
    intro x hx
    have h0 : (fRat.map (algebraMap ℚ E)).eval x = 0 := by
      have := (Polynomial.mem_rootSet.mp hx).2
      rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at this
    rw [hf_map, hfac_prod, Polynomial.eval_prod] at h0
    rcases Finset.prod_eq_zero_iff.mp h0 with ⟨k, _, hk⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
    rw [hk]
    exact hmemL_r k
  have hL_top : L.restrictScalars ℚ = ⊤ := by
    apply top_unique
    have hadj : Algebra.adjoin ℚ (fRat.rootSet E) = ⊤ :=
      Polynomial.SplittingField.adjoin_rootSet fRat
    intro x _
    have hx : x ∈ Algebra.adjoin ℚ (fRat.rootSet E) := hadj.symm ▸ Algebra.mem_top
    have hle : Algebra.adjoin ℚ (fRat.rootSet E) ≤ (L.restrictScalars ℚ).toSubalgebra :=
      Algebra.adjoin_le hrootSet_sub
    exact hle hx
  have hfinE_le : Module.finrank ℚ E ≤ 20 := by
    have h1 : Module.finrank ℚ (L.restrictScalars ℚ) = Module.finrank ℚ E := by
      rw [hL_top]
      exact LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    rw [← h1]
    change Module.finrank ℚ L ≤ 20
    rw [← Module.finrank_mul_finrank ℚ K L, hfinK]
    omega
  have hcard_le : Nat.card fRat.Gal ≤ 20 := hcard_gal ▸ hfinE_le
  -- Step 2: Bijection Fin 5 ≃ fRat.rootSet E and odd permutation via discriminant
  have hr_root (k : Fin 5) : r k ∈ fRat.rootSet E := by
    rw [Polynomial.mem_rootSet]
    refine ⟨hmonic.ne_zero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hf_map, hfac_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  have hr_inj : Function.Injective r := by
    classical
    have hmult : (fRat.map (algebraMap ℚ E)).roots = (Finset.univ.val.map r) := by
      rw [hf_map, hfac_prod, Polynomial.roots_prod]
      · simp [Polynomial.roots_X_sub_C]
      · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero (r k)
    have hnd : (Finset.univ.val.map r).Nodup := hmult ▸ hnodup
    intro i j hij
    by_contra hne
    have hcount := (Multiset.nodup_iff_count_le_one.mp hnd) (r i)
    have hge2 : 2 ≤ Multiset.count (r i) (Finset.univ.val.map r) := by
      have hsub : ({i, j} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
      have hle_m : ({i, j} : Finset (Fin 5)).val.map r ≤ Finset.univ.val.map r :=
        Multiset.map_le_map (Finset.val_le_iff.mpr hsub)
      have h1 : Multiset.count (r i) (({i, j} : Finset (Fin 5)).val.map r) = 2 := by
        have hp : ({i, j} : Finset (Fin 5)).val = i ::ₘ j ::ₘ 0 := by
          rw [Finset.insert_val_of_notMem (by simp [hne]), Finset.singleton_val]
          rfl
        rw [hp, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero, hij]
        simp
      exact h1 ▸ Multiset.count_le_of_le (r i) hle_m
    omega
  have hr_surj : ∀ x : fRat.rootSet E, ∃ k : Fin 5, r k = x.1 := by
    intro ⟨x, hx⟩
    have h0 : (fRat.map (algebraMap ℚ E)).eval x = 0 := by
      have := (Polynomial.mem_rootSet.mp hx).2
      rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at this
    rw [hf_map, hfac_prod, Polynomial.eval_prod] at h0
    rcases Finset.prod_eq_zero_iff.mp h0 with ⟨k, _, hk⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
    exact ⟨k, hk.symm⟩
  let rEquiv : Fin 5 ≃ fRat.rootSet E :=
    Equiv.ofBijective (fun k ↦ ⟨r k, hr_root k⟩)
      ⟨fun i j h ↦ hr_inj (congr_arg Subtype.val h),
        fun x ↦ let ⟨k, hk⟩ := hr_surj x; ⟨k, Subtype.ext hk⟩⟩
  have hact_map (σ : fRat.Gal) (x : fRat.rootSet E) : σ x.1 ∈ fRat.rootSet E := by
    rcases x with ⟨x, hx⟩
    rw [Polynomial.mem_rootSet] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have h := congr_arg σ hx.2
    simpa [Polynomial.aeval_algHom_apply] using h
  have hrEquiv_val (k : Fin 5) : (rEquiv k : E) = r k := rfl
  have hrEquiv_symm_val (x : fRat.rootSet E) : r (rEquiv.symm x) = x.1 :=
    congr_arg Subtype.val (rEquiv.apply_symm_apply x)
  let actFin5 : fRat.Gal →* Equiv.Perm (Fin 5) :=
    { toFun := fun σ ↦
        { toFun := fun k ↦ rEquiv.symm ⟨σ (r k), hact_map σ (rEquiv k)⟩
          invFun := fun k ↦ rEquiv.symm ⟨σ.symm (r k), hact_map σ.symm (rEquiv k)⟩
          left_inv := fun k ↦ by
            apply hr_inj
            dsimp only
            rw [hrEquiv_symm_val]
            dsimp only
            rw [hrEquiv_symm_val]
            exact σ.symm_apply_apply (r k)
          right_inv := fun k ↦ by
            apply hr_inj
            dsimp only
            rw [hrEquiv_symm_val]
            dsimp only
            rw [hrEquiv_symm_val]
            exact σ.apply_symm_apply (r k) }
      map_one' := by
        apply Equiv.ext
        intro k
        apply hr_inj
        change r (rEquiv.symm ⟨(1 : fRat.Gal) (r k), _⟩) = r k
        rw [hrEquiv_symm_val]
        rfl
      map_mul' := fun σ τ ↦ by
        apply Equiv.ext
        intro k
        apply hr_inj
        change r (rEquiv.symm ⟨(σ * τ) (r k), _⟩) =
          r (rEquiv.symm ⟨σ (r (rEquiv.symm ⟨τ (r k), _⟩)), _⟩)
        rw [hrEquiv_symm_val, hrEquiv_symm_val]
        dsimp only
        rw [hrEquiv_symm_val]
        rfl }
  have hact_spec (σ : fRat.Gal) (k : Fin 5) : σ (r k) = r (actFin5 σ k) :=
    (hrEquiv_symm_val ⟨σ (r k), hact_map σ (rEquiv k)⟩).symm
  have hact_inj : Function.Injective actFin5 := by
    intro σ τ hστ
    apply Polynomial.Gal.ext
    intro x hx
    rcases hr_surj ⟨x, hx⟩ with ⟨k, hk⟩
    have hkx : x = r k := hk.symm
    rw [hkx, hact_spec σ k, hact_spec τ k, hστ]
  have hodd : ∃ σ : fRat.Gal, Equiv.Perm.sign (actFin5 σ) = -1 := by
    by_contra hall
    push Not at hall
    have hall_one : ∀ σ : fRat.Gal, Equiv.Perm.sign (actFin5 σ) = 1 := fun σ ↦
      (Int.units_eq_one_or (Equiv.Perm.sign (actFin5 σ))).resolve_right (hall σ)
    let δ : E := ∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, (r i - r j)
    have hδ_fix : ∀ σ : Gal(E/ℚ), σ δ = δ := by
      intro σ
      let σg : fRat.Gal := σ
      have hmap : σ δ =
          ∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, (r (actFin5 σg i) - r (actFin5 σg j)) := by
        simp only [δ, map_prod, map_sub]
        refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
        change σg (r i) - σg (r j) = r (actFin5 σg i) - r (actFin5 σg j)
        rw [hact_spec σg i, hact_spec σg j]
      rw [hmap, perm_prod_sub_eq_sign_mul, hall_one σg]
      simp [δ]
    have : Normal ℚ E := Normal.of_isSplittingField fRat
    have : IsGalois ℚ E := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
    have hδ_mem : δ ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(E/ℚ)) := fun ⟨σ, _⟩ ↦ hδ_fix σ
    rw [IsGalois.fixedField_top] at hδ_mem
    rcases IntermediateField.mem_bot.mp hδ_mem with ⟨q, hq⟩
    have hδ_sq : δ ^ 2 = 5 * (7200 : E) ^ 2 := quintic_discriminant_sq r hfac_prod
    rw [← hq] at hδ_sq
    have hq_sq : q ^ 2 = 5 * 7200 ^ 2 := by
      apply (algebraMap ℚ E).injective
      simpa only [map_pow, map_mul, map_ofNat] using hδ_sq
    have hdiv : (q / 7200) ^ 2 = 5 := by
      rw [div_pow, hq_sq]
      norm_num
    exact rat_sq_ne_five (q / 7200) hdiv
  let H : Subgroup (Equiv.Perm (ZMod 5)) := actFin5.range
  let eGalH : fRat.Gal ≃* H :=
    MulEquiv.ofBijective actFin5.rangeRestrict
      ⟨fun _ _ h ↦ hact_inj (congr_arg Subtype.val h), actFin5.rangeRestrict_surjective⟩
  have hcardH : Nat.card H = Nat.card fRat.Gal := (Nat.card_congr eGalH.toEquiv).symm
  rcases hodd with ⟨σ₀, hσ₀⟩
  obtain ⟨eHF20⟩ := exists_mulEquiv_concreteF20_of_subgroup_perm_zmod5 H (hcardH ▸ h5_dvd)
    (hcardH ▸ hcard_le) ⟨actFin5 σ₀, ⟨σ₀, rfl⟩, hσ₀⟩
  exact ⟨eGalH.trans (eHF20.trans f20EquivConcrete.symm)⟩

end

end Papers.arxiv_2606_02588
