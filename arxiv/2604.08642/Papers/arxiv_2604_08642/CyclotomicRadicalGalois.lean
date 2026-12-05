module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Askold Khovanskii, "A necessary condition
   for solvability by radicals", arXiv:2604.08642, https://arxiv.org/abs/2604.08642. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.ZMod.Aut
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.GroupTheory.Commutator.Basic
import PaperLib.FieldTheory.GaloisGroups.RadicalAffine
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Galois Groups of Cyclotomic and Radical Splitting Fields

This module formalizes the Galois group embeddings and commutativity results for cyclotomic and
radical splitting extensions over fields of characteristic zero:

1. Identification of the automorphism group of the additive group `ZMod n` with the unit group
   `(ZMod n)ˣ` (in particular for `n > 1`).
2. Embedding of the Galois group `E ≃ₐ[K] E` of a splitting field `E` of `X ^ n - 1` (`n > 1`)
   into `(ZMod n)ˣ`, and commutativity of `E ≃ₐ[K] E` for all `n > 0`.
3. Embedding of the Galois group `E ≃ₐ[K] E` of a splitting field `E` of `X ^ n - C a` (`n > 1`)
   into `Multiplicative (ZMod n)` when `X ^ n - 1` splits over `K`, and commutativity of
   `E ≃ₐ[K] E`.
4. Embedding of the Galois group `E ≃ₐ[K] E` of a splitting field `E` of a product
   `∏ i : Fin m, (X ^ n - C (a i))` (`n > 1`) into `Multiplicative (Fin m → ZMod n)` when
   `X ^ n - 1` splits over `K`, together with commutativity for both `Fin`-indexed and
   `Finset`-indexed radical products.

## Main declarations

* `Papers.arxiv_2604_08642.addAutZModMulEquivUnits`: group isomorphism between
  `Multiplicative (AddAut (ZMod n))` and `(ZMod n)ˣ` for any `n : ℕ`.
* `Papers.arxiv_2604_08642.exists_subgroup_mulEquiv_units_of_isSplittingField_X_pow_sub_one`,
  `Papers.arxiv_2604_08642.isMulCommutative_of_isSplittingField_X_pow_sub_one`,
  `Papers.arxiv_2604_08642.isMulCommutative_of_isSplittingField_X_pow_sub_one_of_pos`:
  cyclotomic Galois group embedding into `(ZMod n)ˣ` and commutativity.
* `Papers.arxiv_2604_08642.exists_subgroup_mulEquiv_zmod_of_isSplittingField_X_pow_sub_C`,
  `Papers.arxiv_2604_08642.isMulCommutative_of_isSplittingField_X_pow_sub_C`:
  single-radical Kummer Galois group embedding into `Multiplicative (ZMod n)` and commutativity.
* `Papers.arxiv_2604_08642.exists_subgroup_mulEquiv_pi_zmod_of_isSplittingField_prod`,
  `Papers.arxiv_2604_08642.isMulCommutative_of_isSplittingField_prod`,
  `Papers.arxiv_2604_08642.isMulCommutative_of_isSplittingField_prod_finset`:
  multi-radical Kummer Galois group embedding into `Multiplicative (Fin m → ZMod n)` and
  commutativity.

## Source correspondence

* `Some_results_of_Galois_theory.tex`, Section 8
  (`Galois groups of radical field extensions`):
  * `\label{addmul}`: `addAutZModMulEquivUnits`, `addAutZModMulEquivUnits_apply`,
    `addAutZModMulEquivUnits_symm_apply`.
  * `\label{uroots}`: `exists_subgroup_mulEquiv_units_of_isSplittingField_X_pow_sub_one`,
    `isMulCommutative_of_isSplittingField_X_pow_sub_one`,
    `isMulCommutative_of_isSplittingField_X_pow_sub_one_of_pos`.
  * `\label{rroot}`: `exists_subgroup_mulEquiv_zmod_of_isSplittingField_X_pow_sub_C`,
    `isMulCommutative_of_isSplittingField_X_pow_sub_C`.
  * `\label{rroots}`: `exists_subgroup_mulEquiv_pi_zmod_of_isSplittingField_prod`,
    `isMulCommutative_of_isSplittingField_prod`,
    `isMulCommutative_of_isSplittingField_prod_finset`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2604_08642

/-! ### Automorphisms of `ZMod n` -/

/-- For any `n : ℕ`, the multiplicative group `Multiplicative (AddAut (ZMod n))` of additive
automorphisms of `ZMod n` is isomorphic to the unit group `(ZMod n)ˣ` via evaluation at `1`. -/
def addAutZModMulEquivUnits (n : ℕ) :
    Multiplicative (AddAut (ZMod n)) ≃* (ZMod n)ˣ :=
  (ZMod.AddAutEquivUnits n).toMultiplicative.trans (MulEquiv.multiplicativeAdditive (ZMod n)ˣ)

/-- Forward evaluation of `addAutZModMulEquivUnits` sends an additive automorphism `φ` of
`ZMod n` to the unit whose underlying residue class is `φ 1`. -/
@[simp]
theorem addAutZModMulEquivUnits_apply (n : ℕ)
    (φ : Multiplicative (AddAut (ZMod n))) :
    ((addAutZModMulEquivUnits n φ : (ZMod n)ˣ) : ZMod n) = φ.toAdd 1 :=
  rfl

/-- Inverse evaluation of `addAutZModMulEquivUnits` sends a unit `u : (ZMod n)ˣ` to left
multiplication by `u` on `ZMod n`. -/
@[simp]
theorem addAutZModMulEquivUnits_symm_apply (n : ℕ)
    (u : (ZMod n)ˣ) (x : ZMod n) :
    ((addAutZModMulEquivUnits n).symm u).toAdd x = (u : ZMod n) * x :=
  rfl

/-! ### Private Helpers for Splitting Fields and Kummer Characters -/

private lemma isMulCommutative_of_exists_subgroup_mulEquiv {G M : Type*} [Group G] [CommGroup M]
    (h : ∃ H : Subgroup M, Nonempty (G ≃* H)) : IsMulCommutative G := by
  obtain ⟨H, ⟨e⟩⟩ := h
  exact ⟨⟨fun x y ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

private lemma subsingleton_algEquiv_of_splits {K E : Type*} [Field K] [Field E] [Algebra K E]
    {f : K[X]} (hf : f.Splits) (hE : IsSplittingField K E f) :
    Subsingleton (E ≃ₐ[K] E) := by
  have htop : (⊤ : Subalgebra K E) = ⊥ := (hE.splits_iff E f).mp hf
  refine ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ ?_⟩
  have hx : x ∈ (⊥ : Subalgebra K E) := htop ▸ (Algebra.mem_top : x ∈ (⊤ : Subalgebra K E))
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
  rw [AlgEquiv.commutes, AlgEquiv.commutes]

private lemma mem_rootSet_X_pow_sub_C_iff {K E : Type*} [Field K] [Field E] [Algebra K E]
    {n : ℕ} (hn : n ≠ 0) {b : K} {x : E} :
    x ∈ (X ^ n - C b : K[X]).rootSet E ↔ x ^ n = algebraMap K E b := by
  rw [mem_rootSet', and_iff_right ((monic_X_pow_sub_C b hn).map (algebraMap K E)).ne_zero,
    map_sub, aeval_X_pow, aeval_C, sub_eq_zero]

private lemma exists_isPrimitiveRoot_of_splits_X_pow_sub_one
    (K : Type*) [Field K] [CharZero K] (n : ℕ) (hn : 1 < n)
    (hroots : (X ^ n - 1 : K[X]).Splits) :
    ∃ ζ : K, IsPrimitiveRoot ζ n := by
  have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsplit : (((X ^ n - C (1 : K) : K[X]).map (algebraMap K K))).Splits := by
    simpa using hroots
  exact Polynomial.exists_isPrimitiveRoot_of_splits_X_pow_sub_C hnK one_ne_zero K hsplit

private lemma pow_val_natCast_eq_pow {E : Type*} [Field E] {n : ℕ} {ζ : E}
    (hζ : IsPrimitiveRoot ζ n) (m : ℕ) :
    ζ ^ (m : ZMod n).val = ζ ^ m := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div m n]
  rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

private noncomputable def kummerZModHomNonzero
    (K E : Type*) [Field K] [CharZero K] [Field E] [Algebra K E]
    (n : ℕ) [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (b : K) (hb : b ≠ 0)
    (hsplit : ((X ^ n - C b : K[X]).map (algebraMap K E)).Splits) :
    (E ≃ₐ[K] E) →* Multiplicative (ZMod n) :=
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hx₀ := Polynomial.exists_root_X_pow_sub_C_of_splits hnK hb E hsplit
  let x₀ : (X ^ n - C b).rootSet E := hx₀.choose
  let ζE : E := algebraMap K E ζ
  have hζE : IsPrimitiveRoot ζE n := hζ.map_of_injective (algebraMap K E).injective
  let e := Polynomial.radicalRootEquiv hb x₀ hζE
  let act : (E ≃ₐ[K] E) → (X ^ n - C b).rootSet E := fun σ ↦
    ⟨σ (x₀ : E), (mem_rootSet_X_pow_sub_C_iff (NeZero.ne n)).mpr <| by
      rw [← map_pow, (mem_rootSet_X_pow_sub_C_iff (NeZero.ne n)).mp x₀.2, AlgEquiv.commutes]⟩
  let c : (E ≃ₐ[K] E) → ZMod n := fun σ ↦ e.symm (act σ)
  have hc_spec (σ : E ≃ₐ[K] E) : ζE ^ (c σ).val * (x₀ : E) = σ (x₀ : E) := by
    have h := congrArg Subtype.val (e.apply_symm_apply (act σ))
    rw [Polynomial.coe_radicalRootEquiv_apply] at h
    exact h
  have hx₀_ne : (x₀ : E) ≠ 0 := hx₀.choose_spec.1
  have hc1 : c 1 = 0 := by
    have h1 : ζE ^ (c 1).val * (x₀ : E) = ζE ^ (0 : ZMod n).val * (x₀ : E) := by
      rw [hc_spec 1, AlgEquiv.one_apply, ZMod.val_zero, pow_zero, one_mul]
    exact ZMod.val_injective n
      (hζE.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (mul_right_cancel₀ hx₀_ne h1))
  have hcmul (σ τ : E ≃ₐ[K] E) : c (σ * τ) = c σ + c τ := by
    have hστ : ζE ^ (c (σ * τ)).val * (x₀ : E) = ζE ^ (c σ + c τ).val * (x₀ : E) := by
      rw [hc_spec (σ * τ), AlgEquiv.mul_apply, ← hc_spec τ, map_mul, map_pow]
      have hfix : σ ζE = ζE := AlgEquiv.commutes σ ζ
      rw [hfix, ← hc_spec σ]
      have hcast : (c σ + c τ : ZMod n) = (((c σ).val + (c τ).val : ℕ) : ZMod n) := by
        push_cast
        simp
      rw [hcast, pow_val_natCast_eq_pow hζE, pow_add]
      ring
    exact ZMod.val_injective n
      (hζE.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (mul_right_cancel₀ hx₀_ne hστ))
  { toFun := fun σ ↦ Multiplicative.ofAdd (c σ)
    map_one' := by rw [hc1, ofAdd_zero]
    map_mul' := fun σ τ ↦ by rw [hcmul, ofAdd_add] }

private lemma eq_of_kummerZModHomNonzero_eq_one
    (K E : Type*) [Field K] [CharZero K] [Field E] [Algebra K E]
    (n : ℕ) [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (b : K) (hb : b ≠ 0)
    (hsplit : ((X ^ n - C b : K[X]).map (algebraMap K E)).Splits)
    {σ : E ≃ₐ[K] E} (hσ : kummerZModHomNonzero K E n hζ b hb hsplit σ = 1)
    {x : E} (hx : x ∈ (X ^ n - C b : K[X]).rootSet E) :
    σ x = x := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hx₀ := Polynomial.exists_root_X_pow_sub_C_of_splits hnK hb E hsplit
  let x₀ : (X ^ n - C b).rootSet E := hx₀.choose
  let ζE : E := algebraMap K E ζ
  have hζE : IsPrimitiveRoot ζE n := hζ.map_of_injective (algebraMap K E).injective
  let e := Polynomial.radicalRootEquiv hb x₀ hζE
  let act : (E ≃ₐ[K] E) → (X ^ n - C b).rootSet E := fun τ ↦
    ⟨τ (x₀ : E), (mem_rootSet_X_pow_sub_C_iff (NeZero.ne n)).mpr <| by
      rw [← map_pow, (mem_rootSet_X_pow_sub_C_iff (NeZero.ne n)).mp x₀.2, AlgEquiv.commutes]⟩
  have hc0 : e.symm (act σ) = 0 := by
    have h := congrArg Multiplicative.toAdd hσ
    exact h.trans toAdd_one
  have hx₀_fix : σ (x₀ : E) = (x₀ : E) := by
    have h := congrArg Subtype.val (e.apply_symm_apply (act σ))
    rw [hc0, Polynomial.coe_radicalRootEquiv_apply, ZMod.val_zero, pow_zero, one_mul] at h
    exact h.symm
  have hx_eq : x = ζE ^ (e.symm ⟨x, hx⟩).val * (x₀ : E) := by
    have h := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    rw [Polynomial.coe_radicalRootEquiv_apply] at h
    exact h.symm
  rw [hx_eq, map_mul, map_pow, AlgEquiv.commutes, hx₀_fix]

private noncomputable def kummerZModHom
    (K E : Type*) [Field K] [CharZero K] [Field E] [Algebra K E]
    (n : ℕ) [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (b : K)
    (hsplit : ((X ^ n - C b : K[X]).map (algebraMap K E)).Splits) :
    (E ≃ₐ[K] E) →* Multiplicative (ZMod n) := by
  classical
  exact if hb : b = 0 then 1 else kummerZModHomNonzero K E n hζ b hb hsplit

private lemma eq_of_kummerZModHom_eq_one
    (K E : Type*) [Field K] [CharZero K] [Field E] [Algebra K E]
    (n : ℕ) [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (b : K)
    (hsplit : ((X ^ n - C b : K[X]).map (algebraMap K E)).Splits)
    {σ : E ≃ₐ[K] E} (hσ : kummerZModHom K E n hζ b hsplit σ = 1)
    {x : E} (hx : x ∈ (X ^ n - C b : K[X]).rootSet E) :
    σ x = x := by
  by_cases hb : b = 0
  · have hxpow : x ^ n = 0 := by
      have h := (mem_rootSet_X_pow_sub_C_iff (NeZero.ne n)).mp hx
      rwa [hb, map_zero] at h
    have hx0 : x = 0 := eq_zero_of_pow_eq_zero hxpow
    rw [hx0, map_zero]
  · have hσ' : kummerZModHomNonzero K E n hζ b hb hsplit σ = 1 := by
      have hfun : kummerZModHom K E n hζ b hsplit =
          kummerZModHomNonzero K E n hζ b hb hsplit := by
        rw [kummerZModHom]
        split_ifs
        rfl
      rwa [hfun] at hσ
    exact eq_of_kummerZModHomNonzero_eq_one K E n hζ b hb hsplit hσ' hx

/-! ### Cyclotomic Splitting Fields -/

/-- For `1 < n` and a splitting field `E` of `X ^ n - 1` over a field `K` of characteristic zero,
the Galois group `E ≃ₐ[K] E` is isomorphic to a subgroup of `(ZMod n)ˣ`. -/
theorem exists_subgroup_mulEquiv_units_of_isSplittingField_X_pow_sub_one
    (K E : Type*) [Field K] [CharZero K] [Field E] [Algebra K E]
    (n : ℕ) (hn : 1 < n) (hE : IsSplittingField K E (X ^ n - 1)) :
    ∃ H : Subgroup (ZMod n)ˣ, Nonempty ((E ≃ₐ[K] E) ≃* H) := by
  have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsplit : (((X ^ n - C (1 : K) : K[X]).map (algebraMap K E))).Splits := by
    simpa using hE.splits
  obtain ⟨ζ, hζ⟩ := Polynomial.exists_isPrimitiveRoot_of_splits_X_pow_sub_C hnK one_ne_zero E hsplit
  let φ : (E ≃ₐ[K] E) →* (ZMod n)ˣ := hζ.autToPow K
  have hφ : Function.Injective φ := by
    intro σ τ hστ
    have hζ_eq : σ ζ = τ ζ := by
      rw [← hζ.autToPow_spec K σ, ← hζ.autToPow_spec K τ, hστ]
    have hadj : Algebra.adjoin K ((X ^ n - 1 : K[X]).rootSet E) = ⊤ := hE.adjoin_rootSet
    refine AlgEquiv.coe_toAlgHom_injective (AlgHom.ext_of_adjoin_eq_top hadj fun x hx ↦ ?_)
    have hxpow : x ^ n = 1 := by
      have hx' : x ∈ (X ^ n - C (1 : K) : K[X]).rootSet E := by simpa using hx
      have h := (mem_rootSet_X_pow_sub_C_iff (NeZero.ne n)).mp hx'
      simpa using h
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hxpow
    change σ (ζ ^ i) = τ (ζ ^ i)
    rw [map_pow, map_pow, hζ_eq]
  exact ⟨φ.range, ⟨MonoidHom.ofInjective hφ⟩⟩

/-- For `1 < n` and a splitting field `E` of `X ^ n - 1` over a field `K` of characteristic zero,
the Galois group `E ≃ₐ[K] E` is commutative. -/
theorem isMulCommutative_of_isSplittingField_X_pow_sub_one
    (K E : Type*) [Field K] [CharZero K] [Field E] [Algebra K E]
    (n : ℕ) (hn : 1 < n) (hE : IsSplittingField K E (X ^ n - 1)) :
    IsMulCommutative (E ≃ₐ[K] E) :=
  isMulCommutative_of_exists_subgroup_mulEquiv
    (exists_subgroup_mulEquiv_units_of_isSplittingField_X_pow_sub_one K E n hn hE)

/-- For any positive `n` (`0 < n`) and a splitting field `E` of `X ^ n - 1` over a field `K` of
characteristic zero, the Galois group `E ≃ₐ[K] E` is commutative. -/
theorem isMulCommutative_of_isSplittingField_X_pow_sub_one_of_pos
    (K E : Type*) [Field K] [CharZero K] [Field E] [Algebra K E]
    (n : ℕ) (hn : 0 < n) (hE : IsSplittingField K E (X ^ n - 1)) :
    IsMulCommutative (E ≃ₐ[K] E) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn1
  · have hsplit : (X ^ 1 - 1 : K[X]).Splits := by
      simpa using Splits.X_sub_C (1 : K)
    have := subsingleton_algEquiv_of_splits hsplit hE
    exact ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  · exact isMulCommutative_of_isSplittingField_X_pow_sub_one K E n hn1 hE

/-! ### Single Radical Splitting Fields Over Fields With Roots of Unity -/

/-- For `1 < n`, `a : K`, and a splitting field `E` of `X ^ n - C a` over a field `K` of
characteristic zero over which `X ^ n - 1` splits, the Galois group `E ≃ₐ[K] E` is isomorphic
to a subgroup of `Multiplicative (ZMod n)`. -/
theorem exists_subgroup_mulEquiv_zmod_of_isSplittingField_X_pow_sub_C
    (K E : Type*) [Field K] [CharZero K] [Field E] [Algebra K E]
    (n : ℕ) (hn : 1 < n) (a : K) (hroots : (X ^ n - 1 : K[X]).Splits)
    (hE : IsSplittingField K E (X ^ n - C a)) :
    ∃ H : Subgroup (Multiplicative (ZMod n)), Nonempty ((E ≃ₐ[K] E) ≃* H) := by
  have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_splits_X_pow_sub_one K n hn hroots
  let ψ := kummerZModHom K E n hζ a hE.splits
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    refine AlgEquiv.coe_toAlgHom_injective
      (AlgHom.ext_of_adjoin_eq_top hE.adjoin_rootSet fun x hx ↦ ?_)
    exact eq_of_kummerZModHom_eq_one K E n hζ a hE.splits hσ hx
  exact ⟨ψ.range, ⟨MonoidHom.ofInjective hψ⟩⟩

/-- For `1 < n`, `a : K`, and a splitting field `E` of `X ^ n - C a` over a field `K` of
characteristic zero over which `X ^ n - 1` splits, the Galois group `E ≃ₐ[K] E` is
commutative. -/
theorem isMulCommutative_of_isSplittingField_X_pow_sub_C
    (K E : Type*) [Field K] [CharZero K] [Field E] [Algebra K E]
    (n : ℕ) (hn : 1 < n) (a : K) (hroots : (X ^ n - 1 : K[X]).Splits)
    (hE : IsSplittingField K E (X ^ n - C a)) :
    IsMulCommutative (E ≃ₐ[K] E) :=
  isMulCommutative_of_exists_subgroup_mulEquiv
    (exists_subgroup_mulEquiv_zmod_of_isSplittingField_X_pow_sub_C K E n hn a hroots hE)

/-! ### Multi-Radical Splitting Fields Over Fields With Roots of Unity -/

/-- For `1 < n`, an injective family `a : Fin m → K`, and a splitting field `E` of
`∏ i : Fin m, (X ^ n - C (a i))` over a field `K` of characteristic zero over which `X ^ n - 1`
splits, the Galois group `E ≃ₐ[K] E` is isomorphic to a subgroup of
`Multiplicative (Fin m → ZMod n)`. -/
theorem exists_subgroup_mulEquiv_pi_zmod_of_isSplittingField_prod
    (K E : Type*) [Field K] [CharZero K] [Field E] [Algebra K E]
    (n : ℕ) (hn : 1 < n) (m : ℕ) (a : Fin m → K) (ha : Function.Injective a)
    (hroots : (X ^ n - 1 : K[X]).Splits)
    (hE : IsSplittingField K E (∏ i : Fin m, (X ^ n - C (a i)))) :
    ∃ H : Subgroup (Multiplicative (Fin m → ZMod n)), Nonempty ((E ≃ₐ[K] E) ≃* H) := by
  have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_splits_X_pow_sub_one K n hn hroots
  have hmonic_fac : ∀ i : Fin m, (X ^ n - C (a i) : K[X]).Monic :=
    fun i ↦ monic_X_pow_sub_C (a i) (NeZero.ne n)
  have hprod_ne : (∏ i : Fin m, ((X ^ n - C (a i) : K[X]).map (algebraMap K E))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hmonic_fac i).map (algebraMap K E) |>.ne_zero
  have hprod_splits : (∏ i : Fin m, ((X ^ n - C (a i) : K[X]).map (algebraMap K E))).Splits := by
    simpa [Polynomial.map_prod] using hE.splits
  have hsplit_i : ∀ i : Fin m, ((X ^ n - C (a i) : K[X]).map (algebraMap K E)).Splits :=
    fun i ↦ Splits.of_dvd hprod_splits hprod_ne (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  let ψ : ∀ i : Fin m, (E ≃ₐ[K] E) →* Multiplicative (ZMod n) :=
    fun i ↦ kummerZModHom K E n hζ (a i) (hsplit_i i)
  let Ψ : (E ≃ₐ[K] E) →* Multiplicative (Fin m → ZMod n) :=
    { toFun := fun σ ↦ Multiplicative.ofAdd (fun i ↦ (ψ i σ).toAdd)
      map_one' := congrArg Multiplicative.ofAdd (funext fun i ↦ by
        rw [map_one, toAdd_one, Pi.zero_apply])
      map_mul' := fun σ τ ↦ congrArg Multiplicative.ofAdd (funext fun i ↦ by
        rw [map_mul, toAdd_mul, Pi.add_apply]; rfl) }
  have hΨ : Function.Injective Ψ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    have hσi : ∀ i : Fin m, ψ i σ = 1 := fun i ↦ by
      have h := congrFun (congrArg Multiplicative.toAdd hσ) i
      exact Multiplicative.toAdd.injective (h.trans toAdd_one.symm)
    refine AlgEquiv.coe_toAlgHom_injective
      (AlgHom.ext_of_adjoin_eq_top hE.adjoin_rootSet fun x hx ↦ ?_)
    have hex_uniq : ∃! i : Fin m, x ∈ (X ^ n - C (a i) : K[X]).rootSet E := by
      have haeval : aeval x (∏ i : Fin m, (X ^ n - C (a i) : K[X])) = 0 :=
        (mem_rootSet'.mp hx).2
      rw [map_prod, Finset.prod_eq_zero_iff] at haeval
      obtain ⟨i, -, hi⟩ := haeval
      have hxi : x ∈ (X ^ n - C (a i) : K[X]).rootSet E :=
        mem_rootSet'.mpr ⟨((hmonic_fac i).map (algebraMap K E)).ne_zero, hi⟩
      refine ⟨i, hxi, fun j hj ↦ ?_⟩
      rw [mem_rootSet_X_pow_sub_C_iff (NeZero.ne n)] at hxi hj
      exact ha ((algebraMap K E).injective (hj.symm.trans hxi))
    obtain ⟨i, hxi, -⟩ := hex_uniq
    exact eq_of_kummerZModHom_eq_one K E n hζ (a i) (hsplit_i i) (hσi i) hxi
  exact ⟨Ψ.range, ⟨MonoidHom.ofInjective hΨ⟩⟩

/-- For `1 < n`, an injective family `a : Fin m → K`, and a splitting field `E` of
`∏ i : Fin m, (X ^ n - C (a i))` over a field `K` of characteristic zero over which `X ^ n - 1`
splits, the Galois group `E ≃ₐ[K] E` is commutative. -/
theorem isMulCommutative_of_isSplittingField_prod
    (K E : Type*) [Field K] [CharZero K] [Field E] [Algebra K E]
    (n : ℕ) (hn : 1 < n) (m : ℕ) (a : Fin m → K) (ha : Function.Injective a)
    (hroots : (X ^ n - 1 : K[X]).Splits)
    (hE : IsSplittingField K E (∏ i : Fin m, (X ^ n - C (a i)))) :
    IsMulCommutative (E ≃ₐ[K] E) :=
  isMulCommutative_of_exists_subgroup_mulEquiv
    (exists_subgroup_mulEquiv_pi_zmod_of_isSplittingField_prod K E n hn m a ha hroots hE)

/-- For any positive `k` (`0 < k`), a finite set `s : Finset K`, and a splitting field `E` of
`∏ ω ∈ s, (X ^ k - C ω)` over a field `K` of characteristic zero over which `X ^ k - 1` splits,
the Galois group `E ≃ₐ[K] E` is commutative. -/
theorem isMulCommutative_of_isSplittingField_prod_finset
    (K E : Type*) [Field K] [CharZero K] [Field E] [Algebra K E]
    (k : ℕ) (hk : 0 < k) (s : Finset K)
    (hroots : (X ^ k - 1 : K[X]).Splits)
    (hE : IsSplittingField K E (∏ ω ∈ s, (X ^ k - C ω))) :
    IsMulCommutative (E ≃ₐ[K] E) := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk1
  · have hsplit : (∏ ω ∈ s, (X ^ 1 - C ω) : K[X]).Splits :=
      Splits.prod fun ω _ ↦ by rw [pow_one]; exact Splits.X_sub_C ω
    have := subsingleton_algEquiv_of_splits hsplit hE
    exact ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  · let e : s ≃ Fin s.card := Finset.equivFin s
    let a : Fin s.card → K := fun i ↦ (e.symm i : K)
    have ha : Function.Injective a := Subtype.val_injective.comp e.symm.injective
    have hprod : (∏ ω ∈ s, (X ^ k - C ω) : K[X]) = ∏ i : Fin s.card, (X ^ k - C (a i)) := by
      rw [← Finset.prod_coe_sort s (fun ω ↦ (X ^ k - C ω : K[X]))]
      exact Fintype.prod_equiv e _ _ fun ω ↦ by simp [a]
    rw [hprod] at hE
    exact isMulCommutative_of_isSplittingField_prod K E k hk1 s.card a ha hroots hE

end Papers.arxiv_2604_08642
