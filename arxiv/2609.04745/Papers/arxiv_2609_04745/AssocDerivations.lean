module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thao Nhi Nguyen Huynh, Viet Khanh Huynh,
   "Lie Ideals and Lie Derivations of the Algebraic Toeplitz Algebra", arXiv:2609.04745,
   https://arxiv.org/abs/2609.04745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04745.ToeplitzRepresentations
public import TauCeti.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Derivation.Basic

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Associative Derivations of `T_K` and Lie Derivations of `F⁻`

This module formalizes Section 5 (up to `lem:finitary-lie-derivations`) of the source paper over
an arbitrary commutative ring `K`:

1. **Lifted Laurent elements `tildeElement` (`r̃`) and outer derivations `partialDeriv`
   (`∂_r`)**: lifting `r ∈ K[T;T⁻¹]` along the unital path basis and constructing the
   associative derivations `partialDeriv K r : TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K)`
   sending `YGen K ↦ tildeElement K r` and `XGen K ↦ -XGen K * tildeElement K r * XGen K` via
   `TrivSqZeroExt` and `mkJacobsonAlgHom`.
2. **Centralizer of `F` in `M_{rcf}(K)` (`lem:centralizer-F-rcf`)**: `centralizer_F_rcf` and
   `centralizer_FSubmodule_rcf`.
3. **Associative derivations of `T_K` (`prop:assoc-derivations-toeplitz`)**: every associative
   `K`-derivation `D : TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K)` decomposes as
   `D = TauCeti.innerDerivation K a + partialDerivLie K r`, with `r` unique and `a` unique
   modulo `K · 1`. (Note: Mathlib's `Derivation` requires a commutative algebra, so
   `TauCeti.derivationLieAlgebra` is the canonical carrier for associative derivations of
   `ToeplitzAlgebra K`.)
4. **Lie derivations of `F⁻` (`lem:finitary-lie-derivations`)**: every `K`-Lie derivation `δ` of
   `FLieIdeal K` is implemented by commutator with a row- and column-finite matrix
   `B : Matrix.RcfMatrix ℕ K`, unique modulo scalar multiples of the identity matrix.

## Main declarations

* `tildeElement`, `laurentHom_tildeElement`, `tildeElement_injective`: lifted Laurent element
  `r̃`.
* `partialDeriv`, `partialDerivLie`, `partialDeriv_YGen`, `partialDeriv_XGen`,
  `laurentHom_partialDeriv_YGen_pow`: outer derivations `∂_r`.
* `centralizer_F_rcf`, `centralizer_FSubmodule_rcf`: `lem:centralizer-F-rcf`.
* `commutator_YGen_pow_XGen_pow`, `commutator_YGen_pow_XGen`, `derivationLieAlgebra_ext_XY`,
  `derivationLieAlgebra_decomp`, `derivationLieAlgebra_decomp_unique`:
  `prop:assoc-derivations-toeplitz`.
* `finitary_lie_derivation_eq_ad`: `lem:finitary-lie-derivations`.

## Source correspondence

Corresponds to `Lie_ideals_of_Toeplitz_algebra.tex.tex`
(`arXiv:2609.04745`), Section 5, lines 626--702:
* `tildeElement`, `partialDeriv`, `partialDerivLie` — L626--643.
* `prop:assoc-derivations-toeplitz` (L645--657) — `derivationLieAlgebra_decomp`,
  `derivationLieAlgebra_decomp_unique`.
* `lem:centralizer-F-rcf` (L659--669) — `centralizer_F_rcf`, `centralizer_FSubmodule_rcf`.
* `lem:finitary-lie-derivations` (L672--702) — `finitary_lie_derivation_eq_ad`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04745

open TauCeti LaurentPolynomial

universe u

/-! ### 1. Lifted Laurent elements `r̃` and outer derivations `∂_r` -/

section PartialDeriv

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type u) [CommRing K]

/-- The lifted element `r̃` in `ToeplitzAlgebra K` associated to a Laurent polynomial
`r ∈ K[T;T⁻¹]`, defined by `a_0 1 + ∑_{n ≥ 1} a_n e^n + ∑_{n ≥ 1} a_{-n} (e^*)^n`. -/
noncomputable def tildeElement (r : K[T;T⁻¹]) : ToeplitzAlgebra K :=
  r.coeff.sum fun k c ↦ c • unitalPathBasisElem K (.inl k)

theorem tildeElement_def (r : K[T;T⁻¹]) :
    tildeElement K r = r.coeff.sum fun k c ↦ c • unitalPathBasisElem K (.inl k) := by
  rw [tildeElement]

@[simp] theorem tildeElement_zero : tildeElement K 0 = 0 := by
  rw [tildeElement_def, AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]

@[simp] theorem tildeElement_add (r s : K[T;T⁻¹]) :
    tildeElement K (r + s) = tildeElement K r + tildeElement K s := by
  rw [tildeElement_def, tildeElement_def, tildeElement_def, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul K _) (fun _ _ _ ↦ add_smul _ _ _)

@[simp] theorem tildeElement_smul (c : K) (r : K[T;T⁻¹]) :
    tildeElement K (c • r) = c • tildeElement K r := by
  rw [tildeElement_def, tildeElement_def, AddMonoidAlgebra.coeff_smul,
    Finsupp.sum_smul_index (fun k ↦ zero_smul K (unitalPathBasisElem K (.inl k))),
    Finsupp.smul_sum]
  exact Finsupp.sum_congr fun k _ ↦ (smul_smul c _ _).symm

@[simp] theorem tildeElement_C_mul_T (c : K) (n : ℤ) :
    tildeElement K (C c * T n) = c • unitalPathBasisElem K (.inl n) := by
  rw [tildeElement_def, ← single_eq_C_mul_T]
  change (Finsupp.single n c).sum (fun k a ↦ a • unitalPathBasisElem K (.inl k)) = _
  exact Finsupp.sum_single_index (zero_smul K _)

@[simp] theorem tildeElement_C (c : K) :
    tildeElement K (C c) = c • (1 : ToeplitzAlgebra K) := by
  simpa only [T_zero, mul_one, unitalPathBasisElem_inl_zero] using tildeElement_C_mul_T K c 0

@[simp] theorem tildeElement_T (n : ℤ) :
    tildeElement K (T n) = unitalPathBasisElem K (.inl n) := by
  simpa only [map_one, one_mul, one_smul] using tildeElement_C_mul_T K 1 n

theorem tildeElement_T_zero : tildeElement K (T 0) = 1 := by
  rw [tildeElement_T, unitalPathBasisElem_inl_zero]

theorem tildeElement_T_succ (m : ℕ) :
    tildeElement K (T ((m + 1 : ℕ) : ℤ)) = eGen K ^ (m + 1) := by
  rw [tildeElement_T, unitalPathBasisElem_inl_succ]

theorem tildeElement_T_negSucc (n : ℕ) :
    tildeElement K (T (Int.negSucc n)) = eStar K ^ (n + 1) := by
  rw [tildeElement_T, unitalPathBasisElem_inl_negSucc]

@[simp] theorem laurentHom_tildeElement (r : K[T;T⁻¹]) :
    laurentHom K (tildeElement K r) = r := by
  rw [tildeElement_def, Finsupp.sum, map_sum]
  simp_rw [map_smul, laurentHom_unitalPathBasisElem_inl, smul_eq_C_mul, ← single_eq_C_mul_T]
  exact AddMonoidAlgebra.sum_coeff_single r

theorem tildeElement_injective : Function.Injective (tildeElement K) :=
  Function.LeftInverse.injective (laurentHom_tildeElement K)

private noncomputable def partialDerivTszeHom (r : K[T;T⁻¹]) :
    ToeplitzAlgebra K →ₐ[K] TrivSqZeroExt (ToeplitzAlgebra K) (ToeplitzAlgebra K) :=
  let xT : TrivSqZeroExt (ToeplitzAlgebra K) (ToeplitzAlgebra K) :=
    TrivSqZeroExt.inl (XGen K) + TrivSqZeroExt.inr (-XGen K * tildeElement K r * XGen K)
  let yT : TrivSqZeroExt (ToeplitzAlgebra K) (ToeplitzAlgebra K) :=
    TrivSqZeroExt.inl (YGen K) + TrivSqZeroExt.inr (tildeElement K r)
  mkJacobsonAlgHom K xT yT <| by
    ext
    · simp [xT, yT, XGen_mul_YGen]
    · simp only [xT, yT, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, smul_eq_mul, op_smul_eq_mul]
      calc XGen K * tildeElement K r + (-XGen K * tildeElement K r * XGen K) * YGen K
          = XGen K * tildeElement K r + (-XGen K * tildeElement K r) * (XGen K * YGen K) := by
            simp only [mul_assoc]
      _ = 0 := by rw [XGen_mul_YGen, mul_one, neg_mul, add_neg_cancel]

private theorem fstHom_comp_partialDerivTszeHom (r : K[T;T⁻¹]) :
    (TrivSqZeroExt.fstHom K (ToeplitzAlgebra K) (ToeplitzAlgebra K)).comp
        (partialDerivTszeHom K r) = AlgHom.id K (ToeplitzAlgebra K) := by
  refine toeplitz_algHom_ext_XY ?_ ?_
  · simp [partialDerivTszeHom]
  · simp [partialDerivTszeHom]

private theorem fst_partialDerivTszeHom (r : K[T;T⁻¹]) (a : ToeplitzAlgebra K) :
    (partialDerivTszeHom K r a).fst = a := by
  have h := congrArg (fun f : ToeplitzAlgebra K →ₐ[K] ToeplitzAlgebra K ↦ f a)
    (fstHom_comp_partialDerivTszeHom K r)
  simpa using h

/-- The outer associative `K`-derivation `∂_r` of `ToeplitzAlgebra K` sending `Y ↦ r̃` and
`X ↦ -X r̃ X`, constructed in `TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K)`. -/
noncomputable def partialDeriv (r : K[T;T⁻¹]) :
    TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K) :=
  ⟨{ toFun := fun x ↦ (partialDerivTszeHom K r x).snd
     map_add' := fun x y ↦ by rw [map_add, TrivSqZeroExt.snd_add]
     map_smul' := fun c x ↦ by rw [map_smul, TrivSqZeroExt.snd_smul, RingHom.id_apply] },
   TauCeti.mem_derivationLieAlgebra.mpr fun a b ↦ by
     simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul,
       fst_partialDerivTszeHom, smul_eq_mul, op_smul_eq_mul]
     abel⟩

private theorem partialDeriv_apply (r : K[T;T⁻¹]) (x : ToeplitzAlgebra K) :
    (partialDeriv K r : Module.End K (ToeplitzAlgebra K)) x =
      (partialDerivTszeHom K r x).snd := by
  rw [partialDeriv]; rfl

@[simp] theorem partialDeriv_YGen (r : K[T;T⁻¹]) :
    (partialDeriv K r : Module.End K (ToeplitzAlgebra K)) (YGen K) = tildeElement K r := by
  rw [partialDeriv_apply, partialDerivTszeHom]
  simp

@[simp] theorem partialDeriv_XGen (r : K[T;T⁻¹]) :
    (partialDeriv K r : Module.End K (ToeplitzAlgebra K)) (XGen K) =
      -XGen K * tildeElement K r * XGen K := by
  rw [partialDeriv_apply, partialDerivTszeHom]
  simp

/-- Two associative derivations in `TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K)` agree iff
they agree on the Jacobson generators `XGen K` and `YGen K`. -/
theorem derivationLieAlgebra_ext_XY
    {D₁ D₂ : TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K)}
    (hX : (D₁ : Module.End K (ToeplitzAlgebra K)) (XGen K) =
      (D₂ : Module.End K (ToeplitzAlgebra K)) (XGen K))
    (hY : (D₁ : Module.End K (ToeplitzAlgebra K)) (YGen K) =
      (D₂ : Module.End K (ToeplitzAlgebra K)) (YGen K)) : D₁ = D₂ := by
  ext a
  have ha : a ∈ Algebra.adjoin K ({XGen K, YGen K} : Set (ToeplitzAlgebra K)) := by
    rw [adjoin_XGen_YGen K]; trivial
  refine Algebra.adjoin_induction
    (p := fun x _ ↦ (D₁ : Module.End K (ToeplitzAlgebra K)) x =
      (D₂ : Module.End K (ToeplitzAlgebra K)) x)
    ?_ ?_ ?_ ?_ ha
  · rintro _ (rfl | rfl) <;> assumption
  · intro c; rw [TauCeti.derivationLieAlgebra.map_algebraMap,
      TauCeti.derivationLieAlgebra.map_algebraMap]
  · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
  · intro x y _ _ hx hy; rw [derivationLieAlgebra.leibniz, derivationLieAlgebra.leibniz, hx, hy]

@[simp] theorem partialDeriv_zero : partialDeriv K 0 = 0 := by
  refine derivationLieAlgebra_ext_XY K ?_ ?_ <;> simp

@[simp] theorem partialDeriv_add (r s : K[T;T⁻¹]) :
    partialDeriv K (r + s) = partialDeriv K r + partialDeriv K s := by
  refine derivationLieAlgebra_ext_XY K ?_ ?_
  · simp [mul_add, add_mul]
  · simp

@[simp] theorem partialDeriv_smul (c : K) (r : K[T;T⁻¹]) :
    partialDeriv K (c • r) = c • partialDeriv K r := by
  refine derivationLieAlgebra_ext_XY K ?_ ?_ <;> simp

/-- The `K`-linear map `r ↦ ∂_r` into `TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K)`. -/
noncomputable def partialDerivLie :
    K[T;T⁻¹] →ₗ[K] TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K) where
  toFun := partialDeriv K
  map_add' := partialDeriv_add K
  map_smul' := partialDeriv_smul K

@[simp] theorem partialDerivLie_apply (r : K[T;T⁻¹]) :
    partialDerivLie K r = partialDeriv K r := by
  rw [partialDerivLie]; rfl

theorem laurentHom_partialDeriv_YGen_pow (N : ℕ) (r : K[T;T⁻¹]) :
    laurentHom K ((partialDeriv K r : Module.End K (ToeplitzAlgebra K)) (YGen K ^ N)) =
      (N : K[T;T⁻¹]) * T ((N : ℤ) - 1) * r := by
  induction N with
  | zero =>
    rw [pow_zero, derivationLieAlgebra.apply_one_eq_zero, map_zero, Nat.cast_zero, zero_mul,
      zero_mul]
  | succ k ih =>
    rw [pow_succ, derivationLieAlgebra.leibniz, map_add, map_mul, map_mul, ih, map_pow,
      laurentHom_YGen, partialDeriv_YGen, laurentHom_tildeElement, T_pow, mul_one]
    have hT : (T ((k : ℤ) - 1) : K[T;T⁻¹]) * T 1 = T (k : ℤ) := by
      rw [← T_add, sub_add_cancel]
    calc (k : K[T;T⁻¹]) * T ((k : ℤ) - 1) * r * T 1 + T (k : ℤ) * r
        = (k : K[T;T⁻¹]) * (T ((k : ℤ) - 1) * T 1) * r + T (k : ℤ) * r := by ring
    _ = ((k + 1 : ℕ) : K[T;T⁻¹]) * T (((k + 1 : ℕ) : ℤ) - 1) * r := by
        rw [hT, Nat.cast_succ, Nat.cast_succ, add_sub_cancel_right]; ring

end PartialDeriv

/-! ### 2. Centralizer of `F` in `M_{rcf}(K)` (`lem:centralizer-F-rcf`) -/

section Centralizer

variable (K : Type u) [CommRing K]

/-- The centralizer of all elementary matrices in `Matrix.RcfMatrix ℕ K` consists of scalar
multiples of the identity matrix (`lem:centralizer-F-rcf`). -/
theorem centralizer_F_rcf {B : Matrix.RcfMatrix ℕ K}
    (hB : ∀ i j : ℕ,
      B * Matrix.RcfMatrix.single i j (1 : K) = Matrix.RcfMatrix.single i j (1 : K) * B) :
    ∃ c : K, B = c • (1 : Matrix.RcfMatrix ℕ K) := by
  have hdiag : ∀ i j : ℕ, i ≠ j → B.entry i j = 0 := by
    intro i j hij
    have hent := congrArg (fun M : Matrix.RcfMatrix ℕ K ↦ M.entry i j) (hB j j)
    rw [Matrix.RcfMatrix.mul_single_entry, Matrix.RcfMatrix.single_mul_entry] at hent
    simpa [Ne.symm hij] using hent
  have hconst : ∀ i j : ℕ, B.entry i i = B.entry j j := by
    intro i j
    have hent := congrArg (fun M : Matrix.RcfMatrix ℕ K ↦ M.entry i j) (hB i j)
    rw [Matrix.RcfMatrix.mul_single_entry, Matrix.RcfMatrix.single_mul_entry] at hent
    simpa using hent
  refine ⟨B.entry 0 0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hconst i 0]
  · simp [hdiag i j hij, Matrix.RcfMatrix.entry_one_of_ne hij]

/-- Specialization of `centralizer_F_rcf` to matrices in `Matrix.RcfMatrix ℕ K` commuting with
`shiftRep K f` for every `f ∈ FSubmodule K`. -/
theorem centralizer_FSubmodule_rcf {B : Matrix.RcfMatrix ℕ K}
    (hB : ∀ f ∈ FSubmodule K, B * shiftRep K f = shiftRep K f * B) :
    ∃ c : K, B = c • (1 : Matrix.RcfMatrix ℕ K) := by
  refine centralizer_F_rcf K fun i j ↦ ?_
  simpa only [shiftRep_FMat] using hB (FMat K i j) (FMat_mem_FSubmodule K i j)

end Centralizer

/-! ### 3. Associative derivations of `T_K` (`prop:assoc-derivations-toeplitz`) -/

section AssocDerivations

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type u) [CommRing K]

private theorem YGen_pow_mul_FMat_mul_XGen_pow (i j : ℕ) :
    YGen K ^ i * FMat K 0 0 * XGen K ^ j = FMat K i j := by
  have hL : ∀ m : ℕ, YGen K ^ m * FMat K 0 0 = FMat K m 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, ih, YGen_mul_FMat]
  have hR : ∀ m n : ℕ, FMat K m 0 * XGen K ^ n = FMat K m n := by
    intro m n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, FMat_mul_XGen]
  rw [hL i, hR i j]

private theorem XGen_pow_succ_mul_YGen (j : ℕ) :
    XGen K ^ (j + 1) * YGen K = XGen K ^ j := by
  rw [pow_succ, mul_assoc, XGen_mul_YGen, mul_one]

private theorem XGen_mul_YGen_pow_succ (i : ℕ) :
    XGen K * YGen K ^ (i + 1) = YGen K ^ i := by
  rw [pow_succ', ← mul_assoc, XGen_mul_YGen, one_mul]

/-- Explicit commutator realizing the matrix unit `F_{ij}` (`0`-based):
`[Y^i X^{j+1}, Y] = F_{ij}`. -/
theorem commutator_YGen_pow_XGen_pow (i j : ℕ) :
    YGen K ^ i * XGen K ^ (j + 1) * YGen K - YGen K * (YGen K ^ i * XGen K ^ (j + 1)) =
      FMat K i j := by
  have h1 : YGen K ^ i * XGen K ^ (j + 1) * YGen K = YGen K ^ i * XGen K ^ j := by
    rw [mul_assoc, XGen_pow_succ_mul_YGen]
  have h2 : YGen K * (YGen K ^ i * XGen K ^ (j + 1)) =
      YGen K ^ i * XGen K ^ j - FMat K i j := by
    calc YGen K * (YGen K ^ i * XGen K ^ (j + 1))
        = YGen K ^ (i + 1) * XGen K ^ (j + 1) := by rw [← mul_assoc, ← pow_succ']
    _ = YGen K ^ i * (YGen K * XGen K) * XGen K ^ j := by
        rw [pow_succ, pow_succ']; simp only [mul_assoc]
    _ = YGen K ^ i * (1 - FMat K 0 0) * XGen K ^ j := by
        rw [YGen_mul_XGen, FMat_zero_zero, show vIdem K = 1 - wIdem K from
          eq_sub_of_add_eq (vIdem_add_wIdem K)]
    _ = YGen K ^ i * XGen K ^ j - FMat K i j := by
        rw [mul_sub, mul_one, sub_mul, YGen_pow_mul_FMat_mul_XGen_pow]
  rw [h1, h2, sub_sub_cancel]

/-- Explicit commutator realizing `-F_{i,0}` (`0`-based):
`[Y^{i+1}, X] = -F_{i,0}`. -/
theorem commutator_YGen_pow_XGen (i : ℕ) :
    YGen K ^ (i + 1) * XGen K - XGen K * YGen K ^ (i + 1) = -FMat K i 0 := by
  have h1 : YGen K ^ (i + 1) * XGen K = YGen K ^ i - FMat K i 0 := by
    calc YGen K ^ (i + 1) * XGen K
        = YGen K ^ i * (YGen K * XGen K) := by rw [pow_succ, mul_assoc]
    _ = YGen K ^ i * (1 - FMat K 0 0) := by
        rw [YGen_mul_XGen, FMat_zero_zero, show vIdem K = 1 - wIdem K from
          eq_sub_of_add_eq (vIdem_add_wIdem K)]
    _ = YGen K ^ i - FMat K i 0 := by
        have h := YGen_pow_mul_FMat_mul_XGen_pow K i 0
        rw [pow_zero, mul_one] at h
        rw [mul_sub, mul_one, h]
  rw [h1, XGen_mul_YGen_pow_succ]; abel

private theorem mem_FSubmodule_XGen_of_YGen
    (E : TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K))
    (hEY : (E : Module.End K (ToeplitzAlgebra K)) (YGen K) ∈ FSubmodule K) :
    (E : Module.End K (ToeplitzAlgebra K)) (XGen K) ∈ FSubmodule K := by
  rw [← mem_ker_laurentHom_iff] at hEY ⊢
  have hXY : (E : Module.End K (ToeplitzAlgebra K)) (XGen K * YGen K) = 0 := by
    rw [XGen_mul_YGen, derivationLieAlgebra.apply_one_eq_zero]
  rw [derivationLieAlgebra.leibniz] at hXY
  have hrho := congrArg (laurentHom K) hXY
  rw [map_zero, map_add, map_mul, map_mul, laurentHom_XGen, laurentHom_YGen, hEY, mul_zero,
    add_zero] at hrho
  have hmul := congrArg (fun p : K[T;T⁻¹] ↦ p * T (-1)) hrho
  simpa only [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one, zero_mul] using hmul

private theorem FSubmodule_repr_sum_eq (yF : FSubmodule K) :
    (yF : ToeplitzAlgebra K) =
      ∑ p ∈ ((FBasis K).repr yF).support, ((FBasis K).repr yF) p • FMat K p.1 p.2 := by
  have hr := (FBasis K).linearCombination_repr yF
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hr
  have hval := congrArg Subtype.val hr
  rw [Submodule.coe_sum] at hval
  simp_rw [Submodule.coe_smul, FBasis_apply] at hval
  exact hval.symm

private theorem derivationLieAlgebra_decomp_of_kill_YGen
    (E : TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K))
    (hEY : (E : Module.End K (ToeplitzAlgebra K)) (YGen K) = 0) :
    ∃ b : ToeplitzAlgebra K, E = TauCeti.innerDerivation K b := by
  have hEX : (E : Module.End K (ToeplitzAlgebra K)) (XGen K) ∈ FSubmodule K :=
    mem_FSubmodule_XGen_of_YGen K E (by rw [hEY]; exact Submodule.zero_mem _)
  have hEXY : (E : Module.End K (ToeplitzAlgebra K)) (XGen K) * YGen K = 0 := by
    have h0 : (E : Module.End K (ToeplitzAlgebra K)) (XGen K * YGen K) = 0 := by
      rw [XGen_mul_YGen, derivationLieAlgebra.apply_one_eq_zero]
    rwa [derivationLieAlgebra.leibniz, hEY, mul_zero, add_zero] at h0
  let xF : FSubmodule K := ⟨(E : Module.End K (ToeplitzAlgebra K)) (XGen K), hEX⟩
  let cx := (FBasis K).repr xF
  have hxF_sum : (E : Module.End K (ToeplitzAlgebra K)) (XGen K) =
      ∑ p ∈ cx.support, cx p • FMat K p.1 p.2 :=
    FSubmodule_repr_sum_eq K xF
  have hxF_eq : (E : Module.End K (ToeplitzAlgebra K)) (XGen K) =
      ∑ p ∈ cx.support, (if p.2 = 0 then cx p else 0) • FMat K p.1 0 := by
    have hmul : (E : Module.End K (ToeplitzAlgebra K)) (XGen K) =
        (E : Module.End K (ToeplitzAlgebra K)) (XGen K) * FMat K 0 0 := by
      calc (E : Module.End K _) (XGen K)
          = (E : Module.End K _) (XGen K) * (YGen K * XGen K + FMat K 0 0) := by
            rw [YGen_mul_XGen, FMat_zero_zero, vIdem_add_wIdem, mul_one]
      _ = (E : Module.End K _) (XGen K) * FMat K 0 0 := by
          rw [mul_add, ← mul_assoc, hEXY, zero_mul, zero_add]
    rw [hmul, hxF_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_mul_assoc, FMat_mul_FMat]
    split_ifs <;> simp
  let fX : ℕ × ℕ → ToeplitzAlgebra K := fun p ↦
    (if p.2 = 0 then cx p else 0) • YGen K ^ (p.1 + 1)
  refine ⟨-(∑ p ∈ cx.support, fX p), derivationLieAlgebra_ext_XY K ?_ ?_⟩
  · rw [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def]
    have hSX : (∑ p ∈ cx.support, fX p) * XGen K - XGen K * (∑ p ∈ cx.support, fX p) =
        -((E : Module.End K (ToeplitzAlgebra K)) (XGen K)) := by
      rw [hxF_eq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [fX]
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, commutator_YGen_pow_XGen, smul_neg]
    have hneg : (-∑ p ∈ cx.support, fX p) * XGen K - XGen K * (-∑ p ∈ cx.support, fX p) =
        -((∑ p ∈ cx.support, fX p) * XGen K - XGen K * ∑ p ∈ cx.support, fX p) := by
      rw [neg_mul, mul_neg]
      abel
    rw [hneg, hSX, neg_neg]
  · rw [hEY, TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def]
    have hcomm : (∑ p ∈ cx.support, fX p) * YGen K = YGen K * (∑ p ∈ cx.support, fX p) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [fX]
      rw [smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_succ']
    rw [neg_mul, mul_neg, hcomm, sub_self]

private theorem derivationLieAlgebra_decomp_of_mem_FSubmodule
    (E : TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K))
    (hEY : (E : Module.End K (ToeplitzAlgebra K)) (YGen K) ∈ FSubmodule K) :
    ∃ a : ToeplitzAlgebra K, E = TauCeti.innerDerivation K a := by
  let yF : FSubmodule K := ⟨(E : Module.End K (ToeplitzAlgebra K)) (YGen K), hEY⟩
  let cy := (FBasis K).repr yF
  have hyF_sum : (E : Module.End K (ToeplitzAlgebra K)) (YGen K) =
      ∑ p ∈ cy.support, cy p • FMat K p.1 p.2 :=
    FSubmodule_repr_sum_eq K yF
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ToeplitzAlgebra K,
      b₁ * YGen K - YGen K * b₁ = (E : Module.End K (ToeplitzAlgebra K)) (YGen K) := by
    refine ⟨∑ p ∈ cy.support, cy p • (YGen K ^ p.1 * XGen K ^ (p.2 + 1)), ?_⟩
    rw [hyF_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, commutator_YGen_pow_XGen_pow]
  obtain ⟨E₂, hE₂⟩ : ∃ E₂ : TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K),
      E₂ = E - TauCeti.innerDerivation K b₁ := ⟨_, rfl⟩
  have hE₂Y : (E₂ : Module.End K (ToeplitzAlgebra K)) (YGen K) = 0 := by
    rw [hE₂, AddSubgroupClass.coe_sub, LinearMap.sub_apply, TauCeti.coe_innerDerivation,
      LieAlgebra.ad_apply, Ring.lie_def, hb₁, sub_self]
  obtain ⟨b₂, hb₂⟩ := derivationLieAlgebra_decomp_of_kill_YGen K E₂ hE₂Y
  refine ⟨b₁ + b₂, ?_⟩
  rw [map_add, ← hb₂, hE₂]
  abel

/-- Every associative `K`-derivation of `ToeplitzAlgebra K` decomposes as
`ad a + ∂_r` (`prop:assoc-derivations-toeplitz`). -/
theorem derivationLieAlgebra_decomp
    (D : TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K)) :
    ∃ (a : ToeplitzAlgebra K) (r : K[T;T⁻¹]),
      D = TauCeti.innerDerivation K a + partialDerivLie K r := by
  let r : K[T;T⁻¹] := laurentHom K ((D : Module.End K (ToeplitzAlgebra K)) (YGen K))
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K),
      D₁ = D - partialDeriv K r := ⟨_, rfl⟩
  have hD₁Y : (D₁ : Module.End K (ToeplitzAlgebra K)) (YGen K) ∈ FSubmodule K := by
    rw [← mem_ker_laurentHom_iff, hD₁, AddSubgroupClass.coe_sub, LinearMap.sub_apply,
      map_sub, partialDeriv_YGen, laurentHom_tildeElement]
    exact sub_self _
  obtain ⟨a, ha⟩ := derivationLieAlgebra_decomp_of_mem_FSubmodule K D₁ hD₁Y
  refine ⟨a, r, ?_⟩
  rw [partialDerivLie_apply, ← ha, hD₁]
  abel

/-- Uniqueness in `prop:assoc-derivations-toeplitz`: if `ad a + ∂_r = 0`, then `r = 0` and
`a ∈ K · 1`. -/
theorem derivationLieAlgebra_decomp_unique {a : ToeplitzAlgebra K} {r : K[T;T⁻¹]}
    (h : TauCeti.innerDerivation K a + partialDerivLie K r = 0) :
    r = 0 ∧ ∃ c : K, a = c • (1 : ToeplitzAlgebra K) := by
  have hr : r = 0 := by
    have hY := congrArg (fun D : TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K) ↦
      laurentHom K ((D : Module.End K (ToeplitzAlgebra K)) (YGen K))) h
    simp only [AddMemClass.coe_add, LinearMap.add_apply, TauCeti.coe_innerDerivation,
      LieAlgebra.ad_apply, Ring.lie_def, partialDerivLie_apply, partialDeriv_YGen,
      ZeroMemClass.coe_zero, LinearMap.zero_apply, map_zero, map_add, map_sub, map_mul,
      laurentHom_YGen, laurentHom_tildeElement] at hY
    rwa [mul_comm (laurentHom K a) (T 1), sub_self, zero_add] at hY
  refine ⟨hr, ?_⟩
  subst hr
  simp only [map_zero, add_zero] at h
  have hcommF : ∀ f ∈ FSubmodule K,
      shiftRep K a * shiftRep K f = shiftRep K f * shiftRep K a := by
    intro f _
    have hf := congrArg (fun D : TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K) ↦
      shiftRep K ((D : Module.End K (ToeplitzAlgebra K)) f)) h
    simp only [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def,
      ZeroMemClass.coe_zero, LinearMap.zero_apply, map_zero, map_sub, map_mul] at hf
    exact sub_eq_zero.mp hf
  obtain ⟨c, hc⟩ := centralizer_FSubmodule_rcf K hcommF
  refine ⟨c, shiftRep_injective K ?_⟩
  simpa only [map_smul, map_one] using hc

end AssocDerivations

/-! ### 4. Lie derivations of `F⁻` (`lem:finitary-lie-derivations`) -/

section FinitaryLieDerivations

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type u) [CommRing K]

private noncomputable def FUnit (i j : ℕ) : ↥(FLieIdeal K) :=
  ⟨FMat K i j, (mem_FLieIdeal_iff K).mpr (FMat_mem_FSubmodule K i j)⟩

private theorem coe_FUnit (i j : ℕ) :
    (FUnit K i j : ToeplitzAlgebra K) = FMat K i j := rfl

private theorem shiftRep_FUnit (i j : ℕ) :
    shiftRep K (FUnit K i j : ToeplitzAlgebra K) = Matrix.RcfMatrix.single i j (1 : K) :=
  shiftRep_FMat K i j

private theorem coe_bracket_FLieIdeal (f g : ↥(FLieIdeal K)) :
    ((⁅f, g⁆ : ↥(FLieIdeal K)) : ToeplitzAlgebra K) =
      (f : ToeplitzAlgebra K) * (g : ToeplitzAlgebra K) -
        (g : ToeplitzAlgebra K) * (f : ToeplitzAlgebra K) := by
  change ⁅(f : ToeplitzAlgebra K), (g : ToeplitzAlgebra K)⁆ = _
  rw [Ring.lie_def]

private theorem FUnit_bracket_FUnit (i j k l : ℕ) :
    ⁅FUnit K i j, FUnit K k l⁆ =
      (if j = k then FUnit K i l else 0) - (if l = i then FUnit K k j else 0) := by
  refine Subtype.ext ?_
  rw [AddSubgroupClass.coe_sub, coe_bracket_FLieIdeal, coe_FUnit, coe_FUnit, FMat_mul_FMat,
    FMat_mul_FMat]
  split_ifs <;> simp [coe_FUnit]

private theorem isFinSupp_shiftRep_of_mem_FSubmodule {x : ToeplitzAlgebra K}
    (hx : x ∈ FSubmodule K) : (shiftRep K x).IsFinSupp := by
  rw [shiftRep_eq_ofFinSupp_FNonUnitalAlgEquiv K x hx]
  change Matrix.RcfMatrix.ofFinSupp K _ ∈ {M : Matrix.RcfMatrix ℕ K | M.IsFinSupp}
  rw [← Matrix.RcfMatrix.range_ofFinSupp K]
  exact ⟨_, rfl⟩

private noncomputable def finSuppMatrixOfIsFinSupp {M : Matrix.RcfMatrix ℕ K} (hM : M.IsFinSupp) :
    Matrix.FinSuppMatrix ℕ K :=
  ⟨Finsupp.onFinset hM.toFinset (fun p : ℕ × ℕ ↦ M.entry p.1 p.2) fun _ hp ↦
    (Set.Finite.mem_toFinset hM).mpr hp⟩

private theorem ofFinSupp_finSuppMatrixOfIsFinSupp {M : Matrix.RcfMatrix ℕ K}
    (hM : M.IsFinSupp) :
    Matrix.RcfMatrix.ofFinSupp K (finSuppMatrixOfIsFinSupp K hM) = M := by
  ext i j
  rw [Matrix.RcfMatrix.entry_ofFinSupp]
  change ((finSuppMatrixOfIsFinSupp K hM).toFinsupp) (i, j) = M.entry i j
  rw [finSuppMatrixOfIsFinSupp, Finsupp.onFinset_apply]

private noncomputable def rcfComm (B : Matrix.RcfMatrix ℕ K) (f : ↥(FLieIdeal K)) :
    ↥(FLieIdeal K) :=
  let hf : (shiftRep K (f : ToeplitzAlgebra K)).IsFinSupp :=
    isFinSupp_shiftRep_of_mem_FSubmodule K ((mem_FLieIdeal_iff K).mp f.2)
  let hM : (B * shiftRep K (f : ToeplitzAlgebra K) -
      shiftRep K (f : ToeplitzAlgebra K) * B).IsFinSupp :=
    (hf.mul_left B).sub (hf.mul_right B)
  let g := (FNonUnitalAlgEquiv K).symm (finSuppMatrixOfIsFinSupp K hM)
  ⟨g.1, (mem_FLieIdeal_iff K).mpr ((mem_FNonUnitalAlg_iff K).mp g.2)⟩

private theorem shiftRep_rcfComm (B : Matrix.RcfMatrix ℕ K) (f : ↥(FLieIdeal K)) :
    shiftRep K (rcfComm K B f : ToeplitzAlgebra K) =
      B * shiftRep K (f : ToeplitzAlgebra K) - shiftRep K (f : ToeplitzAlgebra K) * B := by
  dsimp only [rcfComm]
  set hf := isFinSupp_shiftRep_of_mem_FSubmodule K ((mem_FLieIdeal_iff K).mp f.2)
  set hM := (hf.mul_left B).sub (hf.mul_right B)
  set N := finSuppMatrixOfIsFinSupp K hM
  set g := (FNonUnitalAlgEquiv K).symm N
  rw [shiftRep_eq_ofFinSupp_FNonUnitalAlgEquiv K g.1 ((mem_FNonUnitalAlg_iff K).mp g.2)]
  have hg : (⟨g.1, g.2⟩ : ↥(FNonUnitalAlg K)) = g := rfl
  rw [hg, NonUnitalAlgEquiv.apply_symm_apply]
  exact ofFinSupp_finSuppMatrixOfIsFinSupp K hM

private theorem rcfComm_add (B : Matrix.RcfMatrix ℕ K) (f g : ↥(FLieIdeal K)) :
    rcfComm K B (f + g) = rcfComm K B f + rcfComm K B g :=
  Subtype.ext <| shiftRep_injective K <| by
    rw [AddMemClass.coe_add, map_add, shiftRep_rcfComm, shiftRep_rcfComm, shiftRep_rcfComm,
      AddMemClass.coe_add, map_add, mul_add, add_mul]
    abel

private theorem rcfComm_smul (B : Matrix.RcfMatrix ℕ K) (c : K) (f : ↥(FLieIdeal K)) :
    rcfComm K B (c • f) = c • rcfComm K B f :=
  Subtype.ext <| shiftRep_injective K <| by
    rw [SetLike.val_smul, map_smul, shiftRep_rcfComm, shiftRep_rcfComm,
      SetLike.val_smul, map_smul, mul_smul_comm, smul_mul_assoc, smul_sub]

private theorem rcfComm_leibniz (B : Matrix.RcfMatrix ℕ K) (f g : ↥(FLieIdeal K)) :
    rcfComm K B ⁅f, g⁆ = ⁅f, rcfComm K B g⁆ - ⁅g, rcfComm K B f⁆ :=
  Subtype.ext <| shiftRep_injective K <| by
    simp only [AddSubgroupClass.coe_sub, coe_bracket_FLieIdeal, map_sub, map_mul,
      shiftRep_rcfComm]
    simp only [mul_sub, sub_mul, mul_assoc]
    abel

private noncomputable def rcfCommDeriv (B : Matrix.RcfMatrix ℕ K) :
    LieDerivation K ↥(FLieIdeal K) ↥(FLieIdeal K) where
  toFun := rcfComm K B
  map_add' := rcfComm_add K B
  map_smul' c f := by rw [RingHom.id_apply, rcfComm_smul]
  leibniz' := rcfComm_leibniz K B

private theorem rcfCommDeriv_apply (B : Matrix.RcfMatrix ℕ K) (f : ↥(FLieIdeal K)) :
    rcfCommDeriv K B f = rcfComm K B f := rfl

private noncomputable def matEntry (g : ↥(FLieIdeal K)) (a b : ℕ) : K :=
  (shiftRep K (g : ToeplitzAlgebra K)).entry a b

private theorem matEntry_sub (f g : ↥(FLieIdeal K)) (a b : ℕ) :
    matEntry K (f - g) a b = matEntry K f a b - matEntry K g a b := by
  simp only [matEntry, AddSubgroupClass.coe_sub, map_sub, Matrix.RcfMatrix.entry_sub]

private theorem matEntry_zero (a b : ℕ) : matEntry K 0 a b = 0 := by
  simp only [matEntry, ZeroMemClass.coe_zero, map_zero, Matrix.RcfMatrix.entry_zero]

private theorem matEntry_bracket_FUnit (i j : ℕ) (g : ↥(FLieIdeal K)) (a b : ℕ) :
    matEntry K ⁅FUnit K i j, g⁆ a b =
      (if i = a then matEntry K g j b else 0) - (if j = b then matEntry K g a i else 0) := by
  simp only [matEntry, coe_bracket_FLieIdeal, map_sub, map_mul, shiftRep_FUnit,
    Matrix.RcfMatrix.entry_sub, Matrix.RcfMatrix.single_mul_entry,
    Matrix.RcfMatrix.mul_single_entry, one_mul, mul_one]

private theorem matEntry_leibniz_FUnit
    (δ : LieDerivation K ↥(FLieIdeal K) ↥(FLieIdeal K)) (i j k l a b : ℕ) :
    matEntry K (δ ⁅FUnit K i j, FUnit K k l⁆) a b =
      ((if i = a then matEntry K (δ (FUnit K k l)) j b else 0) -
        (if j = b then matEntry K (δ (FUnit K k l)) a i else 0)) -
      ((if k = a then matEntry K (δ (FUnit K i j)) l b else 0) -
        (if l = b then matEntry K (δ (FUnit K i j)) a k else 0)) := by
  have hleib : δ ⁅FUnit K i j, FUnit K k l⁆ =
      ⁅FUnit K i j, δ (FUnit K k l)⁆ - ⁅FUnit K k l, δ (FUnit K i j)⁆ :=
    δ.leibniz' (FUnit K i j) (FUnit K k l)
  rw [hleib, matEntry_sub, matEntry_bracket_FUnit, matEntry_bracket_FUnit]

private theorem matEntry_rcfCommDeriv_FUnit (B : Matrix.RcfMatrix ℕ K) (i j a b : ℕ) :
    matEntry K (rcfCommDeriv K B (FUnit K i j)) a b =
      (if j = b then B.entry a i else 0) - (if i = a then B.entry j b else 0) := by
  rw [rcfCommDeriv_apply, matEntry, shiftRep_rcfComm, shiftRep_FUnit,
    Matrix.RcfMatrix.entry_sub, Matrix.RcfMatrix.mul_single_entry,
    Matrix.RcfMatrix.single_mul_entry, mul_one, one_mul]

private theorem matEntry_rcfCommDeriv_add (A B : Matrix.RcfMatrix ℕ K) (f : ↥(FLieIdeal K))
    (a b : ℕ) :
    matEntry K (rcfCommDeriv K (A + B) f) a b =
      matEntry K (rcfCommDeriv K A f) a b + matEntry K (rcfCommDeriv K B f) a b := by
  simp only [matEntry, rcfCommDeriv_apply, shiftRep_rcfComm, add_mul, mul_add,
    Matrix.RcfMatrix.entry_sub, Matrix.RcfMatrix.entry_add]
  abel

private theorem skew_neg_eq {a b : K} (h : a + b = 0) : -a = b := by
  calc -a = b - (a + b) := by abel
    _ = b := by rw [h, sub_zero]

private theorem lieDeriv_diag_zero_off
    (δ : LieDerivation K ↥(FLieIdeal K) ↥(FLieIdeal K))
    {k a b : ℕ} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) :
    matEntry K (δ (FUnit K k k)) a b = 0 := by
  have hbr : ⁅FUnit K a a, FUnit K k k⁆ = 0 := by
    rw [FUnit_bracket_FUnit]; simp [hak, hak.symm]
  have h := matEntry_leibniz_FUnit K δ a a k k a b
  rw [hbr, map_zero, matEntry_zero] at h
  simp only [↓reduceIte, hab, Ne.symm hak, Ne.symm hbk, sub_zero] at h
  exact h.symm

private theorem lieDeriv_diag_skew_off
    (δ : LieDerivation K ↥(FLieIdeal K) ↥(FLieIdeal K))
    {i j : ℕ} (hij : i ≠ j) :
    matEntry K (δ (FUnit K i i)) i j + matEntry K (δ (FUnit K j j)) i j = 0 := by
  have hbr : ⁅FUnit K i i, FUnit K j j⁆ = 0 := by
    rw [FUnit_bracket_FUnit]; simp [hij, hij.symm]
  have h := matEntry_leibniz_FUnit K δ i i j j i j
  rw [hbr, map_zero, matEntry_zero] at h
  simp only [↓reduceIte, hij, Ne.symm hij, sub_zero, zero_sub, sub_neg_eq_add] at h
  rw [add_comm] at h
  exact h.symm

private noncomputable def lieDerivDiagMatrix
    (δ : LieDerivation K ↥(FLieIdeal K) ↥(FLieIdeal K)) : Matrix.RcfMatrix ℕ K where
  entry i j := if i = j then 0 else -matEntry K (δ (FUnit K i i)) i j
  finite_row i := ((shiftRep K (δ (FUnit K i i) : ToeplitzAlgebra K)).finite_row i).subset
    fun j hj ↦ by
      by_cases hij : i = j
      · subst hij; simp at hj
      · simpa [hij, matEntry] using hj
  finite_col j := ((shiftRep K (δ (FUnit K j j) : ToeplitzAlgebra K)).finite_col j).subset
    fun i hi ↦ by
      by_cases hij : i = j
      · subst hij; simp at hi
      · have hneg := skew_neg_eq K (lieDeriv_diag_skew_off K δ hij)
        simp only [Set.mem_ofPred_eq] at hi ⊢
        rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), hneg] at hi
        exact hi

private theorem lieDerivDiagMatrix_entry
    (δ : LieDerivation K ↥(FLieIdeal K) ↥(FLieIdeal K)) (i j : ℕ) :
    (lieDerivDiagMatrix K δ).entry i j =
      if i = j then 0 else -matEntry K (δ (FUnit K i i)) i j := rfl

private theorem lieDeriv_sub_diagMatrix_diag_zero
    (δ : LieDerivation K ↥(FLieIdeal K) ↥(FLieIdeal K)) (k : ℕ) :
    (δ - rcfCommDeriv K (lieDerivDiagMatrix K δ)) (FUnit K k k) = 0 := by
  let A := lieDerivDiagMatrix K δ
  let δ₁ := δ - rcfCommDeriv K A
  have hδ₁_sub : ∀ f a b, matEntry K (δ₁ f) a b =
      matEntry K (δ f) a b - matEntry K (rcfCommDeriv K A f) a b := fun f a b ↦ by
    dsimp only [δ₁]; rw [LieDerivation.sub_apply, matEntry_sub]
  have hδ₁_off : ∀ a b : ℕ, a ≠ b → matEntry K (δ₁ (FUnit K k k)) a b = 0 := by
    intro a b hab
    rw [hδ₁_sub, matEntry_rcfCommDeriv_FUnit, lieDerivDiagMatrix_entry, lieDerivDiagMatrix_entry]
    by_cases hka : k = a
    · subst hka; simp [hab]
    · by_cases hkb : k = b
      · subst hkb
        have hneg := skew_neg_eq K (lieDeriv_diag_skew_off K δ hab)
        simp [hab, Ne.symm hab, hneg]
      · simp [hka, hkb, lieDeriv_diag_zero_off K δ hab (Ne.symm hka) (Ne.symm hkb)]
  have hδ₁_const : ∀ r : ℕ,
      matEntry K (δ₁ (FUnit K k k)) k k = matEntry K (δ₁ (FUnit K k k)) r r := by
    intro r
    by_cases hkr : k = r
    · subst hkr; rfl
    · have hbr : ⁅FUnit K k k, FUnit K k r⁆ = FUnit K k r := by
        rw [FUnit_bracket_FUnit]; simp [Ne.symm hkr]
      have h := matEntry_leibniz_FUnit K δ₁ k k k r k r
      rw [hbr] at h
      simp only [↓reduceIte, hkr, sub_zero] at h
      have hdiff : matEntry K (δ₁ (FUnit K k k)) r r - matEntry K (δ₁ (FUnit K k k)) k k =
          matEntry K (δ₁ (FUnit K k r)) k r -
            (matEntry K (δ₁ (FUnit K k r)) k r -
              (matEntry K (δ₁ (FUnit K k k)) r r - matEntry K (δ₁ (FUnit K k k)) k k)) := by
        abel
      rw [← h, sub_self] at hdiff
      exact (eq_of_sub_eq_zero hdiff).symm
  refine Subtype.ext <| shiftRep_injective K ?_
  rw [ZeroMemClass.coe_zero, map_zero]
  ext a b
  rw [Matrix.RcfMatrix.entry_zero]
  change matEntry K (δ₁ (FUnit K k k)) a b = 0
  by_cases hab : a = b
  · subst hab
    rw [← hδ₁_const a]
    have hfin : (shiftRep K (δ₁ (FUnit K k k) : ToeplitzAlgebra K)).IsFinSupp :=
      isFinSupp_shiftRep_of_mem_FSubmodule K ((mem_FLieIdeal_iff K).mp (δ₁ (FUnit K k k)).2)
    let r : ℕ := hfin.toFinset.sup Prod.fst + 1
    have hr_not : (r, r) ∉ hfin.toFinset := fun hmem ↦ by
      have hle := Finset.le_sup (f := Prod.fst) hmem
      dsimp only at hle
      omega
    have hr0 : matEntry K (δ₁ (FUnit K k k)) r r = 0 := by
      by_contra hne
      exact hr_not ((Set.Finite.mem_toFinset hfin).mpr hne)
    rw [hδ₁_const r, hr0]
  · exact hδ₁_off a b hab

private theorem lieDeriv_vanish_diag_off_supp
    (δ₁ : LieDerivation K ↥(FLieIdeal K) ↥(FLieIdeal K))
    (hdiag : ∀ k : ℕ, δ₁ (FUnit K k k) = 0)
    {i j a b : ℕ} (hij : i ≠ j) (h1 : ¬(a = i ∧ b = j)) (h2 : ¬(a = j ∧ b = i)) :
    matEntry K (δ₁ (FUnit K i j)) a b = 0 := by
  by_cases hab : a = b
  · subst hab
    have hbr : ⁅FUnit K i i, FUnit K i j⁆ = FUnit K i j := by
      rw [FUnit_bracket_FUnit]; simp [Ne.symm hij]
    have h := matEntry_leibniz_FUnit K δ₁ i i i j a a
    rw [hbr, hdiag i] at h
    by_cases hai : i = a
    · subst hai; simp only [↓reduceIte, ite_self, sub_self, matEntry_zero] at h; exact h
    · simp only [hai, ↓reduceIte, ite_self, sub_self, matEntry_zero] at h; exact h
  · have hout : a ∉ ({i, j} : Set ℕ) ∨ b ∉ ({i, j} : Set ℕ) := by
      by_contra hboth
      push Not at hboth
      rcases hboth.1 with rfl | rfl <;> rcases hboth.2 with rfl | rfl
      · exact hab rfl
      · exact h1 ⟨rfl, rfl⟩
      · exact h2 ⟨rfl, rfl⟩
      · exact hab rfl
    rcases hout with ha | hb
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
      have hbr : ⁅FUnit K a a, FUnit K i j⁆ = 0 := by
        rw [FUnit_bracket_FUnit]; simp [ha.1, Ne.symm ha.2]
      have h := matEntry_leibniz_FUnit K δ₁ a a i j a b
      rw [hbr, map_zero, matEntry_zero, hdiag a] at h
      simp only [↓reduceIte, hab, matEntry_zero, ite_self, sub_self, sub_zero] at h
      exact h.symm
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb
      have hbr : ⁅FUnit K b b, FUnit K i j⁆ = 0 := by
        rw [FUnit_bracket_FUnit]; simp [hb.1, Ne.symm hb.2]
      have h := matEntry_leibniz_FUnit K δ₁ b b i j a b
      rw [hbr, map_zero, matEntry_zero, hdiag b] at h
      simp only [↓reduceIte, Ne.symm hab, matEntry_zero, ite_self, sub_self, zero_sub,
        sub_zero] at h
      exact neg_eq_zero.mp h.symm

private theorem lieDeriv_vanish_diag_swap_zero
    (δ₁ : LieDerivation K ↥(FLieIdeal K) ↥(FLieIdeal K))
    {i k : ℕ} (hik : i ≠ k) :
    matEntry K (δ₁ (FUnit K i k)) k i = 0 := by
  let j : ℕ := i + k + 1
  have hij : i ≠ j := by omega
  have hjk : j ≠ k := by omega
  have hbr : ⁅FUnit K i j, FUnit K j k⁆ = FUnit K i k := by
    rw [FUnit_bracket_FUnit]; simp [hik.symm]
  have h := matEntry_leibniz_FUnit K δ₁ i j j k k i
  rw [hbr] at h
  simp only [hik, hik.symm, hij.symm, hjk, ↓reduceIte, sub_self] at h
  exact h

private theorem lieDeriv_vanish_diag_cocycle
    (δ₁ : LieDerivation K ↥(FLieIdeal K) ↥(FLieIdeal K))
    {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    matEntry K (δ₁ (FUnit K i k)) i k =
      matEntry K (δ₁ (FUnit K i j)) i j + matEntry K (δ₁ (FUnit K j k)) j k := by
  have hbr : ⁅FUnit K i j, FUnit K j k⁆ = FUnit K i k := by
    rw [FUnit_bracket_FUnit]; simp [hik.symm]
  have h := matEntry_leibniz_FUnit K δ₁ i j j k i k
  rw [hbr] at h
  simp only [↓reduceIte, hjk, hij.symm, sub_zero, zero_sub, sub_neg_eq_add] at h
  rw [h, add_comm]

private theorem lieDeriv_vanish_diag_skew
    (δ₁ : LieDerivation K ↥(FLieIdeal K) ↥(FLieIdeal K))
    (hdiag : ∀ k : ℕ, δ₁ (FUnit K k k) = 0)
    {i j : ℕ} (hij : i ≠ j) :
    matEntry K (δ₁ (FUnit K i j)) i j + matEntry K (δ₁ (FUnit K j i)) j i = 0 := by
  have hbr : ⁅FUnit K i j, FUnit K j i⁆ = FUnit K i i - FUnit K j j := by
    rw [FUnit_bracket_FUnit]; simp
  have h := matEntry_leibniz_FUnit K δ₁ i j j i i i
  rw [hbr, map_sub, hdiag i, hdiag j, sub_zero, matEntry_zero] at h
  simp only [↓reduceIte, hij.symm, sub_zero, zero_sub, sub_neg_eq_add] at h
  rw [add_comm] at h
  exact h.symm

private noncomputable def lieDerivOffsetDiag
    (δ₁ : LieDerivation K ↥(FLieIdeal K) ↥(FLieIdeal K)) : Matrix.RcfMatrix ℕ K where
  entry a b := if a = b then (if a = 0 then 0 else matEntry K (δ₁ (FUnit K a 0)) a 0) else 0
  finite_row a := (Set.finite_singleton a).subset fun b hb ↦ by
    by_contra hba
    exact hb (ite_eq_right_iff.mpr (fun h ↦ (hba h.symm).elim))
  finite_col b := (Set.finite_singleton b).subset fun a ha ↦ by
    by_contra hab
    exact ha (ite_eq_right_iff.mpr (fun h ↦ (hab h).elim))

private theorem lieDerivOffsetDiag_entry
    (δ₁ : LieDerivation K ↥(FLieIdeal K) ↥(FLieIdeal K)) (a b : ℕ) :
    (lieDerivOffsetDiag K δ₁).entry a b =
      if a = b then (if a = 0 then 0 else matEntry K (δ₁ (FUnit K a 0)) a 0) else 0 := rfl

private theorem lieDeriv_vanish_diag_eq_ad
    (δ₁ : LieDerivation K ↥(FLieIdeal K) ↥(FLieIdeal K))
    (hdiag : ∀ k : ℕ, δ₁ (FUnit K k k) = 0) (i j : ℕ) :
    δ₁ (FUnit K i j) = rcfCommDeriv K (lieDerivOffsetDiag K δ₁) (FUnit K i j) := by
  let H := lieDerivOffsetDiag K δ₁
  let hDiag : ℕ → K := fun a ↦ if a = 0 then 0 else matEntry K (δ₁ (FUnit K a 0)) a 0
  have hxOff_eq : ∀ a b : ℕ, a ≠ b →
      matEntry K (δ₁ (FUnit K a b)) a b = hDiag a - hDiag b := by
    intro a b hab
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b ≠ 0 := hab.symm
      have hsk := lieDeriv_vanish_diag_skew K δ₁ hdiag hab
      simp only [hDiag, ↓reduceIte, hb0, zero_sub]
      exact eq_neg_of_add_eq_zero_left hsk
    · by_cases hb0 : b = 0
      · subst hb0; simp [hDiag, ha0]
      · have hcoc := lieDeriv_vanish_diag_cocycle K δ₁ hab hb0 ha0
        simp only [hDiag, ha0, hb0, ↓reduceIte]
        exact eq_sub_of_add_eq hcoc.symm
  refine Subtype.ext <| shiftRep_injective K ?_
  ext a b
  change matEntry K (δ₁ (FUnit K i j)) a b = matEntry K (rcfCommDeriv K H (FUnit K i j)) a b
  rw [matEntry_rcfCommDeriv_FUnit, lieDerivOffsetDiag_entry, lieDerivOffsetDiag_entry]
  by_cases hij : i = j
  · subst hij
    rw [hdiag i, matEntry_zero]
    by_cases hia : i = a
    · subst hia
      by_cases hib : i = b
      · subst hib; simp
      · simp [hib]
    · by_cases hib : i = b
      · subst hib; simp [hia, Ne.symm hia]
      · simp [hia, hib]
  · by_cases haij : a = i ∧ b = j
    · rcases haij with ⟨rfl, rfl⟩
      simp [hxOff_eq a b hij, hDiag]
    · by_cases haji : a = j ∧ b = i
      · rcases haji with ⟨rfl, rfl⟩
        rw [lieDeriv_vanish_diag_swap_zero K δ₁ hij]
        simp [hij, Ne.symm hij]
      · rw [lieDeriv_vanish_diag_off_supp K δ₁ hdiag hij haij haji]
        have h1 : (if j = b then if a = i then hDiag a else 0 else 0) = 0 := by
          split_ifs with hjb hai
          · exact (haij ⟨hai, hjb.symm⟩).elim
          · rfl
          · rfl
        have h2 : (if i = a then if j = b then hDiag j else 0 else 0) = 0 := by
          split_ifs with hia hjb
          · exact (haij ⟨hia.symm, hjb.symm⟩).elim
          · rfl
          · rfl
        change 0 = (if j = b then if a = i then hDiag a else 0 else 0) -
          (if i = a then if j = b then hDiag j else 0 else 0)
        rw [h1, h2, sub_self]

/-- Every `K`-Lie derivation of `FLieIdeal K` is given by commutator with a matrix
`B : Matrix.RcfMatrix ℕ K`, unique up to scalar multiples of the identity
(`lem:finitary-lie-derivations`). -/
theorem finitary_lie_derivation_eq_ad
    (δ : LieDerivation K ↥(FLieIdeal K) ↥(FLieIdeal K)) :
    ∃ B : Matrix.RcfMatrix ℕ K,
      (∀ f : ↥(FLieIdeal K),
        shiftRep K (δ f : ToeplitzAlgebra K) =
          B * shiftRep K (f : ToeplitzAlgebra K) -
            shiftRep K (f : ToeplitzAlgebra K) * B) ∧
      ∀ B' : Matrix.RcfMatrix ℕ K,
        (∀ f : ↥(FLieIdeal K),
          shiftRep K (δ f : ToeplitzAlgebra K) =
            B' * shiftRep K (f : ToeplitzAlgebra K) -
              shiftRep K (f : ToeplitzAlgebra K) * B') →
        ∃ c : K, B - B' = c • (1 : Matrix.RcfMatrix ℕ K) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix.RcfMatrix ℕ K, A = lieDerivDiagMatrix K δ := ⟨_, rfl⟩
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : LieDerivation K ↥(FLieIdeal K) ↥(FLieIdeal K),
      δ₁ = δ - rcfCommDeriv K A := ⟨_, rfl⟩
  have hdiag : ∀ k : ℕ, δ₁ (FUnit K k k) = 0 := fun k ↦ by
    rw [hδ₁, hA]
    exact lieDeriv_sub_diagMatrix_diag_zero K δ k
  obtain ⟨H, hH⟩ : ∃ H : Matrix.RcfMatrix ℕ K, H = lieDerivOffsetDiag K δ₁ := ⟨_, rfl⟩
  obtain ⟨B, hB_eq⟩ : ∃ B : Matrix.RcfMatrix ℕ K, B = A + H := ⟨_, rfl⟩
  have hunit_zero : ∀ i j : ℕ, (δ - rcfCommDeriv K B) (FUnit K i j) = 0 := by
    intro i j
    refine Subtype.ext <| shiftRep_injective K ?_
    rw [ZeroMemClass.coe_zero, map_zero]
    ext a b
    rw [Matrix.RcfMatrix.entry_zero]
    change matEntry K ((δ - rcfCommDeriv K B) (FUnit K i j)) a b = 0
    have hdiff : matEntry K ((δ - rcfCommDeriv K B) (FUnit K i j)) a b =
        matEntry K (δ₁ (FUnit K i j)) a b - matEntry K (rcfCommDeriv K H (FUnit K i j)) a b := by
      rw [LieDerivation.sub_apply, matEntry_sub, hδ₁, LieDerivation.sub_apply, matEntry_sub,
        hB_eq, matEntry_rcfCommDeriv_add]
      abel
    rw [hdiff, hH, ← lieDeriv_vanish_diag_eq_ad K δ₁ hdiag i j, sub_self]
  have hzero : ∀ f : ↥(FLieIdeal K), (δ - rcfCommDeriv K B) f = 0 := by
    intro f
    have hf : (f : ToeplitzAlgebra K) ∈
        Submodule.span K (Set.range fun p : ℕ × ℕ ↦ FMat K p.1 p.2) := by
      rw [← FSubmodule_def, ← mem_FLieIdeal_iff]
      exact f.2
    have hspan : ∀ x : ToeplitzAlgebra K,
        (hx : x ∈ Submodule.span K (Set.range fun p : ℕ × ℕ ↦ FMat K p.1 p.2)) →
          (δ - rcfCommDeriv K B)
            ⟨x, (mem_FLieIdeal_iff K).mpr (by rw [FSubmodule_def]; exact hx)⟩ = 0 := by
      intro x hx
      refine Submodule.span_induction (p := fun y hy ↦
        (δ - rcfCommDeriv K B)
          ⟨y, (mem_FLieIdeal_iff K).mpr (by rw [FSubmodule_def]; exact hy)⟩ = 0) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨⟨i, j⟩, rfl⟩
        exact hunit_zero i j
      · exact map_zero (δ - rcfCommDeriv K B)
      · intro x y hx hy hx0 hy0
        have hadd : (⟨x + y, (mem_FLieIdeal_iff K).mpr
            (by rw [FSubmodule_def]; exact Submodule.add_mem _ hx hy)⟩ : ↥(FLieIdeal K)) =
            ⟨x, (mem_FLieIdeal_iff K).mpr (by rw [FSubmodule_def]; exact hx)⟩ +
            ⟨y, (mem_FLieIdeal_iff K).mpr (by rw [FSubmodule_def]; exact hy)⟩ := rfl
        rw [hadd, map_add, hx0, hy0, add_zero]
      · intro c x hx hx0
        have hsmul : (⟨c • x, (mem_FLieIdeal_iff K).mpr
            (by rw [FSubmodule_def]; exact Submodule.smul_mem _ c hx)⟩ : ↥(FLieIdeal K)) =
            c • ⟨x, (mem_FLieIdeal_iff K).mpr (by rw [FSubmodule_def]; exact hx)⟩ := rfl
        rw [hsmul, map_smul, hx0, smul_zero]
    have hf_eq : f = ⟨f.1, (mem_FLieIdeal_iff K).mpr (by rw [FSubmodule_def]; exact hf)⟩ := rfl
    rw [hf_eq]
    exact hspan f.1 hf
  have hB : ∀ f : ↥(FLieIdeal K),
      shiftRep K (δ f : ToeplitzAlgebra K) =
        B * shiftRep K (f : ToeplitzAlgebra K) - shiftRep K (f : ToeplitzAlgebra K) * B := by
    intro f
    have hf0 := hzero f
    rw [LieDerivation.sub_apply, sub_eq_zero] at hf0
    rw [hf0, rcfCommDeriv_apply, shiftRep_rcfComm]
  refine ⟨B, hB, fun B' hB' ↦ centralizer_FSubmodule_rcf K fun f hf ↦ ?_⟩
  let g : ↥(FLieIdeal K) := ⟨f, (mem_FLieIdeal_iff K).mpr hf⟩
  have h1 := hB g
  have h2 := hB' g
  have hsub : (B - B') * shiftRep K f - shiftRep K f * (B - B') = 0 := by
    rw [sub_mul, mul_sub]
    calc B * shiftRep K f - B' * shiftRep K f - (shiftRep K f * B - shiftRep K f * B')
        = (B * shiftRep K f - shiftRep K f * B) - (B' * shiftRep K f - shiftRep K f * B') := by
          abel
    _ = 0 := by rw [← h1, ← h2, sub_self]
  exact sub_eq_zero.mp hsub

end FinitaryLieDerivations

end Papers.arxiv_2609_04745
