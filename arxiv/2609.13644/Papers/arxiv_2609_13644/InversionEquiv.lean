module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Na Zhang, "Basis Rigidity of
   the AES S-box and Generic Rigidity of Inversion under Affine Transformations",
   arXiv:2609.13644 (v1), https://arxiv.org/abs/2609.13644. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13644.Defs

import PaperLib.Algebra.DivisionRing.HuaIdentity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Basic

/-!
# Two-Sided Linear Equivalences and Stabilizer Reduction for Inversion

This module formalizes Section 2.2 (`\label{sec:postprocessed-inversion}`) of
`arXiv:2609.13644v1`:

1. **Frobenius generation of `\mathrm{Gal}(\mathbb{F}_{2^n}/\mathbb{F}_2)`**: every
   `\mathbb{F}_2`-algebra automorphism of a finite field `F` of characteristic `2` is a power
   `\sigma^r` (`0 \le r < \dim_{\mathbb{F}_2} F`) of the Frobenius map `\sigma(x) = x^2`.
2. **Classification of two-sided linear equivalences of inversion (`\label{thm:yuan}`)**: for
   `n = \dim_{\mathbb{F}_2} F \ge 4` and `T, U \in \mathrm{GL}_{\mathbb{F}_2}(F)`, the relation
   `J_n \circ T = U \circ J_n` holds if and only if `T = M_a \sigma^r` and `U = M_{a^{-1}} \sigma^r`
   for some `a \in F^\times` and `0 \le r < n`.
3. **Stabilizer reduction for transformed and pure inversion (`\label{thm:stabilizer-reduction}`)**:
   characterizing `\mathrm{Stab}(F_{A,c})` in terms of the semilinear candidates `M_a \sigma^r`
   and deducing `\mathrm{Stab}(J_n) = \{\sigma^r : 0 \le r < n\}`.

## Main declarations

* `Papers.arxiv_2609_13644.exists_pow_frobEquiv_of_algEquiv`: every `\mathbb{F}_2`-algebra
  automorphism of `F` equals `frobEquiv F ^ r` for some `r < Module.finrank (ZMod 2) F`.
* `Papers.arxiv_2609_13644.yuan_inverse_equiv`: classification of two-sided linear equivalences
  of finite-field inversion (`\label{thm:yuan}`).
* `Papers.arxiv_2609_13644.mem_linearStabilizer_transformedInv_iff_semilinear`: semilinear
  characterization of `\mathrm{Stab}(F_{A,c})` (`\label{thm:stabilizer-reduction}`).
* `Papers.arxiv_2609_13644.mem_linearStabilizer_fieldInv_iff`: characterization of the pure
  inversion stabilizer `\mathrm{Stab}(J_n)`.

## Source correspondence

* `main.tex` (`arXiv:2609.13644v1`, Section 2.2):
  * Pure inversion stabilizer (line 354): `mem_linearStabilizer_fieldInv_iff`
  * `\label{thm:yuan}` (Theorem 4): `yuan_inverse_equiv`
  * `\label{thm:stabilizer-reduction}` (Theorem 6):
    `mem_linearStabilizer_transformedInv_iff_semilinear`
-/

public section

namespace Papers.arxiv_2609_13644

private lemma frobeniusAlgHom_pow_apply {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (r : ℕ) (x : F) :
    ((FiniteField.frobeniusAlgHom (ZMod 2) F ^ r) x) = (frobEquiv F ^ r) x := by
  induction r generalizing x with
  | zero =>
      simp
  | succ r ih =>
      rw [pow_succ', AlgHom.mul_apply, FiniteField.coe_frobeniusAlgHom, ZMod.card, ih,
        pow_succ', mul_apply_eq_comp, frobEquiv_apply]

/-- Every `\mathbb{F}_2`-algebra automorphism of a finite field `F` of characteristic `2` equals
`\sigma^r` (`\mathrm{frobEquiv}\ F ^ r`) for some `0 \le r < \dim_{\mathbb{F}_2} F`. -/
theorem exists_pow_frobEquiv_of_algEquiv {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (φ : F ≃ₐ[ZMod 2] F) :
    ∃ r : ℕ, r < Module.finrank (ZMod 2) F ∧ φ.toLinearEquiv = frobEquiv F ^ r := by
  let _ := Fintype.ofFinite F
  obtain ⟨k, hk⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod 2) F).2 φ.toAlgHom
  refine ⟨k.1, k.isLt, ?_⟩
  ext x
  have hx : (FiniteField.frobeniusAlgHom (ZMod 2) F ^ k.1) x = φ x :=
    DFunLike.congr_fun hk x
  rw [AlgEquiv.toLinearEquiv_apply, ← hx, frobeniusAlgHom_pow_apply]

private lemma charTwo_sub_eq_add {F : Type*} [Field F] [CharP F 2] (x y : F) :
    x - y = x + y := by
  rw [sub_eq_add_neg, CharTwo.neg_eq]

private lemma charTwo_hua_identity {F : Type*} [Field F] [CharP F 2] {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x * y ≠ 1) :
    (x + x ^ 2 * y)⁻¹ = x⁻¹ + (y⁻¹ + x)⁻¹ := by
  have h1 : x - x * y * x = x + x ^ 2 * y := by
    rw [charTwo_sub_eq_add]
    ring
  have h2 : y⁻¹ - x = y⁻¹ + x := charTwo_sub_eq_add y⁻¹ x
  have h := DivisionRing.hua_identity hx hy hxy
  rwa [h1, h2] at h

/-- Classification of two-sided `\mathbb{F}_2`-linear equivalences of finite-field inversion
(`arXiv:2609.13644v1`, `\label{thm:yuan}`): for `n = \dim_{\mathbb{F}_2} F \ge 4` and
`T, U \in \mathrm{GL}_{\mathbb{F}_2}(F)`, `J_n \circ T = U \circ J_n` if and only if
`T = M_a \sigma^r` and `U = M_{a^{-1}} \sigma^r` for some `a \in F^\times` and `0 \le r < n`. -/
theorem yuan_inverse_equiv {F : Type*} [Field F] [Finite F] [CharP F 2] [Algebra (ZMod 2) F]
    (hn : 4 ≤ Module.finrank (ZMod 2) F) (T U : F ≃ₗ[ZMod 2] F) :
    (∀ x : F, fieldInv (T x) = U (fieldInv x)) ↔
      ∃ (a : Fˣ) (r : ℕ), r < Module.finrank (ZMod 2) F ∧
        T = semilinearCand a r ∧ U = semilinearConjCand a r := by
  let _ := Fintype.ofFinite F
  constructor
  · intro hTU
    have ha0 : T 1 ≠ 0 := fun h0 ↦ one_ne_zero (T.injective (h0.trans T.map_zero.symm))
    let a : Fˣ := Units.mk0 (T 1) ha0
    have ha_val : (a : F) = T 1 := rfl
    have hU1 : U 1 = ((a⁻¹ : Fˣ) : F) := by
      have h1 := hTU 1
      simp only [fieldInv_apply, inv_one] at h1
      rw [← h1, Units.val_inv_eq_inv_val, ha_val]
    let σ₀ : F →+ F :=
      { toFun := fun x ↦ ((a⁻¹ : Fˣ) : F) * T x
        map_zero' := by simp
        map_add' := fun x y ↦ by rw [map_add, mul_add] }
    let τ₀ : F →+ F :=
      { toFun := fun x ↦ (a : F) * U x
        map_zero' := by simp
        map_add' := fun x y ↦ by rw [map_add, mul_add] }
    have hσ1 : σ₀ 1 = 1 := by
      change ((a⁻¹ : Fˣ) : F) * T 1 = 1
      rw [← ha_val, Units.inv_mul]
    have hτ1 : τ₀ 1 = 1 := by
      change (a : F) * U 1 = 1
      rw [hU1, Units.mul_inv]
    have hσ_ne : ∀ x : F, x ≠ 0 → σ₀ x ≠ 0 := by
      intro x hx
      apply mul_ne_zero (Units.ne_zero a⁻¹)
      exact fun h0 ↦ hx (T.injective (h0.trans T.map_zero.symm))
    have hτ_ne : ∀ x : F, x ≠ 0 → τ₀ x ≠ 0 := by
      intro x hx
      apply mul_ne_zero (Units.ne_zero a)
      exact fun h0 ↦ hx (U.injective (h0.trans U.map_zero.symm))
    have hσ_inj : Function.Injective σ₀ := by
      intro x y hxy
      have hxy' : T x = T y := mul_left_cancel₀ (Units.ne_zero a⁻¹) hxy
      exact T.injective hxy'
    have hστ_inv : ∀ x : F, x ≠ 0 → σ₀ x⁻¹ = (τ₀ x)⁻¹ := by
      intro x hx
      have h1 := hTU x⁻¹
      simp only [fieldInv_apply, inv_inv] at h1
      have h2 : T x⁻¹ = (U x)⁻¹ := by
        rw [← inv_inv (T x⁻¹), h1]
      change ((a⁻¹ : Fˣ) : F) * T x⁻¹ = ((a : F) * U x)⁻¹
      rw [h2, mul_inv, Units.val_inv_eq_inv_val]
    have hτσ_inv : ∀ x : F, x ≠ 0 → τ₀ x⁻¹ = (σ₀ x)⁻¹ := by
      intro x hx
      have h1 := hστ_inv x⁻¹ (inv_ne_zero hx)
      rw [inv_inv] at h1
      rw [h1, inv_inv]
    have h_hua_step : ∀ x y : F, x ≠ 0 → y ≠ 0 → x * y ≠ 1 →
        σ₀ (x ^ 2 * y) = (σ₀ x) ^ 2 * τ₀ y := by
      intro x y hx hy hxy
      have hx2y_ne : x + x ^ 2 * y ≠ 0 := by
        have hsub : x - x * y * x ≠ 0 := DivisionRing.sub_mul_self_ne_zero hx hxy
        have heq : x - x * y * x = x + x ^ 2 * y := by
          rw [charTwo_sub_eq_add]
          ring
        rwa [heq] at hsub
      have hyx_ne : y⁻¹ + x ≠ 0 := by
        have hsub : y⁻¹ - x ≠ 0 := DivisionRing.inv_sub_ne_zero hy hxy
        rwa [charTwo_sub_eq_add] at hsub
      have h1 := congrArg τ₀ (charTwo_hua_identity hx hy hxy)
      rw [hτσ_inv (x + x ^ 2 * y) hx2y_ne, map_add, map_add, hτσ_inv x hx,
        hτσ_inv (y⁻¹ + x) hyx_ne, map_add, hστ_inv y hy] at h1
      have hσx_τy : σ₀ x * τ₀ y ≠ 1 := by
        intro heq1
        have hσx_eq : σ₀ x = σ₀ y⁻¹ := by
          rw [hστ_inv y hy]
          exact eq_inv_of_mul_eq_one_left heq1
        have hxy1 : x * y = 1 := by
          rw [hσ_inj hσx_eq, inv_mul_cancel₀ hy]
        exact hxy hxy1
      have h2 := charTwo_hua_identity (hσ_ne x hx) (hτ_ne y hy) hσx_τy
      have h3 : (σ₀ x + σ₀ (x ^ 2 * y))⁻¹ = (σ₀ x + (σ₀ x) ^ 2 * τ₀ y)⁻¹ := h1.trans h2.symm
      exact add_left_cancel (inv_inj.mp h3)
    have hcard : 16 ≤ Fintype.card F := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := F), ZMod.card]
      exact le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hn)
    have hστ_eq : ∀ y : F, σ₀ y = τ₀ y := by
      intro y
      by_cases hy0 : y = 0
      · subst hy0
        simp
      by_cases hy1 : y = 1
      · subst hy1
        obtain ⟨z, hz0, hz1⟩ : ∃ z : F, z ≠ 0 ∧ z ≠ 1 := by
          by_contra hall
          classical
          push Not at hall
          have hsub : Fintype.card F ≤ Fintype.card Bool :=
            Fintype.card_le_of_injective (fun u : F ↦ decide (u = 1)) fun u v huv ↦ by
              simp only [decide_eq_decide] at huv
              by_cases hu0 : u = 0
              · by_cases hv0 : v = 0
                · exact hu0.trans hv0.symm
                · exact absurd (hu0.symm.trans (huv.mpr (hall v hv0))) zero_ne_one
              · by_cases hv0 : v = 0
                · exact absurd (hv0.symm.trans (huv.mp (hall u hu0))) zero_ne_one
                · exact (hall u hu0).trans (hall v hv0).symm
          rw [Fintype.card_bool] at hsub
          omega
        have hz1_ne0 : z + 1 ≠ 0 := by
          intro h0
          apply hz1
          have hneg : z = -1 := eq_neg_of_add_eq_zero_left h0
          rwa [CharTwo.neg_eq] at hneg
        have hz1_ne1 : z + 1 ≠ 1 := fun h1 ↦ hz0 (add_right_cancel (h1.trans (zero_add 1).symm))
        have hstep_z := h_hua_step 1 z one_ne_zero hz0 (by simpa using hz1)
        have hstep_z1 := h_hua_step 1 (z + 1) one_ne_zero hz1_ne0 (by simpa using hz1_ne1)
        simp only [one_pow, one_mul, hσ1] at hstep_z hstep_z1
        have hsum1 : z + (z + 1) = 1 := by
          have hzz : z + z = 0 := CharTwo.add_self_eq_zero z
          calc
            z + (z + 1) = (z + z) + 1 := (add_assoc z z 1).symm
            _ = 1 := by rw [hzz, zero_add]
        calc
          σ₀ 1 = σ₀ (z + (z + 1)) := by rw [hsum1]
          _ = σ₀ z + σ₀ (z + 1) := map_add σ₀ z (z + 1)
          _ = τ₀ z + τ₀ (z + 1) := by rw [hstep_z, hstep_z1]
          _ = τ₀ (z + (z + 1)) := (map_add τ₀ z (z + 1)).symm
          _ = τ₀ 1 := by rw [hsum1]
      · have hstep := h_hua_step 1 y one_ne_zero hy0 (by simpa using hy1)
        simpa [hσ1] using hstep
    have hσinv : ∀ x : F, x ≠ 0 → σ₀ x⁻¹ = (σ₀ x)⁻¹ := by
      intro x hx
      rw [hστ_inv x hx, hστ_eq x]
    have hhom : ∃ φ : F →+* F, ∀ x : F, φ x = σ₀ x := by
      rcases DivisionRing.exists_ringHom_or_op_of_map_inv hσ1 hσinv with ⟨φ, hφ⟩ | ⟨ψ, hψ⟩
      · exact ⟨φ, hφ⟩
      · refine ⟨
          { toFun := fun x ↦ (ψ x).unop
            map_one' := by simp
            map_mul' := fun x y ↦ by rw [map_mul, MulOpposite.unop_mul, mul_comm]
            map_zero' := by simp
            map_add' := fun x y ↦ by simp }, hψ⟩
    obtain ⟨φ, hφ⟩ := hhom
    let φAlgHom : F →ₐ[ZMod 2] F :=
      { φ with
        commutes' := fun c ↦ by
          have hc : c = 0 ∨ c = 1 := by
            rcases c with ⟨_ | _ | n, hn2⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · simp at hn2
          rcases hc with rfl | rfl
          · rw [map_zero]
            exact φ.map_zero'
          · rw [map_one]
            exact φ.map_one' }
    let φEquiv : F ≃ₐ[ZMod 2] F :=
      AlgEquiv.ofBijective φAlgHom (Finite.injective_iff_bijective.mp φ.injective)
    obtain ⟨r, hr, hφ_eq⟩ := exists_pow_frobEquiv_of_algEquiv φEquiv
    refine ⟨a, r, hr, ?_, ?_⟩
    · ext x
      have hφx : σ₀ x = x ^ (2 ^ r) := by
        rw [← hφ x]
        change φEquiv.toLinearEquiv x = x ^ (2 ^ r)
        rw [hφ_eq, frobEquiv_pow_apply]
      have hσx : ((a⁻¹ : Fˣ) : F) * T x = x ^ (2 ^ r) := hφx
      rw [semilinearCand_apply]
      calc
        T x = ((a : F) * ((a⁻¹ : Fˣ) : F)) * T x := by rw [Units.mul_inv, one_mul]
        _ = (a : F) * (((a⁻¹ : Fˣ) : F) * T x) := mul_assoc _ _ _
        _ = (a : F) * x ^ (2 ^ r) := by rw [hσx]
    · ext x
      have hφx : τ₀ x = x ^ (2 ^ r) := by
        rw [← hστ_eq x, ← hφ x]
        change φEquiv.toLinearEquiv x = x ^ (2 ^ r)
        rw [hφ_eq, frobEquiv_pow_apply]
      have hτx : (a : F) * U x = x ^ (2 ^ r) := hφx
      rw [semilinearConjCand_apply]
      calc
        U x = (((a⁻¹ : Fˣ) : F) * (a : F)) * U x := by rw [Units.inv_mul, one_mul]
        _ = ((a⁻¹ : Fˣ) : F) * ((a : F) * U x) := mul_assoc _ _ _
        _ = ((a⁻¹ : Fˣ) : F) * x ^ (2 ^ r) := by rw [hτx]
  · rintro ⟨a, r, _, rfl, rfl⟩ x
    simp only [fieldInv_apply, semilinearCand_apply, semilinearConjCand_apply, mul_inv,
      Units.val_inv_eq_inv_val, inv_pow]

/-- Semilinear characterization of the linear stabilizer of transformed inversion
(`arXiv:2609.13644v1`, `\label{thm:stabilizer-reduction}`): for `n = \dim_{\mathbb{F}_2} F \ge 4`,
`T \in \mathrm{Stab}(F_{A,c})` if and only if `T = M_a \sigma^r` for some `a \in F^\times` and
`0 \le r < n` satisfying `A^{-1} M_a \sigma^r A = M_{a^{-1}} \sigma^r` and
`(M_a \sigma^r)(c) = c`. -/
theorem mem_linearStabilizer_transformedInv_iff_semilinear {F : Type*} [Field F] [Finite F]
    [CharP F 2] [Algebra (ZMod 2) F] (hn : 4 ≤ Module.finrank (ZMod 2) F)
    (A : F ≃ₗ[ZMod 2] F) (c : F) (T : F ≃ₗ[ZMod 2] F) :
    T ∈ linearStabilizer (transformedInv A c) ↔
      ∃ (a : Fˣ) (r : ℕ), r < Module.finrank (ZMod 2) F ∧
        T = semilinearCand a r ∧
        A⁻¹ * semilinearCand a r * A = semilinearConjCand a r ∧
        semilinearCand a r c = c := by
  rw [mem_linearStabilizer_transformedInv_iff, yuan_inverse_equiv hn T (A⁻¹ * T * A)]
  constructor
  · rintro ⟨hc, a, r, hr, rfl, hconj⟩
    exact ⟨a, r, hr, rfl, hconj, hc⟩
  · rintro ⟨a, r, hr, rfl, hconj, hc⟩
    exact ⟨hc, a, r, hr, rfl, hconj⟩

/-- Linear stabilizer of pure inversion (`arXiv:2609.13644v1`, Section 2.2): for
`n = \dim_{\mathbb{F}_2} F \ge 4`, `\mathrm{Stab}(J_n) = \{\sigma^r : 0 \le r < n\}`. -/
theorem mem_linearStabilizer_fieldInv_iff {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (hn : 4 ≤ Module.finrank (ZMod 2) F) (T : F ≃ₗ[ZMod 2] F) :
    T ∈ linearStabilizer fieldInv ↔
      ∃ r : ℕ, r < Module.finrank (ZMod 2) F ∧ T = frobEquiv F ^ r := by
  rw [mem_linearStabilizer, forall_congr' fun _ ↦ eq_comm, yuan_inverse_equiv hn T T]
  constructor
  · rintro ⟨a, r, hr, hT1, hT2⟩
    have hcand : semilinearCand a r 1 = semilinearConjCand a r 1 :=
      congrFun (congrArg DFunLike.coe (hT1.symm.trans hT2)) 1
    simp only [semilinearCand_apply, semilinearConjCand_apply, one_pow, mul_one,
      Units.val_inv_eq_inv_val] at hcand
    have ha_sq : (a : F) ^ 2 = 1 := by
      calc
        (a : F) ^ 2 = (a : F) * (a : F) := sq (a : F)
        _ = (a : F) * (a : F)⁻¹ := by rw [← hcand]
        _ = 1 := mul_inv_cancel₀ (Units.ne_zero a)
    have ha_sub_sq : ((a : F) - 1) ^ 2 = 0 := by
      have hexp : ((a : F) - 1) ^ 2 = (a : F) ^ 2 - 2 * (a : F) + 1 := by ring
      have htwo : (2 : F) = 0 := CharTwo.two_eq_zero
      rw [hexp, htwo, zero_mul, sub_zero, ha_sq]
      exact CharTwo.add_self_eq_zero (1 : F)
    have ha1 : a = 1 := Units.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp ha_sub_sq))
    refine ⟨r, hr, ?_⟩
    ext x
    simp [hT1, ha1]
  · rintro ⟨r, hr, rfl⟩
    refine ⟨1, r, hr, ?_, ?_⟩
    · ext x
      simp
    · ext x
      simp

end Papers.arxiv_2609_13644
