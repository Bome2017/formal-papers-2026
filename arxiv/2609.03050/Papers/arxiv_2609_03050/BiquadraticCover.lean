module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Zhuang, "An upper bound for an
   exceptional automorphism group", arXiv:2609.03050, https://arxiv.org/abs/2609.03050. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import TauCeti.FieldTheory.Galois.FixedField
public import Papers.arxiv_2609_03050.CurveDivisors

import Mathlib.FieldTheory.Cardinality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# The Biquadratic Cover $K / k(u)$

This module formalizes Section 2 (paragraphs 3–4, Proposition 2.2) of Zhuang's paper:
- The commuting involutions $\tau : (x, y) \mapsto (x, -y)$ and
  $\rho : (x, y) \mapsto (x^{-1}, y/x)$ fixing $u = y^2 / x$ (`tauAut`, `rhoAut`).
- **Proposition 2.2** (`biquadraticSubgroup`, `isKleinFour_biquadraticSubgroup`,
  `isGalois_adjoin_uElem`): the extension $K / k(u)$ is Galois with group
  $V = \langle \tau, \rho \rangle \simeq C_2 \times C_2$ and fixed field $k(u)$.

## Source correspondence

- Section 2, Proposition 2.2 (`an_upper_bound_for_an_exceptional_automorphism_group.tex:97-111`):
  `tauAut`, `rhoAut`, `biquadraticSubgroup`, `isKleinFour_biquadraticSubgroup`,
  `isGalois_adjoin_uElem`.
-/

public section

open Polynomial
open scoped IntermediateField

namespace Papers.arxiv_2609_03050

/-! ### The Reciprocal Automorphism on `RatFunc k` -/

section RatFuncRecip

/-- The reciprocal involution `x ↦ x⁻¹` on `RatFunc k`. -/
noncomputable def ratFuncRecip (k : Type*) [Field k] : RatFunc k ≃ₐ[k] RatFunc k :=
  RatFunc.mobiusAutOf (a := (0 : k)) (b := 1) (c := 1) (d := 0) (by simp)

@[simp]
theorem ratFuncRecip_apply_X (k : Type*) [Field k] :
    ratFuncRecip k RatFunc.X = (RatFunc.X : RatFunc k)⁻¹ := by
  rw [ratFuncRecip, RatFunc.mobiusAutOf_X, RatFunc.mobiusOf_def]
  simp

theorem ratFuncRecip_apply_curveRHS (k : Type*) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    ratFuncRecip k (curveRHS k n) = curveRHS k n / RatFunc.X ^ (2 * n) := by
  simp only [curveRHS_eq_algebraMap, map_mul, map_pow, map_add, map_one,
    RatFunc.algebraMap_X, ratFuncRecip_apply_X, inv_pow]
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have h2n : (RatFunc.X : RatFunc k) ^ (2 * n) =
      (RatFunc.X : RatFunc k) ^ (n - 1) * (RatFunc.X : RatFunc k) ^ (n + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h2n]
  field_simp [hX]
  conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_add, pow_one]
  ring

end RatFuncRecip

/-! ### The Involutions $\tau$ and $\rho$ and the Biquadratic Group $V$ -/

section Involutions

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
variable {n : ℕ} (hn_even : Even n) (hn6 : 6 ≤ n)
variable {y : K} (hgen : (RatFunc k)⟮y⟯ = ⊤)
variable (hy : y ^ (2 * n) = algebraMap (RatFunc k) K (curveRHS k n))

include hn_even hn6 hgen hy in
/-- **The sign involution $\tau : (x, y) \mapsto (x, -y)$** (Section 2). -/
noncomputable def tauAut : K ≃ₐ[k] K :=
  (exists_unique_algEquiv_of_ratFuncAut hn_even hn6 hgen hy AlgEquiv.refl (y' := -y) (by
    rw [Even.neg_pow (even_two_mul n) y, hy]; rfl)).choose

include hn_even hn6 hgen hy in
theorem tauAut_apply_ratFunc (r : RatFunc k) :
    tauAut hn_even hn6 hgen hy (algebraMap (RatFunc k) K r) = algebraMap (RatFunc k) K r :=
  (exists_unique_algEquiv_of_ratFuncAut hn_even hn6 hgen hy AlgEquiv.refl (y' := -y) (by
    rw [Even.neg_pow (even_two_mul n) y, hy]; rfl)).choose_spec.1.1 r

include hn_even hn6 hgen hy in
theorem tauAut_apply_x : tauAut hn_even hn6 hgen hy (xElem k K) = xElem k K := by
  rw [xElem_def]
  exact tauAut_apply_ratFunc hn_even hn6 hgen hy RatFunc.X

include hn_even hn6 hgen hy in
@[simp]
theorem tauAut_apply_y : tauAut hn_even hn6 hgen hy y = -y :=
  (exists_unique_algEquiv_of_ratFuncAut hn_even hn6 hgen hy AlgEquiv.refl (y' := -y) (by
    rw [Even.neg_pow (even_two_mul n) y, hy]; rfl)).choose_spec.1.2

include hn_even hn6 hgen hy in
theorem tauAut_apply_u : tauAut hn_even hn6 hgen hy (uElem k y) = uElem k y := by
  rw [uElem_def, map_div₀, map_pow, tauAut_apply_y, tauAut_apply_x, neg_sq]

include hn_even hn6 hgen hy in
/-- **The reciprocal involution $\rho : (x, y) \mapsto (x^{-1}, y / x)$** (Section 2). -/
noncomputable def rhoAut : K ≃ₐ[k] K :=
  (exists_unique_algEquiv_of_ratFuncAut hn_even hn6 hgen hy (ratFuncRecip k)
    (y' := y / xElem k K) (by
      rw [div_pow, hy, xElem_def, ← map_pow, ← map_div₀,
        ratFuncRecip_apply_curveRHS k (by omega)])).choose

include hn_even hn6 hgen hy in
theorem rhoAut_apply_ratFunc (r : RatFunc k) :
    rhoAut hn_even hn6 hgen hy (algebraMap (RatFunc k) K r) =
      algebraMap (RatFunc k) K (ratFuncRecip k r) :=
  (exists_unique_algEquiv_of_ratFuncAut hn_even hn6 hgen hy (ratFuncRecip k)
    (y' := y / xElem k K) (by
      rw [div_pow, hy, xElem_def, ← map_pow, ← map_div₀,
        ratFuncRecip_apply_curveRHS k (by omega)])).choose_spec.1.1 r

include hn_even hn6 hgen hy in
theorem rhoAut_apply_x : rhoAut hn_even hn6 hgen hy (xElem k K) = (xElem k K)⁻¹ := by
  rw [xElem_def, rhoAut_apply_ratFunc, ratFuncRecip_apply_X, map_inv₀]

include hn_even hn6 hgen hy in
@[simp]
theorem rhoAut_apply_y : rhoAut hn_even hn6 hgen hy y = y / xElem k K :=
  (exists_unique_algEquiv_of_ratFuncAut hn_even hn6 hgen hy (ratFuncRecip k)
    (y' := y / xElem k K) (by
      rw [div_pow, hy, xElem_def, ← map_pow, ← map_div₀,
        ratFuncRecip_apply_curveRHS k (by omega)])).choose_spec.1.2

include hn_even hn6 hgen hy in
theorem rhoAut_apply_u : rhoAut hn_even hn6 hgen hy (uElem k y) = uElem k y := by
  have hx0 : xElem k K ≠ 0 := xElem_ne_zero (k := k) (K := K)
  rw [uElem_def, map_div₀, map_pow, rhoAut_apply_y, rhoAut_apply_x]
  field_simp [hx0]

omit [IsScalarTower k (RatFunc k) K] hn_even hn6 hy in
include hgen in
/-- Helper: two `k`-automorphisms of `K` agreeing on `RatFunc k` and `y` are equal. -/
theorem algEquiv_eq_of_ratFunc_of_y {σ₁ σ₂ : K ≃ₐ[k] K}
    (hR : ∀ r : RatFunc k, σ₁ (algebraMap (RatFunc k) K r) = σ₂ (algebraMap (RatFunc k) K r))
    (hy_eq : σ₁ y = σ₂ y) : σ₁ = σ₂ := by
  let M : IntermediateField (RatFunc k) K :=
    { carrier := {w : K | σ₁ w = σ₂ w}
      mul_mem' := fun hu hv ↦ by
        simp only [Set.mem_ofPred_eq] at hu hv ⊢
        rw [map_mul, map_mul, hu, hv]
      one_mem' := by simp only [Set.mem_ofPred_eq, map_one]
      add_mem' := fun hu hv ↦ by
        simp only [Set.mem_ofPred_eq] at hu hv ⊢
        rw [map_add, map_add, hu, hv]
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]
      algebraMap_mem' := hR
      inv_mem' := fun _ hu ↦ by
        simp only [Set.mem_ofPred_eq] at hu ⊢
        rw [map_inv₀, map_inv₀, hu] }
  have hle : (RatFunc k)⟮y⟯ ≤ M := IntermediateField.adjoin_simple_le_iff.mpr hy_eq
  exact AlgEquiv.ext fun w ↦ hle (hgen ▸ IntermediateField.mem_top)

include hn_even hn6 hgen hy in
@[simp]
theorem tauAut_sq_eq_one : (tauAut hn_even hn6 hgen hy) ^ 2 = 1 := by
  apply algEquiv_eq_of_ratFunc_of_y hgen
  · intro r
    simp only [sq, AlgEquiv.mul_apply, AlgEquiv.one_apply, tauAut_apply_ratFunc]
  · simp [sq]

include hn_even hn6 hgen hy in
@[simp]
theorem rhoAut_sq_eq_one : (rhoAut hn_even hn6 hgen hy) ^ 2 = 1 := by
  have hx0 : xElem k K ≠ 0 := xElem_ne_zero (k := k) (K := K)
  have hrecip_sq : (ratFuncRecip k).trans (ratFuncRecip k) = AlgEquiv.refl := by
    apply RatFunc.algEquiv_ext
    simp
  apply algEquiv_eq_of_ratFunc_of_y hgen
  · intro r
    simp only [sq, AlgEquiv.mul_apply, AlgEquiv.one_apply, rhoAut_apply_ratFunc]
    exact congrArg (algebraMap (RatFunc k) K) (DFunLike.congr_fun hrecip_sq r)
  · simp only [sq, AlgEquiv.mul_apply, AlgEquiv.one_apply, rhoAut_apply_y, map_div₀,
      rhoAut_apply_x]
    field_simp [hx0]

include hn_even hn6 hgen hy in
theorem commute_tauAut_rhoAut :
    Commute (tauAut hn_even hn6 hgen hy) (rhoAut hn_even hn6 hgen hy) := by
  apply algEquiv_eq_of_ratFunc_of_y hgen
  · intro r
    simp only [AlgEquiv.mul_apply, tauAut_apply_ratFunc, rhoAut_apply_ratFunc]
  · simp [AlgEquiv.mul_apply, map_div₀, neg_div, tauAut_apply_ratFunc]

include hn_even hn6 hgen hy in
theorem tauAut_ne_one (h2 : (2 : k) ≠ 0) : tauAut hn_even hn6 hgen hy ≠ 1 := by
  intro h
  have hy_eq := DFunLike.congr_fun h y
  simp only [tauAut_apply_y, AlgEquiv.one_apply] at hy_eq
  have h2y : (2 : k) • y = 0 := by
    rw [two_smul]
    linear_combination -hy_eq
  have hy0 : y = 0 := (smul_eq_zero.mp h2y).resolve_left h2
  exact y_ne_zero (by omega) hy hy0

include hn_even hn6 hgen hy in
theorem rhoAut_ne_one : rhoAut hn_even hn6 hgen hy ≠ 1 := by
  intro h
  have hx_eq := DFunLike.congr_fun h (xElem k K)
  simp only [rhoAut_apply_x, AlgEquiv.one_apply] at hx_eq
  have hx0 : xElem k K ≠ 0 := xElem_ne_zero (k := k) (K := K)
  have hx2 : xElem k K ^ 2 = 1 := by
    calc
      xElem k K ^ 2 = xElem k K * xElem k K := sq _
      _ = xElem k K * (xElem k K)⁻¹ := by nth_rw 2 [← hx_eq]
      _ = 1 := mul_inv_cancel₀ hx0
  have halg : IsAlgebraic k (xElem k K) :=
    ⟨X ^ 2 - 1, (Polynomial.monic_X_pow_sub_C 1 two_ne_zero).ne_zero, by
      simp only [map_sub, aeval_X_pow, aeval_one, hx2, sub_self]⟩
  have htr : Transcendental k (xElem k K) := by
    rw [xElem_def, transcendental_algebraMap_iff (algebraMap (RatFunc k) K).injective]
    exact RatFunc.transcendental_X
  exact htr halg

include hn_even hn6 hgen hy in
theorem tauAut_ne_rhoAut : tauAut hn_even hn6 hgen hy ≠ rhoAut hn_even hn6 hgen hy := by
  intro h
  have hx_eq := DFunLike.congr_fun h (xElem k K)
  simp only [tauAut_apply_x, rhoAut_apply_x] at hx_eq
  have hx0 : xElem k K ≠ 0 := xElem_ne_zero (k := k) (K := K)
  have hx2 : xElem k K ^ 2 = 1 := by
    calc
      xElem k K ^ 2 = xElem k K * xElem k K := sq _
      _ = xElem k K * (xElem k K)⁻¹ := by nth_rw 2 [hx_eq]
      _ = 1 := mul_inv_cancel₀ hx0
  have halg : IsAlgebraic k (xElem k K) :=
    ⟨X ^ 2 - 1, (Polynomial.monic_X_pow_sub_C 1 two_ne_zero).ne_zero, by
      simp only [map_sub, aeval_X_pow, aeval_one, hx2, sub_self]⟩
  have htr : Transcendental k (xElem k K) := by
    rw [xElem_def, transcendental_algebraMap_iff (algebraMap (RatFunc k) K).injective]
    exact RatFunc.transcendental_X
  exact htr halg

include hn_even hn6 hgen hy in
theorem tauAut_mul_rhoAut_ne_one :
    tauAut hn_even hn6 hgen hy * rhoAut hn_even hn6 hgen hy ≠ 1 := by
  intro h
  have htr : tauAut hn_even hn6 hgen hy = rhoAut hn_even hn6 hgen hy := by
    calc
      tauAut hn_even hn6 hgen hy
          = (tauAut hn_even hn6 hgen hy * rhoAut hn_even hn6 hgen hy) *
              rhoAut hn_even hn6 hgen hy := by
            rw [mul_assoc, ← sq, rhoAut_sq_eq_one, mul_one]
      _ = 1 * rhoAut hn_even hn6 hgen hy := by rw [h]
      _ = rhoAut hn_even hn6 hgen hy := one_mul _
  exact tauAut_ne_rhoAut hn_even hn6 hgen hy htr

include hn_even hn6 hgen hy in
/-- **The biquadratic group $V = \langle \tau, \rho \rangle \le \mathrm{Aut}_k(K)$**
(Section 2). -/
noncomputable def biquadraticSubgroup : Subgroup (K ≃ₐ[k] K) :=
  Subgroup.closure {tauAut hn_even hn6 hgen hy, rhoAut hn_even hn6 hgen hy}

include hn_even hn6 hgen hy in
theorem tauAut_mem_biquadraticSubgroup :
    tauAut hn_even hn6 hgen hy ∈ biquadraticSubgroup hn_even hn6 hgen hy :=
  Subgroup.subset_closure (by simp)

include hn_even hn6 hgen hy in
theorem rhoAut_mem_biquadraticSubgroup :
    rhoAut hn_even hn6 hgen hy ∈ biquadraticSubgroup hn_even hn6 hgen hy :=
  Subgroup.subset_closure (by simp)

include hn_even hn6 hgen hy in
theorem biquadraticSubgroup_carrier_eq :
    (biquadraticSubgroup hn_even hn6 hgen hy : Set (K ≃ₐ[k] K)) =
      {1, tauAut hn_even hn6 hgen hy, rhoAut hn_even hn6 hgen hy,
        tauAut hn_even hn6 hgen hy * rhoAut hn_even hn6 hgen hy} := by
  let τ := tauAut hn_even hn6 hgen hy
  let ρ := rhoAut hn_even hn6 hgen hy
  have hτ2 : τ * τ = 1 := by rw [← sq, tauAut_sq_eq_one]
  have hρ2 : ρ * ρ = 1 := by rw [← sq, rhoAut_sq_eq_one]
  have hcomm : τ * ρ = ρ * τ := commute_tauAut_rhoAut hn_even hn6 hgen hy
  have hτρ2 : (τ * ρ) * (τ * ρ) = 1 := by
    calc (τ * ρ) * (τ * ρ) = τ * ((ρ * τ) * ρ) := by simp [mul_assoc]
      _ = τ * ((τ * ρ) * ρ) := by rw [← hcomm]
      _ = (τ * τ) * (ρ * ρ) := by simp [mul_assoc]
      _ = 1 := by rw [hτ2, hρ2, mul_one]
  let H : Subgroup (K ≃ₐ[k] K) :=
    { carrier := {1, τ, ρ, τ * ρ}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        · left; exact one_mul 1
        · right; left; exact one_mul τ
        · right; right; left; exact one_mul ρ
        · right; right; right; exact one_mul (τ * ρ)
        · right; left; exact mul_one τ
        · left; exact hτ2
        · right; right; right; rfl
        · right; right; left
          rw [← mul_assoc, hτ2, one_mul]
        · right; right; left; exact mul_one ρ
        · right; right; right; exact hcomm.symm
        · left; exact hρ2
        · right; left
          calc ρ * (τ * ρ) = (ρ * τ) * ρ := (mul_assoc _ _ _).symm
            _ = (τ * ρ) * ρ := by rw [hcomm]
            _ = τ * (ρ * ρ) := mul_assoc _ _ _
            _ = τ := by rw [hρ2, mul_one]
        · right; right; right; exact mul_one (τ * ρ)
        · right; right; left
          calc (τ * ρ) * τ = τ * (ρ * τ) := mul_assoc _ _ _
            _ = τ * (τ * ρ) := by rw [← hcomm]
            _ = (τ * τ) * ρ := (mul_assoc _ _ _).symm
            _ = ρ := by rw [hτ2, one_mul]
        · right; left
          rw [mul_assoc, hρ2, mul_one]
        · left; exact hτρ2
      one_mem' := by simp
      inv_mem' := by
        intro a ha
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
        rcases ha with rfl | rfl | rfl | rfl
        · left; exact inv_one
        · right; left; exact inv_eq_of_mul_eq_one_right hτ2
        · right; right; left; exact inv_eq_of_mul_eq_one_right hρ2
        · right; right; right; exact inv_eq_of_mul_eq_one_right hτρ2 }
  have hle : biquadraticSubgroup hn_even hn6 hgen hy ≤ H := by
    rw [biquadraticSubgroup, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simp only [SetLike.mem_coe, H, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hx with rfl | rfl
    · right; left; rfl
    · right; right; left; rfl
  have hge : H ≤ biquadraticSubgroup hn_even hn6 hgen hy := by
    intro x hx
    simp only [H, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact tauAut_mem_biquadraticSubgroup hn_even hn6 hgen hy
    · exact rhoAut_mem_biquadraticSubgroup hn_even hn6 hgen hy
    · exact mul_mem (tauAut_mem_biquadraticSubgroup hn_even hn6 hgen hy)
        (rhoAut_mem_biquadraticSubgroup hn_even hn6 hgen hy)
  exact Set.Subset.antisymm hle hge

include hn_even hn6 hgen hy in
theorem finite_biquadraticSubgroup : Finite (biquadraticSubgroup hn_even hn6 hgen hy) := by
  have hfin : (biquadraticSubgroup hn_even hn6 hgen hy : Set (K ≃ₐ[k] K)).Finite := by
    rw [biquadraticSubgroup_carrier_eq]
    simp
  exact hfin.to_subtype

include hn_even hn6 hgen hy in
theorem natCard_biquadraticSubgroup (h2 : (2 : k) ≠ 0) :
    Nat.card (biquadraticSubgroup hn_even hn6 hgen hy) = 4 := by
  classical
  let τ := tauAut hn_even hn6 hgen hy
  let ρ := rhoAut hn_even hn6 hgen hy
  have h1τ : (1 : K ≃ₐ[k] K) ≠ τ := (tauAut_ne_one hn_even hn6 hgen hy h2).symm
  have h1ρ : (1 : K ≃ₐ[k] K) ≠ ρ := (rhoAut_ne_one hn_even hn6 hgen hy).symm
  have h1τρ : (1 : K ≃ₐ[k] K) ≠ τ * ρ := (tauAut_mul_rhoAut_ne_one hn_even hn6 hgen hy).symm
  have hτρ : τ ≠ ρ := tauAut_ne_rhoAut hn_even hn6 hgen hy
  have hτ_τρ : τ ≠ τ * ρ := fun h ↦
    rhoAut_ne_one hn_even hn6 hgen hy (mul_left_cancel (h.symm.trans (mul_one τ).symm))
  have hρ_τρ : ρ ≠ τ * ρ := fun h ↦
    tauAut_ne_one hn_even hn6 hgen hy h2 (mul_right_cancel (h.symm.trans (one_mul ρ).symm))
  change Nat.card (biquadraticSubgroup hn_even hn6 hgen hy : Set (K ≃ₐ[k] K)) = 4
  rw [Nat.card_coe_set_eq, biquadraticSubgroup_carrier_eq,
    Set.ncard_insert_of_notMem (by simp [τ, ρ, h1τ, h1ρ, h1τρ]) (by simp),
    Set.ncard_insert_of_notMem (by simp [τ, ρ, hτρ, hτ_τρ]) (by simp),
    Set.ncard_insert_of_notMem (by simp [τ, ρ, hρ_τρ]) (by simp),
    Set.ncard_singleton]

include hn_even hn6 hgen hy in
/-- **Klein four-group structure $V \simeq C_2 \times C_2$ (Proposition 2.2)**. -/
theorem isKleinFour_biquadraticSubgroup (h2 : (2 : k) ≠ 0) :
    have : Finite (biquadraticSubgroup hn_even hn6 hgen hy) :=
      finite_biquadraticSubgroup hn_even hn6 hgen hy
    IsKleinFour (biquadraticSubgroup hn_even hn6 hgen hy) := by
  have : Finite (biquadraticSubgroup hn_even hn6 hgen hy) :=
    finite_biquadraticSubgroup hn_even hn6 hgen hy
  refine ⟨natCard_biquadraticSubgroup hn_even hn6 hgen hy h2, ?_⟩
  have hexp_dvd : Monoid.exponent (biquadraticSubgroup hn_even hn6 hgen hy) ∣ 2 := by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    rintro ⟨x, hx⟩
    rw [← SetLike.mem_coe, biquadraticSubgroup_carrier_eq] at hx
    ext1
    simp only [Subgroup.coe_pow, OneMemClass.coe_one, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · simp
    · exact tauAut_sq_eq_one hn_even hn6 hgen hy
    · exact rhoAut_sq_eq_one hn_even hn6 hgen hy
    · calc (tauAut hn_even hn6 hgen hy * rhoAut hn_even hn6 hgen hy) ^ 2
          = tauAut hn_even hn6 hgen hy ^ 2 * rhoAut hn_even hn6 hgen hy ^ 2 :=
            (commute_tauAut_rhoAut hn_even hn6 hgen hy).mul_pow 2
        _ = 1 := by rw [tauAut_sq_eq_one, rhoAut_sq_eq_one, mul_one]
  rcases (Nat.dvd_prime Nat.prime_two).mp hexp_dvd with h1 | h2'
  · exfalso
    have hτ_sq : (⟨tauAut hn_even hn6 hgen hy,
        tauAut_mem_biquadraticSubgroup hn_even hn6 hgen hy⟩ :
        biquadraticSubgroup hn_even hn6 hgen hy) ^ 1 = 1 := by
      rw [← h1]
      exact Monoid.pow_exponent_eq_one _
    have hτ1 : tauAut hn_even hn6 hgen hy = 1 := by
      simpa using congrArg Subtype.val hτ_sq
    exact tauAut_ne_one hn_even hn6 hgen hy h2 hτ1
  · exact h2'

end Involutions

/-! ### Proposition 2.2: $K / k(u)$ is Galois with Group $V$ -/

section GaloisCover

variable {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
variable [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
variable {n : ℕ} (hn_even : Even n) (hn6 : 6 ≤ n)
variable {y : K} (hgen : (RatFunc k)⟮y⟯ = ⊤)
variable (hy : y ^ (2 * n) = algebraMap (RatFunc k) K (curveRHS k n))

omit [IsAlgClosed k] [FiniteDimensional (RatFunc k) K] in
include hn_even hn6 hgen hy in
theorem biquadraticSubgroup_le_fixingSubgroup :
    biquadraticSubgroup hn_even hn6 hgen hy ≤
      IntermediateField.fixingSubgroup (k⟮uElem k y⟯ : IntermediateField k K) := by
  rw [biquadraticSubgroup, Subgroup.closure_le]
  intro σ hσ
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro w hw
  let M : IntermediateField k K :=
    { carrier := {z : K | σ z = z}
      mul_mem' := fun hu hv ↦ by
        simp only [Set.mem_ofPred_eq] at hu hv ⊢
        rw [map_mul, hu, hv]
      one_mem' := by simp only [Set.mem_ofPred_eq, map_one]
      add_mem' := fun hu hv ↦ by
        simp only [Set.mem_ofPred_eq] at hu hv ⊢
        rw [map_add, hu, hv]
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]
      algebraMap_mem' := fun c ↦ σ.commutes c
      inv_mem' := fun _ hu ↦ by
        simp only [Set.mem_ofPred_eq] at hu ⊢
        rw [map_inv₀, hu] }
  have hle : (k⟮uElem k y⟯ : IntermediateField k K) ≤ M := by
    refine IntermediateField.adjoin_simple_le_iff.mpr ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl
    · exact tauAut_apply_u hn_even hn6 hgen hy
    · exact rhoAut_apply_u hn_even hn6 hgen hy
  exact hle hw

include hn_even hn6 hgen hy in
/-- **Proposition 2.2 (Galois group and fixed field)**: `K / k(u)` is finite Galois,
`V = fixingSubgroup k(u)`, and `fixedField V = k(u)`. -/
theorem isGalois_adjoin_uElem (hchar : ((2 * n : ℕ) : k) ≠ 0) :
    IsGalois k⟮uElem k y⟯ K ∧
      biquadraticSubgroup hn_even hn6 hgen hy =
        IntermediateField.fixingSubgroup (k⟮uElem k y⟯ : IntermediateField k K) ∧
      IntermediateField.fixedField (biquadraticSubgroup hn_even hn6 hgen hy) = k⟮uElem k y⟯ := by
  have h2 : (2 : k) ≠ 0 := fun h0 ↦ hchar (by push_cast; rw [h0]; simp)
  have : Finite (biquadraticSubgroup hn_even hn6 hgen hy) :=
    finite_biquadraticSubgroup hn_even hn6 hgen hy
  let V := biquadraticSubgroup hn_even hn6 hgen hy
  let E := IntermediateField.fixedField V
  have hcardV : Nat.card V = 4 := natCard_biquadraticSubgroup hn_even hn6 hgen hy h2
  have hdim_EK : Module.finrank E K = 4 := by
    rw [← IsGaloisGroup.card_eq_finrank V E K, hcardV]
  have hdim_uK : Module.finrank k⟮uElem k y⟯ K = 4 :=
    finrank_adjoin_uElem hn_even hn6 hgen hy hchar
  have hle_uE : (k⟮uElem k y⟯ : IntermediateField k K) ≤ E := by
    intro w hw
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp
      (biquadraticSubgroup_le_fixingSubgroup hn_even hn6 hgen hy hσ) w hw
  have hfd_uK : FiniteDimensional k⟮uElem k y⟯ K :=
    FiniteDimensional.of_finrank_pos (by omega)
  have heq_uE : (k⟮uElem k y⟯ : IntermediateField k K) = E := by
    apply IntermediateField.eq_of_le_of_finrank_eq' hle_uE
    rw [hdim_uK, hdim_EK]
  have hgal_EK : IsGalois E K := IntermediateField.isGalois_fixedField V
  have hgal_uK : IsGalois k⟮uElem k y⟯ K := by
    rw [heq_uE]
    exact hgal_EK
  have hle_V : V ≤ IntermediateField.fixingSubgroup (k⟮uElem k y⟯ : IntermediateField k K) :=
    biquadraticSubgroup_le_fixingSubgroup hn_even hn6 hgen hy
  have hcard_fix :
      Nat.card (IntermediateField.fixingSubgroup (k⟮uElem k y⟯ : IntermediateField k K)) = 4 := by
    rw [Nat.card_congr
      (IntermediateField.fixingSubgroupEquiv (k⟮uElem k y⟯ : IntermediateField k K)).toEquiv,
      IsGalois.card_aut_eq_finrank k⟮uElem k y⟯ K, hdim_uK]
  have hfin_fix :
      Finite (IntermediateField.fixingSubgroup (k⟮uElem k y⟯ : IntermediateField k K)) :=
    Finite.of_equiv _
      (IntermediateField.fixingSubgroupEquiv
        (k⟮uElem k y⟯ : IntermediateField k K)).toEquiv.symm
  have hfix : V = IntermediateField.fixingSubgroup (k⟮uElem k y⟯ : IntermediateField k K) := by
    apply SetLike.ext'
    exact Set.eq_of_subset_of_ncard_le hle_V (by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      change Nat.card (IntermediateField.fixingSubgroup
        (k⟮uElem k y⟯ : IntermediateField k K)) ≤ Nat.card V
      rw [hcard_fix, hcardV]) (Set.toFinite _)
  exact ⟨hgal_uK, hfix, heq_uE.symm⟩

end GaloisCover

end Papers.arxiv_2609_03050
