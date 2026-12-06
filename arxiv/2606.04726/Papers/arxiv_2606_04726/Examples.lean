module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Lyubimtsev, Askar Tuganbaev, "On
   Centrally Essential Subrings of Formal Triangular Matrix Rings", arXiv:2606.04726,
   https://arxiv.org/abs/2606.04726. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Congruence.Defs
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Papers.arxiv_2606_04726.Basic
public import Papers.arxiv_2606_04726.TriangularMatrix
public import Papers.arxiv_2606_04726.Corollaries

/-!
# Remarks and Examples (Section 4 of `arXiv:2606.04726`)

This module formalizes Remarks 4.1, 4.2, and 4.4 and Examples 4.3, 4.7, and 4.8 from Section 4 of
Lyubimtsev and Tuganbaev (`arXiv:2606.04726`); Example 4.5 and Remark 4.6 appear in
`Papers.arxiv_2606_04726.FreeAlgebraExample`.

## Main declarations

- `Papers.arxiv_2606_04726.isCentrallyEssential_of_central_ideal_nonZeroDivisor`: Remark 4.1.
- `Papers.arxiv_2606_04726.commRing_of_isSemiprimeRing_of_isCentrallyEssential`,
  `Papers.arxiv_2606_04726.commRing_iff_exists_central_ideal_nonZeroDivisor`,
  `Papers.arxiv_2606_04726.commRing_iff_exists_ne_bot_central_ideal_of_isDomain`:
  Remark 4.2 (including a direct proof of Proposition 2.8 of Markov–Tuganbaev 2019).
- `Papers.arxiv_2606_04726.example43Subring`,
  `Papers.arxiv_2606_04726.not_commRing_example43Subring`,
  `Papers.arxiv_2606_04726.isCentrallyEssential_example43Subring`:
  Example 4.3 (`K(ℤ, ℤ₄, 2ℤ)` is non-commutative and centrally essential).
- `Papers.arxiv_2606_04726.isCentrallyEssential_cifc_triangular`:
  Remark 4.4 (`K(R, R/I, I)` is centrally essential whenever `I` is a central ideal and `R/I`
  is commutative, for any nontrivial ring `R`).
- `Papers.arxiv_2606_04726.example47Subring`,
  `Papers.arxiv_2606_04726.not_isCentrallyEssential_example47Subring`:
  Example 4.7 (`K(ℤ, ℤ, 2ℤ)` is not centrally essential even though `ℤ` is centrally essential).
- `Papers.arxiv_2606_04726.idealToTwoSided`,
  `Papers.arxiv_2606_04726.isCentrallyEssential_uniserial_artinian_local`,
  `Papers.arxiv_2606_04726.isCentrallyEssential_of_isArtinianRing_uniserial`,
  `Papers.arxiv_2606_04726.example48ZModSubring`,
  `Papers.arxiv_2606_04726.isCentrallyEssential_example48ZModSubring`,
  `Papers.arxiv_2606_04726.not_commRing_example48ZModSubring`,
  `Papers.arxiv_2606_04726.card_example48ZModSubring_two_three`:
  Example 4.8 (general nilpotent-socle and Artinian uniserial local rings `(R, J)` and finite
  specialization `K(ℤ_{p^k}, pℤ_{p^k}, pℤ_{p^k})`, non-commutative for `k > 2` with `128`
  elements at `p = 2, k = 3`).
-/

public section

namespace Papers.arxiv_2606_04726

/-! ### 1. Remarks 4.1 and 4.2 -/

section Remarks41_42

/-- Remark 4.1: Let `R` be a nontrivial ring and let `I` be a central two-sided ideal of `R`
containing at least one non-zero-divisor of `R`. Then `R` is a centrally essential ring. -/
theorem isCentrallyEssential_of_central_ideal_nonZeroDivisor {R : Type*} [Ring R] [Nontrivial R]
    (I : TwoSidedIdeal R) (hI_cent : ∀ x ∈ I, x ∈ Subring.center R)
    (hI_reg : ∃ z ∈ I, z ∈ nonZeroDivisors R) :
    IsCentrallyEssential R := by
  rw [isCentrallyEssential_iff_of_nontrivial]
  obtain ⟨z, hzI, hz_reg⟩ := hI_reg
  intro r hr
  have hrz_ne : r * z ≠ 0 := fun h0 ↦ hr (hz_reg.2 r h0)
  have hrz_cent : r * z ∈ Subring.center R := hI_cent (r * z) (I.mul_mem_left r z hzI)
  exact ⟨z, hI_cent z hzI, r * z, hrz_cent, nonZeroDivisors.ne_zero hz_reg, hrz_ne, rfl⟩

private lemma center_sq_eq_zero_imp_eq_zero {R : Type*} [Ring R] (hsp : IsSemiprimeRing R)
    {u : R} (hu : u ∈ Subring.center R) (hu2 : u * u = 0) : u = 0 := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero] at hsp
  apply hsp u
  intro r
  calc
    u * r * u = u * (r * u) := mul_assoc u r u
    _ = u * (u * r) := by rw [Subring.mem_center_iff.mp hu r]
    _ = (u * u) * r := (mul_assoc u u r).symm
    _ = 0 := by rw [hu2, zero_mul]

/-- Proposition 2.8 of Markov–Tuganbaev (2019), cited in Remark 4.2: every semiprime centrally
essential ring is commutative. -/
theorem commRing_of_isSemiprimeRing_of_isCentrallyEssential {R : Type*} [Ring R]
    (hsp : IsSemiprimeRing R) (hce : IsCentrallyEssential R) :
    ∀ a b : R, a * b = b * a := by
  intro a b
  by_contra hne
  have hd : a * b - b * a ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨z₁, hz₁, _, huz₁, hu0⟩ := hce.exists_center_mul_mem_center hd
  set u := (a * b - b * a) * z₁
  have hau : a * u ≠ 0 := by
    intro hau0
    apply hu0
    apply center_sq_eq_zero_imp_eq_zero hsp huz₁
    have hcomm_u : z₁ * u = u * z₁ := (Subring.mem_center_iff.mp hz₁ u).symm
    calc
      u * u = ((a * b - b * a) * z₁) * u := rfl
      _ = (a * b - b * a) * (z₁ * u) := mul_assoc _ _ _
      _ = (a * b - b * a) * (u * z₁) := by rw [hcomm_u]
      _ = ((a * b - b * a) * u) * z₁ := (mul_assoc _ _ _).symm
      _ = ((a * u) * b - b * (a * u)) * z₁ := by
        congr 1
        rw [sub_mul, mul_assoc a b u, Subring.mem_center_iff.mp huz₁ b, ← mul_assoc a u b,
          mul_assoc b a u]
      _ = 0 := by rw [hau0, zero_mul, mul_zero, sub_self, zero_mul]
  obtain ⟨w, hw, _, haw_cent, haw0⟩ := hce.exists_center_mul_mem_center hau
  set z := u * w
  have hz : z ∈ Subring.center R := Subring.mul_mem _ huz₁ hw
  have haz : a * z ∈ Subring.center R := by
    have : a * z = (a * u) * w := (mul_assoc a u w).symm
    rw [this]
    exact haw_cent
  have hdz : (a * b - b * a) * z = 0 := by
    calc
      (a * b - b * a) * z = a * (b * z) - b * (a * z) := by
        rw [sub_mul, mul_assoc a b z, mul_assoc b a z]
      _ = a * (z * b) - (a * z) * b := by
        rw [Subring.mem_center_iff.mp hz b, Subring.mem_center_iff.mp haz b]
      _ = 0 := by rw [← mul_assoc a z b, sub_self]
  have hzw2 : (u * w) * (u * w) = 0 := by
    calc
      (u * w) * (u * w) = ((a * b - b * a) * z₁ * w) * (u * w) := rfl
      _ = ((a * b - b * a) * (z₁ * w)) * (u * w) := by rw [mul_assoc (a * b - b * a) z₁ w]
      _ = (a * b - b * a) * ((z₁ * w) * (u * w)) := mul_assoc _ _ _
      _ = (a * b - b * a) * ((u * w) * (z₁ * w)) := by
        rw [Subring.mem_center_iff.mp hz (z₁ * w)]
      _ = ((a * b - b * a) * z) * (z₁ * w) := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hdz, zero_mul]
  have huw0 : u * w = 0 := center_sq_eq_zero_imp_eq_zero hsp hz hzw2
  exact haw0 (by rw [mul_assoc a u w, huw0, mul_zero])

/-- Remark 4.2: A nontrivial semiprime ring `R` is commutative if and only if it contains a
central two-sided ideal meeting the set of non-zero-divisors of `R`. -/
theorem commRing_iff_exists_central_ideal_nonZeroDivisor {R : Type*} [Ring R] [Nontrivial R]
    (hsp : IsSemiprimeRing R) :
    (∀ a b : R, a * b = b * a) ↔
      ∃ I : TwoSidedIdeal R, (∀ x ∈ I, x ∈ Subring.center R) ∧
        ∃ z ∈ I, z ∈ nonZeroDivisors R := by
  constructor
  · intro hcomm
    refine ⟨⊤, fun x _ ↦ Subring.mem_center_iff.mpr fun r ↦ hcomm r x,
      (1 : R), TwoSidedIdeal.mem_top R, Submonoid.one_mem _⟩
  · rintro ⟨I, hI_cent, hI_reg⟩
    exact commRing_of_isSemiprimeRing_of_isCentrallyEssential hsp
      (isCentrallyEssential_of_central_ideal_nonZeroDivisor I hI_cent hI_reg)

/-- Remark 4.2 (domain specialization): A domain `R` is commutative if and only if it contains a
nonzero central two-sided ideal. -/
theorem commRing_iff_exists_ne_bot_central_ideal_of_isDomain {R : Type*} [Ring R] [IsDomain R] :
    (∀ a b : R, a * b = b * a) ↔
      ∃ I : TwoSidedIdeal R, I ≠ ⊥ ∧ ∀ x ∈ I, x ∈ Subring.center R := by
  rw [commRing_iff_exists_central_ideal_nonZeroDivisor
    (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mpr fun x h ↦ by
      by_contra hx0
      have hx1 : x * 1 * x = 0 := h 1
      rw [mul_one] at hx1
      rcases mul_eq_zero.mp hx1 with h0 | h0 <;> exact hx0 h0)]
  constructor
  · rintro ⟨I, hI_cent, z, hzI, hz_reg⟩
    refine ⟨I, fun hbot ↦ nonZeroDivisors.ne_zero hz_reg ?_, hI_cent⟩
    rwa [hbot, TwoSidedIdeal.mem_bot] at hzI
  · rintro ⟨I, hI_ne, hI_cent⟩
    have hex : ∃ z : R, z ∈ I ∧ z ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hI_ne
      ext x
      simp only [TwoSidedIdeal.mem_bot]
      exact ⟨hall x, fun h0 ↦ h0 ▸ I.zero_mem⟩
    obtain ⟨z, hzI, hz0⟩ := hex
    exact ⟨I, hI_cent, z, hzI, mem_nonZeroDivisors_of_ne_zero hz0⟩

end Remarks41_42

/-- View an ideal `J` of a commutative ring `R` as a `TwoSidedIdeal R`. -/
@[expose, nolint defsWithUnderscore]
def idealToTwoSided {R : Type*} [CommRing R] (J : Ideal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' J J.zero_mem (fun ha hb ↦ J.add_mem ha hb) (fun ha ↦ J.neg_mem ha)
    (fun {_ _} hb ↦ J.mul_mem_left _ hb) (fun {_ _} ha ↦ J.mul_mem_right _ ha)

@[simp]
theorem mem_idealToTwoSided_iff {R : Type*} [CommRing R] (J : Ideal R) (x : R) :
    x ∈ idealToTwoSided J ↔ x ∈ J :=
  TwoSidedIdeal.mem_mk' (carrier := (J : Set R)) _ _ _ _ _ x

/-! ### 2. Example 4.3: `K(ℤ, ℤ₄, 2ℤ)` -/

section Example43

/-- Canonical `ℤᵐᵒᵖ`-module structure on any `ℤ`-module `M`. -/
@[expose, instance_reducible, scoped instance, nolint defsWithUnderscore]
def intOppositeModule (M : Type*) [AddCommGroup M] : Module ℤᵐᵒᵖ M where
  smul r m := MulOpposite.unop r • m
  one_smul m := one_zsmul m
  mul_smul r s m := by
    change (MulOpposite.unop s * MulOpposite.unop r) • m =
      MulOpposite.unop r • (MulOpposite.unop s • m)
    rw [mul_comm, mul_zsmul]
  smul_zero r := by
    change MulOpposite.unop r • (0 : M) = 0
    exact zsmul_zero (MulOpposite.unop r)
  smul_add r m n := by
    change MulOpposite.unop r • (m + n) = MulOpposite.unop r • m + MulOpposite.unop r • n
    exact zsmul_add m n (MulOpposite.unop r)
  add_smul r s m := by
    change (MulOpposite.unop r + MulOpposite.unop s) • m =
      MulOpposite.unop r • m + MulOpposite.unop s • m
    exact add_zsmul m (MulOpposite.unop r) (MulOpposite.unop s)
  zero_smul m := by
    change (0 : ℤ) • m = 0
    exact zero_zsmul m

/-- Scoped `SMulCommClass ℤ ℤᵐᵒᵖ M` instance for any `ℤ`-module `M`. -/
@[scoped instance]
theorem intOppositeSMulCommClass (M : Type*) [AddCommGroup M] :
    SMulCommClass ℤ ℤᵐᵒᵖ M :=
  ⟨fun a b m ↦ by
    change a • (MulOpposite.unop b • m) = MulOpposite.unop b • (a • m)
    rw [← mul_zsmul, ← mul_zsmul, mul_comm]⟩

/-- The subring `K = K(ℤ, ℤ₄, 2ℤ)` of `T(ℤ, ℤ₄)` from Example 4.3. -/
@[nolint defsWithUnderscore]
def example43Subring : Subring (UpperTriangular2 ℤ (ZMod 4)) :=
  triangularIdealSubring ℤ (ZMod 4) (TwoSidedIdeal.span {(2 : ℤ)})

/-- Example 4.3: The ring `K(ℤ, ℤ₄, 2ℤ)` is non-commutative. -/
theorem not_commRing_example43Subring :
    ¬ ∀ x y : example43Subring, x * y = y * x := by
  intro hcomm
  let I : TwoSidedIdeal ℤ := TwoSidedIdeal.span {(2 : ℤ)}
  have h2I : (2 : ℤ) ∈ I := TwoSidedIdeal.subset_span (Set.mem_singleton (2 : ℤ))
  let x : example43Subring := ⟨⟨2, 0, 0⟩, by change (2 : ℤ) - 0 ∈ I; rw [sub_zero]; exact h2I⟩
  let y : example43Subring :=
    ⟨⟨0, 1, 0⟩, by change (0 : ℤ) - 0 ∈ I; rw [sub_self]; exact I.zero_mem⟩
  have hxy := congrArg (fun u : example43Subring ↦ u.1.snd) (hcomm x y)
  change (2 : ℤ) • (1 : ZMod 4) + (0 : ℤ) • (0 : ZMod 4) =
    (0 : ℤ) • (0 : ZMod 4) + (0 : ℤ) • (1 : ZMod 4) at hxy
  revert hxy
  decide

/-- Example 4.3: The ring `K(ℤ, ℤ₄, 2ℤ)` is centrally essential by Corollary 1.4. -/
theorem isCentrallyEssential_example43Subring :
    IsCentrallyEssential example43Subring := by
  have instCent : IsCentralScalar ℤ (ZMod 4) := ⟨fun _ _ ↦ rfl⟩
  have instNontriv : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  let I : TwoSidedIdeal ℤ := TwoSidedIdeal.span {(2 : ℤ)}
  have h2I : (2 : ℤ) ∈ I := TwoSidedIdeal.subset_span (Set.mem_singleton (2 : ℤ))
  have hIne : I ≠ ⊥ := by
    intro hbot
    rw [hbot, TwoSidedIdeal.mem_bot] at h2I
    norm_num at h2I
  refine (isCentrallyEssential_triangularIdealSubring_domain_iff_of_ne_bot (M := ZMod 4) hIne).mpr
    ⟨?_, ?_⟩
  · intro hbot
    have h4I : (4 : ℤ) ∈ I := by
      have : (4 : ℤ) = 2 * 2 := by norm_num
      rw [this]
      exact I.mul_mem_left 2 2 h2I
    have h4ann : (⟨4, h4I⟩ : idealCenterSubmodule I) ∈ annIdealMod (ZMod 4) I := by
      rw [mem_annIdealMod_iff]
      intro m
      change (4 : ℤ) • m = 0
      fin_cases m <;> decide
    rw [hbot, Submodule.mem_bot] at h4ann
    have : (4 : ℤ) = 0 := congrArg Subtype.val h4ann
    norm_num at this
  · rw [isEssential_iff_forall_ne_zero]
    intro m hm
    have h2mem : (2 : ZMod 4) ∈ annModIdeal (ZMod 4) I := by
      rw [mem_annModIdeal_iff]
      intro x hxI
      have hle : I ≤ idealToTwoSided (Ideal.span {(2 : ℤ)}) := TwoSidedIdeal.span_le.mpr (by
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        change (2 : ℤ) ∈ idealToTwoSided (Ideal.span {(2 : ℤ)})
        rw [mem_idealToTwoSided_iff]
        exact Ideal.subset_span (Set.mem_singleton (2 : ℤ)))
      obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp ((mem_idealToTwoSided_iff _ x).mp (hle hxI))
      subst hk
      change (2 * k : ℤ) • (2 : ZMod 4) = 0
      rw [mul_comm, mul_zsmul]
      have h20 : (2 : ℤ) • (2 : ZMod 4) = 0 := by decide
      rw [h20, zsmul_zero]
    fin_cases m
    · exact absurd rfl hm
    · refine ⟨⟨2, Subring.mem_center_iff.mpr fun _ ↦ mul_comm _ _⟩, ?_, by decide⟩
      change (2 : ℤ) • (1 : ZMod 4) ∈ annModIdeal (ZMod 4) I
      have : (2 : ℤ) • (1 : ZMod 4) = (2 : ZMod 4) := by decide
      rwa [this]
    · refine ⟨⟨1, Subring.mem_center_iff.mpr fun _ ↦ mul_comm _ _⟩, ?_, by decide⟩
      change (1 : ℤ) • (2 : ZMod 4) ∈ annModIdeal (ZMod 4) I
      rwa [one_zsmul]
    · refine ⟨⟨2, Subring.mem_center_iff.mpr fun _ ↦ mul_comm _ _⟩, ?_, by decide⟩
      change (2 : ℤ) • (3 : ZMod 4) ∈ annModIdeal (ZMod 4) I
      have : (2 : ℤ) • (3 : ZMod 4) = (2 : ZMod 4) := by decide
      rwa [this]

end Example43

/-! ### 3. Remark 4.4: Central Ideal with Commutative Factor Ring (`CIFC`) -/

section Remark44

/-- Canonical left `R`-module structure on `I.ringCon.Quotient` via `I.ringCon.mk'`. -/
@[expose, instance_reducible, scoped instance, nolint defsWithUnderscore]
def quotientLeftModule {R : Type*} [Ring R] (I : TwoSidedIdeal R) :
    Module R I.ringCon.Quotient where
  toSMul := I.ringCon.instSMulQuotient
  one_smul m := one_mul m
  mul_smul r s m := by
    change I.ringCon.mk' (r * s) * m = I.ringCon.mk' r * (I.ringCon.mk' s * m)
    rw [map_mul, mul_assoc]
  smul_zero r := mul_zero (I.ringCon.mk' r)
  smul_add r m n := by
    change I.ringCon.mk' r * (m + n) = I.ringCon.mk' r * m + I.ringCon.mk' r * n
    exact mul_add _ m n
  add_smul r s m := by
    change I.ringCon.mk' (r + s) * m = I.ringCon.mk' r * m + I.ringCon.mk' s * m
    rw [map_add, add_mul]
  zero_smul m := zero_mul m

/-- Canonical right `R`-module (`Rᵐᵒᵖ`-module) structure on `I.ringCon.Quotient`. -/
@[expose, instance_reducible, scoped instance, nolint defsWithUnderscore]
def quotientRightModule {R : Type*} [Ring R] (I : TwoSidedIdeal R) :
    Module Rᵐᵒᵖ I.ringCon.Quotient where
  smul r m := m * I.ringCon.mk' (MulOpposite.unop r)
  one_smul m := mul_one m
  mul_smul r s m := by
    change m * I.ringCon.mk' (MulOpposite.unop s * MulOpposite.unop r) =
      (m * I.ringCon.mk' (MulOpposite.unop s)) * I.ringCon.mk' (MulOpposite.unop r)
    rw [map_mul, mul_assoc]
  smul_zero r := zero_mul (I.ringCon.mk' (MulOpposite.unop r))
  smul_add r m n := add_mul m n (I.ringCon.mk' (MulOpposite.unop r))
  add_smul r s m := by
    change m * I.ringCon.mk' (MulOpposite.unop r + MulOpposite.unop s) =
      m * I.ringCon.mk' (MulOpposite.unop r) + m * I.ringCon.mk' (MulOpposite.unop s)
    rw [map_add, mul_add]
  zero_smul m := mul_zero m

attribute [local instance] quotientLeftModule quotientRightModule

/-- Canonical `SMulCommClass R Rᵐᵒᵖ I.ringCon.Quotient` for the quotient bimodule. -/
@[scoped instance]
theorem quotientSMulCommClass {R : Type*} [Ring R] (I : TwoSidedIdeal R) :
    SMulCommClass R Rᵐᵒᵖ I.ringCon.Quotient :=
  ⟨fun a b m ↦ (mul_assoc (I.ringCon.mk' a) m (I.ringCon.mk' (MulOpposite.unop b))).symm⟩

attribute [local instance] quotientSMulCommClass

/-- Remark 4.4: Let `R` be a ring (with nonzero identity) and let `I` be a central two-sided
ideal of `R` such that `R / I` (`I.ringCon.Quotient`) is commutative. Then `K(R, R / I, I)` is a
centrally essential ring. -/
theorem isCentrallyEssential_cifc_triangular {R : Type*} [Ring R] [Nontrivial R]
    (I : TwoSidedIdeal R) (hI_cent : ∀ x ∈ I, x ∈ Subring.center R)
    (hQ_comm : ∀ a b : I.ringCon.Quotient, a * b = b * a) :
    IsCentrallyEssential
      (@triangularIdealSubring R I.ringCon.Quotient _ _
        (quotientLeftModule I) (quotientRightModule I) (quotientSMulCommClass I) I) := by
  by_cases hI_top : I = ⊤
  · subst hI_top
    have hcommR : ∀ a b : R, a * b = b * a :=
      fun a b ↦ Subring.mem_center_iff.mp (hI_cent b (TwoSidedIdeal.mem_top R)) a
    have hQ_sub : ∀ m : (⊤ : TwoSidedIdeal R).ringCon.Quotient, m = 0 := by
      intro m
      obtain ⟨r, rfl⟩ := (⊤ : TwoSidedIdeal R).ringCon.mk'_surjective m
      rw [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk']
      exact TwoSidedIdeal.mem_top R
    let K := @triangularIdealSubring R (⊤ : TwoSidedIdeal R).ringCon.Quotient _ _
      (quotientLeftModule ⊤) (quotientRightModule ⊤) (quotientSMulCommClass ⊤) ⊤
    have hK_nontriv : Nontrivial K := by
      refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
      have h10 : (0 : R) = 1 := congrArg (fun u : K ↦ u.1.fst) h01
      exact zero_ne_one h10
    have hK_comm : ∀ x y : K, x * y = y * x := by
      intro x y
      ext
      · exact hcommR x.1.fst y.1.fst
      · change x.1.fst • y.1.snd + MulOpposite.op y.1.thd • x.1.snd =
          y.1.fst • x.1.snd + MulOpposite.op x.1.thd • y.1.snd
        rw [hQ_sub x.1.snd, hQ_sub y.1.snd]
        simp
      · exact hcommR x.1.thd y.1.thd
    refine ⟨hK_nontriv, fun a ha ↦ ⟨1, Subring.one_mem _, a, Subring.mem_center_iff.mpr
      fun b ↦ hK_comm b a, one_ne_zero, ha, mul_one a⟩⟩
  · let instComm : SMulCommClass R Rᵐᵒᵖ I.ringCon.Quotient := quotientSMulCommClass I
    let instCent : IsCenterCentral R I.ringCon.Quotient :=
      ⟨fun z _ m ↦ hQ_comm m (I.ringCon.mk' z)⟩
    let instNontriv : Nontrivial I.ringCon.Quotient := by
      refine ⟨⟨0, 1, fun h01 ↦ hI_top ?_⟩⟩
      rw [eq_top_iff]
      intro r _
      have h1 : I.ringCon.mk' 1 = 0 := h01.symm
      have h1I : (1 : R) ∈ I := by
        rw [← TwoSidedIdeal.ker_ringCon_mk' I, TwoSidedIdeal.mem_ker]
        exact h1
      simpa using I.mul_mem_left r 1 h1I
    rw [isCentrallyEssential_triangularIdealSubring_iff]
    have hN_top : centralAnnSubmodule R I.ringCon.Quotient I = ⊤ := by
      refine Submodule.ext fun m ↦ ?_
      simp only [mem_centralAnnSubmodule_iff, Submodule.mem_top, iff_true]
      refine ⟨fun x hxI ↦ ?_, fun r ↦ hQ_comm m (I.ringCon.mk' r)⟩
      change m * I.ringCon.mk' x = 0
      have hx0 : I.ringCon.mk' x = 0 := by
        rw [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk']
        exact hxI
      rw [hx0, mul_zero]
    have hJ_eq : annRingTwoSidedIdeal R I.ringCon.Quotient I = I := by
      ext r
      rw [mem_annRingTwoSidedIdeal_iff, hN_top]
      constructor
      · intro hr
        have h1 := hr 1 Submodule.mem_top
        change I.ringCon.mk' r * (1 : I.ringCon.Quotient) = 0 at h1
        rw [mul_one, ← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk'] at h1
        exact h1
      · intro hrI m _
        change I.ringCon.mk' r * m = 0
        have hr0 : I.ringCon.mk' r = 0 := by
          rw [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk']
          exact hrI
        rw [hr0, zero_mul]
    have h1a : annIdealMod I.ringCon.Quotient I ⊓ centerSubmodule I = ⊤ := by
      refine Submodule.ext fun x ↦ ?_
      simp only [Submodule.mem_inf, mem_annIdealMod_iff, mem_centerSubmodule_iff,
        Submodule.mem_top, iff_true]
      refine ⟨fun m ↦ ?_, hI_cent x.1 x.2⟩
      change I.ringCon.mk' x.1 * m = 0
      have hx0 : I.ringCon.mk' x.1 = 0 := by
        rw [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk']
        exact x.2
      rw [hx0, zero_mul]
    have h1b : annIdealCenter R I.ringCon.Quotient I = ⊤ := by
      refine Submodule.ext fun j ↦ ?_
      simp only [annIdealCenter_def, mem_centerSubmodule_iff, Submodule.mem_top, iff_true]
      exact hI_cent (Subtype.val j) ((SetLike.ext_iff.mp hJ_eq (Subtype.val j)).mp j.2)
    rw [h1a, h1b, hN_top]
    exact ⟨isEssential_top, isEssential_top, isEssential_top⟩

end Remark44

/-! ### 4. Examples 4.7 and 4.8 -/

section Examples47_48

/-- The subring `K = K(ℤ, ℤ, 2ℤ)` of `T(ℤ, ℤ)` from Example 4.7. -/
@[nolint defsWithUnderscore]
def example47Subring : Subring (UpperTriangular2 ℤ ℤ) :=
  triangularIdealSubring ℤ ℤ (TwoSidedIdeal.span {(2 : ℤ)})

/-- Example 4.7: Even though `ℤ` is centrally essential, `K(ℤ, ℤ, 2ℤ)` is not centrally
essential because `\mathrm{Ann}_{2\mathbb{Z}}(\mathbb{Z}) = 0`. -/
theorem not_isCentrallyEssential_example47Subring :
    ¬ IsCentrallyEssential example47Subring := by
  have instCent : IsCentralScalar ℤ ℤ := ⟨fun _ _ ↦ rfl⟩
  let I : TwoSidedIdeal ℤ := TwoSidedIdeal.span {(2 : ℤ)}
  have h2I : (2 : ℤ) ∈ I := TwoSidedIdeal.subset_span (Set.mem_singleton (2 : ℤ))
  have hIne : I ≠ ⊥ := by
    intro hbot
    rw [hbot, TwoSidedIdeal.mem_bot] at h2I
    norm_num at h2I
  intro hce
  have hann_ne :=
    ((isCentrallyEssential_triangularIdealSubring_domain_iff_of_ne_bot (M := ℤ) hIne).mp hce).1
  obtain ⟨x, hx_ann, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hann_ne
  have h1 := (mem_annIdealMod_iff ℤ).mp hx_ann (1 : ℤ)
  change (x : ℤ) * (1 : ℤ) = 0 at h1
  rw [mul_one] at h1
  exact hx0 (Subtype.ext h1)

/-- Example 4.8 (general uniserial Artinian local ring case): Let `R` be a commutative ring with
ideal `J` and `n ≥ 2` such that `J^n = 0`, `J^{n-1} ≠ 0`, and every nonzero ideal of `R` contains
`J^{n-1}`. Then `K(R, J, J)` is a centrally essential ring. -/
theorem isCentrallyEssential_uniserial_artinian_local {R : Type*} [CommRing R]
    (J : Ideal R) [Nontrivial J] (n : ℕ) (hn : 2 ≤ n) (hJn : J ^ n = ⊥) (hJn1 : J ^ (n - 1) ≠ ⊥)
    (huniserial : ∀ L : Ideal R, L ≠ ⊥ → J ^ (n - 1) ≤ L) :
    IsCentrallyEssential (triangularIdealSubring R J (idealToTwoSided J)) := by
  have hJn1_ann : ∀ y ∈ J ^ (n - 1), ∀ m : J, y * m.1 = 0 := by
    intro y hy m
    have hprod : y * m.1 ∈ J ^ (n - 1) * J := Ideal.mul_mem_mul hy m.2
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n), hJn, Submodule.mem_bot] at hprod
    exact hprod
  rw [isCentrallyEssential_triangularIdealSubring_commRing_iff]
  constructor
  · rw [isEssential_iff_forall_ne_zero]
    intro x hx0
    have hx_val0 : (x : R) ≠ 0 := fun h0 ↦ hx0 (Subtype.ext h0)
    let L : Ideal R := Ideal.span {(x : R)}
    have hL_ne : L ≠ ⊥ := fun hbot ↦ hx_val0 (by
      have hmem : (x : R) ∈ L := Ideal.subset_span (Set.mem_singleton _)
      rwa [hbot, Submodule.mem_bot] at hmem)
    obtain ⟨y, hy_soc, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJn1
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (huniserial L hL_ne hy_soc)
    refine ⟨⟨r, Subring.mem_center_iff.mpr fun s ↦ mul_comm s r⟩, ?_, fun h0 ↦ hy0 ?_⟩
    · rw [mem_annIdealMod_iff]
      intro m
      apply Subtype.ext
      change (r * (x : R)) * m.1 = 0
      rw [mul_comm r (x : R), ← hr]
      exact hJn1_ann y hy_soc m
    · have hval : r * (x : R) = 0 := congrArg Subtype.val h0
      rw [hr, mul_comm]
      exact hval
  · rw [isEssential_iff_forall_ne_zero]
    intro m hm0
    have hm_val0 : m.1 ≠ 0 := fun h0 ↦ hm0 (Subtype.ext h0)
    let L : Ideal R := Ideal.span {m.1}
    have hL_ne : L ≠ ⊥ := fun hbot ↦ hm_val0 (by
      have hmem : m.1 ∈ L := Ideal.subset_span (Set.mem_singleton _)
      rwa [hbot, Submodule.mem_bot] at hmem)
    obtain ⟨y, hy_soc, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJn1
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (huniserial L hL_ne hy_soc)
    refine ⟨⟨r, Subring.mem_center_iff.mpr fun s ↦ mul_comm s r⟩, ?_, fun h0 ↦ hy0 ?_⟩
    · rw [mem_annModIdeal_iff]
      intro x hxI
      have hxJ : x ∈ J := (mem_idealToTwoSided_iff J x).mp hxI
      rw [op_smul_eq_smul]
      apply Subtype.ext
      change x * (r * m.1) = 0
      rw [mul_comm r m.1, ← hr, mul_comm]
      exact hJn1_ann y hy_soc ⟨x, hxJ⟩
    · have hval : r * m.1 = 0 := congrArg Subtype.val h0
      rw [hr, mul_comm]
      exact hval

/-- Example 4.8 (Artinian uniserial local ring): Let `R` be a commutative Artinian uniserial ring
with nontrivial Jacobson radical `J = Ring.jacobson R`. Then `R` is local, `J` is nilpotent of some
index `n ≥ 2` with every nonzero ideal containing `J^{n-1}`, and `K(R, J, J)` is centrally
essential. -/
theorem isCentrallyEssential_of_isArtinianRing_uniserial {R : Type*} [CommRing R]
    [IsArtinianRing R] (huniserial : ∀ A B : Ideal R, A ≤ B ∨ B ≤ A)
    [Nontrivial (Ring.jacobson R)] :
    IsCentrallyEssential
      (triangularIdealSubring R (Ring.jacobson R) (idealToTwoSided (Ring.jacobson R))) := by
  classical
  set J : Ideal R := Ring.jacobson R
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    obtain ⟨a, b, hab⟩ := exists_pair_ne J
    apply hab
    ext
    have ha : a.1 = 0 := by simpa [J, hbot] using a.2
    have hb : b.1 = 0 := by simpa [J, hbot] using b.2
    exact ha.trans hb.symm
  have hR_nontriv : Nontrivial R := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hJ_ne (Subsingleton.elim _ _)
  have hloc : IsLocalRing R := by
    apply IsLocalRing.of_unique_max_ideal
    obtain ⟨M, hM_max, -⟩ := Ideal.exists_le_maximal (⊥ : Ideal R) bot_ne_top
    refine ⟨M, hM_max, fun N hN_max ↦ ?_⟩
    rcases huniserial M N with hMN | hNM
    · exact (hM_max.eq_of_le hN_max.ne_top hMN).symm
    · exact hN_max.eq_of_le hM_max.ne_top hNM
  have hJ_max : J = IsLocalRing.maximalIdeal R := by
    ext z
    rw [Ring.mem_jacobson_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hz hunit
      obtain ⟨u, rfl⟩ := hunit
      have h0 := hz (-(u⁻¹ : Rˣ) : R)
      rw [mul_neg, Units.mul_inv, neg_add_cancel] at h0
      exact not_isUnit_zero h0
    · intro hz y
      by_contra hnu
      rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal] at hnu
      have hyz : z * y ∈ IsLocalRing.maximalIdeal R :=
        (IsLocalRing.maximalIdeal R).mul_mem_right y hz
      have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
        have hsub := (IsLocalRing.maximalIdeal R).sub_mem hnu hyz
        simp only [add_sub_cancel_left] at hsub
        exact hsub
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson R
  have hex : ∃ k : ℕ, J ^ k = ⊥ := ⟨m, hm⟩
  let n := Nat.find hex
  have hn_spec : J ^ n = ⊥ := Nat.find_spec hex
  have hn_min : ∀ k < n, J ^ k ≠ ⊥ := fun k hk ↦ Nat.find_min hex hk
  have hn0 : n ≠ 0 := by
    intro h0
    have hpow := hn_spec
    rw [h0, pow_zero, Ideal.one_eq_top] at hpow
    exact top_ne_bot hpow
  have hn1 : n ≠ 1 := by
    intro h1
    have hpow := hn_spec
    rw [h1, pow_one] at hpow
    exact hJ_ne hpow
  have hn2 : 2 ≤ n := by omega
  have hn1_ne : J ^ (n - 1) ≠ ⊥ := hn_min (n - 1) (by omega)
  have hJ_ne_sq : J ≠ J ^ 2 := by
    intro hsq
    have hpow : ∀ k ≥ 1, J ^ k = J := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k _ ih => rw [pow_succ, ih, ← sq, ← hsq]
    have hpow_n := hpow n (by omega)
    rw [hn_spec] at hpow_n
    exact hJ_ne hpow_n.symm
  have hJ2_le : J ^ 2 ≤ J := by
    rw [sq]
    exact Ideal.mul_le_right
  have hx_ex : ∃ x ∈ J, x ∉ J ^ 2 := by
    by_contra h
    push Not at h
    exact hJ_ne_sq (le_antisymm h hJ2_le)
  obtain ⟨x, hxJ, hxJ2⟩ := hx_ex
  have hJ_span : J = Ideal.span {x} := by
    apply le_antisymm
    · intro y hyJ
      rcases huniserial (Ideal.span {x}) (Ideal.span {y}) with hxy | hyx
      · obtain ⟨r, hr⟩ :=
          Ideal.mem_span_singleton.mp (hxy (Ideal.subset_span (Set.mem_singleton x)))
        by_cases hrJ : r ∈ J
        · exfalso
          apply hxJ2
          rw [hr, sq]
          exact Ideal.mul_mem_mul hyJ hrJ
        · have hr_unit : IsUnit r := by
            rw [hJ_max] at hrJ
            exact IsLocalRing.notMem_maximalIdeal.mp hrJ
          obtain ⟨u, rfl⟩ := hr_unit
          have hy_eq : y = x * (u⁻¹ : Rˣ) := by
            rw [hr, mul_assoc, Units.mul_inv, mul_one]
          rw [hy_eq]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton x))
      · exact hyx (Ideal.subset_span (Set.mem_singleton y))
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxJ)
  have hJpow : ∀ k : ℕ, J ^ k = Ideal.span {x ^ k} := fun k ↦ by
    rw [hJ_span, Ideal.span_singleton_pow]
  refine isCentrallyEssential_uniserial_artinian_local J n hn2 hn_spec hn1_ne fun L hL ↦ ?_
  rcases huniserial L (J ^ (n - 1)) with hLJ | hJL
  · obtain ⟨y, hyL, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
    have hyJ : y ∈ Ideal.span {x ^ (n - 1)} := by
      rw [← hJpow]
      exact hLJ hyL
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hyJ
    have hrJ : r ∉ J := by
      intro hrJ
      rw [hJ_span, Ideal.mem_span_singleton] at hrJ
      obtain ⟨s, rfl⟩ := hrJ
      apply hy0
      have hxn : x ^ n ∈ J ^ n := by
        rw [hJpow]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [hn_spec, Submodule.mem_bot] at hxn
      have hxmul : x ^ (n - 1) * x = x ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hr, ← mul_assoc, hxmul, hxn, zero_mul]
    have hr_unit : IsUnit r := by
      rw [hJ_max] at hrJ
      exact IsLocalRing.notMem_maximalIdeal.mp hrJ
    obtain ⟨u, rfl⟩ := hr_unit
    have hxpow : x ^ (n - 1) = y * (u⁻¹ : Rˣ) := by
      rw [hr, mul_assoc, Units.mul_inv, mul_one]
    rw [hJpow, Ideal.span_singleton_le_iff_mem, hxpow]
    exact L.mul_mem_right _ hyL
  · exact hJL

/-- The principal ideal `(p)` in `ℤ_{p^k}` from Example 4.8. -/
@[nolint defsWithUnderscore]
def example48Ideal (p k : ℕ) : Ideal (ZMod (p ^ k)) :=
  Ideal.span {(p : ZMod (p ^ k))}

/-- The finite subring `K(ℤ_{p^k}, pℤ_{p^k}, pℤ_{p^k})` of `T(ℤ_{p^k}, pℤ_{p^k})` from
Example 4.8. -/
@[nolint defsWithUnderscore]
def example48ZModSubring (p k : ℕ) :
    Subring (UpperTriangular2 (ZMod (p ^ k)) (example48Ideal p k)) :=
  triangularIdealSubring (ZMod (p ^ k)) (example48Ideal p k)
    (idealToTwoSided (example48Ideal p k))

private lemma zmod_pow_ne_zero {p k m : ℕ} (hm_lt : m < p ^ k) (hm0 : m ≠ 0) :
    (m : ZMod (p ^ k)) ≠ 0 := by
  intro h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h0) (not_le.mpr hm_lt)

private lemma exists_pow_mul_coprime_of_lt_pow {p k m : ℕ} (hp : Nat.Prime p)
    (hm_pos : 0 < m) (hm_lt : m < p ^ k) :
    ∃ r u : ℕ, r < k ∧ ¬ p ∣ u ∧ m = p ^ r * u := by
  induction m using Nat.strongRecOn generalizing k with
  | ind m ih =>
    by_cases hpm : p ∣ m
    · obtain ⟨m', rfl⟩ := hpm
      have hm'_pos : 0 < m' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm_pos
      cases k with
      | zero =>
        exfalso
        have hlt1 : p * m' < 1 := by simpa using hm_lt
        have hp2 := hp.two_le
        nlinarith
      | succ k' =>
        have hk'_pos : 0 < k' := by
          by_contra h0
          push Not at h0
          have hk0 : k' = 0 := by omega
          subst hk0
          have hltp : p * m' < p := by simpa using hm_lt
          have hp2 := hp.two_le
          nlinarith
        have hm'_lt : m' < p ^ k' := by
          rw [pow_succ'] at hm_lt
          have := hp.pos
          nlinarith
        have hm'_lt_pm' : m' < p * m' := by
          have := hp.two_le
          nlinarith
        obtain ⟨r', u, hr', hpu, hm'_eq⟩ := ih m' hm'_lt_pm' hm'_pos hm'_lt
        refine ⟨r' + 1, u, Nat.succ_lt_succ hr', hpu, ?_⟩
        rw [hm'_eq, pow_succ', mul_assoc]
    · have hk_pos : 0 < k := by
        by_contra h0
        push Not at h0
        have hk0 : k = 0 := by omega
        subst hk0
        have hlt1 : m < 1 := by simpa using hm_lt
        omega
      exact ⟨0, m, hk_pos, hpm, by simp⟩

/-- Example 4.8 (finite specialization): For any prime `p` and `k ≥ 2`, the finite subring
`K(ℤ_{p^k}, pℤ_{p^k}, pℤ_{p^k})` is centrally essential. -/
theorem isCentrallyEssential_example48ZModSubring {p k : ℕ} (hp : Nat.Prime p) (hk : 2 ≤ k) :
    IsCentrallyEssential (example48ZModSubring p k) := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have instNeZero : NeZero (p ^ k) := ⟨Nat.ne_of_gt hpk_pos⟩
  have hp_mem : (p : ZMod (p ^ k)) ∈ example48Ideal p k :=
    Ideal.subset_span (Set.mem_singleton _)
  have hp_lt_pk : p < p ^ k := by
    calc
      p = p ^ 1 := (pow_one p).symm
      _ < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hp_ne0 : (p : ZMod (p ^ k)) ≠ 0 :=
    zmod_pow_ne_zero hp_lt_pk hp.ne_zero
  have instNontrivJ : Nontrivial (example48Ideal p k) :=
    ⟨⟨0, ⟨(p : ZMod (p ^ k)), hp_mem⟩, fun h0 ↦ hp_ne0 (congrArg Subtype.val h0).symm⟩⟩
  have hJn : example48Ideal p k ^ k = ⊥ := by
    rw [example48Ideal, Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
    norm_cast
    exact ZMod.natCast_self (p ^ k)
  have hJn1 : example48Ideal p k ^ (k - 1) ≠ ⊥ := by
    rw [example48Ideal, Ideal.span_singleton_pow, ne_eq, Ideal.span_singleton_eq_bot]
    norm_cast
    exact zmod_pow_ne_zero (Nat.pow_lt_pow_right hp.one_lt (by omega))
      (Nat.ne_of_gt (pow_pos hp.pos (k - 1)))
  refine isCentrallyEssential_uniserial_artinian_local (example48Ideal p k) k hk hJn hJn1 ?_
  intro L hL
  rw [example48Ideal, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
  obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  have hval_lt : x.val < p ^ k := ZMod.val_lt x
  have hval_pos : 0 < x.val := by
    by_contra h0
    push Not at h0
    have hv0 : x.val = 0 := by omega
    apply hx0
    rw [← ZMod.natCast_zmod_val x, hv0, Nat.cast_zero]
  obtain ⟨r, u, hr_lt, hpu_not_dvd, hu_eq⟩ := exists_pow_mul_coprime_of_lt_pow hp hval_pos hval_lt
  have hg : Nat.Coprime u (p ^ k) :=
    (hp.coprime_iff_not_dvd.mpr hpu_not_dvd).symm.pow_right k
  let uInv : ZMod (p ^ k) := (Nat.gcdA u (p ^ k) : ℤ)
  have hu_inv : (u : ZMod (p ^ k)) * uInv = 1 := by
    have hbez := Nat.gcd_eq_gcd_ab u (p ^ k)
    rw [hg.gcd_eq_one] at hbez
    have hmod := congrArg (fun z : ℤ ↦ (z : ZMod (p ^ k))) hbez
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero] at hmod
    exact hmod.symm.trans (Nat.cast_one (R := ZMod (p ^ k)))
  have hscale : ((p ^ (k - 1 - r) : ℕ) : ZMod (p ^ k)) * uInv * x =
      ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) := by
    have hx_cast : x = ((p ^ r * u : ℕ) : ZMod (p ^ k)) := by
      rw [← hu_eq, ZMod.natCast_zmod_val]
    rw [hx_cast, Nat.cast_mul, mul_assoc (((p ^ (k - 1 - r) : ℕ) : ZMod (p ^ k))),
      mul_left_comm uInv, ← mul_assoc (((p ^ (k - 1 - r) : ℕ) : ZMod (p ^ k))),
      ← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (by omega : r ≤ k - 1)]
    calc
      ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * (uInv * (u : ZMod (p ^ k))) =
          ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * ((u : ZMod (p ^ k)) * uInv) := by
        rw [mul_comm uInv]
      _ = ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) := by rw [hu_inv, mul_one]
  rw [← Nat.cast_pow, ← hscale]
  exact L.smul_mem _ hxL

/-- Example 4.8: For `k > 2` (`3 ≤ k`), the ring `K(ℤ_{p^k}, pℤ_{p^k}, pℤ_{p^k})` is
non-commutative. -/
theorem not_commRing_example48ZModSubring {p k : ℕ} (hp : Nat.Prime p) (hk : 3 ≤ k) :
    ¬ ∀ x y : example48ZModSubring p k, x * y = y * x := by
  intro hcomm
  let I : TwoSidedIdeal (ZMod (p ^ k)) := idealToTwoSided (example48Ideal p k)
  have hpJ : (p : ZMod (p ^ k)) ∈ example48Ideal p k :=
    Ideal.subset_span (Set.mem_singleton _)
  let m0 : example48Ideal p k := 0
  let mp : example48Ideal p k := ⟨(p : ZMod (p ^ k)), hpJ⟩
  let x : example48ZModSubring p k :=
    ⟨⟨(p : ZMod (p ^ k)), m0, 0⟩, by
      change (p : ZMod (p ^ k)) - 0 ∈ I
      rw [sub_zero, mem_idealToTwoSided_iff]
      exact hpJ⟩
  let y : example48ZModSubring p k :=
    ⟨⟨0, mp, 0⟩, by
      change (0 : ZMod (p ^ k)) - 0 ∈ I
      rw [sub_self]
      exact I.zero_mem⟩
  have hxy := congrArg (fun u : example48ZModSubring p k ↦ u.1.snd.1) (hcomm x y)
  have hxy_eval : (p : ZMod (p ^ k)) * (p : ZMod (p ^ k)) = 0 := by
    simpa [x, y, m0, mp] using hxy
  have hp2_lt : p ^ 2 < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hp2_ne0 : p ^ 2 ≠ 0 := Nat.ne_of_gt (pow_pos hp.pos 2)
  have hp2_cast : ((p ^ 2 : ℕ) : ZMod (p ^ k)) = (p : ZMod (p ^ k)) * (p : ZMod (p ^ k)) := by
    rw [Nat.cast_pow, sq]
  exact zmod_pow_ne_zero hp2_lt hp2_ne0 (hp2_cast.trans hxy_eval)

/-- Example 4.8: At `p = 2` and `k = 3`, the smallest non-commutative ring of the form
`K(ℤ_{p^k}, pℤ_{p^k}, pℤ_{p^k})` has `128` elements (`2^3 * 2^2 * 2^2 = 128`). -/
theorem card_example48ZModSubring_two_three :
    Nat.card (example48ZModSubring 2 3) = 128 := by
  let I : TwoSidedIdeal (ZMod (2 ^ 3)) := idealToTwoSided (example48Ideal 2 3)
  let e : example48ZModSubring 2 3 ≃ ZMod 8 × example48Ideal 2 3 × example48Ideal 2 3 :=
    { toFun := fun u ↦ ⟨u.1.thd, u.1.snd, ⟨u.1.fst - u.1.thd,
        (mem_idealToTwoSided_iff (example48Ideal 2 3) _).mp u.2⟩⟩
      invFun := fun t ↦ ⟨⟨t.2.2.1 + t.1, t.2.1, t.1⟩, by
        change (t.2.2.1 + t.1) - t.1 ∈ I
        rw [add_sub_cancel_right, mem_idealToTwoSided_iff]
        exact t.2.2.2⟩
      left_inv := fun u ↦ by
        ext <;> simp [sub_add_cancel]
      right_inv := fun t ↦ by
        ext <;> simp }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod]
  have hJ_eq : example48Ideal 2 3 = Ideal.span {(2 : ZMod 8)} := rfl
  have hcardJ : Nat.card (example48Ideal 2 3) = 4 := by
    let f : ZMod 4 ≃ example48Ideal 2 3 :=
      { toFun := fun a ↦ ⟨(2 : ZMod 8) * (a.val : ZMod 8),
          Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))⟩
        invFun := fun m ↦ ⟨m.1.val / 2, Nat.div_lt_of_lt_mul (ZMod.val_lt m.1)⟩
        left_inv := fun a ↦ by
          fin_cases a <;> rfl
        right_inv := fun m ↦ by
          apply Subtype.ext
          have hspan : m.1 ∈ Ideal.span {(2 : ZMod 8)} := m.2
          rcases Ideal.mem_span_singleton.mp hspan with ⟨c, hc⟩
          change (2 : ZMod 8) * ((m.1.val / 2 : ℕ) : ZMod 8) = m.1
          rw [hc]
          fin_cases c <;> decide }
    rw [← Nat.card_congr f, Nat.card_zmod]
  rw [Nat.card_zmod, hcardJ]

end Examples47_48

end Papers.arxiv_2606_04726
