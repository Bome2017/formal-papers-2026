module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Hoefnagel, N. Martins-Ferreira, M.
   Sobral, "On the zero-classes of monoid semi-congruences", arXiv:2602.14015,
   https://arxiv.org/abs/2602.14015. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Bicyclic
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.PNat.Equiv
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2602_14015.SyntacticRelations

/-!
# Examples 1–2, Endomorphism Monoids, and Counterexamples in S₃

This module formalizes the bicyclic monoid presentation isomorphism, Example 1, Example 2, the
separating endomorphism examples `I(i)` and `I(ii)`, and the non-normal subgroup witness in
`Equiv.Perm (Fin 3)` from Section 3 and Section 4 of *On the zero-classes of monoid
semi-congruences* (`arXiv:2602.14015`).

## Main declarations

- **Bicyclic presentation & Example 1**: `bicyclicPresentedMulEquiv`,
  `bicyclic_existsUnique_normalForm`, `not_isDedekindFinite_bicyclic`, `evenBicyclicSubmonoid`,
  `not_evenBicyclic_rel_qp_q2p2`, `not_isSemiCongruence_mRel_evenBicyclic`.
- **Infinite transformation monoids & Example 2**: `not_isDedekindFinite_end_of_infinite`,
  `doublingSubmonoid`, `zeroClass_mRel_doublingSubmonoid_eq`, `mRel_doublingSubmonoid_iff`,
  `isSemiCongruence_mRel_doublingSubmonoid`, `endNat_bot_not_conditionStar`,
  `endNat_top_conditionStar`.
- **Non-normal subgroup in $S_3$**: `s3SwapSubgroup`, `not_conditionR_s3SwapSubgroup`.

## Source correspondence

- `main.tex`, Example 1 (lines 185–211), Example 2 (lines 218–227),
  Section 3 Dedekind finiteness (line 245), Section 4 strictness examples (lines 287–289, 308).

## Formalization notes

- **Section 3 Example 2 & line 213** (`main.tex:213–227, 287`): first, having `[1]_{R_M} ≠ M`
  does not prevent `R_M` from being a semi-congruence (`s3SwapSubgroup` in $S_3$ gives a group
  example); second, in Example 2 itself (`doublingSubmonoid` on `Function.End ℕ+`),
  `mRel M a b ↔ (Set.range a).Finite ∨ a = b` (`mRel_doublingSubmonoid_iff`), so `R_M` IS a
  semi-congruence (`isSemiCongruence_mRel_doublingSubmonoid`) while `[1]_{R_M} = {1} ≠ M`. Thus
  Example 2 witnesses `𝒞₀ ≠ 𝒞`, whereas Example 1 witnesses `𝒞₁ ≠ 𝒞`.
-/

public section

namespace Papers.arxiv_2602_14015

section BicyclicPresentationAndExample1

open Semigroup

/-- Defining relation on `FreeMonoid Bool` (`true` = `x`, `false` = `y`) for the bicyclic monoid:
`x * y = 1`. -/
def bicyclicRel (u v : FreeMonoid Bool) : Prop :=
  u = FreeMonoid.of true * FreeMonoid.of false ∧ v = 1

/-- The presented bicyclic monoid `⟨x, y | xy = 1⟩`. -/
abbrev PresentedBicyclic : Type := PresentedMonoid bicyclicRel

/-- Generator `x` of `PresentedBicyclic`. -/
def bicyclicGenX : PresentedBicyclic := PresentedMonoid.of bicyclicRel true

/-- Generator `y` of `PresentedBicyclic`. -/
def bicyclicGenY : PresentedBicyclic := PresentedMonoid.of bicyclicRel false

/-- Defining relation `x * y = 1` in `PresentedBicyclic`. -/
theorem bicyclicGenX_mul_bicyclicGenY : bicyclicGenX * bicyclicGenY = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel ⟨rfl, rfl⟩

private lemma genX_pow_mul_genY_pow (b c : ℕ) :
    bicyclicGenX ^ b * bicyclicGenY ^ c =
      bicyclicGenY ^ (c - min b c) * bicyclicGenX ^ (b - min b c) := by
  induction b generalizing c with
  | zero => simp only [pow_zero, one_mul, Nat.zero_min, Nat.sub_zero, mul_one]
  | succ b ih =>
    cases c with
    | zero => simp only [pow_zero, mul_one, Nat.min_zero, Nat.sub_zero, one_mul]
    | succ c =>
      have hmul : bicyclicGenX ^ (b + 1) * bicyclicGenY ^ (c + 1) =
          bicyclicGenX ^ b * bicyclicGenY ^ c := by
        calc
          bicyclicGenX ^ (b + 1) * bicyclicGenY ^ (c + 1)
            = bicyclicGenX ^ b * bicyclicGenX * (bicyclicGenY * bicyclicGenY ^ c) := by
              rw [pow_succ, pow_succ']
          _ = bicyclicGenX ^ b * (bicyclicGenX * bicyclicGenY) * bicyclicGenY ^ c := by
              simp only [mul_assoc]
          _ = bicyclicGenX ^ b * bicyclicGenY ^ c := by
              rw [bicyclicGenX_mul_bicyclicGenY, mul_one]
      rw [hmul, ih c]
      congr 2 <;> omega

private def toBicyclicHom : PresentedBicyclic →* BicyclicMonoid :=
  PresentedMonoid.lift (fun b ↦ bif b then BicyclicMonoid.p else BicyclicMonoid.q)
    (fun u v ⟨hu, hv⟩ ↦ by
      subst hu; subst hv
      simp only [map_mul, FreeMonoid.lift_eval_of, map_one, Bool.cond_true, Bool.cond_false,
        BicyclicMonoid.p_mul_q])

private def fromBicyclicHom : BicyclicMonoid →* PresentedBicyclic where
  toFun z := bicyclicGenY ^ z.left * bicyclicGenX ^ z.right
  map_one' := by simp only [BicyclicMonoid.one_left, BicyclicMonoid.one_right, pow_zero, mul_one]
  map_mul' z₁ z₂ := by
    simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right]
    have h₁ : z₁.left + (z₂.left - min z₁.right z₂.left) =
        z₁.left + z₂.left - min z₁.right z₂.left := by omega
    have h₂ : z₁.right - min z₁.right z₂.left + z₂.right =
        z₁.right + z₂.right - min z₁.right z₂.left := by omega
    calc
      bicyclicGenY ^ (z₁.left + z₂.left - min z₁.right z₂.left) *
          bicyclicGenX ^ (z₁.right + z₂.right - min z₁.right z₂.left)
        = bicyclicGenY ^ (z₁.left + (z₂.left - min z₁.right z₂.left)) *
            bicyclicGenX ^ (z₁.right - min z₁.right z₂.left + z₂.right) := by rw [h₁, h₂]
      _ = (bicyclicGenY ^ z₁.left * bicyclicGenY ^ (z₂.left - min z₁.right z₂.left)) *
            (bicyclicGenX ^ (z₁.right - min z₁.right z₂.left) * bicyclicGenX ^ z₂.right) := by
          rw [pow_add, pow_add]
      _ = bicyclicGenY ^ z₁.left *
            (bicyclicGenY ^ (z₂.left - min z₁.right z₂.left) *
              bicyclicGenX ^ (z₁.right - min z₁.right z₂.left)) *
            bicyclicGenX ^ z₂.right := by simp only [mul_assoc]
      _ = bicyclicGenY ^ z₁.left * (bicyclicGenX ^ z₁.right * bicyclicGenY ^ z₂.left) *
            bicyclicGenX ^ z₂.right := by rw [genX_pow_mul_genY_pow]
      _ = (bicyclicGenY ^ z₁.left * bicyclicGenX ^ z₁.right) *
            (bicyclicGenY ^ z₂.left * bicyclicGenX ^ z₂.right) := by simp only [mul_assoc]

/-- Canonical monoid isomorphism between the presented bicyclic monoid `⟨x, y | xy = 1⟩` and
`Semigroup.BicyclicMonoid`. -/
def bicyclicPresentedMulEquiv : PresentedBicyclic ≃* BicyclicMonoid :=
  MonoidHom.toMulEquiv toBicyclicHom fromBicyclicHom
    (PresentedMonoid.ext bicyclicRel fun b ↦ by
      cases b
      · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toBicyclicHom,
          PresentedMonoid.lift_of, Bool.cond_false, fromBicyclicHom, MonoidHom.coe_mk,
          OneHom.coe_mk, BicyclicMonoid.q_left, BicyclicMonoid.q_right, pow_one, pow_zero,
          mul_one]
        rfl
      · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toBicyclicHom,
          PresentedMonoid.lift_of, Bool.cond_true, fromBicyclicHom, MonoidHom.coe_mk,
          OneHom.coe_mk, BicyclicMonoid.p_left, BicyclicMonoid.p_right, pow_zero, one_mul,
          pow_one]
        rfl)
    (MonoidHom.ext fun z ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fromBicyclicHom,
        MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_pow]
      have hx : toBicyclicHom bicyclicGenX = BicyclicMonoid.p := rfl
      have hy : toBicyclicHom bicyclicGenY = BicyclicMonoid.q := rfl
      rw [hx, hy, BicyclicMonoid.q_pow_mul_p_pow])

/-- Every element of `PresentedBicyclic` is uniquely representable in normal form
`y ^ n * x ^ m` for `n, m : ℕ`. -/
theorem bicyclic_existsUnique_normalForm (z : PresentedBicyclic) :
    ∃! p : ℕ × ℕ, z = bicyclicGenY ^ p.1 * bicyclicGenX ^ p.2 := by
  refine ⟨((bicyclicPresentedMulEquiv z).left, (bicyclicPresentedMulEquiv z).right),
    (bicyclicPresentedMulEquiv.symm_apply_apply z).symm, ?_⟩
  rintro ⟨n, m⟩ hnm
  have h := congrArg bicyclicPresentedMulEquiv hnm
  simp only [map_mul, map_pow] at h
  have hx : bicyclicPresentedMulEquiv bicyclicGenX = BicyclicMonoid.p := rfl
  have hy : bicyclicPresentedMulEquiv bicyclicGenY = BicyclicMonoid.q := rfl
  rw [hx, hy, BicyclicMonoid.q_pow_mul_p_pow] at h
  exact Prod.ext (congrArg BicyclicMonoid.left h).symm (congrArg BicyclicMonoid.right h).symm

/-- The bicyclic monoid is not Dedekind finite (`p * q = 1` while `q * p ≠ 1`). -/
theorem not_isDedekindFinite_bicyclic : ¬ IsDedekindFiniteMonoid BicyclicMonoid := fun _ ↦
  BicyclicMonoid.q_mul_p_ne_one (mul_eq_one_symm BicyclicMonoid.p_mul_q)

/-- **Example 1**: The submonoid `M = {y^n x^m | n, m ∈ 2ℕ}` of `BicyclicMonoid` (consisting of
elements with both exponents even). -/
def evenBicyclicSubmonoid : Submonoid BicyclicMonoid where
  carrier := {z : BicyclicMonoid | Even z.left ∧ Even z.right}
  one_mem' := ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, BicyclicMonoid.mul_left, BicyclicMonoid.mul_right] at ha hb ⊢
    rcases ha with ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩
    rcases hb with ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩
    rcases le_total a.right b.left with h | h
    · rw [min_eq_left h]
      refine ⟨⟨a₁ + b₁ - a₂, by omega⟩, ⟨b₂, by omega⟩⟩
    · rw [min_eq_right h]
      refine ⟨⟨a₁, by omega⟩, ⟨a₂ + b₂ - b₁, by omega⟩⟩

/-- Membership in `evenBicyclicSubmonoid`. -/
@[simp, grind =]
theorem mem_evenBicyclicSubmonoid_iff {z : BicyclicMonoid} :
    z ∈ evenBicyclicSubmonoid ↔ Even z.left ∧ Even z.right := by rfl

private lemma bicyclic_mul_eq_one_iff (a b : BicyclicMonoid) :
    a * b = 1 ↔ a.left = 0 ∧ b.right = 0 ∧ a.right = b.left := by
  constructor
  · intro h
    have hl := congrArg BicyclicMonoid.left h
    have hr := congrArg BicyclicMonoid.right h
    simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right,
      BicyclicMonoid.one_left, BicyclicMonoid.one_right] at hl hr
    omega
  · rintro ⟨ha, hb, hab⟩
    ext <;> simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right,
      BicyclicMonoid.one_left, BicyclicMonoid.one_right, ha, hb, hab, min_self] <;> omega

/-- **Example 1 (first relation)**: `y^2 x` is `evenBicyclicSubmonoid`-related to `y x^2`. -/
theorem evenBicyclic_rel_q2p_qp2 :
    mRel (evenBicyclicSubmonoid : Set BicyclicMonoid)
      (BicyclicMonoid.q ^ 2 * BicyclicMonoid.p)
      (BicyclicMonoid.q * BicyclicMonoid.p ^ 2) := by
  rw [mRel_iff]
  have hq2p : BicyclicMonoid.q ^ 2 * BicyclicMonoid.p = ⟨2, 1⟩ := by
    simpa only [pow_one] using BicyclicMonoid.q_pow_mul_p_pow 2 1
  have hqp2 : BicyclicMonoid.q * BicyclicMonoid.p ^ 2 = ⟨1, 2⟩ := by
    simpa only [pow_one] using BicyclicMonoid.q_pow_mul_p_pow 1 2
  rw [hq2p, hqp2]
  intro u v huv
  have huv' := (bicyclic_mul_eq_one_iff (u * ⟨2, 1⟩) v).mp huv
  simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right] at huv'
  change u * ⟨1, 2⟩ * v ∈ evenBicyclicSubmonoid
  rw [mem_evenBicyclicSubmonoid_iff]
  have hprod : u * ⟨1, 2⟩ * v = ⟨0, 2⟩ := by
    ext <;> simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right] <;> omega
  rw [hprod]
  exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩

/-- **Example 1 (second relation)**: `x` is `evenBicyclicSubmonoid`-related to `y`. -/
theorem evenBicyclic_rel_p_q :
    mRel (evenBicyclicSubmonoid : Set BicyclicMonoid) BicyclicMonoid.p BicyclicMonoid.q := by
  rw [mRel_iff]
  intro u v huv
  have huv' := (bicyclic_mul_eq_one_iff (u * BicyclicMonoid.p) v).mp huv
  simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right,
    BicyclicMonoid.p_left, BicyclicMonoid.p_right] at huv'
  change u * BicyclicMonoid.q * v ∈ evenBicyclicSubmonoid
  rw [mem_evenBicyclicSubmonoid_iff]
  have hprod : u * BicyclicMonoid.q * v = ⟨2, 0⟩ := by
    ext <;> simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right,
      BicyclicMonoid.q_left, BicyclicMonoid.q_right] <;> omega
  rw [hprod]
  exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩

/-- **Example 1 (failure on the product)**: `y * x` is not `evenBicyclicSubmonoid`-related to
`y^2 * x^2`, since `x * (y * x) * y = 1` whereas
`x * (y^2 * x^2) * y = y * x ∉ evenBicyclicSubmonoid`. -/
theorem not_evenBicyclic_rel_qp_q2p2 :
    ¬ mRel (evenBicyclicSubmonoid : Set BicyclicMonoid)
      (BicyclicMonoid.q * BicyclicMonoid.p)
      (BicyclicMonoid.q ^ 2 * BicyclicMonoid.p ^ 2) := by
  intro hrel
  have hqp : BicyclicMonoid.q * BicyclicMonoid.p = ⟨1, 1⟩ := by
    simpa only [pow_one] using BicyclicMonoid.q_pow_mul_p_pow 1 1
  have hq2p2 : BicyclicMonoid.q ^ 2 * BicyclicMonoid.p ^ 2 = ⟨2, 2⟩ :=
    BicyclicMonoid.q_pow_mul_p_pow 2 2
  rw [hqp, hq2p2] at hrel
  have hbad := (mRel_iff.mp hrel) BicyclicMonoid.p BicyclicMonoid.q (by
    ext <;> simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right,
      BicyclicMonoid.p_left, BicyclicMonoid.p_right,
      BicyclicMonoid.q_left, BicyclicMonoid.q_right,
      BicyclicMonoid.one_left, BicyclicMonoid.one_right] <;> omega)
  have hval : BicyclicMonoid.p * (⟨2, 2⟩ : BicyclicMonoid) * BicyclicMonoid.q = ⟨1, 1⟩ := by
    ext <;> simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right,
      BicyclicMonoid.p_left, BicyclicMonoid.p_right,
      BicyclicMonoid.q_left, BicyclicMonoid.q_right] <;> omega
  change BicyclicMonoid.p * (⟨2, 2⟩ : BicyclicMonoid) * BicyclicMonoid.q ∈
    evenBicyclicSubmonoid at hbad
  rw [hval, mem_evenBicyclicSubmonoid_iff] at hbad
  exact Nat.not_even_one hbad.1

/-- **Example 1 (failure of multiplication compatibility)**: `R_M` for `M = evenBicyclicSubmonoid`
is not multiplication-compatible (`x * (y^2 x) = y x` and `y * (y x^2) = y^2 x^2` fail `R_M`), hence
not a semi-congruence or internal relation. -/
theorem not_isSemiCongruence_mRel_evenBicyclic :
    ¬ IsMulCompatible (mRel (evenBicyclicSubmonoid : Set BicyclicMonoid)) ∧
      ¬ IsMonoidInternalRel (mRel (evenBicyclicSubmonoid : Set BicyclicMonoid)) ∧
      ¬ IsSemiCongruence (mRel (evenBicyclicSubmonoid : Set BicyclicMonoid)) := by
  have hnotmul : ¬ IsMulCompatible (mRel (evenBicyclicSubmonoid : Set BicyclicMonoid)) := by
    intro hmul
    have hprod := (isMulCompatible_iff.mp hmul) evenBicyclic_rel_p_q evenBicyclic_rel_q2p_qp2
    have hq2p : BicyclicMonoid.q ^ 2 * BicyclicMonoid.p = ⟨2, 1⟩ := by
      simpa only [pow_one] using BicyclicMonoid.q_pow_mul_p_pow 2 1
    have hqp2 : BicyclicMonoid.q * BicyclicMonoid.p ^ 2 = ⟨1, 2⟩ := by
      simpa only [pow_one] using BicyclicMonoid.q_pow_mul_p_pow 1 2
    rw [hq2p, hqp2] at hprod
    have hbad := (mRel_iff.mp hprod) BicyclicMonoid.p BicyclicMonoid.q (by
      ext <;> simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right,
        BicyclicMonoid.p_left, BicyclicMonoid.p_right,
        BicyclicMonoid.q_left, BicyclicMonoid.q_right,
        BicyclicMonoid.one_left, BicyclicMonoid.one_right] <;> omega)
    have hval : BicyclicMonoid.p * (BicyclicMonoid.q * ⟨1, 2⟩) * BicyclicMonoid.q = ⟨1, 1⟩ := by
      ext <;> simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right,
        BicyclicMonoid.p_left, BicyclicMonoid.p_right,
        BicyclicMonoid.q_left, BicyclicMonoid.q_right] <;> omega
    change BicyclicMonoid.p * (BicyclicMonoid.q * ⟨1, 2⟩) * BicyclicMonoid.q ∈
      evenBicyclicSubmonoid at hbad
    rw [hval, mem_evenBicyclicSubmonoid_iff] at hbad
    exact Nat.not_even_one hbad.1
  exact ⟨hnotmul, fun hi ↦ hnotmul hi.mul, fun hs ↦ hnotmul hs.internal.mul⟩

/-- Transported Example 1 on `PresentedBicyclic`: `evenBicyclicSubmonoid` pulled back along
`bicyclicPresentedMulEquiv` has non-internal `R_M`. -/
theorem not_isMonoidInternalRel_mRel_presentedEvenBicyclic :
    let M : Submonoid PresentedBicyclic :=
      evenBicyclicSubmonoid.comap bicyclicPresentedMulEquiv.toMonoidHom
    ¬ IsMonoidInternalRel (mRel (M : Set PresentedBicyclic)) := by
  intro M hInt
  refine not_isSemiCongruence_mRel_evenBicyclic.2.1 ?_
  refine isMonoidInternalRel_iff.mpr ⟨mRel_iff.mpr fun x y hxy ↦ ?_,
    isMulCompatible_iff.mpr fun a b a' b' hab ha'b' ↦ mRel_iff.mpr fun x y hxy ↦ ?_⟩
  · rw [mul_one] at hxy ⊢
    rw [hxy]
    exact evenBicyclicSubmonoid.one_mem
  · let e := bicyclicPresentedMulEquiv
    have hm : IsMulCompatible (mRel (M : Set PresentedBicyclic)) := hInt.mul
    have lift_rel : ∀ u v : BicyclicMonoid,
        mRel (evenBicyclicSubmonoid : Set BicyclicMonoid) u v →
          mRel (M : Set PresentedBicyclic) (e.symm u) (e.symm v) := by
      intro u v huv
      refine mRel_iff.mpr fun w₁ w₂ hw ↦ ?_
      have hw' : e w₁ * u * e w₂ = 1 := by
        have := congrArg e hw
        simpa only [map_mul, map_one, MulEquiv.apply_symm_apply] using this
      have hmem := (mRel_iff.mp huv) (e w₁) (e w₂) hw'
      change e (w₁ * e.symm v * w₂) ∈ evenBicyclicSubmonoid
      simpa only [SetLike.mem_coe, map_mul, MulEquiv.apply_symm_apply] using hmem
    have hprod := (isMulCompatible_iff.mp hm) (lift_rel a b hab) (lift_rel a' b' ha'b')
    have hxy' : e.symm x * (e.symm a * e.symm a') * e.symm y = 1 := by
      apply e.injective
      simpa only [map_mul, map_one, MulEquiv.apply_symm_apply] using hxy
    have hres := (mRel_iff.mp hprod) (e.symm x) (e.symm y) hxy'
    change e (e.symm x * (e.symm b * e.symm b') * e.symm y) ∈ evenBicyclicSubmonoid at hres
    simpa only [SetLike.mem_coe, map_mul, MulEquiv.apply_symm_apply] using hres

end BicyclicPresentationAndExample1

section EndomorphismExamplesAndExample2

/-- For any infinite type `X`, `Function.End X` is not Dedekind finite. -/
theorem not_isDedekindFinite_end_of_infinite (X : Type*) [Infinite X] :
    ¬ IsDedekindFiniteMonoid (Function.End X) := by
  classical
  intro _
  let e : ℕ ↪ X := Infinite.natEmbedding X
  let g : Function.End X := fun x ↦
    if h : ∃ n : ℕ, e n = x then e (Classical.choose h + 1) else x
  have hg_inj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha hb hb
    · have hna : Classical.choose ha = Classical.choose hb := by
        have := e.injective hab
        omega
      rw [← Classical.choose_spec ha, ← Classical.choose_spec hb, hna]
    · exfalso
      apply hb
      exact ⟨Classical.choose ha + 1, hab⟩
    · exfalso
      apply ha
      exact ⟨Classical.choose hb + 1, hab.symm⟩
    · exact hab
  have hg_not_surj : ¬ Function.Surjective g := by
    intro hsurj
    obtain ⟨a, ha⟩ := hsurj (e 0)
    dsimp only [g] at ha
    split_ifs at ha with h
    · have h0 := e.injective ha
      omega
    · exact h ⟨0, ha.symm⟩
  have hf_exists : ∃ f : Function.End X, f * g = 1 := by
    refine ⟨Function.invFun g, funext fun x ↦ ?_⟩
    exact Function.leftInverse_invFun hg_inj x
  obtain ⟨f, hfg⟩ := hf_exists
  have hgf : g * f = 1 := mul_eq_one_symm hfg
  exact hg_not_surj fun y ↦ ⟨f y, congrFun hgf y⟩

/-- General criterion on a countable infinite set (via `φ : α ≃ ℕ`): if `a` has infinite range,
`a ≠ b`, and `c : α` avoids `{m (φ.symm 0) | m ∈ M}`, then `¬ mRel M a b`. -/
theorem not_mRel_end_of_infinite_range {α : Type*} (φ : α ≃ ℕ)
    (M : Set (Function.End α)) {a b : Function.End α}
    (hInf : (Set.range a).Infinite) (hne : a ≠ b)
    (c : α) (hc : ∀ m ∈ M, m (φ.symm 0) ≠ c) : ¬ mRel M a b := by
  classical
  intro hrel
  have hz : ∃ z : α, a z ≠ b z := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨z, hz⟩ := hz
  let S : Set α := Set.range a \ {a z, b z}
  have hS : S.Infinite := hInf.sdiff ((Set.finite_singleton (b z)).insert (a z))
  let e : ℕ ↪ S := hS.natEmbedding
  let g : ℕ → α := fun n ↦ Classical.choose (e n).2.1
  have hg : ∀ n : ℕ, a (g n) = (e n : α) := fun n ↦ Classical.choose_spec (e n).2.1
  let y : Function.End α := fun w ↦
    match φ w with
    | 0 => z
    | n + 1 => g n
  have hay_inj : Function.Injective (fun w ↦ a (y w)) := by
    intro w₁ w₂ hw
    dsimp only [y] at hw
    cases h₁ : φ w₁ with
    | zero =>
      rw [h₁] at hw
      cases h₂ : φ w₂ with
      | zero => exact φ.injective (h₁.trans h₂.symm)
      | succ n₂ =>
        rw [h₂, hg n₂] at hw
        exfalso
        exact (e n₂).2.2 (by rw [← hw]; exact Set.mem_insert _ _)
    | succ n₁ =>
      rw [h₁, hg n₁] at hw
      cases h₂ : φ w₂ with
      | zero =>
        rw [h₂] at hw
        exfalso
        exact (e n₁).2.2 (by rw [hw]; exact Set.mem_insert _ _)
      | succ n₂ =>
        rw [h₂, hg n₂] at hw
        have heq : n₁ = n₂ := e.injective (Subtype.ext hw)
        exact φ.injective (by rw [h₁, h₂, heq])
  have hbz_not_range : b z ∉ Set.range (fun w ↦ a (y w)) := by
    rintro ⟨w, hw⟩
    dsimp only [y] at hw
    cases h : φ w with
    | zero =>
      rw [h] at hw
      exact hz hw
    | succ n =>
      rw [h, hg n] at hw
      exact (e n).2.2 (by rw [hw]; exact Set.mem_insert_of_mem _ rfl)
  let x : Function.End α := fun v ↦
    if h : ∃ w : α, a (y w) = v then Classical.choose h else c
  have hxy : x * a * y = 1 := funext fun w ↦ by
    change x (a (y w)) = w
    have hmem : ∃ w' : α, a (y w') = a (y w) := ⟨w, rfl⟩
    dsimp only [x]
    split_ifs
    exact hay_inj (Classical.choose_spec hmem)
  have hmemM : x * b * y ∈ M := (mRel_iff.mp hrel) x y hxy
  have hval : (x * b * y) (φ.symm 0) = c := by
    change x (b (y (φ.symm 0))) = c
    have hy0 : y (φ.symm 0) = z := by
      dsimp only [y]
      rw [Equiv.apply_symm_apply]
    rw [hy0]
    dsimp only [x]
    split_ifs with h'
    · exact absurd h' hbz_not_range
    · rfl
  exact hc (x * b * y) hmemM hval

/-- Characterization of `mRel ⊥` on `Function.End α` when `α ≃ ℕ`: `a R_⊥ b` iff `a` has finite
range or `a = b`. -/
theorem mRel_end_bot_iff {α : Type*} (φ : α ≃ ℕ) (a b : Function.End α) :
    mRel ((⊥ : Submonoid (Function.End α)) : Set (Function.End α)) a b ↔
      (Set.range a).Finite ∨ a = b := by
  constructor
  · intro hrel
    by_cases hfin : (Set.range a).Finite
    · exact Or.inl hfin
    · right
      by_contra hne
      have hInf : (Set.range a).Infinite := hfin
      exact not_mRel_end_of_infinite_range φ _ hInf hne (φ.symm 1) (fun m hm ↦ by
        rw [SetLike.mem_coe, Submonoid.mem_bot] at hm
        subst hm
        intro h
        change φ.symm 0 = φ.symm 1 at h
        have h' := congrArg φ h
        simp only [Equiv.apply_symm_apply] at h'
        exact absurd h' Nat.zero_ne_one) hrel
  · rintro (hfin | rfl)
    · rw [mRel_iff]
      intro x y hxy
      exfalso
      have hinj : Function.Injective (fun w ↦ a (y w)) := fun w₁ w₂ hw ↦ by
        have h1 : x (a (y w₁)) = w₁ := congrFun hxy w₁
        have h2 : x (a (y w₂)) = w₂ := congrFun hxy w₂
        rw [← h1, ← h2]
        exact congrArg x hw
      have : Infinite α := Infinite.of_injective φ.symm φ.symm.injective
      have hInf : (Set.range (fun w ↦ a (y w))).Infinite := Set.infinite_range_of_injective hinj
      exact hInf (hfin.subset (by rintro _ ⟨w, rfl⟩; exact ⟨y w, rfl⟩))
    · exact (isRefl_mRel_iff _).mpr (⊥ : Submonoid (Function.End α)).one_mem _

/-- **Example 2**: The doubling endomorphism `u(x) = 2 * x` on `ℕ+`. -/
def doublingEnd : Function.End ℕ+ := fun x ↦ ⟨2 * (x : ℕ), Nat.mul_pos (by decide) x.pos⟩

/-- **Example 2**: The submonoid `M = {u^n | n ∈ ℕ}` generated by `doublingEnd` in
`Function.End ℕ+`. -/
def doublingSubmonoid : Submonoid (Function.End ℕ+) :=
  Submonoid.powers doublingEnd

/-- Explicit power formula for `doublingEnd ^ n`. -/
@[simp, grind =]
theorem doublingEnd_pow_apply (n : ℕ) (x : ℕ+) :
    ((doublingEnd ^ n : Function.End ℕ+) x : ℕ) = 2 ^ n * (x : ℕ) := by
  induction n generalizing x with
  | zero => simp only [pow_zero, one_mul]; rfl
  | succ n ih =>
    rw [pow_succ']
    change 2 * (((doublingEnd ^ n) x : ℕ+) : ℕ) = 2 ^ (n + 1) * (x : ℕ)
    rw [ih x, pow_succ', mul_assoc]

/-- Membership in `doublingSubmonoid`: `f ∈ M` iff `f = doublingEnd ^ n` for some `n : ℕ`. -/
theorem mem_doublingSubmonoid_iff {f : Function.End ℕ+} :
    f ∈ doublingSubmonoid ↔ ∃ n : ℕ, doublingEnd ^ n = f :=
  Submonoid.mem_powers_iff f doublingEnd

/-- **Example 2 (paper witness)**: In `(Function.End ℕ+, doublingSubmonoid)`, taking `g(x) = x + 1`
and `f(x) = x - 1` (`f(1) = 1`), we have `f * g = 1` while `f * u^n * g ∉ M` for all `n > 0`;
hence `[1]_{R_M} = {1} ≠ M`. -/
theorem zeroClass_mRel_doublingSubmonoid_eq :
    zeroClass (mRel (doublingSubmonoid : Set (Function.End ℕ+))) = {1} := by
  let g : Function.End ℕ+ := fun x ↦ ⟨(x : ℕ) + 1, Nat.succ_pos _⟩
  let f : Function.End ℕ+ := fun x ↦
    ⟨if 1 < (x : ℕ) then (x : ℕ) - 1 else 1, by
      have hx := x.pos
      split_ifs <;> omega⟩
  have hfg : f * g = 1 := funext fun x ↦ Subtype.ext <| by
    change (if 1 < (x : ℕ) + 1 then (x : ℕ) + 1 - 1 else 1) = (x : ℕ)
    have hx := x.pos
    split_ifs <;> omega
  refine Set.Subset.antisymm (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · have hmM : m ∈ doublingSubmonoid := zeroClass_mRel_subset hm
    obtain ⟨n, rfl⟩ := mem_doublingSubmonoid_iff.mp hmM
    cases n with
    | zero => simp only [pow_zero, Set.mem_singleton_iff]
    | succ n =>
      exfalso
      have hbad : f * doublingEnd ^ (n + 1) * g ∈ doublingSubmonoid :=
        (mRel_iff.mp (mem_zeroClass_iff.mp hm)) f g hfg
      obtain ⟨k, hk⟩ := mem_doublingSubmonoid_iff.mp hbad
      have hval1 := congrArg (fun h : Function.End ℕ+ ↦ (h 1 : ℕ)) hk
      rw [doublingEnd_pow_apply, PNat.one_coe, mul_one] at hval1
      have hg1 : (g 1 : ℕ) = 2 := rfl
      have hpow_g1 : ((doublingEnd ^ (n + 1)) (g 1) : ℕ) = 2 ^ (n + 1) * 2 := by
        rw [doublingEnd_pow_apply, hg1]
      have hrhs : ((f * doublingEnd ^ (n + 1) * g) 1 : ℕ) = 2 ^ (n + 1) * 2 - 1 := by
        change (if 1 < ((doublingEnd ^ (n + 1)) (g 1) : ℕ) then
          ((doublingEnd ^ (n + 1)) (g 1) : ℕ) - 1 else 1) = 2 ^ (n + 1) * 2 - 1
        rw [hpow_g1]
        have hpow : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
        have hpos : 1 < 2 ^ (n + 1) * 2 := by omega
        simp only [hpos, ↓reduceIte]
      rw [hrhs] at hval1
      have hpow_ge : 4 ≤ 2 ^ (n + 1) * 2 := by
        have : 2 ≤ 2 ^ (n + 1) := by
          calc
            2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hmod : (2 ^ k) % 2 = (2 ^ (n + 1) * 2 - 1) % 2 := by rw [hval1]
      cases k with
      | zero =>
        simp only [pow_zero] at hval1
        omega
      | succ k =>
        rw [pow_succ', Nat.mul_mod_right] at hmod
        omega
  · rw [Set.mem_singleton_iff] at hm
    subst hm
    exact mem_zeroClass_iff.mpr (((isRefl_mRel_iff _).mpr doublingSubmonoid.one_mem) 1)

/-- `doublingSubmonoid` fails condition `(R)`, hence `doublingSubmonoid ≠ [1]_{R_M}`. -/
theorem not_conditionR_doublingSubmonoid : ¬ ConditionR doublingSubmonoid := fun hR ↦ by
  have hEq := (zeroClass_mRel_eq_iff_conditionR doublingSubmonoid).mpr hR
  rw [zeroClass_mRel_doublingSubmonoid_eq] at hEq
  have hmem : doublingEnd ∈ (doublingSubmonoid : Set (Function.End ℕ+)) :=
    ⟨1, by simp only [pow_one]⟩
  rw [hEq, Set.mem_singleton_iff] at hmem
  have h1 := congrArg (fun f : Function.End ℕ+ ↦ (f 1 : ℕ)) hmem
  change 2 * 1 = 1 at h1
  omega

/-- **Formalization note 2 (full characterization of `R_M` in Example 2)**: in `Function.End ℕ+`
with `M = doublingSubmonoid`, `a R_M b` holds iff `Set.range a` is finite or `a = b`. Thus `R_M` IS
a semi-congruence (`IsSemiCongruence (mRel M)`), even though `[1]_{R_M} ≠ M`. -/
theorem mRel_doublingSubmonoid_iff (a b : Function.End ℕ+) :
    mRel (doublingSubmonoid : Set (Function.End ℕ+)) a b ↔ (Set.range a).Finite ∨ a = b := by
  constructor
  · intro hrel
    by_cases hfin : (Set.range a).Finite
    · exact Or.inl hfin
    · right
      by_contra hne
      have hInf : (Set.range a).Infinite := hfin
      exact not_mRel_end_of_infinite_range Equiv.pnatEquivNat _ hInf hne ⟨3, by omega⟩
        (fun m hm ↦ by
          obtain ⟨n, rfl⟩ := mem_doublingSubmonoid_iff.mp hm
          intro h
          have hval := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h
          have h0 : Equiv.pnatEquivNat.symm 0 = 1 := rfl
          rw [h0, doublingEnd_pow_apply] at hval
          simp only [PNat.val_ofNat, mul_one, PNat.mk_coe] at hval
          have : 2 ^ n % 2 = 3 % 2 := by rw [hval]
          cases n with
          | zero => simp at hval
          | succ k => rw [pow_succ', Nat.mul_mod_right] at this; omega) hrel
  · rintro (hfin | rfl)
    · rw [mRel_iff]
      intro x y hxy
      exfalso
      have hinj : Function.Injective (fun w ↦ a (y w)) := fun w₁ w₂ hw ↦ by
        have h1 : x (a (y w₁)) = w₁ := congrFun hxy w₁
        have h2 : x (a (y w₂)) = w₂ := congrFun hxy w₂
        rw [← h1, ← h2]
        exact congrArg x hw
      have hInf : (Set.range (fun w ↦ a (y w))).Infinite := Set.infinite_range_of_injective hinj
      exact hInf (hfin.subset (by rintro _ ⟨w, rfl⟩; exact ⟨y w, rfl⟩))
    · exact (isRefl_mRel_iff _).mpr doublingSubmonoid.one_mem _

/-- **Formalization note 2**: In Example 2 (`Function.End ℕ+`, `doublingSubmonoid`), `R_M` IS a
semi-congruence (and even an internal preorder), contrary to the claim at `main.tex:226, 287`. -/
theorem isSemiCongruence_mRel_doublingSubmonoid :
    IsSemiCongruence (mRel (doublingSubmonoid : Set (Function.End ℕ+))) := by
  refine (isSemiCongruence_mRel_iff doublingSubmonoid.one_mem).mpr ?_
  refine isMulCompatible_iff.mpr fun a b a' b' hab ha'b' ↦ ?_
  rw [mRel_doublingSubmonoid_iff] at hab ha'b' ⊢
  rcases hab with ha | rfl
  · left
    exact ha.subset (by rintro _ ⟨w, rfl⟩; exact ⟨a' w, rfl⟩)
  · rcases ha'b' with ha' | rfl
    · left
      refine (ha'.image (a : ℕ+ → ℕ+)).subset ?_
      rintro _ ⟨w, rfl⟩
      exact ⟨a' w, ⟨w, rfl⟩, rfl⟩
    · right; rfl

/-- **Example I(ii)** (`main.tex:288`): `(Function.End ℕ, ⊥)` belongs to `𝒞₁` (its `R_⊥` is a
semi-congruence) yet does not satisfy condition `(*)`, so it does not belong to `𝒞₂`. -/
theorem endNat_bot_not_conditionStar :
    IsSemiCongruence (mRel ((⊥ : Submonoid (Function.End ℕ)) : Set (Function.End ℕ))) ∧
      ¬ ConditionStar (⊥ : Submonoid (Function.End ℕ)) := by
  refine ⟨isSemiCongruence_mRel_bot, fun hStar ↦ ?_⟩
  let x : Function.End ℕ := Nat.pred
  let y : Function.End ℕ := Nat.succ
  let s : Function.End ℕ := fun n ↦ if n = 0 then 0 else n + 1
  let t : Function.End ℕ := fun n ↦ if n = 0 then 1 else n - 1
  have hxy : x * y = 1 := funext fun n ↦ Nat.pred_succ n
  have hxs : x * s ∈ (⊥ : Submonoid (Function.End ℕ)) := by
    rw [Submonoid.mem_bot]
    refine funext fun n ↦ ?_
    change x (s n) = n
    cases n <;> simp [x, s]
  have hty : t * y ∈ (⊥ : Submonoid (Function.End ℕ)) := by
    rw [Submonoid.mem_bot]
    refine funext fun n ↦ ?_
    change t (y n) = n
    simp [y, t]
  have hts := (conditionStar_iff.mp hStar) x y s t hxy hxs hty
  rw [Submonoid.mem_bot] at hts
  have h0 := congrFun hts 0
  change t (s 0) = 0 at h0
  simp [s, t] at h0

/-- **Example I(i)** (`main.tex:289`): `(Function.End ℕ, ⊤)` satisfies condition `(*)` (so it
belongs to `𝒞₂`), yet `Function.End ℕ` is not Dedekind finite (so it is not in `𝒞₃`). -/
theorem endNat_top_conditionStar :
    ConditionStar (⊤ : Submonoid (Function.End ℕ)) ∧ ¬ IsDedekindFiniteMonoid (Function.End ℕ) :=
  ⟨conditionStar_iff.mpr fun _ _ _ _ _ _ _ ↦ Submonoid.mem_top _,
    not_isDedekindFinite_end_of_infinite ℕ⟩

end EndomorphismExamplesAndExample2

section S3NonNormalSubgroup

/-- The 2-element non-normal subgroup `⟨(0 1)⟩` of `Equiv.Perm (Fin 3)`. -/
def s3SwapSubgroup : Subgroup (Equiv.Perm (Fin 3)) :=
  Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)

/-- `s3SwapSubgroup` is not normal in `Equiv.Perm (Fin 3)`, hence fails condition `(R)` and
`[1]_{R_M} ≠ M`, even though `R_M` is an internal equivalence relation (congruence) on
`Equiv.Perm (Fin 3)`. -/
theorem not_conditionR_s3SwapSubgroup :
    IsInternalEquivalence (mRel (s3SwapSubgroup : Set (Equiv.Perm (Fin 3)))) ∧
      ¬ ConditionR s3SwapSubgroup.toSubmonoid ∧
      (s3SwapSubgroup.toSubmonoid : Set (Equiv.Perm (Fin 3))) ≠
        zeroClass (mRel (s3SwapSubgroup : Set (Equiv.Perm (Fin 3)))) := by
  have hInt := mRel_subgroup_isInternalEquivalence s3SwapSubgroup
  have hNotNorm : ¬ s3SwapSubgroup.Normal := by
    intro hN
    have hconj : Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 *
        (Equiv.swap (1 : Fin 3) 2)⁻¹ ∈ s3SwapSubgroup :=
      hN.conj_mem _ (Subgroup.mem_zpowers _) (Equiv.swap 1 2)
    have hmem : ∀ σ ∈ s3SwapSubgroup, σ 2 = 2 := by
      rintro σ ⟨k, rfl⟩
      dsimp only
      have hfix : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
      have hpow : ∀ n : ℕ, (Equiv.swap (0 : Fin 3) 1 ^ n) 2 = 2 := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ, Equiv.Perm.mul_apply, hfix, ih]
      cases k with
      | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow n
      | negSucc n =>
        rw [zpow_negSucc, Equiv.Perm.inv_eq_iff_eq]
        exact (hpow (n + 1)).symm
    have h2 := hmem _ hconj
    have hcalc : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 *
        (Equiv.swap (1 : Fin 3) 2)⁻¹) 2 = 0 := by decide
    rw [hcalc] at h2
    exact absurd h2 (by decide)
  have hNotR : ¬ ConditionR s3SwapSubgroup.toSubmonoid :=
    fun hR ↦ hNotNorm ((conditionR_subgroup_iff_normal s3SwapSubgroup).mp hR)
  exact ⟨hInt, hNotR, fun hEq ↦ hNotR ((zeroClass_mRel_eq_iff_conditionR _).mp hEq)⟩

end S3NonNormalSubgroup

end Papers.arxiv_2602_14015
