module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vivek Bhabani Lama, "On Reversible Rings,
Their Generalization and Quasi-Idempotent Elements", arXiv:2610.06200 (v1),
https://arxiv.org/abs/2610.06200. Original paper copyright (c) 2026 Vivek Bhabani Lama, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.RingTheory.Nilpotent.ReducedHierarchy
public import Papers.arxiv_2610_06200.QuasiIdempotent

/-!
# Quasi-Idempotent Characterizations of Semicommutative Rings and i-Domains

This module formalizes the quasi-idempotent characterizations of semicommutative rings and
i-domains in unital associative rings (not assumed commutative) following Section 2 of
Vivek Bhabani Lama, *On Reversible Rings, Their Generalization and Quasi-Idempotent Elements*
(`arXiv:2610.06200v1`), reusing `Ring.IsSemicommutative` from
`PaperLib.RingTheory.Nilpotent.ReducedHierarchy`, `Ring.IsQuasiIdempotentElem` from
`Papers.arxiv_2610_06200.QuasiIdempotent`, and `TwoSidedIdeal.span` from Mathlib. Alongside the
general characterizations, we establish isomorphism invariance and domain inclusion for
`Ring.IsIDomain`, together with concrete non-commutative, zero-divisor, and negative witnesses on
`Quaternion ℤ`, `ZMod 4`, `ℤ × ℤ`, and `ℤ`.

## Main declarations

* `Ring.IsSemicommutative.sub_mul_center_unit_eq_zero`,
  `Ring.isSemicommutative_iff_sub_mul_center_unit_eq_zero`,
  `Ring.isSemicommutative_iff_exists_center_unit_sub_mul_eq_zero`: characterizations of
  semicommutative rings via `(k - a * b) * a * r * b * (k - a * b) = 0` for central units `k`
  witnessing `(a * b) ^ 2 = k * (a * b)`.
* `Ring.isSemicommutative_iff_one_sub_mul_eq_zero`,
  `Ring.not_isSemicommutative_iff_sub_mul_eq_zero_int`: idempotent characterization of
  semicommutative rings via `(1 - a * b) * a * r * b * (1 - a * b) = 0`, together with a witness on
  `ℤ` showing that an arbitrary central unit `k` cannot replace `1` for idempotent products.
* `Ring.IsIDomain`, `Ring.isIDomain_iff`, `RingEquiv.isIDomain_iff`,
  `Ring.instIsIDomainOfNoZeroDivisors`: the i-domain class (principal two-sided ideal comparability
  on idempotent products), ring-equivalence transfer, and the instance showing that every domain
  (commutative or non-commutative) is an i-domain.
* `Ring.IsIDomain.mem_span_or_mem_span_of_isQuasiIdempotentElem_mul`,
  `Ring.isIDomain_iff_isQuasiIdempotentElem_mul`: equivalence of the i-domain property on
  idempotent products and on quasi-idempotent products.
* `Quaternion.isIDomain_and_not_comm_int`, `ZMod.isIDomain_four`,
  `ZMod.isIDomain_and_not_noZeroDivisors_four`, `Prod.not_isIDomain_int`: non-commutative i-domain
  witness `Quaternion ℤ`, commutative i-domain with zero divisors `ZMod 4`, and non-i-domain
  witness `ℤ × ℤ`.

## Source correspondence

* `main.tex` (`arXiv:2610.06200v1`, Section 2, ,
  lines 274–275 and 355–387):
  * Definition 2.9 (lines 357–359) — `Ring.IsSemicommutative` (imported from
    `PaperLib.RingTheory.Nilpotent.ReducedHierarchy`).
  * Theorem 2.10 (, lines 360–365) —
    `Ring.IsSemicommutative.sub_mul_center_unit_eq_zero`,
    `Ring.isSemicommutative_iff_sub_mul_center_unit_eq_zero`,
    `Ring.isSemicommutative_iff_exists_center_unit_sub_mul_eq_zero`.
  * Corollary 2.11 (lines 368–373, citing Saad–Zailaee 2026 Theorem 1) —
    `Ring.isSemicommutative_iff_one_sub_mul_eq_zero`,
    `Ring.not_isSemicommutative_iff_sub_mul_eq_zero_int`.
  * Definition 2.12 (lines 377–379) — `Ring.IsIDomain`, `Ring.isIDomain_iff`,
    `RingEquiv.isIDomain_iff`, `Ring.instIsIDomainOfNoZeroDivisors`.
  * Theorem 2.13 (lines 381–387) —
    `Ring.IsIDomain.mem_span_or_mem_span_of_isQuasiIdempotentElem_mul`,
    `Ring.isIDomain_iff_isQuasiIdempotentElem_mul`, accompanied by concrete witnesses
    `Quaternion.isIDomain_and_not_comm_int`, `ZMod.isIDomain_four`,
    `ZMod.isIDomain_and_not_noZeroDivisors_four`, and `Prod.not_isIDomain_int`.

## Formalization Notes

In Corollary 2.11 (`main.tex`, line 369, citing Saad–Zailaee 2026 Theorem 1), the displayed
identity writes `(k - ab) a R b (k - ab) = 0` with an unbound symbol `k`, whereas the accompanying
proof (`main.tex`, line 372) specifies setting `k = 1` in . Accordingly,
`Ring.isSemicommutative_iff_one_sub_mul_eq_zero` formalizes the `k = 1` specialization
`(1 - a * b) * a * r * b * (1 - a * b) = 0` for idempotent products `a * b`, and
`Ring.not_isSemicommutative_iff_sub_mul_eq_zero_int` records that the literal expression with an
arbitrary central unit `k` fails on `ℤ` (for example at `k = -1`, `a = b = r = 1`).
-/

@[expose] public section

/-! ### 1. Quasi-Idempotent and Idempotent Characterizations of Semicommutative Rings -/

namespace Ring

/-- In a semicommutative unital associative ring `R`, if `a b k : R` satisfy
`(a * b) ^ 2 = k * (a * b)`, then `(k - a * b) * a * r * b * (k - a * b) = 0` for every `r : R`. -/
theorem IsSemicommutative.sub_mul_center_unit_eq_zero {R : Type*} [Ring R]
    [Ring.IsSemicommutative R] {a b k : R} (hsq : (a * b) ^ 2 = k * (a * b)) (r : R) :
    (k - a * b) * a * r * b * (k - a * b) = 0 := by
  have hprod : ((k - a * b) * a) * b = 0 := by
    rw [mul_assoc, sub_mul, ← sq, hsq, sub_self]
  rw [Ring.IsSemicommutative.mul_zero_insert hprod r, zero_mul]

/-- A unital associative ring `R` is semicommutative if and only if for all `a b k : R` such that
`k` is a central unit of `R` satisfying `(a * b) ^ 2 = k * (a * b)`, one has
`(k - a * b) * a * r * b * (k - a * b) = 0` for every `r : R`. -/
theorem isSemicommutative_iff_sub_mul_center_unit_eq_zero {R : Type*} [Ring R] :
    Ring.IsSemicommutative R ↔
      ∀ a b k : R, IsUnit k → k ∈ Subring.center R → (a * b) ^ 2 = k * (a * b) →
        ∀ r : R, (k - a * b) * a * r * b * (k - a * b) = 0 := by
  refine ⟨fun hsc a b k _ _ hsq r ↦ ?_, fun h ↦ Ring.isSemicommutative_iff.mpr fun {a b} hab r ↦ ?_⟩
  · have : Ring.IsSemicommutative R := hsc
    exact IsSemicommutative.sub_mul_center_unit_eq_zero hsq r
  · have hsq : (a * b) ^ 2 = 1 * (a * b) := by
      rw [hab, sq, mul_zero, mul_zero]
    simpa only [hab, sub_zero, one_mul, mul_one] using
      h a b 1 isUnit_one (Subring.one_mem (Subring.center R)) hsq r

/-- A unital associative ring `R` is semicommutative if and only if for all `a b : R` whose product
`a * b` is quasi-idempotent, there exists a central unit `k` of `R` with
`(a * b) ^ 2 = k * (a * b)` and `(k - a * b) * a * r * b * (k - a * b) = 0` for every `r : R`. -/
theorem isSemicommutative_iff_exists_center_unit_sub_mul_eq_zero {R : Type*} [Ring R] :
    Ring.IsSemicommutative R ↔
      ∀ a b : R, Ring.IsQuasiIdempotentElem (a * b) →
        ∃ k : R, IsUnit k ∧ k ∈ Subring.center R ∧ (a * b) ^ 2 = k * (a * b) ∧
          ∀ r : R, (k - a * b) * a * r * b * (k - a * b) = 0 := by
  refine ⟨fun hsc a b hab ↦ ?_, fun h ↦ Ring.isSemicommutative_iff.mpr fun {a b} hab r ↦ ?_⟩
  · have : Ring.IsSemicommutative R := hsc
    obtain ⟨k, hk, hkc, hsq⟩ := Ring.isQuasiIdempotentElem_iff.mp hab
    exact ⟨k, hk, hkc, hsq, IsSemicommutative.sub_mul_center_unit_eq_zero hsq⟩
  · obtain ⟨k, hk, _, _, hzero⟩ := h a b (hab ▸ Ring.IsQuasiIdempotentElem.zero)
    have hk0 : k * (a * r * b) * k = 0 := by
      simpa only [hab, sub_zero, mul_assoc] using hzero r
    calc
      a * r * b = (↑hk.unit⁻¹ * k) * (a * r * b) * (k * ↑hk.unit⁻¹) := by
        rw [hk.val_inv_mul, hk.mul_val_inv, one_mul, mul_one]
      _ = ↑hk.unit⁻¹ * (k * (a * r * b) * k) * ↑hk.unit⁻¹ := by
        simp only [mul_assoc]
      _ = 0 := by
        rw [hk0, mul_zero, zero_mul]

/-- A unital associative ring `R` is semicommutative if and only if for all `a b : R` whose product
`a * b` is idempotent, one has `(1 - a * b) * a * r * b * (1 - a * b) = 0` for every `r : R`. -/
theorem isSemicommutative_iff_one_sub_mul_eq_zero {R : Type*} [Ring R] :
    Ring.IsSemicommutative R ↔
      ∀ a b : R, IsIdempotentElem (a * b) →
        ∀ r : R, (1 - a * b) * a * r * b * (1 - a * b) = 0 := by
  refine ⟨fun hsc a b hab r ↦
    isSemicommutative_iff_sub_mul_center_unit_eq_zero.mp hsc a b 1 isUnit_one
      (Subring.one_mem (Subring.center R)) (by rw [sq, hab.eq, one_mul]) r,
    fun h ↦ Ring.isSemicommutative_iff.mpr fun {a b} hab r ↦ by
      simpa only [hab, sub_zero, one_mul, mul_one] using h a b (hab ▸ IsIdempotentElem.zero) r⟩

/-- There exists a central unit `k` of `ℤ` (namely `k = -1`) for which `ℤ` is semicommutative while
`(k - a * b) * a * r * b * (k - a * b) = 0` does not hold for all `a b r : ℤ` with `a * b`
idempotent. -/
theorem not_isSemicommutative_iff_sub_mul_eq_zero_int :
    ∃ k : ℤ, IsUnit k ∧ k ∈ Subring.center ℤ ∧
      ¬ (Ring.IsSemicommutative ℤ ↔
        ∀ a b : ℤ, IsIdempotentElem (a * b) →
          ∀ r : ℤ, (k - a * b) * a * r * b * (k - a * b) = 0) := by
  refine ⟨-1, isUnit_one.neg, Subring.neg_mem _ (Subring.one_mem _), fun hiff ↦ ?_⟩
  have hsc : Ring.IsSemicommutative ℤ := inferInstance
  have hzero := hiff.mp hsc 1 1 (by rw [one_mul]; exact IsIdempotentElem.one) 1
  norm_num at hzero

end Ring

/-! ### 2. i-Domains and Quasi-Idempotent Characterization -/

namespace Ring

/-- A unital associative ring `R` is an *i-domain* (Saad–Zailaee) if for all `a b : R` whose
product `a * b` is an idempotent element of `R`, either `a` belongs to the two-sided ideal
generated by `b` or `b` belongs to the two-sided ideal generated by `a`. -/
class IsIDomain (R : Type*) [Ring R] : Prop where
  /-- Principal two-sided ideal comparability on idempotent products. -/
  mem_span_or_mem_span_of_isIdempotentElem_mul :
    ∀ ⦃a b : R⦄, IsIdempotentElem (a * b) →
      a ∈ TwoSidedIdeal.span ({b} : Set R) ∨ b ∈ TwoSidedIdeal.span ({a} : Set R)

/-- Characterization of `Ring.IsIDomain R`: for all `a b : R` with `a * b` idempotent, either
`a ∈ TwoSidedIdeal.span {b}` or `b ∈ TwoSidedIdeal.span {a}`. -/
@[grind =]
theorem isIDomain_iff {R : Type*} [Ring R] :
    Ring.IsIDomain R ↔
      ∀ ⦃a b : R⦄, IsIdempotentElem (a * b) →
        a ∈ TwoSidedIdeal.span ({b} : Set R) ∨ b ∈ TwoSidedIdeal.span ({a} : Set R) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Every unital associative domain (commutative or non-commutative, i.e., `[Ring R]` with
`[NoZeroDivisors R]`) is an i-domain. -/
instance instIsIDomainOfNoZeroDivisors {R : Type*} [Ring R] [NoZeroDivisors R] :
    Ring.IsIDomain R where
  mem_span_or_mem_span_of_isIdempotentElem_mul {a b} hab := by
    have hzero : (a * b) * (a * b - 1) = 0 := by
      rw [mul_sub, mul_one, hab.eq, sub_self]
    rcases mul_eq_zero.mp hzero with hab0 | hab1
    · rcases mul_eq_zero.mp hab0 with rfl | rfl
      · exact Or.inl (TwoSidedIdeal.span ({b} : Set R)).zero_mem
      · exact Or.inr (TwoSidedIdeal.span ({a} : Set R)).zero_mem
    · have ha_eq : (a * a) * b = a := by
        rw [mul_assoc, sub_eq_zero.mp hab1, mul_one]
      exact Or.inl <| ha_eq ▸ (TwoSidedIdeal.span ({b} : Set R)).mul_mem_left (a * a) b
        (TwoSidedIdeal.subset_span (Set.mem_singleton b))

/-- In an i-domain `R`, if `a b : R` have quasi-idempotent product `a * b`, then either `a`
belongs to the two-sided ideal generated by `b` or `b` belongs to the two-sided ideal generated
by `a`. -/
theorem IsIDomain.mem_span_or_mem_span_of_isQuasiIdempotentElem_mul {R : Type*} [Ring R]
    [Ring.IsIDomain R] {a b : R} (hab : Ring.IsQuasiIdempotentElem (a * b)) :
    a ∈ TwoSidedIdeal.span ({b} : Set R) ∨ b ∈ TwoSidedIdeal.span ({a} : Set R) := by
  obtain ⟨u, _, _, _, hidem, _⟩ := hab.exists_unit_isIdempotentElem_mul
  rcases IsIDomain.mem_span_or_mem_span_of_isIdempotentElem_mul hidem with ha' | hb'
  · have hua : (u : R) * ((↑u⁻¹ : R) * a) ∈ TwoSidedIdeal.span ({b} : Set R) :=
      (TwoSidedIdeal.span ({b} : Set R)).mul_mem_left (u : R) _ ha'
    rw [← mul_assoc, Units.mul_inv, one_mul] at hua
    exact Or.inl hua
  · have ha_mem : (↑u⁻¹ : R) * a ∈ TwoSidedIdeal.span ({a} : Set R) :=
      (TwoSidedIdeal.span ({a} : Set R)).mul_mem_left (↑u⁻¹ : R) a
        (TwoSidedIdeal.subset_span (Set.mem_singleton a))
    exact Or.inr (TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem) hb')

/-- A unital associative ring `R` is an i-domain if and only if for all `a b : R` whose product
`a * b` is quasi-idempotent, either `a` belongs to the two-sided ideal generated by `b` or `b`
belongs to the two-sided ideal generated by `a`. -/
theorem isIDomain_iff_isQuasiIdempotentElem_mul {R : Type*} [Ring R] :
    Ring.IsIDomain R ↔
      ∀ a b : R, Ring.IsQuasiIdempotentElem (a * b) →
        a ∈ TwoSidedIdeal.span ({b} : Set R) ∨ b ∈ TwoSidedIdeal.span ({a} : Set R) :=
  ⟨fun h a b hab ↦ @IsIDomain.mem_span_or_mem_span_of_isQuasiIdempotentElem_mul R _ h a b hab,
    fun h ↦ ⟨fun {a b} hab ↦ h a b hab.isQuasiIdempotentElem⟩⟩

end Ring

section EquivTransfer

private theorem mem_span_singleton_map {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) {x y : R}
    (hx : x ∈ TwoSidedIdeal.span ({y} : Set R)) :
    e x ∈ TwoSidedIdeal.span ({e y} : Set S) := by
  rw [TwoSidedIdeal.mem_span_iff] at hx ⊢
  intro J hJ
  exact (TwoSidedIdeal.mem_comap e).mp <| hx (J.comap e) <|
    Set.singleton_subset_iff.mpr ((TwoSidedIdeal.mem_comap e).mpr (hJ (Set.mem_singleton (e y))))

private theorem isIDomain_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (hS : Ring.IsIDomain S) : Ring.IsIDomain R where
  mem_span_or_mem_span_of_isIdempotentElem_mul {a b} hab := by
    have habS : IsIdempotentElem (e a * e b) :=
      isIdempotentElem_iff.mpr (by rw [← map_mul, ← map_mul, hab.eq])
    rcases hS.mem_span_or_mem_span_of_isIdempotentElem_mul habS with ha | hb
    · have ha' := mem_span_singleton_map e.symm ha
      rw [e.symm_apply_apply, e.symm_apply_apply] at ha'
      exact Or.inl ha'
    · have hb' := mem_span_singleton_map e.symm hb
      rw [e.symm_apply_apply, e.symm_apply_apply] at hb'
      exact Or.inr hb'

/-- Ring equivalences preserve and reflect the i-domain property. -/
theorem RingEquiv.isIDomain_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.IsIDomain R ↔ Ring.IsIDomain S :=
  ⟨isIDomain_of_ringEquiv e.symm, isIDomain_of_ringEquiv e⟩

end EquivTransfer

/-! ### 3. Concrete Intended-Domain and Separation Witnesses -/

/-- The integer quaternion ring `Quaternion ℤ` is a non-commutative i-domain. -/
theorem Quaternion.isIDomain_and_not_comm_int :
    Ring.IsIDomain (Quaternion ℤ) ∧ ∃ x y : Quaternion ℤ, x * y ≠ y * x := by
  refine ⟨inferInstance, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, fun hcomm ↦ ?_⟩
  have himK :
      (((⟨0, 1, 0, 0⟩ : Quaternion ℤ) * ⟨0, 0, 1, 0⟩).imK) =
        (((⟨0, 0, 1, 0⟩ : Quaternion ℤ) * ⟨0, 1, 0, 0⟩).imK) :=
    congrArg QuaternionAlgebra.imK hcomm
  norm_num at himK

/-- The commutative ring `ZMod 4` is an i-domain. -/
theorem ZMod.isIDomain_four : Ring.IsIDomain (ZMod 4) where
  mem_span_or_mem_span_of_isIdempotentElem_mul {a b} hab := by
    have hidem : ∀ x : ZMod 4, x * x = x → x = 0 ∨ x = 1 := by decide
    have hmul0 : ∀ u v : ZMod 4, u * v = 0 → u = 0 ∨ v = 0 ∨ u = v := by decide
    rcases hidem (a * b) hab.eq with hab0 | hab1
    · rcases hmul0 a b hab0 with rfl | rfl | rfl
      · exact Or.inl (TwoSidedIdeal.span ({b} : Set (ZMod 4))).zero_mem
      · exact Or.inr (TwoSidedIdeal.span ({a} : Set (ZMod 4))).zero_mem
      · exact Or.inl (TwoSidedIdeal.subset_span (Set.mem_singleton a))
    · have ha_eq : (a * a) * b = a := by
        rw [mul_assoc, hab1, mul_one]
      exact Or.inl <| ha_eq ▸ (TwoSidedIdeal.span ({b} : Set (ZMod 4))).mul_mem_left (a * a) b
        (TwoSidedIdeal.subset_span (Set.mem_singleton b))

/-- The ring `ZMod 4` is an i-domain that possesses nonzero zero divisors
(`¬ NoZeroDivisors (ZMod 4)`). -/
theorem ZMod.isIDomain_and_not_noZeroDivisors_four :
    Ring.IsIDomain (ZMod 4) ∧ ¬ NoZeroDivisors (ZMod 4) := by
  refine ⟨ZMod.isIDomain_four, fun h ↦ ?_⟩
  have h22 : (2 : ZMod 4) * 2 = 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  exact (h.eq_zero_or_eq_zero_of_mul_eq_zero h22).elim h20 h20

/-- The product ring `ℤ × ℤ` is not an i-domain: `(1, 0) * (0, 1) = 0` is idempotent, while neither
factor belongs to the two-sided ideal generated by the other. -/
theorem Prod.not_isIDomain_int : ¬ Ring.IsIDomain (ℤ × ℤ) := by
  intro h
  have hprod : ((1, 0) : ℤ × ℤ) * (0, 1) = 0 := Prod.ext (mul_zero 1) (zero_mul 1)
  have hab : IsIdempotentElem (((1, 0) : ℤ × ℤ) * (0, 1)) :=
    hprod ▸ IsIdempotentElem.zero
  rcases h.mem_span_or_mem_span_of_isIdempotentElem_mul hab with ha | hb
  · have h10 : ((1, 0) : ℤ × ℤ).1 = 0 :=
      TwoSidedIdeal.span_induction (p := fun x _ ↦ x.1 = 0)
        (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx])
        rfl
        (fun _ _ _ _ hx hy ↦ by rw [Prod.fst_add, hx, hy, add_zero])
        (fun _ _ hx ↦ by rw [Prod.fst_neg, hx, neg_zero])
        (fun _ _ _ hx ↦ by rw [Prod.fst_mul, hx, mul_zero])
        (fun _ _ _ hx ↦ by rw [Prod.fst_mul, hx, zero_mul])
        ha
    exact one_ne_zero h10
  · have h01 : ((0, 1) : ℤ × ℤ).2 = 0 :=
      TwoSidedIdeal.span_induction (p := fun x _ ↦ x.2 = 0)
        (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx])
        rfl
        (fun _ _ _ _ hx hy ↦ by rw [Prod.snd_add, hx, hy, add_zero])
        (fun _ _ hx ↦ by rw [Prod.snd_neg, hx, neg_zero])
        (fun _ _ _ hx ↦ by rw [Prod.snd_mul, hx, mul_zero])
        (fun _ _ _ hx ↦ by rw [Prod.snd_mul, hx, zero_mul])
        hb
    exact one_ne_zero h01
