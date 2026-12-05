module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Gyanendra K. Verma,
   "Quasi-twisted codes and their connection with additive constacyclic codes over finite
   fields", arXiv:2603.06309 (v2), https://arxiv.org/abs/2603.06309. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06309.EuclideanSymplecticInner
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic

import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Conjugate Reciprocals and Hermitian Pairings and Duals of Quasi-Twisted Codes

Formalization of the conjugate-reciprocal and Hermitian inner-product foundations (Definition 6.1,
Lemmas 6.1 and 6.2, Proposition 6.3) from Section 6 of Abdukhalikov and Verma, *Quasi-twisted
codes and their connection with additive constacyclic codes over finite fields*
(`arXiv:2603.06309v2`), in Lean under standard Lean axioms.

## Main declarations

* `conjPoly`, `conjReciprocal`, `natDegree_conjPoly`, `conjReciprocal_eq_map_reverse`,
  `natDegree_conjReciprocal_of_dvd_X_pow_sub_C`, `conjReciprocal_dvd_X_pow_sub_C`,
  `map_polyCirc`, `map_polyCirc_eq_C_mul_X_pow_mul_conjReciprocal`,
  `toConstacyclicQuot_map_polyCirc_eq`.
* `conjQuotEquiv`, `conjConstacyclicQuot`, `conjConstacyclicQuot_toConstacyclicQuot`,
  `reprPoly_conjConstacyclicQuot`, `conjConstacyclicQuotEquiv`.
* `hermitianInnerQuot`, `hermitianInnerQuot_eq_euclideanInnerQuot`,
  `hermitianInnerQuot_eq_euclideanInnerQuot_conj`, `hermitianInnerQuot_mul_map_polyCirc`,
  `hermitianInnerQT`, `hermitianInnerQT2`, `hermitianDualQT`, `hermitianDualQT2`,
  `finrank_add_finrank_hermitianDualQT`, `finrank_add_finrank_hermitianDualQT2`.
* `map_interleaved_hermitianDualQT`, `isQuasiTwistedCode_galoisDual`.

## Source correspondence

* Section 6: Definition 6.1 (conjugate reciprocal `\overline{t}^*`), Lemmas 6.1 and 6.2,
  Proposition 6.3.
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2603_06309

local notation "CQuot" => ConstacyclicQuot
local notation "toCQuot" => toConstacyclicQuot
local notation "QTMod" => QuasiTwistedModule
local notation "QTCode" => QuasiTwistedCode
local notation "QTCode2" => QuasiTwistedCode2

/-- Coefficient conjugation `t̄(X) = t.map σ` of a polynomial `t : E[X]`. -/
noncomputable def conjPoly {E : Type*} [CommSemiring E] (σ : E →+* E) (t : E[X]) : E[X] :=
  t.map σ

/-- Definitional formula for `conjPoly`. -/
theorem conjPoly_def {E : Type*} [CommSemiring E] (σ : E →+* E) (t : E[X]) :
    conjPoly σ t = t.map σ := by
  rfl

/-- Conjugate reciprocal `t̄*(X) = (t.map σ).reverse` of a polynomial `t : E[X]`. -/
noncomputable def conjReciprocal {E : Type*} [CommSemiring E] (σ : E →+* E) (t : E[X]) : E[X] :=
  (t.map σ).reverse

/-- Definitional formula for `conjReciprocal`. -/
theorem conjReciprocal_def {E : Type*} [CommSemiring E] (σ : E →+* E) (t : E[X]) :
    conjReciprocal σ t = (t.map σ).reverse := by
  rfl

/-- Over a field `E`, `conjPoly σ t` has the same `natDegree` as `t`. -/
@[simp, grind =]
theorem natDegree_conjPoly {E : Type*} [Field E] (σ : E →+* E) (t : E[X]) :
    (conjPoly σ t).natDegree = t.natDegree := by
  rw [conjPoly_def]; exact t.natDegree_map_eq_of_injective σ.injective

/-- Over a field `E`, `(t.map σ).reverse = t.reverse.map σ`. -/
theorem conjReciprocal_eq_map_reverse {E : Type*} [Field E] (σ : E →+* E) (t : E[X]) :
    conjReciprocal σ t = t.reverse.map σ := by
  rw [conjReciprocal_def, Polynomial.reverse, Polynomial.reverse,
    t.natDegree_map_eq_of_injective σ.injective, reflect_map]

/-- Any divisor `t ∣ X ^ m - C lam` (`lam ≠ 0`, `m ≠ 0`) has
`(conjReciprocal σ t).natDegree = t.natDegree`. -/
theorem natDegree_conjReciprocal_of_dvd_X_pow_sub_C {E : Type*} [Field E] (σ : E →+* E) {m : ℕ}
    [NeZero m] {lam : E} (hlam : lam ≠ 0) {t : E[X]} (ht : t ∣ X ^ m - C lam) :
    (conjReciprocal σ t).natDegree = t.natDegree := by
  rw [conjReciprocal_eq_map_reverse, Polynomial.natDegree_map_eq_of_injective σ.injective,
    natDegree_reverse_of_dvd_X_pow_sub_C hlam ht]

/-- If `t ∣ X ^ m - C lam` (`lam ≠ 0`), then `conjReciprocal σ t ∣ X ^ m - C (σ lam)⁻¹`. -/
theorem conjReciprocal_dvd_X_pow_sub_C {E : Type*} [Field E] (σ : E →+* E) {m : ℕ}
    {lam : E} (hlam : lam ≠ 0) {t : E[X]} (ht : t ∣ X ^ m - C lam) :
    conjReciprocal σ t ∣ X ^ m - C (σ lam)⁻¹ := by
  rw [conjReciprocal_eq_map_reverse, ← map_inv₀ σ]
  have hd := Polynomial.map_dvd σ (reverse_dvd_X_pow_sub_C_inv hlam ht)
  simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using hd

/-- `(polyCirc m lam t).map σ = polyCirc m (σ lam) (t.map σ)`. -/
theorem map_polyCirc {E : Type*} [CommRing E] (σ : E →+* E) (m : ℕ) (lam : E) (t : E[X]) :
    (polyCirc m lam t).map σ = polyCirc m (σ lam) (t.map σ) := by
  rw [polyCirc_def, polyCirc_def, Polynomial.map_mul, Polynomial.map_C, reflect_map]

/-- Relation between `(polyCirc m lam t).map σ` and `conjReciprocal σ t` for `t.natDegree ≤ m`. -/
theorem map_polyCirc_eq_C_mul_X_pow_mul_conjReciprocal {E : Type*} [Field E] (σ : E →+* E) {m : ℕ}
    (lam : E) {t : E[X]} (ht : t.natDegree ≤ m) :
    (polyCirc m lam t).map σ = C (σ lam) * X ^ (m - t.natDegree) * conjReciprocal σ t := by
  rw [polyCirc_eq_C_mul_X_pow_mul_reverse lam ht, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, conjReciprocal_eq_map_reverse]

/-- Explicit residue expansion of `(polyCirc m lam t).map σ` in
`ConstacyclicQuot E m (σ lam)⁻¹`. -/
theorem toConstacyclicQuot_map_polyCirc_eq {E : Type*} [Field E] (σ : E →+* E) {m : ℕ}
    [NeZero m] {lam : E} (hlam : lam ≠ 0) {t : E[X]} (ht : t.natDegree ≤ m) :
    toCQuot m (σ lam)⁻¹ ((polyCirc m lam t).map σ) = toCQuot m (σ lam)⁻¹ (C (σ (t.coeff 0) +
      σ lam * σ (t.coeff m)) + C (σ lam) * ∑ i ∈ Ico 1 m, C (σ (t.coeff (m - i))) * X ^ i) := by
  have hσlam : σ lam ≠ 0 := (map_ne_zero σ).mpr hlam
  have ht_map : (t.map σ).natDegree ≤ m := by
    rw [t.natDegree_map_eq_of_injective σ.injective]; exact ht
  rw [map_polyCirc]; simpa only [coeff_map] using toConstacyclicQuot_polyCirc_eq hσlam ht_map

/-- Ring isomorphism `ConstacyclicQuot E m (σ lam)⁻¹ ≃+* ConstacyclicQuot E m (σ lam⁻¹)`. -/
noncomputable def conjQuotEquiv {E : Type*} [Field E] (σ : E →+* E) (m : ℕ) (lam : E) :
    CQuot E m (σ lam)⁻¹ ≃+* CQuot E m (σ lam⁻¹) :=
  Ideal.quotEquivOfEq (by rw [map_inv₀])

/-- Coefficient conjugation ring homomorphism induced by an involutive automorphism `σ`. -/
noncomputable def conjConstacyclicQuot {E : Type*} [Field E] (σ : E →+* E)
    (hσ : Function.Involutive σ) (m : ℕ) (lam : E) :
    CQuot E m (σ lam)⁻¹ →+* CQuot E m lam⁻¹ :=
  Ideal.Quotient.lift (ConstacyclicPolyIdeal E m (σ lam)⁻¹) ((toCQuot m lam⁻¹).comp
    (Polynomial.mapRingHom σ)) fun f hf ↦ by
      rw [Ideal.mem_span_singleton] at hf; obtain ⟨q, rfl⟩ := hf
      simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, map_inv₀, hσ lam, map_mul,
        toConstacyclicQuot_X_pow_sub_C, zero_mul]

/-- Evaluating `conjConstacyclicQuot σ hσ m lam` on `toConstacyclicQuot m (σ lam)⁻¹ f`. -/
@[simp, grind =]
theorem conjConstacyclicQuot_toConstacyclicQuot {E : Type*} [Field E] (σ : E →+* E)
    (hσ : Function.Involutive σ) (m : ℕ) (lam : E) (f : E[X]) :
    conjConstacyclicQuot σ hσ m lam (toCQuot m (σ lam)⁻¹ f) = toCQuot m lam⁻¹ (f.map σ) := by
  rfl

/-- Canonical representative compatibility for `conjConstacyclicQuot`. -/
@[simp, grind =]
theorem reprPoly_conjConstacyclicQuot {E : Type*} [Field E] (σ : E →+* E)
    (hσ : Function.Involutive σ) (m : ℕ) [NeZero m] (lam : E) (b : CQuot E m (σ lam)⁻¹) :
    reprPoly m lam⁻¹ (conjConstacyclicQuot σ hσ m lam b) =
      (reprPoly m (σ lam)⁻¹ b).map σ := by
  have hproj : conjConstacyclicQuot σ hσ m lam b =
      toCQuot m lam⁻¹ ((reprPoly m (σ lam)⁻¹ b).map σ) := by
    conv_lhs => rw [← toConstacyclicQuot_reprPoly m (σ lam)⁻¹ b]
    rw [conjConstacyclicQuot_toConstacyclicQuot]
  rw [hproj, reprPoly_toConstacyclicQuot_of_natDegree_lt]
  rw [(reprPoly m (σ lam)⁻¹ b).natDegree_map_eq_of_injective σ.injective]
  exact natDegree_reprPoly_lt m (σ lam)⁻¹ b

/-- `σ`-conjugation ring equivalence `CQuot E m (σ lam)⁻¹ ≃+* CQuot E m lam⁻¹`. -/
noncomputable def conjConstacyclicQuotEquiv {E : Type*} [Field E] (σ : E →+* E)
    (hσ : Function.Involutive σ) (m : ℕ) (lam : E) :
    CQuot E m (σ lam)⁻¹ ≃+* CQuot E m lam⁻¹ where
  toFun := conjConstacyclicQuot σ hσ m lam
  invFun a := conjConstacyclicQuot σ hσ m (σ lam)
    (castCQuot m (congrArg Inv.inv (hσ lam).symm) a)
  map_add' := map_add _
  map_mul' := map_mul _
  left_inv b := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
    dsimp only
    rw [conjConstacyclicQuot_toConstacyclicQuot, castCQuot_toConstacyclicQuot,
      conjConstacyclicQuot_toConstacyclicQuot, Polynomial.map_map,
      show σ.comp σ = RingHom.id E from RingHom.ext hσ, Polynomial.map_id]
  right_inv a := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    dsimp only
    rw [castCQuot_toConstacyclicQuot, conjConstacyclicQuot_toConstacyclicQuot,
      conjConstacyclicQuot_toConstacyclicQuot, Polynomial.map_map,
      show σ.comp σ = RingHom.id E from RingHom.ext hσ, Polynomial.map_id]

/-- Evaluating `conjConstacyclicQuotEquiv` applies `conjConstacyclicQuot`. -/
@[simp, grind =]
theorem conjConstacyclicQuotEquiv_apply {E : Type*} [Field E] (σ : E →+* E)
    (hσ : Function.Involutive σ) (m : ℕ) (lam : E) (b : CQuot E m (σ lam)⁻¹) :
    conjConstacyclicQuotEquiv σ hσ m lam b = conjConstacyclicQuot σ hσ m lam b := by
  rfl

/-- The Hermitian inner product pairing `CQuot E m lam × CQuot E m (σ lam)⁻¹ → E`. -/
noncomputable def hermitianInnerQuot {E : Type*} [Field E] (σ : E →+* E) (m : ℕ) [NeZero m]
    (lam : E) (a : CQuot E m lam) (b : CQuot E m (σ lam)⁻¹) : E :=
  ∑ i : Fin m, (reprPoly m lam a).coeff i.1 * σ ((reprPoly m (σ lam)⁻¹ b).coeff i.1)

/-- Pointwise evaluation of `hermitianInnerQuot`. -/
@[simp, grind =]
theorem hermitianInnerQuot_apply {E : Type*} [Field E] (σ : E →+* E) (m : ℕ) [NeZero m]
    (lam : E) (a : CQuot E m lam) (b : CQuot E m (σ lam)⁻¹) :
    hermitianInnerQuot σ m lam a b =
      ∑ i : Fin m, (reprPoly m lam a).coeff i.1 * σ ((reprPoly m (σ lam)⁻¹ b).coeff i.1) := by
  rfl

/-- Reduction of `hermitianInnerQuot` to `euclideanInnerQuot` via coefficient conjugation. -/
theorem hermitianInnerQuot_eq_euclideanInnerQuot {E : Type*} [Field E] (σ : E →+* E) (m : ℕ)
    [NeZero m] (lam : E) (a : CQuot E m lam) (b : CQuot E m (σ lam)⁻¹) :
    hermitianInnerQuot σ m lam a b =
      euclideanInnerQuot m lam a (toCQuot m lam⁻¹ ((reprPoly m (σ lam)⁻¹ b).map σ)) := by
  have hdeg : ((reprPoly m (σ lam)⁻¹ b).map σ).natDegree < m := by
    rw [(reprPoly m (σ lam)⁻¹ b).natDegree_map_eq_of_injective σ.injective]
    exact natDegree_reprPoly_lt m (σ lam)⁻¹ b
  rw [hermitianInnerQuot_apply, euclideanInnerQuot_apply,
    reprPoly_toConstacyclicQuot_of_natDegree_lt hdeg]
  simp only [coeff_map]

/-- Reduction of `hermitianInnerQuot` to `euclideanInnerQuot` via `conjConstacyclicQuot`. -/
theorem hermitianInnerQuot_eq_euclideanInnerQuot_conj {E : Type*} [Field E] (σ : E →+* E)
    (hσ : Function.Involutive σ) (m : ℕ) [NeZero m] (lam : E) (a : CQuot E m lam)
    (b : CQuot E m (σ lam)⁻¹) :
    hermitianInnerQuot σ m lam a b =
      euclideanInnerQuot m lam a (conjConstacyclicQuot σ hσ m lam b) := by
  rw [hermitianInnerQuot_eq_euclideanInnerQuot, ← reprPoly_conjConstacyclicQuot σ hσ,
    toConstacyclicQuot_reprPoly]

/-- Adjointness of multiplication by `t` and `(polyCirc m lam t).map σ` for `hermitianInnerQuot`. -/
theorem hermitianInnerQuot_mul_map_polyCirc {E : Type*} [Field E] (σ : E →+* E)
    (hσ : Function.Involutive σ) {m : ℕ} [NeZero m] {lam : E} (hlam : lam ≠ 0) {t : E[X]}
    (ht : t.natDegree ≤ m) (a : CQuot E m lam) (b : CQuot E m (σ lam)⁻¹) :
    hermitianInnerQuot σ m lam (a * toCQuot m lam t) b =
      hermitianInnerQuot σ m lam a (b * toCQuot m (σ lam)⁻¹ ((polyCirc m lam t).map σ)) := by
  have hmap_invol : ∀ p : E[X], (p.map σ).map σ = p := fun p ↦ by
    rw [Polynomial.map_map, show σ.comp σ = RingHom.id E from RingHom.ext hσ, Polynomial.map_id]
  rw [hermitianInnerQuot_eq_euclideanInnerQuot_conj σ hσ,
    hermitianInnerQuot_eq_euclideanInnerQuot_conj σ hσ, euclideanInnerQuot_mul_polyCirc hlam ht,
    map_mul (conjConstacyclicQuot σ hσ m lam), conjConstacyclicQuot_toConstacyclicQuot, hmap_invol]

/-- Right non-degeneracy of `hermitianInnerQuot σ m lam`. -/
theorem forall_hermitianInnerQuot_eq_zero_iff_right {E : Type*} [Field E] (σ : E →+* E)
    (hσ : Function.Involutive σ) (m : ℕ) [NeZero m] (lam : E) (b : CQuot E m (σ lam)⁻¹) :
    (∀ a : CQuot E m lam, hermitianInnerQuot σ m lam a b = 0) ↔ b = 0 := by
  simp_rw [hermitianInnerQuot_eq_euclideanInnerQuot_conj σ hσ,
    forall_euclideanInnerQuot_eq_zero_iff_right]
  exact ⟨fun h ↦ (conjConstacyclicQuotEquiv σ hσ m lam).injective
    (by simpa using h), fun h ↦ by simp [h]⟩

/-- Left non-degeneracy of `hermitianInnerQuot σ m lam`. -/
theorem forall_hermitianInnerQuot_eq_zero_iff_left {E : Type*} [Field E] (σ : E →+* E)
    (hσ : Function.Involutive σ) (m : ℕ) [NeZero m] (lam : E) (a : CQuot E m lam) :
    (∀ b : CQuot E m (σ lam)⁻¹, hermitianInnerQuot σ m lam a b = 0) ↔ a = 0 := by
  simp_rw [hermitianInnerQuot_eq_euclideanInnerQuot_conj σ hσ]
  refine ⟨fun h ↦ (forall_euclideanInnerQuot_eq_zero_iff_left m lam a).mp fun b' ↦ ?_,
    fun h b ↦ by simp [h]⟩
  obtain ⟨b, rfl⟩ := (conjConstacyclicQuotEquiv σ hσ m lam).surjective b'
  exact h b

/-- Componentwise Hermitian inner product on index-`l` tuples. -/
noncomputable def hermitianInnerQT {E : Type*} [Field E] (σ : E →+* E) (m l : ℕ) [NeZero m]
    (lam : E) (u : QTMod E m l lam) (v : QTMod E m l (σ lam)⁻¹) : E :=
  ∑ i : Fin l, hermitianInnerQuot σ m lam (u i) (v i)

/-- Pointwise evaluation of `hermitianInnerQT`. -/
@[simp, grind =]
theorem hermitianInnerQT_apply {E : Type*} [Field E] (σ : E →+* E) (m l : ℕ) [NeZero m]
    (lam : E) (u : QTMod E m l lam) (v : QTMod E m l (σ lam)⁻¹) :
    hermitianInnerQT σ m l lam u v = ∑ i : Fin l, hermitianInnerQuot σ m lam (u i) (v i) := by
  rfl

/-- Componentwise Hermitian inner product on index-`2` pairs. -/
noncomputable def hermitianInnerQT2 {E : Type*} [Field E] (σ : E →+* E) (m : ℕ) [NeZero m]
    (lam : E) (x : CQuot E m lam × CQuot E m lam)
    (y : CQuot E m (σ lam)⁻¹ × CQuot E m (σ lam)⁻¹) : E :=
  hermitianInnerQuot σ m lam x.1 y.1 + hermitianInnerQuot σ m lam x.2 y.2

/-- Pointwise evaluation of `hermitianInnerQT2`. -/
@[simp, grind =]
theorem hermitianInnerQT2_apply {E : Type*} [Field E] (σ : E →+* E) (m : ℕ) [NeZero m]
    (lam : E) (x : CQuot E m lam × CQuot E m lam)
    (y : CQuot E m (σ lam)⁻¹ × CQuot E m (σ lam)⁻¹) :
    hermitianInnerQT2 σ m lam x y =
      hermitianInnerQuot σ m lam x.1 y.1 + hermitianInnerQuot σ m lam x.2 y.2 := by
  rfl

/-- Reduction of `hermitianInnerQT2` to `euclideanInnerQT2` via `conjConstacyclicQuot`. -/
theorem hermitianInnerQT2_eq_euclideanInnerQT2_conj {E : Type*} [Field E] (σ : E →+* E)
    (hσ : Function.Involutive σ) (m : ℕ) [NeZero m] (lam : E)
    (x : CQuot E m lam × CQuot E m lam) (y : CQuot E m (σ lam)⁻¹ × CQuot E m (σ lam)⁻¹) :
    hermitianInnerQT2 σ m lam x y =
      euclideanInnerQT2 m lam x (conjConstacyclicQuot σ hσ m lam y.1,
        conjConstacyclicQuot σ hσ m lam y.2) := by
  rw [hermitianInnerQT2_apply, euclideanInnerQT2_apply,
    hermitianInnerQuot_eq_euclideanInnerQuot_conj σ hσ,
    hermitianInnerQuot_eq_euclideanInnerQuot_conj σ hσ]

/-- The Hermitian dual `C^{⊥_h}` of an index-`l` `lam`-quasi-twisted code `C`. -/
noncomputable def hermitianDualQT {E : Type*} [Field E] (σ : E →+* E) (m l : ℕ) [NeZero m]
    (lam : E) (C : QTCode E m l lam) : QTCode E m l (σ lam)⁻¹ where
  carrier := {d | ∀ c ∈ C, ∀ s : CQuot E m (σ lam)⁻¹, hermitianInnerQT σ m l lam c (s • d) = 0}
  zero_mem' _ _ _ := by simp [hermitianInnerQT_apply, hermitianInnerQuot_apply]
  add_mem' {d₁ d₂} hd₁ hd₂ c hc s := by
    rw [← add_zero 0, ← congrArg₂ (· + ·) (hd₁ c hc s) (hd₂ c hc s)]
    simp only [hermitianInnerQT_apply, hermitianInnerQuot_apply, smul_add, Pi.add_apply, map_add,
      coeff_add, mul_add, sum_add_distrib]
  smul_mem' r {d} hd c hc s := by rw [← mul_smul]; exact hd c hc (s * r)

/-- Membership in `hermitianDualQT σ m l lam C` when `σ` is involutive and `lam ≠ 0`. -/
@[simp]
theorem mem_hermitianDualQT_iff {E : Type*} [Field E] {σ : E →+* E} (hσ : Function.Involutive σ)
    {m l : ℕ} [NeZero m] {lam : E} (hlam : lam ≠ 0) {C : QTCode E m l lam}
    {d : QTMod E m l (σ lam)⁻¹} :
    d ∈ hermitianDualQT σ m l lam C ↔ ∀ c ∈ C, hermitianInnerQT σ m l lam c d = 0 := by
  change (∀ c ∈ C, ∀ s : CQuot E m (σ lam)⁻¹, hermitianInnerQT σ m l lam c (s • d) = 0) ↔ _
  refine ⟨fun hd c hc ↦ by simpa only [one_smul] using hd c hc 1, fun hd c hc s ↦ ?_⟩
  let s' := conjConstacyclicQuot σ hσ m lam s; let t := reprPoly m lam⁻¹ s'
  have ht : t.natDegree ≤ m := (natDegree_reprPoly_lt m lam⁻¹ s').le
  have hs' : s' = toCQuot m lam⁻¹ t := (toConstacyclicQuot_reprPoly m lam⁻¹ s').symm
  have heq : hermitianInnerQT σ m l lam c (s • d) =
      hermitianInnerQT σ m l lam (toCQuot m lam (polyCirc m lam⁻¹ t) • c) d := by
    simp only [hermitianInnerQT_apply, Pi.smul_apply, smul_eq_mul,
      hermitianInnerQuot_eq_euclideanInnerQuot_conj σ hσ, map_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    change euclideanInnerQuot m lam (c i) (s' * conjConstacyclicQuot σ hσ m lam (d i)) = _
    rw [hs', mul_comm (toCQuot m lam⁻¹ t), euclideanInnerQuot_mul_right hlam ht, mul_comm]
  rw [heq]; exact hd _ (C.smul_mem _ hc)

/-- The Hermitian dual `C^{⊥_h}` of an index-`2` `lam`-quasi-twisted code `C`. -/
noncomputable def hermitianDualQT2 {E : Type*} [Field E] (σ : E →+* E) (m : ℕ) [NeZero m]
    (lam : E) (C : QTCode2 E m lam) : QTCode2 E m (σ lam)⁻¹ where
  carrier := {d | ∀ c ∈ C, ∀ s : CQuot E m (σ lam)⁻¹, hermitianInnerQT2 σ m lam c (s • d) = 0}
  zero_mem' _ _ _ := by simp [hermitianInnerQT2_apply, hermitianInnerQuot_apply]
  add_mem' {d₁ d₂} hd₁ hd₂ c hc s := by
    rw [← add_zero 0, ← congrArg₂ (· + ·) (hd₁ c hc s) (hd₂ c hc s)]
    simp only [hermitianInnerQT2_apply, hermitianInnerQuot_apply, smul_add, Prod.fst_add,
      Prod.snd_add, map_add, coeff_add, mul_add, sum_add_distrib]
    ring
  smul_mem' r {d} hd c hc s := by rw [← mul_smul]; exact hd c hc (s * r)

/-- Membership in `hermitianDualQT2 σ m lam C` when `σ` is involutive and `lam ≠ 0`. -/
@[simp]
theorem mem_hermitianDualQT2_iff {E : Type*} [Field E] {σ : E →+* E} (hσ : Function.Involutive σ)
    {m : ℕ} [NeZero m] {lam : E} (hlam : lam ≠ 0) {C : QTCode2 E m lam}
    {d : CQuot E m (σ lam)⁻¹ × CQuot E m (σ lam)⁻¹} :
    d ∈ hermitianDualQT2 σ m lam C ↔ ∀ c ∈ C, hermitianInnerQT2 σ m lam c d = 0 := by
  change (∀ c ∈ C, ∀ s : CQuot E m (σ lam)⁻¹, hermitianInnerQT2 σ m lam c (s • d) = 0) ↔ _
  refine ⟨fun hd c hc ↦ by simpa only [one_smul] using hd c hc 1, fun hd c hc s ↦ ?_⟩
  let s' := conjConstacyclicQuot σ hσ m lam s; let t := reprPoly m lam⁻¹ s'
  have ht : t.natDegree ≤ m := (natDegree_reprPoly_lt m lam⁻¹ s').le
  have hs' : s' = toCQuot m lam⁻¹ t := (toConstacyclicQuot_reprPoly m lam⁻¹ s').symm
  have heq : hermitianInnerQT2 σ m lam c (s • d) =
      hermitianInnerQT2 σ m lam (toCQuot m lam (polyCirc m lam⁻¹ t) • c) d := by
    simp only [hermitianInnerQT2_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      hermitianInnerQuot_eq_euclideanInnerQuot_conj σ hσ, map_mul]
    change euclideanInnerQuot m lam c.1 (s' * conjConstacyclicQuot σ hσ m lam d.1) +
        euclideanInnerQuot m lam c.2 (s' * conjConstacyclicQuot σ hσ m lam d.2) =
      euclideanInnerQuot m lam (toCQuot m lam (polyCirc m lam⁻¹ t) * c.1)
          (conjConstacyclicQuot σ hσ m lam d.1) +
        euclideanInnerQuot m lam (toCQuot m lam (polyCirc m lam⁻¹ t) * c.2)
          (conjConstacyclicQuot σ hσ m lam d.2)
    rw [hs', mul_comm (toCQuot m lam⁻¹ t) _, mul_comm (toCQuot m lam⁻¹ t) _,
      euclideanInnerQuot_mul_right hlam ht, euclideanInnerQuot_mul_right hlam ht,
      mul_comm c.1 _, mul_comm c.2 _]
  rw [heq]; exact hd _ (C.smul_mem _ hc)

/-- Relation between `hermitianDualQT2` and `euclideanDualQT2` via `conjConstacyclicQuot`. -/
theorem mem_hermitianDualQT2_iff_mem_euclideanDualQT2 {E : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {m : ℕ} [NeZero m] {lam : E} (hlam : lam ≠ 0)
    {C : QTCode2 E m lam} {a' b' : CQuot E m (σ lam)⁻¹} :
    (a', b') ∈ hermitianDualQT2 σ m lam C ↔
      (conjConstacyclicQuot σ hσ m lam a', conjConstacyclicQuot σ hσ m lam b') ∈
        euclideanDualQT2 m lam C := by
  rw [mem_hermitianDualQT2_iff hσ hlam, mem_euclideanDualQT2_iff hlam]
  refine forall₂_congr fun c _ ↦ ?_
  rw [hermitianInnerQT2_eq_euclideanInnerQT2_conj σ hσ]

/-- Dimension formula `finrank C + finrank (hermitianDualQT σ m l lam C) = l * m`
(`σ` involutive, `lam ≠ 0`). -/
theorem finrank_add_finrank_hermitianDualQT {E : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {m l : ℕ} [NeZero m] {lam : E} (hlam : lam ≠ 0)
    (C : QTCode E m l lam) :
    Module.finrank E C + Module.finrank E (hermitianDualQT σ m l lam C) = l * m := by
  have hcomp : σ.comp σ = RingHom.id E := RingHom.ext hσ
  let _ : RingHomInvPair σ σ := ⟨hcomp, hcomp⟩
  let _ : RingHomSurjective σ := ⟨hσ.surjective⟩
  let eqv := conjConstacyclicQuotEquiv σ hσ m lam
  let φ : QTMod E m l (σ lam)⁻¹ ≃ₛₗ[σ] QTMod E m l lam⁻¹ :=
    { toFun := fun v i ↦ eqv (v i)
      invFun := fun v i ↦ eqv.symm (v i)
      map_add' := fun u v ↦ by ext i; exact map_add eqv (u i) (v i)
      map_smul' := fun c u ↦ by
        ext i; dsimp only [Pi.smul_apply, RingHom.id_apply]
        rw [← toConstacyclicQuot_C_mul, ← toConstacyclicQuot_C_mul, map_mul]; congr 1
        exact (conjConstacyclicQuot_toConstacyclicQuot σ hσ m lam (Polynomial.C c)).trans
          (by rw [Polynomial.map_C])
      left_inv := fun v ↦ by ext i; exact eqv.left_inv (v i)
      right_inv := fun v ↦ by ext i; exact eqv.right_inv (v i) }
  let H : Submodule E (QTMod E m l (σ lam)⁻¹) := (hermitianDualQT σ m l lam C).restrictScalars E
  let D : Submodule E (QTMod E m l lam⁻¹) := (euclideanDualQT m l lam C).restrictScalars E
  have hmem : ∀ v : QTMod E m l (σ lam)⁻¹, v ∈ H ↔ φ v ∈ D := fun v ↦ by
    change v ∈ hermitianDualQT σ m l lam C ↔ φ v ∈ euclideanDualQT m l lam C
    rw [mem_hermitianDualQT_iff hσ hlam, mem_euclideanDualQT_iff hlam]
    refine forall₂_congr fun c _ ↦ ?_
    rw [hermitianInnerQT_apply, euclideanInnerQT_apply]
    simp_rw [hermitianInnerQuot_eq_euclideanInnerQuot_conj σ hσ]; rfl
  let e : H ≃ₛₗ[σ] D :=
    { toFun := fun v ↦ ⟨φ v.1, (hmem v.1).mp v.2⟩
      invFun := fun w ↦ ⟨φ.symm w.1, (hmem (φ.symm w.1)).mpr (by simp)⟩
      map_add' := fun u v ↦ Subtype.ext (φ.map_add u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (φ.map_smulₛₗ c u.1)
      left_inv := fun v ↦ Subtype.ext (φ.left_inv v.1)
      right_inv := fun w ↦ Subtype.ext (φ.right_inv w.1) }
  have hfin : Module.finrank E (hermitianDualQT σ m l lam C) =
      Module.finrank E (euclideanDualQT m l lam C) := by
    change Module.finrank E H = Module.finrank E D; exact e.finrank_eqₛₗ
  rw [hfin, finrank_add_finrank_euclideanDualQT hlam C]

/-- Dimension formula `finrank C + finrank (hermitianDualQT2 σ m lam C) = 2 * m`
(`σ` involutive, `lam ≠ 0`). -/
theorem finrank_add_finrank_hermitianDualQT2 {E : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {m : ℕ} [NeZero m] {lam : E} (hlam : lam ≠ 0)
    (C : QTCode2 E m lam) :
    Module.finrank E C + Module.finrank E (hermitianDualQT2 σ m lam C) = 2 * m := by
  have hcomp : σ.comp σ = RingHom.id E := RingHom.ext hσ
  let _ : RingHomInvPair σ σ := ⟨hcomp, hcomp⟩
  let _ : RingHomSurjective σ := ⟨hσ.surjective⟩
  let eqv := conjConstacyclicQuotEquiv σ hσ m lam
  have hsmul : ∀ c (x : CQuot E m (σ lam)⁻¹), eqv (c • x) = σ c • eqv x := fun c x ↦ by
    rw [← toConstacyclicQuot_C_mul, ← toConstacyclicQuot_C_mul, map_mul]; congr 1
    exact (conjConstacyclicQuot_toConstacyclicQuot σ hσ m lam (Polynomial.C c)).trans
      (by rw [Polynomial.map_C])
  let φ : (CQuot E m (σ lam)⁻¹ × CQuot E m (σ lam)⁻¹) ≃ₛₗ[σ]
      (CQuot E m lam⁻¹ × CQuot E m lam⁻¹) :=
    { toFun := fun p ↦ (eqv p.1, eqv p.2)
      invFun := fun p ↦ (eqv.symm p.1, eqv.symm p.2)
      map_add' := fun p q ↦ by ext <;> exact map_add eqv _ _
      map_smul' := fun c p ↦ Prod.ext (hsmul c p.1) (hsmul c p.2)
      left_inv := fun p ↦ Prod.ext (eqv.left_inv p.1) (eqv.left_inv p.2)
      right_inv := fun p ↦ Prod.ext (eqv.right_inv p.1) (eqv.right_inv p.2) }
  let H : Submodule E (CQuot E m (σ lam)⁻¹ × CQuot E m (σ lam)⁻¹) :=
    (hermitianDualQT2 σ m lam C).restrictScalars E
  let D : Submodule E (CQuot E m lam⁻¹ × CQuot E m lam⁻¹) :=
    (euclideanDualQT2 m lam C).restrictScalars E
  have hmem : ∀ p, p ∈ H ↔ φ p ∈ D := fun ⟨a', b'⟩ ↦
    mem_hermitianDualQT2_iff_mem_euclideanDualQT2 (C := C) hσ hlam
  let e : H ≃ₛₗ[σ] D :=
    { toFun := fun p ↦ ⟨φ p.1, (hmem p.1).mp p.2⟩
      invFun := fun q ↦ ⟨φ.symm q.1, (hmem (φ.symm q.1)).mpr (by simp)⟩
      map_add' := fun p q ↦ Subtype.ext (φ.map_add p.1 q.1)
      map_smul' := fun c p ↦ Subtype.ext (φ.map_smulₛₗ c p.1)
      left_inv := fun p ↦ Subtype.ext (φ.left_inv p.1)
      right_inv := fun q ↦ Subtype.ext (φ.right_inv q.1) }
  have hfin : Module.finrank E (hermitianDualQT2 σ m lam C) =
      Module.finrank E (euclideanDualQT2 m lam C) := by
    change Module.finrank E H = Module.finrank E D; exact e.finrank_eqₛₗ
  rw [hfin, finrank_add_finrank_euclideanDualQT2 hlam C]

/-- Compatibility of `hermitianInnerQT` with `RingEquiv.galoisDual` inner sums under
`quasiTwistedInterleavedEquiv`. -/
theorem hermitianInnerQT_eq_galois_interleaved {E : Type*} [Field E] (σ : E ≃+* E)
    (hσ : Function.Involutive σ) (m l : ℕ) [NeZero m] [NeZero l] (lam : E)
    (u : QTMod E m l lam) (v : QTMod E m l (σ.toRingHom lam)⁻¹) :
    hermitianInnerQT σ.toRingHom m l lam u v =
      ∑ k : Fin (m * l), quasiTwistedInterleavedEquiv E m l lam u k *
        σ (quasiTwistedInterleavedEquiv E m l (σ.toRingHom lam)⁻¹ v k) := by
  have hdot := euclideanInnerQT_eq_dotProduct_interleaved m l lam u
    (fun i ↦ conjConstacyclicQuot σ.toRingHom hσ m lam (v i))
  have hlhs : hermitianInnerQT σ.toRingHom m l lam u v =
      euclideanInnerQT m l lam u
        (fun i ↦ conjConstacyclicQuot σ.toRingHom hσ m lam (v i)) := by
    rw [hermitianInnerQT_apply, euclideanInnerQT_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact hermitianInnerQuot_eq_euclideanInnerQuot_conj σ.toRingHom hσ m lam (u i) (v i)
  rw [hlhs, hdot, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  simp only [quasiTwistedInterleavedEquiv_apply, interleavedEquiv_apply,
    quasiTwistedModuleEquivFun_apply, constacyclicQuotEquivFun_apply, polyToCodeword_apply]
  rw [reprPoly_conjConstacyclicQuot σ.toRingHom hσ, coeff_map]; rfl

/-- Under `quasiTwistedInterleavedEquiv`, `hermitianDualQT` coincides with
`RingEquiv.galoisDual`. -/
theorem map_interleaved_hermitianDualQT {E : Type*} [Field E] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) {m l : ℕ} [NeZero m] [NeZero l] {lam : E} (hlam : lam ≠ 0)
    (C : QTCode E m l lam) :
    ((hermitianDualQT σ.toRingHom m l lam C).restrictScalars E).map
        (quasiTwistedInterleavedEquiv E m l (σ.toRingHom lam)⁻¹).toLinearMap =
      RingEquiv.galoisDual σ
        ((C.restrictScalars E).map (quasiTwistedInterleavedEquiv E m l lam).toLinearMap) := by
  let e := quasiTwistedInterleavedEquiv E m l lam
  let e' := quasiTwistedInterleavedEquiv E m l (σ.toRingHom lam)⁻¹
  ext w; rw [Submodule.mem_map, RingEquiv.mem_galoisDual]; constructor
  · rintro ⟨d, hd, rfl⟩ z ⟨c, hc, rfl⟩
    change d ∈ hermitianDualQT σ.toRingHom m l lam C at hd
    rw [mem_hermitianDualQT_iff hσ hlam] at hd
    change ∑ k : Fin (m * l), e c k * σ (e' d k) = 0
    rw [← hermitianInnerQT_eq_galois_interleaved σ hσ]; exact hd c hc
  · intro hw; refine ⟨e'.symm w, ?_, e'.apply_symm_apply w⟩
    change e'.symm w ∈ hermitianDualQT σ.toRingHom m l lam C
    rw [mem_hermitianDualQT_iff hσ hlam]; intro c hc
    rw [hermitianInnerQT_eq_galois_interleaved σ hσ, e'.apply_symm_apply]
    exact hw (e c) ⟨c, hc, rfl⟩

/-- For an involutive ring automorphism `σ : E ≃+* E`, the Galois/Hermitian dual of an index-`l`
`c`-quasi-twisted linear code on `Fin (m * l)` is index-`l` `(σ c)⁻¹`-quasi-twisted. -/
theorem isQuasiTwistedCode_galoisDual {E : Type*} [Field E] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) {m l : ℕ} [NeZero m] [NeZero l] {c : Eˣ}
    {W : LinearCode E (Fin (m * l))} (hW : IsQuasiTwistedCode c l W) :
    IsQuasiTwistedCode (Units.map σ.toMonoidHom c)⁻¹ l (RingEquiv.galoisDual σ W) := by
  obtain ⟨C, rfl⟩ := (exists_quasiTwistedCode_interleaved_eq_iff m l c W).mpr hW
  have hval : (((Units.map σ.toMonoidHom c)⁻¹ : Eˣ) : E) = (σ.toRingHom (c : E))⁻¹ := by
    rw [Units.val_inv_eq_inv_val, Units.coe_map]; rfl
  rw [← exists_quasiTwistedCode_interleaved_eq_iff m l (Units.map σ.toMonoidHom c)⁻¹, hval]
  exact ⟨hermitianDualQT σ.toRingHom m l (c : E) C, map_interleaved_hermitianDualQT hσ c.ne_zero C⟩

end Papers.arxiv_2603_06309
