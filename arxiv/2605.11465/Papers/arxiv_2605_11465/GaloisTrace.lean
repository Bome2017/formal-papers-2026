module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Sihem Mesnager, Chunming
   Tang, Xuemin Zheng, "Beyond Polynomials: Optimal Locally Recoverable Codes from Good Rational
   Functions", arXiv:2605.11465 (v2), https://arxiv.org/abs/2605.11465. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.RatFunc.AutomorphismCell
public import Mathlib.FieldTheory.Fixed
public import Mathlib.FieldTheory.Galois.Basic
public import Papers.arxiv_2605_11465.EvalP1
public import TauCeti.FieldTheory.RatFunc.Mobius

import Mathlib.FieldTheory.RatFunc.Luroth

/-!
# Fixed Fields via Lüroth's Theorem and Trace Construction of Galois Subfields

This module formalizes the first part of Section 5.2 (`Constructions and comparisons`)
of `arXiv:2605.11465v2`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- The `PGL(2, K) ≃* Aut_K(K(X))` fixed-field and Lüroth theorem (`maina.tex:1303-1312`): every
  finite subgroup `H` of `Aut_K(K(X))` (or `PGL(2, K)`) has fixed field `K⟮h⟯` for a rational
  function `h` unique up to left Möbius composition with `K(X)/K⟮h⟯` Galois of degree `#H`,
  including the full-group fixed field `Z` over finite fields.
- Proposition `\ref{gen con}` (`maina.tex:1330-1373`, `galoisTraceRatFunc`,
  `pow_nonAffine_of_orderOf`, `ratDeg_galoisTraceRatFunc`,
  `adjoin_galoisTraceRatFunc_toSubfield_eq_fixedPoints`, `isGalois_galoisTraceRatFunc`,
  `card_algEquiv_galoisTraceRatFunc`, `zpowersEquivAlgEquivGaloisTrace`): trace-type
  construction `∑_{i=0}^r φ^i(X)` of degree-`(r + 1)` Galois subfields from non-affine
  automorphisms `φ` of `K(X)` of order `r + 1`.

## Source correspondence

* `maina.tex`, `arXiv:2605.11465v2`, lines 1303–1373:
  - Fixed fields, Galois correspondence, and Lüroth generator (`maina.tex:1303-1312`)
  - Proposition `\ref{gen con}` (`maina.tex:1330-1373`)
-/

public section

namespace Papers.arxiv_2605_11465

open scoped IntermediateField MatrixGroups Polynomial

section LurothAndFixedField

variable {K : Type*} [Field K]

private lemma toSubfield_adjoin_eq_fixedPoints_iff {H : Subgroup (RatFunc K ≃ₐ[K] RatFunc K)}
    {h : RatFunc K} :
    FixedPoints.subfield H (RatFunc K) = K⟮h⟯.toSubfield ↔
      IntermediateField.fixedField H = K⟮h⟯ := by
  constructor
  · intro heq
    ext x
    change x ∈ FixedPoints.subfield H (RatFunc K) ↔ x ∈ K⟮h⟯.toSubfield
    rw [heq]
  · intro heq
    change (IntermediateField.fixedField H).toSubfield = K⟮h⟯.toSubfield
    rw [heq]

private noncomputable def fixedPointsSubfieldRingEquiv
    {H : Subgroup (RatFunc K ≃ₐ[K] RatFunc K)} {h : RatFunc K}
    (hh : FixedPoints.subfield H (RatFunc K) = K⟮h⟯.toSubfield) :
    FixedPoints.subfield H (RatFunc K) ≃+* K⟮h⟯ where
  toFun x := ⟨x.1, by
    change x.1 ∈ K⟮h⟯.toSubfield
    rw [← hh]
    exact x.2⟩
  invFun x := ⟨x.1, by
    have hx : x.1 ∈ K⟮h⟯.toSubfield := x.2
    rw [← hh] at hx
    exact hx⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private lemma isGalois_of_fixedPoints_eq {H : Subgroup (RatFunc K ≃ₐ[K] RatFunc K)} [Finite H]
    {h : RatFunc K} (hh : FixedPoints.subfield H (RatFunc K) = K⟮h⟯.toSubfield) :
    IsGalois K⟮h⟯ (RatFunc K) := by
  let e := fixedPointsSubfieldRingEquiv hh
  have : IsGalois (FixedPoints.subfield H (RatFunc K)) (RatFunc K) :=
    isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hcomp :
      (algebraMap K⟮h⟯ (RatFunc K)).comp (e : FixedPoints.subfield H (RatFunc K) →+* K⟮h⟯) =
        ((RingEquiv.refl (RatFunc K) : RatFunc K ≃+* RatFunc K) :
          RatFunc K →+* RatFunc K).comp
            (algebraMap (FixedPoints.subfield H (RatFunc K)) (RatFunc K)) := by
    ext x
    rfl
  exact IsGalois.of_equiv_equiv (F := FixedPoints.subfield H (RatFunc K)) (E := RatFunc K)
    (f := e) (g := RingEquiv.refl (RatFunc K)) hcomp

private lemma ratDeg_of_fixedPoints_eq {H : Subgroup (RatFunc K ≃ₐ[K] RatFunc K)} [Finite H]
    {h : RatFunc K} (hh : FixedPoints.subfield H (RatFunc K) = K⟮h⟯.toSubfield) :
    ratDeg h = Nat.card H := by
  let : Fintype H := Fintype.ofFinite H
  have : FaithfulSMul H (RatFunc K) := ⟨fun {σ₁ σ₂} heq ↦ Subtype.ext (AlgEquiv.ext heq)⟩
  let e := fixedPointsSubfieldRingEquiv hh
  have hcomp : (algebraMap (FixedPoints.subfield H (RatFunc K)) (RatFunc K)).comp
      e.symm.toRingHom =
      (RingEquiv.refl (RatFunc K)).toRingHom.comp (algebraMap K⟮h⟯ (RatFunc K)) := by
    ext x
    rfl
  rw [← finrank_adjoin_eq_ratDeg,
    Algebra.finrank_eq_of_equiv_equiv e.symm (RingEquiv.refl (RatFunc K)) hcomp,
    FixedPoints.finrank_eq_card H (RatFunc K), Nat.card_eq_fintype_card]

/-- Explicit isomorphism `H ≃* Gal(K(x) / K(h))` whenever `K(h)` is the fixed field of a finite
subgroup `H ≤ Aut_K(K(X))` (`maina.tex:1305-1308`). -/
noncomputable def subgroupEquivAlgEquivOfFixedFieldEq
    {H : Subgroup (RatFunc K ≃ₐ[K] RatFunc K)} [Finite H] {h : RatFunc K}
    (hh : FixedPoints.subfield H (RatFunc K) = K⟮h⟯.toSubfield) :
    H ≃* (RatFunc K ≃ₐ[K⟮h⟯] RatFunc K) := by
  have : FaithfulSMul H (RatFunc K) := ⟨fun {σ₁ σ₂} heq ↦ Subtype.ext (AlgEquiv.ext heq)⟩
  let eAut := FixedPoints.toAlgAutMulEquiv H (RatFunc K)
  let eGal : (RatFunc K ≃ₐ[FixedPoints.subfield H (RatFunc K)] RatFunc K) ≃*
      (RatFunc K ≃ₐ[K⟮h⟯] RatFunc K) :=
    { toFun := fun σ ↦ AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x ↦ by
        have hx : (x : RatFunc K) ∈ FixedPoints.subfield H (RatFunc K) := by
          have hx' : (x : RatFunc K) ∈ K⟮h⟯.toSubfield := x.2
          rw [hh]
          exact hx'
        exact σ.commutes' ⟨x.1, hx⟩
      invFun := fun σ ↦ AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x ↦ by
        have hx : (x : RatFunc K) ∈ K⟮h⟯.toSubfield := by
          rw [← hh]
          exact x.2
        exact σ.commutes' ⟨x.1, hx⟩
      left_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ rfl
      right_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ rfl
      map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ rfl }
  exact eAut.trans eGal

@[simp]
theorem coe_subgroupEquivAlgEquivOfFixedFieldEq_apply
    {H : Subgroup (RatFunc K ≃ₐ[K] RatFunc K)} [Finite H] {h : RatFunc K}
    (hh : FixedPoints.subfield H (RatFunc K) = K⟮h⟯.toSubfield) (σ : H) (z : RatFunc K) :
    subgroupEquivAlgEquivOfFixedFieldEq hh σ z = σ.1 z := by
  rfl

/-- **Fixed-field and Lüroth theorem (`maina.tex:1305-1312`)**: for any finite subgroup
`H ≤ Aut_K(K(X))`, there exists a rational function `h : RatFunc K` whose generated subfield
`K⟮h⟯` equals the fixed field of `H`, with `K(X) / K(h)` Galois of degree `Nat.card H`, and `h`
is unique up to left composition with a Möbius transformation. -/
theorem luroth_fixedField_of_finite_subgroup (H : Subgroup (RatFunc K ≃ₐ[K] RatFunc K))
    [Finite H] :
    ∃ h : RatFunc K,
      FixedPoints.subfield H (RatFunc K) = K⟮h⟯.toSubfield ∧
      IsGalois K⟮h⟯ (RatFunc K) ∧
      ratDeg h = Nat.card H ∧
      Nonempty (H ≃* (RatFunc K ≃ₐ[K⟮h⟯] RatFunc K)) ∧
      (∀ h' : RatFunc K,
        FixedPoints.subfield H (RatFunc K) = K⟮h'⟯.toSubfield →
        ∃ a b c d : K, a * d - b * c ≠ 0 ∧
          h' = (RatFunc.C a * h + RatFunc.C b) / (RatFunc.C c * h + RatFunc.C d)) := by
  let E : IntermediateField K (RatFunc K) := IntermediateField.fixedField H
  let h : RatFunc K := RatFunc.Luroth.generator E
  have hE : E = K⟮h⟯ := RatFunc.Luroth.eq_adjoin_generator
  have hh : FixedPoints.subfield H (RatFunc K) = K⟮h⟯.toSubfield :=
    toSubfield_adjoin_eq_fixedPoints_iff.mpr hE
  have hgal : IsGalois K⟮h⟯ (RatFunc K) := isGalois_of_fixedPoints_eq hh
  have hdeg : ratDeg h = Nat.card H := ratDeg_of_fixedPoints_eq hh
  have hneC : ¬ ∃ c : K, h = RatFunc.C c := by
    rw [← ratDeg_pos_iff_ne_C, hdeg]
    exact Nat.card_pos
  refine ⟨h, hh, hgal, hdeg, ⟨subgroupEquivAlgEquivOfFixedFieldEq hh⟩, fun h' hh' ↦ ?_⟩
  have heq : K⟮h'⟯ = K⟮h⟯ :=
    (toSubfield_adjoin_eq_fixedPoints_iff.mp hh').symm.trans hE
  exact (adjoin_eq_adjoin_iff_exists_mobius hneC).mp heq

/-- **Fixed-field and Lüroth correspondence for `PGL(2, K)` (`maina.tex:1303-1312`)**: via the
isomorphism `RatFunc.pglTransposeEquivAlgEquiv : PGL(2, K) ≃* (RatFunc K ≃ₐ[K] RatFunc K)`,
every finite subgroup `H ≤ PGL(2, K)` has fixed field `K⟮h⟯` with `K(X) / K(h)` Galois of degree
`Nat.card H` and Galois group isomorphic to `H`. -/
theorem luroth_fixedField_of_pgl_subgroup (H : Subgroup PGL(2, K)) [Finite H] :
    ∃ h : RatFunc K,
      FixedPoints.subfield (H.map RatFunc.pglTransposeEquivAlgEquiv.toMonoidHom) (RatFunc K) =
        K⟮h⟯.toSubfield ∧
      IsGalois K⟮h⟯ (RatFunc K) ∧
      ratDeg h = Nat.card H ∧
      Nonempty (H ≃* (RatFunc K ≃ₐ[K⟮h⟯] RatFunc K)) := by
  let ePGL := RatFunc.pglTransposeEquivAlgEquiv (K := K)
  let H' : Subgroup (RatFunc K ≃ₐ[K] RatFunc K) := H.map ePGL.toMonoidHom
  let eH : H ≃* H' := H.equivMapOfInjective ePGL.toMonoidHom ePGL.injective
  have : Finite H' := Finite.of_equiv H eH.toEquiv
  obtain ⟨h, hh, hgal, hdeg, ⟨eGal⟩, -⟩ := luroth_fixedField_of_finite_subgroup H'
  have hcard : Nat.card H' = Nat.card H := (Nat.card_congr eH.toEquiv).symm
  exact ⟨h, hh, hgal, hdeg.trans hcard, ⟨eH.trans eGal⟩⟩

/-- **Full-group fixed field `Z` (`maina.tex:1303-1312`)**: over a finite field `K` of order `q`,
the fixed field `Z` of all `Aut_K(K(X)) ≅ PGL(2, q)` equals `K⟮h⟯` for some `h` with
`K(X) / Z` Galois of degree `(q + 1) * q * (q - 1)`. -/
theorem luroth_fixedField_top_finite [Fintype K] :
    ∃ h : RatFunc K,
      FixedPoints.subfield (⊤ : Subgroup (RatFunc K ≃ₐ[K] RatFunc K)) (RatFunc K) =
        K⟮h⟯.toSubfield ∧
      IsGalois K⟮h⟯ (RatFunc K) ∧
      ratDeg h = (Fintype.card K + 1) * Fintype.card K * (Fintype.card K - 1) ∧
      Nonempty ((RatFunc K ≃ₐ[K] RatFunc K) ≃* (RatFunc K ≃ₐ[K⟮h⟯] RatFunc K)) := by
  obtain ⟨h, hh, hgal, hdeg, ⟨eGal⟩, -⟩ :=
    luroth_fixedField_of_finite_subgroup (⊤ : Subgroup (RatFunc K ≃ₐ[K] RatFunc K))
  have hcard : Nat.card (⊤ : Subgroup (RatFunc K ≃ₐ[K] RatFunc K)) =
      (Fintype.card K + 1) * Fintype.card K * (Fintype.card K - 1) := by
    rw [Nat.card_congr (Subgroup.topEquiv (G := RatFunc K ≃ₐ[K] RatFunc K)).toEquiv,
      RatFunc.card_algEquiv_eq_mul]
  exact ⟨h, hh, hgal, hdeg.trans hcard, ⟨Subgroup.topEquiv.symm.trans eGal⟩⟩

end LurothAndFixedField

section GeneralConstruction

variable {K : Type*} [Field K]

/-- The trace rational function `∑ i ∈ Finset.range (r + 1), (φ ^ i) X` associated with a
`K`-automorphism `φ` of `K(X)` of order `r + 1`. -/
noncomputable def galoisTraceRatFunc (φ : RatFunc K ≃ₐ[K] RatFunc K) (r : ℕ) : RatFunc K :=
  ∑ i ∈ Finset.range (r + 1), (φ ^ i) RatFunc.X

lemma galoisTraceRatFunc_def (φ : RatFunc K ≃ₐ[K] RatFunc K) (r : ℕ) :
    galoisTraceRatFunc φ r = ∑ i ∈ Finset.range (r + 1), (φ ^ i) RatFunc.X := by rfl

private lemma algEquiv_apply_C (σ : RatFunc K ≃ₐ[K] RatFunc K) (c : K) :
    σ (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]

private lemma X_add_C_ne_zero (d : K) : (RatFunc.X + RatFunc.C d : RatFunc K) ≠ 0 := by
  simpa using RatFunc.C_mul_X_add_C_ne_zero (K := K) (c := 1) (d := d) (Or.inl one_ne_zero)

private lemma eq_frac_of_nonAffine (σ : RatFunc K ≃ₐ[K] RatFunc K)
    (hnonaff : ∀ u v : K, σ RatFunc.X ≠ RatFunc.C u * RatFunc.X + RatFunc.C v) :
    ∃ a b d : K, a * d ≠ b ∧
      σ RatFunc.X =
        (RatFunc.C a * RatFunc.X + RatFunc.C b) / (RatFunc.X + RatFunc.C d) := by
  cases h : RatFunc.autEquivAffineSumFrac σ with
  | inl p =>
      have heq := (RatFunc.autEquivAffineSumFrac_apply_eq_inl_iff σ p).mp h
      exact absurd heq (hnonaff p.1.1 p.1.2)
  | inr p =>
      have heq := (RatFunc.autEquivAffineSumFrac_apply_eq_inr_iff σ p).mp h
      exact ⟨p.1.1, p.1.2.1, p.1.2.2, p.2, heq⟩

/-- Every Möbius automorphism `(a X + b) / (c X + d)` with `c ≠ 0` is non-affine. -/
theorem mobiusAutOf_nonAffine {a b c d : K} (hdet : a * d - b * c ≠ 0) (hc : c ≠ 0) :
    ∀ u v : K, RatFunc.mobiusAutOf hdet RatFunc.X ≠ RatFunc.C u * RatFunc.X + RatFunc.C v := by
  intro u v heq
  rw [RatFunc.mobiusAutOf_X, RatFunc.mobiusOf_def,
    div_eq_iff (RatFunc.mobiusOf_den_ne_zero hdet)] at heq
  have hpoly : Polynomial.C a * Polynomial.X + Polynomial.C b =
      (Polynomial.C u * Polynomial.X + Polynomial.C v) *
        (Polynomial.C c * Polynomial.X + Polynomial.C d) := by
    apply RatFunc.algebraMap_injective K
    simp only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    exact heq
  have h2 := congrArg (fun p : K[X] ↦ p.coeff 2) hpoly
  have h1 := congrArg (fun p : K[X] ↦ p.coeff 1) hpoly
  have h0 := congrArg (fun p : K[X] ↦ p.coeff 0) hpoly
  have hc2 : u * c = 0 := by
    have hcoeff : (Polynomial.C a * Polynomial.X + Polynomial.C b).coeff 2 = 0 := by
      simp
    rw [hcoeff] at h2
    have hrhs : ((Polynomial.C u * Polynomial.X + Polynomial.C v) *
        (Polynomial.C c * Polynomial.X + Polynomial.C d)).coeff 2 = u * c := by
      have hexp : (Polynomial.C u * Polynomial.X + Polynomial.C v) *
          (Polynomial.C c * Polynomial.X + Polynomial.C d) =
          Polynomial.C (u * c) * Polynomial.X ^ 2 +
            Polynomial.C (u * d + v * c) * Polynomial.X + Polynomial.C (v * d) := by
        simp only [map_mul, map_add]; ring
      rw [hexp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp
    rw [hrhs] at h2
    exact h2.symm
  have hu0 : u = 0 := (mul_eq_zero.mp hc2).resolve_right hc
  subst hu0
  have ha : a = v * c := by
    have hexp : (Polynomial.C (0 : K) * Polynomial.X + Polynomial.C v) *
        (Polynomial.C c * Polynomial.X + Polynomial.C d) =
        Polynomial.C (v * c) * Polynomial.X + Polynomial.C (v * d) := by
      simp only [map_zero, zero_mul, zero_add, map_mul]; ring
    rw [hexp] at h1
    simpa [Polynomial.coeff_X] using h1
  have hb : b = v * d := by
    have hexp : (Polynomial.C (0 : K) * Polynomial.X + Polynomial.C v) *
        (Polynomial.C c * Polynomial.X + Polynomial.C d) =
        Polynomial.C (v * c) * Polynomial.X + Polynomial.C (v * d) := by
      simp only [map_zero, zero_mul, zero_add, map_mul]; ring
    rw [hexp] at h0
    simpa [Polynomial.coeff_X] using h0
  apply hdet
  rw [ha, hb]
  ring

private lemma nonAffine_pow_two_eq_one_of_add_eq_zero {φ : RatFunc K ≃ₐ[K] RatFunc K}
    {a b d : K} (hdet : a * d ≠ b) (had : a + d = 0)
    (hφ : φ RatFunc.X =
      (RatFunc.C a * RatFunc.X + RatFunc.C b) / (RatFunc.X + RatFunc.C d)) :
    φ ^ 2 = 1 := by
  have hd : d = -a := eq_neg_of_add_eq_zero_right had
  have hden0 : a ^ 2 + b ≠ 0 := by
    intro h0
    apply hdet
    rw [hd]
    linear_combination -h0
  have hden1 : (RatFunc.X - RatFunc.C a : RatFunc K) ≠ 0 := by
    simpa [sub_eq_add_neg, map_neg] using X_add_C_ne_zero (-a)
  have hden2 : (RatFunc.C (a ^ 2 + b) : RatFunc K) ≠ 0 := by
    intro h0
    exact hden0 (RatFunc.C_injective (by simpa using h0))
  apply RatFunc.algEquiv_ext
  rw [AlgEquiv.one_apply, sq, AlgEquiv.mul_apply, hφ, hd, map_neg, ← sub_eq_add_neg]
  conv_lhs =>
    simp only [map_div₀, map_add, map_mul, map_sub, algEquiv_apply_C]
    rw [hφ, hd, map_neg, ← sub_eq_add_neg]
  have hnum_eq : RatFunc.C a * ((RatFunc.C a * RatFunc.X + RatFunc.C b) /
      (RatFunc.X - RatFunc.C a)) + RatFunc.C b =
      (RatFunc.C (a ^ 2 + b) * RatFunc.X) / (RatFunc.X - RatFunc.C a) := by
    field_simp [hden1]
    simp only [map_add, map_pow]
    ring
  have hden_eq : (RatFunc.C a * RatFunc.X + RatFunc.C b) / (RatFunc.X - RatFunc.C a) -
      RatFunc.C a =
      RatFunc.C (a ^ 2 + b) / (RatFunc.X - RatFunc.C a) := by
    field_simp [hden1]
    simp only [map_add, map_pow]
    ring
  rw [hnum_eq, hden_eq]
  field_simp [hden1, hden2]

/-- Every nontrivial iterate `φ ^ i` (`1 ≤ i ≤ r`) of a non-affine automorphism `φ` of order
`r + 1` is non-affine (`maina.tex:1349-1360`). -/
theorem pow_nonAffine_of_orderOf {φ : RatFunc K ≃ₐ[K] RatFunc K} {r : ℕ}
    (hr : 1 ≤ r) (hord : orderOf φ = r + 1)
    (hnonaff : ∀ u v : K, φ RatFunc.X ≠ RatFunc.C u * RatFunc.X + RatFunc.C v)
    {i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    ∀ u v : K, (φ ^ i) RatFunc.X ≠ RatFunc.C u * RatFunc.X + RatFunc.C v := by
  obtain ⟨a, b, d, hdet, hφ⟩ := eq_frac_of_nonAffine φ hnonaff
  intro u v haff
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_mul, zero_add] at haff
    have hXv : RatFunc.X = RatFunc.C v := (φ ^ i).injective (by
      rw [haff, algEquiv_apply_C])
    have hcoeff := congrArg (fun z : RatFunc K ↦ z.num.coeff 1) hXv
    simp only [RatFunc.num_X, RatFunc.num_C, Polynomial.coeff_X_one,
      Polynomial.coeff_C_succ] at hcoeff
    exact one_ne_zero hcoeff
  have hcomm : (φ * φ ^ i) RatFunc.X = (φ ^ i * φ) RatFunc.X := by
    rw [← pow_succ', ← pow_succ]
  have hL : (φ * φ ^ i) RatFunc.X =
      (RatFunc.C (u * a + v) * RatFunc.X + RatFunc.C (u * b + v * d)) /
        (RatFunc.X + RatFunc.C d) := by
    rw [AlgEquiv.mul_apply, haff, map_add, map_mul, algEquiv_apply_C, algEquiv_apply_C, hφ]
    have hden : (RatFunc.X + RatFunc.C d : RatFunc K) ≠ 0 := X_add_C_ne_zero d
    field_simp [hden]
    simp only [map_add, map_mul]
    ring
  have hR : (φ ^ i * φ) RatFunc.X =
      (RatFunc.C (a * u) * RatFunc.X + RatFunc.C (a * v + b)) /
        (RatFunc.C u * RatFunc.X + RatFunc.C (v + d)) := by
    rw [AlgEquiv.mul_apply, hφ, map_div₀, map_add, map_mul, map_add, algEquiv_apply_C,
      algEquiv_apply_C, algEquiv_apply_C, haff]
    simp only [map_add, map_mul]
    ring
  rw [hL, hR] at hcomm
  have hden1 : (RatFunc.X + RatFunc.C d : RatFunc K) ≠ 0 := X_add_C_ne_zero d
  have hden2 : (RatFunc.C u * RatFunc.X + RatFunc.C (v + d) : RatFunc K) ≠ 0 :=
    RatFunc.C_mul_X_add_C_ne_zero (Or.inl hu0)
  have hpoly :
      (Polynomial.C (u * a + v) * Polynomial.X + Polynomial.C (u * b + v * d)) *
        (Polynomial.C u * Polynomial.X + Polynomial.C (v + d)) =
      (Polynomial.C (a * u) * Polynomial.X + Polynomial.C (a * v + b)) *
        (Polynomial.X + Polynomial.C d) := by
    apply RatFunc.algebraMap_injective K
    have hdiv := (div_eq_div_iff hden1 hden2).mp hcomm
    simpa only [map_mul, map_add, RatFunc.algebraMap_C, RatFunc.algebraMap_X] using hdiv
  let P₁ : K[X] := Polynomial.C (u * a + v) * Polynomial.X + Polynomial.C (u * b + v * d)
  let Q₂ : K[X] := Polynomial.C u * Polynomial.X + Polynomial.C (v + d)
  let lin : K[X] := Polynomial.X - Polynomial.C (-d)
  have hlin_eq : lin = Polynomial.X + Polynomial.C d := by
    simp [lin, sub_eq_add_neg]
  have hdvd : lin ∣ P₁ * Q₂ := by
    refine ⟨Polynomial.C (a * u) * Polynomial.X + Polynomial.C (a * v + b), ?_⟩
    rw [hlin_eq, hpoly, mul_comm]
  have hnotdvd : ¬ lin ∣ P₁ := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    have hev : P₁.eval (-d) = u * (b - a * d) := by
      simp [P₁]
      ring
    rw [hev]
    exact mul_ne_zero hu0 (sub_ne_zero.mpr hdet.symm)
  have hlin_dvd_Q₂ : lin ∣ Q₂ :=
    ((Polynomial.irreducible_X_sub_C (-d)).prime.dvd_or_dvd hdvd).resolve_left hnotdvd
  have hQ₂_eval : Q₂.eval (-d) = 0 := Polynomial.dvd_iff_isRoot.mp hlin_dvd_Q₂
  have hvd : v + d = u * d := by
    have h0 : u * (-d) + (v + d) = 0 := by simpa [Q₂] using hQ₂_eval
    linear_combination h0
  have hQ₂_eq : Q₂ = Polynomial.C u * (Polynomial.X + Polynomial.C d) := by
    simp only [Q₂, mul_add, ← map_mul, ← hvd]
  have hlin_ne : (Polynomial.X + Polynomial.C d : K[X]) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : K[X] ↦ p.coeff 1) h0
    simp at hcoeff
  have hP₁_mul : P₁ * Polynomial.C u =
      Polynomial.C (a * u) * Polynomial.X + Polynomial.C (a * v + b) := by
    apply mul_right_cancel₀ hlin_ne
    calc
      P₁ * Polynomial.C u * (Polynomial.X + Polynomial.C d)
          = P₁ * (Polynomial.C u * (Polynomial.X + Polynomial.C d)) := by ring
      _ = P₁ * Q₂ := by rw [← hQ₂_eq]
      _ = (Polynomial.C (a * u) * Polynomial.X + Polynomial.C (a * v + b)) *
            (Polynomial.X + Polynomial.C d) := hpoly
  have hcoeff1 := congrArg (fun p : K[X] ↦ p.coeff 1) hP₁_mul
  have huav : (u * a + v) * u = a * u := by
    simpa [P₁, Polynomial.coeff_X] using hcoeff1
  have huav' : u * a + v = a := mul_right_cancel₀ hu0 huav
  have hprod0 : (u - 1) * (a + d) = 0 := by
    calc
      (u - 1) * (a + d) = (u * a + v - a) + (u * d - (v + d)) := by ring
      _ = 0 := by rw [huav', hvd]; ring
  rcases mul_eq_zero.mp hprod0 with hu1 | had0
  · have hu_eq : u = 1 := sub_eq_zero.mp hu1
    have hv_eq : v = 0 := by linear_combination hvd + d * hu1
    rw [hu_eq, hv_eq, map_one, one_mul, map_zero, add_zero] at haff
    have hpow1 : φ ^ i = 1 := RatFunc.algEquiv_ext (by simpa using haff)
    exact pow_ne_one_of_lt_orderOf (by omega) (by omega) hpow1
  · have hφ2 : φ ^ 2 = 1 := nonAffine_pow_two_eq_one_of_add_eq_zero hdet had0 hφ
    have hdvd2 : orderOf φ ∣ 2 := orderOf_dvd_of_pow_eq_one hφ2
    have hle2 : r + 1 ≤ 2 := hord ▸ Nat.le_of_dvd (by decide) hdvd2
    have hi_eq1 : i = 1 := by omega
    subst hi_eq1
    rw [pow_one] at haff
    exact hnonaff u v haff

/-- Distinctness of poles `d_i` (`1 ≤ i < j ≤ r`) for the fractional representations of iterates
`φ ^ i` (`maina.tex:1362-1364`). -/
theorem exists_frac_params_pairwise_distinct_of_orderOf {φ : RatFunc K ≃ₐ[K] RatFunc K} {r : ℕ}
    (hr : 1 ≤ r) (hord : orderOf φ = r + 1)
    (hnonaff : ∀ u v : K, φ RatFunc.X ≠ RatFunc.C u * RatFunc.X + RatFunc.C v) :
    ∃ a b d : ℕ → K,
      (∀ i, 1 ≤ i → i ≤ r →
        a i * d i ≠ b i ∧
        (φ ^ i) RatFunc.X = (RatFunc.C (a i) * RatFunc.X + RatFunc.C (b i)) /
          (RatFunc.X + RatFunc.C (d i))) ∧
      (∀ i j, 1 ≤ i → i < j → j ≤ r → d i ≠ d j) := by
  classical
  have hpow : ∀ i, 1 ≤ i → i ≤ r →
      ∃ a' b' d' : K, a' * d' ≠ b' ∧
        (φ ^ i) RatFunc.X =
          (RatFunc.C a' * RatFunc.X + RatFunc.C b') / (RatFunc.X + RatFunc.C d') :=
    fun i hi1 hir ↦
      eq_frac_of_nonAffine (φ ^ i) (pow_nonAffine_of_orderOf hr hord hnonaff hi1 hir)
  let a : ℕ → K := fun i ↦ if h : 1 ≤ i ∧ i ≤ r then Classical.choose (hpow i h.1 h.2) else 0
  let b : ℕ → K := fun i ↦
    if h : 1 ≤ i ∧ i ≤ r then Classical.choose (Classical.choose_spec (hpow i h.1 h.2)) else 0
  let d : ℕ → K := fun i ↦
    if h : 1 ≤ i ∧ i ≤ r then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hpow i h.1 h.2)))
    else 0
  have hfrac : ∀ i, 1 ≤ i → i ≤ r →
      a i * d i ≠ b i ∧
      (φ ^ i) RatFunc.X = (RatFunc.C (a i) * RatFunc.X + RatFunc.C (b i)) /
        (RatFunc.X + RatFunc.C (d i)) := by
    intro i hi1 hir
    have hi : 1 ≤ i ∧ i ≤ r := ⟨hi1, hir⟩
    dsimp only [a, b, d]
    split_ifs
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpow i hi1 hir)))
  refine ⟨a, b, d, hfrac, fun i j hi1 hij hjr hd_eq ↦ ?_⟩
  have hji1 : 1 ≤ j - i := by omega
  have hjir : j - i ≤ r := by omega
  let a' := a (j - i)
  let b' := b (j - i)
  let d' := d (j - i)
  obtain ⟨hdet', hji⟩ := hfrac (j - i) hji1 hjir
  obtain ⟨hdeti, hi⟩ := hfrac i hi1 (by omega)
  obtain ⟨hdetj, hj⟩ := hfrac j (by omega) hjr
  have hcomp : (φ ^ j) RatFunc.X = (φ ^ i) ((φ ^ (j - i)) RatFunc.X) := by
    rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le]
  rw [hji, map_div₀, map_add, map_mul, map_add, algEquiv_apply_C, algEquiv_apply_C,
    algEquiv_apply_C, hi] at hcomp
  have hden_i : (RatFunc.X + RatFunc.C (d i) : RatFunc K) ≠ 0 := X_add_C_ne_zero (d i)
  have hden_comp :
      (RatFunc.C (a i + d') * RatFunc.X + RatFunc.C (b i + d' * d i) : RatFunc K) ≠ 0 := by
    intro h0
    have hadd_zero : a i + d' = 0 ∧ b i + d' * d i = 0 := by
      by_cases h1 : a i + d' = 0
      · refine ⟨h1, ?_⟩
        rw [h1, map_zero, zero_mul, zero_add] at h0
        exact RatFunc.C_injective (by simpa using h0)
      · exact absurd h0 (RatFunc.C_mul_X_add_C_ne_zero (Or.inl h1))
    apply hdeti
    linear_combination d i * hadd_zero.1 - hadd_zero.2
  have hcomp' : (φ ^ j) RatFunc.X =
      (RatFunc.C (a' * a i + b') * RatFunc.X + RatFunc.C (a' * b i + b' * d i)) /
        (RatFunc.C (a i + d') * RatFunc.X + RatFunc.C (b i + d' * d i)) := by
    rw [hcomp]
    field_simp [hden_i]
    simp only [map_add, map_mul]
    ring
  rw [hj, ← hd_eq] at hcomp'
  have hpoly :
      (Polynomial.C (a j) * Polynomial.X + Polynomial.C (b j)) *
        (Polynomial.C (a i + d') * Polynomial.X + Polynomial.C (b i + d' * d i)) =
      (Polynomial.C (a' * a i + b') * Polynomial.X + Polynomial.C (a' * b i + b' * d i)) *
        (Polynomial.X + Polynomial.C (d i)) := by
    apply RatFunc.algebraMap_injective K
    have hdiv := (div_eq_div_iff hden_i hden_comp).mp hcomp'
    simpa only [map_mul, map_add, RatFunc.algebraMap_C, RatFunc.algebraMap_X] using hdiv
  let lin : K[X] := Polynomial.X - Polynomial.C (-d i)
  have hlin_eq : lin = Polynomial.X + Polynomial.C (d i) := by
    simp [lin, sub_eq_add_neg]
  have hdvd : lin ∣ (Polynomial.C (a j) * Polynomial.X + Polynomial.C (b j)) *
      (Polynomial.C (a i + d') * Polynomial.X + Polynomial.C (b i + d' * d i)) := by
    refine ⟨Polynomial.C (a' * a i + b') * Polynomial.X +
      Polynomial.C (a' * b i + b' * d i), ?_⟩
    rw [hlin_eq, hpoly, mul_comm]
  have hnotdvd : ¬ lin ∣ Polynomial.C (a j) * Polynomial.X + Polynomial.C (b j) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    intro h0
    apply hdetj
    rw [← hd_eq]
    linear_combination -h0
  have hdvd2 :=
    ((Polynomial.irreducible_X_sub_C (-d i)).prime.dvd_or_dvd hdvd).resolve_left hnotdvd
  have heval2 := Polynomial.dvd_iff_isRoot.mp hdvd2
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at heval2
  apply hdeti
  linear_combination -heval2

/-- **Proposition `\ref{gen con}` (degree, `maina.tex:1338`)**:
`ratDeg (galoisTraceRatFunc φ r) = r + 1`. -/
theorem ratDeg_galoisTraceRatFunc {φ : RatFunc K ≃ₐ[K] RatFunc K} {r : ℕ}
    (hr : 1 ≤ r) (hord : orderOf φ = r + 1)
    (hnonaff : ∀ u v : K, φ RatFunc.X ≠ RatFunc.C u * RatFunc.X + RatFunc.C v) :
    ratDeg (galoisTraceRatFunc φ r) = r + 1 := by
  obtain ⟨a, b, d, hfrac, hdist⟩ :=
    exists_frac_params_pairwise_distinct_of_orderOf hr hord hnonaff
  let I : Finset ℕ := Finset.Icc 1 r
  let D : K[X] := ∏ i ∈ I, (Polynomial.X + Polynomial.C (d i))
  let N : K[X] := Polynomial.X * D +
    ∑ i ∈ I, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)) *
      ∏ j ∈ I.erase i, (Polynomial.X + Polynomial.C (d j))
  have hD_monic : D.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ by
      simpa [sub_eq_add_neg, map_neg] using Polynomial.monic_X_sub_C (-d i)
  have hD_ne : D ≠ 0 := hD_monic.ne_zero
  have hD_deg : D.natDegree = r := by
    have hlin : ∀ i ∈ I, (Polynomial.X + Polynomial.C (d i) : K[X]).Monic := fun i _ ↦ by
      simpa [sub_eq_add_neg, map_neg] using Polynomial.monic_X_sub_C (-d i)
    have hsum := Polynomial.natDegree_prod_of_monic I (fun i ↦ Polynomial.X + Polynomial.C (d i))
      hlin
    change D.natDegree = _ at hsum
    rw [hsum]
    have h1 : ∀ i ∈ I, (Polynomial.X + Polynomial.C (d i) : K[X]).natDegree = 1 := fun i _ ↦ by
      simp
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    simp [I]
  have hN_deg : N.natDegree = r + 1 := by
    have hX_D : (Polynomial.X * D).natDegree = r + 1 := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hD_ne, Polynomial.natDegree_X, hD_deg,
        add_comm]
    have hsum_deg : (∑ i ∈ I, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)) *
        ∏ j ∈ I.erase i, (Polynomial.X + Polynomial.C (d j))).natDegree ≤ r := by
      refine (Polynomial.natDegree_sum_le I _).trans
        ((Finset.fold_max_le _).mpr ⟨Nat.zero_le _, fun i hi ↦ ?_⟩)
      have hterm1 : (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i) : K[X]).natDegree ≤
          1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_le (a i) _).trans (by simp)
        · simp
      have hterm2 : (∏ j ∈ I.erase i, (Polynomial.X + Polynomial.C (d j))).natDegree ≤ r - 1 := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        have h1 : ∀ j ∈ I.erase i, (Polynomial.X + Polynomial.C (d j) : K[X]).natDegree = 1 :=
          fun j _ ↦ by simp
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem hi]
        simp [I]
      exact Polynomial.natDegree_mul_le.trans (by omega)
    rw [show N = Polynomial.X * D + _ from rfl,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (hsum_deg.trans_lt (by omega)), hX_D]
  have hcop : IsCoprime N D := by
    refine IsCoprime.prod_right fun j hj ↦ ?_
    have hj_bounds : 1 ≤ j ∧ j ≤ r := Finset.mem_Icc.mp hj
    have hlin_irr : Irreducible (Polynomial.X + Polynomial.C (d j) : K[X]) := by
      simpa [sub_eq_add_neg, map_neg] using Polynomial.irreducible_X_sub_C (-d j)
    refine (Irreducible.coprime_iff_not_dvd hlin_irr).mpr (fun hdvd ↦ ?_) |>.symm
    have heval : N.eval (-d j) = 0 := by
      rw [← sub_neg_eq_add, ← map_neg] at hdvd
      exact Polynomial.dvd_iff_isRoot.mp hdvd
    have hD_eval : D.eval (-d j) = 0 := by
      rw [show D = ∏ i ∈ I, (Polynomial.X + Polynomial.C (d i)) from rfl,
        Polynomial.eval_prod]
      exact Finset.prod_eq_zero hj (by simp)
    have hsum_eval : ∑ i ∈ I, ((Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)) *
          ∏ k ∈ I.erase i, (Polynomial.X + Polynomial.C (d k))).eval (-d j) =
        (b j - a j * d j) * ∏ k ∈ I.erase j, (-d j + d k) := by
      rw [Finset.sum_eq_single j]
      · simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_prod]
        ring
      · intro i hi hij
        have hj_mem : j ∈ I.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
        have hp0 : (∏ k ∈ I.erase i, (Polynomial.X + Polynomial.C (d k))).eval (-d j) = 0 := by
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero hj_mem (by simp)
        simp only [Polynomial.eval_mul, hp0, mul_zero]
      · intro hnot; exact absurd hj hnot
    have hNeval : N.eval (-d j) = (b j - a j * d j) * ∏ k ∈ I.erase j, (-d j + d k) := by
      dsimp only [N]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, hD_eval, mul_zero,
        zero_add, Polynomial.eval_finsetSum]
      exact hsum_eval
    rw [hNeval] at heval
    rcases mul_eq_zero.mp heval with hba | hprod
    · exact (hfrac j hj_bounds.1 hj_bounds.2).1 (by linear_combination -hba)
    · obtain ⟨k, hk, hk0⟩ := Finset.prod_eq_zero_iff.mp hprod
      obtain ⟨hkne, hkI⟩ := Finset.mem_erase.mp hk
      obtain ⟨hk1, hkr⟩ := Finset.mem_Icc.mp hkI
      have hdk : d k = d j := by linear_combination hk0
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · exact hdist k j hk1 hlt hj_bounds.2 hdk
      · exact hdist j k hj_bounds.1 hgt hkr hdk.symm
  have hh_eq : galoisTraceRatFunc φ r =
      algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D := by
    rw [galoisTraceRatFunc_def]
    have hsplit : Finset.range (r + 1) = insert 0 I := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc, I]
      omega
    rw [hsplit, Finset.sum_insert (by simp [I]), pow_zero, AlgEquiv.one_apply]
    have hD_alg : (algebraMap K[X] (RatFunc K) D) ≠ 0 := RatFunc.algebraMap_ne_zero hD_ne
    refine (eq_div_iff hD_alg).mpr ?_
    rw [add_mul, Finset.sum_mul]
    have hN_alg : algebraMap K[X] (RatFunc K) N =
        RatFunc.X * algebraMap K[X] (RatFunc K) D +
          ∑ i ∈ I, (RatFunc.C (a i) * RatFunc.X + RatFunc.C (b i)) *
            algebraMap K[X] (RatFunc K)
              (∏ j ∈ I.erase i, (Polynomial.X + Polynomial.C (d j))) := by
      simp only [N, map_add, map_mul, map_sum, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [hN_alg]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
    rw [(hfrac i hi1 hir).2]
    have hD_prod : algebraMap K[X] (RatFunc K) D =
        (RatFunc.X + RatFunc.C (d i)) *
          algebraMap K[X] (RatFunc K)
            (∏ j ∈ I.erase i, (Polynomial.X + Polynomial.C (d j))) := by
      rw [show D = (Polynomial.X + Polynomial.C (d i)) *
          ∏ j ∈ I.erase i, (Polynomial.X + Polynomial.C (d j)) from
        (Finset.mul_prod_erase I (fun j ↦ Polynomial.X + Polynomial.C (d j)) hi).symm]
      simp only [map_mul, map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [hD_prod, div_mul_eq_mul_div, mul_left_comm,
      mul_div_cancel_left₀ _ (X_add_C_ne_zero (d i))]
  rw [hh_eq, ratDeg_eq_max_natDegree_of_isCoprime hcop hD_ne, hN_deg, hD_deg]
  omega

private lemma smul_galoisTraceRatFunc {φ : RatFunc K ≃ₐ[K] RatFunc K} {r : ℕ}
    (hord : orderOf φ = r + 1) :
    φ (galoisTraceRatFunc φ r) = galoisTraceRatFunc φ r := by
  rw [galoisTraceRatFunc_def, map_sum]
  have h1 : ∑ i ∈ Finset.range (r + 1), φ ((φ ^ i) RatFunc.X) =
      ∑ i ∈ Finset.range (r + 1), (φ ^ (i + 1)) RatFunc.X :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← AlgEquiv.mul_apply, ← pow_succ']
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ', pow_zero, AlgEquiv.one_apply]
  have hpow : φ ^ (r + 1) = 1 := hord ▸ pow_orderOf_eq_one φ
  rw [hpow, AlgEquiv.one_apply, add_comm]

/-- **Proposition `\ref{gen con}` (fixed field, `maina.tex:1339-1342`)**:
`K⟮galoisTraceRatFunc φ r⟯.toSubfield = FixedPoints.subfield (Subgroup.zpowers φ) (RatFunc K)`. -/
theorem adjoin_galoisTraceRatFunc_toSubfield_eq_fixedPoints
    {φ : RatFunc K ≃ₐ[K] RatFunc K} {r : ℕ} (hr : 1 ≤ r) (hord : orderOf φ = r + 1)
    (hnonaff : ∀ u v : K, φ RatFunc.X ≠ RatFunc.C u * RatFunc.X + RatFunc.C v) :
    K⟮galoisTraceRatFunc φ r⟯.toSubfield =
      FixedPoints.subfield (Subgroup.zpowers φ) (RatFunc K) := by
  set h := galoisTraceRatFunc φ r
  set H : Subgroup (RatFunc K ≃ₐ[K] RatFunc K) := Subgroup.zpowers φ
  let Ffix : IntermediateField K (RatFunc K) := IntermediateField.fixedField H
  have hmem_fix : h ∈ Ffix := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
    clear hσ
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
        rw [zpow_add_one, AlgEquiv.mul_apply, smul_galoisTraceRatFunc hord, ih]
    | pred k ih =>
        have hinv : φ⁻¹ h = h := by
          apply φ.injective
          change φ (φ.symm h) = φ h
          rw [AlgEquiv.apply_symm_apply, smul_galoisTraceRatFunc hord]
        rw [zpow_sub_one, AlgEquiv.mul_apply, hinv, ih]
  have hle : K⟮h⟯ ≤ Ffix := IntermediateField.adjoin_simple_le_iff.mpr hmem_fix
  have hfin_order : IsOfFinOrder φ := orderOf_pos_iff.mp (by omega)
  have : Finite H := Finite.of_equiv (Fin (orderOf φ)) (_root_.finEquivZPowers hfin_order)
  let : Fintype H := Fintype.ofFinite H
  have hcardH : Fintype.card H = r + 1 := by
    rw [Fintype.card_congr (_root_.finEquivZPowers hfin_order).symm, Fintype.card_fin, hord]
  have : FaithfulSMul H (RatFunc K) := ⟨fun {σ₁ σ₂} heq ↦ Subtype.ext (AlgEquiv.ext heq)⟩
  let eFix : Ffix ≃+* FixedPoints.subfield H (RatFunc K) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hcomp :
      (algebraMap (FixedPoints.subfield H (RatFunc K)) (RatFunc K)).comp eFix.toRingHom =
        (RingEquiv.refl (RatFunc K)).toRingHom.comp (algebraMap Ffix (RatFunc K)) := by
    ext x
    rfl
  have hrank_fix : Module.finrank Ffix (RatFunc K) = r + 1 := by
    rw [Algebra.finrank_eq_of_equiv_equiv eFix (RingEquiv.refl (RatFunc K)) hcomp,
      FixedPoints.finrank_eq_card H (RatFunc K), hcardH]
  have hrank_h : Module.finrank K⟮h⟯ (RatFunc K) = r + 1 := by
    rw [finrank_adjoin_eq_ratDeg, ratDeg_galoisTraceRatFunc hr hord hnonaff]
  have hneC : ¬ ∃ c : K, h = RatFunc.C c :=
    ratDeg_pos_iff_ne_C.mp (by rw [ratDeg_galoisTraceRatFunc hr hord hnonaff]; omega)
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hneC
  have heq : K⟮h⟯ = Ffix :=
    IntermediateField.eq_of_le_of_finrank_eq' hle (hrank_h.trans hrank_fix.symm)
  exact (toSubfield_adjoin_eq_fixedPoints_iff.mpr heq.symm).symm

/-- **Proposition `\ref{gen con}` (Galois property, `maina.tex:1343-1344`)**:
`RatFunc K / K⟮galoisTraceRatFunc φ r⟯` is a Galois extension. -/
theorem isGalois_galoisTraceRatFunc {φ : RatFunc K ≃ₐ[K] RatFunc K} {r : ℕ}
    (hr : 1 ≤ r) (hord : orderOf φ = r + 1)
    (hnonaff : ∀ u v : K, φ RatFunc.X ≠ RatFunc.C u * RatFunc.X + RatFunc.C v) :
    IsGalois K⟮galoisTraceRatFunc φ r⟯ (RatFunc K) := by
  have hfin_order : IsOfFinOrder φ := orderOf_pos_iff.mp (by omega)
  have : Finite (Subgroup.zpowers φ) :=
    Finite.of_equiv (Fin (orderOf φ)) (_root_.finEquivZPowers hfin_order)
  exact isGalois_of_fixedPoints_eq
    (adjoin_galoisTraceRatFunc_toSubfield_eq_fixedPoints hr hord hnonaff).symm

/-- **Proposition `\ref{gen con}` (Galois group order, `maina.tex:1365-1372`)**:
`Nat.card (RatFunc K ≃ₐ[K⟮galoisTraceRatFunc φ r⟯] RatFunc K) = r + 1`. -/
theorem card_algEquiv_galoisTraceRatFunc {φ : RatFunc K ≃ₐ[K] RatFunc K} {r : ℕ}
    (hr : 1 ≤ r) (hord : orderOf φ = r + 1)
    (hnonaff : ∀ u v : K, φ RatFunc.X ≠ RatFunc.C u * RatFunc.X + RatFunc.C v) :
    Nat.card (RatFunc K ≃ₐ[K⟮galoisTraceRatFunc φ r⟯] RatFunc K) = r + 1 := by
  have : IsGalois K⟮galoisTraceRatFunc φ r⟯ (RatFunc K) :=
    isGalois_galoisTraceRatFunc hr hord hnonaff
  have hneC : ¬ ∃ c : K, galoisTraceRatFunc φ r = RatFunc.C c :=
    ratDeg_pos_iff_ne_C.mp (by rw [ratDeg_galoisTraceRatFunc hr hord hnonaff]; omega)
  have : FiniteDimensional K⟮galoisTraceRatFunc φ r⟯ (RatFunc K) :=
    finiteDimensional_of_ne_C _ hneC
  rw [IsGalois.card_aut_eq_finrank, finrank_adjoin_eq_ratDeg,
    ratDeg_galoisTraceRatFunc hr hord hnonaff]

/-- Explicit cyclic Galois group isomorphism `Subgroup.zpowers φ ≃* Gal(K(X) / K(h))` for
Theorem `\ref{gen con}`. -/
noncomputable def zpowersEquivAlgEquivGaloisTrace {φ : RatFunc K ≃ₐ[K] RatFunc K} {r : ℕ}
    (hr : 1 ≤ r) (hord : orderOf φ = r + 1)
    (hnonaff : ∀ u v : K, φ RatFunc.X ≠ RatFunc.C u * RatFunc.X + RatFunc.C v) :
    Subgroup.zpowers φ ≃* (RatFunc K ≃ₐ[K⟮galoisTraceRatFunc φ r⟯] RatFunc K) :=
  have hfin_order : IsOfFinOrder φ := orderOf_pos_iff.mp (by omega)
  have : Finite (Subgroup.zpowers φ) :=
    Finite.of_equiv (Fin (orderOf φ)) (_root_.finEquivZPowers hfin_order)
  subgroupEquivAlgEquivOfFixedFieldEq
    (adjoin_galoisTraceRatFunc_toSubfield_eq_fixedPoints hr hord hnonaff).symm

@[simp]
theorem coe_zpowersEquivAlgEquivGaloisTrace_apply {φ : RatFunc K ≃ₐ[K] RatFunc K} {r : ℕ}
    (hr : 1 ≤ r) (hord : orderOf φ = r + 1)
    (hnonaff : ∀ u v : K, φ RatFunc.X ≠ RatFunc.C u * RatFunc.X + RatFunc.C v)
    (σ : Subgroup.zpowers φ) (z : RatFunc K) :
    zpowersEquivAlgEquivGaloisTrace hr hord hnonaff σ z = σ.1 z := by
  rfl

/-- Bundled Proposition `\ref{gen con}` (`maina.tex:1330-1345`) for a general non-affine
automorphism `φ` of order `r + 1`. -/
theorem galoisTraceRatFunc_spec {φ : RatFunc K ≃ₐ[K] RatFunc K} {r : ℕ}
    (hr : 1 ≤ r) (hord : orderOf φ = r + 1)
    (hnonaff : ∀ u v : K, φ RatFunc.X ≠ RatFunc.C u * RatFunc.X + RatFunc.C v) :
    ratDeg (galoisTraceRatFunc φ r) = r + 1 ∧
      K⟮galoisTraceRatFunc φ r⟯.toSubfield =
        FixedPoints.subfield (Subgroup.zpowers φ) (RatFunc K) ∧
      IsGalois K⟮galoisTraceRatFunc φ r⟯ (RatFunc K) ∧
      Nat.card (RatFunc K ≃ₐ[K⟮galoisTraceRatFunc φ r⟯] RatFunc K) = r + 1 :=
  ⟨ratDeg_galoisTraceRatFunc hr hord hnonaff,
    adjoin_galoisTraceRatFunc_toSubfield_eq_fixedPoints hr hord hnonaff,
    isGalois_galoisTraceRatFunc hr hord hnonaff,
    card_algEquiv_galoisTraceRatFunc hr hord hnonaff⟩

/-- Corollary of Theorem `\ref{gen con}` for `RatFunc.mobiusAutOf hdet` when `c ≠ 0`. -/
theorem galoisTraceRatFunc_mobiusAutOf_spec {a b c d : K}
    (hdet : a * d - b * c ≠ 0) (hc : c ≠ 0) {r : ℕ} (hr : 1 ≤ r)
    (hord : orderOf (RatFunc.mobiusAutOf hdet) = r + 1) :
    ratDeg (galoisTraceRatFunc (RatFunc.mobiusAutOf hdet) r) = r + 1 ∧
      K⟮galoisTraceRatFunc (RatFunc.mobiusAutOf hdet) r⟯.toSubfield =
        FixedPoints.subfield (Subgroup.zpowers (RatFunc.mobiusAutOf hdet)) (RatFunc K) ∧
      IsGalois K⟮galoisTraceRatFunc (RatFunc.mobiusAutOf hdet) r⟯ (RatFunc K) ∧
      Nat.card
          (RatFunc K ≃ₐ[K⟮galoisTraceRatFunc (RatFunc.mobiusAutOf hdet) r⟯] RatFunc K) =
        r + 1 :=
  galoisTraceRatFunc_spec hr hord (mobiusAutOf_nonAffine hdet hc)

end GeneralConstruction

end Papers.arxiv_2605_11465
