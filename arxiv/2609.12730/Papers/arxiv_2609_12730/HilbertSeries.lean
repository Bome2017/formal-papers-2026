module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paramhans Kushwaha, "On the Hilbert Series
   and Multiplicity of Generalized Binomial Edge Ideals", arXiv:2609.12730,
   https://arxiv.org/abs/2609.12730. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.PrimaryDecomposition
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Papers.arxiv_2609_12730.Defs

import PaperLib.NumberTheory.DiophantineApproximation.HilbertBezout
import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
import PaperLib.RingTheory.KrullDimension.Product
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Hilbert–Serre Theory, Numerator Polynomials, and Hilbert Coefficients

This module develops, under standard Lean axioms, the graded Hilbert-series, Krull-dimension,
height, and Hilbert-coefficient infrastructure needed throughout the paper:

* Exact height–dimension duality `ht(I) + dim(S / I) = |ι|` in polynomial rings `S = K[ι]` over a
  field `K`, monotonicity and union/intersection laws for `krullDimQuotient`, and height
  invariance under radical.
* The Hilbert–Serre rational form `hilbertSeries K I * (1 - t)^d = Q(t)` with `d = dim(S / I)` and
  `Q(1) ≥ 1` (`hilbertNumerator K I`), uniqueness of the reduced rational numerator, the rational
  Hilbert polynomial `hilbertPolyRat K I` in the shifted binomial basis, and the integer Hilbert
  coefficients `hilbertCoeff K I j = Q^{(j)}(1)/j!`.

## Main declarations

* `Papers.«arxiv-2609.12730».height_add_ringKrullDim_quotient_eq`,
  `Papers.«arxiv-2609.12730».height_toNat_add_krullDimQuotient_eq`,
  `Papers.«arxiv-2609.12730».krullDimQuotient_inf`
* `Papers.«arxiv-2609.12730».exists_hilbertNumerator`,
  `Papers.«arxiv-2609.12730».hilbertNumerator`,
  `Papers.«arxiv-2609.12730».hilbertPolyRat`,
  `Papers.«arxiv-2609.12730».hilbertCoeff`,
  `Papers.«arxiv-2609.12730».hilbertPolyRat_eq_sum_preHilbertPoly`,
  `Papers.«arxiv-2609.12730».hilbertCoeff_eq_of_mul_one_sub_pow_eq_add_pow_mul`

## Source correspondence

* Section 2.1 (`arx-corrected.tex` lines 138–156): Hilbert–Serre rational form, Hilbert
  polynomial, and Hilbert coefficients `e_j`.
-/

public section

namespace Papers.arxiv_2609_12730

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Height–dimension duality and basic `krullDimQuotient` calculus in `K[ι]` -/

section HeightAndDimension

private lemma ringKrullDim_mvPolynomial_eq (K : Type*) [Field K] {ι : Type*} [Finite ι] :
    ringKrullDim (MvPolynomial ι K) = Nat.card ι := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add]

private lemma mvPolynomial_isNoetherianRing (K : Type*) [Field K] {ι : Type*} [Finite ι] :
    IsNoetherianRing (MvPolynomial ι K) :=
  MvPolynomial.isNoetherianRing_iff.mpr ⟨inferInstance, ‹Finite ι›⟩

/-- In a finitely generated polynomial ring `MvPolynomial ι K` over a field `K`, every proper
ideal `I` satisfies `ht(I) + dim(K[ι] / I) = |ι|`. -/
theorem height_add_ringKrullDim_quotient_eq (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I : Ideal (MvPolynomial ι K)} (hI : I ≠ ⊤) :
    (I.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial ι K ⧸ I) = Nat.card ι := by
  classical
  let : IsNoetherianRing (MvPolynomial ι K) := mvPolynomial_isNoetherianRing K
  have hfin : I.minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial ι K) I
  have hne : I.minimalPrimes.Nonempty := Set.nonempty_coe_sort.mp (Ideal.nonempty_minimalPrimes hI)
  let S : Finset (Ideal (MvPolynomial ι K)) := hfin.toFinset
  have hS : S.Nonempty := by rwa [Set.Finite.toFinset_nonempty]
  have hmem (p : Ideal (MvPolynomial ι K)) : p ∈ S ↔ p ∈ I.minimalPrimes := hfin.mem_toFinset
  let a : Ideal (MvPolynomial ι K) → ℕ := fun p ↦ p.height.toNat
  let b : Ideal (MvPolynomial ι K) → ℕ := fun p ↦ krullDimQuotient K p
  have hab : ∀ p ∈ S, a p + b p = Nat.card ι := by
    intro p hp
    have hpmin : p ∈ I.minimalPrimes := (hmem p).mp hp
    have : p.IsPrime := hpmin.isPrime
    have : Algebra.FiniteType K (MvPolynomial ι K) := inferInstance
    have hsum := Ideal.height_add_ringKrullDim_quotient_of_finiteType K p
    rw [ringKrullDim_mvPolynomial_eq] at hsum
    have hp_le : p.height ≤ Nat.card ι := by
      have := hpmin.isPrime; have := Ideal.height_le_ringKrullDim_of_isPrime (I := p)
      rw [ringKrullDim_mvPolynomial_eq] at this; exact_mod_cast this
    have hp_ne_top : p.height ≠ ⊤ := fun htop ↦
      ENat.top_ne_natCast (Nat.card ι) (top_unique (htop ▸ hp_le)).symm
    have ha_cast : (a p : ℕ∞) = p.height := ENat.natCast_toNat hp_ne_top
    have : Nontrivial (MvPolynomial ι K ⧸ p) :=
      Submodule.Quotient.nontrivial_iff.mpr hpmin.isPrime.ne_top
    have hb_cast : (b p : WithBot ℕ∞) = ringKrullDim (MvPolynomial ι K ⧸ p) :=
      natCast_krullDimQuotient_eq_ringKrullDim K p
    rw [← ha_cast, ← hb_cast] at hsum; exact_mod_cast hsum
  obtain ⟨p₁, hp₁, hmax⟩ := S.exists_max_image b hS
  obtain ⟨p₂, hp₂, hmin⟩ := S.exists_min_image a hS
  have hht_eq : I.height = (a p₂ : ℕ∞) := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_antisymm ?_ (le_iInf₂ fun q hq ↦ ?_)
    · have hle : I.height ≤ p₂.height := by
        rw [Ideal.height_eq_inf_minimalPrimes]; exact iInf₂_le p₂ ((hmem p₂).mp hp₂)
      have hp₂_le : p₂.height ≤ Nat.card ι := by
        have := ((hmem p₂).mp hp₂).isPrime
        have := Ideal.height_le_ringKrullDim_of_isPrime (I := p₂)
        rw [ringKrullDim_mvPolynomial_eq] at this; exact_mod_cast this
      have hp₂_ne : p₂.height ≠ ⊤ := fun htop ↦
        ENat.top_ne_natCast (Nat.card ι) (top_unique (htop ▸ hp₂_le)).symm
      calc ⨅ J ∈ I.minimalPrimes, J.height
          = I.height := (Ideal.height_eq_inf_minimalPrimes I).symm
        _ ≤ p₂.height := hle
        _ = (a p₂ : ℕ∞) := (ENat.natCast_toNat hp₂_ne).symm
    · have hqS : q ∈ S := (hmem q).mpr hq
      have hq_le : q.height ≤ Nat.card ι := by
        have := hq.isPrime; have := Ideal.height_le_ringKrullDim_of_isPrime (I := q)
        rw [ringKrullDim_mvPolynomial_eq] at this; exact_mod_cast this
      have hq_ne : q.height ≠ ⊤ := fun htop ↦
        ENat.top_ne_natCast (Nat.card ι) (top_unique (htop ▸ hq_le)).symm
      rw [← ENat.natCast_toNat hq_ne]; exact_mod_cast hmin q hqS
  have hdim_eq : ringKrullDim (MvPolynomial ι K ⧸ I) = (b p₁ : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient_eq_iSup_minimalPrimes]
    refine le_antisymm (iSup₂_le fun q hq ↦ ?_) ?_
    · have : Nontrivial (MvPolynomial ι K ⧸ q) :=
        Submodule.Quotient.nontrivial_iff.mpr hq.isPrime.ne_top
      rw [← natCast_krullDimQuotient_eq_ringKrullDim K q]
      exact_mod_cast hmax q ((hmem q).mpr hq)
    · have hp₁min := (hmem p₁).mp hp₁
      have : Nontrivial (MvPolynomial ι K ⧸ p₁) :=
        Submodule.Quotient.nontrivial_iff.mpr hp₁min.isPrime.ne_top
      rw [natCast_krullDimQuotient_eq_ringKrullDim K p₁]
      exact le_iSup₂ (f := fun p _ ↦ ringKrullDim (MvPolynomial ι K ⧸ p)) p₁ hp₁min
  have hsum₁ := hab p₁ hp₁; have hsum₂ := hab p₂ hp₂
  have hle_a : a p₂ ≤ a p₁ := hmin p₁ hp₁; have hle_b : b p₂ ≤ b p₁ := hmax p₂ hp₂
  have ha_eq : a p₂ = a p₁ := by omega
  rw [hht_eq, hdim_eq, ha_eq]; exact_mod_cast hsum₁

/-- Natural-number height–dimension duality in `MvPolynomial ι K` (`[Finite ι]`):
`I.height.toNat + krullDimQuotient K I = Nat.card ι` whenever `I ≠ ⊤`. -/
theorem height_toNat_add_krullDimQuotient_eq (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I : Ideal (MvPolynomial ι K)} (hI : I ≠ ⊤) :
    I.height.toNat + krullDimQuotient K I = Nat.card ι := by
  have hsum := height_add_ringKrullDim_quotient_eq K hI
  have : Nontrivial (MvPolynomial ι K ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hI
  have hle : I.height ≤ Nat.card ι := by
    have := Ideal.height_le_ringKrullDim_of_ne_top hI
    rw [ringKrullDim_mvPolynomial_eq] at this; exact_mod_cast this
  have hne : I.height ≠ ⊤ := fun htop ↦
    ENat.top_ne_natCast (Nat.card ι) (top_unique (htop ▸ hle)).symm
  rw [← ENat.natCast_toNat hne, ← natCast_krullDimQuotient_eq_ringKrullDim K I] at hsum
  exact_mod_cast hsum

theorem height_eq_natCast_sub_krullDimQuotient (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I : Ideal (MvPolynomial ι K)} (hI : I ≠ ⊤) :
    I.height = ((Nat.card ι - krullDimQuotient K I : ℕ) : ℕ∞) := by
  have hle : I.height ≤ Nat.card ι := by
    have := Ideal.height_le_ringKrullDim_of_ne_top hI
    rw [ringKrullDim_mvPolynomial_eq] at this; exact_mod_cast this
  have hne : I.height ≠ ⊤ := fun htop ↦
    ENat.top_ne_natCast (Nat.card ι) (top_unique (htop ▸ hle)).symm
  have hsum := height_toNat_add_krullDimQuotient_eq K hI
  rw [← ENat.natCast_toNat hne]; congr 1; omega

@[simp]
theorem krullDimQuotient_top (K : Type*) [Field K] {ι : Type*} :
    krullDimQuotient K (⊤ : Ideal (MvPolynomial ι K)) = 0 := by
  rw [krullDimQuotient_def, ringKrullDim_quotient_top]; rfl

@[simp]
theorem krullDimQuotient_radical (K : Type*) [Field K] {ι : Type*}
    (I : Ideal (MvPolynomial ι K)) :
    krullDimQuotient K I.radical = krullDimQuotient K I := by
  rw [krullDimQuotient_def, krullDimQuotient_def, ringKrullDim_quotient_radical]

theorem height_radical {R : Type*} [CommRing R] (I : Ideal R) :
    I.radical.height = I.height := by
  rw [Ideal.height_eq_inf_minimalPrimes, Ideal.height_eq_inf_minimalPrimes,
    Ideal.radical_minimalPrimes]

theorem krullDimQuotient_mono (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I J : Ideal (MvPolynomial ι K)} (hIJ : I ≤ J) :
    krullDimQuotient K J ≤ krullDimQuotient K I := by
  by_cases hJ : J = ⊤
  · subst hJ; simp
  have hI : I ≠ ⊤ := fun htop ↦ hJ (top_unique (htop ▸ hIJ))
  have : Nontrivial (MvPolynomial ι K ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hI
  have : Nontrivial (MvPolynomial ι K ⧸ J) := Submodule.Quotient.nontrivial_iff.mpr hJ
  have hle : ringKrullDim (MvPolynomial ι K ⧸ J) ≤ ringKrullDim (MvPolynomial ι K ⧸ I) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIJ)
      (Ideal.Quotient.factor_surjective hIJ)
  rw [← natCast_krullDimQuotient_eq_ringKrullDim K J,
    ← natCast_krullDimQuotient_eq_ringKrullDim K I] at hle
  exact_mod_cast hle

theorem krullDimQuotient_inf (K : Type*) [Field K] {ι : Type*} [Finite ι]
    (I J : Ideal (MvPolynomial ι K)) :
    krullDimQuotient K (I ⊓ J) = max (krullDimQuotient K I) (krullDimQuotient K J) := by
  by_cases hI : I = ⊤
  · subst hI; simp
  by_cases hJ : J = ⊤
  · subst hJ; simp
  have hIJ : I ⊓ J ≠ ⊤ := fun h ↦ hI (top_unique (h ▸ inf_le_left))
  have : Nontrivial (MvPolynomial ι K ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hI
  have : Nontrivial (MvPolynomial ι K ⧸ J) := Submodule.Quotient.nontrivial_iff.mpr hJ
  have : Nontrivial (MvPolynomial ι K ⧸ (I ⊓ J)) := Submodule.Quotient.nontrivial_iff.mpr hIJ
  have h := ringKrullDim_quotient_inf I J
  rw [← natCast_krullDimQuotient_eq_ringKrullDim K (I ⊓ J),
    ← natCast_krullDimQuotient_eq_ringKrullDim K I,
    ← natCast_krullDimQuotient_eq_ringKrullDim K J] at h
  have hmax : ((max (krullDimQuotient K I) (krullDimQuotient K J) : ℕ) : WithBot ℕ∞) =
      max (krullDimQuotient K I : WithBot ℕ∞) (krullDimQuotient K J : WithBot ℕ∞) := by
    rcases le_total (krullDimQuotient K I) (krullDimQuotient K J) with hle | hle
    · have hle' : (krullDimQuotient K I : WithBot ℕ∞) ≤ (krullDimQuotient K J : WithBot ℕ∞) := by
        exact_mod_cast hle
      rw [max_eq_right hle, max_eq_right hle']
    · have hle' : (krullDimQuotient K J : WithBot ℕ∞) ≤ (krullDimQuotient K I : WithBot ℕ∞) := by
        exact_mod_cast hle
      rw [max_eq_left hle, max_eq_left hle']
  rw [← hmax] at h
  have h' : (krullDimQuotient K (I ⊓ J) : WithBot ℕ∞) =
      ((max (krullDimQuotient K I) (krullDimQuotient K J) : ℕ) : WithBot ℕ∞) := h
  exact_mod_cast h'

theorem krullDimQuotient_finsetInf (K : Type*) [Field K] {ι α : Type*} [Finite ι]
    (s : Finset α) (f : α → Ideal (MvPolynomial ι K)) :
    krullDimQuotient K (s.inf f) = s.sup (fun a ↦ krullDimQuotient K (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => rw [Finset.inf_insert, Finset.sup_insert, krullDimQuotient_inf, ih]

theorem height_lt_iff_krullDimQuotient_lt (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I J : Ideal (MvPolynomial ι K)} (hI : I ≠ ⊤) (hJ : J ≠ ⊤) (t : ℕ) :
    I.height + t < J.height ↔ krullDimQuotient K J + t < krullDimQuotient K I := by
  rw [height_eq_natCast_sub_krullDimQuotient K hI, height_eq_natCast_sub_krullDimQuotient K hJ]
  have h1 := height_toNat_add_krullDimQuotient_eq K hI
  have h2 := height_toNat_add_krullDimQuotient_eq K hJ
  norm_cast
  omega

end HeightAndDimension

/-! ### Hilbert–Serre theorem, numerator polynomial, and Hilbert coefficients -/

section HilbertSerreAndCoeffs

private noncomputable def quotientPieceRenameFinEquiv (K : Type*) [Field K] {ι : Type*}
    {M : ℕ} (e : ι ≃ Fin M) (I : Ideal (MvPolynomial ι K)) (j : ℕ) :
    TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι K) I j ≃ₗ[K]
      MvPolynomial.GradedQuotient (I.map (MvPolynomial.renameEquiv K e).toRingHom) j := by
  let φ := MvPolynomial.renameEquiv K e
  let I' := I.map φ.toRingHom
  let g : MvPolynomial.homogeneousSubmodule ι K j →ₗ[K] MvPolynomial.GradedQuotient I' j :=
    { toFun := fun p ↦ MvPolynomial.mkGradedQuotient I' j
        ⟨φ p.1, (MvPolynomial.mem_homogeneousSubmodule j _).mpr
          (((MvPolynomial.mem_homogeneousSubmodule j p.1).mp p.2).rename_isHomogeneous)⟩
      map_add' := fun a b ↦ by
        rw [← map_add]; congr 1; exact Subtype.ext (map_add φ a.1 b.1)
      map_smul' := fun r a ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; exact Subtype.ext (map_smul φ r a.1) }
  have hg_ker : LinearMap.ker g =
      (I.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule ι K j).subtype := by
    ext ⟨p, hp⟩
    simp only [LinearMap.mem_ker, g, LinearMap.coe_mk, AddHom.coe_mk,
      MvPolynomial.mkGradedQuotient_eq_zero_iff, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.restrictScalars_mem]
    refine ⟨fun h ↦ ?_, fun hpI ↦ Ideal.mem_map_of_mem φ.toRingHom hpI⟩
    rw [Ideal.mem_map_iff_of_surjective φ.toRingHom φ.surjective] at h
    rcases h with ⟨q, hq, hEq⟩
    exact (φ.injective hEq) ▸ hq
  have hg_surj : Function.Surjective g := by
    intro y
    obtain ⟨⟨q, hq⟩, rfl⟩ := MvPolynomial.mkGradedQuotient_surjective I' j y
    let p : MvPolynomial ι K := φ.symm q
    have hp : p.IsHomogeneous j :=
      ((MvPolynomial.mem_homogeneousSubmodule j q).mp hq).rename_isHomogeneous
    refine ⟨⟨p, (MvPolynomial.mem_homogeneousSubmodule j p).mpr hp⟩, ?_⟩
    change MvPolynomial.mkGradedQuotient I' j _ = MvPolynomial.mkGradedQuotient I' j _
    congr 1; exact Subtype.ext (φ.apply_symm_apply q)
  let h : MvPolynomial.homogeneousSubmodule ι K j →ₗ[K]
      TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι K) I j :=
    { toFun := fun p ↦ ⟨Ideal.Quotient.mk I p.1,
        TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I p.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add (Ideal.Quotient.mk I) _ _)
      map_smul' := fun r a ↦ Subtype.ext (map_smul (Ideal.Quotient.mkₐ K I) r a.1) }
  have hh_ker : LinearMap.ker h =
      (I.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule ι K j).subtype := by
    ext ⟨p, hp⟩
    simp [h, Ideal.Quotient.eq_zero_iff_mem]
  have hh_surj : Function.Surjective h := by
    rintro ⟨y, hy⟩
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ I).mp hy
    exact ⟨⟨p, hp⟩, rfl⟩
  let eq1 := h.quotKerEquivOfSurjective hh_surj
  let eq2 := g.quotKerEquivOfSurjective hg_surj
  exact eq1.symm.trans ((Submodule.quotEquivOfEq _ _ (hh_ker.trans hg_ker.symm)).trans eq2)

private lemma hilbertFun_eq_hilbertFunction_map_renameEquiv (K : Type*) [Field K] {ι : Type*}
    {M : ℕ} (e : ι ≃ Fin M) (I : Ideal (MvPolynomial ι K)) (j : ℕ) :
    hilbertFun K I j =
      MvPolynomial.hilbertFunction (I.map (MvPolynomial.renameEquiv K e).toRingHom) j := by
  rw [hilbertFun_def, MvPolynomial.hilbertFunction_def]
  exact (quotientPieceRenameFinEquiv K e I j).finrank_eq

private lemma isHomogeneous_map_renameEquiv {K : Type*} [Field K] {ι τ : Type*}
    (e : ι ≃ τ) {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) :
    (I.map (MvPolynomial.renameEquiv K e).toRingHom).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule τ K) := by
  let φ := MvPolynomial.renameEquiv K e
  intro n g hg
  rw [Ideal.mem_map_iff_of_surjective φ.toRingHom φ.surjective] at hg ⊢
  rcases hg with ⟨f, hf, rfl⟩
  have hf_n := hI n hf
  refine ⟨(DirectSum.decompose (MvPolynomial.homogeneousSubmodule ι K) f n : MvPolynomial ι K),
    hf_n, ?_⟩
  have h1 : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule ι K) f n :
      MvPolynomial ι K) = MvPolynomial.homogeneousComponent n f := by
    rw [← DirectSum.Decomposition.decompose'_eq]
    exact MvPolynomial.decomposition.decompose'_apply f n
  have h2 : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule τ K)
      (φ.toRingEquiv.toRingHom f) n :
      MvPolynomial τ K) = MvPolynomial.homogeneousComponent n (φ f) := by
    rw [← DirectSum.Decomposition.decompose'_eq]
    exact MvPolynomial.decomposition.decompose'_apply (φ f) n
  rw [h1, h2]
  exact MvPolynomial.rename_homogeneousComponent n f

private lemma coeff_X_pow_mul_invOneSubPow (k t : ℕ) :
    PowerSeries.coeff t
        ((PowerSeries.X : PowerSeries ℤ) ^ k * (PowerSeries.invOneSubPow ℤ (k + 1)).val) =
      (t.choose k : ℤ) := by
  rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_X_pow_mul']
  split_ifs with hk
  · rw [PowerSeries.coeff_mk, Nat.add_sub_cancel' hk]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk), Nat.cast_zero]

private lemma exists_poly_mul_one_sub_pow (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) :
    ∃ (N : ℕ) (Q : Polynomial ℤ),
      hilbertSeries K I * (1 - PowerSeries.X) ^ N = (Q : PowerSeries ℤ) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let I' := I.map (MvPolynomial.renameEquiv K e).toRingHom
  have hI' : I'.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (Fintype.card ι)) K) :=
    isHomogeneous_map_renameEquiv e hI
  have hcomb := MvPolynomial.isEventuallyBinomCombo_hilbertFunction I' hI'
  rw [MvPolynomial.isEventuallyBinomCombo_def] at hcomb
  obtain ⟨m, t₀, c, hc⟩ := hcomb
  let G : PowerSeries ℤ := ∑ k ∈ Finset.range (m + 1),
    PowerSeries.C (c k) * (PowerSeries.X ^ k * (PowerSeries.invOneSubPow ℤ (k + 1)).val)
  let P₀ : Polynomial ℤ := ∑ t ∈ Finset.range t₀,
    Polynomial.C ((hilbertFun K I t : ℤ) - PowerSeries.coeff t G) * Polynomial.X ^ t
  have hser : hilbertSeries K I = (P₀ : PowerSeries ℤ) + G := by
    ext t
    rw [map_add, coeff_hilbertSeries_eq_hilbertFun, Polynomial.coeff_coe]
    have hP₀ : P₀.coeff t = if t < t₀ then (hilbertFun K I t : ℤ) - PowerSeries.coeff t G
        else 0 := by
      have hterm (k : ℕ) : (Polynomial.C ((hilbertFun K I k : ℤ) - PowerSeries.coeff k G) *
          Polynomial.X ^ k).coeff t =
          if t = k then (hilbertFun K I k : ℤ) - PowerSeries.coeff k G else 0 :=
        Polynomial.coeff_C_mul_X_pow _ _ _
      rw [show P₀ = ∑ t ∈ Finset.range t₀,
        Polynomial.C ((hilbertFun K I t : ℤ) - PowerSeries.coeff t G) * Polynomial.X ^ t from rfl,
        Polynomial.finsetSum_coeff]
      by_cases ht : t < t₀
      · rw [Finset.sum_eq_single t]
        · rw [hterm t]; simp [ht]
        · intro k _ hkt
          rw [hterm k]; simp [Ne.symm hkt]
        · intro h; exact (h (Finset.mem_range.mpr ht)).elim
      · simp only [ht, ↓reduceIte]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkt : t ≠ k := fun hEq ↦ ht (hEq ▸ Finset.mem_range.mp hk)
        rw [hterm k]; simp [hkt]
    rw [hP₀]
    by_cases ht : t < t₀
    · simp [ht]
    · simp only [ht, ↓reduceIte, zero_add]
      have hG : PowerSeries.coeff t G =
          ∑ k ∈ Finset.range (m + 1), c k * (t.choose k : ℤ) := by
        simp only [G, map_sum, PowerSeries.coeff_C_mul, coeff_X_pow_mul_invOneSubPow]
      rw [hG, hilbertFun_eq_hilbertFunction_map_renameEquiv K e I t,
        hc t (Nat.le_of_not_gt ht)]
  let Q : Polynomial ℤ :=
    P₀ * (1 - Polynomial.X) ^ (m + 1) +
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (c k) * (Polynomial.X ^ k * (1 - Polynomial.X) ^ (m - k))
  refine ⟨m + 1, Q, ?_⟩
  rw [hser, add_mul]
  have hQ_coe : (Q : PowerSeries ℤ) =
      (P₀ : PowerSeries ℤ) * (1 - PowerSeries.X) ^ (m + 1) +
        ∑ k ∈ Finset.range (m + 1),
          PowerSeries.C (c k) * (PowerSeries.X ^ k * (1 - PowerSeries.X) ^ (m - k)) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [Q, map_add, map_mul, map_pow, map_sub, map_one, map_sum,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C]
  rw [hQ_coe]
  congr 1
  simp only [G, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hexp : m + 1 = (k + 1) + (m - k) := by omega
  rw [mul_assoc, mul_assoc]
  congr 1; congr 1
  rw [hexp, pow_add, ← mul_assoc, mul_comm ((PowerSeries.invOneSubPow ℤ (k + 1)).val),
    ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, (PowerSeries.invOneSubPow ℤ _).inv_val, one_mul]

private lemma exists_factor_one_sub_X_int (Q : Polynomial ℤ) (hQ : Q ≠ 0) :
    ∃ (r : ℕ) (Q₀ : Polynomial ℤ), Q = Q₀ * (1 - Polynomial.X) ^ r ∧ Q₀.eval 1 ≠ 0 := by
  obtain ⟨q, hq_eq, hq_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ 1
  refine ⟨Q.rootMultiplicity 1, q * (-1) ^ Q.rootMultiplicity 1, ?_, ?_⟩
  · have hpow : (1 - Polynomial.X : Polynomial ℤ) ^ Q.rootMultiplicity 1 =
        (-1) ^ Q.rootMultiplicity 1 * (Polynomial.X - Polynomial.C 1) ^ Q.rootMultiplicity 1 := by
      rw [← mul_pow]; simp
    calc Q = (Polynomial.X - Polynomial.C 1) ^ Q.rootMultiplicity 1 * q := hq_eq
      _ = q * ((-1) ^ Q.rootMultiplicity 1 * (-1) ^ Q.rootMultiplicity 1) *
            (Polynomial.X - Polynomial.C 1) ^ Q.rootMultiplicity 1 := by
          rw [← mul_pow, show ((-1 : Polynomial ℤ) * -1) = 1 by norm_num, one_pow, mul_one,
            mul_comm q]
      _ = q * (-1) ^ Q.rootMultiplicity 1 * (1 - Polynomial.X) ^ Q.rootMultiplicity 1 := by
          rw [hpow]; ring
  · intro hev
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
      mul_eq_zero, pow_eq_zero_iff'] at hev
    rcases hev with hq0 | ⟨h1, _⟩
    · exact hq_ndvd (Polynomial.dvd_iff_isRoot.mpr hq0)
    · norm_num at h1

private lemma one_sub_X_powerSeries_mul_cancel {n : ℕ} {f g : PowerSeries ℤ}
    (h : f * (1 - PowerSeries.X) ^ n = g * (1 - PowerSeries.X) ^ n) : f = g := by
  have h1 : f * ((1 - PowerSeries.X) ^ n * (PowerSeries.invOneSubPow ℤ n).val) =
      g * ((1 - PowerSeries.X) ^ n * (PowerSeries.invOneSubPow ℤ n).val) := by
    rw [← mul_assoc, ← mul_assoc, h]
  have hinv : (1 - PowerSeries.X : PowerSeries ℤ) ^ n * (PowerSeries.invOneSubPow ℤ n).val = 1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]; exact (PowerSeries.invOneSubPow ℤ n).inv_val
  simpa [hinv] using h1

private lemma map_coe_poly_int_rat (Q₀ : Polynomial ℤ) :
    PowerSeries.map (Int.castRingHom ℚ) (Q₀ : PowerSeries ℤ) =
      ((Q₀.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) := by
  ext n; simp

private lemma map_invOneSubPow_int_rat (r : ℕ) :
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.invOneSubPow ℤ r).val =
      (PowerSeries.invOneSubPow ℚ r).val := by
  cases r with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ r =>
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    simp

private lemma hilbertFun_nonneg_le_of_eq_poly_mul_invOneSubPow {K : Type*} [Field K] {ι : Type*}
    (I : Ideal (MvPolynomial ι K)) {r : ℕ} {Q₀ : Polynomial ℤ}
    (h : hilbertSeries K I = (Q₀ : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ r).val) :
    ∀ n : ℕ, 0 ≤ PowerSeries.coeff n
      (((Q₀.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) *
        (PowerSeries.invOneSubPow ℚ r).val) := fun n ↦ by
  have hmap : PowerSeries.map (Int.castRingHom ℚ) (hilbertSeries K I) =
      ((Q₀.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) *
        (PowerSeries.invOneSubPow ℚ r).val := by
    rw [h, map_mul, map_coe_poly_int_rat, map_invOneSubPow_int_rat]
  have hcoeff : PowerSeries.coeff n
      (((Q₀.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) *
        (PowerSeries.invOneSubPow ℚ r).val) = (hilbertFun K I n : ℚ) := by
    rw [← hmap, PowerSeries.coeff_map, coeff_hilbertSeries_eq_hilbertFun]; simp
  rw [hcoeff]; exact Nat.cast_nonneg _

private lemma eval_one_pos_of_nonneg_coeff_invOneSubPow {Q₀ : Polynomial ℤ} {r : ℕ}
    (hnn : ∀ n : ℕ, 0 ≤ PowerSeries.coeff n
      (((Q₀.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) *
        (PowerSeries.invOneSubPow ℚ r).val))
    (hr : 1 ≤ r) (hQ0 : Q₀.eval 1 ≠ 0) : 1 ≤ Q₀.eval 1 := by
  let P : Polynomial ℚ := Q₀.map (Int.castRingHom ℚ)
  have hP0 : P ≠ 0 := fun h0 ↦ hQ0 (by
    have hq0 : Q₀ = 0 := Polynomial.map_injective _ Int.cast_injective (by simpa [P] using h0)
    simp [hq0])
  have hroot : P.rootMultiplicity 1 = 0 := by
    rw [Polynomial.rootMultiplicity_eq_zero_iff]
    intro hr1; exfalso; apply hQ0
    have hq1 : ((Q₀.eval 1 : ℤ) : ℚ) = 0 := by simpa [P, Polynomial.IsRoot] using hr1
    exact_mod_cast hq1
  let H := Polynomial.hilbertPoly P r
  have hdeg : H.natDegree = r - 1 := by
    simpa [H, hroot] using
      Polynomial.natDegree_hilbertPoly_of_ne_zero_of_rootMultiplicity_lt hP0 (by omega)
  have hlc : H.leadingCoeff = ((Q₀.eval 1 : ℤ) : ℚ) / ((r - 1).factorial : ℚ) := by
    have hsucc : r = (r - 1) + 1 := by omega
    have hlc_pre (k : ℕ) : (Polynomial.preHilbertPoly ℚ (r - 1) k).coeff (r - 1) =
        (((r - 1).factorial : ℚ))⁻¹ := Polynomial.coeff_preHilbertPoly_self ℚ (r - 1) k
    have hsucc' : r - 1 + 1 - 1 = r - 1 := by omega
    rw [Polynomial.leadingCoeff, hdeg]
    dsimp only [H]
    rw [hsucc, Polynomial.hilbertPoly_succ, Polynomial.finsetSum_coeff]
    have hsum_c : ∑ i ∈ P.support, (P.coeff i • Polynomial.preHilbertPoly ℚ (r - 1) i).coeff
        (r - 1 + 1 - 1) = ∑ i ∈ P.support, P.coeff i * (((r - 1).factorial : ℚ))⁻¹ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsucc', Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, hlc_pre]
    rw [hsum_c, ← Finset.sum_mul, hsucc']
    have hev1 : ∑ i ∈ P.support, P.coeff i = ((Q₀.eval 1 : ℤ) : ℚ) := by
      have hsum_p : ∑ i ∈ P.support, P.coeff i = P.eval 1 := by
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
        simp
      rw [hsum_p]
      simp [P]
    rw [hev1, div_eq_mul_inv]
  have hpos_rat : 0 ≤ (Q₀.eval 1 : ℤ) := by
    by_cases hr1 : r = 1
    · subst hr1
      let P_rat : Polynomial ℚ := Q₀.map (Int.castRingHom ℚ)
      have hM : 0 ≤ PowerSeries.coeff (Q₀.natDegree + 1)
          ((P_rat : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ 1).val) :=
        hnn (Q₀.natDegree + 1)
      have hcoeff_eq : PowerSeries.coeff (Q₀.natDegree + 1)
          ((P_rat : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ 1).val) =
          ((Q₀.eval 1 : ℤ) : ℚ) := by
        have hP_deg : P_rat.natDegree ≤ Q₀.natDegree := Polynomial.natDegree_map_le
        have hval := Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval (p := P_rat) 1
          (Nat.lt_of_le_of_lt hP_deg (Nat.lt_succ_self _))
        rw [hval, Polynomial.hilbertPoly_succ]
        have hsum_p : (∑ k ∈ P_rat.support,
            P_rat.coeff k • Polynomial.preHilbertPoly ℚ 0 k).eval
              ((Q₀.natDegree + 1 : ℕ) : ℚ) = P_rat.eval 1 := by
          rw [Polynomial.eval_finsetSum]
          have hterm : ∑ k ∈ P_rat.support,
              (P_rat.coeff k • Polynomial.preHilbertPoly ℚ 0 k).eval
                ((Q₀.natDegree + 1 : ℕ) : ℚ) = ∑ k ∈ P_rat.support, P_rat.coeff k := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_le : k ≤ Q₀.natDegree + 1 + 0 := by
              have hkd := Polynomial.le_natDegree_of_mem_supp k hk
              omega
            rw [Polynomial.eval_smul,
              Polynomial.preHilbertPoly_eq_choose_add_sub (F := ℚ) 0 hk_le,
              Nat.choose_zero_right, Nat.cast_one, smul_eq_mul, mul_one]
          rw [hterm, Polynomial.eval_eq_sum, Polynomial.sum_def]
          simp
        rw [hsum_p]
        simp [P_rat]
      rw [hcoeff_eq] at hM
      exact_mod_cast hM
    · by_contra hlt
      push Not at hlt
      have hlt_q : ((Q₀.eval 1 : ℤ) : ℚ) < 0 := by exact_mod_cast hlt
      have hlc_neg : H.leadingCoeff < 0 := by
        rw [hlc]
        exact div_neg_of_neg_of_pos hlt_q (Nat.cast_pos.mpr (Nat.factorial_pos _))
      have hH_deg_pos : 0 < H.degree := by
        rw [Polynomial.degree_eq_natDegree (by
          intro h0
          have := congrArg Polynomial.leadingCoeff h0
          rw [hlc, Polynomial.leadingCoeff_zero] at this
          have hnz : ((Q₀.eval 1 : ℤ) : ℚ) / ((r - 1).factorial : ℚ) ≠ 0 :=
            div_ne_zero (by exact_mod_cast hQ0) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          exact hnz this)]
        rw [hdeg]
        exact_mod_cast (by omega : 0 < r - 1)
      have hlim : Filter.Tendsto (fun n : ℕ ↦ H.eval (n : ℚ)) Filter.atTop Filter.atBot :=
        (H.tendsto_atBot_of_leadingCoeff_nonpos hH_deg_pos hlc_neg.le).comp
          tendsto_natCast_atTop_atTop
      have hev_neg := Filter.eventually_atTop.mp (hlim.eventually (Filter.Iio_mem_atBot 0))
      rcases hev_neg with ⟨N, hN⟩
      let M := max (P.natDegree + 1) N
      have hHM : H.eval (M : ℚ) < 0 := hN M (le_max_right _ _)
      have hcoeff := Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval (p := P) r
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self P.natDegree) (le_max_left P.natDegree.succ N))
      have hge := hnn M
      rw [hcoeff] at hge
      exact not_le_of_gt hHM hge
  omega

private lemma exists_hilbertNumerator_aux (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hI_ne : I ≠ ⊤) :
    ∃ Q : Polynomial ℤ,
      hilbertSeries K I * (1 - PowerSeries.X) ^ krullDimQuotient K I = (Q : PowerSeries ℤ) ∧
        1 ≤ Q.eval 1 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let I' := I.map (MvPolynomial.renameEquiv K e).toRingHom
  have hI' : I'.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (Fintype.card ι)) K) :=
    isHomogeneous_map_renameEquiv e hI
  have hI'_ne : I' ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : MvPolynomial (Fin (Fintype.card ι)) K) ∈ I' := htop ▸ Submodule.mem_top
    have hsurj : Function.Surjective (MvPolynomial.renameEquiv K e).toRingHom :=
      (MvPolynomial.renameEquiv K e).surjective
    rcases (Ideal.mem_map_iff_of_surjective _ hsurj).mp h1 with ⟨x, hx, hx1⟩
    have hx' : x = 1 := (MvPolynomial.renameEquiv K e).injective (by simpa using hx1)
    exact hI_ne (Ideal.eq_top_of_isUnit_mem I (hx' ▸ hx) isUnit_one)
  obtain ⟨N, Q, hNQ⟩ := exists_poly_mul_one_sub_pow K hI
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coe_zero] at hNQ
    have hser0 : hilbertSeries K I = 0 := one_sub_X_powerSeries_mul_cancel (by simpa using hNQ)
    have hc0 := congrArg (PowerSeries.coeff 0) hser0
    rw [coeff_hilbertSeries_eq_hilbertFun, map_zero] at hc0
    have h1 : (1 : MvPolynomial ι K ⧸ I) ∈
        TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι K) I 0 :=
      TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I (MvPolynomial.isHomogeneous_one ι K)
    have : Nontrivial (MvPolynomial ι K ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hI_ne
    have hne0 : (⟨(1 : MvPolynomial ι K ⧸ I), h1⟩ :
        TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι K) I 0) ≠ 0 :=
      fun hz ↦ one_ne_zero (congrArg Subtype.val hz)
    have hpos : 0 < hilbertFun K I 0 := by
      rw [hilbertFun_def]; exact Module.finrank_pos_iff.mpr ⟨⟨⟨1, h1⟩, 0, hne0⟩⟩
    omega
  obtain ⟨r, Q₀, hQQ₀, hQ₀_ev⟩ := exists_factor_one_sub_X_int Q hQ_ne
  have hrN : r ≤ N := by
    by_contra hgt
    push Not at hgt
    have hQcoe : (Q : PowerSeries ℤ) =
        (Q₀ : PowerSeries ℤ) * (1 - PowerSeries.X) ^ r := by simp [hQQ₀]
    rw [hQcoe, show r = (r - N) + N by omega, pow_add, ← mul_assoc] at hNQ
    have hser_poly : hilbertSeries K I =
        ((Q₀ * (1 - Polynomial.X) ^ (r - N) : Polynomial ℤ) : PowerSeries ℤ) := by
      simpa using one_sub_X_powerSeries_mul_cancel hNQ
    let D := (Q₀ * (1 - Polynomial.X) ^ (r - N)).natDegree + 1
    have hsum_eval : ∑ n ∈ Finset.range (D + 1), (hilbertFun K I n : ℤ) =
        (Q₀ * (1 - Polynomial.X) ^ (r - N)).eval 1 := by
      rw [Polynomial.eval_eq_sum_range]
      have hsub : Finset.range ((Q₀ * (1 - Polynomial.X) ^ (r - N)).natDegree + 1) ⊆
          Finset.range (D + 1) := Finset.range_mono (Nat.le_succ _)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hcn := congrArg (PowerSeries.coeff n) hser_poly
        rw [coeff_hilbertSeries_eq_hilbertFun, Polynomial.coeff_coe] at hcn
        rw [one_pow, mul_one, hcn]
      · intro n _ hn
        simp only [Finset.mem_range, not_lt] at hn
        have hc0 : (Q₀ * (1 - Polynomial.X) ^ (r - N)).coeff n = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hn)
        have hcn := congrArg (PowerSeries.coeff n) hser_poly
        rw [coeff_hilbertSeries_eq_hilbertFun, Polynomial.coeff_coe, hc0] at hcn
        rw [hcn]
    have hev0 : (Q₀ * (1 - Polynomial.X) ^ (r - N)).eval 1 = 0 := by
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, sub_self, zero_pow (by omega), mul_zero]
    rw [hev0] at hsum_eval
    have h0_le : (1 : ℤ) ≤ ∑ n ∈ Finset.range (D + 1), (hilbertFun K I n : ℤ) := by
      have h1 : (1 : MvPolynomial ι K ⧸ I) ∈
          TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι K) I 0 :=
        TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I (MvPolynomial.isHomogeneous_one ι K)
      have : Nontrivial (MvPolynomial ι K ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hI_ne
      have hne0 : (⟨(1 : MvPolynomial ι K ⧸ I), h1⟩ :
          TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι K) I 0) ≠ 0 :=
        fun hz ↦ one_ne_zero (congrArg Subtype.val hz)
      have hpos : 1 ≤ hilbertFun K I 0 := by
        rw [hilbertFun_def]; exact Module.finrank_pos_iff.mpr ⟨⟨⟨1, h1⟩, 0, hne0⟩⟩
      have hle_sum : (hilbertFun K I 0 : ℤ) ≤
          ∑ n ∈ Finset.range (D + 1), (hilbertFun K I n : ℤ) :=
        Finset.single_le_sum (fun n _ ↦ Nat.cast_nonneg (hilbertFun K I n))
          (Finset.mem_range.mpr (Nat.succ_pos D))
      omega
    omega
  have hQ₀_mul : hilbertSeries K I * (1 - PowerSeries.X) ^ (N - r) = (Q₀ : PowerSeries ℤ) := by
    have hQcoe : (Q : PowerSeries ℤ) =
        (Q₀ : PowerSeries ℤ) * (1 - PowerSeries.X) ^ r := by simp [hQQ₀]
    rw [hQcoe, show r = r - 0 by rfl, show N = (N - r) + r by omega, pow_add, ← mul_assoc] at hNQ
    exact one_sub_X_powerSeries_mul_cancel hNQ
  have hQ₀_ser : hilbertSeries K I =
      (Q₀ : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ (N - r)).val := by
    calc hilbertSeries K I
        = hilbertSeries K I * ((1 - PowerSeries.X) ^ (N - r) *
            (PowerSeries.invOneSubPow ℤ (N - r)).val) := by
          rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, (PowerSeries.invOneSubPow ℤ _).inv_val,
            mul_one]
      _ = (hilbertSeries K I * (1 - PowerSeries.X) ^ (N - r)) *
            (PowerSeries.invOneSubPow ℤ (N - r)).val := (mul_assoc _ _ _).symm
      _ = (Q₀ : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ (N - r)).val := by rw [hQ₀_mul]
  let d := N - r
  let Pℚ : Polynomial ℚ := Q₀.map (Int.castRingHom ℚ)
  have hPℚ_ne : Pℚ ≠ 0 := by
    intro h0
    apply hQ₀_ev
    have hq0 : Q₀ = 0 := Polynomial.map_injective _ Int.cast_injective (by simpa [Pℚ] using h0)
    simp [hq0]
  have hPℚ_root : Pℚ.rootMultiplicity 1 = 0 := by
    rw [Polynomial.rootMultiplicity_eq_zero_iff]
    intro hr1
    exfalso
    apply hQ₀_ev
    have hq1 : ((Q₀.eval 1 : ℤ) : ℚ) = 0 := by simpa [Pℚ, Polynomial.IsRoot] using hr1
    exact_mod_cast hq1
  have hPQ_deg : Pℚ.natDegree = Q₀.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q₀
  have hpoly_rat : ∀ t > Q₀.natDegree, (MvPolynomial.hilbertFunction I' t : ℚ) =
      (Polynomial.hilbertPoly Pℚ d).eval (t : ℚ) := fun t ht ↦ by
    have hcoeff := congrArg (PowerSeries.coeff t)
      (show PowerSeries.map (Int.castRingHom ℚ) (hilbertSeries K I) =
          (Pℚ : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ d).val by
        rw [hQ₀_ser, map_mul, map_coe_poly_int_rat, map_invOneSubPow_int_rat])
    have ht' : Pℚ.natDegree < t := hPQ_deg ▸ ht
    rw [PowerSeries.coeff_map, coeff_hilbertSeries_eq_hilbertFun,
      hilbertFun_eq_hilbertFunction_map_renameEquiv K e I t,
      Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval d ht'] at hcoeff
    exact_mod_cast hcoeff
  have hkrull_I_eq : krullDimQuotient K I = krullDimQuotient K I' := by
    rw [krullDimQuotient_def, krullDimQuotient_def]
    have hr := ringKrullDim_eq_of_ringEquiv
      (Ideal.quotientEquivAlg I I' (MvPolynomial.renameEquiv K e) rfl).toRingEquiv
    rw [hr]
  have h_upper : krullDimQuotient K I ≤ d := by
    rw [hkrull_I_eq]
    let : IsNoetherianRing (MvPolynomial (Fin (Fintype.card ι)) K) :=
      mvPolynomial_isNoetherianRing K
    have hfin : I'.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I'
    have hmin_ne : I'.minimalPrimes.Nonempty :=
      Set.nonempty_coe_sort.mp (Ideal.nonempty_minimalPrimes hI'_ne)
    let S' := hfin.toFinset
    have hS' : S'.Nonempty := by rwa [Set.Finite.toFinset_nonempty]
    let : Nontrivial (MvPolynomial (Fin (Fintype.card ι)) K ⧸ I') :=
      Submodule.Quotient.nontrivial_iff.mpr hI'_ne
    let b : Ideal (MvPolynomial (Fin (Fintype.card ι)) K) → ℕ := fun p ↦ krullDimQuotient K p
    obtain ⟨P, hPS, hPmax⟩ := S'.exists_max_image b hS'
    have hPmin : P ∈ I'.minimalPrimes := hfin.mem_toFinset.mp hPS
    have : Nontrivial (MvPolynomial (Fin (Fintype.card ι)) K ⧸ P) :=
      Submodule.Quotient.nontrivial_iff.mpr hPmin.1.1.ne_top
    have hI'_eq_P : krullDimQuotient K I' = krullDimQuotient K P := by
      have hsup : (krullDimQuotient K I' : WithBot ℕ∞) = (krullDimQuotient K P : WithBot ℕ∞) := by
        rw [natCast_krullDimQuotient_eq_ringKrullDim K I',
          ringKrullDim_quotient_eq_iSup_minimalPrimes]
        refine le_antisymm (iSup₂_le fun q hq ↦ ?_) ?_
        · have : Nontrivial (MvPolynomial (Fin (Fintype.card ι)) K ⧸ q) :=
            Submodule.Quotient.nontrivial_iff.mpr hq.1.1.ne_top
          rw [← natCast_krullDimQuotient_eq_ringKrullDim K q]
          exact_mod_cast hPmax q (hfin.mem_toFinset.mpr hq)
        · rw [natCast_krullDimQuotient_eq_ringKrullDim K P]
          exact le_iSup₂ (f := fun p _ ↦ ringKrullDim (MvPolynomial (Fin (Fintype.card ι)) K ⧸ p))
            P hPmin
      exact_mod_cast hsup
    rw [hI'_eq_P]
    have hPHom : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (Fintype.card ι)) K) :=
      hI'.isHomogeneous_of_mem_minimalPrimes hPmin
    have hPPrime : P.IsPrime := hPmin.1.1
    by_cases hRel : ∃ i : Fin (Fintype.card ι), MvPolynomial.X i ∉ P
    · obtain ⟨m, deg, hPDimDeg⟩ :=
        MvPolynomial.exists_hasHilbertDimDeg_of_relevant_prime hPHom hPPrime hRel
      have hP_krull :=
        MvPolynomial.ringKrullDim_quotient_eq_hilbertDim_add_one hPHom hPPrime hRel hPDimDeg
      rw [← natCast_krullDimQuotient_eq_ringKrullDim K P] at hP_krull
      have hkdP : krullDimQuotient K P = m + 1 := by exact_mod_cast hP_krull
      rw [hkdP]
      have hle_hilb : ∀ t : ℕ, MvPolynomial.hilbertFunction P t ≤
          MvPolynomial.hilbertFunction I' t := fun t ↦ by
        rw [MvPolynomial.hilbertFunction_def, MvPolynomial.hilbertFunction_def]
        let q : MvPolynomial.GradedQuotient I' t →ₗ[K] MvPolynomial.GradedQuotient P t :=
          (MvPolynomial.idealHomogeneousSubmodule I' t).liftQ
            (MvPolynomial.mkGradedQuotient P t) fun g hg ↦
              (MvPolynomial.mkGradedQuotient_eq_zero_iff P t g).mpr (hPmin.1.2 hg)
        have hsurj : Function.Surjective q := fun y ↦ by
          obtain ⟨g, rfl⟩ := MvPolynomial.mkGradedQuotient_surjective P t y
          exact ⟨MvPolynomial.mkGradedQuotient I' t g, rfl⟩
        exact LinearMap.finrank_le_finrank_of_surjective hsurj
      by_contra hlt_d
      have _hdm : d < m + 1 := by omega
      have hpos : (0 : ℝ) < (deg : ℝ) := Nat.cast_pos.mpr hPDimDeg.one_le_deg
      have hlim_zero : Filter.Tendsto (fun t : ℕ ↦
          (((Polynomial.hilbertPoly Pℚ d).eval (t : ℚ) : ℚ) : ℝ) *
            (m.factorial : ℝ) / (t : ℝ) ^ m)
          Filter.atTop (nhds 0) := by
        rcases eq_or_ne d 0 with hd0 | hdpos
        · simp [hd0, Polynomial.hilbertPoly_zero_right]
        · let Hℚ := Polynomial.hilbertPoly Pℚ d
          have hHℚ_deg : Hℚ.natDegree = d - 1 := by
            simpa [Hℚ, hPℚ_root] using
              Polynomial.natDegree_hilbertPoly_of_ne_zero_of_rootMultiplicity_lt hPℚ_ne
                (by omega : Pℚ.rootMultiplicity 1 < d)
          have hdm' : Hℚ.natDegree < m := by omega
          have hterm : ∀ k ≤ Hℚ.natDegree, Filter.Tendsto (fun t : ℕ ↦
              ((Hℚ.coeff k : ℚ) : ℝ) * (t : ℝ) ^ k * (m.factorial : ℝ) / (t : ℝ) ^ m)
              Filter.atTop (nhds 0) := fun k hk ↦ by
            have hkm : k < m := lt_of_le_of_lt hk hdm'
            have hinv : Filter.Tendsto (fun t : ℕ ↦ ((t : ℝ) ^ (m - k))⁻¹) Filter.atTop (nhds 0) :=
              tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop (by omega)).comp
                tendsto_natCast_atTop_atTop)
            have h0 := hinv.const_mul (((Hℚ.coeff k : ℚ) : ℝ) * (m.factorial : ℝ))
            rw [mul_zero] at h0
            refine h0.congr' ?_
            filter_upwards [Filter.eventually_ge_atTop 1] with t ht
            have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [show (t : ℝ) ^ m = (t : ℝ) ^ k * (t : ℝ) ^ (m - k) by
              rw [← pow_add, Nat.add_sub_of_le hkm.le]]
            field_simp [ht0]
          have hsum : Filter.Tendsto (fun t : ℕ ↦
              ∑ k ∈ Finset.range (Hℚ.natDegree + 1),
                ((Hℚ.coeff k : ℚ) : ℝ) * (t : ℝ) ^ k * (m.factorial : ℝ) / (t : ℝ) ^ m)
              Filter.atTop (nhds 0) := by
            classical
            suffices hs : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ Hℚ.natDegree) →
                Filter.Tendsto (fun t : ℕ ↦ ∑ k ∈ s,
                  ((Hℚ.coeff k : ℚ) : ℝ) * (t : ℝ) ^ k * (m.factorial : ℝ) / (t : ℝ) ^ m)
                  Filter.atTop (nhds 0) from
              hs _ fun k hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            intro s hsk
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              simp only [Finset.sum_insert ha]
              rw [← zero_add (0 : ℝ)]
              exact (hterm a (hsk a (Finset.mem_insert_self _ _))).add
                (ih fun k hk ↦ hsk k (Finset.mem_insert_of_mem hk))
          refine hsum.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
          have hrat_eval : (((Polynomial.hilbertPoly Pℚ d).eval (t : ℚ) : ℚ) : ℝ) =
              ∑ i ∈ Finset.range (Hℚ.natDegree + 1), ((Hℚ.coeff i : ℚ) : ℝ) * (t : ℝ) ^ i := by
            change ((Hℚ.eval (t : ℚ) : ℚ) : ℝ) = _
            rw [Polynomial.eval_eq_sum_range]
            push_cast
            rfl
          dsimp only
          rw [hrat_eval, Finset.sum_mul, Finset.sum_div]
      have hev_lt := Filter.eventually_atTop.mp
        (hlim_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (deg : ℝ) / 2)))
      have hev_gt := Filter.eventually_atTop.mp
        (hPDimDeg.tendsto.eventually (Ioi_mem_nhds (by linarith : (deg : ℝ) / 2 < (deg : ℝ))))
      rcases hev_lt with ⟨N₁, hN₁⟩
      rcases hev_gt with ⟨N₂, hN₂⟩
      let T := max (Q₀.natDegree + 1) (max N₁ N₂)
      have h1 := hN₁ T (le_trans (le_max_left _ _) (le_max_right _ _))
      have h2 := hN₂ T (le_trans (le_max_right _ _) (le_max_right _ _))
      have hT : Q₀.natDegree < T := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      have h3 : (MvPolynomial.hilbertFunction P T : ℝ) ≤
          (MvPolynomial.hilbertFunction I' T : ℝ) := Nat.cast_le.mpr (hle_hilb T)
      have h4 : (MvPolynomial.hilbertFunction I' T : ℝ) =
          (((Polynomial.hilbertPoly Pℚ d).eval (T : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast hpoly_rat T hT
      have h5 : (MvPolynomial.hilbertFunction P T : ℝ) * (m.factorial : ℝ) / (T : ℝ) ^ m ≤
          (((Polynomial.hilbertPoly Pℚ d).eval (T : ℚ) : ℚ) : ℝ) *
            (m.factorial : ℝ) / (T : ℝ) ^ m := by
        rw [← h4]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h3 (by positivity)) (by positivity)
      linarith
    · push Not at hRel
      let 𝔪 : Ideal (MvPolynomial (Fin (Fintype.card ι)) K) :=
        RingHom.ker (MvPolynomial.eval (0 : Fin (Fintype.card ι) → K))
      have hP_le : P ≤ 𝔪 := fun f hf ↦ by
        rw [RingHom.mem_ker]
        have h0 := MvPolynomial.homogeneousComponent_mem_of_mem hPHom hf 0
        have hc : MvPolynomial.homogeneousComponent 0 f =
            MvPolynomial.C (MvPolynomial.eval 0 f) := by
          rw [MvPolynomial.homogeneousComponent_zero, MvPolynomial.eval_zero,
            MvPolynomial.constantCoeff_eq]
        rw [hc] at h0
        by_contra hne
        exact hPPrime.ne_top
          (Ideal.eq_top_of_isUnit_mem P h0 ((IsUnit.mk0 _ hne).map MvPolynomial.C))
      have h𝔪_le : 𝔪 ≤ P := fun f hf ↦ by
        rw [RingHom.mem_ker, MvPolynomial.eval_zero] at hf
        rw [f.as_sum]
        refine Ideal.sum_mem P fun mon _ ↦ ?_
        by_cases hm0 : mon = 0
        · subst hm0
          have hc0 : f.coeff 0 = 0 := by simpa [MvPolynomial.constantCoeff_eq] using hf
          simp [hc0]
        · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hm0
          have hj1 : 1 ≤ mon j := Nat.pos_of_ne_zero hj
          have hm_eq : mon = Finsupp.single j 1 + (mon - Finsupp.single j 1) := by
            ext k
            by_cases hkj : k = j
            · subst hkj; simp; omega
            · simp [hkj]
          have hprod : (mon.prod fun n k ↦
              (MvPolynomial.X n : MvPolynomial (Fin (Fintype.card ι)) K) ^ k) =
              MvPolynomial.X j *
                ((mon - Finsupp.single j 1).prod fun n k ↦ MvPolynomial.X n ^ k) := by
            conv_lhs => rw [hm_eq]
            rw [Finsupp.prod_add_index' (by simp) (by intros; ring),
              Finsupp.prod_single_index (by simp), pow_one]
          rw [MvPolynomial.monomial_eq, hprod, mul_left_comm]
          exact P.mul_mem_right _ (hRel j)
      have hP_eq : P = 𝔪 := le_antisymm hP_le h𝔪_le
      have hsurj : Function.Surjective (MvPolynomial.eval (0 : Fin (Fintype.card ι) → K)) :=
        fun r ↦ ⟨MvPolynomial.C r, by simp⟩
      have hkd0 : ringKrullDim (MvPolynomial (Fin (Fintype.card ι)) K ⧸ P) = 0 := by
        rw [hP_eq, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)]
        exact ringKrullDim_eq_zero_of_field K
      have hk0 : krullDimQuotient K P = 0 := krullDimQuotient_of_ringKrullDim_eq_natCast K hkd0
      omega
  have h_lower : d ≤ krullDimQuotient K I := by
    rw [hkrull_I_eq]
    obtain ⟨L, hL_props, -, hL_hilb⟩ := MvPolynomial.exists_graded_prime_filtration I' hI'
    by_contra hlt_k
    have _hk_lt : krullDimQuotient K I' < d := by omega
    have hdpos : 0 < d := by omega
    have hterm_zero : ∀ p ∈ L, Filter.Tendsto (fun t : ℕ ↦
        ((if p.2 ≤ t then MvPolynomial.hilbertFunction p.1 (t - p.2) else 0 : ℕ) : ℝ) *
          ((d - 1).factorial : ℝ) / (t : ℝ) ^ (d - 1))
        Filter.atTop (nhds 0) := by
      intro p hp
      obtain ⟨hpHom, hpPrime, hI'le⟩ := hL_props p hp
      by_cases hRel : ∃ i : Fin (Fintype.card ι), MvPolynomial.X i ∉ p.1
      · obtain ⟨m, deg, hpDimDeg⟩ :=
          MvPolynomial.exists_hasHilbertDimDeg_of_relevant_prime hpHom hpPrime hRel
        have hp_krull :=
          MvPolynomial.ringKrullDim_quotient_eq_hilbertDim_add_one hpHom hpPrime hRel hpDimDeg
        have hdim_le : krullDimQuotient K p.1 ≤ krullDimQuotient K I' :=
          krullDimQuotient_mono K hI'le
        have : Nontrivial (MvPolynomial (Fin (Fintype.card ι)) K ⧸ p.1) :=
          Submodule.Quotient.nontrivial_iff.mpr hpPrime.ne_top
        rw [← natCast_krullDimQuotient_eq_ringKrullDim K p.1] at hp_krull
        have hkdp : krullDimQuotient K p.1 = m + 1 := by exact_mod_cast hp_krull
        have hm_lt : m < d - 1 := by omega
        have hsub : Filter.Tendsto (fun t : ℕ ↦ t - p.2) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.sub_le_sub_right h _)
            fun b ↦ ⟨b + p.2, by omega⟩
        have hrat : Filter.Tendsto (fun t : ℕ ↦ ((t - p.2 : ℕ) : ℝ) ^ m / (t : ℝ) ^ m)
            Filter.atTop (nhds 1) := by
          have h1 : Filter.Tendsto (fun t : ℕ ↦ (1 : ℝ) - (p.2 : ℝ) * (t : ℝ)⁻¹)
              Filter.atTop (nhds 1) := by
            simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul
              (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
          have hp1 := h1.pow m
          rw [one_pow] at hp1
          refine hp1.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (p.2 + 1)] with t ht
          have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [← div_pow, Nat.cast_sub (by omega), sub_div, div_self ht0, div_eq_mul_inv]
        have hlim_m := (hpDimDeg.tendsto.comp hsub).mul hrat
        rw [mul_one] at hlim_m
        have hinv : Filter.Tendsto (fun t : ℕ ↦ ((t : ℝ) ^ (d - 1 - m))⁻¹)
            Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop (by omega)).comp
            tendsto_natCast_atTop_atTop)
        have hprod := (hlim_m.mul_const (((d - 1).factorial : ℝ) / (m.factorial : ℝ))).mul hinv
        rw [mul_zero] at hprod
        refine hprod.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (p.2 + 1)] with t ht
        have hat : p.2 ≤ t := by omega
        have hta0 : ((t - p.2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        simp only [hat, ↓reduceIte, Function.comp_apply]
        rw [show (t : ℝ) ^ (d - 1) = (t : ℝ) ^ m * (t : ℝ) ^ (d - 1 - m) by
          rw [← pow_add, Nat.add_sub_of_le hm_lt.le]]
        field_simp [hta0, ht0, hfm]
      · push Not at hRel
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (p.2 + 1)] with t ht
        simp [show p.2 ≤ t by omega,
          MvPolynomial.hilbertFunction_eq_zero_of_forall_X_mem hRel (show 1 ≤ t - p.2 by omega)]
    have hsum_zero : Filter.Tendsto (fun t : ℕ ↦
        (MvPolynomial.hilbertFunction I' t : ℝ) * ((d - 1).factorial : ℝ) / (t : ℝ) ^ (d - 1))
        Filter.atTop (nhds 0) := by
      have hlist : Filter.Tendsto (fun t : ℕ ↦
          ((L.map fun p ↦
              if p.2 ≤ t then MvPolynomial.hilbertFunction p.1 (t - p.2) else 0).sum : ℝ) *
            ((d - 1).factorial : ℝ) / (t : ℝ) ^ (d - 1)) Filter.atTop (nhds 0) := by
        clear hL_hilb hL_props
        induction L with
        | nil => simp
        | cons p rest ih =>
          have h1 := hterm_zero p (List.mem_cons_self ..)
          have h2 := ih fun q hq ↦ hterm_zero q (List.mem_cons_of_mem p hq)
          have hadd := h1.add h2
          rw [add_zero] at hadd
          refine hadd.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
          simp only [List.map_cons, List.sum_cons, Nat.cast_add]
          ring
      refine hlist.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [← hL_hilb t]
    have hpoly_lim : Filter.Tendsto (fun t : ℕ ↦
        (MvPolynomial.hilbertFunction I' t : ℝ) * ((d - 1).factorial : ℝ) / (t : ℝ) ^ (d - 1))
        Filter.atTop (nhds ((Q₀.eval 1 : ℤ) : ℝ)) := by
      let Hℚ := Polynomial.hilbertPoly Pℚ d
      have hHℚ_deg : Hℚ.natDegree = d - 1 := by
        simpa [Hℚ, hPℚ_root] using
          Polynomial.natDegree_hilbertPoly_of_ne_zero_of_rootMultiplicity_lt hPℚ_ne
            (by omega : Pℚ.rootMultiplicity 1 < d)
      have hHℚ_lc : Hℚ.leadingCoeff = ((Q₀.eval 1 : ℤ) : ℚ) / ((d - 1).factorial : ℚ) := by
        have hsucc : d = (d - 1) + 1 := by omega
        have hlc_pre (k : ℕ) : (Polynomial.preHilbertPoly ℚ (d - 1) k).coeff (d - 1) =
            (((d - 1).factorial : ℚ))⁻¹ := Polynomial.coeff_preHilbertPoly_self ℚ (d - 1) k
        rw [Polynomial.leadingCoeff, hHℚ_deg]
        change (Polynomial.hilbertPoly Pℚ d).coeff (d - 1) = _
        have hsucc' : d - 1 + 1 - 1 = d - 1 := by omega
        rw [hsucc, Polynomial.hilbertPoly_succ, Polynomial.finsetSum_coeff]
        have hsum_c : ∑ i ∈ Pℚ.support,
            (Pℚ.coeff i • Polynomial.preHilbertPoly ℚ (d - 1) i).coeff (d - 1 + 1 - 1) =
            ∑ i ∈ Pℚ.support, Pℚ.coeff i * (((d - 1).factorial : ℚ))⁻¹ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hsucc', Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, hlc_pre]
        rw [hsum_c, ← Finset.sum_mul]
        have hev1 : ∑ i ∈ Pℚ.support, Pℚ.coeff i = ((Q₀.eval 1 : ℤ) : ℚ) := by
          have hsum_p : ∑ i ∈ Pℚ.support, Pℚ.coeff i = Pℚ.eval 1 := by
            rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
            simp
          rw [hsum_p]
          simp [Pℚ]
        rw [hev1, hsucc', div_eq_mul_inv]
      have hpoly_term : ∀ k < d - 1, Filter.Tendsto (fun t : ℕ ↦
          ((Hℚ.coeff k : ℚ) : ℝ) * (t : ℝ) ^ k * ((d - 1).factorial : ℝ) / (t : ℝ) ^ (d - 1))
          Filter.atTop (nhds 0) := fun k hk ↦ by
        have hinv : Filter.Tendsto (fun t : ℕ ↦ ((t : ℝ) ^ (d - 1 - k))⁻¹)
            Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop (by omega)).comp
            tendsto_natCast_atTop_atTop)
        have h0 := hinv.const_mul (((Hℚ.coeff k : ℚ) : ℝ) * ((d - 1).factorial : ℝ))
        rw [mul_zero] at h0
        refine h0.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with t ht
        have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [show (t : ℝ) ^ (d - 1) = (t : ℝ) ^ k * (t : ℝ) ^ (d - 1 - k) by
          rw [← pow_add, Nat.add_sub_of_le hk.le]]
        field_simp [ht0]
      have hlead : Filter.Tendsto (fun t : ℕ ↦
          ((Hℚ.coeff (d - 1) : ℚ) : ℝ) * (t : ℝ) ^ (d - 1) * ((d - 1).factorial : ℝ) /
            (t : ℝ) ^ (d - 1)) Filter.atTop (nhds ((Q₀.eval 1 : ℤ) : ℝ)) := by
        have hconst : Filter.Tendsto (fun _ : ℕ ↦ ((Q₀.eval 1 : ℤ) : ℝ))
            Filter.atTop (nhds ((Q₀.eval 1 : ℤ) : ℝ)) := tendsto_const_nhds
        refine hconst.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with t ht
        have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hfact : ((d - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hcoeff_eq : ((Hℚ.coeff (d - 1) : ℚ) : ℝ) =
            ((Q₀.eval 1 : ℤ) : ℝ) / ((d - 1).factorial : ℝ) := by
          have := hHℚ_lc
          rw [Polynomial.leadingCoeff, hHℚ_deg] at this
          exact_mod_cast this
        rw [hcoeff_eq]
        field_simp [ht0, hfact]
      have hsum_low : Filter.Tendsto (fun t : ℕ ↦
          ∑ k ∈ Finset.range (d - 1),
            ((Hℚ.coeff k : ℚ) : ℝ) * (t : ℝ) ^ k * ((d - 1).factorial : ℝ) / (t : ℝ) ^ (d - 1))
          Filter.atTop (nhds 0) := by
        classical
        suffices hs : ∀ s : Finset ℕ, (∀ k ∈ s, k < d - 1) →
            Filter.Tendsto (fun t : ℕ ↦ ∑ k ∈ s,
              ((Hℚ.coeff k : ℚ) : ℝ) * (t : ℝ) ^ k * ((d - 1).factorial : ℝ) /
                (t : ℝ) ^ (d - 1)) Filter.atTop (nhds 0) from
          hs _ fun k hk ↦ Finset.mem_range.mp hk
        intro s hsk
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          rw [← zero_add (0 : ℝ)]
          exact (hpoly_term a (hsk a (Finset.mem_insert_self _ _))).add
            (ih fun k hk ↦ hsk k (Finset.mem_insert_of_mem hk))
      have htot := hsum_low.add hlead
      rw [zero_add] at htot
      refine htot.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Q₀.natDegree + 1)] with t ht
      have hlt_t : Q₀.natDegree < t := by omega
      have hrat : (MvPolynomial.hilbertFunction I' t : ℝ) = ((Hℚ.eval (t : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast hpoly_rat t hlt_t
      rw [hrat, Polynomial.eval_eq_sum_range, hHℚ_deg, Finset.sum_range_succ]
      push_cast
      have hsum_dist : ∑ k ∈ Finset.range (d - 1),
          ((Hℚ.coeff k : ℚ) : ℝ) * (t : ℝ) ^ k * ((d - 1).factorial : ℝ) / (t : ℝ) ^ (d - 1) =
          (∑ x ∈ Finset.range (d - 1), ((Hℚ.coeff x : ℚ) : ℝ) * (t : ℝ) ^ x) *
            ((d - 1).factorial : ℝ) / (t : ℝ) ^ (d - 1) := by
        rw [← Finset.sum_div, ← Finset.sum_mul]
      rw [hsum_dist]
      ring
    have heq0 : ((Q₀.eval 1 : ℤ) : ℝ) = 0 := tendsto_nhds_unique hpoly_lim hsum_zero
    have heq0_int : Q₀.eval 1 = 0 := by exact_mod_cast heq0
    exact hQ₀_ev heq0_int
  have hkd_eq : krullDimQuotient K I = d := le_antisymm h_upper h_lower
  have hnn := hilbertFun_nonneg_le_of_eq_poly_mul_invOneSubPow I hQ₀_ser
  have hQ₀_pos : 1 ≤ Q₀.eval 1 := by
    rcases eq_or_ne d 0 with hd0 | hdpos
    · have hser0 : hilbertSeries K I = (Q₀ : PowerSeries ℤ) := by
        have := hQ₀_mul
        rw [show N - r = 0 from hd0, pow_zero, mul_one] at this
        exact this
      have h1 : (1 : MvPolynomial ι K ⧸ I) ∈
          TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι K) I 0 :=
        TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I (MvPolynomial.isHomogeneous_one ι K)
      have : Nontrivial (MvPolynomial ι K ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hI_ne
      have hne0 : (⟨(1 : MvPolynomial ι K ⧸ I), h1⟩ :
          TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι K) I 0) ≠ 0 :=
        fun hz ↦ one_ne_zero (congrArg Subtype.val hz)
      have hpos : 1 ≤ hilbertFun K I 0 := by
        rw [hilbertFun_def]; exact Module.finrank_pos_iff.mpr ⟨⟨⟨1, h1⟩, 0, hne0⟩⟩
      have hle_sum : (hilbertFun K I 0 : ℤ) ≤
          ∑ n ∈ Finset.range (Q₀.natDegree + 1), (hilbertFun K I n : ℤ) :=
        Finset.single_le_sum (fun n _ ↦ Nat.cast_nonneg (hilbertFun K I n))
          (Finset.mem_range.mpr (Nat.succ_pos _))
      have hsum : Q₀.eval 1 =
          ∑ n ∈ Finset.range (Q₀.natDegree + 1), (hilbertFun K I n : ℤ) := by
        rw [Polynomial.eval_eq_sum_range]
        simp only [mul_one, one_pow]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hc := congrArg (PowerSeries.coeff n) hser0
        rw [coeff_hilbertSeries_eq_hilbertFun, Polynomial.coeff_coe] at hc
        exact hc.symm
      omega
    · exact eval_one_pos_of_nonneg_coeff_invOneSubPow hnn (Nat.pos_of_ne_zero hdpos) hQ₀_ev
  exact ⟨Q₀, hkd_eq ▸ hQ₀_mul, hQ₀_pos⟩

/-- **Hilbert–Serre Rational Form**: for every proper homogeneous ideal `I` of
`MvPolynomial ι K` (`[Field K]`, `[Finite ι]`), there exists `Q : Polynomial ℤ` with
`hilbertSeries K I * (1 - X)^d = Q` (`d = krullDimQuotient K I`) and `1 ≤ Q.eval 1`. -/
theorem exists_hilbertNumerator (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hI_ne : I ≠ ⊤) :
    ∃ Q : Polynomial ℤ,
      hilbertSeries K I * (1 - PowerSeries.X) ^ krullDimQuotient K I = (Q : PowerSeries ℤ) ∧
        1 ≤ Q.eval 1 :=
  exists_hilbertNumerator_aux K hI hI_ne

/-- The reduced Hilbert numerator polynomial `Q(t) ∈ ℤ[t]` of `MvPolynomial ι K ⧸ I` satisfying
`hilbertSeries K I * (1 - X)^(krullDimQuotient K I) = Q` when `I` is proper and homogeneous. -/
noncomputable def hilbertNumerator (K : Type*) [Field K] {ι : Type*} [Finite ι]
    (I : Ideal (MvPolynomial ι K)) : Polynomial ℤ :=
  let := Classical.dec (I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K) ∧ I ≠ ⊤)
  if h : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K) ∧ I ≠ ⊤ then
    Classical.choose (exists_hilbertNumerator K h.1 h.2)
  else 0

theorem hilbertNumerator_def (K : Type*) [Field K] {ι : Type*} [Finite ι]
    (I : Ideal (MvPolynomial ι K)) :
    hilbertNumerator K I =
      (let := Classical.dec (I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K) ∧ I ≠ ⊤)
       if h : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K) ∧ I ≠ ⊤ then
         Classical.choose (exists_hilbertNumerator K h.1 h.2)
       else 0) := by rfl

theorem hilbertSeries_mul_one_sub_pow_hilbertNumerator (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hI_ne : I ≠ ⊤) :
    hilbertSeries K I * (1 - PowerSeries.X) ^ krullDimQuotient K I =
      (hilbertNumerator K I : PowerSeries ℤ) := by
  classical
  rw [hilbertNumerator_def]
  split_ifs with h
  · exact (Classical.choose_spec (exists_hilbertNumerator K h.1 h.2)).1
  · exact False.elim (h ⟨hI, hI_ne⟩)

theorem one_le_eval_one_hilbertNumerator (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hI_ne : I ≠ ⊤) :
    1 ≤ (hilbertNumerator K I).eval 1 := by
  classical
  rw [hilbertNumerator_def]
  split_ifs with h
  · exact (Classical.choose_spec (exists_hilbertNumerator K h.1 h.2)).2
  · exact False.elim (h ⟨hI, hI_ne⟩)

theorem hilbertNumerator_ne_zero (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hI_ne : I ≠ ⊤) :
    hilbertNumerator K I ≠ 0 := by
  intro h0; have h1 := one_le_eval_one_hilbertNumerator K hI hI_ne
  rw [h0, Polynomial.eval_zero] at h1; omega

theorem hilbertSeries_eq_hilbertNumerator_mul_invOneSubPow (K : Type*) [Field K] {ι : Type*}
    [Finite ι] {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hI_ne : I ≠ ⊤) :
    hilbertSeries K I = (hilbertNumerator K I : PowerSeries ℤ) *
      (PowerSeries.invOneSubPow ℤ (krullDimQuotient K I)).val := by
  calc hilbertSeries K I
      = hilbertSeries K I * ((1 - PowerSeries.X) ^ krullDimQuotient K I *
          (PowerSeries.invOneSubPow ℤ (krullDimQuotient K I)).val) := by
        rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
          (PowerSeries.invOneSubPow ℤ _).inv_val, mul_one]
    _ = (hilbertSeries K I * (1 - PowerSeries.X) ^ krullDimQuotient K I) *
          (PowerSeries.invOneSubPow ℤ (krullDimQuotient K I)).val := (mul_assoc _ _ _).symm
    _ = (hilbertNumerator K I : PowerSeries ℤ) *
          (PowerSeries.invOneSubPow ℤ (krullDimQuotient K I)).val := by
        rw [hilbertSeries_mul_one_sub_pow_hilbertNumerator K hI hI_ne]

/-- Uniqueness of the reduced Hilbert–Serre representation `HS(S/I, t) * (1 - t)^d = Q(t)` with
`Q(1) ≠ 0`: any such `(Q, d)` matches `hilbertNumerator K I` and `krullDimQuotient K I`. -/
theorem krullDimQuotient_and_hilbertNumerator_eq_of_mul_eq (K : Type*) [Field K] {ι : Type*}
    [Finite ι] {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hI_ne : I ≠ ⊤)
    {d : ℕ} {Q : Polynomial ℤ}
    (hmul : hilbertSeries K I * (1 - PowerSeries.X) ^ d = (Q : PowerSeries ℤ))
    (hQ : Q.eval 1 ≠ 0) :
    krullDimQuotient K I = d ∧ hilbertNumerator K I = Q := by
  let d₀ := krullDimQuotient K I
  let Q₀ := hilbertNumerator K I
  have hmul₀ : hilbertSeries K I * (1 - PowerSeries.X) ^ d₀ = (Q₀ : PowerSeries ℤ) :=
    hilbertSeries_mul_one_sub_pow_hilbertNumerator K hI hI_ne
  have hQ₀ : Q₀.eval 1 ≠ 0 := by
    have hpos := one_le_eval_one_hilbertNumerator K hI hI_ne
    intro h0; change Q₀.eval 1 = 0 at h0; rw [h0] at hpos; omega
  have hd_eq : d₀ = d := by
    have hkill : ∀ {d₁ d₂ : ℕ} {Q₁ Q₂ : Polynomial ℤ}, d₁ ≤ d₂ →
        hilbertSeries K I * (1 - PowerSeries.X) ^ d₁ = (Q₁ : PowerSeries ℤ) →
        hilbertSeries K I * (1 - PowerSeries.X) ^ d₂ = (Q₂ : PowerSeries ℤ) →
        Q₂.eval 1 ≠ 0 → d₁ = d₂ := fun {d₁ d₂ Q₁ Q₂} hle hm₁ hm₂ hne ↦ by
      have hps : (Q₂ : PowerSeries ℤ) =
          ((Q₁ * (1 - Polynomial.X) ^ (d₂ - d₁) : Polynomial ℤ) : PowerSeries ℤ) := by
        calc (Q₂ : PowerSeries ℤ) = hilbertSeries K I * (1 - PowerSeries.X) ^ d₂ := hm₂.symm
          _ = (hilbertSeries K I * (1 - PowerSeries.X) ^ d₁) *
                (1 - PowerSeries.X) ^ (d₂ - d₁) := by
              rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
          _ = (Q₁ : PowerSeries ℤ) * (1 - PowerSeries.X) ^ (d₂ - d₁) := by rw [hm₁]
          _ = ((Q₁ * (1 - Polynomial.X) ^ (d₂ - d₁) : Polynomial ℤ) : PowerSeries ℤ) := by simp
      have hpoly : Q₂ = Q₁ * (1 - Polynomial.X) ^ (d₂ - d₁) := Polynomial.coe_injective ℤ hps
      by_contra hne_d
      have hlt : 0 < d₂ - d₁ := by omega
      have hev : Q₂.eval 1 = 0 := by
        rw [hpoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_pow hlt.ne', mul_zero]
      exact hne hev
    rcases le_total d₀ d with hle | hle
    · exact hkill hle hmul₀ hmul hQ
    · exact (hkill hle hmul hmul₀ hQ₀).symm
  refine ⟨hd_eq, Polynomial.coe_injective ℤ ?_⟩
  rw [← hmul₀, hd_eq, hmul]

/-- The rational Hilbert polynomial `HP(R/I, X) ∈ ℚ[X]` of `MvPolynomial ι K ⧸ I`. -/
noncomputable def hilbertPolyRat (K : Type*) [Field K] {ι : Type*} [Finite ι]
    (I : Ideal (MvPolynomial ι K)) : Polynomial ℚ :=
  Polynomial.hilbertPoly ((hilbertNumerator K I).map (Int.castRingHom ℚ)) (krullDimQuotient K I)

theorem hilbertPolyRat_def (K : Type*) [Field K] {ι : Type*} [Finite ι]
    (I : Ideal (MvPolynomial ι K)) :
    hilbertPolyRat K I = Polynomial.hilbertPoly
      ((hilbertNumerator K I).map (Int.castRingHom ℚ)) (krullDimQuotient K I) := by rfl

/-- For `n > (hilbertNumerator K I).natDegree`,
`(hilbertFun K I n : ℚ) = (hilbertPolyRat K I).eval n`. -/
theorem hilbertFun_eq_hilbertPolyRat_eval (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hI_ne : I ≠ ⊤)
    {n : ℕ} (hn : (hilbertNumerator K I).natDegree < n) :
    (hilbertFun K I n : ℚ) = (hilbertPolyRat K I).eval (n : ℚ) := by
  let P := (hilbertNumerator K I).map (Int.castRingHom ℚ)
  have hP_deg : P.natDegree = (hilbertNumerator K I).natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
  have hmap : PowerSeries.map (Int.castRingHom ℚ) (hilbertSeries K I) =
      (P : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ (krullDimQuotient K I)).val := by
    rw [hilbertSeries_eq_hilbertNumerator_mul_invOneSubPow K hI hI_ne, map_mul,
      map_coe_poly_int_rat, map_invOneSubPow_int_rat]
  have hcoeff := congrArg (PowerSeries.coeff n) hmap
  rw [PowerSeries.coeff_map, coeff_hilbertSeries_eq_hilbertFun,
    Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval (krullDimQuotient K I) (hP_deg ▸ hn)]
    at hcoeff
  simpa [hilbertPolyRat, P] using hcoeff

/-- Uniqueness of `hilbertPolyRat K I` as the eventual interpolating polynomial of `hilbertFun`. -/
theorem eq_hilbertPolyRat_of_eventually_eq (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hI_ne : I ≠ ⊤)
    {h : Polynomial ℚ} {N : ℕ} (hh : ∀ n > N, (hilbertFun K I n : ℚ) = h.eval (n : ℚ)) :
    h = hilbertPolyRat K I := by
  refine Polynomial.eq_of_infinite_eval_eq h (hilbertPolyRat K I) ?_
  apply ((Set.Ioi_infinite (max N (hilbertNumerator K I).natDegree)).image
    Nat.cast_injective.injOn).mono
  rintro x ⟨n, hn, rfl⟩
  simp only [Set.mem_Ioi, sup_lt_iff, Set.mem_ofPred_eq] at hn ⊢
  rw [← hh n hn.1, hilbertFun_eq_hilbertPolyRat_eval K hI hI_ne hn.2]

/-- The `j`-th Hilbert coefficient $e_j(R/I) = Q^{(j)}(1)/j! \in \mathbb{Z}$, realized cleanly
without division as the `j`-th coefficient of the Taylor expansion `Polynomial.taylor 1 Q`. -/
noncomputable def hilbertCoeff (K : Type*) [Field K] {ι : Type*} [Finite ι]
    (I : Ideal (MvPolynomial ι K)) (j : ℕ) : ℤ :=
  (Polynomial.taylor 1 (hilbertNumerator K I)).coeff j

theorem hilbertCoeff_def (K : Type*) [Field K] {ι : Type*} [Finite ι]
    (I : Ideal (MvPolynomial ι K)) (j : ℕ) :
    hilbertCoeff K I j = (Polynomial.taylor 1 (hilbertNumerator K I)).coeff j := by rfl

theorem hilbertCoeff_eq_hasseDeriv_eval_one (K : Type*) [Field K] {ι : Type*} [Finite ι]
    (I : Ideal (MvPolynomial ι K)) (j : ℕ) :
    hilbertCoeff K I j = (Polynomial.hasseDeriv j (hilbertNumerator K I)).eval 1 := by
  rw [hilbertCoeff_def, Polynomial.taylor_coeff]

@[simp]
theorem hilbertCoeff_zero_eq_eval_one (K : Type*) [Field K] {ι : Type*} [Finite ι]
    (I : Ideal (MvPolynomial ι K)) :
    hilbertCoeff K I 0 = (hilbertNumerator K I).eval 1 := by
  rw [hilbertCoeff_def, Polynomial.taylor_coeff_zero]

theorem one_le_hilbertCoeff_zero (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hI_ne : I ≠ ⊤) :
    1 ≤ hilbertCoeff K I 0 := by
  rw [hilbertCoeff_zero_eq_eval_one]
  exact one_le_eval_one_hilbertNumerator K hI hI_ne

theorem factorial_mul_hilbertCoeff_eq_iterate_derivative_eval_one (K : Type*) [Field K]
    {ι : Type*} [Finite ι] (I : Ideal (MvPolynomial ι K)) (j : ℕ) :
    (j.factorial : ℤ) * hilbertCoeff K I j =
      (Polynomial.derivative^[j] (hilbertNumerator K I)).eval 1 := by
  rw [hilbertCoeff_eq_hasseDeriv_eval_one, ← smul_eq_mul, ← Polynomial.eval_smul]
  congr 1
  change ((j.factorial • @Polynomial.hasseDeriv ℤ _ j) (hilbertNumerator K I)) = _
  rw [Polynomial.factorial_smul_hasseDeriv]

theorem hilbertCoeff_rat_eq_iterate_derivative_eval_one_div_factorial (K : Type*) [Field K]
    {ι : Type*} [Finite ι] (I : Ideal (MvPolynomial ι K)) (j : ℕ) :
    (hilbertCoeff K I j : ℚ) =
      (Polynomial.derivative^[j]
        ((hilbertNumerator K I).map (Int.castRingHom ℚ))).eval 1 / (j.factorial : ℚ) := by
  have hfact : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [eq_div_iff hfact, mul_comm]
  have hmap : ∀ k : ℕ, Polynomial.derivative^[k] ((hilbertNumerator K I).map (Int.castRingHom ℚ)) =
      (Polynomial.derivative^[k] (hilbertNumerator K I)).map (Int.castRingHom ℚ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Function.iterate_succ', Function.comp_apply]
      rw [ih, Polynomial.derivative_map]
  rw [hmap j]
  have heval := Polynomial.eval_one_map (Int.castRingHom ℚ)
    (Polynomial.derivative^[j] (hilbertNumerator K I))
  rw [heval, eq_intCast]
  exact_mod_cast factorial_mul_hilbertCoeff_eq_iterate_derivative_eval_one K I j

/-- Binomial-basis expansion of `hilbertPolyRat K I` matching Section 2.1:
`HP(R/I, X) = ∑ i < d, (-1)^(d - 1 - i) * e_{d - 1 - i}(R/I) • preHilbertPoly ℚ i 0`. -/
theorem hilbertPolyRat_eq_sum_preHilbertPoly (K : Type*) [Field K] {ι : Type*} [Finite ι]
    (I : Ideal (MvPolynomial ι K)) :
    hilbertPolyRat K I = ∑ i ∈ Finset.range (krullDimQuotient K I),
      ((-1 : ℚ) ^ (krullDimQuotient K I - 1 - i) *
        (hilbertCoeff K I (krullDimQuotient K I - 1 - i) : ℚ)) •
          Polynomial.preHilbertPoly ℚ i 0 := by
  let d := krullDimQuotient K I
  let Q := hilbertNumerator K I
  let Qℚ := Q.map (Int.castRingHom ℚ)
  let Tℚ := Polynomial.taylor 1 Qℚ
  have hQ_decomp : Qℚ = Tℚ.sum fun j a ↦ Polynomial.C (a * (-1 : ℚ) ^ j) *
      (1 - Polynomial.X) ^ j := by
    have hsum := Polynomial.sum_taylor_eq Qℚ 1
    conv_lhs => rw [← hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : (Polynomial.X - Polynomial.C (1 : ℚ)) ^ j =
        (-1 : Polynomial ℚ) ^ j * (1 - Polynomial.X) ^ j := by
      rw [← mul_pow]; simp
    dsimp only
    rw [hpow, ← mul_assoc, map_mul, map_pow, map_neg, map_one]
  have hpoly_eq : hilbertPolyRat K I = ∑ j ∈ Tℚ.support,
      ((Tℚ.coeff j * (-1 : ℚ) ^ j)) •
        Polynomial.hilbertPoly ((1 - Polynomial.X : Polynomial ℚ) ^ j) d := by
    rw [hilbertPolyRat_def]
    change Polynomial.hilbertPoly Qℚ d = _
    rw [hQ_decomp, Polynomial.sum_def]
    induction Tℚ.support using Finset.induction_on with
    | empty => simp [Polynomial.hilbertPoly_zero_left]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.hilbertPoly_add_left, ih]
      congr 1; rw [← Polynomial.smul_eq_C_mul, Polynomial.hilbertPoly_smul]
  have hterm_val : ∀ j : ℕ,
      (Tℚ.coeff j * (-1 : ℚ) ^ j) •
        Polynomial.hilbertPoly ((1 - Polynomial.X : Polynomial ℚ) ^ j) d =
      if j < d then
        ((-1 : ℚ) ^ j * (hilbertCoeff K I j : ℚ)) • Polynomial.preHilbertPoly ℚ (d - 1 - j) 0
      else 0 := fun j ↦ by
    have hc : Tℚ.coeff j = (hilbertCoeff K I j : ℚ) := by
      rw [hilbertCoeff_def]
      change (Polynomial.taylor 1 (Q.map (Int.castRingHom ℚ))).coeff j =
        ((Polynomial.taylor 1 Q).coeff j : ℚ)
      have hmt := Polynomial.map_taylor Q 1 (Int.castRingHom ℚ)
      rw [map_one] at hmt; rw [← hmt, Polynomial.coeff_map, eq_intCast]
    by_cases hjd : j < d
    · simp only [hjd, ↓reduceIte]
      have hmul : Polynomial.hilbertPoly ((1 - Polynomial.X : Polynomial ℚ) ^ j) d =
          Polynomial.preHilbertPoly ℚ (d - 1 - j) 0 := by
        have hd_eq : d = (d - j) + j := by omega
        have h1 : (1 - Polynomial.X : Polynomial ℚ) ^ j = 1 * (1 - Polynomial.X) ^ j := by simp
        rw [hd_eq, h1, Polynomial.hilbertPoly_mul_one_sub_pow_add]
        have hd1 : d - j = (d - 1 - j) + 1 := by omega
        rw [hd1, show (1 : Polynomial ℚ) = Polynomial.X ^ 0 by simp,
          Polynomial.hilbertPoly_X_pow_succ]
        have hd2 : d - 1 - j + 1 + j - 1 - j = d - 1 - j := by omega
        rw [hd2]
      rw [hmul, hc, mul_comm]
    · simp only [hjd, ↓reduceIte]
      have hzero : Polynomial.hilbertPoly ((1 - Polynomial.X : Polynomial ℚ) ^ j) d = 0 := by
        refine Polynomial.hilbertPoly_eq_zero_of_le_rootMultiplicity_one ?_
        have hne0 : (1 - Polynomial.X : Polynomial ℚ) ^ j ≠ 0 := pow_ne_zero _
          (sub_ne_zero.mpr fun h ↦ by have := congrArg (Polynomial.eval 0) h; simp at this)
        have hpow : (1 - Polynomial.X : Polynomial ℚ) ^ j =
            (-1 : Polynomial ℚ) ^ j * (Polynomial.X - Polynomial.C 1) ^ j := by
          rw [← mul_pow]; simp
        have hdvd : (Polynomial.X - Polynomial.C (1 : ℚ)) ^ d ∣ (1 - Polynomial.X) ^ j := by
          rw [hpow]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
        exact (Polynomial.le_rootMultiplicity_iff hne0).mpr hdvd
      rw [hzero, smul_zero]
  rw [hpoly_eq]; simp_rw [hterm_val]
  have hcollapse : ∑ j ∈ Tℚ.support, (if j < d then
      ((-1 : ℚ) ^ j * (hilbertCoeff K I j : ℚ)) • Polynomial.preHilbertPoly ℚ (d - 1 - j) 0
      else 0) =
      ∑ j ∈ Finset.range d,
        ((-1 : ℚ) ^ j * (hilbertCoeff K I j : ℚ)) • Polynomial.preHilbertPoly ℚ (d - 1 - j) 0 := by
    rw [← Finset.sum_filter]
    have heq_right : ∑ j ∈ Finset.range d,
        ((-1 : ℚ) ^ j * (hilbertCoeff K I j : ℚ)) • Polynomial.preHilbertPoly ℚ (d - 1 - j) 0 =
        ∑ j ∈ (Finset.range d).filter (· ∈ Tℚ.support),
          ((-1 : ℚ) ^ j * (hilbertCoeff K I j : ℚ)) •
            Polynomial.preHilbertPoly ℚ (d - 1 - j) 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj_not ↦ ?_
      have hc0 : Tℚ.coeff j = 0 := by
        by_contra hne
        exact hj_not (Finset.mem_filter.mpr ⟨hj, Polynomial.mem_support_iff.mpr hne⟩)
      have hc : Tℚ.coeff j = (hilbertCoeff K I j : ℚ) := by
        rw [hilbertCoeff_def]
        change (Polynomial.taylor 1 (Q.map (Int.castRingHom ℚ))).coeff j =
          ((Polynomial.taylor 1 Q).coeff j : ℚ)
        have hmt := Polynomial.map_taylor Q 1 (Int.castRingHom ℚ)
        rw [map_one] at hmt; rw [← hmt, Polynomial.coeff_map, eq_intCast]
      rw [← hc, hc0, mul_zero, zero_smul]
    rw [heq_right]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp [Finset.mem_range, and_comm]
  rw [hcollapse, ← Finset.sum_range_reflect (fun i ↦
    ((-1 : ℚ) ^ (d - 1 - i) * (hilbertCoeff K I (d - 1 - i) : ℚ)) •
      Polynomial.preHilbertPoly ℚ i 0) d]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j < d := Finset.mem_range.mp hj
  have hsub : d - 1 - (d - 1 - j) = j := by omega
  rw [hsub]

/-- Extracting `krullDimQuotient`, `hilbertNumerator`, and low-degree `hilbertCoeff`s from a
rational identity `HS(S/I, t) * (1 - t)^d = Q₁(t) + (1 - t)^k * R(t)` with `Q₁(1) ≠ 0` and
`1 ≤ k`. -/
theorem hilbertCoeff_eq_of_mul_one_sub_pow_eq_add_pow_mul (K : Type*) [Field K] {ι : Type*}
    [Finite ι] {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hI_ne : I ≠ ⊤)
    {d k : ℕ} (hk : 1 ≤ k) {Q₁ R : Polynomial ℤ}
    (hmul : hilbertSeries K I * (1 - PowerSeries.X) ^ d =
      ((Q₁ + (1 - Polynomial.X) ^ k * R : Polynomial ℤ) : PowerSeries ℤ))
    (hQ₁ : Q₁.eval 1 ≠ 0) :
    krullDimQuotient K I = d ∧
      hilbertNumerator K I = Q₁ + (1 - Polynomial.X) ^ k * R ∧
      ∀ j < k, hilbertCoeff K I j = (Polynomial.taylor 1 Q₁).coeff j := by
  have hkne : k ≠ 0 := by omega
  have hev : (Q₁ + (1 - Polynomial.X) ^ k * R).eval 1 ≠ 0 := by
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_pow hkne, zero_mul, add_zero]
    exact hQ₁
  obtain ⟨hd, hQ⟩ := krullDimQuotient_and_hilbertNumerator_eq_of_mul_eq K hI hI_ne hmul hev
  refine ⟨hd, hQ, fun j hj ↦ ?_⟩
  rw [hilbertCoeff_def, hQ, map_add, Polynomial.coeff_add, Polynomial.taylor_mul,
    Polynomial.taylor_pow]
  have h1X : Polynomial.taylor (1 : ℤ) (1 - Polynomial.X) = -Polynomial.X := by
    rw [map_sub, Polynomial.taylor_one, Polynomial.taylor_X]; ring
  have hpowX : (-Polynomial.X : Polynomial ℤ) ^ k =
      Polynomial.C ((-1 : ℤ) ^ k) * Polynomial.X ^ k := by
    rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← map_neg, ← map_pow]
  rw [h1X, hpowX, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  simp [show ¬ k ≤ j by omega]

theorem hilbertCoeff_zero_eq_of_mul_one_sub_pow_eq_add_pow_mul (K : Type*) [Field K] {ι : Type*}
    [Finite ι] {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hI_ne : I ≠ ⊤)
    {d k : ℕ} (hk : 1 ≤ k) {Q₁ R : Polynomial ℤ}
    (hmul : hilbertSeries K I * (1 - PowerSeries.X) ^ d =
      ((Q₁ + (1 - Polynomial.X) ^ k * R : Polynomial ℤ) : PowerSeries ℤ))
    (hQ₁ : Q₁.eval 1 ≠ 0) :
    hilbertCoeff K I 0 = Q₁.eval 1 := by
  have h := (hilbertCoeff_eq_of_mul_one_sub_pow_eq_add_pow_mul K hI hI_ne hk hmul hQ₁).2.2 0 hk
  simpa [Polynomial.taylor_coeff_zero] using h

end HilbertSerreAndCoeffs
end Papers.arxiv_2609_12730
