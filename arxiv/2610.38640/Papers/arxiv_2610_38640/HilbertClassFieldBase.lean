module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lemmermeyer, "Transfer kernels and
   the Schur multiplier", arXiv:2610.38640v1, https://arxiv.org/abs/2610.38640. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.HilbertTower

import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteSubextension
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# Embedded Hilbert Class Fields and Second Hilbert Class Field Inclusions

Helper infrastructure for Sections 1 and 3 of Franz Lemmermeyer's
*"Transfer kernels and the Schur multiplier"* (`arXiv:2610.38640v1`):

* Finite-prime and infinite-place unramifiedness of composita (`isUnramifiedAt_sup`,
  `isUnramifiedAtInfinitePlaces_sup`).
* The embedded Hilbert class field `hilbertClassFieldInBase k K` inside `SeparableClosure k`,
  establishing $K \le K^1$, $k^1 \le K^1$ for unramified abelian $K/k$, and normality/Galois
  descent `K^1 / k` when $K/k$ is Galois (`normal_hilbertClassFieldInBase`,
  `isGalois_hilbertClassFieldInBase`).
* Second Hilbert class field containment: for any $K \le k^1$, $K^1 \le k^2$
  (`hilbertClassFieldInBase_le_secondHilbertClassField`), used in Section 3 Conjecture 1.

## Source correspondence (`transfer_final.tex`)

* Section 1 (`lines 92–95`): `hilbertClassFieldInBase`, `le_hilbertClassFieldInBase`,
  `hilbertClassField_le_hilbertClassFieldInBase`, `isGalois_hilbertClassFieldInBase`.
* Section 3, Conjecture 1 (`lines 259–265`): `hilbertClassFieldInBase_le_secondHilbertClassField`.
-/

public noncomputable section

namespace Papers.arxiv_2610_38640

open IntermediateField IsDedekindDomain NumberField
open TauCeti TauCeti.ClassFieldTheory

section UnramifiedHelpers

/-- Transport `Algebra.IsUnramifiedAt` along a compatible pair of ring isomorphisms. -/
theorem isUnramifiedAt_of_ringEquiv {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : R ≃+* R) (ψ : A ≃+* B)
    (hcomm : ∀ r : R, ψ (algebraMap R A (f r)) = algebraMap R B r)
    {q : Ideal B} [q.IsPrime] (hA : Algebra.IsUnramifiedAt R (q.comap (ψ : A →+* B))) :
    Algebra.IsUnramifiedAt R q := by
  let p := q.comap (ψ : A →+* B)
  have hcompl := Ideal.map_primeCompl_comap_of_surjective (ψ : A →+* B) ψ.surjective q
  let eLoc : Localization.AtPrime p ≃+* Localization.AtPrime q :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime p) (Localization.AtPrime q) ψ hcompl
  have hf := RingHom.FormallyUnramified.of_surjective (f := (f : R →+* R)) f.surjective
  have heLoc := RingHom.FormallyUnramified.of_surjective
    (f := (eLoc : Localization.AtPrime p →+* Localization.AtPrime q)) eLoc.surjective
  have hcomp := RingHom.FormallyUnramified.comp
    (RingHom.FormallyUnramified.comp hf (RingHom.formallyUnramified_algebraMap.mpr hA)) heLoc
  have heq : (eLoc : Localization.AtPrime p →+* Localization.AtPrime q).comp
      ((algebraMap R (Localization.AtPrime p)).comp (f : R →+* R)) =
      algebraMap R (Localization.AtPrime q) := by
    ext r; simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom]
    have h1 := IsLocalization.ringEquivOfRingEquiv_eq (S := Localization.AtPrime p)
      (Q := Localization.AtPrime q) hcompl (algebraMap R A (f r))
    rw [IsScalarTower.algebraMap_apply R A (Localization.AtPrime p), h1, hcomm r,
      ← IsScalarTower.algebraMap_apply R B (Localization.AtPrime q)]
  rw [heq] at hcomp; exact RingHom.formallyUnramified_algebraMap.mp hcomp

/-- Transport `IsAbelianGalois` along a compatible pair of field isomorphisms. -/
theorem isAbelianGalois_of_ringEquiv {R A B : Type*} [Field R] [Field A] [Field B]
    [Algebra R A] [Algebra R B] [IsAbelianGalois R A] (f : R ≃+* R) (ψ : A ≃+* B)
    (hcomm : (algebraMap R B).comp (f : R →+* R) = (ψ : A →+* B).comp (algebraMap R A)) :
    IsAbelianGalois R B := by
  have _ : IsGalois R B := IsGalois.of_equiv_equiv hcomm
  let tr (g : Gal(B/R)) : Gal(A/R) :=
    AlgEquiv.ofRingEquiv (f := ψ.trans (g.toRingEquiv.trans ψ.symm)) fun r ↦ ψ.injective <| by
      have hr : algebraMap R B (f r) = ψ (algebraMap R A r) := RingHom.congr_fun hcomm r
      change ψ (ψ.symm (g (ψ (algebraMap R A r)))) = ψ (algebraMap R A r)
      rw [RingEquiv.apply_symm_apply, ← hr, g.commutes]
  refine { toIsMulCommutative := ⟨⟨fun g₁ g₂ ↦ AlgEquiv.ext fun b ↦ ?_⟩⟩ }
  have hc := DFunLike.congr_fun
    (TauCeti.algEquiv_commute_of_isAbelianGalois (tr g₁) (tr g₂)).eq (ψ.symm b)
  have heq : ψ.symm (g₁ (g₂ b)) = ψ.symm (g₂ (g₁ b)) := by
    simpa [tr, AlgEquiv.mul_apply, RingEquiv.apply_symm_apply] using hc
  exact ψ.symm.injective heq

/-- Transport `IsUnramifiedAtInfinitePlaces` along a compatible pair of field isomorphisms. -/
theorem isUnramifiedAtInfinitePlaces_of_ringEquiv {K₁ K₂ L M : Type*}
    [Field K₁] [Field K₂] [Field L] [Field M] [Algebra K₁ L] [Algebra K₂ M]
    [h : IsUnramifiedAtInfinitePlaces K₁ L] (f : K₁ ≃+* K₂) (ψ : L ≃+* M)
    (hcomm : (algebraMap K₂ M).comp (f : K₁ →+* K₂) = (ψ : L →+* M).comp (algebraMap K₁ L)) :
    IsUnramifiedAtInfinitePlaces K₂ M where
  isUnramified w := by
    rw [InfinitePlace.isUnramified_iff]
    rcases InfinitePlace.isUnramified_iff.mp (h.1 (w.comap (ψ : L →+* M))) with hr | hc
    · exact .inl ((InfinitePlace.isReal_comap_iff ψ).mp hr)
    · rw [← InfinitePlace.comap_comp, ← hcomm, InfinitePlace.comap_comp,
        ← InfinitePlace.not_isReal_iff_isComplex] at hc
      exact .inr (InfinitePlace.not_isReal_iff_isComplex.mp fun hr ↦
        hc ((InfinitePlace.isReal_comap_iff f).mpr hr))

/-- Pull back finite-prime unramifiedness along an `E`-algebra isomorphism. -/
theorem isUnramifiedAt_pullback_algEquiv {E A B : Type*} [Field E] [Field A] [Field B]
    [Algebra E A] [Algebra E B] (e : A ≃ₐ[E] B)
    (hA : ∀ w : HeightOneSpectrum (𝓞 A), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal)
    (w : HeightOneSpectrum (𝓞 B)) : Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal := by
  let ψ := NumberField.RingOfIntegers.mapAlgEquiv e
  let q := w.asIdeal.comap (ψ : 𝓞 A →+* 𝓞 B)
  have hq : q ≠ ⊥ := (Ideal.comap_mapRingEquiv_eq_bot_iff w.asIdeal e.toRingEquiv).not.mpr w.ne_bot
  exact (ψ.isUnramifiedAt_iff_of_eq_comap (p := q) rfl).mp (hA ⟨q, inferInstance, hq⟩)

/-- Transitivity of finite-prime unramifiedness in a tower of fields. -/
theorem isUnramifiedAt_tower {A E F : Type*} [Field A] [Field E] [Field F]
    [Algebra A E] [Algebra E F] [Algebra A F] [IsScalarTower A E F]
    (h1 : ∀ p : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 A) p.asIdeal)
    (h2 : ∀ w : HeightOneSpectrum (𝓞 F), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal)
    (w : HeightOneSpectrum (𝓞 F)) : Algebra.IsUnramifiedAt (𝓞 A) w.asIdeal := by
  let p := Ideal.comap (algebraMap (𝓞 E) (𝓞 F)) w.asIdeal
  have _ : w.asIdeal.LiesOver p := ⟨rfl⟩
  have _ : Algebra.IsUnramifiedAt (𝓞 A) p := h1 (w.under (𝓞 E))
  have _ : Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal := h2 w
  exact Algebra.IsUnramifiedAt.comp p w.asIdeal

private lemma eq_one_of_fixingSubgroup_sup_eq_top {k M : Type*} [Field k] [Field M] [Algebra k M]
    {E₁ E₂ : IntermediateField k M} (hsup : E₁ ⊔ E₂ = ⊤) (σ : Gal(M/k))
    (h₁ : σ ∈ E₁.fixingSubgroup) (h₂ : σ ∈ E₂.fixingSubgroup) : σ = 1 := by
  let Fix : IntermediateField k M :=
    { carrier := { x : M | σ x = x }
      mul_mem' := fun {a b} ha hb ↦ by
        change σ (a * b) = a * b; rw [map_mul]; exact congrArg₂ (· * ·) ha hb
      one_mem' := map_one σ
      add_mem' := fun {a b} ha hb ↦ by
        change σ (a + b) = a + b; rw [map_add]; exact congrArg₂ (· + ·) ha hb
      zero_mem' := map_zero σ
      algebraMap_mem' := fun r ↦ σ.commutes r
      inv_mem' := fun {a} ha ↦ by
        have ha' : σ a = a := ha
        change σ a⁻¹ = a⁻¹
        rw [map_inv₀, ha'] }
  have hle : (⊤ : IntermediateField k M) ≤ Fix := by
    rw [← hsup, sup_le_iff]
    exact ⟨fun x hx ↦ h₁ ⟨x, hx⟩, fun x hx ↦ h₂ ⟨x, hx⟩⟩
  ext x
  exact hle IntermediateField.mem_top

/-- The compositum of two Galois number-field extensions unramified at all finite primes is
unramified at all finite primes. -/
theorem isUnramifiedAt_sup {k : Type} [Field k] [NumberField k]
    (L₁ L₂ : IntermediateField k (SeparableClosure k))
    [FiniteDimensional k L₁] [FiniteDimensional k L₂] [IsGalois k L₁] [IsGalois k L₂]
    (h₁ : ∀ w : HeightOneSpectrum (𝓞 L₁), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    (h₂ : ∀ w : HeightOneSpectrum (𝓞 L₂), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    (w : HeightOneSpectrum (𝓞 ↥(L₁ ⊔ L₂))) :
    Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal := by
  let M := L₁ ⊔ L₂
  have _ : FiniteDimensional k M := IntermediateField.finiteDimensional_sup L₁ L₂
  have _ : NumberField M := .of_module_finite k M
  have _ : IsGalois k M := inferInstance
  let E₁ : IntermediateField k M := L₁.restrict le_sup_left
  let E₂ : IntermediateField k M := L₂.restrict le_sup_right
  have h1M (q : HeightOneSpectrum (𝓞 E₁)) : Algebra.IsUnramifiedAt (𝓞 k) q.asIdeal :=
    isUnramifiedAt_pullback_algEquiv ((IntermediateField.liftAlgEquiv E₁).trans
      (IntermediateField.equivOfEq (IntermediateField.lift_restrict le_sup_left))).symm h₁ q
  have h2M (q : HeightOneSpectrum (𝓞 E₂)) : Algebra.IsUnramifiedAt (𝓞 k) q.asIdeal :=
    isUnramifiedAt_pullback_algEquiv ((IntermediateField.liftAlgEquiv E₂).trans
      (IntermediateField.equivOfEq (IntermediateField.lift_restrict le_sup_right))).symm h₂ q
  have hi1 : w.asIdeal.inertia Gal(M/k) ≤ E₁.fixingSubgroup := by
    refine (Ideal.ramificationIdx_under_fixedField_eq_one_iff w.asIdeal E₁.fixingSubgroup).mp ?_
    have hE1eq : fixedField E₁.fixingSubgroup = E₁ :=
      IntermediateField.fixedField_fixingSubgroup E₁
    have _ : Algebra.IsUnramifiedAt (𝓞 k)
        (w.asIdeal.under (𝓞 ↥(fixedField E₁.fixingSubgroup))) :=
      isUnramifiedAt_pullback_algEquiv (IntermediateField.equivOfEq hE1eq).symm h1M
        (w.under (𝓞 ↥(fixedField E₁.fixingSubgroup)))
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (R := 𝓞 k)
  have hi2 : w.asIdeal.inertia Gal(M/k) ≤ E₂.fixingSubgroup := by
    refine (Ideal.ramificationIdx_under_fixedField_eq_one_iff w.asIdeal E₂.fixingSubgroup).mp ?_
    have hE2eq : fixedField E₂.fixingSubgroup = E₂ :=
      IntermediateField.fixedField_fixingSubgroup E₂
    have _ : Algebra.IsUnramifiedAt (𝓞 k)
        (w.asIdeal.under (𝓞 ↥(fixedField E₂.fixingSubgroup))) :=
      isUnramifiedAt_pullback_algEquiv (IntermediateField.equivOfEq hE2eq).symm h2M
        (w.under (𝓞 ↥(fixedField E₂.fixingSubgroup)))
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (R := 𝓞 k)
  have hsup : E₁ ⊔ E₂ = ⊤ := by
    apply IntermediateField.lift_injective M
    rw [IntermediateField.lift_sup, IntermediateField.lift_restrict,
      IntermediateField.lift_restrict, IntermediateField.lift_top]
  have hbot : w.asIdeal.inertia Gal(M/k) = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    exact Subgroup.mem_bot.mpr (eq_one_of_fixingSubgroup_sup_eq_top hsup σ (hi1 hσ) (hi2 hσ))
  exact (Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := k) w.asIdeal).mpr hbot

/-- The compositum of two extensions unramified at all infinite places is unramified at all
infinite places. -/
theorem isUnramifiedAtInfinitePlaces_sup {k : Type} [Field k]
    (L₁ L₂ : IntermediateField k (SeparableClosure k))
    [h₁ : IsUnramifiedAtInfinitePlaces k L₁]
    [h₂ : IsUnramifiedAtInfinitePlaces k L₂] :
    IsUnramifiedAtInfinitePlaces k ↥(L₁ ⊔ L₂) where
  isUnramified w := by
    rw [InfinitePlace.isUnramified_iff]
    by_cases hv : (w.comap (algebraMap k ↥(L₁ ⊔ L₂))).IsReal
    · left
      rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
      let R : IntermediateField k ↥(L₁ ⊔ L₂) :=
        (Subfield.comap w.embedding (RingHom.fieldRange Complex.ofRealHom)).toIntermediateField
          fun x ↦ by
            have h1 := ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hv)
            have h4 : (w.comap (algebraMap k ↥(L₁ ⊔ L₂))).embedding x =
                w.embedding (algebraMap k ↥(L₁ ⊔ L₂) x) := by
              rw [InfinitePlace.comap_embedding_of_isReal (algebraMap k ↥(L₁ ⊔ L₂)) hv]; rfl
            exact ⟨(w.embedding (algebraMap k ↥(L₁ ⊔ L₂) x)).re,
              Complex.conj_eq_iff_re.mp (h4 ▸ RingHom.congr_fun h1 x)⟩
      have hstep : ∀ (L : IntermediateField k (SeparableClosure k)),
          IsUnramifiedAtInfinitePlaces k L → L ≤ L₁ ⊔ L₂ → L ≤ R.map (L₁ ⊔ L₂).val :=
        fun L hL hle x hx ↦ by
        refine ⟨⟨x, hle hx⟩, ?_, rfl⟩
        let incl : L →ₐ[k] ↥(L₁ ⊔ L₂) := IntermediateField.inclusion hle
        let wi : InfinitePlace L := w.comap (incl : L →+* ↥(L₁ ⊔ L₂))
        have hwi_comap : wi.comap (algebraMap k L) = w.comap (algebraMap k ↥(L₁ ⊔ L₂)) := by
          rw [← InfinitePlace.comap_comp, incl.comp_algebraMap]
        have hwi_real : wi.IsReal :=
          (InfinitePlace.isUnramified_iff.mp (hL.1 wi)).resolve_right fun hc ↦
            InfinitePlace.not_isReal_iff_isComplex.mpr (hwi_comap ▸ hc) hv
        have hpsi : ComplexEmbedding.IsReal (w.embedding.comp (incl : L →+* ↥(L₁ ⊔ L₂))) := by
          rwa [← InfinitePlace.isReal_mk_iff, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
        have hconj := RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hpsi) ⟨x, hx⟩
        exact ⟨(w.embedding ⟨x, hle hx⟩).re, Complex.conj_eq_iff_re.mp hconj⟩
      have hsup : L₁ ⊔ L₂ ≤ R.map (L₁ ⊔ L₂).val :=
        sup_le (hstep L₁ h₁ le_sup_left) (hstep L₂ h₂ le_sup_right)
      ext ⟨y, hy⟩
      obtain ⟨z, ⟨r, hr⟩, hzy⟩ := hsup hy
      rw [← (Subtype.ext hzy : z = ⟨y, hy⟩)]
      change starRingEnd ℂ (w.embedding z) = w.embedding z
      rw [← hr]; exact Complex.conj_ofReal r
    · exact .inr (InfinitePlace.not_isReal_iff_isComplex.mp hv)

end UnramifiedHelpers

/-! ## 1. Embedding the Hilbert Class Field `K¹` Over `k` -/

section HilbertInBase

variable (k : Type) [Field k] (K : IntermediateField k (SeparableClosure k)) [NumberField K]

/-- The Hilbert class field $K^1$ of an intermediate field $K \le k^{\mathrm{sep}}$, embedded
inside $k^{\mathrm{sep}}$ via `TauCeti.separableClosureRingEquiv k K K.val`. -/
@[irreducible]
def hilbertClassFieldInBase : IntermediateField k (SeparableClosure k) :=
  let e := TauCeti.separableClosureRingEquiv k K K.val
  ((hilbertClassField K).toSubfield.comap e.symm.toRingHom).toIntermediateField fun x ↦ by
    rw [Subfield.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      TauCeti.separableClosureRingEquiv_symm_algebraMap_base]
    exact (hilbertClassField K).algebraMap_mem (algebraMap k K x)

@[simp, grind =]
theorem mem_hilbertClassFieldInBase_iff (x : SeparableClosure k) :
    x ∈ hilbertClassFieldInBase k K ↔
      (TauCeti.separableClosureRingEquiv k K K.val).symm x ∈ hilbertClassField K := by
  unfold hilbertClassFieldInBase
  exact Iff.rfl

/-- Inclusion $K \le K^1$ in `SeparableClosure k`. -/
theorem le_hilbertClassFieldInBase : K ≤ hilbertClassFieldInBase k K := fun x hx ↦ by
  rw [mem_hilbertClassFieldInBase_iff,
    show x = K.val ⟨x, hx⟩ from rfl, TauCeti.separableClosureRingEquiv_symm_apply_eq_algebraMap]
  exact (hilbertClassField K).algebraMap_mem ⟨x, hx⟩

/-- Canonical ring isomorphism $H(K) \simeq+* K^1$. -/
def hilbertClassFieldInBaseRingEquiv :
    hilbertClassField K ≃+* hilbertClassFieldInBase k K where
  toFun x := ⟨TauCeti.separableClosureRingEquiv k K K.val x, by
    rw [mem_hilbertClassFieldInBase_iff, RingEquiv.symm_apply_apply]; exact x.2⟩
  invFun y := ⟨(TauCeti.separableClosureRingEquiv k K K.val).symm y,
    (mem_hilbertClassFieldInBase_iff k K y).mp y.2⟩
  left_inv x := Subtype.ext (RingEquiv.symm_apply_apply _ x.1)
  right_inv y := Subtype.ext (RingEquiv.apply_symm_apply _ y.1)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Canonical $K$-algebra structure on the Hilbert class field `hilbertClassField K`. -/
@[instance_reducible, expose]
def hilbertClassFieldAlgebra : Algebra K (hilbertClassField K) :=
  (hilbertClassField K).algebra'

/-- Canonical $K$-algebra isomorphism $H(K) \simeq_K K^1$ for any compatible tower algebra structure
on $K^1 / K$. -/
def hilbertClassFieldInBaseEquiv
    [inst : Algebra K (hilbertClassFieldInBase k K)]
    [IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k)] :
    @AlgEquiv K (hilbertClassField K) (hilbertClassFieldInBase k K) _ _ _
      (hilbertClassFieldAlgebra k K) inst :=
  let _ : Algebra K (hilbertClassField K) := hilbertClassFieldAlgebra k K
  @AlgEquiv.mk K (hilbertClassField K) (hilbertClassFieldInBase k K) _ _ _
    (hilbertClassFieldAlgebra k K) inst
    (hilbertClassFieldInBaseRingEquiv k K).toEquiv
    (hilbertClassFieldInBaseRingEquiv k K).map_mul'
    (hilbertClassFieldInBaseRingEquiv k K).map_add'
    fun c ↦ Subtype.ext <| by
      have hc : ((algebraMap K (hilbertClassFieldInBase k K) c :
          hilbertClassFieldInBase k K) : SeparableClosure k) = c.1 :=
        (IsScalarTower.algebraMap_apply K (hilbertClassFieldInBase k K) (SeparableClosure k) c).symm
      change TauCeti.separableClosureRingEquiv k K K.val
          (algebraMap K (SeparableClosure K) c) =
        ((algebraMap K (hilbertClassFieldInBase k K) c : hilbertClassFieldInBase k K) :
          SeparableClosure k)
      rw [TauCeti.separableClosureRingEquiv_algebraMap, hc]; rfl

theorem finiteDimensional_hilbertClassFieldInBase_over_K
    [Algebra K (hilbertClassFieldInBase k K)]
    [IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k)] :
    FiniteDimensional K (hilbertClassFieldInBase k K) :=
  let _ : Algebra K (hilbertClassField K) := hilbertClassFieldAlgebra k K
  let _ : Module K (hilbertClassField K) :=
    @Algebra.toModule K (hilbertClassField K) _ _ (hilbertClassFieldAlgebra k K)
  let _ : Module K (hilbertClassFieldInBase k K) := Algebra.toModule
  @Module.Finite.equiv K (hilbertClassField K) (hilbertClassFieldInBase k K) _ _ _ _ _
    (inferInstance : FiniteDimensional K (hilbertClassField K))
    (hilbertClassFieldInBaseEquiv k K).toLinearEquiv

instance finiteDimensional_hilbertClassFieldInBase :
    FiniteDimensional k (hilbertClassFieldInBase k K) :=
  have _ : CharZero k := RingHom.charZero (algebraMap k K)
  have _ : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  have _ : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  let _ : Algebra K (hilbertClassFieldInBase k K) :=
    (IntermediateField.inclusion (le_hilbertClassFieldInBase k K)).toAlgebra
  have _ : IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k K (hilbertClassFieldInBase k K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional K (hilbertClassFieldInBase k K) :=
    finiteDimensional_hilbertClassFieldInBase_over_K k K
  Module.Finite.trans K (hilbertClassFieldInBase k K)

theorem isAbelianGalois_hilbertClassFieldInBase_over_K
    [Algebra K (hilbertClassFieldInBase k K)]
    [IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k)] :
    IsAbelianGalois K (hilbertClassFieldInBase k K) :=
  let _ : Algebra K (hilbertClassField K) := hilbertClassFieldAlgebra k K
  IsAbelianGalois.of_algHom (hilbertClassFieldInBaseEquiv k K).symm.toAlgHom

/-- Every finite prime of $K^1$ is unramified over $\mathcal{O}_K$. -/
theorem isUnramifiedAt_hilbertClassFieldInBase_over_K
    [Algebra K (hilbertClassFieldInBase k K)]
    [IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k)]
    (w : HeightOneSpectrum (𝓞 (hilbertClassFieldInBase k K))) :
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
  let _ : Algebra K (hilbertClassField K) := hilbertClassFieldAlgebra k K
  isUnramifiedAt_pullback_algEquiv (hilbertClassFieldInBaseEquiv k K)
    (isUnramifiedAt_hilbertClassField K) w

/-- Every infinite place of $K$ is unramified in $K^1$. -/
theorem isUnramifiedAtInfinitePlaces_hilbertClassFieldInBase_over_K
    [Algebra K (hilbertClassFieldInBase k K)]
    [IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k)] :
    IsUnramifiedAtInfinitePlaces K (hilbertClassFieldInBase k K) :=
  let _ : Algebra K (hilbertClassField K) := hilbertClassFieldAlgebra k K
  isUnramifiedAtInfinitePlaces_of_ringEquiv (RingEquiv.refl K)
    (hilbertClassFieldInBaseEquiv k K).toRingEquiv
    (RingHom.ext fun x ↦ ((hilbertClassFieldInBaseEquiv k K).commutes x).symm)

/-- When $K/k$ is unramified at all finite primes, $K^1/k$ is unramified at all finite primes. -/
theorem isUnramifiedAt_hilbertClassFieldInBase
    (hfin : ∀ w : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    (w : HeightOneSpectrum (𝓞 (hilbertClassFieldInBase k K))) :
    Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal :=
  let _ : Algebra K (hilbertClassFieldInBase k K) :=
    (IntermediateField.inclusion (le_hilbertClassFieldInBase k K)).toAlgebra
  have _ : IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k K (hilbertClassFieldInBase k K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  isUnramifiedAt_tower hfin (isUnramifiedAt_hilbertClassFieldInBase_over_K k K) w

/-- When $K/k$ is unramified at infinite places, $K^1/k$ is unramified at infinite places. -/
theorem isUnramifiedAtInfinitePlaces_hilbertClassFieldInBase
    [IsUnramifiedAtInfinitePlaces k K] :
    IsUnramifiedAtInfinitePlaces k (hilbertClassFieldInBase k K) :=
  let _ : Algebra K (hilbertClassFieldInBase k K) :=
    (IntermediateField.inclusion (le_hilbertClassFieldInBase k K)).toAlgebra
  have _ : IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k K (hilbertClassFieldInBase k K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsUnramifiedAtInfinitePlaces K (hilbertClassFieldInBase k K) :=
    isUnramifiedAtInfinitePlaces_hilbertClassFieldInBase_over_K k K
  IsUnramifiedAtInfinitePlaces.trans k K (hilbertClassFieldInBase k K)

variable [NumberField k]

instance numberField_hilbertClassFieldInBase :
    NumberField (hilbertClassFieldInBase k K) :=
  .of_module_finite k (hilbertClassFieldInBase k K)

/-- If $K/k$ is Galois, then $K^1$ is normal over $k$. -/
theorem normal_hilbertClassFieldInBase [IsGalois k K] :
    Normal k (hilbertClassFieldInBase k K) := by
  refine normal_iff_forall_map_le'.mpr fun σ y hy ↦ ?_
  let σ' : SeparableClosure k →ₐ[k] SeparableClosure k := σ
  set M := (hilbertClassFieldInBase k K).map σ'
  have hKM : K ≤ M := by
    rw [← normal_iff_forall_map_eq'.mp (inferInstance : Normal k K) σ]
    exact IntermediateField.map_mono σ' (le_hilbertClassFieldInBase k K)
  let _ : Algebra K (hilbertClassFieldInBase k K) :=
    (IntermediateField.inclusion (le_hilbertClassFieldInBase k K)).toAlgebra
  have _ : IsScalarTower k K (hilbertClassFieldInBase k K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra K M := (IntermediateField.inclusion hKM).toAlgebra
  have _ : IsScalarTower k K M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K M (SeparableClosure k) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite k K M
  have _ : NumberField M := .of_module_finite k M
  let σ₁ : K ≃ₐ[k] K := AlgEquiv.restrictNormalHom K σ
  let ψ : hilbertClassFieldInBase k K ≃+* M :=
    (IntermediateField.equivMap (hilbertClassFieldInBase k K) σ').toRingEquiv
  have hcomm_pt (x : K) :
      algebraMap K M (σ₁ x) = ψ (algebraMap K (hilbertClassFieldInBase k K) x) := by
    apply Subtype.ext
    have hx2 : ((algebraMap K (hilbertClassFieldInBase k K) x : hilbertClassFieldInBase k K) :
        SeparableClosure k) = x.1 := by
      rw [← IntermediateField.algebraMap_apply, ← IsScalarTower.algebraMap_apply]; rfl
    change (σ₁ x : SeparableClosure k) =
      σ ((algebraMap K (hilbertClassFieldInBase k K) x : hilbertClassFieldInBase k K) :
        SeparableClosure k)
    rw [hx2]; exact AlgEquiv.restrictNormal_commutes σ K x
  have hcomm : (algebraMap K M).comp (σ₁.toRingEquiv : K →+* K) =
      (ψ : hilbertClassFieldInBase k K →+* M).comp (algebraMap K (hilbertClassFieldInBase k K)) :=
    RingHom.ext hcomm_pt
  let fO : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv σ₁.toRingEquiv
  let ψO : 𝓞 (hilbertClassFieldInBase k K) ≃+* 𝓞 M := RingOfIntegers.mapRingEquiv ψ
  have hcommO (r : 𝓞 K) :
      ψO (algebraMap (𝓞 K) (𝓞 (hilbertClassFieldInBase k K)) (fO.symm r)) =
        algebraMap (𝓞 K) (𝓞 M) r := by
    apply RingOfIntegers.ext
    have hr := hcomm_pt (σ₁.symm r.1); rw [AlgEquiv.apply_symm_apply] at hr; exact hr.symm
  have hMfin (w : HeightOneSpectrum (𝓞 M)) : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
    let q := w.asIdeal.comap (ψO : 𝓞 (hilbertClassFieldInBase k K) →+* 𝓞 M)
    have hq_ne : q ≠ ⊥ := (Ideal.comap_mapRingEquiv_eq_bot_iff w.asIdeal ψ).not.mpr w.ne_bot
    exact isUnramifiedAt_of_ringEquiv fO.symm ψO hcommO
      (isUnramifiedAt_hilbertClassFieldInBase_over_K k K ⟨q, inferInstance, hq_ne⟩)
  have _ : IsAbelianGalois K M :=
    have _ : IsAbelianGalois K (hilbertClassFieldInBase k K) :=
      isAbelianGalois_hilbertClassFieldInBase_over_K k K
    isAbelianGalois_of_ringEquiv σ₁.toRingEquiv ψ hcomm
  have _ : IsUnramifiedAtInfinitePlaces K M :=
    have _ : IsUnramifiedAtInfinitePlaces K (hilbertClassFieldInBase k K) :=
      isUnramifiedAtInfinitePlaces_hilbertClassFieldInBase_over_K k K
    isUnramifiedAtInfinitePlaces_of_ringEquiv σ₁.toRingEquiv ψ hcomm
  exact (mem_hilbertClassFieldInBase_iff k K y).mpr
    ((fieldRange_le_hilbertClassField_iff (K.val.liftToSeparableClosure M.val fun _ ↦ rfl)).mpr
      ⟨hMfin, inferInstance⟩
      ⟨⟨y, hy⟩, AlgHom.liftToSeparableClosure_apply K.val M.val (fun _ ↦ rfl) ⟨y, hy⟩⟩)

/-- If $K/k$ is Galois, then $K^1/k$ is Galois. -/
theorem isGalois_hilbertClassFieldInBase [IsGalois k K] :
    IsGalois k (hilbertClassFieldInBase k K) :=
  have _ := normal_hilbertClassFieldInBase k K
  ⟨⟩

/-- If $K/k$ is an everywhere-unramified abelian extension, then $k^1 \le K^1$ inside
`SeparableClosure k`. -/
theorem hilbertClassField_le_hilbertClassFieldInBase [IsAbelianGalois k K]
    (hfin : ∀ w : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    [IsUnramifiedAtInfinitePlaces k K] :
    hilbertClassField k ≤ hilbertClassFieldInBase k K := by
  have hKle : K ≤ hilbertClassField k := by
    simpa only [fieldRange_val] using (fieldRange_le_hilbertClassField_iff K.val).mpr
      ⟨hfin, inferInstance⟩
  let _ : Algebra K (hilbertClassField k) := (IntermediateField.inclusion hKle).toAlgebra
  have _ : IsScalarTower k K (hilbertClassField k) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K (hilbertClassField k) (SeparableClosure k) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional K (hilbertClassField k) :=
    Module.Finite.of_restrictScalars_finite k K (hilbertClassField k)
  have _ : NumberField (hilbertClassField k) := inferInstance
  have _ : IsAbelianGalois K (hilbertClassField k) := IsAbelianGalois.tower_top k K _
  have _ : IsUnramifiedAtInfinitePlaces K (hilbertClassField k) :=
    IsUnramifiedAtInfinitePlaces.top k K (hilbertClassField k)
  have hk1fin (w : HeightOneSpectrum (𝓞 (hilbertClassField k))) :
      Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
    have _ : Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal := isUnramifiedAt_hilbertClassField k w
    exact Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 k) w.asIdeal
  intro y hy
  exact (mem_hilbertClassFieldInBase_iff k K y).mpr
    ((fieldRange_le_hilbertClassField_iff
      (K.val.liftToSeparableClosure (hilbertClassField k).val fun _ ↦ rfl)).mpr
      ⟨hk1fin, inferInstance⟩
      ⟨⟨y, hy⟩,
        AlgHom.liftToSeparableClosure_apply K.val (hilbertClassField k).val
          (fun _ ↦ rfl) ⟨y, hy⟩⟩)

end HilbertInBase

section SecondHilbert

private lemma isAbelianGalois_sup_right_of_isAbelianGalois
    {k : Type} [Field k]
    {K K₁ E : IntermediateField k (SeparableClosure k)}
    (hK1 : K ≤ K₁) (hKE : K ≤ E)
    [FiniteDimensional k K₁] [FiniteDimensional k E] [IsGalois k K₁] [IsGalois k E]
    [Algebra K K₁] [IsScalarTower K K₁ (SeparableClosure k)] [IsAbelianGalois K K₁]
    [Algebra E ↥(K₁ ⊔ E)] [IsScalarTower k E ↥(K₁ ⊔ E)]
    [IsScalarTower E ↥(K₁ ⊔ E) (SeparableClosure k)] :
    IsAbelianGalois E ↥(K₁ ⊔ E) := by
  let L := K₁ ⊔ E
  have _ : FiniteDimensional k L := IntermediateField.finiteDimensional_sup K₁ E
  have _ : IsGalois k L := inferInstance
  have _ : IsGalois E L := IsGalois.tower_top_of_isGalois k E L
  let incl : K₁ →ₐ[k] L := IntermediateField.inclusion le_sup_left
  let res0 (σ : Gal(L/E)) : Gal(K₁/k) := incl.restrictNormalHom (σ.restrictScalars k)
  let res : Gal(L/E) →* Gal(K₁/K) :=
    { toFun := fun σ ↦
        { (res0 σ).toRingEquiv with
          commutes' := fun x ↦ Subtype.ext <| by
            have hxE : x.1 ∈ E := hKE x.2
            have halgE : algebraMap E L ⟨x.1, hxE⟩ = ⟨x.1, (le_sup_right : E ≤ L) hxE⟩ :=
              Subtype.ext (IsScalarTower.algebraMap_apply E L (SeparableClosure k) ⟨x.1, hxE⟩).symm
            have h1 : (σ.restrictScalars k) ⟨x.1, (le_sup_right : E ≤ L) hxE⟩ =
                ⟨x.1, (le_sup_right : E ≤ L) hxE⟩ := by
              rw [← halgE]
              change σ (algebraMap E L ⟨x.1, hxE⟩) = algebraMap E L ⟨x.1, hxE⟩
              exact σ.commutes ⟨x.1, hxE⟩
            have hx_mem : x.1 ∈ K₁ := hK1 x.2
            have h2 := congrArg (fun z : L ↦ (z : SeparableClosure k))
              (incl.restrictNormalHom_commutes (σ.restrictScalars k) ⟨x.1, hx_mem⟩)
            have h1' : ((σ.restrictScalars k) (incl ⟨x.1, hx_mem⟩) :
                SeparableClosure k) = x.1 := by
              have heq : (σ.restrictScalars k) (incl ⟨x.1, hx_mem⟩) =
                  (σ.restrictScalars k) ⟨x.1, (le_sup_right : E ≤ L) hxE⟩ := rfl
              rw [heq, h1]
            have hcoe : ((res0 σ ⟨x.1, hx_mem⟩ : K₁) : SeparableClosure k) =
                ((incl (res0 σ ⟨x.1, hx_mem⟩) : L) : SeparableClosure k) := rfl
            have halg : ((algebraMap K K₁ x : K₁) : SeparableClosure k) = x.1 :=
              (IsScalarTower.algebraMap_apply K K₁ (SeparableClosure k) x).symm
            have hres_eq : (⟨x.1, hx_mem⟩ : K₁) = algebraMap K K₁ x :=
              Subtype.ext halg.symm
            change ((res0 σ (algebraMap K K₁ x) : K₁) : SeparableClosure k) =
              ((algebraMap K K₁ x : K₁) : SeparableClosure k)
            rw [← hres_eq]
            exact hcoe.trans (h2.trans h1') }
      map_one' := AlgEquiv.ext fun x ↦ by
        change (incl.restrictNormalHom (AlgEquiv.restrictScalars k (1 : Gal(L/E)))) x = x
        have h1 : AlgEquiv.restrictScalars k (1 : Gal(L/E)) = 1 := rfl
        rw [h1, map_one]; rfl
      map_mul' := fun σ τ ↦ AlgEquiv.ext fun x ↦ by
        change (incl.restrictNormalHom ((σ * τ).restrictScalars k)) x =
          incl.restrictNormalHom (σ.restrictScalars k)
            (incl.restrictNormalHom (τ.restrictScalars k) x)
        have hmul : ((σ * τ).restrictScalars k : Gal(L/k)) =
            σ.restrictScalars k * τ.restrictScalars k := rfl
        rw [hmul, map_mul, AlgEquiv.mul_apply] }
  have hres_inj : Function.Injective res := (injective_iff_map_eq_one res).mpr fun σ hσ ↦ by
    have hres0 : res0 σ = 1 :=
      AlgEquiv.ext fun y ↦ Subtype.ext (congrArg Subtype.val (AlgEquiv.ext_iff.mp hσ y))
    let E₁ : IntermediateField k L := K₁.restrict (le_sup_left : K₁ ≤ L)
    let E₂ : IntermediateField k L := E.restrict (le_sup_right : E ≤ L)
    have hsup : E₁ ⊔ E₂ = ⊤ := by
      apply IntermediateField.lift_injective L
      rw [IntermediateField.lift_sup, IntermediateField.lift_restrict,
        IntermediateField.lift_restrict, IntermediateField.lift_top]
    have h1 : σ.restrictScalars k ∈ E₁.fixingSubgroup := by
      rintro ⟨⟨x, hxL⟩, hx⟩
      have hxK1 : x ∈ K₁ := (IntermediateField.mem_restrict (le_sup_left : K₁ ≤ L) ⟨x, hxL⟩).mp hx
      apply Subtype.ext
      have hcomm := congrArg (fun z : L ↦ (z : SeparableClosure k))
        (incl.restrictNormalHom_commutes (σ.restrictScalars k) ⟨x, hxK1⟩)
      have hfix : res0 σ ⟨x, hxK1⟩ = ⟨x, hxK1⟩ := DFunLike.congr_fun hres0 ⟨x, hxK1⟩
      change ((σ.restrictScalars k) ⟨x, hxL⟩ : SeparableClosure k) = x
      have heq : (incl ⟨x, hxK1⟩ : L) = ⟨x, hxL⟩ := rfl
      rw [← heq, ← hcomm, hfix]; rfl
    have h2 : σ.restrictScalars k ∈ E₂.fixingSubgroup := by
      rintro ⟨⟨x, hxL⟩, hx⟩
      have hxE : x ∈ E := (IntermediateField.mem_restrict (le_sup_right : E ≤ L) ⟨x, hxL⟩).mp hx
      change σ ⟨x, hxL⟩ = ⟨x, hxL⟩
      have heq : (⟨x, hxL⟩ : L) = algebraMap E L ⟨x, hxE⟩ :=
        Subtype.ext (IsScalarTower.algebraMap_apply E L (SeparableClosure k) ⟨x, hxE⟩)
      rw [heq, σ.commutes]
    have h1_gal : σ.restrictScalars k = 1 :=
      eq_one_of_fixingSubgroup_sup_eq_top hsup (σ.restrictScalars k) h1 h2
    exact AlgEquiv.ext fun y ↦ DFunLike.congr_fun h1_gal y
  exact { toIsMulCommutative := ⟨⟨fun σ τ ↦ hres_inj <| by
    rw [map_mul, map_mul]
    exact (TauCeti.algEquiv_commute_of_isAbelianGalois (res σ) (res τ)).eq⟩⟩ }

/-- Every subextension $K \le k^1$ is everywhere unramified and abelian Galois over $k$, so its
Hilbert class field $K^1$ lies inside the second Hilbert class field $k^2$. -/
theorem hilbertClassFieldInBase_le_secondHilbertClassField
    (k : Type) [Field k] [NumberField k]
    (K : IntermediateField k (SeparableClosure k)) [NumberField K]
    (hK : K ≤ hilbertClassField k) :
    hilbertClassFieldInBase k K ≤ hilbertClassFieldInBase k (hilbertClassField k) := by
  let k1 := hilbertClassField k
  let K1 := hilbertClassFieldInBase k K
  let _ : Algebra K K1 := (IntermediateField.inclusion (le_hilbertClassFieldInBase k K)).toAlgebra
  have _ : IsScalarTower K K1 (SeparableClosure k) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra K k1 := (IntermediateField.inclusion hK).toAlgebra
  have _ : IsScalarTower k K k1 := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsAbelianGalois k K := IsAbelianGalois.tower_bot k K k1
  have _ : IsUnramifiedAtInfinitePlaces k K := IsUnramifiedAtInfinitePlaces.bot k K k1
  have hKfin (w : HeightOneSpectrum (𝓞 K)) : Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal := by
    obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 k1)))
    have _ : Algebra.IsUnramifiedAt (𝓞 k) Q :=
      isUnramifiedAt_hilbertClassField k
        ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
    exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 k) w.asIdeal Q
  have _ : IsGalois k K1 := isGalois_hilbertClassFieldInBase k K
  have hK1fin : ∀ w : HeightOneSpectrum (𝓞 K1), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal :=
    isUnramifiedAt_hilbertClassFieldInBase k K hKfin
  have _ : IsUnramifiedAtInfinitePlaces k K1 :=
    isUnramifiedAtInfinitePlaces_hilbertClassFieldInBase k K
  let L := K1 ⊔ k1
  have _ : FiniteDimensional k L := IntermediateField.finiteDimensional_sup K1 k1
  have _ : NumberField L := .of_module_finite k L
  have _ : IsGalois k L := inferInstance
  let _ : Algebra k1 L := (IntermediateField.inclusion (le_sup_right : k1 ≤ L)).toAlgebra
  have _ : IsScalarTower k k1 L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k1 L (SeparableClosure k) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsGalois k1 L := IsGalois.tower_top_of_isGalois k k1 L
  have _ : IsUnramifiedAtInfinitePlaces k L := isUnramifiedAtInfinitePlaces_sup K1 k1
  have _ : IsUnramifiedAtInfinitePlaces k1 L := IsUnramifiedAtInfinitePlaces.top k k1 L
  have hLfin (w : HeightOneSpectrum (𝓞 L)) : Algebra.IsUnramifiedAt (𝓞 k1) w.asIdeal :=
    have _ : Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal :=
      isUnramifiedAt_sup K1 k1 hK1fin (isUnramifiedAt_hilbertClassField k) w
    Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 k) w.asIdeal
  have _ : IsAbelianGalois K K1 := isAbelianGalois_hilbertClassFieldInBase_over_K k K
  have _ : IsAbelianGalois k1 L :=
    isAbelianGalois_sup_right_of_isAbelianGalois (le_hilbertClassFieldInBase k K) hK
  intro y hy
  exact (mem_hilbertClassFieldInBase_iff k k1 y).mpr
    ((fieldRange_le_hilbertClassField_iff (k1.val.liftToSeparableClosure L.val fun _ ↦ rfl)).mpr
      ⟨hLfin, inferInstance⟩
      ⟨⟨y, (le_sup_left : K1 ≤ L) hy⟩,
        AlgHom.liftToSeparableClosure_apply k1.val L.val
          (fun _ ↦ rfl) ⟨y, (le_sup_left : K1 ≤ L) hy⟩⟩)

end SecondHilbert

end Papers.arxiv_2610_38640
