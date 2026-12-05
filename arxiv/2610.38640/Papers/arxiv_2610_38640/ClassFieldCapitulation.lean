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

public import Mathlib.NumberTheory.NumberField.Norm
public import Papers.arxiv_2610_38640.ClassFieldTransfer
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Units

import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RepresentationTheory.Homological.FiniteCyclic
import Mathlib.RingTheory.RamificationInertia.Ramification
import TauCeti.FieldTheory.Galois.Hilbert90
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.RepresentationTheory.Homological.TateCohomology.HerbrandQuotient
import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import TauCeti.RingTheory.ClassGroup.Extension
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.FractionalIdeal.Extended
import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# Iwasawa's Unit-Index Formula and Proposition 9 (Unit Norm Index = Schur Cokernel)

Formalization of Iwasawa's capitulation formula and the concluding number-field proposition of
Franz Lemmermeyer's *"Transfer kernels and the Schur multiplier"* (`arXiv:2610.38640v1`,
Section 5, Proposition 9 at lines 490–498):

* **Degree-$0$ Tate cohomology of units (`tateCohomology_units_zero_addEquiv_unitNormQuotient`)**:
  for any Galois extension of number fields $K/k$,
  $\widehat{H}^0(\Gal(K/k), \mathcal{O}_K^\times) \simeq+ E_k / N_{K/k} E_K$.
* **Degree-$-1$ Tate cohomology of units (`tateCohomology_units_negOne_addEquiv_ker_extendedHom`)**:
  for a cyclic extension $K/k$ unramified at all finite primes,
  $\widehat{H}^{-1}(\Gal(K/k), \mathcal{O}_K^\times) \simeq+ \kappa_{K/k}$.
* **Iwasawa's formula (`iwasawa_unit_norm_index`)**: when $K/k$ is cyclic and everywhere
  unramified (at all finite and infinite places),
  $|\kappa_{K/k}| = [K : k] \cdot (E_k : N_{K/k} E_K)$.
* **Proposition 9 (`proposition_3`, `proposition_3_field`)**: combining
  `natCard_ker_extendedHom_eq_natCard_ker_verHom`, Iwasawa's formula, and `theorem_thmp` gives
  $|\kappa_{K/k}| = |\ker \mathrm{Ver}| = [K : k] \cdot (E_k : N_{K/k} E_K)$ and
  $(E_k : N_{K/k} E_K) = |\mathrm{coker}(M(H) \to M(G))|$ for $G = \Gal(K^1/k)$ and
  $H = \Gal(K^1/K)$.

## Source correspondence (`transfer_final.tex`)

* Section 5, Proposition 9 (`lines 490–498`): `tateCohomology_units_zero_addEquiv_unitNormQuotient`,
  `tateCohomology_units_negOne_addEquiv_ker_extendedHom`, `iwasawa_unit_norm_index`,
  `proposition_3`, `proposition_3_field`.
-/

public noncomputable section

namespace Papers.arxiv_2610_38640

open FractionalIdeal IntermediateField IsDedekindDomain NumberField TauCeti
open scoped nonZeroDivisors Pointwise

/-! ## 1. Degree-Zero Tate Cohomology of Units -/

section TateCohomologyZero

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K]

private def unitsMapAlgebraMap : (𝓞 k)ˣ →* (𝓞 K)ˣ :=
  Units.map (algebraMap (𝓞 k) (𝓞 K)).toMonoidHom

omit [NumberField k] [NumberField K] [IsGalois k K] in
private lemma unitsMapAlgebraMap_injective :
    Function.Injective (unitsMapAlgebraMap (k := k) (K := K)) :=
  fun _ _ h ↦ Units.ext (FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 K) (congrArg Units.val h))

omit [NumberField k] [NumberField K] [IsGalois k K] in
private lemma coe_unitsMapAlgebraMap (v : (𝓞 k)ˣ) :
    ((unitsMapAlgebraMap (k := k) (K := K) v : (𝓞 K)ˣ) : K) =
      algebraMap k K ((v : 𝓞 k) : k) := by
  change ((algebraMap (𝓞 k) (𝓞 K) (v : 𝓞 k) : 𝓞 K) : K) = algebraMap k K ((v : 𝓞 k) : k)
  exact (IsScalarTower.algebraMap_apply (𝓞 k) k K (v : 𝓞 k)).symm.trans
    (IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 K) K (v : 𝓞 k))

private lemma mem_invariants_unitsRep_iff (x : Additive (𝓞 K)ˣ) :
    x ∈ (Rep.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ).ρ.invariants ↔
      ∃ v : (𝓞 k)ˣ, unitsMapAlgebraMap v = x.toMul := by
  constructor
  · intro hx
    have hfix (g : K ≃ₐ[k] K) : g • x.toMul = x.toMul :=
      Additive.ofMul.injective (hx g)
    have hfix_coe (g : K ≃ₐ[k] K) : g (x.toMul : K) = (x.toMul : K) := by
      rw [← NumberField.algebraMap_smul_eq_apply g (x.toMul : 𝓞 K)]
      exact congrArg (fun u : (𝓞 K)ˣ ↦ ((u : 𝓞 K) : K)) (hfix g)
    have hfix_inv (g : K ≃ₐ[k] K) :
        g ((x.toMul⁻¹ : (𝓞 K)ˣ) : K) = ((x.toMul⁻¹ : (𝓞 K)ˣ) : K) := by
      have h1 : g • x.toMul⁻¹ = x.toMul⁻¹ := by rw [smul_inv', hfix g]
      rw [← NumberField.algebraMap_smul_eq_apply g ((x.toMul⁻¹ : (𝓞 K)ˣ) : 𝓞 K)]
      exact congrArg (fun u : (𝓞 K)ˣ ↦ ((u : 𝓞 K) : K)) h1
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed _).mpr hfix_coe)
    obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed _).mpr hfix_inv)
    have ha_int : IsIntegral ℤ a :=
      isIntegral_algebraMap_iff.mp
        (ha.symm ▸ RingOfIntegers.isIntegral_coe (x.toMul : 𝓞 K))
    have hb_int : IsIntegral ℤ b :=
      isIntegral_algebraMap_iff.mp
        (hb.symm ▸ RingOfIntegers.isIntegral_coe ((x.toMul⁻¹ : (𝓞 K)ˣ) : 𝓞 K))
    have hab : a * b = 1 := (algebraMap k K).injective <| by
      rw [map_mul, ha, hb, map_one]
      exact congrArg (fun z : 𝓞 K ↦ (z : K)) (Units.mul_inv x.toMul)
    let a₀ : 𝓞 k := ⟨a, ha_int⟩
    let b₀ : 𝓞 k := ⟨b, hb_int⟩
    have hab₀ : a₀ * b₀ = 1 := RingOfIntegers.ext hab
    have hba₀ : b₀ * a₀ = 1 := mul_comm a₀ b₀ ▸ hab₀
    refine ⟨⟨a₀, b₀, hab₀, hba₀⟩, Units.ext (RingOfIntegers.ext ?_)⟩
    exact (coe_unitsMapAlgebraMap ⟨a₀, b₀, hab₀, hba₀⟩).trans ha
  · rintro ⟨v, hv⟩ g
    apply Additive.toMul.injective
    apply Units.ext
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap]
    change algebraMap (𝓞 K) K
        ((g • Additive.toMul (α := (𝓞 K)ˣ) x : (𝓞 K)ˣ) : 𝓞 K) =
      algebraMap (𝓞 K) K ((Additive.toMul (α := (𝓞 K)ˣ) x : (𝓞 K)ˣ) : 𝓞 K)
    rw [← hv]
    have h1 : algebraMap (𝓞 K) K ((g • unitsMapAlgebraMap v : (𝓞 K)ˣ) : 𝓞 K) =
        g (algebraMap (𝓞 K) K ((unitsMapAlgebraMap v : (𝓞 K)ˣ) : 𝓞 K)) :=
      NumberField.algebraMap_smul_eq_apply g _
    rw [h1, coe_unitsMapAlgebraMap, g.commutes]

private lemma unitsRep_norm_apply (u : (𝓞 K)ˣ) :
    Additive.toMul (α := (𝓞 K)ˣ)
        ((Rep.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ).ρ.norm (Additive.ofMul u)) =
      unitsMapAlgebraMap (Units.map (NumberField.RingOfIntegers.norm k : 𝓞 K →* 𝓞 k) u) := by
  apply Units.ext
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap]
  change algebraMap (𝓞 K) K
      ((Additive.toMul (α := (𝓞 K)ˣ)
        ((Representation.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ).norm
          (Additive.ofMul u)) : (𝓞 K)ˣ) : 𝓞 K) =
    algebraMap (𝓞 K) K
      ((unitsMapAlgebraMap (k := k) (K := K)
        (Units.map (NumberField.RingOfIntegers.norm k : 𝓞 K →* 𝓞 k) u) : (𝓞 K)ˣ) : 𝓞 K)
  rw [Representation.norm_ofMulDistribMulAction_eq, coe_unitsMapAlgebraMap]
  simp only [Units.coe_map, NumberField.RingOfIntegers.coe_norm]
  let ι : (𝓞 K)ˣ →* K := (algebraMap (𝓞 K) K).toMonoidHom.comp (Units.coeHom (𝓞 K))
  change ι (∏ g : K ≃ₐ[k] K, g • Additive.toMul (Additive.ofMul u)) = _
  rw [map_prod, Algebra.norm_eq_prod_automorphisms]
  refine Finset.prod_congr rfl fun g _ ↦ ?_
  exact (NumberField.algebraMap_smul_eq_apply g (u : 𝓞 K)).trans
    (congrArg g (RingOfIntegers.coe_eq_algebraMap (u : 𝓞 K)).symm)

private def additiveQuotAddEquiv {G : Type*} [CommGroup G] (N : Subgroup G) :
    Additive (G ⧸ N) ≃+ (Additive G ⧸ N.toAddSubgroup) :=
  let toQ : G →* Multiplicative (Additive G ⧸ N.toAddSubgroup) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (QuotientAddGroup.mk' N.toAddSubgroup
        (Additive.ofMul g))
      map_one' := rfl
      map_mul' := fun x y ↦ congrArg Multiplicative.ofAdd (map_add _ _ _) }
  let fwd : G ⧸ N →* Multiplicative (Additive G ⧸ N.toAddSubgroup) :=
    QuotientGroup.lift N toQ fun g hg ↦ by
      simp only [MonoidHom.mem_ker, toQ, MonoidHom.coe_mk]
      exact congrArg Multiplicative.ofAdd ((QuotientAddGroup.eq_zero_iff _).mpr hg)
  let bwd : (Additive G ⧸ N.toAddSubgroup) →+ Additive (G ⧸ N) :=
    QuotientAddGroup.lift N.toAddSubgroup (QuotientGroup.mk' N).toAdditive fun x hx ↦ by
      rw [AddMonoidHom.mem_ker]
      exact Additive.toMul.injective ((QuotientGroup.eq_one_iff _).mpr hx)
  { toFun := fun q ↦ Multiplicative.toAdd (fwd q.toMul)
    invFun := bwd
    left_inv := fun q ↦ by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective q.toMul
      apply Additive.toMul.injective
      have hq : q = Additive.ofMul (QuotientGroup.mk g) := Additive.toMul.injective hg.symm
      rw [hq]
      change Additive.toMul (bwd (Multiplicative.toAdd (fwd (QuotientGroup.mk g)))) =
        QuotientGroup.mk g
      rw [QuotientGroup.lift_mk]
      change Additive.toMul (bwd (QuotientAddGroup.mk (Additive.ofMul g))) = _
      rw [QuotientAddGroup.lift_mk]
      rfl
    right_inv := fun x ↦ by
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
      change Multiplicative.toAdd (fwd (Additive.toMul (bwd (QuotientAddGroup.mk a)))) = _
      rw [QuotientAddGroup.lift_mk]
      change Multiplicative.toAdd (fwd (QuotientGroup.mk a.toMul)) = _
      rw [QuotientGroup.lift_mk]
      rfl
    map_add' := fun x y ↦ congrArg Multiplicative.toAdd (map_mul fwd x.toMul y.toMul) }

/-- **Degree-zero Tate cohomology of the global units**: for any Galois extension $K/k$ of
number fields,
$$\widehat{H}^0(\Gal(K/k), \mathcal{O}_K^\times) \simeq+ \mathrm{Additive}(E_k / N_{K/k} E_K).$$ -/
theorem tateCohomology_units_zero_addEquiv_unitNormQuotient :
    Nonempty (tateCohomology (Rep.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ) 0 ≃+
      Additive ((𝓞 k)ˣ ⧸
        (Units.map (NumberField.RingOfIntegers.norm k : 𝓞 K →* 𝓞 k)).range)) := by
  let M := Rep.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ
  let eInv : Additive (𝓞 k)ˣ ≃+ M.ρ.invariants :=
    { toFun := fun v ↦ ⟨Additive.ofMul (unitsMapAlgebraMap v.toMul),
        (mem_invariants_unitsRep_iff _).mpr ⟨v.toMul, rfl⟩⟩
      invFun := fun y ↦ Additive.ofMul (Classical.choose ((mem_invariants_unitsRep_iff y.1).mp y.2))
      left_inv := fun v ↦ Additive.toMul.injective <| unitsMapAlgebraMap_injective <|
        Classical.choose_spec ((mem_invariants_unitsRep_iff _).mp
          ((mem_invariants_unitsRep_iff _).mpr ⟨v.toMul, rfl⟩))
      right_inv := fun y ↦ Subtype.ext <| Additive.toMul.injective <|
        Classical.choose_spec ((mem_invariants_unitsRep_iff y.1).mp y.2)
      map_add' := fun u v ↦ Subtype.ext <| Additive.toMul.injective <|
        map_mul unitsMapAlgebraMap _ _ }
  let S₁ : Submodule ℤ M.ρ.invariants := (LinearMap.range M.ρ.norm).submoduleOf M.ρ.invariants
  let φ : Additive (𝓞 k)ˣ →+ (M.ρ.invariants ⧸ S₁) :=
    (Submodule.mkQ S₁).toAddMonoidHom.comp eInv.toAddMonoidHom
  have hsurj : Function.Surjective φ := (Submodule.mkQ_surjective S₁).comp eInv.surjective
  have hker : φ.ker =
      (Units.map (NumberField.RingOfIntegers.norm k : 𝓞 K →* 𝓞 k)).range.toAddSubgroup := by
    ext v
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change (eInv v : M) ∈ LinearMap.range M.ρ.norm ↔
      v.toMul ∈ (Units.map (NumberField.RingOfIntegers.norm k : 𝓞 K →* 𝓞 k)).range
    rw [LinearMap.mem_range, MonoidHom.mem_range]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨Additive.toMul (α := (𝓞 K)ˣ) x,
        unitsMapAlgebraMap_injective (k := k) (K := K) ?_⟩
      change unitsMapAlgebraMap _ = Additive.toMul (α := (𝓞 K)ˣ) (eInv v).1
      rw [← unitsRep_norm_apply]
      exact congrArg (Additive.toMul (α := (𝓞 K)ˣ)) hx
    · rintro ⟨u, hu⟩
      refine ⟨Additive.ofMul u, Additive.toMul.injective (α := (𝓞 K)ˣ) ?_⟩
      change Additive.toMul (α := (𝓞 K)ˣ) (M.ρ.norm (Additive.ofMul u)) = _
      rw [unitsRep_norm_apply]
      exact congrArg unitsMapAlgebraMap hu
  have eQ :=
    ((TateCohomology.H0IsoNormQuotient M).toLinearEquiv.toAddEquiv.trans
      ((QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).symm.trans
        (QuotientAddGroup.quotientAddEquivOfEq hker))).trans
      (additiveQuotAddEquiv
        (Units.map (NumberField.RingOfIntegers.norm k : 𝓞 K →* 𝓞 k)).range).symm
  exact ⟨eQ⟩

private lemma natCard_tateCohomology_units_zero :
    Nat.card (tateCohomology (Rep.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ) 0) =
      (Units.map (NumberField.RingOfIntegers.norm k : 𝓞 K →* 𝓞 k)).range.index := by
  obtain ⟨e⟩ := tateCohomology_units_zero_addEquiv_unitNormQuotient (k := k) (K := K)
  rw [Nat.card_congr e.toEquiv, Nat.card_congr Additive.toMul, Subgroup.index_eq_card]

end TateCohomologyZero

/-! ## 2. Degree-Minus-One Tate Cohomology of Units and Capitulation Kernel -/

section TateCohomologyNegOne

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K]

private def smulPrime (σ : K ≃ₐ[k] K) (w : HeightOneSpectrum (𝓞 K)) :
    HeightOneSpectrum (𝓞 K) where
  asIdeal := σ • w.asIdeal
  isPrime := by
    let e := MulSemiringAction.toRingEquiv (K ≃ₐ[k] K) (𝓞 K) σ
    have := w.isPrime
    rw [Ideal.pointwise_smul_def]
    exact Ideal.map_isPrime_of_equiv e
  ne_bot := by
    let e := MulSemiringAction.toRingEquiv (K ≃ₐ[k] K) (𝓞 K) σ
    rw [Ideal.pointwise_smul_def]
    exact (Ideal.map_eq_bot_iff_of_injective e.injective).not.mpr w.ne_bot

omit [NumberField k] [NumberField K] [IsGalois k K] in
private lemma smulPrime_one (w : HeightOneSpectrum (𝓞 K)) :
    smulPrime (1 : K ≃ₐ[k] K) w = w :=
  HeightOneSpectrum.asIdeal_injective (one_smul _ _)

omit [NumberField k] [NumberField K] [IsGalois k K] in
private lemma smulPrime_mul (σ τ : K ≃ₐ[k] K) (w : HeightOneSpectrum (𝓞 K)) :
    smulPrime (σ * τ) w = smulPrime σ (smulPrime τ w) :=
  HeightOneSpectrum.asIdeal_injective (mul_smul σ τ w.asIdeal)

omit [NumberField k] [NumberField K] [IsGalois k K] in
private lemma smulPrime_under (σ : K ≃ₐ[k] K) (w : HeightOneSpectrum (𝓞 K)) :
    (smulPrime σ w).under (𝓞 k) = w.under (𝓞 k) := by
  have hfix (τ : K ≃ₐ[k] K) (r : 𝓞 k) :
      τ • algebraMap (𝓞 k) (𝓞 K) r = algebraMap (𝓞 k) (𝓞 K) r := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_smul_eq_apply,
      ← IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 K) K,
      IsScalarTower.algebraMap_apply (𝓞 k) k K, τ.commutes]
    rfl
  apply HeightOneSpectrum.asIdeal_injective
  ext r
  simp only [HeightOneSpectrum.under_asIdeal, Ideal.mem_comap, smulPrime]
  constructor
  · intro hr
    have hr' := Ideal.smul_mem_pointwise_smul σ⁻¹ (algebraMap (𝓞 k) (𝓞 K) r) (σ • w.asIdeal) hr
    rwa [inv_smul_smul, hfix] at hr'
  · intro hr
    have hr' := Ideal.smul_mem_pointwise_smul σ (algebraMap (𝓞 k) (𝓞 K) r) w.asIdeal hr
    rwa [hfix] at hr'

omit [NumberField k] [IsGalois k K] in
private lemma valuation_smulPrime (σ : K ≃ₐ[k] K) (w : HeightOneSpectrum (𝓞 K)) (x : K) :
    (smulPrime σ w).valuation K (σ x) = w.valuation K x :=
  HeightOneSpectrum.valuation_apply_eq_of_asIdeal_eq_smul σ rfl x

private lemma valuation_ringOfIntegers_unit (w : HeightOneSpectrum (𝓞 K)) (u : (𝓞 K)ˣ) :
    w.valuation K ((u : 𝓞 K) : K) = 1 := by
  have h1 : w.valuation K (algebraMap (𝓞 K) K (u : 𝓞 K)) ≤ 1 := w.valuation_le_one _
  have h2 : w.valuation K (algebraMap (𝓞 K) K ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) ≤ 1 := w.valuation_le_one _
  have hmul : w.valuation K (algebraMap (𝓞 K) K (u : 𝓞 K)) *
      w.valuation K (algebraMap (𝓞 K) K ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) = 1 := by
    rw [← Valuation.map_mul, ← map_mul, Units.mul_inv, map_one, Valuation.map_one]
  refine le_antisymm h1 ?_
  calc
    (1 : WithZero (Multiplicative ℤ)) =
        w.valuation K (algebraMap (𝓞 K) K (u : 𝓞 K)) *
          w.valuation K (algebraMap (𝓞 K) K ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) := hmul.symm
    _ ≤ w.valuation K (algebraMap (𝓞 K) K (u : 𝓞 K)) * 1 := mul_le_mul_right h2 _
    _ = w.valuation K (algebraMap (𝓞 K) K (u : 𝓞 K)) := mul_one _

private lemma count_eq_of_under_eq_of_smul_div_eq
    {g : K ≃ₐ[k] K} (hg : ∀ σ, σ ∈ Subgroup.zpowers g) {u : (𝓞 K)ˣ} {α : Kˣ}
    (hrel : g • α / α = Units.map (algebraMap (𝓞 K) K).toMonoidHom u)
    {w₁ w₂ : HeightOneSpectrum (𝓞 K)} (hw : w₁.under (𝓞 k) = w₂.under (𝓞 k)) :
    count K w₁ (toPrincipalIdeal (𝓞 K) K α : FractionalIdeal (𝓞 K)⁰ K) =
      count K w₂ (toPrincipalIdeal (𝓞 K) K α : FractionalIdeal (𝓞 K)⁰ K) := by
  have hval_g (w : HeightOneSpectrum (𝓞 K)) :
      (smulPrime g w).valuation K (α : K) = w.valuation K (α : K) := by
    have hmul : g (α : K) = ((u : 𝓞 K) : K) * (α : K) := by
      have h' := congrArg (fun z : Kˣ ↦ (z : K)) hrel
      simp only [Units.val_div_eq_div_val, AlgEquiv.smul_units_def, Units.coe_map,
        RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        ← RingOfIntegers.coe_eq_algebraMap] at h'
      exact (div_eq_iff α.ne_zero).mp h'
    calc
      (smulPrime g w).valuation K (α : K)
        = (smulPrime g w).valuation K ((u : 𝓞 K) : K) *
            (smulPrime g w).valuation K (α : K) := by
          rw [valuation_ringOfIntegers_unit, one_mul]
      _ = (smulPrime g w).valuation K (g (α : K)) := by rw [← Valuation.map_mul, hmul]
      _ = w.valuation K (α : K) := valuation_smulPrime g w (α : K)
  have hval_zpow (n : ℤ) (w : HeightOneSpectrum (𝓞 K)) :
      (smulPrime (g ^ n) w).valuation K (α : K) = w.valuation K (α : K) := by
    induction n using Int.induction_on generalizing w with
    | zero => rw [zpow_zero, smulPrime_one]
    | succ m ih =>
      rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, smulPrime_mul, hval_g, ih]
    | pred m ih =>
      have hstep (w₀ : HeightOneSpectrum (𝓞 K)) :
          (smulPrime (g⁻¹) w₀).valuation K (α : K) = w₀.valuation K (α : K) := by
        have h' := hval_g (smulPrime (g⁻¹) w₀)
        rw [← smulPrime_mul, mul_inv_cancel, smulPrime_one] at h'
        exact h'.symm
      rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one, smulPrime_mul,
        hstep, ih]
  have _ : w₁.asIdeal.LiesOver (w₁.under (𝓞 k)).asIdeal :=
    HeightOneSpectrum.liesOver_under (𝓞 k) (𝓞 K) w₁
  have _ : w₂.asIdeal.LiesOver (w₁.under (𝓞 k)).asIdeal := by
    rw [hw]
    exact HeightOneSpectrum.liesOver_under (𝓞 k) (𝓞 K) w₂
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (w₁.under (𝓞 k)).asIdeal w₁.asIdeal w₂.asIdeal (K ≃ₐ[k] K)
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg σ)
  have hw2 : w₂ = smulPrime (g ^ n) w₁ := HeightOneSpectrum.asIdeal_injective hσ.symm
  rw [count_toPrincipalIdeal_eq_neg_log_valuation, count_toPrincipalIdeal_eq_neg_log_valuation,
    hw2, hval_zpow]

omit [IsGalois k K] in
private lemma ramificationIdx'_under_eq_one
    (hfin : ∀ w : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    (w : HeightOneSpectrum (𝓞 K)) :
    (w.under (𝓞 k)).asIdeal.ramificationIdx' w.asIdeal = 1 := by
  have _ : w.asIdeal.LiesOver (w.under (𝓞 k)).asIdeal :=
    HeightOneSpectrum.liesOver_under (𝓞 k) (𝓞 K) w
  have _ : Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal := hfin w
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.under (𝓞 k)).ne_bot]
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (R := 𝓞 k)

omit [IsGalois k K] in
private lemma exists_descent_ideal
    (hfin : ∀ w : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    (α : Kˣ)
    (hinv : ∀ w₁ w₂ : HeightOneSpectrum (𝓞 K), w₁.under (𝓞 k) = w₂.under (𝓞 k) →
      count K w₁ (toPrincipalIdeal (𝓞 K) K α : FractionalIdeal (𝓞 K)⁰ K) =
        count K w₂ (toPrincipalIdeal (𝓞 K) K α : FractionalIdeal (𝓞 K)⁰ K)) :
    ∃ J : (FractionalIdeal (𝓞 k)⁰ k)ˣ,
      Units.map (FractionalIdeal.extendedHom K (𝓞 K)).toMonoidHom J =
        toPrincipalIdeal (𝓞 K) K α := by
  let chooseW : HeightOneSpectrum (𝓞 k) → HeightOneSpectrum (𝓞 K) :=
    fun v ↦ Classical.choose (HeightOneSpectrum.under_surjective (𝓞 k) (𝓞 K) v)
  have hchooseW (v : HeightOneSpectrum (𝓞 k)) : (chooseW v).under (𝓞 k) = v :=
    Classical.choose_spec (HeightOneSpectrum.under_surjective (𝓞 k) (𝓞 K) v)
  let m : HeightOneSpectrum (𝓞 k) → ℤ :=
    fun v ↦ count K (chooseW v) (toPrincipalIdeal (𝓞 K) K α : FractionalIdeal (𝓞 K)⁰ K)
  have hm_eq (w : HeightOneSpectrum (𝓞 K)) :
      m (w.under (𝓞 k)) = count K w (toPrincipalIdeal (𝓞 K) K α : FractionalIdeal (𝓞 K)⁰ K) :=
    hinv (chooseW (w.under (𝓞 k))) w ((hchooseW (w.under (𝓞 k))).trans rfl)
  have hsupp : {v : HeightOneSpectrum (𝓞 k) | m v ≠ 0}.Finite := by
    have hfinK : {w : HeightOneSpectrum (𝓞 K) |
        count K w (toPrincipalIdeal (𝓞 K) K α : FractionalIdeal (𝓞 K)⁰ K) ≠ 0}.Finite :=
      Filter.eventually_cofinite.mp (finite_factors _)
    refine (hfinK.image (HeightOneSpectrum.under (𝓞 k))).subset fun v hv ↦ ?_
    exact ⟨chooseW v, hv, hchooseW v⟩
  have hcof : ∀ᶠ v : HeightOneSpectrum (𝓞 k) in Filter.cofinite, m v = 0 :=
    Filter.eventually_cofinite.mpr hsupp
  let J : (FractionalIdeal (𝓞 k)⁰ k)ˣ :=
    ∏ᶠ v : HeightOneSpectrum (𝓞 k), v.unitOfPrime k ^ m v
  have hJ_fin : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 k) ↦
      v.unitOfPrime k ^ m v).Finite := by
    refine hsupp.subset fun v hv h0 ↦ hv ?_
    simp [h0]
  have hJ_count (v : HeightOneSpectrum (𝓞 k)) :
      count k v (J : FractionalIdeal (𝓞 k)⁰ k) = m v := by
    have hval : (J : FractionalIdeal (𝓞 k)⁰ k) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 k), (v.asIdeal : FractionalIdeal (𝓞 k)⁰ k) ^ m v := by
      change (Units.coeHom (FractionalIdeal (𝓞 k)⁰ k)) J = _
      rw [MonoidHom.map_finprod (Units.coeHom (FractionalIdeal (𝓞 k)⁰ k)) hJ_fin]
      refine finprod_congr fun u ↦ ?_
      simp [HeightOneSpectrum.coe_unitOfPrime]
    rw [hval]
    exact count_finprod k v m hcof
  refine ⟨J, units_ext_count fun w ↦ ?_⟩
  rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    FractionalIdeal.extendedHom'_apply]
  rw [FractionalIdeal.count_extended, ramificationIdx'_under_eq_one hfin w, Nat.cast_one,
    one_mul, hJ_count, hm_eq]

private def IsKapClass (g : K ≃ₐ[k] K)
    (x : LinearMap.ker (Rep.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ).ρ.norm)
    (c : ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker) : Prop :=
  ∃ (α : Kˣ) (J : (FractionalIdeal (𝓞 k)⁰ k)ˣ),
    g • α / α = Units.map (algebraMap (𝓞 K) K).toMonoidHom (Additive.toMul (α := (𝓞 K)ˣ) x.1) ∧
      Units.map (FractionalIdeal.extendedHom K (𝓞 K)).toMonoidHom J =
        toPrincipalIdeal (𝓞 K) K α ∧ c.1 = ClassGroup.mk k J

private lemma exists_isKapClass {g : K ≃ₐ[k] K} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)
    (hfin : ∀ w : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    (x : LinearMap.ker (Rep.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ).ρ.norm) :
    ∃ c, IsKapClass g x c := by
  let u : (𝓞 K)ˣ := Additive.toMul (α := (𝓞 K)ˣ) x.1
  have hnorm_u : Units.map (NumberField.RingOfIntegers.norm k : 𝓞 K →* 𝓞 k) u = 1 := by
    apply unitsMapAlgebraMap_injective (k := k) (K := K)
    rw [map_one, ← unitsRep_norm_apply]
    change Additive.toMul (α := (𝓞 K)ˣ)
      ((Rep.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ).ρ.norm x.1) = 1
    rw [LinearMap.mem_ker.mp x.2]
    rfl
  have hnorm_K : Algebra.norm k ((u : 𝓞 K) : K) = 1 := by
    have h1 := congrArg (fun v : (𝓞 k)ˣ ↦ ((v : 𝓞 k) : k)) hnorm_u
    simpa [Units.coe_map, NumberField.RingOfIntegers.coe_norm] using h1
  let uK : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u
  obtain ⟨α, hα⟩ := (TauCeti.exists_smul_div_eq_iff_norm_eq_one hg (x := uK)).mpr hnorm_K
  obtain ⟨J, hJ⟩ := exists_descent_ideal hfin α
    fun _ _ hw ↦ count_eq_of_under_eq_of_smul_div_eq hg hα hw
  have hker : ClassGroup.mk k J ∈ (ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker := by
    rw [MonoidHom.mem_ker, ClassGroup.extendedHom_mk_of_isFractionRing (L := K), hJ]
    exact ClassGroup.mk_eq_one_iff.mpr ⟨⟨(α : K), by simp [coe_toPrincipalIdeal]⟩⟩
  exact ⟨⟨ClassGroup.mk k J, hker⟩, α, J, hα, hJ, rfl⟩

private lemma unique_isKapClass {g : K ≃ₐ[k] K} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)
    {x : LinearMap.ker (Rep.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ).ρ.norm}
    {c₁ c₂ : ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker}
    (h₁ : IsKapClass g x c₁) (h₂ : IsKapClass g x c₂) : c₁ = c₂ := by
  rcases h₁ with ⟨α₁, J₁, hα₁, hJ₁, hc₁⟩
  rcases h₂ with ⟨α₂, J₂, hα₂, hJ₂, hc₂⟩
  have hfix_g : g ((α₁ / α₂ : Kˣ) : K) = ((α₁ / α₂ : Kˣ) : K) := by
    have h1 : g • α₁ / α₁ = g • α₂ / α₂ := hα₁.trans hα₂.symm
    have h2 : g • (α₁ / α₂) = α₁ / α₂ := by
      rw [smul_div', div_eq_iff_eq_mul]
      calc
        g • α₁ = (g • α₁ / α₁) * α₁ := (div_mul_cancel _ _).symm
        _ = (g • α₂ / α₂) * α₁ := by rw [h1]
        _ = (α₁ / α₂) * (g • α₂) := by
          rw [div_mul_eq_mul_div, mul_comm (g • α₂), ← div_mul_eq_mul_div]
    simpa [AlgEquiv.smul_units_def] using congrArg (fun z : Kˣ ↦ (z : K)) h2
  have hfix_all (σ : K ≃ₐ[k] K) : σ ((α₁ / α₂ : Kˣ) : K) = ((α₁ / α₂ : Kˣ) : K) := by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg σ)
    induction n using Int.induction_on with
    | zero => simp
    | succ m ih => rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, AlgEquiv.mul_apply, ih, hfix_g]
    | pred m ih =>
      have hinv : g⁻¹ ((α₁ / α₂ : Kˣ) : K) = ((α₁ / α₂ : Kˣ) : K) := by
        nth_rw 1 [← hfix_g]; exact g.symm_apply_apply ((α₁ / α₂ : Kˣ) : K)
      rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one, AlgEquiv.mul_apply,
        ih, hinv]
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed _).mpr hfix_all)
  have ha0 : a ≠ 0 := fun ha0 ↦ (α₁ / α₂).ne_zero (by rw [← ha, ha0, map_zero])
  let aU : kˣ := Units.mk0 a ha0
  have hext_prin :
      Units.map (FractionalIdeal.extendedHom K (𝓞 K)).toMonoidHom
        (toPrincipalIdeal (𝓞 k) k aU) =
        toPrincipalIdeal (𝓞 K) K (α₁ / α₂) := by
    apply Units.ext
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      coe_toPrincipalIdeal, FractionalIdeal.extendedHom_spanSingleton]
    congr 1
    have hmap : IsFractionRing.map (FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 K)) (aU : k) =
        algebraMap k K (aU : k) := by
      have hu : IsLocalization.map K (algebraMap (𝓞 k) (𝓞 K))
          (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
            (FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 K))) = algebraMap k K :=
        IsLocalization.map_unique _ (algebraMap k K) fun r ↦ by
          rw [← IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 K) K,
            ← IsScalarTower.algebraMap_apply (𝓞 k) k K]
      exact congrArg (fun f : k →+* K ↦ f (aU : k)) hu
    exact hmap.trans ha
  have hext_J :
      FractionalIdeal.extendedHom K (𝓞 K) ((J₁ * J₂⁻¹ : (FractionalIdeal (𝓞 k)⁰ k)ˣ) :
        FractionalIdeal (𝓞 k)⁰ k) =
        FractionalIdeal.extendedHom K (𝓞 K) ((toPrincipalIdeal (𝓞 k) k aU :
          (FractionalIdeal (𝓞 k)⁰ k)ˣ) : FractionalIdeal (𝓞 k)⁰ k) := by
    have hext1 := congrArg Units.val hJ₁
    have hext2 := congrArg Units.val hJ₂
    have hextP := congrArg Units.val hext_prin
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, coe_toPrincipalIdeal] at hext1 hext2 hextP ⊢
    rw [map_mul, map_inv₀, hext1, hext2, hextP, spanSingleton_inv,
      ← map_mul (spanSingleton (𝓞 K)⁰), Units.val_div_eq_div_val, div_eq_mul_inv]
  have hJeq : J₁ * J₂⁻¹ = toPrincipalIdeal (𝓞 k) k aU :=
    Units.ext (FractionalIdeal.extendedHom_injective (A := 𝓞 k) (K := k) (L := K) (B := 𝓞 K)
      hext_J)
  apply Subtype.ext
  rw [hc₁, hc₂, ← mul_inv_eq_one, ← map_inv, ← map_mul, hJeq]
  exact ClassGroup.mk_eq_one_iff.mpr ⟨⟨(aU : k), by simp [coe_toPrincipalIdeal]⟩⟩

omit [IsGalois k K] in
private lemma isKapClass_zero (g : K ≃ₐ[k] K) :
    IsKapClass g 0 (1 : ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker) :=
  ⟨1, 1, by
    have h0 : Additive.toMul (α := (𝓞 K)ˣ)
        (0 : ↑(Rep.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ)) = 1 := rfl
    simp [h0], by simp, (map_one (ClassGroup.mk k)).symm⟩

omit [IsGalois k K] in
private lemma isKapClass_add {g : K ≃ₐ[k] K}
    {x₁ x₂ : LinearMap.ker (Rep.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ).ρ.norm}
    {c₁ c₂ : ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker}
    (h₁ : IsKapClass g x₁ c₁) (h₂ : IsKapClass g x₂ c₂) :
    IsKapClass g (x₁ + x₂) (c₁ * c₂) := by
  rcases h₁ with ⟨α₁, J₁, hα₁, hJ₁, hc₁⟩
  rcases h₂ with ⟨α₂, J₂, hα₂, hJ₂, hc₂⟩
  refine ⟨α₁ * α₂, J₁ * J₂, ?_, ?_, ?_⟩
  · calc
      g • (α₁ * α₂) / (α₁ * α₂) = (g • α₁ / α₁) * (g • α₂ / α₂) := by
        rw [smul_mul', mul_div_mul_comm]
      _ = Units.map (algebraMap (𝓞 K) K).toMonoidHom (Additive.toMul (α := (𝓞 K)ˣ) x₁.1) *
            Units.map (algebraMap (𝓞 K) K).toMonoidHom (Additive.toMul (α := (𝓞 K)ˣ) x₂.1) := by
          rw [hα₁, hα₂]
      _ = Units.map (algebraMap (𝓞 K) K).toMonoidHom
            (Additive.toMul (α := (𝓞 K)ˣ) (x₁ + x₂).1) := by
          rw [← map_mul]; rfl
  · rw [map_mul, map_mul, hJ₁, hJ₂]
  · rw [Subgroup.coe_mul, hc₁, hc₂, map_mul]

/-- **Degree-minus-one Tate cohomology of the global units**: for a cyclic extension $K/k$ of
number fields unramified at all finite primes,
$$\widehat{H}^{-1}(\Gal(K/k), \mathcal{O}_K^\times) \simeq+ \mathrm{Additive}(\kappa_{K/k}).$$ -/
theorem tateCohomology_units_negOne_addEquiv_ker_extendedHom
    [IsCyclic (K ≃ₐ[k] K)]
    (hfin : ∀ w : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal) :
    Nonempty (tateCohomology (Rep.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ) (-1) ≃+
      Additive ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker) := by
  let M := Rep.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K ≃ₐ[k] K)
  have hg' : ∀ σ : K ≃ₐ[k] K, σ ∈ Subgroup.zpowers g := fun σ ↦ Subgroup.mem_zpowers_iff.mpr (hg σ)
  let raw : LinearMap.ker M.ρ.norm → ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker :=
    fun x ↦ Classical.choose (exists_isKapClass hg' hfin x)
  have hraw (x) : IsKapClass g x (raw x) := Classical.choose_spec (exists_isKapClass hg' hfin x)
  let ψ : LinearMap.ker M.ρ.norm →+ Additive ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker :=
    { toFun := fun x ↦ Additive.ofMul (raw x)
      map_zero' := congrArg Additive.ofMul (unique_isKapClass hg' (hraw 0) (isKapClass_zero g))
      map_add' := fun x y ↦ congrArg Additive.ofMul
        (unique_isKapClass hg' (hraw (x + y)) (isKapClass_add (hraw x) (hraw y))) }
  have hker : ψ.ker =
      ((Representation.Coinvariants.ker M.ρ).submoduleOf
        (LinearMap.ker M.ρ.norm)).toAddSubgroup := by
    ext x
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup]
    change ψ x = 0 ↔ (x : M) ∈ Representation.Coinvariants.ker M.ρ
    rw [Representation.FiniteCyclicGroup.coinvariantsKer_eq_range M.ρ g hg', LinearMap.mem_range]
    constructor
    · intro hx
      have hx1 : raw x = 1 := Additive.ofMul.injective hx
      obtain ⟨α, J, hα, hJ, hc⟩ := hraw x
      have hprinc : ClassGroup.mk k J = 1 := hc.symm.trans (congrArg Subtype.val hx1)
      obtain ⟨a, rfl⟩ : ∃ a : kˣ, J = toPrincipalIdeal (𝓞 k) k a := by
        rw [ClassGroup.mk_eq_one_iff] at hprinc
        obtain ⟨x₀, hx₀⟩ := hprinc
        have hJ_eq : (J : FractionalIdeal (𝓞 k)⁰ k) = spanSingleton (𝓞 k)⁰ x₀ :=
          FractionalIdeal.coeToSubmodule_inj.mp (by simpa using hx₀)
        have hx₀_ne : x₀ ≠ 0 :=
          fun h0 ↦ J.ne_zero (by rw [hJ_eq, h0, map_zero])
        exact ⟨Units.mk0 x₀ hx₀_ne, Units.ext (by simpa [coe_toPrincipalIdeal] using hJ_eq)⟩
      have hext_a : toPrincipalIdeal (𝓞 K) K (Units.map (algebraMap k K).toMonoidHom a) =
          toPrincipalIdeal (𝓞 K) K α := by
        rw [← hJ]
        apply Units.ext
        simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
          coe_toPrincipalIdeal, FractionalIdeal.extendedHom_spanSingleton]
        congr 1
        have hu : IsLocalization.map K (algebraMap (𝓞 k) (𝓞 K))
            (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
              (FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 K))) = algebraMap k K :=
          IsLocalization.map_unique _ (algebraMap k K) fun r ↦ by
            rw [← IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 K) K,
              ← IsScalarTower.algebraMap_apply (𝓞 k) k K]
        exact congrArg (fun f : k →+* K ↦ f (a : k)) hu.symm
      have hdiv_1 : toPrincipalIdeal (𝓞 K) K
          (α / Units.map (algebraMap k K).toMonoidHom a) = 1 := by
        rw [map_div, hext_a, div_self']
      obtain ⟨v, hv⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff _).mp hdiv_1
      have hgv : Units.map (algebraMap (𝓞 K) K).toMonoidHom (g • v / v) = g • α / α := by
        have h1 : Units.map (algebraMap (𝓞 K) K).toMonoidHom (g • v) =
            g • (α / Units.map (algebraMap k K).toMonoidHom a) := by
          rw [← hv]
          apply Units.ext
          change algebraMap (𝓞 K) K (g • v : 𝓞 K) = g (algebraMap (𝓞 K) K (v : 𝓞 K))
          exact NumberField.algebraMap_smul_eq_apply g (v : 𝓞 K)
        have ha_fix : g • Units.map (algebraMap k K).toMonoidHom a =
            Units.map (algebraMap k K).toMonoidHom a := by
          apply Units.ext
          exact g.commutes (a : k)
        calc
          Units.map (algebraMap (𝓞 K) K).toMonoidHom (g • v / v)
            = Units.map (algebraMap (𝓞 K) K).toMonoidHom (g • v) /
                Units.map (algebraMap (𝓞 K) K).toMonoidHom v := by rw [map_div]
          _ = g • (α / Units.map (algebraMap k K).toMonoidHom a) /
                (α / Units.map (algebraMap k K).toMonoidHom a) := by
              rw [h1]
              exact congrArg (g • (α / Units.map (algebraMap k K).toMonoidHom a) / ·) hv
          _ = (g • α / Units.map (algebraMap k K).toMonoidHom a) /
                (α / Units.map (algebraMap k K).toMonoidHom a) := by rw [smul_div', ha_fix]
          _ = g • α / α := by rw [div_div_div_cancel_right]
      have hgoal : Units.map (algebraMap (𝓞 K) K).toMonoidHom (g • v / v) =
          Units.map (algebraMap (𝓞 K) K).toMonoidHom (Additive.toMul (α := (𝓞 K)ˣ) x.1) :=
        hgv.trans hα
      have hunit : (g • v / v : (𝓞 K)ˣ) = Additive.toMul (α := (𝓞 K)ˣ) x.1 :=
        Units.ext (FaithfulSMul.algebraMap_injective (𝓞 K) K
          (congrArg (fun z : Kˣ ↦ (z : K)) hgoal))
      refine ⟨Additive.ofMul v, Additive.toMul.injective (α := (𝓞 K)ˣ) ?_⟩
      change (g • v * v⁻¹ : (𝓞 K)ˣ) = Additive.toMul (α := (𝓞 K)ˣ) x.1
      rw [← div_eq_mul_inv]
      exact hunit
    · rintro ⟨y, hy⟩
      let v : (𝓞 K)ˣ := Additive.toMul (α := (𝓞 K)ˣ) y
      let α : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom v
      have hα : g • α / α = Units.map (algebraMap (𝓞 K) K).toMonoidHom
          (Additive.toMul (α := (𝓞 K)ˣ) x.1) := by
        have hv : (g • v / v : (𝓞 K)ˣ) = Additive.toMul (α := (𝓞 K)ˣ) x.1 :=
          Additive.ofMul.injective <| by
            change M.ρ g y - y = x.1
            exact hy
        rw [← hv, map_div]
        have hg_map : g • α = Units.map (algebraMap (𝓞 K) K).toMonoidHom (g • v) := by
          apply Units.ext
          change g (algebraMap (𝓞 K) K (v : 𝓞 K)) = algebraMap (𝓞 K) K (g • v : 𝓞 K)
          exact (NumberField.algebraMap_smul_eq_apply g (v : 𝓞 K)).symm
        exact congrArg (· / α) hg_map
      have hJ : Units.map (FractionalIdeal.extendedHom K (𝓞 K)).toMonoidHom
          (1 : (FractionalIdeal (𝓞 k)⁰ k)ˣ) = toPrincipalIdeal (𝓞 K) K α := by
        rw [map_one]
        exact ((FractionalIdeal.toPrincipalIdeal_eq_one_iff α).mpr ⟨v, rfl⟩).symm
      exact congrArg Additive.ofMul
        (unique_isKapClass hg' (hraw x) ⟨α, 1, hα, hJ, (map_one (ClassGroup.mk k)).symm⟩)
  have hsurj : Function.Surjective ψ := fun c ↦ by
    have ⟨J, hJ⟩ := ClassGroup.induction k
      (P := fun y ↦ ∃ I : (FractionalIdeal (𝓞 k)⁰ k)ˣ, ClassGroup.mk k I = y)
      (fun I ↦ ⟨I, rfl⟩) c.toMul.1
    have hkerJ : ClassGroup.mk K
        (Units.map (FractionalIdeal.extendedHom K (𝓞 K)).toMonoidHom J) = 1 := by
      rw [← ClassGroup.extendedHom_mk_of_isFractionRing (L := K), hJ]
      exact MonoidHom.mem_ker.mp c.toMul.2
    obtain ⟨α, hα⟩ : ∃ α : Kˣ,
        Units.map (FractionalIdeal.extendedHom K (𝓞 K)).toMonoidHom J =
          toPrincipalIdeal (𝓞 K) K α := by
      rw [ClassGroup.mk_eq_one_iff] at hkerJ
      obtain ⟨x₀, hx₀⟩ := hkerJ
      have hext_eq :
          (Units.map (FractionalIdeal.extendedHom K (𝓞 K)).toMonoidHom J :
            FractionalIdeal (𝓞 K)⁰ K) = spanSingleton (𝓞 K)⁰ x₀ :=
        FractionalIdeal.coeToSubmodule_inj.mp (by simpa using hx₀)
      have hx₀_ne : x₀ ≠ 0 :=
        fun h0 ↦ Units.ne_zero _ (by rw [hext_eq, h0, map_zero])
      exact ⟨Units.mk0 x₀ hx₀_ne, Units.ext (by simpa [coe_toPrincipalIdeal] using hext_eq)⟩
    have hprin_g : toPrincipalIdeal (𝓞 K) K (g • α) = toPrincipalIdeal (𝓞 K) K α := by
      refine units_ext_count fun w ↦ ?_
      have h1 : count K w (toPrincipalIdeal (𝓞 K) K (g • α) : FractionalIdeal (𝓞 K)⁰ K) =
          count K (smulPrime g⁻¹ w)
            (toPrincipalIdeal (𝓞 K) K α : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [count_toPrincipalIdeal_eq_neg_log_valuation,
          count_toPrincipalIdeal_eq_neg_log_valuation]
        have hg_w : w = smulPrime g (smulPrime g⁻¹ w) := by
          rw [← smulPrime_mul, mul_inv_cancel, smulPrime_one]
        have hval : w.valuation K ((g • α : Kˣ) : K) =
            (smulPrime g⁻¹ w).valuation K (α : K) := by
          nth_rw 1 [hg_w]
          exact valuation_smulPrime g (smulPrime g⁻¹ w) (α : K)
        rw [hval]
      simp only [h1, ← hα, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        FractionalIdeal.extendedHom'_apply, FractionalIdeal.count_extended,
        ramificationIdx'_under_eq_one hfin]
      rw [smulPrime_under, Nat.cast_one, one_mul]
    have hdiv_1 : toPrincipalIdeal (𝓞 K) K (g • α / α) = 1 := by
      rw [map_div, hprin_g, div_self']
    obtain ⟨u, hu⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff _).mp hdiv_1
    have hnorm_K : Algebra.norm k ((u : 𝓞 K) : K) = 1 :=
      (TauCeti.exists_smul_div_eq_iff_norm_eq_one hg'
        (x := Units.map (algebraMap (𝓞 K) K).toMonoidHom u)).mp ⟨α, hu.symm⟩
    let x_u : M := Additive.ofMul u
    have hx_mem : x_u ∈ LinearMap.ker M.ρ.norm := by
      rw [LinearMap.mem_ker]
      apply Additive.toMul.injective (α := (𝓞 K)ˣ)
      change Additive.toMul (α := (𝓞 K)ˣ) (M.ρ.norm (Additive.ofMul u)) = 1
      rw [unitsRep_norm_apply]
      apply Units.ext
      apply RingOfIntegers.ext
      rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
        coe_unitsMapAlgebraMap, Units.coe_map, NumberField.RingOfIntegers.coe_norm,
        hnorm_K, Units.val_one, map_one, map_one]
    refine ⟨⟨x_u, hx_mem⟩, Additive.toMul.injective ?_⟩
    exact unique_isKapClass hg' (hraw ⟨x_u, hx_mem⟩) ⟨α, J, hu.symm, hα, hJ.symm⟩
  exact ⟨(TateCohomology.HNegOneIsoNormKernelQuotient M).toLinearEquiv.toAddEquiv.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj))⟩

end TateCohomologyNegOne

/-! ## 3. Iwasawa's Formula and Proposition 9 -/

section IwasawaAndProposition3

private lemma herbrandQuotient_units_eq_inv_finrank
    {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    [IsGalois k K] [IsCyclic (K ≃ₐ[k] K)] [IsUnramifiedAtInfinitePlaces k K] :
    TateCohomology.herbrandQuotient (Rep.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ) =
      1 / (Module.finrank k K : ℚ) := by
  classical
  have hempty : (Finset.univ.filter fun v : InfinitePlace k ↦ ¬ v.IsUnramifiedIn K) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun v _ ↦ not_not.mpr (InfinitePlace.isUnramifiedIn K v)
  rw [TauCeti.ClassFieldTheory.herbrandQuotient_units, hempty, Finset.card_empty, pow_zero]

/-- Finiteness of the unit norm index group $E_k / N_{K/k} E_K$ for any cyclic extension $K/k$
unramified at all infinite places. -/
theorem finite_quotient_range_unitsMap_norm
    {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    [IsGalois k K] [IsCyclic (K ≃ₐ[k] K)] [IsUnramifiedAtInfinitePlaces k K] :
    Finite ((𝓞 k)ˣ ⧸ (Units.map (NumberField.RingOfIntegers.norm k : 𝓞 K →* 𝓞 k)).range) := by
  have hne : TateCohomology.herbrandQuotient
      (Rep.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ) ≠ 0 := by
    rw [herbrandQuotient_units_eq_inv_finrank]
    exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
  have hfin0 := (TateCohomology.finite_tateCohomology_of_herbrandQuotient_ne_zero hne).1
  obtain ⟨e⟩ := tateCohomology_units_zero_addEquiv_unitNormQuotient (k := k) (K := K)
  exact Finite.of_equiv _ (e.toEquiv.trans Additive.toMul)

/-- **Iwasawa's formula**: if $K/k$ is a cyclic Galois extension of number fields unramified at all
finite and infinite places, then
$$|\kappa_{K/k}| = [K : k] \cdot (E_k : N_{K/k} E_K).$$ -/
theorem iwasawa_unit_norm_index
    {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    [IsGalois k K] [IsCyclic (K ≃ₐ[k] K)]
    (hfin : ∀ w : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    [IsUnramifiedAtInfinitePlaces k K] :
    Nat.card ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker =
      Module.finrank k K *
        (Units.map (NumberField.RingOfIntegers.norm k : 𝓞 K →* 𝓞 k)).range.index := by
  let M := Rep.ofMulDistribMulAction (K ≃ₐ[k] K) (𝓞 K)ˣ
  have hHQ : TateCohomology.herbrandQuotient M = 1 / (Module.finrank k K : ℚ) :=
    herbrandQuotient_units_eq_inv_finrank
  have hne : TateCohomology.herbrandQuotient M ≠ 0 := by
    rw [hHQ]
    exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
  have hfinPair := TateCohomology.finite_tateCohomology_of_herbrandQuotient_ne_zero hne
  have _ : Finite (tateCohomology M 0) := hfinPair.1
  have _ : Finite (tateCohomology M (-1)) := hfinPair.2
  rw [TateCohomology.herbrandQuotient_def] at hHQ
  have hd : (Module.finrank k K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hm1 : (Nat.card (tateCohomology M (-1)) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hQ : Nat.card (tateCohomology M (-1)) =
      Module.finrank k K * Nat.card (tateCohomology M 0) := by
    exact_mod_cast
      ((one_mul _).symm.trans ((div_eq_div_iff hm1 hd).mp hHQ).symm).trans (mul_comm _ _)
  obtain ⟨eNeg⟩ := tateCohomology_units_negOne_addEquiv_ker_extendedHom hfin
  rw [Nat.card_congr (Additive.ofMul :
      ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker ≃
        Additive ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker),
    ← Nat.card_congr eNeg.toEquiv, ← natCard_tateCohomology_units_zero]
  exact hQ

private lemma fixingSubgroup_hilbert_normal
    {k : Type} [Field k] [NumberField k]
    (K : IntermediateField k (SeparableClosure k)) [NumberField K] [IsGalois k K] :
    ((IntermediateField.restrict (le_hilbertClassFieldInBase k K)).fixingSubgroup :
      Subgroup Gal(hilbertClassFieldInBase k K / k)).Normal := by
  have _ : IsGalois k (hilbertClassFieldInBase k K) := isGalois_hilbertClassFieldInBase k K
  let hKM := le_hilbertClassFieldInBase k K
  let eRK : ↥(IntermediateField.restrict hKM) ≃ₐ[k] K :=
    (IntermediateField.liftAlgEquiv _).trans
      (IntermediateField.equivOfEq (IntermediateField.lift_restrict hKM))
  have _ : Normal k ↥(IntermediateField.restrict hKM) := Normal.of_algEquiv eRK.symm
  exact (IntermediateField.restrict hKM).fixingSubgroup_normal

private lemma fixingSubgroup_hilbert_isCyclic_and_card
    {k : Type} [Field k] [NumberField k]
    (K : IntermediateField k (SeparableClosure k)) [NumberField K] [IsGalois k K]
    [IsCyclic Gal(K/k)] :
    let H : Subgroup Gal(hilbertClassFieldInBase k K / k) :=
      (IntermediateField.restrict (le_hilbertClassFieldInBase k K)).fixingSubgroup
    have _ : H.Normal := fixingSubgroup_hilbert_normal K
    IsCyclic (Gal(hilbertClassFieldInBase k K / k) ⧸ H) ∧
      Nat.card (Gal(hilbertClassFieldInBase k K / k) ⧸ H) = Module.finrank k K := by
  have _ : IsGalois k (hilbertClassFieldInBase k K) := isGalois_hilbertClassFieldInBase k K
  let hKM := le_hilbertClassFieldInBase k K
  let H : Subgroup Gal(hilbertClassFieldInBase k K / k) :=
    (IntermediateField.restrict hKM).fixingSubgroup
  have _ : H.Normal := fixingSubgroup_hilbert_normal K
  let eRK : ↥(IntermediateField.restrict hKM) ≃ₐ[k] K :=
    (IntermediateField.liftAlgEquiv _).trans
      (IntermediateField.equivOfEq (IntermediateField.lift_restrict hKM))
  have _ : Normal k ↥(IntermediateField.restrict hKM) := Normal.of_algEquiv eRK.symm
  let f : Gal(hilbertClassFieldInBase k K / k) →* Gal(K/k) :=
    (AlgEquiv.autCongr eRK).toMonoidHom.comp
      (AlgEquiv.restrictNormalHom (IntermediateField.restrict hKM))
  have hf_surj : Function.Surjective f :=
    (AlgEquiv.autCongr eRK).surjective.comp (AlgEquiv.restrictNormalHom_surjective _)
  have hf_ker : f.ker = H := by
    ext σ
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      EmbeddingLike.map_eq_one_iff, ← MonoidHom.mem_ker,
      IntermediateField.restrictNormalHom_ker]
  let qEquiv : (Gal(hilbertClassFieldInBase k K / k) ⧸ H) ≃* Gal(K/k) :=
    (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
  have hcyc : IsCyclic (Gal(hilbertClassFieldInBase k K / k) ⧸ H) :=
    isCyclic_of_surjective qEquiv.symm.toMonoidHom qEquiv.symm.surjective
  have hcard : Nat.card (Gal(hilbertClassFieldInBase k K / k) ⧸ H) = Module.finrank k K := by
    rw [Nat.card_congr qEquiv.toEquiv, IsGalois.card_aut_eq_finrank]
  exact ⟨hcyc, hcard⟩

/-- **Proposition 9 (Section 5)**: for a cyclic everywhere-unramified extension $K/k$ of number
fields (inside `SeparableClosure k`) with Hilbert class field $K^1$, $G = \Gal(K^1/k)$, and
$H = \Gal(K^1/K)$:
1. $|\kappa_{K/k}| = |\ker \mathrm{Ver}|$;
2. $|\kappa_{K/k}| = [K : k] \cdot (E_k : N_{K/k} E_K)$;
3. $(E_k : N_{K/k} E_K) = |\mathrm{coker}(M(H) \to M(G))|$. -/
theorem proposition_3
    {k : Type} [Field k] [NumberField k]
    (K : IntermediateField k (SeparableClosure k)) [NumberField K]
    [IsGalois k K] [IsCyclic Gal(K/k)]
    (hfin : ∀ w : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    [IsUnramifiedAtInfinitePlaces k K] :
    let H : Subgroup Gal(hilbertClassFieldInBase k K / k) :=
      (IntermediateField.restrict (le_hilbertClassFieldInBase k K)).fixingSubgroup
    Nat.card ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker = Nat.card ↥(verHom H).ker ∧
      Nat.card ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker =
        Module.finrank k K *
          (Units.map (NumberField.RingOfIntegers.norm k : 𝓞 K →* 𝓞 k)).range.index ∧
      (Units.map (NumberField.RingOfIntegers.norm k : 𝓞 K →* 𝓞 k)).range.index =
        Nat.card (Group.SchurMultiplier Gal(hilbertClassFieldInBase k K / k) ⧸
          LinearMap.range (Group.SchurMultiplier.map H.subtype)) := by
  have _ : IsAbelianGalois k K := IsAbelianGalois.of_isCyclic k K
  have _ : IsGalois k (hilbertClassFieldInBase k K) := isGalois_hilbertClassFieldInBase k K
  have hver := natCard_ker_extendedHom_eq_natCard_ker_verHom K hfin
  have hiwa := iwasawa_unit_norm_index (k := k) (K := K) hfin
  let H : Subgroup Gal(hilbertClassFieldInBase k K / k) :=
    (IntermediateField.restrict (le_hilbertClassFieldInBase k K)).fixingSubgroup
  have _ : H.Normal := fixingSubgroup_hilbert_normal K
  obtain ⟨hcyc, hcard⟩ := fixingSubgroup_hilbert_isCyclic_and_card K
  have _ : IsCyclic (Gal(hilbertClassFieldInBase k K / k) ⧸ H) := hcyc
  have hthm := theorem_thmp H
  rw [hcard] at hthm
  have hmul :
      Module.finrank k K *
          (Units.map (NumberField.RingOfIntegers.norm k : 𝓞 K →* 𝓞 k)).range.index =
        Module.finrank k K * Nat.card (Group.SchurMultiplier Gal(hilbertClassFieldInBase k K / k) ⧸
          LinearMap.range (Group.SchurMultiplier.map H.subtype)) :=
    hiwa.symm.trans (hver.trans hthm)
  exact ⟨hver, hiwa, Nat.mul_left_cancel Module.finrank_pos hmul⟩

/-- **Proposition 9 (Section 5) for an abstract cyclic unramified extension $K/k$**: given an
everywhere-unramified cyclic Galois extension $K/k$ of number fields, embedding $K$ into
`SeparableClosure k` yields $|\kappa_{K/k}| = |\ker \mathrm{Ver}|$,
$|\kappa_{K/k}| = [K : k] \cdot (E_k : N_{K/k} E_K)$, and
$(E_k : N_{K/k} E_K) = |\mathrm{coker}(M(H) \to M(G))|$ for $G = \Gal(K^1/k)$ and
$H = \Gal(K^1/K)$. -/
theorem proposition_3_field
    {k : Type} [Field k] [NumberField k]
    (K : Type) [Field K] [NumberField K] [Algebra k K]
    [IsGalois k K] [IsCyclic Gal(K/k)]
    (hfin : ∀ w : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    [IsUnramifiedAtInfinitePlaces k K] :
    let ι : K →ₐ[k] SeparableClosure k := IsSepClosed.lift
    have _ : NumberField ι.fieldRange :=
      let _ : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq fun q ↦ by simp
      let _ : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
      let _ : FiniteDimensional k ι.fieldRange := ι.toLinearMap.finiteDimensional_range
      NumberField.of_module_finite k _
    let H : Subgroup Gal(hilbertClassFieldInBase k ι.fieldRange / k) :=
      (IntermediateField.restrict (le_hilbertClassFieldInBase k ι.fieldRange)).fixingSubgroup
    Nat.card ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker = Nat.card ↥(verHom H).ker ∧
      Nat.card ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker =
        Module.finrank k K *
          (Units.map (NumberField.RingOfIntegers.norm k : 𝓞 K →* 𝓞 k)).range.index ∧
      (Units.map (NumberField.RingOfIntegers.norm k : 𝓞 K →* 𝓞 k)).range.index =
        Nat.card (Group.SchurMultiplier Gal(hilbertClassFieldInBase k ι.fieldRange / k) ⧸
          LinearMap.range (Group.SchurMultiplier.map H.subtype)) := by
  let ι : K →ₐ[k] SeparableClosure k := IsSepClosed.lift
  have _ : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  have _ : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  have _ : FiniteDimensional k ι.fieldRange := ι.toLinearMap.finiteDimensional_range
  have _ : NumberField ι.fieldRange := NumberField.of_module_finite k _
  let ψ := ι.equivFieldRange
  have _ : IsGalois k ι.fieldRange := IsGalois.of_algEquiv ψ
  have _ : IsCyclic Gal(ι.fieldRange/k) :=
    isCyclic_of_surjective (AlgEquiv.autCongr ψ).toMonoidHom (AlgEquiv.autCongr ψ).surjective
  have hfin_range : ∀ w : HeightOneSpectrum (𝓞 ι.fieldRange),
      Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal :=
    isUnramifiedAt_pullback_algEquiv ψ hfin
  have _ : IsUnramifiedAtInfinitePlaces k ι.fieldRange :=
    isUnramifiedAtInfinitePlaces_of_ringEquiv (RingEquiv.refl k) ψ.toRingEquiv
      (RingHom.ext fun x ↦ (ψ.commutes x).symm)
  have _ : IsAbelianGalois k K := IsAbelianGalois.of_isCyclic k K
  have hver :
      Nat.card ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker =
        Nat.card ↥(verHom (IntermediateField.restrict
          (le_hilbertClassFieldInBase k ι.fieldRange)).fixingSubgroup).ker :=
    natCard_ker_extendedHom_eq_natCard_ker_verHom_field K hfin
  have hiwa := iwasawa_unit_norm_index (k := k) (K := K) hfin
  have hrange :
      (Units.map (NumberField.RingOfIntegers.norm k : 𝓞 K →* 𝓞 k)).range =
        (Units.map (NumberField.RingOfIntegers.norm k : 𝓞 ι.fieldRange →* 𝓞 k)).range := by
    let ψO : 𝓞 K ≃+* 𝓞 ι.fieldRange := (NumberField.RingOfIntegers.mapAlgEquiv ψ).toRingEquiv
    have hnorm (x : 𝓞 K) :
        NumberField.RingOfIntegers.norm k (ψO x) = NumberField.RingOfIntegers.norm k x := by
      apply RingOfIntegers.ext
      change Algebra.norm k (ψ (x : K)) = Algebra.norm k (x : K)
      exact Algebra.norm_eq_of_algEquiv ψ (x : K)
    ext v
    simp only [MonoidHom.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨Units.map ψO.toMonoidHom u, Units.ext (RingOfIntegers.ext ?_)⟩
      exact congrArg Subtype.val (hnorm u.1)
    · rintro ⟨w, rfl⟩
      refine ⟨Units.map ψO.symm.toMonoidHom w, Units.ext (RingOfIntegers.ext ?_)⟩
      have h1 := congrArg (fun z : 𝓞 k ↦ (z : k)) (hnorm (ψO.symm w.1))
      rw [RingEquiv.apply_symm_apply, NumberField.RingOfIntegers.coe_norm,
        NumberField.RingOfIntegers.coe_norm] at h1
      simpa [Units.coe_map] using h1.symm
  obtain ⟨_, _, h3⟩ := proposition_3 ι.fieldRange hfin_range
  exact ⟨hver, hiwa, by rw [hrange]; exact h3⟩

end IwasawaAndProposition3

end Papers.arxiv_2610_38640
