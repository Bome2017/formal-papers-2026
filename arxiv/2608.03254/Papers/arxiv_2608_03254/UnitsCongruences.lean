module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, "Cyclic-by-abelian
   counterexamples to the second and third Zassenhaus conjectures", arXiv:2608.03254v1,
   https://arxiv.org/abs/2608.03254v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03254.PullbackRings
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Cyclotomic Quotient, Rational Sign Units, and Integral Unit `t`

Formalizes Sections 5.1 and 5.3 of `arXiv:2608.03254v1` under standard Lean axioms:
`\label{lem:cyclotomicquotient}`, `\eqref{eq:Lambda-coefficients}`, `\eqref{eq:u-v}`,
`\eqref{eq:epsuv}`, `σ` componentwise, `\label{lem:tunit}`, and boundary images.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2608_03254
open MonoidAlgebra Polynomial
open scoped TensorProduct

/-! ### 1. Cyclotomic Quotient (`\label{lem:cyclotomicquotient}`) & Coefficient Embedding -/
/-- Canonical generator `x = (m, n)` of order `15` in `MGroup × NGroup`. -/
def mnGen : MGroup × NGroup := (mGen, nGen)
theorem mnGen_def : mnGen = (mGen, nGen) := by rfl
@[simp] theorem mnGen_pow_fifteen : mnGen ^ 15 = 1 := by
  rw [mnGen_def, mGen_def, nGen_def]; decide
@[simp] theorem mnGen_pow_six : mnGen ^ 6 = (mGen, 1) := by
  rw [mnGen_def, mGen_def, nGen_def]; decide
@[simp] theorem mnGen_pow_ten : mnGen ^ 10 = (1, nGen) := by
  rw [mnGen_def, mGen_def, nGen_def]; decide
/-- Subgroup `M × {1}` inside `MGroup × NGroup`. -/
def mMNSubgroup : Subgroup (MGroup × NGroup) := (MonoidHom.inl MGroup NGroup).range
/-- Subgroup `{1} × N` inside `MGroup × NGroup`. -/
def nMNSubgroup : Subgroup (MGroup × NGroup) := (MonoidHom.inr MGroup NGroup).range
@[simp] theorem mem_mMNSubgroup_iff (p : MGroup × NGroup) : p ∈ mMNSubgroup ↔ p.2 = 1 :=
  MonoidHom.mem_range.trans ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun h ↦ ⟨p.1, Prod.ext rfl h.symm⟩⟩
@[simp] theorem mem_nMNSubgroup_iff (p : MGroup × NGroup) : p ∈ nMNSubgroup ↔ p.1 = 1 :=
  MonoidHom.mem_range.trans ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun h ↦ ⟨p.2, Prod.ext h.symm rfl⟩⟩
/-- Finite enumeration on `mMNSubgroup`. -/
instance instFintypeMMNSubgroup : Fintype mMNSubgroup := Fintype.ofEquiv MGroup
  ⟨fun m ↦ ⟨(m, 1), (mem_mMNSubgroup_iff _).mpr rfl⟩, (·.1.1), fun _ ↦ rfl,
    fun p ↦ Subtype.ext (Prod.ext rfl ((mem_mMNSubgroup_iff p.1).mp p.2).symm)⟩
/-- Finite enumeration on `nMNSubgroup`. -/
instance instFintypeNMNSubgroup : Fintype nMNSubgroup := Fintype.ofEquiv NGroup
  ⟨fun n ↦ ⟨(1, n), (mem_nMNSubgroup_iff _).mpr rfl⟩, (·.1.2), fun _ ↦ rfl,
    fun p ↦ Subtype.ext (Prod.ext ((mem_nMNSubgroup_iff p.1).mp p.2).symm rfl)⟩
/-- Ideal `(M̂, N̂)` inside `ℤ[M × N]`. -/
noncomputable def idealJMN : Ideal (MonoidAlgebra ℤ (MGroup × NGroup)) :=
  Ideal.span {subgroupNorm ℤ mMNSubgroup, subgroupNorm ℤ nMNSubgroup}
theorem idealJMN_def :
    idealJMN = Ideal.span {subgroupNorm ℤ mMNSubgroup, subgroupNorm ℤ nMNSubgroup} := by rfl
/-- Cyclotomic quotient ring `K = ℤ[M × N] ⧸ (M̂, N̂)`. -/
abbrev CyclotomicQuotRing : Type := MonoidAlgebra ℤ (MGroup × NGroup) ⧸ idealJMN
private lemma cyclotomic_five_int : cyclotomic 5 ℤ = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  by rw [cyclotomic_prime ℤ 5]; simp [Finset.sum_range_succ]; ring
/-- Explicit formula `Φ₁₅ = X⁸ - X⁷ + X⁵ - X⁴ + X³ - X + 1` over `ℤ`. -/
theorem cyclotomic_fifteen_int :
    cyclotomic 15 ℤ = X ^ 8 - X ^ 7 + X ^ 5 - X ^ 4 + X ^ 3 - X + 1 := by
  symm; rw [eq_cyclotomic_iff (by norm_num : 0 < 15),
    show Nat.properDivisors 15 = {1, 3, 5} by decide, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, cyclotomic_one, cyclotomic_three,
    cyclotomic_five_int]; ring
private lemma subgroupNorm_mn_eq (S : Subgroup (MGroup × NGroup)) [Fintype S] {d : ℕ}
    (a : MGroup × NGroup) (hS : ∀ p, p ∈ S ↔ ∃ i : Fin d, p = a ^ (i : ℕ))
    (hinj : Function.Injective (fun i : Fin d ↦ a ^ (i : ℕ))) :
    subgroupNorm ℤ S = ∑ i : Fin d, single (a ^ (i : ℕ)) 1 := by
  rw [subgroupNorm_def]; symm; exact Fintype.sum_equiv (Equiv.ofBijective
    (fun i : Fin d ↦ (⟨a ^ (i : ℕ), (hS _).mpr ⟨i, rfl⟩⟩ : S))
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun ⟨_, hp⟩ ↦ let ⟨i, hi⟩ := (hS _).mp hp; ⟨i, Subtype.ext hi.symm⟩⟩) _ _ fun _ ↦ rfl
private lemma subgroupNorm_mMN_eq :
    subgroupNorm ℤ mMNSubgroup = ∑ i : Fin 5, single ((mnGen ^ 3) ^ (i : ℕ)) 1 :=
  subgroupNorm_mn_eq mMNSubgroup (mnGen ^ 3)
    (fun p ↦ by rw [mem_mMNSubgroup_iff, mnGen_def, mGen_def, nGen_def]; revert p; decide)
    (by rw [mnGen_def, mGen_def, nGen_def]; decide)
private lemma subgroupNorm_nMN_eq :
    subgroupNorm ℤ nMNSubgroup = ∑ i : Fin 3, single ((mnGen ^ 5) ^ (i : ℕ)) 1 :=
  subgroupNorm_mn_eq nMNSubgroup (mnGen ^ 5)
    (fun p ↦ by rw [mem_nMNSubgroup_iff, mnGen_def, mGen_def, nGen_def]; revert p; decide)
    (by rw [mnGen_def, mGen_def, nGen_def]; decide)

/-- First isomorphism of `\label{lem:cyclotomicquotient}`: `K ≃+* ℤ[X] ⧸ (Φ₁₅)`. -/
noncomputable def cyclotomicQuotToAdjoinEquiv :
    CyclotomicQuotRing ≃+* AdjoinRoot (cyclotomic 15 ℤ) :=
  let ζ := AdjoinRoot.root (cyclotomic 15 ℤ)
  have hζ15 : ζ ^ 15 = 1 := sub_eq_zero.mp <| by
    dsimp only [ζ]; rw [← AdjoinRoot.mk_X, ← map_pow, ← map_one (AdjoinRoot.mk _), ← map_sub]
    exact AdjoinRoot.mk_eq_zero.mpr (cyclotomic.dvd_X_pow_sub_one 15 ℤ)
  have pow_mod (k : ℕ) : ζ ^ k = ζ ^ (k % 15) := by
    nth_rw 1 [← Nat.div_add_mod k 15]; rw [pow_add, pow_mul, hζ15, one_pow, one_mul]
  let idx (p : MGroup × NGroup) : ℕ :=
    6 * (Multiplicative.toAdd p.1).val + 10 * (Multiplicative.toAdd p.2).val
  let f : MGroup × NGroup →* AdjoinRoot (cyclotomic 15 ℤ) :=
    { toFun := fun p ↦ ζ ^ idx p, map_one' := by simp [idx]
      map_mul' := fun p q ↦ by rw [← pow_add, pow_mod, pow_mod (idx p + idx q),
        show idx (p * q) % 15 = (idx p + idx q) % 15 by revert p q; decide] }
  let liftF := MonoidAlgebra.lift ℤ (AdjoinRoot (cyclotomic 15 ℤ)) (MGroup × NGroup) f
  have hf_mn : f mnGen = ζ := by
    change ζ ^ idx mnGen = ζ
    rw [show idx mnGen = 16 by rw [mnGen_def, mGen_def, nGen_def]; decide, pow_mod]; simp
  let fwd := Ideal.Quotient.lift idealJMN liftF.toRingHom fun _ hx ↦ by
    rw [idealJMN_def] at hx; induction hx using Submodule.span_induction with
    | mem _ hy =>
      have mks {d k : ℕ} : (∑ i : Fin d, liftF.toRingHom (single ((mnGen ^ k) ^ i.1) 1)) =
          AdjoinRoot.mk _ (∑ i : Fin d, X ^ (k * i.1)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [liftF, ζ]
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lift_single, one_smul, ← pow_mul, map_pow,
          hf_mn, map_pow, AdjoinRoot.mk_X]
      rcases hy with rfl | rfl
      · rw [subgroupNorm_mMN_eq, map_sum, mks, AdjoinRoot.mk_eq_zero]; exact ⟨cyclotomic 5 ℤ, by
          rw [cyclotomic_five_int, cyclotomic_fifteen_int]; simp [Fin.sum_univ_five]; ring⟩
      · rw [subgroupNorm_nMN_eq, map_sum, mks, AdjoinRoot.mk_eq_zero]; exact ⟨cyclotomic 3 ℤ, by
          rw [cyclotomic_three, cyclotomic_fifteen_int]; simp [Fin.sum_univ_three]; ring⟩
    | zero => simp | add _ _ _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul _ _ _ hu => rw [smul_eq_mul, map_mul, hu, mul_zero]
  have hev : eval₂ (Int.castRingHom CyclotomicQuotRing)
      (Ideal.Quotient.mk idealJMN (single mnGen 1)) (cyclotomic 15 ℤ) = 0 := by
    let ψ := eval₂RingHom (Int.castRingHom CyclotomicQuotRing)
      (Ideal.Quotient.mk idealJMN (single mnGen 1))
    have hn {d k : ℕ} (S : Subgroup (MGroup × NGroup)) [Fintype S]
        (hS : subgroupNorm ℤ S = ∑ i : Fin d, single ((mnGen ^ k) ^ i.1) 1)
        (hm : subgroupNorm ℤ S ∈ idealJMN) : ψ (∑ i : Fin d, X ^ (k * i.1)) = 0 := by
      rw [map_sum]; simp_rw [show ∀ n, ψ (X ^ n) = Ideal.Quotient.mk idealJMN (single (mnGen ^ n)
        1) from fun n ↦ by simp [ψ, ← map_pow, single_pow], pow_mul]
      rw [← map_sum, ← hS]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
    change ψ (cyclotomic 15 ℤ) = 0
    rw [show cyclotomic 15 ℤ = (X ^ 3 + 1) * (∑ i : Fin 3, X ^ (5 * i.1)) -
        X * (∑ i : Fin 5, X ^ (3 * i.1)) by
      rw [cyclotomic_fifteen_int]; simp [Fin.sum_univ_three, Fin.sum_univ_five]; ring, map_sub,
      map_mul, map_mul, hn nMNSubgroup subgroupNorm_nMN_eq (idealJMN_def ▸ Ideal.subset_span
      (by simp)), hn mMNSubgroup subgroupNorm_mMN_eq (idealJMN_def ▸ Ideal.subset_span
      (Set.mem_insert _ _))]; ring
  let bwd := AdjoinRoot.lift (Int.castRingHom CyclotomicQuotRing)
    (Ideal.Quotient.mk idealJMN (single mnGen 1)) hev
  RingEquiv.ofRingHom fwd bwd
    (AdjoinRoot.ringHom_ext (RingHom.ext_int _ _) <| by
      change fwd (bwd ζ) = ζ; rw [AdjoinRoot.lift_root]; change liftF (single mnGen 1) = ζ
      rw [lift_single, one_smul, hf_mn])
    (Ideal.Quotient.ringHom_ext <| MonoidAlgebra.ringHom_ext
      (fun c ↦ by rw [← show (c : ℤ) • (1 : MonoidAlgebra ℤ (MGroup × NGroup)) = single 1 c by
        simp [one_def], map_zsmul, map_zsmul, map_one, map_one])
      fun p ↦ by
        change bwd (liftF (single p 1)) = Ideal.Quotient.mk idealJMN (single p 1)
        rw [lift_single, one_smul]; dsimp [f]; rw [map_pow, AdjoinRoot.lift_root, ← map_pow,
          single_pow, one_pow, show mnGen ^ idx p = p by
            rw [mnGen_def, mGen_def, nGen_def]; revert p; decide])
@[simp] theorem cyclotomicQuotToAdjoinEquiv_mk_single_mnGen :
    cyclotomicQuotToAdjoinEquiv (Ideal.Quotient.mk idealJMN (single mnGen 1)) =
      AdjoinRoot.root (cyclotomic 15 ℤ) :=
  cyclotomicQuotToAdjoinEquiv.symm.injective <| by
    rw [RingEquiv.symm_apply_apply, cyclotomicQuotToAdjoinEquiv, RingEquiv.ofRingHom_symm_apply]
    exact (AdjoinRoot.lift_root _).symm
private noncomputable def adjoinToCyclotomicRingEquiv :
    AdjoinRoot (cyclotomic 15 ℤ) ≃+* CyclotomicRing 15 ℤ ℚ :=
  let _ : NeZero ((15 : ℕ) : ℤ) := ⟨by decide⟩
  let _ : NeZero ((15 : ℕ) : CyclotomicRing 15 ℤ ℚ) := ⟨fun h ↦ by
    have h2 := congrArg (algebraMap (CyclotomicRing 15 ℤ ℚ) (CyclotomicField 15 ℚ)) h
    rw [map_natCast, map_zero] at h2; norm_num at h2⟩
  let ζ := IsCyclotomicExtension.zeta 15 ℤ (CyclotomicRing 15 ℤ ℚ)
  have hζ := IsCyclotomicExtension.zeta_spec 15 ℤ (CyclotomicRing 15 ℤ ℚ)
  have hev : eval₂ (Int.castRingHom _) ζ (cyclotomic 15 ℤ) = 0 := by
    have hr := IsCyclotomicExtension.zeta_isRoot 15 ℤ (CyclotomicRing 15 ℤ ℚ)
    rwa [IsRoot.def, ← map_cyclotomic _ (Int.castRingHom _), ← eval₂_eq_eval_map] at hr
  RingEquiv.ofBijective (AdjoinRoot.lift (Int.castRingHom (CyclotomicRing 15 ℤ ℚ)) ζ hev)
    ⟨by rw [injective_iff_map_eq_zero]; intro x hx; obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
        have hζF := hζ.map_of_injective (CyclotomicRing.adjoin_algebra_injective 15 ℤ ℚ)
        have hx' : aeval ((IsScalarTower.toAlgHom ℤ _ (CyclotomicField 15 ℚ)) ζ) p = 0 := by
          rw [aeval_algHom_apply, aeval_def, Subsingleton.elim (algebraMap ℤ
            (CyclotomicRing 15 ℤ ℚ)) (Int.castRingHom _), ← AdjoinRoot.lift_mk hev p, hx,
            map_zero]
        exact AdjoinRoot.mk_eq_zero.mpr (cyclotomic_eq_minpoly hζF (by norm_num) ▸
          minpoly.isIntegrallyClosed_dvd (hζF.isIntegral (by norm_num)) hx'),
      fun y ↦ by
        obtain ⟨p, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval ℤ ζ ▸ (show y ∈
          Algebra.adjoin ℤ ({ζ} : Set (CyclotomicRing 15 ℤ ℚ)) by
            rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ]; trivial)
        exact ⟨AdjoinRoot.mk _ p, AdjoinRoot.lift_mk hev p⟩⟩
/-- Second isomorphism of `\label{lem:cyclotomicquotient}`: `K ≃+* ℤ[ζ₁₅]`. -/
noncomputable def cyclotomicQuotToCyclotomicRingEquiv :
    CyclotomicQuotRing ≃+* CyclotomicRing 15 ℤ ℚ :=
  cyclotomicQuotToAdjoinEquiv.trans adjoinToCyclotomicRingEquiv
/-- `CyclotomicQuotRing` is additively torsion-free. -/
instance instIsAddTorsionFreeCyclotomicQuotRing : IsAddTorsionFree CyclotomicQuotRing :=
  Function.Injective.isAddTorsionFree ((algebraMap (CyclotomicRing 15 ℤ ℚ)
    (CyclotomicField 15 ℚ)).toAddMonoidHom.comp
      cyclotomicQuotToCyclotomicRingEquiv.toAddEquiv.toAddMonoidHom)
    ((CyclotomicRing.adjoin_algebra_injective 15 ℤ ℚ).comp
      cyclotomicQuotToCyclotomicRingEquiv.injective)

section
variable (r : ℕ)
/-- Canonical embedding `MGroup × NGroup →* VerbekenGroup r`. -/
def mnEmbed : MGroup × NGroup →* VerbekenGroup r where
  toFun p := SemidirectProduct.inl (p.1, p.2, 1); map_one' := rfl; map_mul' _ _ := by ext <;> simp
@[simp] theorem mnEmbed_apply (p : MGroup × NGroup) :
    mnEmbed r p = SemidirectProduct.inl (p.1, p.2, 1) := by rfl
/-- Element `x = m * n` of order `15` in `VerbekenGroup r`. -/
def xElem : VerbekenGroup r := mElem r * nElem r
theorem xElem_def : xElem r = mElem r * nElem r := by rfl
private lemma xElem_eq_mnEmbed : xElem r = mnEmbed r mnGen := by
  rw [xElem_def, mElem_def, nElem_def, mnEmbed_apply, mnGen_def]; ext <;> simp
@[simp] theorem xElem_pow_six : xElem r ^ 6 = mElem r := by
  rw [xElem_eq_mnEmbed, ← map_pow, mnGen_pow_six, mnEmbed_apply, mElem_def]
@[simp] theorem xElem_pow_ten : xElem r ^ 10 = nElem r := by
  rw [xElem_eq_mnEmbed, ← map_pow, mnGen_pow_ten, mnEmbed_apply, nElem_def]
@[simp] theorem xElem_pow_fifteen : xElem r ^ 15 = 1 := by
  rw [xElem_eq_mnEmbed, ← map_pow, mnGen_pow_fifteen, map_one]
private lemma mapDomainRingHom_mnEmbed_norm (S₁ : Subgroup (MGroup × NGroup)) [Fintype S₁]
    (S₂ : Subgroup (VerbekenGroup r)) [Fintype S₂]
    (h1 : ∀ p, mnEmbed r p ∈ S₂ ↔ p ∈ S₁) (h2 : ∀ g ∈ S₂, ∃ p, mnEmbed r p = g) :
    mapDomainRingHom ℤ (mnEmbed r) (subgroupNorm ℤ S₁) = subgroupNorm ℤ S₂ := by
  rw [subgroupNorm_def, subgroupNorm_def, map_sum]
  exact Fintype.sum_equiv (Equiv.ofBijective (fun p : S₁ ↦ (⟨mnEmbed r p.1, (h1 _).mpr p.2⟩ : S₂))
    ⟨fun _ _ h ↦ Subtype.ext <| let h1 := SemidirectProduct.inl_injective (congrArg Subtype.val h)
      Prod.ext (congrArg (·.1) h1) (congrArg (·.2.1) h1),
      fun g ↦ let ⟨p, hp⟩ := h2 g.1 g.2; ⟨⟨p, (h1 p).mp (hp ▸ g.2)⟩, Subtype.ext hp⟩⟩)
    _ _ fun _ ↦ by rw [mapDomainRingHom_apply, mapDomain_single]; rfl
private lemma mapDomainRingHom_mnEmbed_mNorm :
    mapDomainRingHom ℤ (mnEmbed r) (subgroupNorm ℤ mMNSubgroup) = subgroupNorm ℤ (mSubgroup r) :=
  mapDomainRingHom_mnEmbed_norm r mMNSubgroup (mSubgroup r)
    (fun _ ↦ by simp [mem_mSubgroup_iff, mem_mMNSubgroup_iff]) fun g hg ↦ ⟨(g.left.1, 1), by
      obtain ⟨h1, h2, h3⟩ := (mem_mSubgroup_iff r g).mp hg; ext <;> simp [h1, h2, h3]⟩
private lemma mapDomainRingHom_mnEmbed_nNorm :
    mapDomainRingHom ℤ (mnEmbed r) (subgroupNorm ℤ nMNSubgroup) = subgroupNorm ℤ (nSubgroup r) :=
  mapDomainRingHom_mnEmbed_norm r nMNSubgroup (nSubgroup r)
    (fun _ ↦ by simp [mem_nSubgroup_iff, mem_nMNSubgroup_iff]) fun g hg ↦ ⟨(1, g.left.2.1), by
      obtain ⟨h1, h2, h3⟩ := (mem_nSubgroup_iff r g).mp hg; ext <;> simp [h1, h2, h3]⟩
/-- Coefficient embedding `K = ℤ[M × N] ⧸ (M̂, N̂) →+* Λ`. -/
noncomputable def cyclotomicToLambdaHom : CyclotomicQuotRing →+* LambdaRing r :=
  Ideal.Quotient.lift idealJMN ((Ideal.Quotient.mk (idealJ r)).comp
    (mapDomainRingHom ℤ (mnEmbed r))) fun _ hx ↦ by
      rw [idealJMN_def] at hx; induction hx using Submodule.span_induction with
      | mem _ hy =>
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]; rcases hy with rfl | rfl
        · rw [mapDomainRingHom_mnEmbed_mNorm, idealJ_def]
          exact Ideal.subset_span (Set.mem_insert _ _)
        · rw [mapDomainRingHom_mnEmbed_nNorm, idealJ_def]; exact Ideal.subset_span (by simp)
      | zero => simp | add _ _ _ _ hu hv => rw [map_add, hu, hv, add_zero]
      | smul _ _ _ hu => rw [smul_eq_mul, map_mul, hu, mul_zero]
@[simp] theorem cyclotomicToLambdaHom_mk (a : MonoidAlgebra ℤ (MGroup × NGroup)) :
    cyclotomicToLambdaHom r (Ideal.Quotient.mk idealJMN a) =
      Ideal.Quotient.mk (idealJ r) (mapDomainRingHom ℤ (mnEmbed r) a) := by rfl
private def sectionHHom : HGroup r →* VerbekenGroup r :=
  SemidirectProduct.map { toFun := fun q ↦ (1, 1, q), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    (MonoidHom.id W) (w_hom_eq_of_gens _ (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))
private lemma verbekenGroup_decompose (g : VerbekenGroup r) :
    mnEmbed r (g.left.1, g.left.2.1) * sectionHHom r (toHHom r g) = g := by
  ext <;> simp [sectionHHom]
private noncomputable def intGToFinsupp :
    IntG r →+ (HGroup r →₀ MonoidAlgebra ℤ (MGroup × NGroup)) where
  toFun a := a.coeff.sum fun g c ↦ Finsupp.single (toHHom r g) (single (g.left.1, g.left.2.1) c)
  map_zero' := by simp [MonoidAlgebra.coeff_zero]
  map_add' a b := by
    change (a + b).coeff.sum _ = a.coeff.sum _ + b.coeff.sum _; rw [MonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ ↦ by rw [single_zero, Finsupp.single_zero])
      (fun _ _ _ ↦ by rw [single_add, Finsupp.single_add])
@[simp] private lemma intGToFinsupp_single (g : VerbekenGroup r) (c : ℤ) :
    intGToFinsupp r (single g c) =
      Finsupp.single (toHHom r g) (single (g.left.1, g.left.2.1) c) := by
  have hc : (single g c : IntG r).coeff = Finsupp.single g c := by
    ext x; simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  change (single g c : IntG r).coeff.sum
    (fun g' c' ↦ Finsupp.single (toHHom r g') (single (g'.left.1, g'.left.2.1) c')) = _
  rw [hc]; exact Finsupp.sum_single_index (by rw [single_zero, Finsupp.single_zero])
private lemma intGToFinsupp_mnEmbed_mul (u : MonoidAlgebra ℤ (MGroup × NGroup)) (x : IntG r)
    (h : HGroup r) : intGToFinsupp r (mapDomainRingHom ℤ (mnEmbed r) u * x) h =
      u * intGToFinsupp r x h := by
  induction x using induction_linear with
  | zero => simp | add _ _ ha hb => simp only [mul_add, map_add, Finsupp.add_apply, ha, hb]
  | single g d => induction u using induction_linear with
    | zero => simp | add _ _ ha hb => simp only [map_add, add_mul, Finsupp.add_apply, ha, hb]
    | single p c =>
      rw [mapDomainRingHom_apply, mapDomain_single, single_mul_single, intGToFinsupp_single,
        intGToFinsupp_single, show toHHom r (mnEmbed r p * g) = toHHom r g by
          rw [map_mul]; ext <;> simp]
      by_cases heq : toHHom r g = h
      · subst heq; simp only [Finsupp.single_eq_same]; rw [single_mul_single]
        congr 1; exact Prod.ext (by simp) (by simp)
      · simp [heq]
private lemma intGToFinsupp_mnEmbed_mul_section
    (u : MonoidAlgebra ℤ (MGroup × NGroup)) (h : HGroup r) :
    intGToFinsupp r (mapDomainRingHom ℤ (mnEmbed r) u * single (sectionHHom r h) 1) =
      Finsupp.single h u := Finsupp.ext fun h' ↦ by
  rw [intGToFinsupp_mnEmbed_mul, intGToFinsupp_single, show toHHom r (sectionHHom r h) = h by
      ext <;> simp [sectionHHom], show ((sectionHHom r h).left.1, (sectionHHom r h).left.2.1) =
      (1 : MGroup × NGroup) by ext <;> simp [sectionHHom], ← one_def, Finsupp.single_apply,
    Finsupp.single_apply]; split_ifs <;> simp
private lemma intGToFinsupp_mem_idealJMN {a : IntG r} (ha : a ∈ idealJ r) (h : HGroup r) :
    intGToFinsupp r a h ∈ idealJMN := by
  have hex : ∃ x y : IntG r, a = subgroupNorm ℤ (mSubgroup r) * x +
      subgroupNorm ℤ (nSubgroup r) * y := by
    rw [idealJ_def] at ha; induction ha using Submodule.span_induction with
    | mem _ hx => exact hx.elim (fun h ↦ h ▸ ⟨1, 0, by simp⟩) (fun h ↦ h ▸ ⟨0, 1, by simp⟩)
    | zero => exact ⟨0, 0, by simp⟩
    | add _ _ _ _ ha hb => obtain ⟨x₁, y₁, rfl⟩ := ha; obtain ⟨x₂, y₂, rfl⟩ := hb
                           exact ⟨x₁ + x₂, y₁ + y₂, by rw [mul_add, mul_add]; abel⟩
    | smul c _ _ ha => obtain ⟨x, y, rfl⟩ := ha; exact ⟨c * x, c * y, by
        simp only [smul_eq_mul, mul_add, ← mul_assoc,
          _root_.Semigroup.mem_center_iff.mp (subgroupNorm_mem_center ℤ (mSubgroup r)) c,
          _root_.Semigroup.mem_center_iff.mp (subgroupNorm_mem_center ℤ (nSubgroup r)) c]⟩
  obtain ⟨x, y, rfl⟩ := hex
  rw [map_add, Finsupp.add_apply, ← mapDomainRingHom_mnEmbed_mNorm,
    ← mapDomainRingHom_mnEmbed_nNorm, intGToFinsupp_mnEmbed_mul, intGToFinsupp_mnEmbed_mul]
  exact idealJMN.add_mem (idealJMN.mul_mem_right _ (idealJMN_def ▸ Ideal.subset_span
    (Set.mem_insert _ _))) (idealJMN.mul_mem_right _ (idealJMN_def ▸ Ideal.subset_span (by simp)))

/-- Additive direct-sum decomposition `\eqref{eq:Lambda-coefficients}`: `Λ ≃+ (H →₀ K)`. -/
noncomputable def lambdaAddEquivFinsupp : LambdaRing r ≃+ (HGroup r →₀ CyclotomicQuotRing) :=
  let qF := Finsupp.mapRange.addMonoidHom (Ideal.Quotient.mk idealJMN : _ →+ CyclotomicQuotRing)
  let fwd : LambdaRing r →+ (HGroup r →₀ CyclotomicQuotRing) :=
    QuotientAddGroup.lift (idealJ r).toAddSubgroup (qF.comp (intGToFinsupp r)) fun _ ha ↦ by
      ext h; exact Ideal.Quotient.eq_zero_iff_mem.mpr (intGToFinsupp_mem_idealJMN r ha h)
  let bwdPiece (h : HGroup r) : CyclotomicQuotRing →+ LambdaRing r :=
    (AddMonoidHom.mulRight (Ideal.Quotient.mk (idealJ r) (single (sectionHHom r h) 1))).comp
      (cyclotomicToLambdaHom r).toAddMonoidHom
  let bwd : (HGroup r →₀ CyclotomicQuotRing) →+ LambdaRing r := Finsupp.liftAddHom bwdPiece
  ⟨⟨fwd, bwd, fun x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; induction a using induction_linear with
      | zero => simp | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
      | single g c =>
        change bwd (qF (intGToFinsupp r (single g c))) = _
        simp only [qF, bwd, bwdPiece, intGToFinsupp_single, Finsupp.mapRange.addMonoidHom_apply,
          Finsupp.mapRange_single (hf := map_zero _), Finsupp.liftAddHom_apply_single,
          AddMonoidHom.comp_apply, AddMonoidHom.mulRight_apply, RingHom.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_ofClass, cyclotomicToLambdaHom_mk, ← map_mul, mapDomainRingHom_apply,
          mapDomain_single, single_mul_single, mul_one, verbekenGroup_decompose],
    fun f ↦ by
      induction f using Finsupp.induction_linear with
      | zero => simp | add _ _ ha hb => rw [map_add, map_add, ha, hb]
      | single h k =>
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective k
        change fwd (bwd (Finsupp.single h (Ideal.Quotient.mk idealJMN u))) = _
        simp only [bwd, bwdPiece, Finsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply,
          AddMonoidHom.mulRight_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
          cyclotomicToLambdaHom_mk, ← map_mul]
        change qF (intGToFinsupp r _) = _; rw [intGToFinsupp_mnEmbed_mul_section]; dsimp only [qF]
        rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single (hf := map_zero _)]
        rfl⟩, fwd.map_add'⟩
/-- The coefficient embedding `cyclotomicToLambdaHom r : K →+* Λ` is injective. -/
theorem cyclotomicToLambdaHom_injective : Function.Injective (cyclotomicToLambdaHom r) := by
  rw [injective_iff_map_eq_zero]; intro k hk; obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective k
  rw [cyclotomicToLambdaHom_mk, Ideal.Quotient.eq_zero_iff_mem] at hk
  have h1 := intGToFinsupp_mnEmbed_mul_section r u 1
  rw [show sectionHHom r 1 = 1 from map_one _, ← one_def, mul_one] at h1
  have h0 := intGToFinsupp_mem_idealJMN r hk 1
  rw [h1, Finsupp.single_eq_same] at h0; exact Ideal.Quotient.eq_zero_iff_mem.mpr h0
/-- `LambdaRing r` is additively torsion-free. -/
instance instIsAddTorsionFreeLambdaRing : IsAddTorsionFree (LambdaRing r) :=
  Function.Injective.isAddTorsionFree (lambdaAddEquivFinsupp r).toAddMonoidHom
    (lambdaAddEquivFinsupp r).injective

/-! ### 2. Rational Elements `u, v`, Sign Automorphisms `ε_u, ε_v, ε_uv`, and `σ` on `ℚΛ` -/
/-- Element `u = m - m⁻¹` in `Λ`. -/
noncomputable def uElem : LambdaRing r :=
  Ideal.Quotient.mk (idealJ r) (single (mElem r) 1 - single (mElem r)⁻¹ 1)
theorem uElem_def :
    uElem r = Ideal.Quotient.mk (idealJ r) (single (mElem r) 1 - single (mElem r)⁻¹ 1) := by rfl
/-- Element `v = n - n⁻¹` in `Λ`. -/
noncomputable def vElem : LambdaRing r :=
  Ideal.Quotient.mk (idealJ r) (single (nElem r) 1 - single (nElem r)⁻¹ 1)
theorem vElem_def :
    vElem r = Ideal.Quotient.mk (idealJ r) (single (nElem r) 1 - single (nElem r)⁻¹ 1) := by rfl
/-- Rational element `u = m - m⁻¹` in `ℚ[G_r]`. -/
noncomputable def uElemRat : MonoidAlgebra ℚ (VerbekenGroup r) :=
  single (mElem r) 1 - single (mElem r)⁻¹ 1
theorem uElemRat_def : uElemRat r = single (mElem r) 1 - single (mElem r)⁻¹ 1 := by rfl
/-- Rational element `v = n - n⁻¹` in `ℚ[G_r]`. -/
noncomputable def vElemRat : MonoidAlgebra ℚ (VerbekenGroup r) :=
  single (nElem r) 1 - single (nElem r)⁻¹ 1
theorem vElemRat_def : vElemRat r = single (nElem r) 1 - single (nElem r)⁻¹ 1 := by rfl
private lemma aeval_ratNorm (g : VerbekenGroup r) {d k c : ℕ} (hd : g ^ d = 1)
    (S : Subgroup (MGroup × NGroup)) [Fintype S]
    (hS : subgroupNorm ℤ S = ∑ i : Fin d, single ((mnGen ^ k) ^ i.1) 1)
    (hgk : mnEmbed r (mnGen ^ k) = g ^ c) (e : MonoidAlgebra ℚ (VerbekenGroup r))
    (he : intToRatRingHom (VerbekenGroup r) (mapDomainRingHom ℤ (mnEmbed r) (subgroupNorm ℤ S)) =
      (d : ℚ) • e) (p q : ℚ[X])
    (hpq : p - ((d : ℚ[X]) - ∑ i : Fin d, X ^ (c * i.1)) = (X ^ d - 1) * q) :
    aeval (single g (1 : ℚ)) p = (d : ℚ) • (1 - e) := by
  let φ : ℚ[X] →ₐ[ℚ] MonoidAlgebra ℚ (VerbekenGroup r) := aeval (single g (1 : ℚ))
  have hX (n : ℕ) : φ (X ^ n) = single (g ^ n) (1 : ℚ) := by simp [φ, single_pow]
  have h0 := congrArg φ hpq; simp only [map_sub, map_mul] at h0
  rw [hX, map_one, hd, ← one_def, sub_self, zero_mul, sub_eq_zero] at h0
  refine h0.trans ?_; rw [map_natCast, map_sum, smul_sub, Algebra.smul_def, mul_one, map_natCast,
    ← he, hS, map_sum]
  simp [mapDomainRingHom_apply, mapDomain_single, intToRatRingHom_single, map_pow, hgk, hX,
    pow_mul]
private lemma uElemRat_mul_inv_eq :
    let uInv := (1 / 5 : ℚ) • (uElemRat r * (single (mElem r) 1 + single (mElem r)⁻¹ 1 - 2))
    uElemRat r * uInv = 1 - ratEM r ∧ uInv * uElemRat r = 1 - ratEM r := by
  let φ : ℚ[X] →ₐ[ℚ] MonoidAlgebra ℚ (VerbekenGroup r) := aeval (single (mElem r) (1 : ℚ))
  have hmi : (mElem r)⁻¹ = mElem r ^ 4 :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ', mElem_pow_five])
  have hu : φ (X - X ^ 4) = uElemRat r := by simp [φ, single_pow, ← hmi, uElemRat_def]
  have hu2 : φ (X + X ^ 4 - 2) = single (mElem r) 1 + single (mElem r)⁻¹ 1 - 2 := by
    simp [φ, single_pow, ← hmi, map_ofNat]
  have h1 := congrArg ((1 / 5 : ℚ) • ·) (aeval_ratNorm r (mElem r) (mElem_pow_five r)
    mMNSubgroup subgroupNorm_mMN_eq (by rw [show mnGen ^ 3 = (mnGen ^ 6) ^ 3 by
      rw [mnGen_def, mGen_def, nGen_def]; decide, map_pow, map_pow, ← xElem_eq_mnEmbed,
      xElem_pow_six]) (ratEM r) (by rw [mapDomainRingHom_mnEmbed_mNorm,
        intToRatRingHom_subgroupNorm_m]; norm_num) ((X - X ^ 4) * ((X - X ^ 4) * (X + X ^ 4 - 2)))
    (2 * X ^ 7 - 2 * X ^ 3 + 2 * X ^ 2 + 4) (by simp [Fin.sum_univ_five]; ring))
  rw [smul_smul, show (1 / 5 : ℚ) * ((5 : ℕ) : ℚ) = 1 by norm_num, one_smul, map_mul, map_mul,
    hu, hu2] at h1
  have hc : uElemRat r * (uElemRat r * (single (mElem r) 1 + single (mElem r)⁻¹ 1 - 2)) =
      (uElemRat r * (single (mElem r) 1 + single (mElem r)⁻¹ 1 - 2)) * uElemRat r := by
    rw [← hu, ← hu2, ← map_mul, ← map_mul, ← map_mul, mul_comm (X - X ^ 4)]
  exact ⟨(mul_smul_comm ..).trans h1, (smul_mul_assoc ..).trans ((congrArg _ hc.symm).trans h1)⟩
private lemma vElemRat_mul_inv_eq :
    let vInv := (-(1 / 3 : ℚ)) • vElemRat r
    vElemRat r * vInv = 1 - ratEN r ∧ vInv * vElemRat r = 1 - ratEN r := by
  let φ : ℚ[X] →ₐ[ℚ] MonoidAlgebra ℚ (VerbekenGroup r) := aeval (single (nElem r) (1 : ℚ))
  have hni : (nElem r)⁻¹ = nElem r ^ 2 :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ', nElem_pow_three])
  have hv : φ (X - X ^ 2) = vElemRat r := by simp [φ, single_pow, ← hni, vElemRat_def]
  have h1 := aeval_ratNorm r (nElem r) (nElem_pow_three r) nMNSubgroup subgroupNorm_nMN_eq
    (by rw [show mnGen ^ 5 = (mnGen ^ 10) ^ 2 by rw [mnGen_def, mGen_def, nGen_def]; decide,
      map_pow, map_pow, ← xElem_eq_mnEmbed, xElem_pow_ten]) (ratEN r)
    (by rw [mapDomainRingHom_mnEmbed_nNorm, intToRatRingHom_subgroupNorm_n]; norm_num)
    (-(X - X ^ 2) * (X - X ^ 2)) 2 (by simp [Fin.sum_univ_three]; ring)
  rw [map_mul, map_neg, hv] at h1
  have hs : (-(1 / 3 : ℚ)) • (vElemRat r * vElemRat r) = 1 - ratEN r := by
    rw [neg_smul, ← smul_neg, ← neg_mul, h1, smul_smul]; norm_num
  exact ⟨(mul_smul_comm ..).trans hs, (smul_mul_assoc ..).trans hs⟩
end

private lemma complement_unit_mul {R : Type*} [Ring R] {e : R} (hc : e ∈ Set.center R)
    (he : e * e = e) {a b : R} (hab : a * b = 1 - e) :
    (e + (1 - e) * a) * (e + (1 - e) * b) = 1 := by
  have h1 : (1 - e) * (1 - e) = 1 - e := by simp [sub_mul, mul_sub, he]
  calc (e + (1 - e) * a) * (e + (1 - e) * b)
    _ = e * e + e * (1 - e) * b + (1 - e) * (a * e) + (1 - e) * (a * (1 - e)) * b := by
        noncomm_ring
    _ = e + (1 - e) * (e * a) + (1 - e) * ((1 - e) * a) * b := by
        rw [he, show e * (1 - e) = 0 by rw [mul_sub, mul_one, he, sub_self], zero_mul, add_zero,
          _root_.Semigroup.mem_center_iff.mp hc a,
          _root_.Semigroup.mem_center_iff.mp (sub_mem_center Set.one_mem_center hc) a]
    _ = e + (1 - e) * e * a + (1 - e) * (1 - e) * (a * b) := by noncomm_ring
    _ = 1 := by
        rw [show (1 - e) * e = 0 by rw [sub_mul, one_mul, he, sub_self], zero_mul, h1, hab, h1,
          add_zero, add_sub_cancel]

section
variable (r : ℕ)
/-- Rational unit `e_M + (1 - e_M)(m - m⁻¹)` in `(ℚ[G_r])ˣ`. -/
noncomputable def uUnitRat : (MonoidAlgebra ℚ (VerbekenGroup r))ˣ :=
  ⟨ratEM r + (1 - ratEM r) * uElemRat r, ratEM r + (1 - ratEM r) *
      ((1 / 5 : ℚ) • (uElemRat r * (single (mElem r) 1 + single (mElem r)⁻¹ 1 - 2))),
    complement_unit_mul (ratEM_mem_center r) (ratEM_mul_self r) (uElemRat_mul_inv_eq r).1,
    complement_unit_mul (ratEM_mem_center r) (ratEM_mul_self r) (uElemRat_mul_inv_eq r).2⟩
/-- Rational unit `e_N + (1 - e_N)(n - n⁻¹)` in `(ℚ[G_r])ˣ`. -/
noncomputable def vUnitRat : (MonoidAlgebra ℚ (VerbekenGroup r))ˣ :=
  ⟨ratEN r + (1 - ratEN r) * vElemRat r, ratEN r + (1 - ratEN r) * ((-(1 / 3 : ℚ)) • vElemRat r),
    complement_unit_mul (ratEN_mem_center r) (ratEN_mul_self r) (vElemRat_mul_inv_eq r).1,
    complement_unit_mul (ratEN_mem_center r) (ratEN_mul_self r) (vElemRat_mul_inv_eq r).2⟩
@[simp] theorem uUnitRat_val : (uUnitRat r : MonoidAlgebra ℚ (VerbekenGroup r)) =
    ratEM r + (1 - ratEM r) * uElemRat r := by rfl
@[simp] theorem vUnitRat_val : (vUnitRat r : MonoidAlgebra ℚ (VerbekenGroup r)) =
    ratEN r + (1 - ratEN r) * vElemRat r := by rfl
private noncomputable def qIntGToQLambdaAlgHom :
    MonoidAlgebra ℚ (VerbekenGroup r) →ₐ[ℚ] (ℚ ⊗[ℤ] LambdaRing r) :=
  MonoidAlgebra.lift ℚ (ℚ ⊗[ℤ] LambdaRing r) (VerbekenGroup r)
    ((Ring.ratInclude (LambdaRing r) : LambdaRing r →* _).comp
      ((Ideal.Quotient.mk (idealJ r) : IntG r →* _).comp (of ℤ (VerbekenGroup r))))
/-- Canonical `ℚ`-algebra projection `ℚ[G_r] →+* ℚ ⊗[ℤ] Λ`. -/
noncomputable def qIntGToQLambda : MonoidAlgebra ℚ (VerbekenGroup r) →+* (ℚ ⊗[ℤ] LambdaRing r) :=
  (qIntGToQLambdaAlgHom r).toRingHom
@[simp] theorem qIntGToQLambda_single (g : VerbekenGroup r) (q : ℚ) :
    qIntGToQLambda r (single g q) = q ⊗ₜ[ℤ] Ideal.Quotient.mk (idealJ r) (single g 1) := by
  change qIntGToQLambdaAlgHom r (single g q) = _
  rw [qIntGToQLambdaAlgHom, lift_single]; simp [Ring.ratInclude_apply, TensorProduct.smul_tmul']
/-- Compatibility of `qIntGToQLambda r` with `intToRatRingHom`. -/
theorem qIntGToQLambda_intToRat (a : IntG r) :
    qIntGToQLambda r (intToRatRingHom (VerbekenGroup r) a) =
      Ring.ratInclude (LambdaRing r) (Ideal.Quotient.mk (idealJ r) a) := by
  induction a using induction_linear with
  | zero => simp | add _ _ ha hb => simp only [map_add, ha, hb]
  | single g c => rw [intToRatRingHom_single, qIntGToQLambda_single, ← show (c : ℤ) •
      (single g (1 : ℤ) : IntG r) = single g c by simp, map_zsmul, map_zsmul,
      Ring.ratInclude_apply, TensorProduct.smul_tmul', zsmul_eq_mul, mul_one]
private lemma qIntGToQLambda_ratNorm_zero {d : ℚ} (hd : d ≠ 0)
    {e : MonoidAlgebra ℚ (VerbekenGroup r)} {n : IntG r} (hn : n ∈ idealJ r)
    (he : intToRatRingHom (VerbekenGroup r) n = d • e) : qIntGToQLambda r e = 0 := by
  have h := (congrArg (qIntGToQLambda r) he).symm
  rw [qIntGToQLambda_intToRat, Ideal.Quotient.eq_zero_iff_mem.mpr hn, map_zero] at h
  change (qIntGToQLambdaAlgHom r) (d • e) = 0 at h; rw [map_smul] at h
  have hz := congrArg (d⁻¹ • ·) h; rwa [smul_zero, smul_smul, inv_mul_cancel₀ hd, one_smul] at hz
@[simp] theorem qIntGToQLambda_ratEM : qIntGToQLambda r (ratEM r) = 0 :=
  qIntGToQLambda_ratNorm_zero r (by norm_num)
    (idealJ_def r ▸ Ideal.subset_span (Set.mem_insert _ _)) (intToRatRingHom_subgroupNorm_m r)
@[simp] theorem qIntGToQLambda_ratEN : qIntGToQLambda r (ratEN r) = 0 :=
  qIntGToQLambda_ratNorm_zero r (by norm_num) (idealJ_def r ▸ Ideal.subset_span (by simp))
    (intToRatRingHom_subgroupNorm_n r)
/-- Image of `uUnitRat r` in `(ℚ ⊗[ℤ] Λ)ˣ`. -/
noncomputable def uUnitQLambda : (ℚ ⊗[ℤ] LambdaRing r)ˣ :=
  Units.map (qIntGToQLambda r : _ →* ℚ ⊗[ℤ] LambdaRing r) (uUnitRat r)
/-- Image of `vUnitRat r` in `(ℚ ⊗[ℤ] Λ)ˣ`. -/
noncomputable def vUnitQLambda : (ℚ ⊗[ℤ] LambdaRing r)ˣ :=
  Units.map (qIntGToQLambda r : _ →* ℚ ⊗[ℤ] LambdaRing r) (vUnitRat r)
private lemma qIntGToQLambda_complement {e : MonoidAlgebra ℚ (VerbekenGroup r)}
    (he : qIntGToQLambda r e = 0) (g : VerbekenGroup r) :
    qIntGToQLambda r (e + (1 - e) * (single g 1 - single g⁻¹ 1)) = Ring.ratInclude (LambdaRing r)
      (Ideal.Quotient.mk (idealJ r) (single g 1 - single g⁻¹ 1)) := by
  rw [map_add, map_mul, map_sub, map_one, he, sub_zero, zero_add, one_mul, map_sub,
    qIntGToQLambda_single, qIntGToQLambda_single, Ring.ratInclude_apply, map_sub,
    TensorProduct.tmul_sub]
/-- Value of `uUnitQLambda r` in `ℚ ⊗[ℤ] Λ`. -/
theorem coe_uUnitQLambda :
    (uUnitQLambda r : ℚ ⊗[ℤ] LambdaRing r) = Ring.ratInclude (LambdaRing r) (uElem r) :=
  qIntGToQLambda_complement r (qIntGToQLambda_ratEM r) (mElem r)
/-- Value of `vUnitQLambda r` in `ℚ ⊗[ℤ] Λ`. -/
theorem coe_vUnitQLambda :
    (vUnitQLambda r : ℚ ⊗[ℤ] LambdaRing r) = Ring.ratInclude (LambdaRing r) (vElem r) :=
  qIntGToQLambda_complement r (qIntGToQLambda_ratEN r) (nElem r)

/-- Sign character `χ_u : G_r →* ℤˣ` (`w ↦ -1, b ↦ 1, c ↦ -1`). -/
def signCharU : VerbekenGroup r →* ℤˣ := (liftFromW (-1 : ℤˣ) 1 (-1) (by decide) (by decide)
  (by decide) (Commute.all _ _) (Commute.all _ _) (Commute.all _ _)).comp
    SemidirectProduct.rightHom
/-- Sign character `χ_v : G_r →* ℤˣ` (`w ↦ -1, b ↦ 1, c ↦ 1`). -/
def signCharV : VerbekenGroup r →* ℤˣ := (liftFromW (-1 : ℤˣ) 1 1 (by decide) (by decide)
  (by decide) (Commute.all _ _) (Commute.all _ _) (Commute.all _ _)).comp
    SemidirectProduct.rightHom
@[simp] theorem signCharU_inl (f : FGroup r) : signCharU r (.inl f) = 1 := by simp [signCharU]
@[simp] theorem signCharV_inl (f : FGroup r) : signCharV r (.inl f) = 1 := by simp [signCharV]
@[simp] theorem signCharU_wElem : signCharU r (wElem r) = -1 := by
  simp [signCharU, wElem_def, liftFromW_wGen]
@[simp] theorem signCharU_bElem : signCharU r (bElem r) = 1 := by
  simp [signCharU, bElem_def, liftFromW_bGen]
@[simp] theorem signCharU_cElem : signCharU r (cElem r) = -1 := by
  simp [signCharU, cElem_def, liftFromW_cGen]
@[simp] theorem signCharV_wElem : signCharV r (wElem r) = -1 := by
  simp [signCharV, wElem_def, liftFromW_wGen]
@[simp] theorem signCharV_bElem : signCharV r (bElem r) = 1 := by
  simp [signCharV, bElem_def, liftFromW_bGen]
@[simp] theorem signCharV_cElem : signCharV r (cElem r) = 1 := by
  simp [signCharV, cElem_def, liftFromW_cGen]
/-- Twisting automorphism `single g c ↦ single g (c * (χ g : ℤ))` of `ℤ[G_r]`. -/
noncomputable def intGTwistEquiv (χ : VerbekenGroup r →* ℤˣ) : IntG r ≃+* IntG r :=
  let φ := (MonoidAlgebra.lift ℤ (IntG r) (VerbekenGroup r)
    { toFun := fun g ↦ single g (χ g : ℤ), map_one' := by simp [one_def]
      map_mul' := fun _ _ ↦ by simp [single_mul_single] }).toRingHom
  have h1 (g : VerbekenGroup r) : φ (single g 1) = single g (χ g : ℤ) := by
    change (MonoidAlgebra.lift ℤ (IntG r) (VerbekenGroup r) _) (single g 1) = _
    rw [lift_single, one_smul]; rfl
  have hinv : φ.comp φ = RingHom.id (IntG r) := MonoidAlgebra.ringHom_ext
    (fun c ↦ by rw [← show (c : ℤ) • (1 : IntG r) = single 1 c by simp [one_def], map_zsmul,
      map_zsmul, map_one, map_one])
    fun g ↦ by
      have hsq : (χ g : ℤ) * (χ g : ℤ) = 1 := by
        rcases Int.units_eq_one_or (χ g) with h | h <;> simp [h]
      simp only [RingHom.comp_apply, RingHom.id_apply, h1]
      rw [← show (χ g : ℤ) • single g (1 : ℤ) = single g (χ g : ℤ) by simp, map_zsmul, h1,
        smul_single, smul_eq_mul, hsq]
  RingEquiv.ofRingHom φ φ hinv hinv
@[simp] theorem intGTwistEquiv_single (χ : VerbekenGroup r →* ℤˣ) (g : VerbekenGroup r) (c : ℤ) :
    intGTwistEquiv r χ (single g c) = single g (c * (χ g : ℤ)) := by
  change (MonoidAlgebra.lift ℤ (IntG r) (VerbekenGroup r) _) (single g c) = _
  rw [lift_single]; simp
@[simp] theorem intGTwistEquiv_symm (χ : VerbekenGroup r →* ℤˣ) :
    (intGTwistEquiv r χ).symm = intGTwistEquiv r χ := by rfl
private noncomputable def liftInvolutiveToLambda (e : IntG r ≃+* IntG r) (he : ∀ x, e (e x) = x)
    (hm : e (subgroupNorm ℤ (mSubgroup r)) = subgroupNorm ℤ (mSubgroup r))
    (hn : e (subgroupNorm ℤ (nSubgroup r)) = subgroupNorm ℤ (nSubgroup r)) :
    LambdaRing r ≃+* LambdaRing r :=
  let h := Ideal.quotientMap (idealJ r) (e : IntG r →+* IntG r) <| by
    rw [idealJ_def, Ideal.span_le]; rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, Ideal.mem_comap, RingEquiv.coe_toRingHom, hm]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [SetLike.mem_coe, Ideal.mem_comap, RingEquiv.coe_toRingHom, hn]
      exact Ideal.subset_span (by simp)
  have hh : h.comp h = RingHom.id (LambdaRing r) := Ideal.Quotient.ringHom_ext <|
    RingHom.ext fun x ↦ by change Ideal.Quotient.mk (idealJ r) (e (e x)) = _; rw [he]; rfl
  RingEquiv.ofRingHom h h hh hh
private lemma intGTwistEquiv_subgroupNorm (χ : VerbekenGroup r →* ℤˣ)
    (S : Subgroup (VerbekenGroup r)) [Fintype S] (hS : ∀ x ∈ S, χ x = 1) :
    intGTwistEquiv r χ (subgroupNorm ℤ S) = subgroupNorm ℤ S := by
  rw [subgroupNorm_def, map_sum]; exact Finset.sum_congr rfl fun g _ ↦ by
    rw [intGTwistEquiv_single, hS g.1 g.2, Units.val_one, mul_one]

/-- Sign automorphism `ε_u ∈ Aut(Λ)` sending `w ↦ -w`, `c ↦ -c`, and fixing `b, m, n, q`. -/
noncomputable def epsU : LambdaRing r ≃+* LambdaRing r :=
  liftInvolutiveToLambda r (intGTwistEquiv r (signCharU r))
    (fun x ↦ (intGTwistEquiv r (signCharU r)).symm_apply_apply x)
    (intGTwistEquiv_subgroupNorm r _ _ fun _ h ↦ by simp [signCharU, (mem_mSubgroup_iff r _).mp h])
    (intGTwistEquiv_subgroupNorm r _ _ fun _ h ↦ by simp [signCharU, (mem_nSubgroup_iff r _).mp h])
/-- Sign automorphism `ε_v ∈ Aut(Λ)` sending `w ↦ -w` and fixing `b, c, m, n, q`. -/
noncomputable def epsV : LambdaRing r ≃+* LambdaRing r :=
  liftInvolutiveToLambda r (intGTwistEquiv r (signCharV r))
    (fun x ↦ (intGTwistEquiv r (signCharV r)).symm_apply_apply x)
    (intGTwistEquiv_subgroupNorm r _ _ fun _ h ↦ by simp [signCharV, (mem_mSubgroup_iff r _).mp h])
    (intGTwistEquiv_subgroupNorm r _ _ fun _ h ↦ by simp [signCharV, (mem_nSubgroup_iff r _).mp h])
/-- Composite sign automorphism `ε_{uv} = ε_u ∘ ε_v ∈ Aut(Λ)`. -/
noncomputable def epsUV : LambdaRing r ≃+* LambdaRing r := (epsV r).trans (epsU r)
/-- Action of `epsU r` on quotient representatives. -/
theorem epsU_mk (a : IntG r) : epsU r (Ideal.Quotient.mk (idealJ r) a) =
    Ideal.Quotient.mk (idealJ r) (intGTwistEquiv r (signCharU r) a) := by rfl
/-- Action of `epsV r` on quotient representatives. -/
theorem epsV_mk (a : IntG r) : epsV r (Ideal.Quotient.mk (idealJ r) a) =
    Ideal.Quotient.mk (idealJ r) (intGTwistEquiv r (signCharV r) a) := by rfl
/-- Action of `epsUV r` on quotient representatives. -/
theorem epsUV_mk (a : IntG r) : epsUV r (Ideal.Quotient.mk (idealJ r) a) =
    epsU r (epsV r (Ideal.Quotient.mk (idealJ r) a)) := by rfl
@[simp] theorem epsU_symm : (epsU r).symm = epsU r := by rfl
@[simp] theorem epsV_symm : (epsV r).symm = epsV r := by rfl
/-- `epsU r` and `epsV r` commute on `LambdaRing r`. -/
theorem epsU_epsV (x : LambdaRing r) : epsU r (epsV r x) = epsV r (epsU r x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction a using induction_linear with
  | zero => simp | add _ _ ha hb => simp only [map_add, ha, hb]
  | single g c => simp [epsU_mk, epsV_mk, mul_right_comm]
@[simp] theorem epsUV_symm : (epsUV r).symm = epsUV r := by ext x; simp [epsUV, epsU_epsV]
@[simp] theorem epsU_mElem : epsU r (Ideal.Quotient.mk (idealJ r) (single (mElem r) 1)) =
    Ideal.Quotient.mk (idealJ r) (single (mElem r) 1) := by rw [epsU_mk, mElem_def]; simp
@[simp] theorem epsU_nElem : epsU r (Ideal.Quotient.mk (idealJ r) (single (nElem r) 1)) =
    Ideal.Quotient.mk (idealJ r) (single (nElem r) 1) := by rw [epsU_mk, nElem_def]; simp
@[simp] theorem epsU_qElem : epsU r (Ideal.Quotient.mk (idealJ r) (single (qElem r) 1)) =
    Ideal.Quotient.mk (idealJ r) (single (qElem r) 1) := by rw [epsU_mk, qElem_def]; simp
@[simp] theorem epsU_wElem : epsU r (Ideal.Quotient.mk (idealJ r) (single (wElem r) 1)) =
    -Ideal.Quotient.mk (idealJ r) (single (wElem r) 1) := by simp [epsU_mk, single_neg]
@[simp] theorem epsU_bElem : epsU r (Ideal.Quotient.mk (idealJ r) (single (bElem r) 1)) =
    Ideal.Quotient.mk (idealJ r) (single (bElem r) 1) := by rw [epsU_mk]; simp
@[simp] theorem epsU_cElem : epsU r (Ideal.Quotient.mk (idealJ r) (single (cElem r) 1)) =
    -Ideal.Quotient.mk (idealJ r) (single (cElem r) 1) := by simp [epsU_mk, single_neg]
@[simp] theorem epsU_zElem : epsU r (Ideal.Quotient.mk (idealJ r) (single (zElem r) 1)) =
    Ideal.Quotient.mk (idealJ r) (single (zElem r) 1) := by
  rw [epsU_mk, intGTwistEquiv_single, ← wElem_pow_four, map_pow, signCharU_wElem]; simp
@[simp] theorem epsV_mElem : epsV r (Ideal.Quotient.mk (idealJ r) (single (mElem r) 1)) =
    Ideal.Quotient.mk (idealJ r) (single (mElem r) 1) := by rw [epsV_mk, mElem_def]; simp
@[simp] theorem epsV_nElem : epsV r (Ideal.Quotient.mk (idealJ r) (single (nElem r) 1)) =
    Ideal.Quotient.mk (idealJ r) (single (nElem r) 1) := by rw [epsV_mk, nElem_def]; simp
@[simp] theorem epsV_qElem : epsV r (Ideal.Quotient.mk (idealJ r) (single (qElem r) 1)) =
    Ideal.Quotient.mk (idealJ r) (single (qElem r) 1) := by rw [epsV_mk, qElem_def]; simp
@[simp] theorem epsV_wElem : epsV r (Ideal.Quotient.mk (idealJ r) (single (wElem r) 1)) =
    -Ideal.Quotient.mk (idealJ r) (single (wElem r) 1) := by simp [epsV_mk, single_neg]
@[simp] theorem epsV_bElem : epsV r (Ideal.Quotient.mk (idealJ r) (single (bElem r) 1)) =
    Ideal.Quotient.mk (idealJ r) (single (bElem r) 1) := by rw [epsV_mk]; simp
@[simp] theorem epsV_cElem : epsV r (Ideal.Quotient.mk (idealJ r) (single (cElem r) 1)) =
    Ideal.Quotient.mk (idealJ r) (single (cElem r) 1) := by rw [epsV_mk]; simp
@[simp] theorem epsV_zElem : epsV r (Ideal.Quotient.mk (idealJ r) (single (zElem r) 1)) =
    Ideal.Quotient.mk (idealJ r) (single (zElem r) 1) := by
  rw [epsV_mk, intGTwistEquiv_single, ← wElem_pow_four, map_pow, signCharV_wElem]; simp
@[simp] theorem epsUV_mElem : epsUV r (Ideal.Quotient.mk (idealJ r) (single (mElem r) 1)) =
    Ideal.Quotient.mk (idealJ r) (single (mElem r) 1) := by rw [epsUV_mk]; simp
@[simp] theorem epsUV_nElem : epsUV r (Ideal.Quotient.mk (idealJ r) (single (nElem r) 1)) =
    Ideal.Quotient.mk (idealJ r) (single (nElem r) 1) := by rw [epsUV_mk]; simp
@[simp] theorem epsUV_qElem : epsUV r (Ideal.Quotient.mk (idealJ r) (single (qElem r) 1)) =
    Ideal.Quotient.mk (idealJ r) (single (qElem r) 1) := by rw [epsUV_mk]; simp
@[simp] theorem epsUV_wElem : epsUV r (Ideal.Quotient.mk (idealJ r) (single (wElem r) 1)) =
    Ideal.Quotient.mk (idealJ r) (single (wElem r) 1) := by rw [epsUV_mk]; simp
@[simp] theorem epsUV_bElem : epsUV r (Ideal.Quotient.mk (idealJ r) (single (bElem r) 1)) =
    Ideal.Quotient.mk (idealJ r) (single (bElem r) 1) := by rw [epsUV_mk]; simp
@[simp] theorem epsUV_cElem : epsUV r (Ideal.Quotient.mk (idealJ r) (single (cElem r) 1)) =
    -Ideal.Quotient.mk (idealJ r) (single (cElem r) 1) := by rw [epsUV_mk]; simp
@[simp] theorem epsUV_zElem : epsUV r (Ideal.Quotient.mk (idealJ r) (single (zElem r) 1)) =
    Ideal.Quotient.mk (idealJ r) (single (zElem r) 1) := by rw [epsUV_mk]; simp

/-- `ε_v ≡ id (mod 2Λ)`: for every `x : Λ`, `ε_v x - x ∈ 2Λ`. -/
theorem epsV_sub_self_two_mul (x : LambdaRing r) : ∃ d : LambdaRing r, epsV r x - x = 2 * d := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨d, hd⟩ : ∃ d : IntG r, intGTwistEquiv r (signCharV r) a - a = 2 * d := by
    induction a using induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add _ _ ha hb => obtain ⟨da, hda⟩ := ha; obtain ⟨db, hdb⟩ := hb
                       exact ⟨da + db, by rw [map_add, mul_add, ← hda, ← hdb]; abel⟩
    | single g c => rcases Int.units_eq_one_or (signCharV r g) with h | h
                    · exact ⟨0, by simp [h]⟩
                    · exact ⟨-single g c, by simp [h, sub_eq_add_neg, ← single_neg, ← two_mul]⟩
  exact ⟨Ideal.Quotient.mk (idealJ r) d, by rw [epsV_mk, ← map_sub, hd, map_mul, map_ofNat]⟩
private lemma intGTwist_signCharV_mem_boundary (S₁ S₂ : Subgroup (VerbekenGroup r)) [Fintype S₂]
    (k : ℕ) (h1 : ∀ g ∈ S₁, g.right = 1) (h2 : ∀ g ∈ S₂, g.right = 1) {a : IntG r}
    (ha : a ∈ leftSubgroupAugIdeal ℤ S₁ ⊔ Ideal.span {subgroupNorm ℤ S₂} ⊔
      Ideal.span {(k : IntG r)}) :
    intGTwistEquiv r (signCharV r) a ∈ leftSubgroupAugIdeal ℤ S₁ ⊔
      Ideal.span {subgroupNorm ℤ S₂} ⊔ Ideal.span {(k : IntG r)} := by
  let I := leftSubgroupAugIdeal ℤ S₁ ⊔ Ideal.span {subgroupNorm ℤ S₂} ⊔ Ideal.span {(k : IntG r)}
  have hsv : ∀ {S : Subgroup (VerbekenGroup r)}, (∀ g ∈ S, g.right = 1) →
      ∀ g ∈ S, signCharV r g = 1 := fun hS g hg ↦ by
    rw [signCharV, MonoidHom.comp_apply, SemidirectProduct.rightHom_eq_right, hS g hg, map_one]
  refine (sup_le (sup_le ?_ ?_) ?_ :
      I ≤ Ideal.comap (intGTwistEquiv r (signCharV r) : _ →+* _) I) ha
  · rw [leftSubgroupAugIdeal_def, Ideal.span_le]; rintro _ ⟨g, hg, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap, RingEquiv.coe_toRingHom, map_sub, map_one,
      intGTwistEquiv_single, hsv h1 g hg, Units.val_one, mul_one]
    exact Ideal.mem_sup_left (Ideal.mem_sup_left (single_sub_one_mem_leftSubgroupAugIdeal hg))
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    simp [I, intGTwistEquiv_subgroupNorm r _ S₂ (hsv h2), Ideal.mem_sup_left, Ideal.mem_sup_right]
  · rw [Ideal.span_le, Set.singleton_subset_iff]; simp [I, Ideal.mem_sup_right]
/-- `intGTwistEquiv r (signCharV r)` stabilizes `idealK3 r`. -/
theorem intGTwistEquiv_signCharV_mem_idealK3 {a : IntG r} (ha : a ∈ idealK3 r) :
    intGTwistEquiv r (signCharV r) a ∈ idealK3 r := by
  rw [idealK3_def, idealIM_def] at ha ⊢
  exact intGTwist_signCharV_mem_boundary r (mSubgroup r) (nSubgroup r) 5
    (fun _ hx ↦ ((mem_mSubgroup_iff r _).mp hx).2.2)
    (fun _ hx ↦ ((mem_nSubgroup_iff r _).mp hx).2.2) ha
/-- `intGTwistEquiv r (signCharV r)` stabilizes `idealK5 r`. -/
theorem intGTwistEquiv_signCharV_mem_idealK5 {a : IntG r} (ha : a ∈ idealK5 r) :
    intGTwistEquiv r (signCharV r) a ∈ idealK5 r := by
  rw [idealK5_def, idealIN_def] at ha ⊢
  exact intGTwist_signCharV_mem_boundary r (nSubgroup r) (mSubgroup r) 3
    (fun _ hx ↦ ((mem_nSubgroup_iff r _).mp hx).2.2)
    (fun _ hx ↦ ((mem_mSubgroup_iff r _).mp hx).2.2) ha
end

/-- Scalar extension of an automorphism `α : R ≃+* R` to `(ℚ ⊗[ℤ] R) ≃+* (ℚ ⊗[ℤ] R)`. -/
noncomputable def qLambdaAut {R : Type*} [Ring R] (α : R ≃+* R) : (ℚ ⊗[ℤ] R) ≃+* (ℚ ⊗[ℤ] R) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ)
    { α with commutes' := fun _ ↦ by simp }).toRingEquiv
@[simp] theorem qLambdaAut_tmul {R : Type*} [Ring R] (α : R ≃+* R) (q : ℚ) (x : R) :
    qLambdaAut α (q ⊗ₜ[ℤ] x) = q ⊗ₜ[ℤ] (α x) := by rfl
/-- `qLambdaAut α` intertwines with `Ring.ratInclude R`. -/
theorem qLambdaAut_ratInclude {R : Type*} [Ring R] (α : R ≃+* R) (x : R) :
    qLambdaAut α (Ring.ratInclude R x) = Ring.ratInclude R (α x) := by
  rw [Ring.ratInclude_apply, Ring.ratInclude_apply, qLambdaAut_tmul]
@[simp] theorem qLambdaAut_smul {R : Type*} [Ring R] (α : R ≃+* R) (q : ℚ) (x : ℚ ⊗[ℤ] R) :
    qLambdaAut α (q • x) = q • qLambdaAut α x := by
  refine TensorProduct.inductionOn x (fun r y ↦ ?_)
    (fun _ _ ha hb ↦ by rw [smul_add, map_add, map_add, smul_add, ha, hb])
  rw [TensorProduct.smul_tmul', qLambdaAut_tmul, qLambdaAut_tmul, TensorProduct.smul_tmul']

section
variable (r : ℕ)
private lemma qLambda_add_eq_of_single
    (f₁ f₂ : (ℚ ⊗[ℤ] LambdaRing r) →+ (ℚ ⊗[ℤ] LambdaRing r))
    (hq : ∀ (q : ℚ) x, f₁ (q • x) = q • f₁ x ∧ f₂ (q • x) = q • f₂ x)
    (hg : ∀ g : VerbekenGroup r,
      f₁ (Ring.ratInclude (LambdaRing r) (Ideal.Quotient.mk (idealJ r) (single g 1))) =
        f₂ (Ring.ratInclude (LambdaRing r) (Ideal.Quotient.mk (idealJ r) (single g 1))))
    (x : ℚ ⊗[ℤ] LambdaRing r) : f₁ x = f₂ x := by
  refine TensorProduct.inductionOn x (fun q y ↦ ?_)
    (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
  rw [show q ⊗ₜ[ℤ] y = q • ((1 : ℚ) ⊗ₜ[ℤ] y) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], (hq q _).1, (hq q _).2]
  congr 1; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction a using induction_linear with
  | zero => simp | add _ _ ha hb => rw [map_add, TensorProduct.tmul_add, map_add, map_add, ha, hb]
  | single g c => rw [← show (c : ℤ) • (single g (1 : ℤ) : IntG r) = single g c by simp,
      map_zsmul, TensorProduct.tmul_smul, map_zsmul, map_zsmul, ← Ring.ratInclude_apply, hg g]
private lemma signCharU_normalForm (f : FGroup r) (i : Fin 8) (j k : Fin 2) :
    signCharU r ⟨f, wGen ^ (i : ℕ) * bGen ^ (j : ℕ) * cGen ^ (k : ℕ)⟩ =
      (-1 : ℤˣ) ^ ((i : ℕ) + (k : ℕ)) := by
  rw [signCharU, MonoidHom.comp_apply, SemidirectProduct.rightHom_eq_right]
  simp [liftFromW_wGen, liftFromW_bGen, liftFromW_cGen, pow_add]
private lemma signCharV_normalForm (f : FGroup r) (i : Fin 8) (j k : Fin 2) :
    signCharV r ⟨f, wGen ^ (i : ℕ) * bGen ^ (j : ℕ) * cGen ^ (k : ℕ)⟩ = (-1 : ℤˣ) ^ (i : ℕ) := by
  rw [signCharV, MonoidHom.comp_apply, SemidirectProduct.rightHom_eq_right]
  simp [liftFromW_wGen, liftFromW_bGen, liftFromW_cGen]
private lemma conj_on_qLambda_of_elem (u : (ℚ ⊗[ℤ] LambdaRing r)ˣ)
    (χ : VerbekenGroup r →* ℤˣ) (α : LambdaRing r ≃+* LambdaRing r) (e : VerbekenGroup r)
    (hu : (u : ℚ ⊗[ℤ] LambdaRing r) =
      Ring.ratInclude (LambdaRing r) (Ideal.Quotient.mk (idealJ r) (single e 1 - single e⁻¹ 1)))
    (hα : ∀ g, α (Ideal.Quotient.mk (idealJ r) (single g 1)) =
      Ideal.Quotient.mk (idealJ r) (single g (χ g : ℤ)))
    (hge : ∀ g : VerbekenGroup r, g * e * g⁻¹ = if χ g = 1 then e else e⁻¹) :
    (RingEquiv.conj u).symm = qLambdaAut α := by
  apply RingEquiv.toRingHom_injective; apply RingHom.ext; intro z
  refine qLambda_add_eq_of_single r (RingEquiv.conj u).symm.toRingHom.toAddMonoidHom
    (qLambdaAut α).toRingHom.toAddMonoidHom
    (fun q y ↦ ⟨by simp [RingEquiv.conj_symm_apply], by simp⟩) (fun g ↦ ?_) z
  have hel : single g (1 : ℤ) * (single e 1 - single e⁻¹ 1) =
      (χ g : ℤ) • ((single e 1 - single e⁻¹ 1) * single g 1) := by
    have hm (a : VerbekenGroup r) :
        single g (1 : ℤ) * single a 1 = single (g * a * g⁻¹) 1 * single g 1 := by
      simp [single_mul_single]
    rcases Int.units_eq_one_or (χ g) with hχ | hχ <;>
      simp [hχ, mul_sub, sub_mul, hm, hge g, show g * e⁻¹ * g⁻¹ = (g * e * g⁻¹)⁻¹ by group,
        neg_sub]
  have hmul : Ring.ratInclude (LambdaRing r) (Ideal.Quotient.mk (idealJ r) (single g 1)) *
      (u : ℚ ⊗[ℤ] LambdaRing r) = (χ g : ℤ) • ((u : _) *
        Ring.ratInclude (LambdaRing r) (Ideal.Quotient.mk (idealJ r) (single g 1))) := by
    rw [hu]; conv_rhs => rw [← map_mul, ← map_mul, ← map_zsmul, ← map_zsmul]
    rw [← map_mul, ← map_mul]
    exact congrArg (Ring.ratInclude _ ∘ Ideal.Quotient.mk (idealJ r)) hel
  change (RingEquiv.conj u).symm _ = qLambdaAut α _
  rw [RingEquiv.conj_symm_apply, qLambdaAut_ratInclude, hα, mul_assoc, hmul, mul_smul_comm,
    ← mul_assoc, Units.inv_mul, one_mul, ← map_zsmul, ← map_zsmul, smul_single, smul_eq_mul,
    mul_one]
private lemma conj_inl_normalForm (f : FGroup r) (g : VerbekenGroup r) :
    ∃ (i : Fin 8) (j k : Fin 2),
      g = ⟨g.left, wGen ^ (i : ℕ) * bGen ^ (j : ℕ) * cGen ^ (k : ℕ)⟩ ∧
      g * SemidirectProduct.inl f * g⁻¹ = SemidirectProduct.inl
        (fAction r (wGen ^ (i : ℕ) * bGen ^ (j : ℕ) * cGen ^ (k : ℕ)) f) := by
  obtain ⟨i, j, k, hk⟩ := exists_wNormalForm g.right
  refine ⟨i, j, k, by ext <;> simp [hk], ?_⟩; rw [mul_inv_eq_iff_eq_mul]; ext <;>
    simp [hk, mul_comm g.left.1, mul_comm g.left.2.1, mul_comm g.left.2.2]
private lemma signChar_ite_inv (s : ℕ) (a : FGroup r) :
    SemidirectProduct.inl (if Even s then a else a⁻¹ : FGroup r) =
      if ((-1 : ℤˣ) ^ s) = 1 then SemidirectProduct.inl a
      else (SemidirectProduct.inl a : VerbekenGroup r)⁻¹ := by
  rcases Nat.even_or_odd s with h | h
  · simp [h, h.neg_one_pow]
  · have h1 : (-1 : ℤˣ) ^ s ≠ 1 := by rw [h.neg_one_pow]; decide
    simp [Nat.not_even_iff_odd.mpr h, h1]
/-- Conjugation by `uUnitQLambda r` equals `qLambdaAut (epsU r)` on `ℚ ⊗[ℤ] Λ`. -/
theorem u_conj_on_qLambda : (RingEquiv.conj (uUnitQLambda r)).symm = qLambdaAut (epsU r) :=
  conj_on_qLambda_of_elem r (uUnitQLambda r) (signCharU r) (epsU r) (mElem r)
    (by rw [coe_uUnitQLambda, uElem_def]) (fun g ↦ by simp [epsU_mk]) fun g ↦ by
      obtain ⟨i, j, k, hk, hconj⟩ := conj_inl_normalForm r ⟨mGen, 1, 1⟩ g
      rw [mElem_def, hconj, fAction_normalForm_apply, hk, signCharU_normalForm,
        ← signChar_ite_inv]; congr 1; split_ifs <;> ext <;> simp
/-- Conjugation by `vUnitQLambda r` equals `qLambdaAut (epsV r)` on `ℚ ⊗[ℤ] Λ`. -/
theorem v_conj_on_qLambda : (RingEquiv.conj (vUnitQLambda r)).symm = qLambdaAut (epsV r) :=
  conj_on_qLambda_of_elem r (vUnitQLambda r) (signCharV r) (epsV r) (nElem r)
    (by rw [coe_vUnitQLambda, vElem_def]) (fun g ↦ by simp [epsV_mk]) fun g ↦ by
      obtain ⟨i, j, k, hk, hconj⟩ := conj_inl_normalForm r ⟨1, nGen, 1⟩ g
      rw [nElem_def, hconj, fAction_normalForm_apply, hk, signCharV_normalForm,
        ← signChar_ite_inv]; congr 1; split_ifs <;> ext <;> simp

/-- Central involution `z = w ^ 4` in `Λ`. -/
noncomputable def zLambda : LambdaRing r := Ideal.Quotient.mk (idealJ r) (single (zElem r) 1)
theorem zLambda_def : zLambda r = Ideal.Quotient.mk (idealJ r) (single (zElem r) 1) := by rfl
/-- `zLambda r` is a central involution in `LambdaRing r`. -/
instance instIsCentralInvolutionZLambda : Ring.IsCentralInvolution (zLambda r) where
  mem_center := _root_.Semigroup.mem_center_iff.mpr fun x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rw [zLambda_def, ← map_mul, ← map_mul]
    exact congrArg (Ideal.Quotient.mk (idealJ r)) (_root_.Semigroup.mem_center_iff.mp
      (isCentralInvolution_single ℤ (_root_.Semigroup.mem_center_iff.mpr fun g ↦
        Subgroup.mem_center_iff.mp (zElem_mem_center r) g) (zElem_sq r)).mem_center a)
  sq_eq_one := by
    rw [zLambda_def, sq, ← map_mul, single_mul_single, one_mul, ← sq, zElem_sq, ← one_def,
      map_one]
@[simp] theorem epsU_zLambda : epsU r (zLambda r) = zLambda r := epsU_zElem r
@[simp] theorem epsV_zLambda : epsV r (zLambda r) = zLambda r := epsV_zElem r
@[simp] theorem epsUV_zLambda : epsUV r (zLambda r) = zLambda r := epsUV_zElem r
/-- Commutativity of `uUnitQLambda r` and `vUnitQLambda r` in `(ℚ ⊗[ℤ] Λ)ˣ`. -/
theorem commute_uUnitQLambda_vUnitQLambda : Commute (uUnitQLambda r) (vUnitQLambda r) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_uUnitQLambda, coe_vUnitQLambda, uElem_def, vElem_def,
    ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  have hmn : Commute (mElem r) (nElem r) := by ext <;> simp [mElem_def, nElem_def]
  congr 2; simp only [mul_sub, sub_mul, single_mul_single, hmn.eq, hmn.inv_left.eq,
    hmn.inv_right.eq, hmn.inv_inv.eq]; abel
/-- Induced automorphism `σ_Λ ∈ Aut(Λ)` of `sigma r` on `Λ = ℤ[G_r] ⧸ J`. -/
noncomputable def sigmaLambda : LambdaRing r ≃+* LambdaRing r :=
  have hS : ∀ (S : Subgroup (VerbekenGroup r)) [Fintype S], (∀ g ∈ S, sigma r g = g) →
      mapDomainRingEquiv ℤ (sigma r) (subgroupNorm ℤ S) = subgroupNorm ℤ S := fun S _ hg ↦ by
    rw [subgroupNorm_def, map_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [mapDomainRingEquiv_single, hg g.1 g.2]
  liftInvolutiveToLambda r (mapDomainRingEquiv ℤ (sigma r))
    (fun x ↦ by rw [← RingEquiv.trans_apply, ← mapDomainRingEquiv_trans, ← MulAut.mul_def,
      sigma_mul_self]; induction x using induction_linear <;> simp [*])
    (hS _ fun g hg ↦ by obtain ⟨h1, h2, h3⟩ := (mem_mSubgroup_iff r g).mp hg
                        ext <;> simp [h1, h2, h3])
    (hS _ fun g hg ↦ by obtain ⟨h1, h2, h3⟩ := (mem_nSubgroup_iff r g).mp hg
                        ext <;> simp [h1, h2, h3])
@[simp] theorem sigmaLambda_mk (a : IntG r) :
    sigmaLambda r (Ideal.Quotient.mk (idealJ r) a) =
      Ideal.Quotient.mk (idealJ r) (mapDomainRingEquiv ℤ (sigma r) a) := by rfl
@[simp] theorem sigmaLambda_zLambda : sigmaLambda r (zLambda r) = zLambda r := by
  rw [zLambda_def, sigmaLambda_mk, mapDomainRingEquiv_single, sigma_zElem]
private lemma sigma_idem_eq (e : ℚ ⊗[ℤ] LambdaRing r) (s : ℤ)
    (hez : e * Ring.ratInclude (LambdaRing r) (zLambda r) = s • e)
    (α : LambdaRing r ≃+* LambdaRing r)
    (hα : ∀ (g : VerbekenGroup r) (i : Fin 8) (j k : Fin 2),
      g.right = wGen ^ (i : ℕ) * bGen ^ (j : ℕ) * cGen ^ (k : ℕ) →
      α (Ideal.Quotient.mk (idealJ r) (single g 1)) =
        Ideal.Quotient.mk (idealJ r) (single g (s ^ (k : ℕ))))
    (x : ℚ ⊗[ℤ] LambdaRing r) : e * qLambdaAut (sigmaLambda r) x = e * qLambdaAut α x := by
  refine qLambda_add_eq_of_single r
    ((AddMonoidHom.mulLeft e).comp (qLambdaAut (sigmaLambda r)).toRingHom.toAddMonoidHom)
    ((AddMonoidHom.mulLeft e).comp (qLambdaAut α).toRingHom.toAddMonoidHom)
    (fun q y ↦ ⟨by dsimp; rw [qLambdaAut_smul, mul_smul_comm],
      by dsimp; rw [qLambdaAut_smul, mul_smul_comm]⟩) (fun g ↦ ?_) x
  obtain ⟨i, j, k, hk⟩ := exists_wNormalForm g.right
  dsimp; rw [qLambdaAut_ratInclude, qLambdaAut_ratInclude, sigmaLambda_mk, hα g i j k hk,
    mapDomainRingEquiv_single, ← show (s ^ (k : ℕ)) • single g (1 : ℤ) = single g (s ^ (k : ℕ)) by
      simp, map_zsmul, map_zsmul, mul_smul_comm]
  have hleft : (sigma r g).left = g.left := sigma_left r g
  rcases k with ⟨k, hk0⟩; interval_cases k
  · rw [show sigma r g = g from SemidirectProduct.ext hleft
      (by rw [sigma_right, hk]; simp [map_mul, map_pow, delta_wGen, delta_bGen]), pow_zero,
      one_zsmul]
  · have hsig : sigma r g = zElem r * g := SemidirectProduct.ext
      (by rw [hleft, SemidirectProduct.mul_left, zElem_def, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, fAction_zGen, MulAut.one_apply, one_mul])
      (by rw [sigma_right, SemidirectProduct.mul_right, zElem_def, SemidirectProduct.right_inr,
          hk]; simp only [pow_one, map_mul, map_pow, delta_wGen, delta_bGen, delta_cGen]
          rw [← mul_assoc (wGen ^ (i : ℕ) * bGen ^ (j : ℕ)),
            Subgroup.mem_center_iff.mp zGen_mem_center _, mul_assoc])
    rw [hsig, show single (zElem r * g) (1 : ℤ) = single (zElem r) 1 * single g 1 by
        rw [single_mul_single, one_mul],
      map_mul, map_mul, ← mul_assoc, pow_one, ← zLambda_def, hez, smul_mul_assoc]
/-- On the `e_+`-component of `ℚ ⊗[ℤ] Λ`, `σ` acts as the identity. -/
theorem sigma_qLambda_eq_self_on_plus (x : ℚ ⊗[ℤ] LambdaRing r) :
    Ring.plusIdempotent (zLambda r) * qLambdaAut (sigmaLambda r) x =
      Ring.plusIdempotent (zLambda r) * x := by
  have hrefl : qLambdaAut (RingEquiv.refl (LambdaRing r)) x = x :=
    TensorProduct.inductionOn x (fun _ _ ↦ rfl) (fun _ _ ha hb ↦ by rw [map_add, ha, hb])
  conv_rhs => rw [← hrefl]
  exact sigma_idem_eq r (Ring.plusIdempotent (zLambda r)) 1 (by
    rw [one_zsmul, Ring.plusIdempotent_def, Ring.ratInclude_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    congr 1; rw [add_mul, one_mul, show zLambda r * zLambda r = 1 by
      simpa [sq] using (instIsCentralInvolutionZLambda r).sq_eq_one, add_comm])
    (RingEquiv.refl _) (fun _ _ _ _ _ ↦ by simp) x
/-- On the `(1 - e_+)`-component of `ℚ ⊗[ℤ] Λ`, `σ` equals `ε_{uv}`. -/
theorem sigma_qLambda_eq_epsUV_on_minus (x : ℚ ⊗[ℤ] LambdaRing r) :
    Ring.minusIdempotent (zLambda r) * qLambdaAut (sigmaLambda r) x =
      Ring.minusIdempotent (zLambda r) * qLambdaAut (epsUV r) x := by
  refine sigma_idem_eq r (Ring.minusIdempotent (zLambda r)) (-1) (by
    rw [neg_one_zsmul, Ring.minusIdempotent_def, Ring.ratInclude_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.tmul_neg]
    congr 1; rw [sub_mul, one_mul, show zLambda r * zLambda r = 1 by
      simpa [sq] using (instIsCentralInvolutionZLambda r).sq_eq_one, neg_sub]) (epsUV r) ?_ x
  intro g i j k hk
  have hg : g = ⟨g.left, wGen ^ (i : ℕ) * bGen ^ (j : ℕ) * cGen ^ (k : ℕ)⟩ := by ext <;> simp [hk]
  have hsign : (signCharV r g : ℤ) * (signCharU r g : ℤ) = (-1 : ℤ) ^ (k : ℕ) := by
    rw [hg, signCharU_normalForm, signCharV_normalForm, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← pow_add, show (i : ℕ) +
      ((i : ℕ) + (k : ℕ)) = 2 * i + k by ring, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by
      norm_num, one_pow, one_mul]
  rw [epsUV_mk, epsV_mk, intGTwistEquiv_single, one_mul, epsU_mk, intGTwistEquiv_single, hsign]
end

/-! ### 3. Cyclotomic Unit `t` (`\label{lem:tunit}`) and Boundary Images -/
/-- Cyclotomic element `t = x - x⁻¹` in `K = ℤ[M × N] ⧸ (M̂, N̂)`. -/
noncomputable def tCyclo : CyclotomicQuotRing :=
  Ideal.Quotient.mk idealJMN (single mnGen 1 - single mnGen⁻¹ 1)
theorem tCyclo_def :
    tCyclo = Ideal.Quotient.mk idealJMN (single mnGen 1 - single mnGen⁻¹ 1) := by rfl
/-- Explicit inverse `t⁻¹ = -x⁷ + x⁶ - x⁵ - x²` in `K`. -/
noncomputable def tCycloInv : CyclotomicQuotRing := Ideal.Quotient.mk idealJMN
  (-single (mnGen ^ 7) 1 + single (mnGen ^ 6) 1 - single (mnGen ^ 5) 1 - single (mnGen ^ 2) 1)
theorem tCycloInv_def : tCycloInv = Ideal.Quotient.mk idealJMN (-single (mnGen ^ 7) 1 +
    single (mnGen ^ 6) 1 - single (mnGen ^ 5) 1 - single (mnGen ^ 2) 1) := by rfl
private lemma tCyclo_mul_tCycloInv : tCyclo * tCycloInv = 1 := by
  apply cyclotomicQuotToAdjoinEquiv.injective
  have hxpow (k : ℕ) : cyclotomicQuotToAdjoinEquiv (Ideal.Quotient.mk idealJMN
      (single (mnGen ^ k) 1)) = AdjoinRoot.root (cyclotomic 15 ℤ) ^ k := by
    nth_rw 1 [← one_pow k]; rw [← single_pow, map_pow, map_pow,
      cyclotomicQuotToAdjoinEquiv_mk_single_mnGen]
  have hinv : mnGen⁻¹ = mnGen ^ 14 :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ', mnGen_pow_fifteen])
  have hq := congrArg (AdjoinRoot.mk (cyclotomic 15 ℤ)) (show (X - X ^ 14 : ℤ[X]) *
      (-X ^ 7 + X ^ 6 - X ^ 5 - X ^ 2) - 1 = cyclotomic 15 ℤ * (X ^ 13 + X ^ 11 + X ^ 9 +
      X ^ 7 - X ^ 4 - X ^ 3 - X ^ 2 - X - 1) by rw [cyclotomic_fifteen_int]; ring)
  rw [AdjoinRoot.mk_eq_zero.mpr (dvd_mul_right _ _)] at hq
  rw [map_mul, map_one, tCyclo_def, tCycloInv_def, hinv]; simp only [map_sub, map_add, map_neg,
    hxpow]; rw [← sub_eq_zero]; simpa [AdjoinRoot.mk_X] using hq
/-- Unit `t` in `CyclotomicQuotRingˣ`. -/
noncomputable def tCycloUnit : CyclotomicQuotRingˣ :=
  ⟨tCyclo, tCycloInv, tCyclo_mul_tCycloInv, (mul_comm _ _).trans tCyclo_mul_tCycloInv⟩
@[simp] theorem coe_tCycloUnit : (tCycloUnit : CyclotomicQuotRing) = tCyclo := by rfl
/-- Congruence `t¹⁵ ≡ 1 (mod 2K)` in `CyclotomicQuotRing`. -/
theorem tCycloUnit_pow_fifteen_sub_one_mod_two :
    ∃ d : CyclotomicQuotRing, (tCycloUnit : CyclotomicQuotRing) ^ 15 - 1 = 2 * d := by
  let I2 : Ideal CyclotomicQuotRing := Ideal.span {(2 : CyclotomicQuotRing)}
  let π := Ideal.Quotient.mk I2
  have h2 : (2 : CyclotomicQuotRing ⧸ I2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hsq (a b : CyclotomicQuotRing ⧸ I2) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
    rw [show (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 by ring, h2, zero_mul, add_zero]
  have hx (g : MGroup × NGroup) (hg : g ^ 15 = 1) :
      π (Ideal.Quotient.mk idealJMN (single g 1)) ^ 15 = 1 := by
    rw [← map_pow, ← map_pow, single_pow, one_pow, hg, ← one_def, map_one, map_one]
  have ht16 : π (tCyclo ^ 16) = π tCyclo := by
    have hneg (a : CyclotomicQuotRing ⧸ I2) : -a = a := by
      rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
    have h16 (a b : CyclotomicQuotRing ⧸ I2) : (a + b) ^ 16 = a ^ 16 + b ^ 16 := by
      rw [show (a + b) ^ 16 = (((((a + b) ^ 2) ^ 2) ^ 2) ^ 2) by ring, hsq, hsq, hsq, hsq]
      ring_nf
    rw [map_pow, tCyclo_def, map_sub, map_sub, sub_eq_add_neg, hneg, h16, pow_succ,
      hx mnGen mnGen_pow_fifteen, one_mul, pow_succ,
      hx mnGen⁻¹ (by rw [inv_pow, mnGen_pow_fifteen, inv_one]), one_mul]
  have ht15 : π (tCyclo ^ 15 - 1) = 0 := by
    have hm := congrArg (· * π tCycloInv) ht16
    rw [← map_mul, ← map_mul, pow_succ, mul_assoc, tCyclo_mul_tCycloInv, mul_one, map_one] at hm
    rw [map_sub, map_one, hm, sub_self]
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp ht15)
  exact ⟨d, by rw [coe_tCycloUnit, ← hd, mul_comm]⟩

section
variable (r : ℕ)
/-- Integral unit element `t = x - x⁻¹ = mn - (mn)⁻¹` inside `Λ`. -/
noncomputable def tElem : LambdaRing r := cyclotomicToLambdaHom r tCyclo
theorem tElem_def : tElem r = cyclotomicToLambdaHom r tCyclo := by rfl
/-- Quotient representative of `tElem r`. -/
theorem tElem_eq_mk :
    tElem r = Ideal.Quotient.mk (idealJ r) (single (xElem r) 1 - single (xElem r)⁻¹ 1) := by
  rw [tElem_def, tCyclo_def, cyclotomicToLambdaHom_mk, map_sub, mapDomainRingHom_apply,
    mapDomain_single, mapDomainRingHom_apply, mapDomain_single, xElem_eq_mnEmbed, map_inv]
/-- Unit `t` inside `Λˣ`. -/
noncomputable def tUnit : (LambdaRing r)ˣ :=
  Units.map (cyclotomicToLambdaHom r : CyclotomicQuotRing →* LambdaRing r) tCycloUnit
@[simp] theorem coe_tUnit : (tUnit r : LambdaRing r) = tElem r := by rfl
/-- `tElem r` is a unit in `LambdaRing r`. -/
theorem isUnit_tElem : IsUnit (tElem r) := (tUnit r).isUnit
/-- Congruence `\eqref{eq:t15mod2}`: `t¹⁵ ∈ 1 + 2Λ`. -/
theorem tUnit_pow_fifteen_mod_two :
    ∃ d : LambdaRing r, (tUnit r : LambdaRing r) ^ 15 - 1 = 2 * d := by
  obtain ⟨d, hd⟩ := tCycloUnit_pow_fifteen_sub_one_mod_two
  have h := congrArg (cyclotomicToLambdaHom r) hd
  simp only [coe_tCycloUnit, map_sub, map_pow, map_one, map_mul, map_ofNat] at h
  exact ⟨cyclotomicToLambdaHom r d, by simpa [coe_tUnit, tElem_def] using h⟩
/-- Canonical quotient homomorphism `Λ →+* Λ₃ / 5Λ₃`. -/
noncomputable def lambdaToLambda3Mod5 : LambdaRing r →+* Lambda3Mod5 r :=
  Ideal.Quotient.lift (idealJ r) (toLambda3Mod5 r) fun _ ha ↦ RingHom.mem_ker.mp
    (ker_toLambda3Mod5 r ▸ idealI_sup_idealJ_le_idealK3 r (Ideal.mem_sup_right ha))
/-- Canonical quotient homomorphism `Λ →+* Λ₅ / 3Λ₅`. -/
noncomputable def lambdaToLambda5Mod3 : LambdaRing r →+* Lambda5Mod3 r :=
  Ideal.Quotient.lift (idealJ r) (toLambda5Mod3 r) fun _ ha ↦ RingHom.mem_ker.mp
    (ker_toLambda5Mod3 r ▸ idealI_sup_idealJ_le_idealK5 r (Ideal.mem_sup_right ha))
@[simp] theorem lambdaToLambda3Mod5_mk (a : IntG r) :
    lambdaToLambda3Mod5 r (Ideal.Quotient.mk (idealJ r) a) = toLambda3Mod5 r a := by rfl
@[simp] theorem lambdaToLambda5Mod3_mk (a : IntG r) :
    lambdaToLambda5Mod3 r (Ideal.Quotient.mk (idealJ r) a) = toLambda5Mod3 r a := by rfl
@[simp] theorem toLambda3Mod5_single_mElem : toLambda3Mod5 r (single (mElem r) 1) = 1 := by
  rw [toLambda3Mod5_def, RingHom.comp_apply, RingHom.comp_apply, mapDomainRingHom_apply,
    mapDomain_single, show toG3Hom r (mElem r) = 1 from by ext <;> simp [mElem_def],
    ← one_def, map_one, map_one]
@[simp] theorem toLambda5Mod3_single_nElem : toLambda5Mod3 r (single (nElem r) 1) = 1 := by
  rw [toLambda5Mod3_def, RingHom.comp_apply, RingHom.comp_apply, mapDomainRingHom_apply,
    mapDomain_single, show toG5Hom r (nElem r) = 1 from by ext <;> simp [nElem_def],
    ← one_def, map_one, map_one]
/-- Image of `m` in `Λ₃ / 5Λ₃` equals `1`. -/
theorem lambdaToLambda3Mod5_mElem :
    lambdaToLambda3Mod5 r (Ideal.Quotient.mk (idealJ r) (single (mElem r) 1)) = 1 := by simp
/-- Image of `n` in `Λ₅ / 3Λ₅` equals `1`. -/
theorem lambdaToLambda5Mod3_nElem :
    lambdaToLambda5Mod3 r (Ideal.Quotient.mk (idealJ r) (single (nElem r) 1)) = 1 := by simp
private lemma map_tElem_of_left {R : Type*} [Ring R] (f : IntG r →+* R)
    (g₁ g₂ : VerbekenGroup r) (hx : xElem r = g₁ * g₂) (h1 : f (single g₁ 1) = 1) :
    f (single (xElem r) 1 - single (xElem r)⁻¹ 1) = f (single g₂ 1 - single g₂⁻¹ 1) := by
  have hi1 : f (single g₁⁻¹ 1) = 1 := by
    have h := congrArg f (show single g₁⁻¹ (1 : ℤ) * single g₁ 1 = 1 by
      rw [single_mul_single, inv_mul_cancel, one_mul, ← one_def])
    rw [map_mul, map_one, h1, mul_one] at h; exact h
  rw [hx, mul_inv_rev, show single (g₁ * g₂) (1 : ℤ) = single g₁ 1 * single g₂ 1 by
      rw [single_mul_single, one_mul], show single (g₂⁻¹ * g₁⁻¹) (1 : ℤ) =
      single g₂⁻¹ 1 * single g₁⁻¹ 1 by rw [single_mul_single, one_mul],
    map_sub, map_sub, map_mul, map_mul, h1, one_mul, hi1, mul_one]
@[simp] theorem lambdaToLambda3Mod5_tElem :
    lambdaToLambda3Mod5 r (tElem r) = lambdaToLambda3Mod5 r (vElem r) := by
  rw [tElem_eq_mk, vElem_def, lambdaToLambda3Mod5_mk, lambdaToLambda3Mod5_mk]
  exact map_tElem_of_left r (toLambda3Mod5 r) (mElem r) (nElem r) (xElem_def r)
    (toLambda3Mod5_single_mElem r)
@[simp] theorem lambdaToLambda5Mod3_tElem :
    lambdaToLambda5Mod3 r (tElem r) = lambdaToLambda5Mod3 r (uElem r) := by
  rw [tElem_eq_mk, uElem_def, lambdaToLambda5Mod3_mk, lambdaToLambda5Mod3_mk]
  exact map_tElem_of_left r (toLambda5Mod3 r) (nElem r) (mElem r)
    (by rw [xElem_def, mElem_def, nElem_def]; ext <;> simp [mul_comm])
    (toLambda5Mod3_single_nElem r)
end
end Papers.arxiv_2608_03254
