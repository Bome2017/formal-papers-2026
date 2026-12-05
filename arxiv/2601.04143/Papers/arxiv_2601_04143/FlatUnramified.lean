module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, "Local structure of étale
   algebra", arXiv:2601.04143v1, https://arxiv.org/abs/2601.04143v1. Original paper copyright (c)
   2026 Thierry Coquand, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04143.LocalStructure
public import Mathlib.RingTheory.Flat.Basic

import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Nakayama

/-!
# Local Structure of Flat Unramified Algebras over Local Rings

This module formalizes Section 8 of Thierry Coquand's "Local structure of étale algebra"
(`arXiv:2601.04143v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_04143.quotient_map_injective_of_exact_of_flat`:
  Given an exact sequence `0 → L → M → N → 0` of `A`-modules with `N` flat over `A` and an ideal
  `J : Ideal A`, proves that the induced map `L / J L → M / J M` is injective.
* `Papers.arxiv_2601_04143.exists_away_algEquiv_standardEtale_of_flat_of_unramified_surjection`:
  Given a local ring `(R, m)`, a monic `Q : R[X]`, `S = (R[X] / (Q))[1 / G]`, a finitely
  presented, formally unramified, flat `R`-algebra `E'`, and a surjection `u : S →ₐ[R] E'`
  inducing an isomorphism modulo `m`, obtains `f : S` with `f - 1 ∈ mS`, `u f - 1 ∈ mE'`,
  `f` annihilating `ker u`, and `E'[1 / u f]` standard étale over `R`.
* `Papers.arxiv_2601_04143.local_structure_of_flat_of_formallyUnramified`:
  Over a local ring `(R, m)`, any finitely presented, formally unramified, flat `R`-algebra `E`
  admits residually comaximal `s : Fin m → E` such that each `E[1 / s i]` is standard étale
  over `R`.

## Source correspondence

* Section 8, Lemma 2 (lines 196–210 of `zmt3.tex`): `quotient_map_injective_of_exact_of_flat`.
* Section 8, flat unramified local structure theorem (lines 184–195 of `zmt3.tex`):
  `exists_away_algEquiv_standardEtale_of_flat_of_unramified_surjection` and
  `local_structure_of_flat_of_formallyUnramified`.

## Formalization notes

* In Section 8 (lines 192–195 of `zmt3.tex`), the paper applies Nakayama's lemma to deduce
  `I = 0` from `I / m I = 0`. Because `m S` need not lie in the Jacobson radical of `S`, that
  conclusion can fail; `exists_away_algEquiv_standardEtale_of_flat_of_unramified_surjection`
  replaces it with the unlocalized Nakayama lemma applied to `I ≤ mS • I`, yielding `f : S`
  with `f - 1 ∈ mS` annihilating `I` and `S[1 / f] ≃ₐ[R] E'[1 / u f]`, which suffices for the
  local structure theorem.
-/

public section

namespace Papers.arxiv_2601_04143

open Polynomial

/-! ### Lemma 2: Injectivity modulo `J` for short exact sequences with flat cokernel -/

/-- If `0 → L → M → N → 0` is an exact sequence of `A`-modules and `N` is flat over `A`, then
for any ideal `J : Ideal A` the induced `A`-linear map `L / J L → M / J M` is injective. -/
theorem quotient_map_injective_of_exact_of_flat {A L M N : Type*} [CommRing A]
    [AddCommGroup L] [Module A L] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (J : Ideal A) (u : L →ₗ[A] M) (v : M →ₗ[A] N) (hu : Function.Injective u)
    (huv : Function.Exact u v) (hv : Function.Surjective v) [Module.Flat A N] :
    Function.Injective (Submodule.mapQ (J • (⊤ : Submodule A L)) (J • (⊤ : Submodule A M)) u
      (by
        intro x hx
        refine Submodule.smul_induction_on hx ?_ ?_
        · intro r hr y _
          rw [Submodule.mem_comap, LinearMap.map_smul]
          exact Submodule.smul_mem_smul hr Submodule.mem_top
        · intro a b ha hb
          rw [Submodule.mem_comap, map_add]
          exact (J • (⊤ : Submodule A M)).add_mem ha hb)) := by
  classical
  intro q₁ q₂ hq
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  let x : L := x₁ - x₂
  have hux_mem : u x ∈ J • (⊤ : Submodule A M) := by
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq] at hq
    simpa [x, map_sub] using hq
  have htop : (⊤ : Submodule A M) = Submodule.span A (Set.range (id : M → M)) := by
    simp [Submodule.span_univ]
  rw [htop, Submodule.mem_ideal_smul_span_iff_exists_sum] at hux_mem
  obtain ⟨a, haJ, hasum⟩ := hux_mem
  let s : Finset M := a.support
  let e : s ≃ Fin s.card := s.equivFin
  let l : ℕ := s.card
  let r : Fin l → A := fun i ↦ a (e.symm i).1
  let m : Fin l → M := fun i ↦ (e.symm i).1
  have hr : ∀ i, r i ∈ J := fun i ↦ haJ (e.symm i).1
  have hux_sum : u x = ∑ i : Fin l, r i • m i := by
    rw [← hasum, Finsupp.sum]
    change ∑ y ∈ s, a y • y = ∑ i : Fin l, r i • m i
    rw [← Finset.sum_coe_sort s (fun y ↦ a y • y)]
    exact Fintype.sum_equiv e (fun y ↦ a y.1 • y.1) (fun i ↦ r i • m i)
      (fun y ↦ by simp [r, m])
  have hv_sum : ∑ i : Fin l, r i • v (m i) = 0 := by
    calc
      ∑ i : Fin l, r i • v (m i) = v (∑ i : Fin l, r i • m i) := by
        simp [map_sum, map_smul]
      _ = v (u x) := by rw [← hux_sum]
      _ = 0 := huv.apply_apply_eq_zero x
  obtain ⟨k, p, n, hmn, hrp⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hv_sum
  choose m₁ hm₁ using fun j ↦ hv (n j)
  have hker : ∀ i : Fin l, ∃ l₀ : L, u l₀ = m i - ∑ j, p i j • m₁ j := by
    intro i
    apply (huv _).mp
    simp [map_sub, map_sum, map_smul, hm₁, hmn i]
  choose lVec hlVec using hker
  have hu_eq : u (∑ i, r i • lVec i) = u x := by
    calc
      u (∑ i, r i • lVec i)
          = ∑ i, r i • u (lVec i) := by simp [map_sum, map_smul]
      _ = ∑ i, r i • (m i - ∑ j, p i j • m₁ j) := by simp_rw [hlVec]
      _ = (∑ i, r i • m i) - ∑ i, ∑ j, (r i * p i j) • m₁ j := by
        simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
      _ = u x - ∑ j, (∑ i, r i * p i j) • m₁ j := by
        rw [← hux_sum, Finset.sum_comm]
        simp_rw [Finset.sum_smul]
      _ = u x := by simp [hrp]
  have hx_eq : x = ∑ i, r i • lVec i := hu hu_eq.symm
  have hx_mem : x ∈ J • (⊤ : Submodule A L) := by
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hr i) Submodule.mem_top
  rw [Submodule.Quotient.eq]
  exact hx_mem

/-! ### Section 8: Repaired Nakayama step and local structure for flat unramified algebras -/

/-- Given a local ring `(R, m)`, a monic `Q : R[X]`, `S = (R[X] / (Q))[1 / G]`, a finitely
presented, formally unramified, flat `R`-algebra `E'`, and a surjection `u : S →ₐ[R] E'`
inducing an isomorphism modulo `m`, there exists `f : S` with `f - 1 ∈ mS`, `u f - 1 ∈ mE'`,
`f` annihilating `ker u`, inducing an `R`-algebra isomorphism `S[1 / f] ≃ₐ[R] E'[1 / u f]`, and
making `E'[1 / u f]` standard étale over `R`. -/
theorem exists_away_algEquiv_standardEtale_of_flat_of_unramified_surjection {R E' : Type*}
    [CommRing R] [IsLocalRing R] [CommRing E'] [Algebra R E']
    [Algebra.FinitePresentation R E'] [Algebra.FormallyUnramified R E'] [Module.Flat R E']
    {Q G : R[X]} (hQ : Q.Monic) (u : Localization.Away (AdjoinRoot.mk Q G) →ₐ[R] E')
    (hu_surj : Function.Surjective u)
    (hu_bar :
      let S := Localization.Away (AdjoinRoot.mk Q G)
      let mS := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
      let mE' := (IsLocalRing.maximalIdeal R).map (algebraMap R E')
      Function.Bijective (Ideal.quotientMap (I := mS) mE' u.toRingHom (by
        rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
        simp [mE']))) :
    let S := Localization.Away (AdjoinRoot.mk Q G)
    let I := RingHom.ker u.toRingHom
    let mS := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
    let mE' := (IsLocalRing.maximalIdeal R).map (algebraMap R E')
    ∃ f : S,
      f - 1 ∈ mS ∧
      u f - 1 ∈ mE' ∧
      (∀ x ∈ I, f * x = 0) ∧
      Function.Bijective
        (IsLocalization.Away.mapₐ (Localization.Away f) (Localization.Away (u f)) u f) ∧
      Algebra.IsStandardEtale R (Localization.Away (u f)) := by
  intro S I mS mE'
  have : Algebra.FinitePresentation R S := inferInstance
  have hIfg : I.FG := Algebra.FinitePresentation.ker_fG_of_surjective u hu_surj
  let mR : Ideal R := IsLocalRing.maximalIdeal R
  have hI_le_mS : I ≤ mS := by
    intro x hx
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply hu_bar.1
    rw [map_zero, Ideal.quotientMap_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
      have hux : u x = 0 := hx
      change u x ∈ mE'
      rw [hux]
      exact mE'.zero_mem)
  have hmS_eq : mR • (⊤ : Submodule R S) = mS.restrictScalars R := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.smul_le]
      intro r hr s _
      rw [Submodule.restrictScalars_mem, Algebra.smul_def]
      exact mS.mul_mem_right s (Ideal.mem_map_of_mem _ hr)
    · have hmS_smul : ∀ s : S, ∀ y ∈ mR • (⊤ : Submodule R S),
          s * y ∈ mR • (⊤ : Submodule R S) := by
        intro s y hy
        refine Submodule.smul_induction_on hy ?_ ?_
        · intro r hr z _
          have hmul : s * (r • z) = r • (s * z) := by
            rw [Algebra.smul_def, Algebra.smul_def]
            ring
          rw [hmul]
          exact Submodule.smul_mem_smul hr Submodule.mem_top
        · intro a b ha hb
          rw [mul_add]
          exact (mR • (⊤ : Submodule R S)).add_mem ha hb
      intro y hy
      rw [Submodule.restrictScalars_mem] at hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨r, hr, rfl⟩
        have halg : algebraMap R S r = r • (1 : S) := by simp [Algebra.smul_def]
        rw [halg]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      · exact (mR • (⊤ : Submodule R S)).zero_mem
      · intro a b _ _ ha hb
        exact (mR • (⊤ : Submodule R S)).add_mem ha hb
      · intro s y _ hy'
        rw [smul_eq_mul]
        exact hmS_smul s y hy'
  let IR : Submodule R S := I.restrictScalars R
  let iLin : IR →ₗ[R] S := IR.subtype
  let uLin : S →ₗ[R] E' := u.toLinearMap
  have hexact : Function.Exact iLin uLin := by
    intro s
    simp only [uLin, AlgHom.toLinearMap_apply, Set.mem_range, iLin, Submodule.coe_subtype,
      Subtype.exists, IR, Submodule.restrictScalars_mem]
    exact ⟨fun hs ↦ ⟨s, hs, rfl⟩, fun ⟨x, hx, hxs⟩ ↦ hxs ▸ hx⟩
  have hq_inj := quotient_map_injective_of_exact_of_flat mR iLin uLin Subtype.val_injective
    hexact hu_surj
  have hI_le : I ≤ mS • I := by
    intro x hx
    let x' : IR := ⟨x, hx⟩
    have hx'_zero : Submodule.Quotient.mk x' =
        (0 : IR ⧸ (mR • (⊤ : Submodule R IR))) := by
      apply hq_inj
      rw [map_zero, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
      change x ∈ mR • (⊤ : Submodule R S)
      rw [hmS_eq]
      exact hI_le_mS hx
    rw [Submodule.Quotient.mk_eq_zero] at hx'_zero
    change (x' : S) ∈ mS • I
    refine Submodule.smul_induction_on hx'_zero ?_ ?_
    · intro r hr y _
      have hmul : ((r • y : IR) : S) = algebraMap R S r * (y : S) := by
        rw [SetLike.val_smul, Algebra.smul_def]
      rw [hmul, Ideal.smul_eq_mul]
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem (algebraMap R S) hr) y.2
    · intro a b ha hb
      rw [Submodule.coe_add]
      exact (mS • I).add_mem ha hb
  obtain ⟨f, hf_sub, hf_smul⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul mS I hIfg hI_le
  have hf_ann : ∀ x ∈ I, f * x = 0 := fun x hx ↦ hf_smul x hx
  have huf_sub : u f - 1 ∈ mE' := by
    have hmSE : mS ≤ mE'.comap u.toRingHom := by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
      have hcomp : u.toRingHom.comp (algebraMap R S) = algebraMap R E' := by
        ext r
        exact u.commutes r
      rw [hcomp]
    have huf_eq : u f - 1 = u (f - 1) := by rw [map_sub, map_one]
    rw [huf_eq]
    exact hmSE hf_sub
  have hbij : Function.Bijective
      (IsLocalization.Away.mapₐ (Localization.Away f) (Localization.Away (u f)) u f) := by
    refine ⟨?_, IsLocalization.Away.mapₐ_surjective_of_surjective f hu_surj⟩
    change Function.Injective (Localization.awayMap u.toRingHom f)
    rw [Localization.awayMap_injective_iff]
    intro a ha
    exact ⟨1, by simpa using hf_ann a ha⟩
  let eLoc : Localization.Away f ≃ₐ[R] Localization.Away (u f) :=
    AlgEquiv.ofBijective _ hbij
  have hstd : Algebra.IsStandardEtale R (Localization.Away (u f)) :=
    isStandardEtale_away_of_algEquiv_away_adjoinRoot hQ f eLoc
  exact ⟨f, hf_sub, huf_sub, hf_ann, hbij, hstd⟩

private noncomputable def awayMulAlgEquivOfSurj {R E : Type*} [CommRing R] [CommRing E]
    [Algebra R E] (t : E) (uf : Localization.Away t) (k : ℕ) (v : E)
    (huv : uf * algebraMap E (Localization.Away t) t ^ k =
      algebraMap E (Localization.Away t) v) :
    Localization.Away (t * v) ≃ₐ[R] Localization.Away uf := by
  let Et := Localization.Away t
  let j : E →ₐ[R] Localization.Away uf :=
    (IsScalarTower.toAlgHom R Et (Localization.Away uf)).comp (IsScalarTower.toAlgHom R E Et)
  have hunit_t : IsUnit (j t) := by
    change IsUnit (algebraMap Et (Localization.Away uf) (algebraMap E Et t))
    exact (IsLocalization.Away.algebraMap_isUnit t).map _
  have hunit_v : IsUnit (j v) := by
    have hv_eq : j v = algebraMap Et (Localization.Away uf) uf * j t ^ k := by
      change algebraMap Et (Localization.Away uf) (algebraMap E Et v) = _
      rw [← huv, map_mul, map_pow]
      rfl
    rw [hv_eq]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away uf) uf).mul
      (hunit_t.pow k)
  have hunit_tv : IsUnit (j (t * v)) := by
    rw [map_mul]
    exact hunit_t.mul hunit_v
  let φ : Localization.Away (t * v) →ₐ[R] Localization.Away uf :=
    IsLocalization.Away.liftAlgHom (t * v) (f := j) hunit_tv
  have hunit_t_tv : IsUnit (algebraMap E (Localization.Away (t * v)) t) :=
    IsLocalization.Away.isUnit_of_dvd (t * v) (dvd_mul_right t v)
  let ψ₀ : Et →ₐ[R] Localization.Away (t * v) :=
    IsLocalization.Away.liftAlgHom t (f := IsScalarTower.toAlgHom R E _) hunit_t_tv
  have hunit_uf : IsUnit (ψ₀ uf) := by
    have hmul : ψ₀ uf * ψ₀ (algebraMap E Et t) ^ k =
        algebraMap E (Localization.Away (t * v)) v := by
      rw [← map_pow, ← map_mul, huv]
      exact IsLocalization.Away.lift_eq t hunit_t_tv v
    have hunit_v_tv : IsUnit (algebraMap E (Localization.Away (t * v)) v) :=
      IsLocalization.Away.isUnit_of_dvd (t * v) (dvd_mul_left v t)
    exact isUnit_of_mul_isUnit_left (hmul.symm ▸ hunit_v_tv)
  let ψ : Localization.Away uf →ₐ[R] Localization.Away (t * v) :=
    IsLocalization.Away.liftAlgHom uf (f := ψ₀) hunit_uf
  have hψ₀_eq : ∀ x : E, ψ₀ (algebraMap E Et x) = algebraMap E (Localization.Away (t * v)) x :=
    fun x ↦ IsLocalization.Away.lift_eq t hunit_t_tv x
  have hψ_eq : ∀ x : E, ψ (algebraMap Et (Localization.Away uf) (algebraMap E Et x)) =
      algebraMap E (Localization.Away (t * v)) x := by
    intro x
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact hψ₀_eq x
  have hφ_eq : ∀ x : E, φ (algebraMap E (Localization.Away (t * v)) x) =
      algebraMap Et (Localization.Away uf) (algebraMap E Et x) := by
    intro x
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers uf)
    change (φ.comp ψ).comp (IsScalarTower.toAlgHom R Et (Localization.Away uf)) =
      (AlgHom.id R (Localization.Away uf)).comp
        (IsScalarTower.toAlgHom R Et (Localization.Away uf))
    apply IsLocalization.algHom_ext (Submonoid.powers t)
    ext x
    change φ (ψ (algebraMap Et (Localization.Away uf) (algebraMap E Et x))) =
      algebraMap Et (Localization.Away uf) (algebraMap E Et x)
    rw [hψ_eq, hφ_eq]
  · apply IsLocalization.algHom_ext (Submonoid.powers (t * v))
    ext x
    change ψ (φ (algebraMap E (Localization.Away (t * v)) x)) =
      algebraMap E (Localization.Away (t * v)) x
    rw [hφ_eq, hψ_eq]

/-- Local structure of flat unramified algebras: if `E` is a finitely presented, formally
unramified, and flat algebra over a local ring `(R, m)`, there exist elements `s : Fin m → E`
whose images generate the unit ideal in `E / mE` such that each localization `E[1 / s i]` is
a standard étale `R`-algebra. -/
theorem local_structure_of_flat_of_formallyUnramified {R E : Type*} [CommRing R] [IsLocalRing R]
    [CommRing E] [Algebra R E] [Algebra.FinitePresentation R E]
    [Algebra.FormallyUnramified R E] [Module.Flat R E] :
    ∃ (m : ℕ) (s : Fin m → E),
      Ideal.span (Set.range fun i ↦
        Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R E)) (s i)) = ⊤ ∧
      ∀ i, Algebra.IsStandardEtale R (Localization.Away (s i)) := by
  classical
  let mR := IsLocalRing.maximalIdeal R
  let mE := mR.map (algebraMap R E)
  obtain ⟨n, t, hspan_t, hcand⟩ :=
    exists_candidate_surjection_of_unramified (R := R) (E := E)
  have hstep : ∀ i : Fin n, ∃ s_i : E,
      (∃ K : ℕ, Ideal.Quotient.mk mE (t i) ^ K ∈ Ideal.span {Ideal.Quotient.mk mE s_i}) ∧
      Algebra.IsStandardEtale R (Localization.Away s_i) := by
    intro i
    obtain ⟨Q, G, u, hQ, hu_surj, hu_bar⟩ := hcand i
    obtain ⟨f, _, huf_sub, _, _, _⟩ :=
      exists_away_algEquiv_standardEtale_of_flat_of_unramified_surjection hQ u hu_surj hu_bar
    let Et := Localization.Away (t i)
    obtain ⟨k, v, hv⟩ := IsLocalization.Away.surj (t i) (u f)
    have hmem_mE : u f - 1 ∈ mE.map (algebraMap E Et) := by
      have hm_eq : mE.map (algebraMap E Et) = mR.map (algebraMap R Et) := by
        rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R E Et]
      rw [hm_eq]
      exact huf_sub
    obtain ⟨⟨⟨a, ha⟩, ⟨_, m₀, hm₀⟩⟩, ha_eq⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (t i)) Et).mp hmem_mE
    have ha_eq' : (u f - 1) * algebraMap E Et (t i) ^ m₀ = algebraMap E Et a := by
      simpa [← hm₀] using ha_eq
    have hmul_eq :
        algebraMap E Et ((v - t i ^ k) * t i ^ m₀) = algebraMap E Et (a * t i ^ k) := by
      calc
        algebraMap E Et ((v - t i ^ k) * t i ^ m₀)
            = (algebraMap E Et v - algebraMap E Et (t i) ^ k) *
                algebraMap E Et (t i) ^ m₀ := by simp [map_sub, map_mul, map_pow]
        _ = (u f * algebraMap E Et (t i) ^ k - algebraMap E Et (t i) ^ k) *
              algebraMap E Et (t i) ^ m₀ := by rw [hv]
        _ = ((u f - 1) * algebraMap E Et (t i) ^ m₀) * algebraMap E Et (t i) ^ k := by ring
        _ = algebraMap E Et a * algebraMap E Et (t i) ^ k := by rw [ha_eq']
        _ = algebraMap E Et (a * t i ^ k) := by rw [map_mul, map_pow]
    obtain ⟨N, hN⟩ := IsLocalization.Away.exists_of_eq (t i) hmul_eq
    have hpow_E :
        t i ^ (N + m₀) * (t i * v) - t i ^ (N + m₀ + k + 1) = t i ^ (N + k + 1) * a := by
      have hN' := congrArg (t i * ·) hN
      calc
        t i ^ (N + m₀) * (t i * v) - t i ^ (N + m₀ + k + 1)
            = t i * (t i ^ N * ((v - t i ^ k) * t i ^ m₀)) := by ring
        _ = t i * (t i ^ N * (a * t i ^ k)) := hN'
        _ = t i ^ (N + k + 1) * a := by ring
    have hpow_bar :
        Ideal.Quotient.mk mE (t i) ^ (N + m₀ + k + 1) =
          Ideal.Quotient.mk mE (t i) ^ (N + m₀) * Ideal.Quotient.mk mE (t i * v) := by
      have hm : t i ^ (N + m₀) * (t i * v) - t i ^ (N + m₀ + k + 1) ∈ mE := by
        rw [hpow_E]
        exact mE.mul_mem_left _ ha
      have h0 : Ideal.Quotient.mk mE (t i ^ (N + m₀) * (t i * v) - t i ^ (N + m₀ + k + 1)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hm
      rw [map_sub, map_mul, map_pow, map_pow, sub_eq_zero] at h0
      exact h0.symm
    have hspan_mem :
        Ideal.Quotient.mk mE (t i) ^ (N + m₀ + k + 1) ∈
          Ideal.span {Ideal.Quotient.mk mE (t i * v)} := by
      rw [hpow_bar]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    let eqv : Localization.Away (t i * v) ≃ₐ[R] Localization.Away (u f) :=
      awayMulAlgEquivOfSurj (t i) (u f) k v hv
    exact ⟨t i * v, ⟨N + m₀ + k + 1, hspan_mem⟩, Algebra.IsStandardEtale.of_equiv eqv.symm⟩
  choose s hpow hstd using hstep
  refine ⟨n, s, ?_, hstd⟩
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  apply hM.ne_top
  rw [eq_top_iff, ← hspan_t, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨K, hK⟩ := hpow i
  have hK' : Ideal.Quotient.mk mE (t i) ^ K ∈ M :=
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hle (Ideal.subset_span ⟨i, rfl⟩)))) hK
  exact hM.isPrime.mem_of_pow_mem K hK'

end Papers.arxiv_2601_04143
