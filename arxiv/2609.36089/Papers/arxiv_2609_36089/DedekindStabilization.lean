module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chencheng Zhang, "A note on inverse limits
   of injective modules", arXiv:2609.36089, https://arxiv.org/abs/2609.36089. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_36089/README.md.
-/

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import PaperLib.RingTheory.DedekindDomain.GlobalDimension
public import Papers.arxiv_2609_36089.HomologicalObstruction

import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Dedekind Domains I: Fraction-Field `Ext¹` Test, Countable Generation, and Stabilization

Following Section 3.2 of Chencheng Zhang, *A note on inverse limits of injective modules*
(`arXiv:2609.36089`), this module develops the positive half of the Dedekind-domain theory:

1. **Divisible modules over Dedekind domains**: every `R`-divisible module over a Dedekind domain
   is injective via Baer's criterion and projectivity of ideals, yielding injectivity of
   `K`-vector spaces, quotients, direct sums, and products.
2. **Lemma 3.3**: over a Dedekind
   domain `R` with fraction field `K`, `C ∈ Cot(R)` if and only if `Ext¹_R(K, C)` is trivial.
3. **Lemma 3.4**: `#(PrimeSpectrum R) ≤ ℵ₀` if and only if
   `K` is at most countably generated as an `R`-module.
4. **Proposition 3.5**: for every
   cotorsion `R`-module `C` over a Dedekind domain `R`, there exists an injective `R`-module `D`
   with `D × C ∈ 𝓛_R`; hence `Cot(R) ⊆ 𝓒_R`.

## Main declarations

- `Papers.arxiv_2609_36089.injective_of_divisible_of_isDedekindDomain`,
  `Papers.arxiv_2609_36089.projective_of_flat_of_finitePresentation`
- `Papers.arxiv_2609_36089.isCotorsion_iff_ext_one_fractionRing_subsingleton` (Lemma 3.3)
- `Papers.arxiv_2609_36089.card_primeSpectrum_le_aleph0_iff_countable_span_fractionRing`
  (Lemma 3.4)
- `Papers.arxiv_2609_36089.exists_injective_prod_mem_classL_of_isCotorsion`,
  `Papers.arxiv_2609_36089.isCotorsion_subset_classC_of_isDedekindDomain` (Proposition 3.5)
-/

public section

noncomputable section

namespace Papers.arxiv_2609_36089

open CategoryTheory Opposite TensorProduct
open scoped Cardinal nonZeroDivisors

universe u

/-! ### Divisible and Finitely Presented Flat Modules over Dedekind Domains -/

section DivisibleInjective

/-- Over a Dedekind domain `R`, any `R`-module `E` divisible by all nonzero elements of `R` is
injective (`inverse_limits_note.tex:L412`). -/
theorem injective_of_divisible_of_isDedekindDomain {R E : Type u} [CommRing R]
    [IsDedekindDomain R] [AddCommGroup E] [Module R E]
    (hDiv : ∀ r : R, r ≠ 0 → ∀ y : E, ∃ x : E, r • x = y) :
    Module.Injective R E := by
  classical
  refine Module.Baer.injective fun I g ↦ ?_
  by_cases hI : I = ⊥
  · subst hI
    refine ⟨0, fun x hx ↦ ?_⟩
    have hx0 : (⟨x, hx⟩ : (⊥ : Ideal R)) = 0 := Subsingleton.elim _ _
    rw [hx0, map_zero, LinearMap.zero_apply]
  · obtain ⟨s, hs⟩ := (IsDedekindDomain.forall_projective_ideal I).out
    obtain ⟨d, hdI, hd0⟩ := I.ne_bot_iff.mp hI
    let d' : I := ⟨d, hdI⟩
    let F : Finset I := (s d').support
    have hcomm : ∀ (x : I) (j : I), d * s x j = x.1 * s d' j := fun x j ↦ by
      have h1 : s (d • x) = d • s x := map_smul s d x
      have h2 : s (x.1 • d') = x.1 • s d' := map_smul s x.1 d'
      have heq : d • x = x.1 • d' := Subtype.ext (mul_comm d x.1)
      have h3 := DFunLike.congr_fun (h1.symm.trans (congrArg s heq |>.trans h2)) j
      simpa [Finsupp.smul_apply, smul_eq_mul] using h3
    have hsupp : ∀ x : I, (s x).support ⊆ F := fun x j hj ↦ by
      have hxj : s x j ≠ 0 := Finsupp.mem_support_iff.mp hj
      by_contra hjF
      have hzero : s d' j = 0 := Finsupp.notMem_support_iff.mp hjF
      have hc := hcomm x j
      rw [hzero, mul_zero] at hc
      exact hxj ((mul_eq_zero.mp hc).resolve_left hd0)
    have hgx : ∀ x : I, g x = ∑ j ∈ F, s x j • g j := fun x ↦ by
      have hsx : ∑ j ∈ (s x).support, s x j • j = x := hs x
      have hsub : ∑ j ∈ (s x).support, s x j • j = ∑ j ∈ F, s x j • j :=
        Finset.sum_subset (hsupp x) fun j _ hj ↦ by
          rw [Finsupp.notMem_support_iff.mp hj, zero_smul]
      have hgx_eq : g x = g (∑ j ∈ F, s x j • j) := congrArg g (hsx.symm.trans hsub)
      rw [hgx_eq, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul g (s x j) j
    choose divE hdivE using fun j : I ↦ hDiv d hd0 (g j)
    let e : E := ∑ j ∈ F, s d' j • divE j
    refine ⟨LinearMap.toSpanSingleton R E e, fun x hx ↦ ?_⟩
    let x' : I := ⟨x, hx⟩
    change x • ∑ j ∈ F, s d' j • divE j = g x'
    rw [Finset.smul_sum, hgx x']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_smul, ← hcomm x' j, mul_comm d (s x' j), mul_smul, hdivE j]

/-- Every vector space over the fraction field `K` of a domain `R` is `R`-divisible. -/
theorem divisible_of_fractionRing_module {R K V : Type u} [CommRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V] :
    ∀ r : R, r ≠ 0 → ∀ y : V, ∃ x : V, r • x = y := fun r hr y ↦ by
  have hrK : algebraMap R K r ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hr
  refine ⟨(algebraMap R K r)⁻¹ • y, ?_⟩
  rw [← algebraMap_smul K r, smul_smul, mul_inv_cancel₀ hrK, one_smul]

/-- Quotients of `R`-divisible modules are `R`-divisible. -/
theorem divisible_quotient {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]
    (hDiv : ∀ r : R, r ≠ 0 → ∀ y : E, ∃ x : E, r • x = y) (N : Submodule R E) :
    ∀ r : R, r ≠ 0 → ∀ q : E ⧸ N, ∃ p : E ⧸ N, r • p = q := fun r hr q ↦ by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N q
  obtain ⟨x, hx⟩ := hDiv r hr y
  exact ⟨Submodule.Quotient.mk x, by rw [← Submodule.Quotient.mk_smul, hx]⟩

/-- Direct sums `ι →₀ E` of `R`-divisible modules are `R`-divisible. -/
theorem divisible_finsupp {R E : Type u} [CommRing R] [AddCommGroup E] [Module R E]
    {ι : Type u} (hDiv : ∀ r : R, r ≠ 0 → ∀ y : E, ∃ x : E, r • x = y) :
    ∀ r : R, r ≠ 0 → ∀ u : ι →₀ E, ∃ w : ι →₀ E, r • w = u := fun r hr u ↦ by
  classical
  refine Finsupp.induction u ⟨0, smul_zero r⟩ ?_
  intro i b v _ _ ⟨w, hw⟩
  obtain ⟨x, hx⟩ := hDiv r hr b
  refine ⟨Finsupp.single i x + w, ?_⟩
  rw [smul_add, Finsupp.smul_single, hx, hw]

/-- Arbitrary products `ι → E` of `R`-divisible modules are `R`-divisible. -/
theorem divisible_pi {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]
    {ι : Type*} (hDiv : ∀ r : R, r ≠ 0 → ∀ y : E, ∃ x : E, r • x = y) :
    ∀ r : R, r ≠ 0 → ∀ f : ι → E, ∃ g : ι → E, r • g = f := fun r hr f ↦ by
  choose g hg using fun i : ι ↦ hDiv r hr (f i)
  exact ⟨g, funext hg⟩

/-- Binary products of `R`-divisible modules are `R`-divisible. -/
theorem divisible_prod {R E₁ E₂ : Type u} [Ring R] [AddCommGroup E₁] [Module R E₁]
    [AddCommGroup E₂] [Module R E₂]
    (h₁ : ∀ r : R, r ≠ 0 → ∀ y : E₁, ∃ x : E₁, r • x = y)
    (h₂ : ∀ r : R, r ≠ 0 → ∀ y : E₂, ∃ x : E₂, r • x = y) :
    ∀ r : R, r ≠ 0 → ∀ z : E₁ × E₂, ∃ w : E₁ × E₂, r • w = z := fun r hr ⟨z₁, z₂⟩ ↦ by
  obtain ⟨x₁, hx₁⟩ := h₁ r hr z₁
  obtain ⟨x₂, hx₂⟩ := h₂ r hr z₂
  exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩

/-- Every finitely presented flat module over a commutative ring is projective. -/
theorem projective_of_flat_of_finitePresentation {R P : Type u} [CommRing R]
    [AddCommGroup P] [Module R P] [Module.Flat R P] [Module.FinitePresentation R P] :
    Module.Projective R P := by
  have hFlat : Module.IsFlat R P := Module.isFlat_iff_flat.mpr inferInstance
  obtain ⟨k, g, h, hgh⟩ := (Module.isFlat_iff R P).mp hFlat LinearMap.id
  have _ : Module.Projective R (Fin k →₀ R) :=
    Module.Projective.of_basis Finsupp.basisSingleOne
  exact Module.Projective.of_split g h hgh.symm

end DivisibleInjective

/-! ### Lemma 3.3: Fraction-Field `Ext¹` Test for Cotorsion Modules -/

section Lemma33

private theorem ext_one_subsingleton_finsupp_of_subsingleton {R M C : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup C] [Module R C] (J : Type u)
    (hExt : Subsingleton (Abelian.Ext.{u} (ModuleCat.of R M) (ModuleCat.of R C) 1)) :
    Subsingleton (Abelian.Ext.{u} (ModuleCat.of R (J →₀ M)) (ModuleCat.of R C) 1) := by
  classical
  let G : Type u := M →₀ R
  let π : G →ₗ[R] M := Finsupp.linearCombination R (id : M → M)
  have hπ : Function.Surjective π := fun m ↦
    ⟨Finsupp.single m 1, by dsimp only [π]; rw [Finsupp.linearCombination_single, id_eq, one_smul]⟩
  let L : Submodule R G := LinearMap.ker π
  let S₀ : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom L.subtype) (ModuleCat.ofHom (Y := M) π) (by ext; simp [L])
  have hS₀ : S₀.ShortExact :=
    ModuleCat.shortComplex_shortExact S₀ (fun x ↦ by simp [S₀, L]) L.injective_subtype hπ
  have hprojG : CategoryTheory.Projective S₀.X₂ :=
    ModuleCat.projective_of_free Finsupp.basisSingleOne
  have hLift₀ :=
    (Abelian.Ext.one_subsingleton_iff_of_projective (ModuleCat.of R C) S₀ hS₀ hprojG).mp hExt
  let ιJ : (J →₀ L) →ₗ[R] (J →₀ G) := Finsupp.mapRange.linearMap L.subtype
  let πJ : (J →₀ G) →ₗ[R] (J →₀ M) := Finsupp.mapRange.linearMap π
  have hιJ_inj : Function.Injective ιJ := fun u v huv ↦ by
    apply Finsupp.ext
    intro j
    exact L.injective_subtype (by simpa [ιJ] using DFunLike.congr_fun huv j)
  have hπJ_surj : Function.Surjective πJ := fun w ↦ by
    refine Finsupp.induction w ⟨0, map_zero πJ⟩ ?_
    intro j m v _ _ ⟨u, hu⟩
    obtain ⟨g, hg⟩ := hπ m
    refine ⟨Finsupp.single j g + u, ?_⟩
    rw [map_add, hu]
    dsimp only [πJ]
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, hg]
  have hexactJ : Function.Exact ιJ πJ := fun u ↦ by
    constructor
    · intro hu
      have hmem : ∀ j : J, u j ∈ L := fun j ↦ by
        rw [LinearMap.mem_ker]
        simpa [πJ] using DFunLike.congr_fun hu j
      let uL : J →₀ L :=
        Finsupp.onFinset u.support (fun j ↦ ⟨u j, hmem j⟩) fun j hj ↦
          Finsupp.mem_support_iff.mpr fun huj ↦ hj (Subtype.ext huj)
      refine ⟨uL, ?_⟩
      apply Finsupp.ext
      intro j
      simp [ιJ, uL]
    · rintro ⟨uL, rfl⟩
      apply Finsupp.ext
      intro j
      dsimp only [ιJ, πJ]
      rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange.linearMap_apply,
        Finsupp.mapRange_apply, Finsupp.mapRange_apply]
      exact (uL j).2
  let SJ : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom ιJ) (ModuleCat.ofHom πJ)
      (ModuleCat.hom_ext (LinearMap.ext fun u ↦ hexactJ.apply_apply_eq_zero u))
  have hSJ : SJ.ShortExact := ModuleCat.shortComplex_shortExact SJ hexactJ hιJ_inj hπJ_surj
  let bJG : Module.Basis (J × M) R (J →₀ G) :=
    Module.Basis.ofRepr (Finsupp.curryLinearEquiv R).symm
  have hprojJG : CategoryTheory.Projective SJ.X₂ := ModuleCat.projective_of_free bJG
  rw [Abelian.Ext.one_subsingleton_iff_of_projective (ModuleCat.of R C) SJ hSJ hprojJG]
  intro x₁
  let α : (J →₀ L) →ₗ[R] C := (Abelian.Ext.homEquiv₀ x₁).hom
  choose y hy using fun j : J ↦
    hLift₀ (Abelian.Ext.mk₀ (ModuleCat.ofHom (α.comp (Finsupp.lsingle j))))
  let β : J → (G →ₗ[R] C) := fun j ↦ (Abelian.Ext.homEquiv₀ (y j)).hom
  have hβ : ∀ (j : J) (l : L), β j l.1 = α (Finsupp.single j l) := fun j l ↦ by
    have hj : (Abelian.Ext.mk₀ S₀.f).comp (y j) (zero_add 0) =
        Abelian.Ext.mk₀ (ModuleCat.ofHom (α.comp (Finsupp.lsingle j))) := hy j
    rw [← Abelian.Ext.mk₀_homEquiv₀_apply (y j), Abelian.Ext.mk₀_comp_mk₀] at hj
    have hj_hom := congrArg ModuleCat.Hom.hom ((Abelian.Ext.mk₀_bijective _ _).1 hj)
    exact LinearMap.congr_fun hj_hom l
  let Φ : (J →₀ G) →ₗ[R] C := Finsupp.lsum R β
  refine ⟨Abelian.Ext.mk₀ (ModuleCat.ofHom Φ), ?_⟩
  have hcomp : SJ.f ≫ ModuleCat.ofHom Φ = Abelian.Ext.homEquiv₀ x₁ := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro j
    apply LinearMap.ext
    intro l
    change Φ (ιJ (Finsupp.single j l)) = α (Finsupp.single j l)
    have hsingle : ιJ (Finsupp.single j l) = Finsupp.single j l.1 := by
      simp [ιJ]
    rw [hsingle]
    dsimp only [Φ]
    rw [Finsupp.lsum_single]
    exact hβ j l
  change (Abelian.Ext.mk₀ SJ.f).comp (Abelian.Ext.mk₀ (ModuleCat.ofHom Φ)) (zero_add 0) = x₁
  rw [Abelian.Ext.mk₀_comp_mk₀, hcomp, Abelian.Ext.mk₀_homEquiv₀_apply]

/-- **Lemma 3.3** (`\label{lem:cotorsion-field}`,
`inverse_limits_note.tex:L323-329`): over a Dedekind domain `R` with fraction field `K`, an
`R`-module `C` belongs to `Cot(R)` (`Module.IsCotorsion R C`) if and only if
`Ext¹_R(K, C)` is a subsingleton. -/
theorem isCotorsion_iff_ext_one_fractionRing_subsingleton {R K C : Type u}
    [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup C] [Module R C] :
    Module.IsCotorsion R C ↔
      Subsingleton (Abelian.Ext.{u} (ModuleCat.of R K) (ModuleCat.of R C) 1) := by
  constructor
  · intro hC
    have _ : Module.IsTorsionFree R K :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr (IsFractionRing.injective R K)
    exact isCotorsion_iff_flat_ext_one_subsingleton.mp hC (ModuleCat.of R K) inferInstance
  · intro hExtK
    rw [isCotorsion_iff_flat_ext_one_subsingleton]
    intro F_cat hFlatF
    let F : Type u := F_cat
    have _ : Module.Flat R F := hFlatF
    let ιF : F →ₗ[R] K ⊗[R] F :=
      ((Algebra.linearMap R K).rTensor F).comp (TensorProduct.lid R F).symm.toLinearMap
    have hιF_inj : Function.Injective ιF :=
      (Module.Flat.rTensor_preserves_injective_linearMap (M := F)
        (Algebra.linearMap R K) (IsFractionRing.injective R K)).comp
        (TensorProduct.lid R F).symm.injective
    let J : Type u := Module.Basis.ofVectorSpaceIndex K (K ⊗[R] F)
    let eKF : (K ⊗[R] F) ≃ₗ[R] (J →₀ K) :=
      (Module.Basis.ofVectorSpace K (K ⊗[R] F)).repr.restrictScalars R
    have hSubJ : Subsingleton (Abelian.Ext.{u} (ModuleCat.of R (J →₀ K)) (ModuleCat.of R C) 1) :=
      ext_one_subsingleton_finsupp_of_subsingleton J hExtK
    have _ : Subsingleton
        (((Abelian.extFunctor 1).obj (op (ModuleCat.of R (J →₀ K)))).obj (ModuleCat.of R C)) :=
      hSubJ
    have hSubKF :
        Subsingleton (Abelian.Ext.{u} (ModuleCat.of R (K ⊗[R] F)) (ModuleCat.of R C) 1) :=
      (((Abelian.extFunctor 1).mapIso eKF.toModuleIso.symm.op).app
        (ModuleCat.of R C)).addCommGroupIsoToAddEquiv.subsingleton
    let N : Submodule R (K ⊗[R] F) := LinearMap.range ιF
    let S : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.mk (ModuleCat.ofHom ιF) (ModuleCat.ofHom N.mkQ)
        (ModuleCat.hom_ext (LinearMap.ext fun x ↦ N.mkQ_apply _ ▸
          (Submodule.Quotient.mk_eq_zero N).mpr ⟨x, rfl⟩))
    have hS : S.ShortExact :=
      ModuleCat.shortComplex_shortExact S
        (LinearMap.exact_iff.mpr N.ker_mkQ) hιF_inj N.mkQ_surjective
    have hpd1 : HasProjectiveDimensionLE S.X₃ 1 :=
      (TauCeti.globalDimension_le_iff_hasProjectiveDimensionLE.{u} R 1).mp
        IsDedekindDomain.globalDimension_le_one S.X₃
    have _ : HasProjectiveDimensionLT S.X₃ 2 := hpd1
    refine ⟨fun e₁ e₂ ↦ ?_⟩
    suffices ∀ e : Abelian.Ext.{u} S.X₁ (ModuleCat.of R C) 1, e = 0 by
      exact (this e₁).trans (this e₂).symm
    intro e
    have hδ0 : hS.extClass.comp e (rfl : 1 + 1 = 2) = 0 :=
      Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ 2 le_rfl
    obtain ⟨x₂, hx₂⟩ :=
      Abelian.Ext.contravariant_sequence_exact₁ hS (ModuleCat.of R C) e (rfl : 1 + 1 = 2) hδ0
    rw [← hx₂, hSubKF.elim x₂ 0, Abelian.Ext.comp_zero]

end Lemma33

/-! ### Lemma 3.4: Countability of `PrimeSpectrum R` vs Countable Generation of `K` -/

section Lemma34

private theorem list_prod_mem_ideal_prod {R : Type u} [CommRing R] :
    ∀ (l : List (Ideal R)) (f : ∀ I : Ideal R, I ∈ l → R),
      (∀ I (hI : I ∈ l), f I hI ∈ I) →
      (l.attach.map fun x ↦ f x.1 x.2).prod ∈ l.prod
  | [], _, _ => by
      simp [Ideal.one_eq_top]
  | I :: ls, f, hf => by
      simp only [List.attach_cons, List.map_cons, List.map_map, List.prod_cons]
      refine Ideal.mul_mem_mul (hf I List.mem_cons_self) ?_
      exact list_prod_mem_ideal_prod ls (fun J hJ ↦ f J (List.mem_cons_of_mem I hJ))
        (fun J hJ ↦ hf J (List.mem_cons_of_mem I hJ))

/-- **Lemma 3.4** (`\label{lem:fraction-countability}`, `inverse_limits_note.tex:L348-351`):
for a Dedekind domain `R` with fraction field `K`, `#(PrimeSpectrum R) ≤ ℵ₀` if and only if `K`
is at most countably generated as an `R`-module. -/
theorem card_primeSpectrum_le_aleph0_iff_countable_span_fractionRing {R K : Type u}
    [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] :
    #(PrimeSpectrum R) ≤ ℵ₀ ↔ ∃ S : Set K, S.Countable ∧ Submodule.span R S = ⊤ := by
  classical
  rw [Cardinal.mk_le_aleph0_iff]
  constructor
  · intro hCnt
    let Ω := { p : PrimeSpectrum R // p.asIdeal ≠ ⊥ }
    have _ : Countable Ω := Subtype.countable
    choose c hc_mem hc_ne using fun p : Ω ↦ p.1.asIdeal.ne_bot_iff.mp p.2
    let S : Set K := Set.range fun l : List Ω ↦ (algebraMap R K (l.map c).prod)⁻¹
    refine ⟨S, Set.countable_range _, eq_top_iff.mpr fun x _ ↦ ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    let J : Ideal R := Ideal.span {b}
    have hJ0 : J ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hb0
    let M : Multiset (Ideal R) := UniqueFactorizationMonoid.normalizedFactors J
    obtain ⟨mList, hmList⟩ := Quot.exists_rep M
    have hm_mem : ∀ q ∈ mList, q.IsPrime ∧ J ≤ q ∧ q ≠ ⊥ := fun q hq ↦ by
      have hqM : q ∈ M := hmList ▸ Multiset.mem_coe.mpr hq
      obtain ⟨hqp, hJq⟩ := (Ideal.mem_normalizedFactors_iff hJ0).mp hqM
      refine ⟨hqp, hJq, fun hbot ↦ hJ0 (le_bot_iff.mp (hbot ▸ hJq))⟩
    let toΩ : ∀ q : Ideal R, q ∈ mList → Ω :=
      fun q hq ↦ ⟨⟨q, (hm_mem q hq).1⟩, (hm_mem q hq).2.2⟩
    let l : List Ω := mList.attach.map fun x ↦ toΩ x.1 x.2
    have hl_prod : (l.map c).prod ∈ J := by
      have hprod_eq : mList.prod = J := by
        have h1 : (mList : Multiset (Ideal R)).prod = M.prod := congrArg Multiset.prod hmList
        simpa using h1.trans (Ideal.prod_normalizedFactors_eq_self hJ0)
      rw [← hprod_eq]
      have hmap : l.map c = mList.attach.map (fun x ↦ c (toΩ x.1 x.2)) := by
        simp [l]
      rw [hmap]
      exact list_prod_mem_ideal_prod mList (fun q hq ↦ c (toΩ q hq))
        (fun q hq ↦ hc_mem (toΩ q hq))
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hl_prod
    have hprod_ne : ∀ ls : List Ω, (ls.map c).prod ≠ 0 := by
      intro ls
      induction ls with
      | nil => exact one_ne_zero
      | cons hd tl ih =>
        simp only [List.map_cons, List.prod_cons]
        exact mul_ne_zero (hc_ne hd) ih
    have huK_ne : algebraMap R K (l.map c).prod ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr (hprod_ne l)
    have hbK_ne : algebraMap R K b ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb0
    have hx_eq :
        algebraMap R K a / algebraMap R K b =
          (a * r) • (algebraMap R K (l.map c).prod)⁻¹ := by
      have hu_eq : algebraMap R K (l.map c).prod = algebraMap R K b * algebraMap R K r := by
        rw [hr, map_mul]
      apply mul_right_cancel₀ huK_ne
      rw [Algebra.smul_def, map_mul, div_eq_mul_inv, mul_assoc
        (algebraMap R K a * algebraMap R K r), inv_mul_cancel₀ huK_ne, mul_one, hu_eq]
      calc
        (algebraMap R K a * (algebraMap R K b)⁻¹) *
            (algebraMap R K b * algebraMap R K r)
            = algebraMap R K a * ((algebraMap R K b)⁻¹ * algebraMap R K b) *
                algebraMap R K r := by ring
        _ = algebraMap R K a * algebraMap R K r := by rw [inv_mul_cancel₀ hbK_ne, mul_one]
    rw [hx_eq]
    exact Submodule.smul_mem _ (a * r) (Submodule.subset_span ⟨l, rfl⟩)
  · rintro ⟨S, hS_cnt, hS_top⟩
    have hS_ne : S.Nonempty := by
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty.mp hEmp, Submodule.span_empty] at hS_top
      have h10 : (1 : K) ∈ (⊥ : Submodule R K) := hS_top.symm ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at h10
      exact one_ne_zero h10
    obtain ⟨g, rfl⟩ := hS_cnt.exists_eq_range hS_ne
    choose a b hb hab using fun n : ℕ ↦ IsFractionRing.div_surjective (A := R) (g n)
    let F : ℕ → Set (Ideal R) := fun n ↦
      { q : Ideal R | q ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b n}) }
    have hF_cnt : ({⊥} ∪ ⋃ n : ℕ, F n : Set (Ideal R)).Countable :=
      (Set.countable_singleton ⊥).union
        (Set.countable_iUnion fun n ↦ (Multiset.finite_toSet _).countable)
    have himg : Set.range PrimeSpectrum.asIdeal ⊆ {⊥} ∪ ⋃ n : ℕ, F n := by
      rintro _ ⟨p, rfl⟩
      by_cases hp0 : p.asIdeal = ⊥
      · exact Or.inl hp0
      · refine Or.inr (Set.mem_iUnion.mpr ?_)
        by_contra! hnone
        have hbn_notMem : ∀ n : ℕ, b n ∉ p.asIdeal := fun n hbn ↦ by
          have hb0 : b n ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (hb n)
          have hJ0 : Ideal.span {b n} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hb0
          exact hnone n ((Ideal.mem_normalizedFactors_iff hJ0).mpr
            ⟨p.isPrime, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbn)⟩)
        obtain ⟨r, hr_mem, hr0⟩ := p.asIdeal.ne_bot_iff.mp hp0
        have hrK_ne : algebraMap R K r ≠ 0 :=
          (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hr0
        have hinv_mem : (algebraMap R K r)⁻¹ ∈ Submodule.span R (Set.range g) :=
          hS_top.symm ▸ Submodule.mem_top
        obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hinv_mem
        let B : R := ∏ n ∈ c.support, b n
        have hB_notMem : B ∉ p.asIdeal := by
          dsimp only [B]
          refine Finset.prod_induction b (· ∉ p.asIdeal)
            (fun _ _ hx hy ↦ p.isPrime.mul_notMem hx hy) p.isPrime.one_notMem
            (fun n _ ↦ hbn_notMem n)
        have hterm_int : ∀ n ∈ c.support,
            ∃ t : R, algebraMap R K B * (c n • g n) = algebraMap R K t := fun n hn ↦ by
          let rest : R := ∏ m ∈ c.support.erase n, b m
          have hB_fac : B = b n * rest := (Finset.mul_prod_erase c.support _ hn).symm
          have hbnK_ne : algebraMap R K (b n) ≠ 0 :=
            (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr
              (mem_nonZeroDivisors_iff_ne_zero.mp (hb n))
          refine ⟨c n * a n * rest, ?_⟩
          rw [← hab n, Algebra.smul_def, hB_fac, map_mul, map_mul, map_mul]
          calc
            (algebraMap R K (b n) * algebraMap R K rest) *
                (algebraMap R K (c n) * (algebraMap R K (a n) / algebraMap R K (b n)))
                = algebraMap R K (c n) * algebraMap R K (a n) * algebraMap R K rest *
                    (algebraMap R K (b n) / algebraMap R K (b n)) := by ring
            _ = algebraMap R K (c n) * algebraMap R K (a n) * algebraMap R K rest := by
                  rw [div_self hbnK_ne, mul_one]
        choose t ht using hterm_int
        have hB_inv :
            algebraMap R K B * (algebraMap R K r)⁻¹ =
              algebraMap R K (∑ n ∈ c.support.attach, t n.1 n.2) := by
          rw [← hc, Finsupp.sum, Finset.mul_sum, map_sum, ← Finset.sum_attach c.support]
          exact Finset.sum_congr rfl fun n _ ↦ ht n.1 n.2
        have hB_eq : B = (∑ n ∈ c.support.attach, t n.1 n.2) * r := by
          apply IsFractionRing.injective R K
          rw [map_mul, ← hB_inv, mul_assoc, inv_mul_cancel₀ hrK_ne, mul_one]
        exact hB_notMem (hB_eq ▸ p.asIdeal.mul_mem_left _ hr_mem)
    have _ : Countable (Set.range PrimeSpectrum.asIdeal) := (hF_cnt.mono himg).to_subtype
    exact Function.Injective.countable (f := Set.rangeFactorization PrimeSpectrum.asIdeal)
      fun _ _ h ↦ PrimeSpectrum.ext (congrArg Subtype.val h)

end Lemma34

/-! ### Proposition 3.5: Stabilization `D × C ∈ 𝓛_R` for Cotorsion Modules -/

section Proposition35

/-- **Proposition 3.5** (`\label{prop:stabilization}`,
`inverse_limits_note.tex:L377-381`): over a Dedekind domain `R`, for every cotorsion `R`-module
`C`, there exists an injective `R`-module `D` such that `D × C ∈ 𝓛_R`
(`IsCountableSurjectiveInjectiveLimit R (D × C)`). -/
theorem exists_injective_prod_mem_classL_of_isCotorsion {R C : Type u}
    [CommRing R] [IsDedekindDomain R] [AddCommGroup C] [Module R C]
    (hC : Module.IsCotorsion R C) :
    ∃ (D : Type u) (_ : AddCommGroup D) (_ : Module R D),
      Module.Injective R D ∧ IsCountableSurjectiveInjectiveLimit R (D × C) := by
  classical
  let F : Type u := C →₀ R
  let s : F →ₗ[R] C := Finsupp.linearCombination R (id : C → C)
  have hs : Function.Surjective s := fun c ↦
    ⟨Finsupp.single c 1, by dsimp only [s]; rw [Finsupp.linearCombination_single, id_eq, one_smul]⟩
  have hF_tf : ∀ (r : R) (f : F), r • f = 0 → r = 0 ∨ f = 0 := fun r f hrf ↦ by
    by_cases hr : r = 0
    · exact Or.inl hr
    · refine Or.inr (Finsupp.ext fun c ↦ ?_)
      have hc : r * f c = 0 := by
        have h1 : (r • f) c = 0 := DFunLike.congr_fun hrf c
        rwa [Finsupp.smul_apply, smul_eq_mul] at h1
      exact (mul_eq_zero.mp hc).resolve_left hr
  let P : Type u := ℕ → F
  let U : Submodule R P :=
    { carrier := { x : P | { n : ℕ | x n ≠ 0 }.Finite }
      zero_mem' := by
        change { n : ℕ | (0 : F) ≠ 0 }.Finite
        simp
      add_mem' := fun {x y} hx hy ↦ (hx.union hy).subset fun n hn ↦ by
        by_contra hnot
        obtain ⟨hx0, hy0⟩ := not_or.mp hnot
        have hx0' : x n = 0 := not_not.mp hx0
        have hy0' : y n = 0 := not_not.mp hy0
        apply hn
        change x n + y n = 0
        rw [hx0', hy0', add_zero]
      smul_mem' := fun r {x} hx ↦ hx.subset fun n hn hx0 ↦ hn (by
        change r • x n = 0
        rw [hx0, smul_zero]) }
  let H : Type u := P ⧸ U
  let diagP : F →ₗ[R] P := LinearMap.pi fun _ : ℕ ↦ LinearMap.id
  let j : F →ₗ[R] H := U.mkQ.comp diagP
  have hj_inj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hfin : { n : ℕ | f ≠ 0 }.Finite := (Submodule.Quotient.mk_eq_zero U).mp hf
    by_contra hf0
    have huniv : ({ n : ℕ | f ≠ 0 } : Set ℕ) = Set.univ := Set.eq_univ_of_forall fun _ ↦ hf0
    exact Set.infinite_univ (huniv ▸ hfin)
  let Qj : Type u := H ⧸ LinearMap.range j
  have _ : Module.IsTorsionFree R Qj := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r q hrq
    by_cases hr : r = 0
    · exact Or.inl hr
    · refine Or.inr ?_
      obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range j) q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U h
      have hmem : r • U.mkQ x ∈ LinearMap.range j :=
        (Submodule.Quotient.mk_eq_zero (LinearMap.range j)).mp hrq
      obtain ⟨f, hf⟩ := hmem
      have hmk_diff : U.mkQ (r • x - diagP f) = 0 := by
        rw [map_sub, map_smul]
        exact sub_eq_zero.mpr hf.symm
      have hdiffU : r • x - diagP f ∈ U :=
        (Submodule.Quotient.mk_eq_zero U).mp hmk_diff
      let S : Set ℕ := { n : ℕ | r • x n - f ≠ 0 }
      have hS_fin : S.Finite := hdiffU
      obtain ⟨n₀, hn₀⟩ := (Set.infinite_univ.sdiff hS_fin).nonempty
      have hn₀_eq : r • x n₀ = f := sub_eq_zero.mp (not_not.mp hn₀.2)
      have hx_diff : x - diagP (x n₀) ∈ U := by
        refine hS_fin.subset fun n hn hnot ↦ hn ?_
        have hnx : r • x n = f := sub_eq_zero.mp hnot
        have hr0 : r • (x n - x n₀) = 0 := by rw [smul_sub, hnx, hn₀_eq, sub_self]
        exact (hF_tf r (x n - x n₀) hr0).resolve_left hr
      have hmk_eq : U.mkQ x = j (x n₀) :=
        sub_eq_zero.mp ((Submodule.Quotient.mk_eq_zero U).mpr hx_diff)
      exact (Submodule.Quotient.mk_eq_zero (LinearMap.range j)).mpr ⟨x n₀, hmk_eq.symm⟩
  have hExtQj : Subsingleton (Abelian.Ext.{u} (ModuleCat.of R Qj) (ModuleCat.of R C) 1) :=
    isCotorsion_iff_flat_ext_one_subsingleton.mp hC (ModuleCat.of R Qj) inferInstance
  let Sj : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom j) (ModuleCat.ofHom (LinearMap.range j).mkQ)
      (ModuleCat.hom_ext (LinearMap.ext fun f ↦
        (Submodule.Quotient.mk_eq_zero (LinearMap.range j)).mpr ⟨f, rfl⟩))
  have hSj : Sj.ShortExact :=
    ModuleCat.shortComplex_shortExact Sj
      (LinearMap.exact_iff.mpr (LinearMap.range j).ker_mkQ)
      hj_inj (LinearMap.range j).mkQ_surjective
  have hδs : hSj.extClass.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom s)) (add_comm 1 0) = 0 :=
    hExtQj.elim _ 0
  obtain ⟨yφ, hyφ⟩ :=
    Abelian.Ext.contravariant_sequence_exact₁ hSj (ModuleCat.of R C)
      (Abelian.Ext.mk₀ (ModuleCat.ofHom s)) (add_comm 1 0) hδs
  let φ : H →ₗ[R] C := (Abelian.Ext.homEquiv₀ yφ).hom
  have hφj : φ.comp j = s := by
    have hy' : (Abelian.Ext.mk₀ Sj.f).comp yφ (zero_add 0) =
        Abelian.Ext.mk₀ (ModuleCat.ofHom s) := hyφ
    rw [← Abelian.Ext.mk₀_homEquiv₀_apply yφ, Abelian.Ext.mk₀_comp_mk₀] at hy'
    exact congrArg ModuleCat.Hom.hom ((Abelian.Ext.mk₀_bijective _ _).1 hy')
  have hφ_surj : Function.Surjective φ := fun c ↦ by
    obtain ⟨f, hf⟩ := hs c
    exact ⟨j f, by rw [← LinearMap.comp_apply, hφj, hf]⟩
  let πC : P →ₗ[R] C := φ.comp U.mkQ
  have hπC_surj : Function.Surjective πC := hφ_surj.comp U.mkQ_surjective
  let V : Submodule R P := LinearMap.ker πC
  have hUV : U ≤ V := fun x hx ↦ by
    have hmk0 : U.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hx
    change φ (U.mkQ x) = 0
    rw [hmk0, map_zero]
  let trunc : ℕ → (P →ₗ[R] P) := fun n ↦
    { toFun := fun x k ↦ if k < n then x k else 0
      map_add' := fun x y ↦ funext fun k ↦ by
        change (if k < n then x k + y k else 0) =
          (if k < n then x k else 0) + (if k < n then y k else 0)
        by_cases h : k < n <;> simp [h]
      map_smul' := fun r x ↦ funext fun k ↦ by
        change (if k < n then r • x k else 0) = r • (if k < n then x k else 0)
        by_cases h : k < n <;> simp [h] }
  have htrunc_U : ∀ (n : ℕ) (x : P), trunc n x ∈ U := fun n x ↦
    (Set.finite_Iio n).subset fun k hk ↦ by
      by_contra hkn
      have hnot : ¬ k < n := hkn
      apply hk
      change (if k < n then x k else 0) = 0
      simp [hnot]
  have htrunc_V : ∀ (n : ℕ) (x : P), trunc n x ∈ V := fun n x ↦ hUV (htrunc_U n x)
  let V_sub : ℕ → Submodule R V := fun n ↦
    { carrier := { v : V | ∀ k < n, v.1 k = 0 }
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {u v} hu hv k hk ↦ by
        change u.1 k + v.1 k = 0
        rw [hu k hk, hv k hk, add_zero]
      smul_mem' := fun r {u} hu k hk ↦ by
        change r • u.1 k = 0
        rw [hu k hk, smul_zero] }
  have hV_sub_zero : V_sub 0 = ⊤ := eq_top_iff.mpr fun _ _ _ hk ↦ absurd hk (Nat.not_lt_zero _)
  have hV_sub_anti : Antitone V_sub := fun _ _ hle _ hv k hk ↦ hv k (lt_of_lt_of_le hk hle)
  have _ : Module.IsTorsionFree R V := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r v hrv
    by_cases hr : r = 0
    · exact Or.inl hr
    · refine Or.inr (Subtype.ext (funext fun k ↦ ?_))
      have hk : r • v.1 k = 0 := congrFun (congrArg Subtype.val hrv) k
      exact (hF_tf r (v.1 k) hk).resolve_left hr
  let K : Type u := FractionRing R
  let D : Type u := K ⊗[R] V
  have hDivD : ∀ r : R, r ≠ 0 → ∀ y : D, ∃ x : D, r • x = y :=
    divisible_of_fractionRing_module (R := R) (K := K) (V := D)
  have hInjD : Module.Injective R D := injective_of_divisible_of_isDedekindDomain hDivD
  let ιV : V →ₗ[R] D :=
    ((Algebra.linearMap R K).rTensor V).comp (TensorProduct.lid R V).symm.toLinearMap
  have hιV_inj : Function.Injective ιV :=
    (Module.Flat.rTensor_preserves_injective_linearMap (M := V)
      (Algebra.linearMap R K) (IsFractionRing.injective R K)).comp
      (TensorProduct.lid R V).symm.injective
  let W_sub : ℕ → Submodule R D := fun n ↦ (V_sub n).map ιV
  have hW_zero : W_sub 0 = LinearMap.range ιV := by
    change (V_sub 0).map ιV = LinearMap.range ιV
    rw [hV_sub_zero, Submodule.map_top]
  have hW_anti : Antitone W_sub := fun _ _ hle ↦ Submodule.map_mono (hV_sub_anti hle)
  let I_mod : ℕ → Type u := fun n ↦ D ⧸ W_sub n
  have hInjI : ∀ n : ℕ, Module.Injective R (I_mod n) := fun n ↦
    injective_of_divisible_of_isDedekindDomain (divisible_quotient hDivD (W_sub n))
  let p_mod : ∀ n : ℕ, I_mod (n + 1) →ₗ[R] I_mod n :=
    fun n ↦ Submodule.factor (hW_anti (Nat.le_succ n))
  have hp_surj : ∀ n : ℕ, Function.Surjective (p_mod n) := fun n q ↦ by
    obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective (W_sub n) q
    exact ⟨Submodule.Quotient.mk d, rfl⟩
  let L := towerLimitSubmodule p_mod
  have hL_mem : IsCountableSurjectiveInjectiveLimit R L :=
    isCountableSurjectiveInjectiveLimit_iff_exists_tower.mpr
      ⟨I_mod, inferInstance, inferInstance, hInjI, p_mod, hp_surj, ⟨LinearEquiv.refl R L⟩⟩
  let embD : D →ₗ[R] L :=
    (LinearMap.pi fun n : ℕ ↦ (W_sub n).mkQ).codRestrict (towerLimitSubmodule p_mod) fun _ _ ↦ rfl
  have hembD_inj : Function.Injective embD := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    have hd0 : (W_sub 0).mkQ d = 0 := congrFun (congrArg Subtype.val hd) 0
    have hd_mem0 : d ∈ LinearMap.range ιV := hW_zero ▸ (Submodule.Quotient.mk_eq_zero _).mp hd0
    obtain ⟨v, rfl⟩ := hd_mem0
    have hv_zero : v = 0 := by
      apply Subtype.ext
      funext k
      have hk1 : (W_sub (k + 1)).mkQ (ιV v) = 0 :=
        congrFun (congrArg Subtype.val hd) (k + 1)
      obtain ⟨v', hv'_mem, hv'_eq⟩ := (Submodule.Quotient.mk_eq_zero _).mp hk1
      have hvv' : v = v' := hιV_inj hv'_eq.symm
      exact hvv' ▸ hv'_mem k (Nat.lt_succ_self k)
    rw [hv_zero, map_zero]
  let truncV : ℕ → (P →ₗ[R] V) := fun n ↦ (trunc n).codRestrict V (htrunc_V n)
  let embP : P →ₗ[R] L :=
    (LinearMap.pi fun n : ℕ ↦ (W_sub n).mkQ.comp (ιV.comp (truncV n))).codRestrict
      (towerLimitSubmodule p_mod) fun x n ↦ by
        change (W_sub n).mkQ (ιV (truncV (n + 1) x)) = (W_sub n).mkQ (ιV (truncV n x))
        rw [← sub_eq_zero, ← map_sub, ← map_sub, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        refine ⟨truncV (n + 1) x - truncV n x, fun k hk ↦ ?_, rfl⟩
        have hk1 : k < n + 1 := Nat.lt_succ_of_lt hk
        change (if k < n + 1 then x k else 0) - (if k < n then x k else 0) = 0
        simp only [hk1, hk, ↓reduceIte, sub_self]
  have hembP_inj : Function.Injective embP := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    funext k
    have hk1 : (W_sub (k + 1)).mkQ (ιV (truncV (k + 1) x)) = 0 :=
      congrFun (congrArg Subtype.val hx) (k + 1)
    obtain ⟨v', hv'_mem, hv'_eq⟩ := (Submodule.Quotient.mk_eq_zero _).mp hk1
    have htv : truncV (k + 1) x = v' := hιV_inj hv'_eq.symm
    have hxk : (truncV (k + 1) x).1 k = 0 := htv ▸ hv'_mem k (Nat.lt_succ_self k)
    change (if k < k + 1 then x k else 0) = 0 at hxk
    change x k = 0
    simpa only [Nat.lt_succ_self k, ↓reduceIte] using hxk
  have hembP_V : ∀ v : V, embP v.1 = embD (ιV v) := fun v ↦ by
    apply Subtype.ext
    funext n
    change (W_sub n).mkQ (ιV (truncV n v.1)) = (W_sub n).mkQ (ιV v)
    rw [← sub_eq_zero, ← map_sub, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨truncV n v.1 - v, fun k hk ↦ ?_, rfl⟩
    change (if k < n then v.1 k else 0) - v.1 k = 0
    simp only [hk, ↓reduceIte, sub_self]
  have hker0_eq : ∀ y : L, y.1 0 = 0 → ∃ x : P, embP x = y := fun y hy0 ↦ by
    have hproj0 : ∀ (n : ℕ) (d : D), (W_sub n).mkQ d = y.1 n → (W_sub 0).mkQ d = y.1 0 := by
      intro n
      induction n with
      | zero => exact fun _ h ↦ h
      | succ n ih =>
        intro d hd
        apply ih d
        have hstep : p_mod n ((W_sub (n + 1)).mkQ d) = (W_sub n).mkQ d := rfl
        rw [← hstep, hd]
        exact y.2 n
    have hy_mem0 : ∀ n : ℕ, ∃ v : V, (W_sub n).mkQ (ιV v) = y.1 n := fun n ↦ by
      obtain ⟨d, hd⟩ := Submodule.Quotient.mk_surjective (W_sub n) (y.1 n)
      have hd0 : (W_sub 0).mkQ d = 0 := (hproj0 n d hd).trans hy0
      obtain ⟨v, rfl⟩ := hW_zero ▸ (Submodule.Quotient.mk_eq_zero (W_sub 0)).mp hd0
      exact ⟨v, hd⟩
    choose v hv using hy_mem0
    have hv_step : ∀ n k : ℕ, k < n → (v (n + 1)).1 k = (v n).1 k := fun n k hk ↦ by
      have hcompat : p_mod n (y.1 (n + 1)) = y.1 n := y.2 n
      rw [← hv (n + 1), ← hv n] at hcompat
      have hsub : (W_sub n).mkQ (ιV (v (n + 1) - v n)) = 0 := by
        rw [map_sub, map_sub]
        exact sub_eq_zero.mpr hcompat
      obtain ⟨w, hw_mem, hw_eq⟩ := (Submodule.Quotient.mk_eq_zero (W_sub n)).mp hsub
      have hvw : v (n + 1) - v n = w := hιV_inj hw_eq.symm
      have hwk : (v (n + 1) - v n).1 k = 0 := hvw.symm ▸ hw_mem k hk
      exact sub_eq_zero.mp hwk
    have hv_stab : ∀ (k m : ℕ), k < m → (v m).1 k = (v (k + 1)).1 k := by
      intro k m hkm
      induction m with
      | zero => exact absurd hkm (Nat.not_lt_zero _)
      | succ m ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkm) with rfl | hlt
        · rfl
        · exact (hv_step m k hlt).trans (ih hlt)
    let x : P := fun k ↦ (v (k + 1)).1 k
    refine ⟨x, Subtype.ext (funext fun n ↦ ?_)⟩
    rw [← hv n]
    change (W_sub n).mkQ (ιV (truncV n x)) = (W_sub n).mkQ (ιV (v n))
    rw [← sub_eq_zero, ← map_sub, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨truncV n x - v n, fun k hk ↦ ?_, rfl⟩
    change (if k < n then (v (k + 1)).1 k else 0) - (v n).1 k = 0
    simp only [hk, ↓reduceIte, hv_stab k n hk, sub_self]
  let qMap : P →ₗ[R] L ⧸ LinearMap.range embD := (LinearMap.range embD).mkQ.comp embP
  have hqMap_surj : Function.Surjective qMap := fun q ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range embD) q
    obtain ⟨d, hd⟩ := Submodule.Quotient.mk_surjective (W_sub 0) (y.1 0)
    have hy0 : (y - embD d).1 0 = 0 := by
      change y.1 0 - (W_sub 0).mkQ d = 0
      rw [Submodule.mkQ_apply, hd, sub_self]
    obtain ⟨x, hx⟩ := hker0_eq (y - embD d) hy0
    refine ⟨x, ?_⟩
    change (LinearMap.range embD).mkQ (embP x) = (LinearMap.range embD).mkQ y
    rw [hx, map_sub]
    have h0 : (LinearMap.range embD).mkQ (embD d) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨d, rfl⟩
    rw [h0, sub_zero]
  have hqMap_ker : LinearMap.ker qMap = V := by
    ext x
    rw [LinearMap.mem_ker]
    change (LinearMap.range embD).mkQ (embP x) = 0 ↔ x ∈ V
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨d, hd⟩
      have hd0 : (W_sub 0).mkQ d = 0 := by
        have h0 := congrFun (congrArg Subtype.val hd) 0
        change (W_sub 0).mkQ d = (W_sub 0).mkQ (ιV (truncV 0 x)) at h0
        have ht0 : truncV 0 x = 0 := Subtype.ext (funext fun k ↦ by
          change (if k < 0 then x k else 0) = 0
          simp)
        rw [ht0, map_zero, map_zero] at h0
        exact h0
      obtain ⟨v, rfl⟩ := hW_zero ▸ (Submodule.Quotient.mk_eq_zero (W_sub 0)).mp hd0
      have hxv : x = v.1 := hembP_inj (hd.symm.trans (hembP_V v).symm)
      exact hxv ▸ v.2
    · intro hxV
      exact ⟨ιV ⟨x, hxV⟩, (hembP_V ⟨x, hxV⟩).symm⟩
  let eLD_C : (L ⧸ LinearMap.range embD) ≃ₗ[R] C :=
    (qMap.quotKerEquivOfSurjective hqMap_surj).symm.trans
      ((Submodule.quotEquivOfEq _ _ hqMap_ker).trans
        (πC.quotKerEquivOfSurjective hπC_surj))
  have _ : Module.Injective R D := hInjD
  obtain ⟨retD, hretD⟩ := Module.Injective.out embD hembD_inj LinearMap.id
  let projC_Q : L →ₗ[R] L ⧸ LinearMap.range embD := (LinearMap.range embD).mkQ
  let projC : L →ₗ[R] C := eLD_C.toLinearMap.comp projC_Q
  let remL : L →ₗ[R] L := LinearMap.id - embD.comp retD
  have hvanish : ∀ d : D, remL (embD d) = 0 := fun d ↦ by
    change embD d - embD (retD (embD d)) = 0
    rw [hretD d, LinearMap.id_apply, sub_self]
  let secQ : (L ⧸ LinearMap.range embD) →ₗ[R] L :=
    (LinearMap.range embD).liftQ remL fun y hy ↦ by
      obtain ⟨d, rfl⟩ := hy
      exact hvanish d
  let secC : C →ₗ[R] L := secQ.comp eLD_C.symm.toLinearMap
  have hret_secQ : ∀ q : L ⧸ LinearMap.range embD, retD (secQ q) = 0 := fun q ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range embD) q
    change retD (y - embD (retD y)) = 0
    rw [map_sub, hretD (retD y), LinearMap.id_apply, sub_self]
  have hproj_secQ : ∀ q : L ⧸ LinearMap.range embD, projC_Q (secQ q) = q := fun q ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range embD) q
    change projC_Q (y - embD (retD y)) = projC_Q y
    rw [map_sub]
    have h0 : projC_Q (embD (retD y)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨retD y, rfl⟩
    rw [h0, sub_zero]
  let eProd : (D × C) ≃ₗ[R] L :=
    LinearEquiv.ofLinearMap
      (embD.coprod secC)
      (retD.prod projC)
      (LinearMap.ext fun y ↦ by
        change embD (retD y) + secQ (eLD_C.symm (eLD_C (projC_Q y))) = y
        rw [eLD_C.symm_apply_apply]
        change embD (retD y) + (y - embD (retD y)) = y
        exact add_sub_cancel _ _)
      (LinearMap.ext fun ⟨d, c⟩ ↦ Prod.ext
        (by
          change retD (embD d + secQ (eLD_C.symm c)) = d
          rw [map_add, hretD d, LinearMap.id_apply, hret_secQ, add_zero])
        (by
          change eLD_C (projC_Q (embD d + secQ (eLD_C.symm c))) = c
          rw [map_add]
          have h0 : projC_Q (embD d) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨d, rfl⟩
          rw [h0, zero_add, hproj_secQ, eLD_C.apply_symm_apply]))
  exact ⟨D, inferInstance, inferInstance, hInjD, hL_mem.of_linearEquiv eProd.symm⟩

/-- **Proposition 3.5, consequence** (`\label{prop:stabilization}`,
`inverse_limits_note.tex:L380-381`): over any Dedekind domain `R`, every cotorsion `R`-module
belongs to `𝓒_R` (`Cot(R) ⊆ 𝓒_R`). -/
theorem isCotorsion_subset_classC_of_isDedekindDomain {R C : Type u}
    [CommRing R] [IsDedekindDomain R] [AddCommGroup C] [Module R C]
    (hC : Module.IsCotorsion R C) :
    IsSummandOfCountableSurjectiveInjectiveLimit R C := by
  obtain ⟨D, _, _, _, hDC⟩ := exists_injective_prod_mem_classL_of_isCotorsion hC
  exact isSummandOfCountableSurjectiveInjectiveLimit_iff_exists_prod_left.mpr
    ⟨D, inferInstance, inferInstance, hDC⟩

end Proposition35

end Papers.arxiv_2609_36089

end
