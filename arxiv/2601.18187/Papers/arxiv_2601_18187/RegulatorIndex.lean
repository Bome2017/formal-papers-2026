module

/- Source paper attribution (adapted work):
Mabud Ali Sarkar, "On the Image of the p-adic Logarithm on Annuli of Principal Units",
arXiv:2601.18187v1 (2026-01-26), https://arxiv.org/abs/2601.18187.
Copyright (c) 2026 Mabud Ali Sarkar (retained under CC BY 4.0).
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Source material is provided without warranties (CC BY 4.0 Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint.
Distributed without endorsement by the original creator. -/

public import PaperLib.NumberTheory.LocalField.CyclotomicRamification
public import PaperLib.NumberTheory.LocalField.PrincipalLogarithm
public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Papers.arxiv_2601_18187.DeepUnitLog
public import Papers.arxiv_2601_18187.InductiveDigits
public import Papers.arxiv_2601_18187.QuadraticLogExpansion

import Mathlib.MeasureTheory.Group.Measure
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic

/-!
# Regulator Index and Local Haar Volume Distortion for $p$-adic Logarithms

Formalization in Lean 4 (standard axioms `propext`, `Classical.choice`, and `Quot.sound`) of
Section 3 (Theorem , `main.tex` lines 186–201) and the local Haar volume distortion
formula (`main.tex` lines 212–214) of Mabud Ali Sarkar, *On the Image of the $p$-adic Logarithm on
Annuli of Principal Units* (`main.tex`, `arXiv:2601.18187v1`).

For $K = \mathbb{Q}_p(\zeta_p)$, combining $\log_p(U(K, 1)) \subseteq \mathfrak{m}_K^2$ with the
annulus surjectivity $\log_p\bigl((1 + \mathfrak{m}_K) \setminus (1 + \mathfrak{m}_K^2)\bigr) =
\mathfrak{m}_K^2$ yields $\log_p(1 + \mathfrak{m}_K) = \mathfrak{m}_K^2$ as a closed pro-$p$
subgroup of $\mathfrak{m}_K$ with $\mathfrak{m}_K / \mathfrak{m}_K^2 \simeq^+ \mathfrak{k}_K
\simeq^+ \mathbb{Z}/p\mathbb{Z}$ and exact index $[\mathfrak{m}_K : \log_p(1 + \mathfrak{m}_K)]
= p$. Under the ramification condition $e(K / \mathbb{Q}_p) \le p - 1$, the normalized additive
Haar measure $\mu_K$ satisfies $[\mathfrak{m}_K : \log_p(1 + \mathfrak{m}_K)] \,
\mu_K(\log_p(U(K, 1))) = \mu_K(\mathfrak{m}_K)$ (equaling $p \cdot p^{-2} = p^{-1}$ for
$K = \mathbb{Q}_p(\zeta_p)$).

## Main declarations

* `Papers.arxiv_2601_18187.image_log_unitFiltration_one_eq_maximalIdeal_sq`,
  `Papers.arxiv_2601_18187.range_unitFiltrationOneLogHom_cyclotomic_prime`,
  `Papers.arxiv_2601_18187.range_unitFiltrationOneLogMaximalIdealMap_cyclotomic_prime`:
  image $\log_p(1 + \mathfrak{m}_K) = \mathfrak{m}_K^2$ in $K$ and $\mathfrak{m}_K$ for
  $K = \mathbb{Q}_p(\zeta_p)$.
* `Papers.arxiv_2601_18187.isProP_range_unitFiltrationOneLogHom`,
  `Papers.arxiv_2601_18187.isProP_range_unitFiltrationOneLogMaximalIdealMap`:
  pro-$p$ structure on $\log_p(U(K, 1))$.
* `Papers.arxiv_2601_18187.quotient_maximalIdeal_maximalIdeal_sq_addEquiv_residueField`,
  `Papers.arxiv_2601_18187.quotient_maximalIdeal_range_log_addEquiv_zmod_cyclotomic_prime`,
  `Papers.arxiv_2601_18187.index_range_unitFiltrationOneLogMaximalIdealMap_cyclotomic_prime`,
  `Papers.arxiv_2601_18187.relIndex_range_unitFiltrationOneLogHom_maximalIdeal_eq`,
  `Papers.arxiv_2601_18187.relIndex_range_unitFiltrationOneLogHom_maximalIdeal_cyclotomic_prime`:
  quotient identifications and index $[\mathfrak{m}_K : \log_p(1 + \mathfrak{m}_K)] = p$ for
  $K = \mathbb{Q}_p(\zeta_p)$ (Theorem ).
* `Papers.arxiv_2601_18187.localAddHaar_range_unitFiltrationOneLogHom_cyclotomic_prime`,
  `Papers.arxiv_2601_18187.localAddHaar_maximalIdeal_eq_prime_mul_range_log_cyclotomic_prime`,
  `Papers.arxiv_2601_18187.localAddHaar_maximalIdeal_eq_relIndex_mul_range_log`:
  local additive Haar volume distortion under $e(K / \mathbb{Q}_p) \le p - 1$ (`main.tex`
  lines 212–214).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_18187

open MeasureTheory Topology ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open NormedSpace TauCeti
open scoped ENNReal

/-! ### Theorem `c211`: Pro-`p` image, index `p`, and local Haar volume distortion -/

section TheoremC211

/-- For `K = ℚ_[p](ζ_p)`, `NormedSpace.log` maps `U(K, 1) = 1 + 𝓂_K` onto `𝓂_K^2`. -/
theorem image_log_unitFiltration_one_eq_maximalIdeal_sq (p : ℕ) [Fact p.Prime] (K : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] :
    NormedSpace.log '' {((u : Kˣ) : K) | u ∈ unitFiltration K 1} =
      {((x : 𝒪[K]) : K) | x ∈ 𝓂[K] ^ 2} := by
  ext z
  refine ⟨fun ⟨_, ⟨u, hu1, rfl⟩, hlog⟩ ↦ hlog ▸ log_unitFiltration_one_mem_maximalIdeal_sq p K hu1,
    fun ⟨y, hy, hyz⟩ ↦ ?_⟩
  obtain ⟨u, hu1, _, hulog⟩ :=
    exists_unitFiltration_one_not_two_log_eq_of_mem_maximalIdeal_sq p K hy
  exact ⟨(u : K), ⟨u, hu1, rfl⟩, hulog.trans hyz⟩

/-- On `K = ℚ_[p](ζ_p)`, the range of `unitFiltrationOneLogHom K p` in `K` equals `𝓂[K] ^ 2`. -/
theorem range_unitFiltrationOneLogHom_cyclotomic_prime (p : ℕ) [Fact p.Prime] (K : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] :
    let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
    (unitFiltrationOneLogHom K p).range =
      (𝓂[K] ^ 2 : Ideal 𝒪[K]).toAddSubgroup.map (Subring.subtype 𝒪[K]).toAddMonoidHom := by
  intro _; ext z
  rw [AddMonoidHom.mem_range, AddSubgroup.mem_map]
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ log_unitFiltration_one_mem_maximalIdeal_sq p K u.toMul.2,
    fun ⟨y, hy, hyz⟩ ↦ ?_⟩
  obtain ⟨u, hu1, _, hulog⟩ :=
    exists_unitFiltration_one_not_two_log_eq_of_mem_maximalIdeal_sq p K hy
  exact ⟨Additive.ofMul ⟨u, hu1⟩, hulog.trans hyz⟩

/-- On `K = ℚ_[p](ζ_p)`, the range of `unitFiltrationOneLogMaximalIdealMap` in `𝓂[K]` is
`𝓂[K] ^ 2`. -/
theorem range_unitFiltrationOneLogMaximalIdealMap_cyclotomic_prime (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] :
    let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
    let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
    let _ : Module ℤ_[p] (𝓂[K] : Ideal 𝒪[K]) := integerIdealPadicIntModule K p 𝓂[K]
    ((unitFiltrationOneLogMaximalIdealMap K p
        (absoluteRamificationIndex_cyclotomic_prime p K).le).toAddMonoidHom).range =
      (𝓂[K] ^ 2 : Ideal 𝒪[K]).toAddSubgroup.comap
        (𝓂[K] : Ideal 𝒪[K]).subtype.toAddMonoidHom := by
  intro _ _ _; ext x
  rw [AddMonoidHom.mem_range, AddSubgroup.mem_comap]
  refine ⟨?_, fun hx2 ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨z, hz, hzlog⟩ := log_unitFiltration_one_mem_maximalIdeal_sq p K u.toMul.2
    have hcoe : ((unitFiltrationOneLogMaximalIdealMap K p
        (absoluteRamificationIndex_cyclotomic_prime p K).le u : (𝓂[K] : Ideal 𝒪[K])) : 𝒪[K]) =
        z := by
      refine Subtype.ext ?_
      rw [coe_unitFiltrationOneLogMaximalIdealMap_apply, hzlog]
    rw [LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype, hcoe]
    exact hz
  · obtain ⟨u, hu1, _, hulog⟩ :=
      exists_unitFiltration_one_not_two_log_eq_of_mem_maximalIdeal_sq p K hx2
    refine ⟨Additive.ofMul ⟨u, hu1⟩, Subtype.ext (Subtype.ext ?_)⟩
    rw [LinearMap.toAddMonoidHom_coe, coe_unitFiltrationOneLogMaximalIdealMap_apply]
    exact hulog

private lemma isProP_range_of_continuous_hom (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FinitePadicExtension K p] {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    (f : Additive (unitFiltration K 1) →+ A) (hf : Continuous f) :
    IsProP p (Multiplicative f.range) := by
  let q : unitFiltration K 1 →* Multiplicative f.range :=
    { toFun := fun u ↦ Multiplicative.ofAdd ⟨f (Additive.ofMul u), ⟨Additive.ofMul u, rfl⟩⟩
      map_one' := Multiplicative.toAdd.injective (Subtype.ext (map_zero f))
      map_mul' := fun u w ↦
        Multiplicative.toAdd.injective (Subtype.ext (map_add f (Additive.ofMul u) _)) }
  exact (isProP_unitFiltration_one K p).of_surjective q
    (continuous_ofAdd.comp ((hf.comp continuous_ofMul).subtype_mk _))
    fun ⟨_, u, hu⟩ ↦ ⟨u.toMul, Multiplicative.toAdd.injective (Subtype.ext hu)⟩

/-- For any finite compatible extension `K / ℚ_[p]`, `log_p(U(K, 1))` is a pro-`p` group. -/
theorem isProP_range_unitFiltrationOneLogHom (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FinitePadicExtension K p] :
    IsProP p (Multiplicative (unitFiltrationOneLogHom K p).range) :=
  isProP_range_of_continuous_hom p K (unitFiltrationOneLogHom K p)
    (continuous_unitFiltrationOneLogHom K p)

/-- When `absoluteRamificationIndex K p ≤ p - 1`, `log_p(U(K, 1))` in `𝓂[K]` is pro-`p`. -/
theorem isProP_range_unitFiltrationOneLogMaximalIdealMap (p : ℕ) [Fact p.Prime] (K : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FinitePadicExtension K p] (he : absoluteRamificationIndex K p ≤ p - 1) :
    let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
    let _ : Module ℤ_[p] (𝓂[K] : Ideal 𝒪[K]) := integerIdealPadicIntModule K p 𝓂[K]
    IsProP p (Multiplicative
      ((unitFiltrationOneLogMaximalIdealMap K p he).toAddMonoidHom).range) := by
  intro _ _
  refine isProP_range_of_continuous_hom p K
    (unitFiltrationOneLogMaximalIdealMap K p he).toAddMonoidHom
    (continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_))
  exact (continuous_unitFiltrationOneLogHom K p).congr fun u ↦
    (coe_unitFiltrationOneLogMaximalIdealMap_apply (K := K) (p := p) he u).symm

/-- In any nonarchimedean local field `K`, `𝓂[K] ⧸ 𝓂[K] ^ 2` is additively isomorphic to `𝓀[K]`. -/
theorem quotient_maximalIdeal_maximalIdeal_sq_addEquiv_residueField (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    Nonempty (((𝓂[K] : Ideal 𝒪[K]) ⧸ ((𝓂[K] ^ 2 : Ideal 𝒪[K]).toAddSubgroup.comap
      (𝓂[K] : Ideal 𝒪[K]).subtype.toAddMonoidHom)) ≃+ 𝓀[K]) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let H : AddSubgroup (𝓂[K] : Ideal 𝒪[K]) :=
    (𝓂[K] ^ 2 : Ideal 𝒪[K]).toAddSubgroup.comap (𝓂[K] : Ideal 𝒪[K]).subtype.toAddMonoidHom
  let ψ : 𝒪[K] →+ (𝓂[K] : Ideal 𝒪[K]) :=
    { toFun := fun a ↦ ⟨π * a, hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton.mpr ⟨a, rfl⟩⟩
      map_zero' := Subtype.ext (mul_zero π)
      map_add' := fun a b ↦ Subtype.ext (mul_add π a b) }
  have hψ_surj : Function.Surjective ψ := fun ⟨_, hx⟩ ↦ by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ hx)
    exact ⟨a, rfl⟩
  let f : 𝒪[K] →+ (𝓂[K] : Ideal 𝒪[K]) ⧸ H := (QuotientAddGroup.mk' H).comp ψ
  have hker : f.ker = 𝓂[K].toAddSubgroup := by
    ext a
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap]
    change π * a ∈ 𝓂[K] ^ 2 ↔ a ∈ 𝓂[K]
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      Ideal.mem_span_singleton, pow_two]
    exact mul_dvd_mul_iff_left hπ.ne_zero
  have hres_ker : (IsLocalRing.residue 𝒪[K]).toAddMonoidHom.ker = 𝓂[K].toAddSubgroup :=
    AddSubgroup.ext fun a ↦ IsLocalRing.residue_eq_zero_iff a
  exact ⟨((QuotientAddGroup.quotientKerEquivOfSurjective f
      ((QuotientAddGroup.mk'_surjective H).comp hψ_surj)).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq (hker.trans hres_ker.symm))).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (IsLocalRing.residue 𝒪[K]).toAddMonoidHom
      IsLocalRing.residue_surjective)⟩

/-- On `K = ℚ_[p](ζ_p)`, `𝓂[K] ⧸ log_p(U(K, 1))` is additively isomorphic to `𝓀[K]`. -/
theorem quotient_maximalIdeal_range_log_addEquiv_residueField_cyclotomic_prime (p : ℕ)
    [Fact p.Prime] (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    [IsCyclotomicExtension {p} ℚ_[p] K] :
    let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
    let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
    let _ : Module ℤ_[p] (𝓂[K] : Ideal 𝒪[K]) := integerIdealPadicIntModule K p 𝓂[K]
    Nonempty (((𝓂[K] : Ideal 𝒪[K]) ⧸ ((unitFiltrationOneLogMaximalIdealMap K p
      (absoluteRamificationIndex_cyclotomic_prime p K).le).toAddMonoidHom).range) ≃+ 𝓀[K]) := by
  intro _ _ _
  obtain ⟨e⟩ := quotient_maximalIdeal_maximalIdeal_sq_addEquiv_residueField K
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq
    (range_unitFiltrationOneLogMaximalIdealMap_cyclotomic_prime p K)).trans e⟩

/-- On `K = ℚ_[p](ζ_p)`, `𝓂[K] / log_p(U(K, 1)) ≃+ ZMod p`. -/
theorem quotient_maximalIdeal_range_log_addEquiv_zmod_cyclotomic_prime (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] :
    let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
    let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
    let _ : Module ℤ_[p] (𝓂[K] : Ideal 𝒪[K]) := integerIdealPadicIntModule K p 𝓂[K]
    Nonempty (((𝓂[K] : Ideal 𝒪[K]) ⧸ ((unitFiltrationOneLogMaximalIdealMap K p
      (absoluteRamificationIndex_cyclotomic_prime p K).le).toAddMonoidHom).range) ≃+
        ZMod p) := by
  intro _ _ _
  obtain ⟨e⟩ := quotient_maximalIdeal_range_log_addEquiv_residueField_cyclotomic_prime p K
  exact ⟨e.trans
    (zmodEquivResidueField (natCard_residueField_cyclotomic_prime p K)).symm.toAddEquiv⟩

/-- **Index of `log_p(1 + 𝓂_K)` inside `𝓂_K`:** for `K = ℚ_[p](ζ_p)`,
`[𝓂_K : log_p(1 + 𝓂_K)] = p`. -/
theorem index_range_unitFiltrationOneLogMaximalIdealMap_cyclotomic_prime (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] :
    let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
    let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
    let _ : Module ℤ_[p] (𝓂[K] : Ideal 𝒪[K]) := integerIdealPadicIntModule K p 𝓂[K]
    ((unitFiltrationOneLogMaximalIdealMap K p
      (absoluteRamificationIndex_cyclotomic_prime p K).le).toAddMonoidHom).range.index = p := by
  intro _ _ _
  obtain ⟨e⟩ := quotient_maximalIdeal_range_log_addEquiv_zmod_cyclotomic_prime p K
  rw [AddSubgroup.index_eq_card, Nat.card_congr e.toEquiv, Nat.card_zmod]

private noncomputable def maximalIdealAddEquivMap (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    (𝓂[K] : Ideal 𝒪[K]) ≃+
      ((𝓂[K] : Ideal 𝒪[K]).toAddSubgroup.map (Subring.subtype 𝒪[K]).toAddMonoidHom) :=
  let f : (𝓂[K] : Ideal 𝒪[K]) →+
      ((𝓂[K] : Ideal 𝒪[K]).toAddSubgroup.map (Subring.subtype 𝒪[K]).toAddMonoidHom) :=
    { toFun := fun x ↦ ⟨((x : 𝒪[K]) : K), ⟨(x : 𝒪[K]), x.2, rfl⟩⟩
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  AddEquiv.ofBijective f
    ⟨fun _ _ h ↦ by
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h'),
      fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩

private lemma comap_range_unitFiltrationOneLogHom_eq (p : ℕ) [Fact p.Prime] (K : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FinitePadicExtension K p] (he : absoluteRamificationIndex K p ≤ p - 1) :
    let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
    let _ : Module ℤ_[p] (𝓂[K] : Ideal 𝒪[K]) := integerIdealPadicIntModule K p 𝓂[K]
    ((unitFiltrationOneLogHom K p).range.addSubgroupOf
      ((𝓂[K] : Ideal 𝒪[K]).toAddSubgroup.map (Subring.subtype 𝒪[K]).toAddMonoidHom)).comap
      (maximalIdealAddEquivMap K).toAddMonoidHom =
      ((unitFiltrationOneLogMaximalIdealMap K p he).toAddMonoidHom).range := by
  intro _ _; ext x
  simp only [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, Subtype.ext (Subtype.ext ?_)⟩, fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩⟩
  · change (((unitFiltrationOneLogMaximalIdealMap K p he u : (𝓂[K] : Ideal 𝒪[K])) : 𝒪[K]) : K) =
      ((x : 𝒪[K]) : K)
    rw [coe_unitFiltrationOneLogMaximalIdealMap_apply, ← unitFiltrationOneLogHom_apply K p u]
    exact hu
  · have hcoe : ((unitFiltrationOneLogMaximalIdealMap K p he u : (𝓂[K] : Ideal 𝒪[K])) : 𝒪[K]) =
        (x : 𝒪[K]) := by rw [← hu]; rfl
    rw [unitFiltrationOneLogHom_apply,
      ← coe_unitFiltrationOneLogMaximalIdealMap_apply (K := K) (p := p) he]
    exact congrArg (fun y : 𝒪[K] ↦ (y : K)) hcoe

/-- Under `absoluteRamificationIndex K p ≤ p - 1`, the relative index of
`(unitFiltrationOneLogHom K p).range` in `𝓂[K]` inside `K` equals the subgroup index of
`(unitFiltrationOneLogMaximalIdealMap K p he).toAddMonoidHom.range` in `𝓂[K]`. -/
theorem relIndex_range_unitFiltrationOneLogHom_maximalIdeal_eq (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FinitePadicExtension K p] (he : absoluteRamificationIndex K p ≤ p - 1) :
    let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
    let _ : Module ℤ_[p] (𝓂[K] : Ideal 𝒪[K]) := integerIdealPadicIntModule K p 𝓂[K]
    ((unitFiltrationOneLogHom K p).range).relIndex
      ((𝓂[K] : Ideal 𝒪[K]).toAddSubgroup.map (Subring.subtype 𝒪[K]).toAddMonoidHom) =
      ((unitFiltrationOneLogMaximalIdealMap K p he).toAddMonoidHom).range.index := by
  intro _ _
  have hsurj : Function.Surjective (maximalIdealAddEquivMap K).toAddMonoidHom :=
    (maximalIdealAddEquivMap K).surjective
  rw [AddSubgroup.relIndex, ← AddSubgroup.index_comap_of_surjective _ hsurj,
    comap_range_unitFiltrationOneLogHom_eq p K he]

/-- **Relative index `[𝓂_K : log_p(1 + 𝓂_K)]` in `K`:** for `K = ℚ_[p](ζ_p)`,
`[𝓂_K : log_p(1 + 𝓂_K)] = p`. -/
theorem relIndex_range_unitFiltrationOneLogHom_maximalIdeal_cyclotomic_prime (p : ℕ)
    [Fact p.Prime] (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    [IsCyclotomicExtension {p} ℚ_[p] K] :
    let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
    ((unitFiltrationOneLogHom K p).range).relIndex
      ((𝓂[K] : Ideal 𝒪[K]).toAddSubgroup.map (Subring.subtype 𝒪[K]).toAddMonoidHom) = p := by
  intro _
  let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
  let _ : Module ℤ_[p] (𝓂[K] : Ideal 𝒪[K]) := integerIdealPadicIntModule K p 𝓂[K]
  rw [relIndex_range_unitFiltrationOneLogHom_maximalIdeal_eq p K
    (absoluteRamificationIndex_cyclotomic_prime p K).le]
  exact index_range_unitFiltrationOneLogMaximalIdealMap_cyclotomic_prime p K

/-- For `K = ℚ_[p](ζ_p)`, the normalized additive Haar measure of `log_p(U(K, 1))` is `p⁻²`. -/
theorem localAddHaar_range_unitFiltrationOneLogHom_cyclotomic_prime (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    [IsCyclotomicExtension {p} ℚ_[p] K] :
    let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
    localAddHaar K ((unitFiltrationOneLogHom K p).range : Set K) = ((p : ℝ≥0∞) ^ 2)⁻¹ := by
  intro _
  rw [range_unitFiltrationOneLogHom_cyclotomic_prime p K,
    show (((𝓂[K] ^ 2 : Ideal 𝒪[K]).toAddSubgroup.map
      (Subring.subtype 𝒪[K]).toAddMonoidHom : AddSubgroup K) : Set K) =
      ((↑) : 𝒪[K] → K) '' ↑(𝓂[K] ^ 2 : Ideal 𝒪[K]) from by ext z; simp,
    localAddHaar_image_maximalIdeal_pow 2, natCard_residueField_cyclotomic_prime p K]

/-- For `K = ℚ_[p](ζ_p)`, `μ_K(𝓂_K) = p * μ_K(log_p(1 + 𝓂_K))`. -/
theorem localAddHaar_maximalIdeal_eq_prime_mul_range_log_cyclotomic_prime (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    [IsCyclotomicExtension {p} ℚ_[p] K] :
    let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
    localAddHaar K (((↑) : 𝒪[K] → K) '' ↑(𝓂[K] : Ideal 𝒪[K])) =
      (p : ℝ≥0∞) * localAddHaar K ((unitFiltrationOneLogHom K p).range : Set K) := by
  intro _
  have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_top : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
  rw [← pow_one (𝓂[K] : Ideal 𝒪[K]), localAddHaar_image_maximalIdeal_pow 1,
    natCard_residueField_cyclotomic_prime p K, pow_one,
    localAddHaar_range_unitFiltrationOneLogHom_cyclotomic_prime p K, pow_two,
    ENNReal.mul_inv (Or.inl hp0) (Or.inl hp_top), ← mul_assoc,
    ENNReal.mul_inv_cancel hp0 hp_top, one_mul]

/-- **Local Haar volume distortion under `e ≤ p - 1` (`main.tex` lines 212–214):**
`[𝓂_K : log_p(1 + 𝓂_K)] * μ_K(log_p(U(K, 1))) = μ_K(𝓂_K)`. -/
theorem localAddHaar_maximalIdeal_eq_relIndex_mul_range_log (p : ℕ) [Fact p.Prime] (K : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K] [FinitePadicExtension K p]
    (he : absoluteRamificationIndex K p ≤ p - 1) :
    ((unitFiltrationOneLogHom K p).range.relIndex
      ((𝓂[K] : Ideal 𝒪[K]).toAddSubgroup.map (Subring.subtype 𝒪[K]).toAddMonoidHom) : ℝ≥0∞) *
      localAddHaar K ((unitFiltrationOneLogHom K p).range : Set K) =
      localAddHaar K (((↑) : 𝒪[K] → K) '' ↑(𝓂[K] : Ideal 𝒪[K])) := by
  let M : AddSubgroup K :=
    (𝓂[K] : Ideal 𝒪[K]).toAddSubgroup.map (Subring.subtype 𝒪[K]).toAddMonoidHom
  let L : AddSubgroup K := (unitFiltrationOneLogHom K p).range
  let H : AddSubgroup M := L.addSubgroupOf M
  let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
  let _ : Module ℤ_[p] (𝓂[K] : Ideal 𝒪[K]) := integerIdealPadicIntModule K p 𝓂[K]
  have _ := finiteIndex_range_unitFiltrationOneLogMaximalIdealMap K p he
  have hsurj : Function.Surjective (maximalIdealAddEquivMap K).toAddMonoidHom :=
    (maximalIdealAddEquivMap K).surjective
  have _ : H.FiniteIndex := ⟨by
    rw [← AddSubgroup.index_comap_of_surjective _ hsurj,
      comap_range_unitFiltrationOneLogHom_eq p K he]
    exact AddSubgroup.FiniteIndex.index_ne_zero⟩
  have hM_img : (M : Set K) = ((↑) : 𝒪[K] → K) '' ↑(𝓂[K] : Ideal 𝒪[K]) := by ext z; simp [M]
  have hM_open : IsOpen (M : Set K) := by
    obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
    rw [hM_img, ← pow_one (𝓂[K] : Ideal 𝒪[K]), image_maximalIdeal_pow_eq_valuationBall 1,
      Nat.cast_one, valuationBall_eq_smul_integer hϖ 1]
    exact Valuation.isOpen_integer.smul₀ ((ϖ ^ (1 : ℤ) : Kˣ).ne_zero)
  have hM_emb : MeasurableEmbedding (M.subtype : M → K) :=
    MeasurableEmbedding.subtype_coe hM_open.measurableSet
  let _ : BorelSpace M := Subtype.borelSpace (fun x : K ↦ x ∈ M)
  let μM : Measure M := (localAddHaar K).comap M.subtype
  have _ : μM.IsAddLeftInvariant := Measure.IsAddLeftInvariant.comap (localAddHaar K) hM_emb
  have hH_meas : MeasurableSet (H : Set M) :=
    (isClosed_range_unitFiltrationOneLogHom K p).measurableSet.preimage measurable_subtype_coe
  have hLM : L ≤ M := fun z ⟨u, hu⟩ ↦ by
    obtain ⟨y, hy, hyz⟩ := exists_mem_maximalIdeal_eq_log_of_absoluteRamificationIndex_le he
      u.toMul.2
    exact ⟨y, hy, hyz.trans (unitFiltrationOneLogHom_apply K p u ▸ hu)⟩
  have h_mul := AddSubgroup.index_mul_measure H hH_meas μM
  have hH_img : M.subtype '' (H : Set M) = (L : Set K) := by
    ext z; simp only [Set.mem_image, SetLike.mem_coe, AddSubgroup.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨_, _, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ⟨z, hLM hz, hz, rfl⟩⟩
  rw [hM_emb.comap_apply, hH_img, hM_emb.comap_apply,
    show M.subtype '' (Set.univ : Set M) = ((↑) : 𝒪[K] → K) '' ↑(𝓂[K] : Ideal 𝒪[K]) by
      rw [Set.image_univ, AddSubgroup.coe_subtype, Subtype.range_coe, hM_img]] at h_mul
  exact h_mul

end TheoremC211

end Papers.arxiv_2601_18187
