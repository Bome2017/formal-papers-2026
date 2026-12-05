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

public import PaperLib.NumberTheory.LocalField.Classification
public import PaperLib.NumberTheory.LocalField.CyclotomicRamification
public import PaperLib.NumberTheory.LocalField.PrincipalLogarithm
public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Papers.arxiv_2601_18187.BareRingEquivRigidity
public import Papers.arxiv_2601_18187.GlobalUnitsLog
public import Papers.arxiv_2601_18187.PrincipalUnitsAnnulus
public import Papers.arxiv_2601_18187.RegulatorIndex
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Concrete Regulator-Index and Local Haar Distortion Witnesses

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, and `Quot.sound`) of
concrete global-to-local and local regulator-index and Haar volume distortion witnesses supporting
Sections 3 and 3.1 of Mabud Ali Sarkar, *On the Image of the $p$-adic Logarithm on Annuli of
Principal Units* (`main.tex`, `arXiv:2601.18187v1`).

## Main declarations

* `Papers.arxiv_2601_18187.exists_prime_three_adicCompletion_cyclotomicField_three`:
  global-to-local cyclotomic witness on `CyclotomicField 3 ℚ` at every place `w ∣ 3`, realizing
  `w.adicCompletion (CyclotomicField 3 ℚ)` as a local model of `ℚ_[3](ζ₃)` with `e = 2`,
  annulus image `𝓂^2`, and regulator index `3`.
* `Papers.arxiv_2601_18187.cyclotomicField_two_regulator_index_witness`: local cyclotomic
  witness on `CyclotomicField 2 ℚ_[2]` with `e = 1`, annulus image `𝓂^2`, pro-`2` range, and
  regulator index `2`.
* `Papers.arxiv_2601_18187.rat_triadic_completion_regulator_index_one_witness`: unramified
  contrast witness on `ℚ` at `v = 3` (`v.adicCompletion ℚ ≃+* ℚ_[3]`), where `e = 1`,
  `unitFiltrationOneLogMaximalIdealMap` is bijective, and the regulator index equals `1`.
* `Papers.arxiv_2601_18187.cyclotomicField_two_localAddHaar_witness`: concrete normalized additive
  Haar distortion witness on `CyclotomicField 2 ℚ_[2]`, realizing
  `μ(log_2(U(L, 1))) = 2⁻²`, `μ(𝓂_L) = 2 * μ(log_2(U(L, 1))) = 2⁻¹`.
* `Papers.arxiv_2601_18187.adicCompletion_localAddHaar_witness`: concrete global-to-local Haar
  distortion witness on `w.adicCompletion (CyclotomicField 3 ℚ)` at `w ∣ 3`, realizing
  `μ(𝓂) = [𝓂 : log_3(U(F_w, 1))] * μ(log_3(U(F_w, 1))) = 3 * 3⁻² = 3⁻¹`.

## Source correspondence

* `main.tex` (`arXiv:2601.18187v1`):
  - Section 3 (, `L186–L201`) and Section 3.1 (`L204–L223`): concrete
    realizations of `RegulatorIndex` and `GlobalUnitsLog` theorems at `p = 2`, `p = 3`, and
    unramified `ℚ` at `v = 3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_18187

open MeasureTheory Topology ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open IsDedekindDomain NumberField NormedSpace TauCeti
open scoped ENNReal IntermediateField

section ConcreteWitnesses

private lemma isCyclotomicExtension_adicCompletion_cyclotomicField_three
    (w : HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ)))
    (hpw : (3 : 𝓞 (CyclotomicField 3 ℚ)) ∈ w.asIdeal) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : Finite (𝓞 (CyclotomicField 3 ℚ) ⧸ w.asIdeal) :=
      Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
    let _ : FinitePadicExtension (w.adicCompletion (CyclotomicField 3 ℚ)) 3 :=
      adicCompletionFinitePadicExtension (CyclotomicField 3 ℚ) 3 w hpw
    IsCyclotomicExtension {3} ℚ_[3] (w.adicCompletion (CyclotomicField 3 ℚ)) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F := CyclotomicField 3 ℚ
  let _ : Finite (𝓞 F ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let extE : FinitePadicExtension (w.adicCompletion F) 3 :=
    adicCompletionFinitePadicExtension F 3 w hpw
  let _ : CharZero (w.adicCompletion F) := charZero_adicCompletion F w
  let _ : CharP 𝓀[w.adicCompletion F] 3 := charP_residueField_adicCompletion F 3 w hpw
  let _ : Algebra ℚ_[3] (w.adicCompletion F) := extE.algebra
  let _ : IsCyclotomicExtension {3} ℚ F :=
    @CyclotomicField.isCyclotomicExtension 3 _ ℚ _ ⟨by norm_num⟩
  let ζ : F := IsCyclotomicExtension.zeta 3 ℚ F
  have hζ_prim : IsPrimitiveRoot ζ 3 := IsCyclotomicExtension.zeta_spec 3 ℚ F
  let ζE : w.adicCompletion F := algebraMap F (w.adicCompletion F) ζ
  have hζE_prim : IsPrimitiveRoot ζE 3 :=
    hζ_prim.map_of_injective (algebraMap F (w.adicCompletion F)).injective
  have hζE_mem : ζE ∈ {b : w.adicCompletion F | b ^ 3 = 1} := hζE_prim.pow_eq_one
  let S : IntermediateField ℚ_[3] (w.adicCompletion F) := ℚ_[3]⟮ζE⟯
  have _ : Nontrivial ℚ_[3] := DivisionRing.toNontrivial
  have _ : FiniteDimensional ℚ_[3] (w.adicCompletion F) :=
    FinitePadicExtension.toModuleFinite
  have _ : Algebra.IsAlgebraic ℚ_[3] (w.adicCompletion F) :=
    Algebra.IsAlgebraic.of_finite _ _
  have hclosed : IsClosed (S.toSubmodule : Set (w.adicCompletion F)) := by
    let _ := normalizedNontriviallyNormedField (w.adicCompletion F)
    have hsmul : ContinuousSMul ℚ_[3] (w.adicCompletion F) := by
      refine ⟨?_⟩
      simp only [Algebra.smul_def]
      exact ((continuous_algebraMap_of_valuativeExtension ℚ_[3] (w.adicCompletion F)).comp
        continuous_fst).mul continuous_snd
    exact S.toSubmodule.isClosed_of_finiteDimensional
  have hrange_sub :
      Set.range (algebraMap F (w.adicCompletion F)) ⊆ (S : Set (w.adicCompletion F)) := by
    rintro _ ⟨x, rfl⟩
    have hx_adjoin : x ∈ Algebra.adjoin ℚ {ζ} :=
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ_prim).ge Algebra.mem_top
    induction hx_adjoin using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact IntermediateField.mem_adjoin_simple_self ℚ_[3] ζE
    | algebraMap r =>
      have hrat : algebraMap F (w.adicCompletion F) (algebraMap ℚ F r) =
          algebraMap ℚ_[3] (w.adicCompletion F) (algebraMap ℚ ℚ_[3] r) := by
        rw [← IsScalarTower.algebraMap_apply ℚ F (w.adicCompletion F),
          ← IsScalarTower.algebraMap_apply ℚ ℚ_[3] (w.adicCompletion F)]
      change algebraMap F (w.adicCompletion F) (algebraMap ℚ F r) ∈ S
      rw [hrat]
      exact S.algebraMap_mem _
    | add a b _ _ ha hb =>
      rw [map_add]
      exact S.add_mem ha hb
    | mul a b _ _ ha hb =>
      rw [map_mul]
      exact S.mul_mem ha hb
  have hS_top : (S : Set (w.adicCompletion F)) = Set.univ :=
    Set.univ_subset_iff.mp
      ((w.denseRange_algebraMap F).closure_range ▸ closure_minimal hrange_sub hclosed)
  have hadj_top : Algebra.adjoin ℚ_[3] {b : w.adicCompletion F | b ^ 3 = 1} = ⊤ := by
    rw [Algebra.eq_top_iff]
    intro y
    have hyS : y ∈ S := by
      rw [← SetLike.mem_coe, hS_top]
      trivial
    have hy_alg : y ∈ Algebra.adjoin ℚ_[3] {ζE} := by
      rwa [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        ((Algebra.IsAlgebraic.of_finite ℚ_[3] (w.adicCompletion F)).isAlgebraic ζE)]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hζE_mem) hy_alg
  exact (IsCyclotomicExtension.iff_singleton 3 ℚ_[3] (w.adicCompletion F)).mpr
    ⟨⟨ζE, hζE_prim⟩, fun _ ↦ hadj_top ▸ Algebra.mem_top⟩

/-- **Global-to-local cyclotomic witness (`F = CyclotomicField 3 ℚ`, `p = 3`):**
`CyclotomicField 3 ℚ` has a prime `w` of `𝓞 F` lying over `3`, and for every such prime `w`,
`w.adicCompletion F` is a local field model of `ℚ_[3](ζ₃)` with `e = 2`,
`log_3(U(F_w, 1) \ U(F_w, 2)) = 𝓂[F_w]^2`, and exact regulator index `[𝓂[F_w] : log_3(U(F_w,
1))] = 3`. -/
theorem exists_prime_three_adicCompletion_cyclotomicField_three :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (∃ w : HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ)),
      (3 : 𝓞 (CyclotomicField 3 ℚ)) ∈ w.asIdeal) ∧
    ∀ (w : HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ)))
      (hpw : (3 : 𝓞 (CyclotomicField 3 ℚ)) ∈ w.asIdeal),
      let _ : Finite (𝓞 (CyclotomicField 3 ℚ) ⧸ w.asIdeal) :=
        Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
      let _ : FinitePadicExtension (w.adicCompletion (CyclotomicField 3 ℚ)) 3 :=
        adicCompletionFinitePadicExtension (CyclotomicField 3 ℚ) 3 w hpw
      let _ : Module ℤ_[3]
          (Additive (unitFiltration (w.adicCompletion (CyclotomicField 3 ℚ)) 1)) :=
        (isProP_unitFiltration_one (w.adicCompletion (CyclotomicField 3 ℚ)) 3).module
      let _ : Module ℤ_[3]
          (𝓂[w.adicCompletion (CyclotomicField 3 ℚ)] :
            Ideal 𝒪[w.adicCompletion (CyclotomicField 3 ℚ)]) :=
        integerIdealPadicIntModule (w.adicCompletion (CyclotomicField 3 ℚ)) 3
          𝓂[w.adicCompletion (CyclotomicField 3 ℚ)]
      IsCyclotomicExtension {3} ℚ_[3] (w.adicCompletion (CyclotomicField 3 ℚ)) ∧
        absoluteRamificationIndex (w.adicCompletion (CyclotomicField 3 ℚ)) 3 = 2 ∧
        NormedSpace.log '' {((u : (w.adicCompletion (CyclotomicField 3 ℚ))ˣ) :
            w.adicCompletion (CyclotomicField 3 ℚ)) |
          u ∈ (unitFiltration (w.adicCompletion (CyclotomicField 3 ℚ)) 1 : Set _) \
            (unitFiltration (w.adicCompletion (CyclotomicField 3 ℚ)) 2 : Set _)} =
          {((x : 𝒪[w.adicCompletion (CyclotomicField 3 ℚ)]) :
            w.adicCompletion (CyclotomicField 3 ℚ)) |
            x ∈ 𝓂[w.adicCompletion (CyclotomicField 3 ℚ)] ^ 2} ∧
        ∃ he : absoluteRamificationIndex (w.adicCompletion (CyclotomicField 3 ℚ)) 3 ≤ 3 - 1,
          ((unitFiltrationOneLogMaximalIdealMap (w.adicCompletion (CyclotomicField 3 ℚ)) 3
            he).toAddMonoidHom).range.index = 3 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F := CyclotomicField 3 ℚ
  refine ⟨exists_heightOneSpectrum_lyingOver_prime F 3, ?_⟩
  intro w hpw _ extE _ _
  let _ : Algebra ℚ_[3] (w.adicCompletion F) := extE.algebra
  have _ : IsCyclotomicExtension {3} ℚ_[3] (w.adicCompletion F) :=
    isCyclotomicExtension_adicCompletion_cyclotomicField_three w hpw
  have he_eq : absoluteRamificationIndex (w.adicCompletion F) 3 = 2 :=
    absoluteRamificationIndex_cyclotomic_prime 3 (w.adicCompletion F)
  have hsub : extE = cyclotomicPrimeFinitePadicExtension 3 (w.adicCompletion F) :=
    Subsingleton.elim _ _
  have himg := image_log_unitFiltration_one_diff_two_eq_maximalIdeal_sq 3 (w.adicCompletion F)
  have hidx := index_range_unitFiltrationOneLogMaximalIdealMap_cyclotomic_prime 3
    (w.adicCompletion F)
  refine ⟨inferInstance, he_eq, himg, ⟨he_eq.le, ?_⟩⟩
  simpa [hsub] using hidx

/-- **Local cyclotomic witness at `p = 2` (`CyclotomicField 2 ℚ_[2]`):**
`L = CyclotomicField 2 ℚ_[2]` carries `e = 1`, `log_2(U(L, 1) \ U(L, 2)) = 𝓂[L]^2`, pro-`2`
range, and exact index `[𝓂[L] : log_2(U(L, 1))] = 2`. -/
theorem cyclotomicField_two_regulator_index_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ (_ : ValuativeRel (CyclotomicField 2 ℚ_[2]))
      (_ : TopologicalSpace (CyclotomicField 2 ℚ_[2]))
      (_ : IsNonarchimedeanLocalField (CyclotomicField 2 ℚ_[2]))
      (_ : ValuativeExtension ℚ_[2] (CyclotomicField 2 ℚ_[2]))
      (_ : FinitePadicExtension (CyclotomicField 2 ℚ_[2]) 2),
      let _ := (isProP_unitFiltration_one (CyclotomicField 2 ℚ_[2]) 2).module
      let _ := integerIdealPadicIntModule (CyclotomicField 2 ℚ_[2]) 2
        𝓂[CyclotomicField 2 ℚ_[2]]
      Nontrivial (CyclotomicField 2 ℚ_[2]) ∧
      absoluteRamificationIndex (CyclotomicField 2 ℚ_[2]) 2 = 1 ∧
      NormedSpace.log '' {((u : (CyclotomicField 2 ℚ_[2])ˣ) : CyclotomicField 2 ℚ_[2]) |
        u ∈ (unitFiltration (CyclotomicField 2 ℚ_[2]) 1 : Set _) \
          (unitFiltration (CyclotomicField 2 ℚ_[2]) 2 : Set _)} =
        {((x : 𝒪[CyclotomicField 2 ℚ_[2]]) : CyclotomicField 2 ℚ_[2]) |
          x ∈ 𝓂[CyclotomicField 2 ℚ_[2]] ^ 2} ∧
      IsProP 2 (Multiplicative ((unitFiltrationOneLogHom (CyclotomicField 2 ℚ_[2]) 2).range)) ∧
      ∃ he : absoluteRamificationIndex (CyclotomicField 2 ℚ_[2]) 2 ≤ 2 - 1,
        ((unitFiltrationOneLogMaximalIdealMap (CyclotomicField 2 ℚ_[2]) 2
          he).toAddMonoidHom).range.index = 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcyc : IsCyclotomicExtension {2} ℚ_[2] (CyclotomicField 2 ℚ_[2]) := inferInstance
  obtain ⟨vL, tL, hLF, hVE, _, hnt, _, _, _, _, _, _, _, _, _⟩ :=
    exists_localField_cyclotomicField_two
  let _ := vL
  let _ := tL
  let _ := hLF
  let _ := hVE
  let hFPE : FinitePadicExtension (CyclotomicField 2 ℚ_[2]) 2 :=
    @cyclotomicPrimeFinitePadicExtension 2 _ (CyclotomicField 2 ℚ_[2]) _ vL tL hLF
      (CyclotomicField.algebra 2 ℚ_[2]) hVE hcyc
  let _ := hFPE
  let _ := (isProP_unitFiltration_one (CyclotomicField 2 ℚ_[2]) 2).module
  let _ := integerIdealPadicIntModule (CyclotomicField 2 ℚ_[2]) 2 𝓂[CyclotomicField 2 ℚ_[2]]
  have habs : absoluteRamificationIndex (CyclotomicField 2 ℚ_[2]) 2 = 1 :=
    @absoluteRamificationIndex_cyclotomic_prime 2 _ (CyclotomicField 2 ℚ_[2]) _ vL tL hLF hFPE
      hcyc
  refine ⟨vL, tL, hLF, hVE, hFPE, hnt, habs,
    image_log_unitFiltration_one_diff_two_eq_maximalIdeal_sq 2 (CyclotomicField 2 ℚ_[2]),
    isProP_range_unitFiltrationOneLogHom 2 (CyclotomicField 2 ℚ_[2]),
    ⟨habs.le, index_range_unitFiltrationOneLogMaximalIdealMap_cyclotomic_prime 2
      (CyclotomicField 2 ℚ_[2])⟩⟩

/-- **Unramified contrast witness (`F = ℚ`, `p = 3`):** at the `3`-adic place `v` of `ℚ`,
`v.adicCompletion ℚ` has `e = 1`, `unitFiltrationOneLogMaximalIdealMap` is bijective onto
`𝓂[v.adicCompletion ℚ]`, and the index is `1` (rather than `3`). -/
theorem rat_triadic_completion_regulator_index_one_witness :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (h3v : (3 : 𝓞 ℚ) ∈ v.asIdeal),
      let _ : Finite (𝓞 ℚ ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      let _ : FinitePadicExtension (v.adicCompletion ℚ) 3 :=
        adicCompletionFinitePadicExtension ℚ 3 v h3v
      let _ : Module ℤ_[3] (Additive (unitFiltration (v.adicCompletion ℚ) 1)) :=
        (isProP_unitFiltration_one (v.adicCompletion ℚ) 3).module
      let _ : Module ℤ_[3] (𝓂[v.adicCompletion ℚ] : Ideal 𝒪[v.adicCompletion ℚ]) :=
        integerIdealPadicIntModule (v.adicCompletion ℚ) 3 𝓂[v.adicCompletion ℚ]
      Nonempty (v.adicCompletion ℚ ≃+* ℚ_[3]) ∧
      absoluteRamificationIndex (v.adicCompletion ℚ) 3 = 1 ∧
      ∃ he : absoluteRamificationIndex (v.adicCompletion ℚ) 3 ≤ 3 - 1,
        Function.Bijective (unitFiltrationOneLogMaximalIdealMap (v.adicCompletion ℚ) 3 he) ∧
        ((unitFiltrationOneLogMaximalIdealMap (v.adicCompletion ℚ) 3
          he).toAddMonoidHom).range.index = 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let ℓ : Nat.Primes := ⟨3, Nat.prime_three⟩
  let v : HeightOneSpectrum (𝓞 ℚ) := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ℓ
  have hgen : Rat.HeightOneSpectrum.natGenerator v = 3 := by
    have h := congrArg (fun p : Nat.Primes ↦ (p : ℕ))
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ℓ)
    change (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v : ℕ) = 3 at h
    exact h
  have h3v : (3 : 𝓞 ℚ) ∈ v.asIdeal := by
    have hdvd : Rat.HeightOneSpectrum.natGenerator v ∣ 3 := by rw [hgen]
    have hmap : ((3 : ℕ) : ℤ) ∈
        v.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) :=
      (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).mp hdvd
    rw [show ((3 : ℕ) : ℤ) =
        Rat.IsIntegralClosure.intEquiv (𝓞 ℚ) (3 : 𝓞 ℚ) from by
          rw [Rat.IsIntegralClosure.intEquiv_apply_eq_ringOfIntegersEquiv, map_ofNat]; rfl,
      Ideal.apply_mem_of_equiv_iff] at hmap
    exact hmap
  let _ : Finite (𝓞 ℚ ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : CharZero (v.adicCompletion ℚ) := charZero_adicCompletion ℚ v
  let _ : CharP 𝓀[v.adicCompletion ℚ] 3 := charP_residueField_adicCompletion ℚ 3 v h3v
  let extV : FinitePadicExtension (v.adicCompletion ℚ) 3 :=
    adicCompletionFinitePadicExtension ℚ 3 v h3v
  let _ : FinitePadicExtension (v.adicCompletion ℚ) 3 := extV
  let _ : FinitePadicExtension ℚ_[3] 3 := FinitePadicExtension.ofInstances ℚ_[3] 3
  let _ : Module ℤ_[3] (Additive (unitFiltration (v.adicCompletion ℚ) 1)) :=
    (isProP_unitFiltration_one (v.adicCompletion ℚ) 3).module
  let _ : Module ℤ_[3] (𝓂[v.adicCompletion ℚ] : Ideal 𝒪[v.adicCompletion ℚ]) :=
    integerIdealPadicIntModule (v.adicCompletion ℚ) 3 𝓂[v.adicCompletion ℚ]
  let _ : Algebra ℚ (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ℓ).adicCompletion ℚ) :=
    IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
  let e : v.adicCompletion ℚ ≃+* ℚ_[3] :=
    (Padic.adicCompletionEquiv (𝓞 ℚ) ℓ).toAlgEquiv.toRingEquiv.symm
  have h3_irr_Q3 : Irreducible (3 : 𝒪[ℚ_[3]]) := TauCeti.Padic.irreducible_natCast_self 3
  have h3_irr : Irreducible (3 : 𝒪[v.adicCompletion ℚ]) := by
    let eInt : 𝒪[v.adicCompletion ℚ] ≃+* 𝒪[ℚ_[3]] :=
      { toFun := fun x ↦
          ⟨e x, (ringEquiv_mem_integerRing_iff (p := 3) e (x : v.adicCompletion ℚ)).mpr x.2⟩
        invFun := fun y ↦
          ⟨e.symm y, (ringEquiv_mem_integerRing_iff (p := 3) e.symm (y : ℚ_[3])).mpr y.2⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply _)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply _)
        map_mul' := fun x y ↦ Subtype.ext (map_mul e _ _)
        map_add' := fun x y ↦ Subtype.ext (map_add e _ _) }
    have hmap3 : eInt (3 : 𝒪[v.adicCompletion ℚ]) = (3 : 𝒪[ℚ_[3]]) := by
      apply Subtype.ext
      exact map_ofNat e 3
    exact (MulEquiv.irreducible_iff eInt.toMulEquiv).mp (by simpa [hmap3] using h3_irr_Q3)
  have he_eq : absoluteRamificationIndex (v.adicCompletion ℚ) 3 = 1 := by
    have hval1 : valuation (v.adicCompletion ℚ) ((3 : ℕ) : v.adicCompletion ℚ) =
        valuation (v.adicCompletion ℚ) ((3 : 𝒪[v.adicCompletion ℚ]) : v.adicCompletion ℚ) ^ 1 := by
      rw [pow_one, show ((3 : ℕ) : v.adicCompletion ℚ) = (3 : v.adicCompletion ℚ) from rfl,
        show ((3 : 𝒪[v.adicCompletion ℚ]) : v.adicCompletion ℚ) = (3 : v.adicCompletion ℚ)
          from rfl]
    have hval2 := valuation_natCast_eq_pow_mul_padicValNat (p := 3) h3_irr (n := 3) (by norm_num)
    rw [show padicValNat 3 3 = 1 from by simp [Nat.padicValNat_def], mul_one] at hval2
    have hγ1 := Valuation.integer.v_irreducible_lt_one h3_irr
    have hγ0 := Valuation.integer.v_irreducible_pos h3_irr
    exact ((pow_right_strictAnti₀ hγ0 hγ1).injective (hval1.symm.trans hval2)).symm
  have he_le : absoluteRamificationIndex (v.adicCompletion ℚ) 3 ≤ 3 - 1 := by omega
  have hi1 : absoluteRamificationIndex (v.adicCompletion ℚ) 3 < (3 - 1) * 1 := by omega
  have hbij :
      Function.Bijective (unitFiltrationOneLogMaximalIdealMap (v.adicCompletion ℚ) 3 he_le) := by
    refine ⟨?_, ?_⟩
    · intro u w huw
      have hlog : NormedSpace.log ((u.toMul : (v.adicCompletion ℚ)ˣ) : v.adicCompletion ℚ) =
          NormedSpace.log ((w.toMul : (v.adicCompletion ℚ)ˣ) : v.adicCompletion ℚ) := by
        simpa [coe_unitFiltrationOneLogMaximalIdealMap_apply] using
          congrArg (fun t : (𝓂[v.adicCompletion ℚ] : Ideal 𝒪[v.adicCompletion ℚ]) ↦
            ((t : 𝒪[v.adicCompletion ℚ]) : v.adicCompletion ℚ)) huw
      have h1 : (⟨u.toMul.1, u.toMul.2⟩ : unitFiltration (v.adicCompletion ℚ) 1) =
          ⟨w.toMul.1, w.toMul.2⟩ :=
        log_unitFiltration_injective hi1 hlog
      exact Additive.toMul.injective (Subtype.ext (congrArg Subtype.val h1))
    · intro x
      have hx1 : (x : 𝒪[v.adicCompletion ℚ]) ∈ 𝓂[v.adicCompletion ℚ] ^ 1 := by
        simp [pow_one]
      obtain ⟨u, hu, hux⟩ :=
        exists_mem_unitFiltration_eq_exp hi1 ⟨(x : 𝒪[v.adicCompletion ℚ]), hx1⟩
      refine ⟨Additive.ofMul ⟨u, hu⟩, Subtype.ext (Subtype.ext ?_)⟩
      change NormedSpace.log (u : v.adicCompletion ℚ) =
        ((x : 𝒪[v.adicCompletion ℚ]) : v.adicCompletion ℚ)
      rw [hux, log_exp_of_mem_maximalIdeal_pow hi1 ⟨(x : 𝒪[v.adicCompletion ℚ]), hx1⟩]
  have hidx : ((unitFiltrationOneLogMaximalIdealMap (v.adicCompletion ℚ) 3
      he_le).toAddMonoidHom).range.index = 1 :=
    AddSubgroup.index_eq_one.mpr (AddMonoidHom.range_eq_top.mpr hbij.2)
  exact ⟨v, h3v, ⟨e⟩, he_eq, ⟨he_le, hbij, hidx⟩⟩

/-- **Local Haar volume distortion witness at `p = 2` (`CyclotomicField 2 ℚ_[2]`):**
equips `L := CyclotomicField 2 ℚ_[2]` with its canonical local-field, `FinitePadicExtension L 2`,
and Borel measurable structures, verifying `Nontrivial L`,
`localAddHaar L (range (unitFiltrationOneLogHom L 2)) = 2⁻²`,
`localAddHaar L 𝓂_L = 2 * localAddHaar L (range (unitFiltrationOneLogHom L 2))`, and
`localAddHaar L 𝓂_L = 2⁻¹`. -/
theorem cyclotomicField_two_localAddHaar_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ (_ : ValuativeRel (CyclotomicField 2 ℚ_[2]))
      (_ : TopologicalSpace (CyclotomicField 2 ℚ_[2]))
      (_ : IsNonarchimedeanLocalField (CyclotomicField 2 ℚ_[2]))
      (_ : ValuativeExtension ℚ_[2] (CyclotomicField 2 ℚ_[2]))
      (_ : FinitePadicExtension (CyclotomicField 2 ℚ_[2]) 2),
      let _ : MeasurableSpace (CyclotomicField 2 ℚ_[2]) := borel (CyclotomicField 2 ℚ_[2])
      have _ : BorelSpace (CyclotomicField 2 ℚ_[2]) := ⟨rfl⟩
      Nontrivial (CyclotomicField 2 ℚ_[2]) ∧
      localAddHaar (CyclotomicField 2 ℚ_[2])
        ((unitFiltrationOneLogHom (CyclotomicField 2 ℚ_[2]) 2).range :
          Set (CyclotomicField 2 ℚ_[2])) = ((2 : ℝ≥0∞) ^ 2)⁻¹ ∧
      localAddHaar (CyclotomicField 2 ℚ_[2])
        (((↑) : 𝒪[CyclotomicField 2 ℚ_[2]] → CyclotomicField 2 ℚ_[2]) ''
          ↑(𝓂[CyclotomicField 2 ℚ_[2]] : Ideal 𝒪[CyclotomicField 2 ℚ_[2]])) =
        (2 : ℝ≥0∞) * localAddHaar (CyclotomicField 2 ℚ_[2])
          ((unitFiltrationOneLogHom (CyclotomicField 2 ℚ_[2]) 2).range :
            Set (CyclotomicField 2 ℚ_[2])) ∧
      localAddHaar (CyclotomicField 2 ℚ_[2])
        (((↑) : 𝒪[CyclotomicField 2 ℚ_[2]] → CyclotomicField 2 ℚ_[2]) ''
          ↑(𝓂[CyclotomicField 2 ℚ_[2]] : Ideal 𝒪[CyclotomicField 2 ℚ_[2]])) = (2 : ℝ≥0∞)⁻¹ := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcyc : IsCyclotomicExtension {2} ℚ_[2] (CyclotomicField 2 ℚ_[2]) := inferInstance
  obtain ⟨vL, tL, hLF, hVE, _, hnt, _, _, _, _, _, _, _, _, _⟩ :=
    exists_localField_cyclotomicField_two
  let _ := vL
  let _ := tL
  let _ := hLF
  let _ := hVE
  let hFPE : FinitePadicExtension (CyclotomicField 2 ℚ_[2]) 2 :=
    @cyclotomicPrimeFinitePadicExtension 2 _ (CyclotomicField 2 ℚ_[2]) _ vL tL hLF
      (CyclotomicField.algebra 2 ℚ_[2]) hVE hcyc
  let _ := hFPE
  let _ : MeasurableSpace (CyclotomicField 2 ℚ_[2]) := borel (CyclotomicField 2 ℚ_[2])
  have _ : BorelSpace (CyclotomicField 2 ℚ_[2]) := ⟨rfl⟩
  have hrange :=
    localAddHaar_range_unitFiltrationOneLogHom_cyclotomic_prime 2 (CyclotomicField 2 ℚ_[2])
  have hmul :=
    localAddHaar_maximalIdeal_eq_prime_mul_range_log_cyclotomic_prime 2 (CyclotomicField 2 ℚ_[2])
  have hm :
      localAddHaar (CyclotomicField 2 ℚ_[2])
        (((↑) : 𝒪[CyclotomicField 2 ℚ_[2]] → CyclotomicField 2 ℚ_[2]) ''
          ↑(𝓂[CyclotomicField 2 ℚ_[2]] : Ideal 𝒪[CyclotomicField 2 ℚ_[2]])) =
        (2 : ℝ≥0∞)⁻¹ := by
    rw [hmul, hrange, pow_two, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  exact ⟨vL, tL, hLF, hVE, hFPE, hnt, hrange, hmul, hm⟩

/-- **Global-to-local Haar volume distortion witness (`F = CyclotomicField 3 ℚ`, `p = 3`):**
`CyclotomicField 3 ℚ` has a prime `w ∣ 3` of `𝓞 F`, and at every such `w ∣ 3` (with the Borel
measurable space on `w.adicCompletion F`), the local Haar distortion identity
`μ(𝓂) = [𝓂 : log_3(U(F_w, 1))] * μ(log_3(U(F_w, 1)))` holds with index `3`, range volume `3⁻²`,
and maximal-ideal volume `3⁻¹`. -/
theorem adicCompletion_localAddHaar_witness :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (∃ w : HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ)),
      (3 : 𝓞 (CyclotomicField 3 ℚ)) ∈ w.asIdeal) ∧
    ∀ (w : HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ)))
      (hpw : (3 : 𝓞 (CyclotomicField 3 ℚ)) ∈ w.asIdeal),
      let _ : Finite (𝓞 (CyclotomicField 3 ℚ) ⧸ w.asIdeal) :=
        Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
      let _ : FinitePadicExtension (w.adicCompletion (CyclotomicField 3 ℚ)) 3 :=
        adicCompletionFinitePadicExtension (CyclotomicField 3 ℚ) 3 w hpw
      let _ : MeasurableSpace (w.adicCompletion (CyclotomicField 3 ℚ)) :=
        borel (w.adicCompletion (CyclotomicField 3 ℚ))
      have _ : BorelSpace (w.adicCompletion (CyclotomicField 3 ℚ)) := ⟨rfl⟩
      let _ : Module ℤ_[3]
          (Additive (unitFiltration (w.adicCompletion (CyclotomicField 3 ℚ)) 1)) :=
        (isProP_unitFiltration_one (w.adicCompletion (CyclotomicField 3 ℚ)) 3).module
      let _ : Module ℤ_[3]
          (𝓂[w.adicCompletion (CyclotomicField 3 ℚ)] :
            Ideal 𝒪[w.adicCompletion (CyclotomicField 3 ℚ)]) :=
        integerIdealPadicIntModule (w.adicCompletion (CyclotomicField 3 ℚ)) 3
          𝓂[w.adicCompletion (CyclotomicField 3 ℚ)]
      ∃ he : absoluteRamificationIndex (w.adicCompletion (CyclotomicField 3 ℚ)) 3 ≤ 3 - 1,
        localAddHaar (w.adicCompletion (CyclotomicField 3 ℚ))
          (((↑) : 𝒪[w.adicCompletion (CyclotomicField 3 ℚ)] →
              w.adicCompletion (CyclotomicField 3 ℚ)) ''
            ↑(𝓂[w.adicCompletion (CyclotomicField 3 ℚ)] :
              Ideal 𝒪[w.adicCompletion (CyclotomicField 3 ℚ)])) =
          (((unitFiltrationOneLogMaximalIdealMap (w.adicCompletion (CyclotomicField 3 ℚ)) 3
              he).toAddMonoidHom).range.index : ℝ≥0∞) *
            localAddHaar (w.adicCompletion (CyclotomicField 3 ℚ))
              ((unitFiltrationOneLogHom (w.adicCompletion (CyclotomicField 3 ℚ)) 3).range :
                Set (w.adicCompletion (CyclotomicField 3 ℚ))) ∧
        ((unitFiltrationOneLogMaximalIdealMap (w.adicCompletion (CyclotomicField 3 ℚ)) 3
          he).toAddMonoidHom).range.index = 3 ∧
        localAddHaar (w.adicCompletion (CyclotomicField 3 ℚ))
          ((unitFiltrationOneLogHom (w.adicCompletion (CyclotomicField 3 ℚ)) 3).range :
            Set (w.adicCompletion (CyclotomicField 3 ℚ))) = ((3 : ℝ≥0∞) ^ 2)⁻¹ ∧
        localAddHaar (w.adicCompletion (CyclotomicField 3 ℚ))
          (((↑) : 𝒪[w.adicCompletion (CyclotomicField 3 ℚ)] →
              w.adicCompletion (CyclotomicField 3 ℚ)) ''
            ↑(𝓂[w.adicCompletion (CyclotomicField 3 ℚ)] :
              Ideal 𝒪[w.adicCompletion (CyclotomicField 3 ℚ)])) = (3 : ℝ≥0∞)⁻¹ := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F := CyclotomicField 3 ℚ
  refine ⟨exists_heightOneSpectrum_lyingOver_prime F 3, ?_⟩
  intro w hpw _ extE _ _
  let _ : MeasurableSpace (w.adicCompletion F) := borel (w.adicCompletion F)
  have _ : BorelSpace (w.adicCompletion F) := ⟨rfl⟩
  let _ : Algebra ℚ_[3] (w.adicCompletion F) := extE.algebra
  have _ : IsCyclotomicExtension {3} ℚ_[3] (w.adicCompletion F) :=
    isCyclotomicExtension_adicCompletion_cyclotomicField_three w hpw
  have he_eq : absoluteRamificationIndex (w.adicCompletion F) 3 = 2 :=
    absoluteRamificationIndex_cyclotomic_prime 3 (w.adicCompletion F)
  have he : absoluteRamificationIndex (w.adicCompletion F) 3 ≤ 3 - 1 := he_eq.le
  have hsub : extE = cyclotomicPrimeFinitePadicExtension 3 (w.adicCompletion F) :=
    Subsingleton.elim _ _
  have hhaar := adicCompletion_localAddHaar_maximalIdeal_eq_index_mul_range_log F 3 w hpw he
  have hidx : ((unitFiltrationOneLogMaximalIdealMap (w.adicCompletion F) 3
      he).toAddMonoidHom).range.index = 3 := by
    simpa [hsub] using
      index_range_unitFiltrationOneLogMaximalIdealMap_cyclotomic_prime 3 (w.adicCompletion F)
  have hrange :
      localAddHaar (w.adicCompletion F)
        ((unitFiltrationOneLogHom (w.adicCompletion F) 3).range : Set (w.adicCompletion F)) =
        ((3 : ℝ≥0∞) ^ 2)⁻¹ := by
    simpa [hsub] using
      localAddHaar_range_unitFiltrationOneLogHom_cyclotomic_prime 3 (w.adicCompletion F)
  have hm :
      localAddHaar (w.adicCompletion F)
        (((↑) : 𝒪[w.adicCompletion F] → w.adicCompletion F) ''
          ↑(𝓂[w.adicCompletion F] : Ideal 𝒪[w.adicCompletion F])) = (3 : ℝ≥0∞)⁻¹ := by
    rw [hhaar, hidx, Nat.cast_ofNat, hrange, pow_two,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  exact ⟨he, hhaar, hidx, hrange, hm⟩

end ConcreteWitnesses

end Papers.arxiv_2601_18187
