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
public import Papers.arxiv_2601_18187.PrincipalUnitsAnnulus
public import Papers.arxiv_2601_18187.RegulatorIndex
public import TauCeti.NumberTheory.LocalField.UnitsDecomposition
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Global and Local Unit Logarithms and Completion Regulator Index

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, and `Quot.sound`) of
Section 3.1 (`main.tex` lines 204–223) of Mabud Ali Sarkar, *On the Image of the $p$-adic
Logarithm on Annuli of Principal Units* (`main.tex`,
`arXiv:2601.18187v1`).

For a number field $F$ and a prime $p$, we construct the diagonal $p$-adic logarithm embeddings on
both the congruence subgroup of principal global units (`principalGlobalUnitsLogHom`) and the full
global unit group $\mathcal{O}_F^\times$ (`globalUnitsLogHom`) into $\prod_{v \mid p} F_v$ via
the local unit-group logarithm `localUnitLogHom` on $U(F_v, 0) = \mathcal{O}_{F_v}^\times$.
Under the ramification condition $e(F_v / \mathbb{Q}_p) \le p - 1$, we establish the finite-index
regulator submodule property and local Haar volume distortion at $v \mid p$, and when
$F_v \simeq \mathbb{Q}_p(\zeta_p)$ (even as a bare ring isomorphism) we deduce the exact
cyclotomic completion index $[\mathfrak{m}_{F_v} : \log_p(1 + \mathfrak{m}_{F_v})] = p$.

## Main declarations

* `Papers.arxiv_2601_18187.charZero_adicCompletion`,
  `Papers.arxiv_2601_18187.charP_residueField_adicCompletion`,
  `Papers.arxiv_2601_18187.adicCompletionFinitePadicExtension`: canonical
  `FinitePadicExtension (v.adicCompletion F) p` structure at places `v ∣ p`.
* `Papers.arxiv_2601_18187.principalGlobalUnits`,
  `Papers.arxiv_2601_18187.principalGlobalUnitsLogHom`,
  `Papers.arxiv_2601_18187.localUnitLogHom`,
  `Papers.arxiv_2601_18187.globalUnitsLogHom`: local and global unit logarithm homomorphisms.
* `Papers.arxiv_2601_18187.adicCompletion_finiteIndex_range_log_of_le`,
  `Papers.arxiv_2601_18187.adicCompletion_localAddHaar_maximalIdeal_eq_index_mul_range_log`,
  and `adicCompletion_localAddHaar_maximalIdeal_eq_index_mul_range_localUnitLogHom`:
  finite-index submodule and local Haar volume distortion at `v ∣ p` under
  `e(F_v / ℚ_p) ≤ p - 1`.
* `Papers.arxiv_2601_18187.adicCompletion_index_range_log_of_isCyclotomicExtension`,
  `Papers.arxiv_2601_18187.adicCompletion_index_range_log_of_ringEquiv_cyclotomic`:
  exact index `p` at places `v ∣ p` with `F_v ≃+* ℚ_p(ζ_p)`.
* `Papers.arxiv_2601_18187.exists_heightOneSpectrum_lyingOver_prime`: existence of a height-one
  prime `v ∣ p` of `𝓞 F`.
* `Papers.arxiv_2601_18187.image_log_one_add_maximalIdeal_eq_maximalIdeal_sq`: literal
  `1 + 𝓂_K` version of `c211`.

## Source correspondence

* `main.tex` (`arXiv:2601.18187v1`):
  - Section 3 (, `L186–L201`): `image_log_one_add_maximalIdeal_eq_maximalIdeal_sq`
    (combining `PrincipalUnitsAnnulus` and `RegulatorIndex`).
  - Section 3.1 (`L204–L223`): diagonal embeddings `principalGlobalUnitsLogHom` and
    `globalUnitsLogHom`, finite-index and Haar volume distortion under `e(F_v / ℚ_p) ≤ p - 1`,
    and cyclotomic completion index `p` (`L216–L220`).

## Formalization Notes

Section 3.1 (`main.tex` lines 209, 212–214) states without a ramification bound that
`log_p(1 + 𝓂_{F_v}) ⊆ 𝓂_{F_v}` as a finite-index `ℤ_p`-submodule. This module proves the sharp
repaired statement under `e(F_v / ℚ_p) ≤ p - 1`
(`Papers.arxiv_2601_18187.adicCompletion_finiteIndex_range_log_of_le`), while
`Papers.arxiv_2601_18187.ErrataWitnesses` records explicit counterexamples for `e ≥ p`
(`ℚ(∛3)` and `ℚ(∜3)` at `p = 3`).
-/

public section

namespace Papers.arxiv_2601_18187

open Filter MeasureTheory Topology ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open IsDedekindDomain NumberField NormedSpace TauCeti
open scoped ENNReal Nat IntermediateField WithZero

/-! ### Section 3.1: Local regulator index at places `v ∣ p` of a number field -/

section RegulatorCompletions

/-- `v.adicCompletion F` has characteristic zero. -/
theorem charZero_adicCompletion (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : CharZero (v.adicCompletion F) :=
  charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective

/-- The residue field of `v.adicCompletion F` at `v ∣ p` has characteristic `p`. -/
theorem charP_residueField_adicCompletion (F : Type*) [Field F] [NumberField F] (p : ℕ)
    [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)) (hpv : (p : 𝓞 F) ∈ v.asIdeal) :
    let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    CharP 𝓀[v.adicCompletion F] p := by
  intro _
  exact ringChar.of_eq ((Nat.prime_dvd_prime_iff_eq (prime_residueChar (v.adicCompletion F))
    Fact.out).mp ((v.ringChar_residueField_adicCompletion_dvd_iff (K := F) (n := p)).mpr hpv))

/-- Canonical `FinitePadicExtension (v.adicCompletion F) p` structure at any place `v ∣ p`. -/
@[instance_reducible]
noncomputable def adicCompletionFinitePadicExtension (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)) (hpv : (p : 𝓞 F) ∈ v.asIdeal) :
    let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    FinitePadicExtension (v.adicCompletion F) p :=
  let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : CharZero (v.adicCompletion F) := charZero_adicCompletion F v
  let _ : CharP 𝓀[v.adicCompletion F] p := charP_residueField_adicCompletion F p v hpv
  finitePadicExtensionOfCharZero (v.adicCompletion F) p

/-- Definitional formula for `adicCompletionFinitePadicExtension`. -/
theorem adicCompletionFinitePadicExtension_def (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)) (hpv : (p : 𝓞 F) ∈ v.asIdeal) :
    let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    let _ : CharZero (v.adicCompletion F) := charZero_adicCompletion F v
    let _ : CharP 𝓀[v.adicCompletion F] p := charP_residueField_adicCompletion F p v hpv
    adicCompletionFinitePadicExtension F p v hpv =
      finitePadicExtensionOfCharZero (v.adicCompletion F) p := by
  rfl

/-- Underlying `ℚ_[p]`-algebra of `adicCompletionFinitePadicExtension`. -/
@[simp]
theorem adicCompletionFinitePadicExtension_algebra (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)) (hpv : (p : 𝓞 F) ∈ v.asIdeal) :
    let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    let _ : CharZero (v.adicCompletion F) := charZero_adicCompletion F v
    let _ : CharP 𝓀[v.adicCompletion F] p := charP_residueField_adicCompletion F p v hpv
    (adicCompletionFinitePadicExtension F p v hpv).algebra =
      (padicToLocalField (v.adicCompletion F) p).toAlgebra := by
  rfl

/-- Continuous `ℤ_[p]`-linearity and compact closed pro-`p` range of `log_p` on
`U(F_v, 1)` at `v ∣ p`. -/
theorem adicCompletion_unitFiltrationOneLogLinearMap (F : Type*) [Field F] [NumberField F] (p : ℕ)
    [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)) (hpv : (p : 𝓞 F) ∈ v.asIdeal) :
    let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    let _ : FinitePadicExtension (v.adicCompletion F) p :=
      adicCompletionFinitePadicExtension F p v hpv
    let _ : Module ℤ_[p] (Additive (unitFiltration (v.adicCompletion F) 1)) :=
      (isProP_unitFiltration_one (v.adicCompletion F) p).module
    let _ : Module ℤ_[p] (v.adicCompletion F) := localFieldPadicIntModule (v.adicCompletion F) p
    Continuous (unitFiltrationOneLogLinearMap (v.adicCompletion F) p) ∧
      IsCompact ((unitFiltrationOneLogLinearMap (v.adicCompletion F) p).toAddMonoidHom.range :
        Set (v.adicCompletion F)) ∧
      IsClosed ((unitFiltrationOneLogLinearMap (v.adicCompletion F) p).toAddMonoidHom.range :
        Set (v.adicCompletion F)) ∧
      IsProP p (Multiplicative (unitFiltrationOneLogHom (v.adicCompletion F) p).range) := by
  intro _ _ _ _
  exact ⟨continuous_unitFiltrationOneLogHom (v.adicCompletion F) p,
    isCompact_range_unitFiltrationOneLogHom (v.adicCompletion F) p,
    isClosed_range_unitFiltrationOneLogHom (v.adicCompletion F) p,
    isProP_range_unitFiltrationOneLogHom p (v.adicCompletion F)⟩

private lemma adicCompletion_unit_valuation_eq_one {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (u : (𝓞 F)ˣ) : v.valuation F ((u : 𝓞 F) : F) = 1 := by
  rw [RingOfIntegers.coe_eq_algebraMap, v.valuation_of_algebraMap, v.intValuation_eq_one_iff]
  exact fun hmem ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal hmem u.isUnit)

/-- Global units `u ≡ 1 (mod v)` embed into `unitFiltration (v.adicCompletion F) 1`. -/
theorem adicCompletion_mem_unitFiltration_one_of_sub_one_mem {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (u : (𝓞 F)ˣ) (hu : (u : 𝓞 F) - 1 ∈ v.asIdeal) :
    let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    Units.map (algebraMap F (v.adicCompletion F) : F →* v.adicCompletion F)
      (Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F) u) ∈
      unitFiltration (v.adicCompletion F) 1 := by
  intro _
  rw [v.mem_unitFiltration_adicCompletion_iff]
  have hu_map : ((Units.map (algebraMap F (v.adicCompletion F) : F →* v.adicCompletion F)
      (Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F) u) : v.adicCompletion F)) =
      algebraMap F (v.adicCompletion F) ((u : 𝓞 F) : F) := rfl
  rw [hu_map]
  have hv_sub : v.valuation F (((u : 𝓞 F) : F) - 1) ≤ WithZero.exp (-1 : ℤ) := by
    rw [show (((u : 𝓞 F) : F) - 1) = algebraMap (𝓞 F) F ((u : 𝓞 F) - 1) from by
        simp [RingOfIntegers.coe_eq_algebraMap], v.valuation_of_algebraMap]
    exact (v.intValuation_le_pow_iff_mem ((u : 𝓞 F) - 1) 1).mpr (by simpa using hu)
  refine ⟨?_, ?_⟩
  · rw [v.algebraMap_adicCompletion (K := F), Function.comp_apply,
      v.valuedAdicCompletion_eq_valuation' (K := F), Algebra.algebraMap_self_apply]
    exact adicCompletion_unit_valuation_eq_one v u
  · rw [← map_one (algebraMap F (v.adicCompletion F)), ← map_sub,
      v.algebraMap_adicCompletion (K := F), Function.comp_apply,
      v.valuedAdicCompletion_eq_valuation' (K := F), Algebra.algebraMap_self_apply]
    simpa using hv_sub

/-- Every global unit `u : (𝓞 F)ˣ` embeds into `unitFiltration (v.adicCompletion F) 0`. -/
theorem adicCompletion_mem_unitFiltration_zero {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (u : (𝓞 F)ˣ) :
    let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    Units.map (algebraMap F (v.adicCompletion F) : F →* v.adicCompletion F)
      (Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F) u) ∈
      unitFiltration (v.adicCompletion F) 0 := by
  intro _
  rw [v.unitsMap_algebraMap_mem_unitFiltration_zero_iff]
  exact adicCompletion_unit_valuation_eq_one v u

/-- Congruence subgroup of global units `u ∈ (𝓞 F)ˣ` with `u ≡ 1 (mod v)` at all `v ∣ p`. -/
def principalGlobalUnits (F : Type*) [Field F] (p : ℕ) : Subgroup (𝓞 F)ˣ where
  carrier := {u : (𝓞 F)ˣ | ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal →
    (u : 𝓞 F) - 1 ∈ v.asIdeal}
  one_mem' _ _ := by simp
  mul_mem' {a b} ha hb v hpv := by
    rw [show ((a * b : (𝓞 F)ˣ) : 𝓞 F) - 1 =
        ((a : 𝓞 F) - 1) * (b : 𝓞 F) + ((b : 𝓞 F) - 1) from by push_cast; ring]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_right _ (ha v hpv)) (hb v hpv)
  inv_mem' {a} ha v hpv := by
    have hmul : (a : 𝓞 F) * ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = 1 := Units.mul_inv a
    have h : ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 =
        -(((a : 𝓞 F) - 1) * ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F)) := by
      calc ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1
          = ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - (a : 𝓞 F) * ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) := by rw [hmul]
        _ = -(((a : 𝓞 F) - 1) * ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F)) := by ring
    exact h ▸ v.asIdeal.neg_mem (v.asIdeal.mul_mem_right _ (ha v hpv))

/-- Membership criterion for `principalGlobalUnits F p`. -/
@[simp]
theorem mem_principalGlobalUnits_iff {F : Type*} [Field F] {p : ℕ} {u : (𝓞 F)ˣ} :
    u ∈ principalGlobalUnits F p ↔
      ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → (u : 𝓞 F) - 1 ∈ v.asIdeal := by
  rfl

/-- Diagonal `p`-adic logarithm `Additive (principalGlobalUnits F p) →+ ∏ v ∣ p, F_v`. -/
noncomputable def principalGlobalUnitsLogHom (F : Type*) [Field F] [NumberField F] (p : ℕ)
    [Fact p.Prime] :
    Additive (principalGlobalUnits F p) →+
      ∀ v : {v : HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ v.asIdeal}, v.1.adicCompletion F where
  toFun u v :=
    let _ : Finite (𝓞 F ⧸ v.1.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.1.ne_bot
    NormedSpace.log (algebraMap F (v.1.adicCompletion F) ((u.toMul.1 : 𝓞 F) : F))
  map_zero' := by funext v; simp [NormedSpace.log_one]
  map_add' u w := by
    funext v
    let _ : Finite (𝓞 F ⧸ v.1.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.1.ne_bot
    let _ : FinitePadicExtension (v.1.adicCompletion F) p :=
      adicCompletionFinitePadicExtension F p v.1 v.2
    have hlog := log_mul_of_mem_unitFiltration_one p
      (adicCompletion_mem_unitFiltration_one_of_sub_one_mem v.1 u.toMul.1 (u.toMul.2 v.1 v.2))
      (adicCompletion_mem_unitFiltration_one_of_sub_one_mem v.1 w.toMul.1 (w.toMul.2 v.1 v.2))
    simpa [Units.val_mul, map_mul] using hlog

/-- Evaluation formula for `principalGlobalUnitsLogHom` at each place `v ∣ p`. -/
@[simp]
theorem principalGlobalUnitsLogHom_apply (F : Type*) [Field F] [NumberField F] (p : ℕ)
    [Fact p.Prime] (u : Additive (principalGlobalUnits F p))
    (v : {v : HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ v.asIdeal}) :
    principalGlobalUnitsLogHom F p u v =
      NormedSpace.log (algebraMap F (v.1.adicCompletion F) ((u.toMul.1 : 𝓞 F) : F)) := by
  rfl

/-- Full local unit-group logarithm `Additive (unitFiltration K 0) →+ K`. -/
noncomputable def localUnitLogHom (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p] :
    Additive (unitFiltration K 0) →+ K where
  toFun u := unitFiltrationOneLogHom K p (Additive.ofMul (unitFiltrationZeroEquivProd K u.toMul).2)
  map_zero' := by simp
  map_add' u w := by
    change unitFiltrationOneLogHom K p
      (Additive.ofMul (unitFiltrationZeroEquivProd K (u.toMul * w.toMul)).2) = _
    rw [map_mul, Prod.snd_mul, ofMul_mul, map_add]

/-- Evaluation formula for `localUnitLogHom`. -/
@[simp]
theorem localUnitLogHom_apply (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]
    (u : Additive (unitFiltration K 0)) :
    localUnitLogHom K p u =
      unitFiltrationOneLogHom K p (Additive.ofMul (unitFiltrationZeroEquivProd K u.toMul).2) := by
  rfl

/-- Explicit power formula `localUnitLogHom K p u = (q - 1)⁻¹ * log (u ^ (q - 1))`. -/
theorem localUnitLogHom_eq_inv_card_mul_log_pow (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime]
    [FinitePadicExtension K p] (u : Additive (unitFiltration K 0)) :
    localUnitLogHom K p u =
      ((Nat.card 𝓀[K] - 1 : ℕ) : K)⁻¹ *
        NormedSpace.log (((u.toMul : Kˣ) : K) ^ (Nat.card 𝓀[K] - 1)) := by
  have := FinitePadicExtension.charZero K p
  set m := Nat.card 𝓀[K] - 1
  have hm_ne : (m : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt (Finite.one_lt_card : 1 < Nat.card 𝓀[K])).ne'
  set pr := unitFiltrationZeroEquivProd K u.toMul
  have hu_eq : (u.toMul : Kˣ) = (pr.1 : Kˣ) * (pr.2 : Kˣ) :=
    (congrArg (fun t : unitFiltration K 0 ↦ (t : Kˣ))
      ((unitFiltrationZeroEquivProd K).symm_apply_apply u.toMul)).symm.trans
      (coe_unitFiltrationZeroEquivProd_symm_apply K pr)
  have hpow : (((u.toMul : Kˣ) : K) ^ m) = ((pr.2 : Kˣ) : K) ^ m := by
    rw [← Units.val_pow_eq_pow_val, hu_eq, mul_pow, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, (mem_rootsOfUnity' m (pr.1 : Kˣ)).mp pr.1.2, one_mul]
  rw [hpow, log_pow_of_mem_unitFiltration_one p pr.2.2 m, ← mul_assoc,
    inv_mul_cancel₀ hm_ne, one_mul]
  rfl

/-- `localUnitLogHom K p` extends `unitFiltrationOneLogHom K p` on `unitFiltration K 1`. -/
theorem localUnitLogHom_of_mem_unitFiltration_one (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime]
    [FinitePadicExtension K p] (u : Additive (unitFiltration K 0))
    (hu : (u.toMul : Kˣ) ∈ unitFiltration K 1) :
    localUnitLogHom K p u = unitFiltrationOneLogHom K p (Additive.ofMul ⟨u.toMul, hu⟩) := by
  have := FinitePadicExtension.charZero K p
  have hm_ne : ((Nat.card 𝓀[K] - 1 : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt (Finite.one_lt_card : 1 < Nat.card 𝓀[K])).ne'
  rw [localUnitLogHom_eq_inv_card_mul_log_pow,
    log_pow_of_mem_unitFiltration_one p hu (Nat.card 𝓀[K] - 1), ← mul_assoc,
    inv_mul_cancel₀ hm_ne, one_mul]
  rfl

/-- Continuity of `localUnitLogHom K p`. -/
theorem continuous_localUnitLogHom (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p] :
    Continuous (localUnitLogHom K p) :=
  (continuous_unitFiltrationOneLogHom K p).comp
    (continuous_ofMul.comp
      (continuous_snd.comp ((unitFiltrationZeroEquivProd K).continuous.comp continuous_toMul)))

/-- The range of `localUnitLogHom K p` equals `(unitFiltrationOneLogHom K p).range`. -/
theorem range_localUnitLogHom (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p] :
    (localUnitLogHom K p).range = (unitFiltrationOneLogHom K p).range := by
  ext z; simp only [AddMonoidHom.mem_range]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨_, hu⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  exact ⟨Additive.ofMul ⟨u.toMul, unitFiltration_antitone (Nat.zero_le 1) u.toMul.2⟩,
    (localUnitLogHom_of_mem_unitFiltration_one K p _ u.toMul.2).trans hu⟩

private noncomputable def adicCompletionUnitZeroHom {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) [Finite (𝓞 F ⧸ v.asIdeal)] :
    Additive (𝓞 F)ˣ →+ Additive (unitFiltration (v.adicCompletion F) 0) where
  toFun u := Additive.ofMul ⟨_, adicCompletion_mem_unitFiltration_zero v u.toMul⟩
  map_zero' := congrArg Additive.ofMul (Subtype.ext (by simp))
  map_add' u w := congrArg Additive.ofMul (Subtype.ext (by simp [toMul_add, map_mul]))

/-- Full diagonal `p`-adic logarithm `Additive (𝓞 F)ˣ →+ ∏ v ∣ p, F_v` (`main.tex` line 207). -/
noncomputable def globalUnitsLogHom (F : Type*) [Field F] [NumberField F] (p : ℕ)
    [Fact p.Prime] :
    Additive (𝓞 F)ˣ →+
      ∀ v : {v : HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ v.asIdeal}, v.1.adicCompletion F where
  toFun u v :=
    let _ : Finite (𝓞 F ⧸ v.1.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.1.ne_bot
    let _ : FinitePadicExtension (v.1.adicCompletion F) p :=
      adicCompletionFinitePadicExtension F p v.1 v.2
    localUnitLogHom (v.1.adicCompletion F) p (adicCompletionUnitZeroHom v.1 u)
  map_zero' := by
    funext v
    let _ : Finite (𝓞 F ⧸ v.1.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.1.ne_bot
    let _ : FinitePadicExtension (v.1.adicCompletion F) p :=
      adicCompletionFinitePadicExtension F p v.1 v.2
    exact map_zero ((localUnitLogHom (v.1.adicCompletion F) p).comp
      (adicCompletionUnitZeroHom v.1))
  map_add' u w := by
    funext v
    let _ : Finite (𝓞 F ⧸ v.1.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.1.ne_bot
    let _ : FinitePadicExtension (v.1.adicCompletion F) p :=
      adicCompletionFinitePadicExtension F p v.1 v.2
    exact map_add ((localUnitLogHom (v.1.adicCompletion F) p).comp
      (adicCompletionUnitZeroHom v.1)) u w

/-- Evaluation formula for `globalUnitsLogHom` at each place `v ∣ p`. -/
@[simp]
theorem globalUnitsLogHom_apply (F : Type*) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (u : Additive (𝓞 F)ˣ) (v : {v : HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ v.asIdeal}) :
    globalUnitsLogHom F p u v =
      (let _ : Finite (𝓞 F ⧸ v.1.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.1.ne_bot
      let _ : FinitePadicExtension (v.1.adicCompletion F) p :=
        adicCompletionFinitePadicExtension F p v.1 v.2
      localUnitLogHom (v.1.adicCompletion F) p
        (Additive.ofMul ⟨_, adicCompletion_mem_unitFiltration_zero v.1 u.toMul⟩)) := by
  rfl

/-- Explicit power formula for `globalUnitsLogHom F p u v`. -/
theorem globalUnitsLogHom_apply_eq_inv_card_mul_log_pow (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (u : Additive (𝓞 F)ˣ)
    (v : {v : HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ v.asIdeal}) :
    globalUnitsLogHom F p u v =
      ((Nat.card 𝓀[v.1.adicCompletion F] - 1 : ℕ) : v.1.adicCompletion F)⁻¹ *
        NormedSpace.log ((algebraMap F (v.1.adicCompletion F) ((u.toMul : 𝓞 F) : F)) ^
          (Nat.card 𝓀[v.1.adicCompletion F] - 1)) := by
  let _ : Finite (𝓞 F ⧸ v.1.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.1.ne_bot
  let _ : FinitePadicExtension (v.1.adicCompletion F) p :=
    adicCompletionFinitePadicExtension F p v.1 v.2
  rw [globalUnitsLogHom_apply, localUnitLogHom_eq_inv_card_mul_log_pow]
  rfl

/-- `globalUnitsLogHom F p` agrees with `principalGlobalUnitsLogHom F p` on
`principalGlobalUnits F p`. -/
theorem globalUnitsLogHom_apply_of_mem_principalGlobalUnits (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (u : Additive (𝓞 F)ˣ) (hu : u.toMul ∈ principalGlobalUnits F p)
    (v : {v : HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ v.asIdeal}) :
    globalUnitsLogHom F p u v =
      principalGlobalUnitsLogHom F p (Additive.ofMul ⟨u.toMul, hu⟩) v := by
  let _ : Finite (𝓞 F ⧸ v.1.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.1.ne_bot
  let _ : FinitePadicExtension (v.1.adicCompletion F) p :=
    adicCompletionFinitePadicExtension F p v.1 v.2
  have hu1 := adicCompletion_mem_unitFiltration_one_of_sub_one_mem v.1 u.toMul (hu v.1 v.2)
  rw [globalUnitsLogHom_apply, localUnitLogHom_of_mem_unitFiltration_one _ _ _ hu1,
    unitFiltrationOneLogHom_apply, principalGlobalUnitsLogHom_apply]
  rfl

/-- **Finite-index regulator submodule under `e ≤ p - 1`:** for `v ∣ p` with
`absoluteRamificationIndex (v.adicCompletion F) p ≤ p - 1`, `log_p(U(F_v, 1))` has finite index in
`𝓂[F_v]`. -/
theorem adicCompletion_finiteIndex_range_log_of_le (F : Type*) [Field F] [NumberField F] (p : ℕ)
    [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)) (hpv : (p : 𝓞 F) ∈ v.asIdeal) :
    let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    let _ : FinitePadicExtension (v.adicCompletion F) p :=
      adicCompletionFinitePadicExtension F p v hpv
    ∀ he : absoluteRamificationIndex (v.adicCompletion F) p ≤ p - 1,
      let _ : Module ℤ_[p] (Additive (unitFiltration (v.adicCompletion F) 1)) :=
        (isProP_unitFiltration_one (v.adicCompletion F) p).module
      let _ : Module ℤ_[p] (𝓂[v.adicCompletion F] : Ideal 𝒪[v.adicCompletion F]) :=
        integerIdealPadicIntModule (v.adicCompletion F) p 𝓂[v.adicCompletion F]
      ((unitFiltrationOneLogMaximalIdealMap (v.adicCompletion F) p he).toAddMonoidHom).range
        |>.FiniteIndex := by
  intro _ _ he _ _
  exact finiteIndex_range_unitFiltrationOneLogMaximalIdealMap (v.adicCompletion F) p he

/-- **Local Haar volume distortion at `v ∣ p` under `e(F_v / ℚ_p) ≤ p - 1`** (`main.tex`
lines 212–214). -/
theorem adicCompletion_localAddHaar_maximalIdeal_eq_index_mul_range_log (F : Type*) [Field F]
    [NumberField F] (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F))
    (hpv : (p : 𝓞 F) ∈ v.asIdeal) [MeasurableSpace (v.adicCompletion F)]
    [BorelSpace (v.adicCompletion F)] :
    let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    let _ : FinitePadicExtension (v.adicCompletion F) p :=
      adicCompletionFinitePadicExtension F p v hpv
    ∀ he : absoluteRamificationIndex (v.adicCompletion F) p ≤ p - 1,
      let _ : Module ℤ_[p] (Additive (unitFiltration (v.adicCompletion F) 1)) :=
        (isProP_unitFiltration_one (v.adicCompletion F) p).module
      let _ : Module ℤ_[p] (𝓂[v.adicCompletion F] : Ideal 𝒪[v.adicCompletion F]) :=
        integerIdealPadicIntModule (v.adicCompletion F) p 𝓂[v.adicCompletion F]
      localAddHaar (v.adicCompletion F)
        (((↑) : 𝒪[v.adicCompletion F] → v.adicCompletion F) ''
          ↑(𝓂[v.adicCompletion F] : Ideal 𝒪[v.adicCompletion F])) =
        (((unitFiltrationOneLogMaximalIdealMap (v.adicCompletion F) p
            he).toAddMonoidHom).range.index : ℝ≥0∞) *
          localAddHaar (v.adicCompletion F)
            ((unitFiltrationOneLogHom (v.adicCompletion F) p).range :
              Set (v.adicCompletion F)) := by
  intro _ _ he _ _
  rw [← relIndex_range_unitFiltrationOneLogHom_maximalIdeal_eq p (v.adicCompletion F) he,
    localAddHaar_maximalIdeal_eq_relIndex_mul_range_log p (v.adicCompletion F) he]

/-- **Local Haar volume distortion at `v ∣ p` via `localUnitLogHom`:** re-expresses
`adicCompletion_localAddHaar_maximalIdeal_eq_index_mul_range_log` using the range of
`localUnitLogHom (v.adicCompletion F) p`. -/
theorem adicCompletion_localAddHaar_maximalIdeal_eq_index_mul_range_localUnitLogHom (F : Type*)
    [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F))
    (hpv : (p : 𝓞 F) ∈ v.asIdeal) [MeasurableSpace (v.adicCompletion F)]
    [BorelSpace (v.adicCompletion F)] :
    let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    let _ : FinitePadicExtension (v.adicCompletion F) p :=
      adicCompletionFinitePadicExtension F p v hpv
    ∀ he : absoluteRamificationIndex (v.adicCompletion F) p ≤ p - 1,
      let _ : Module ℤ_[p] (𝓂[v.adicCompletion F] : Ideal 𝒪[v.adicCompletion F]) :=
        integerIdealPadicIntModule (v.adicCompletion F) p 𝓂[v.adicCompletion F]
      let _ : Module ℤ_[p] (Additive (unitFiltration (v.adicCompletion F) 1)) :=
        (isProP_unitFiltration_one (v.adicCompletion F) p).module
      localAddHaar (v.adicCompletion F)
        (((↑) : 𝒪[v.adicCompletion F] → v.adicCompletion F) ''
          ↑(𝓂[v.adicCompletion F] : Ideal 𝒪[v.adicCompletion F])) =
        (((unitFiltrationOneLogMaximalIdealMap (v.adicCompletion F) p
            he).toAddMonoidHom).range.index : ℝ≥0∞) *
          localAddHaar (v.adicCompletion F)
            ((localUnitLogHom (v.adicCompletion F) p).range :
              Set (v.adicCompletion F)) := by
  intro _ _ he _ _
  rw [range_localUnitLogHom (v.adicCompletion F) p]
  exact adicCompletion_localAddHaar_maximalIdeal_eq_index_mul_range_log F p v hpv he

/-- **Cyclotomic completion regulator index:** when `v.adicCompletion F` satisfies
`IsCyclotomicExtension {p} ℚ_[p] (v.adicCompletion F)`, `[𝓂_{F_v} : log_p(1 + 𝓂_{F_v})] = p`. -/
theorem adicCompletion_index_range_log_of_isCyclotomicExtension (F : Type*) [Field F]
    [NumberField F] (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F))
    [Algebra ℚ_[p] (v.adicCompletion F)] :
    let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    ∀ [ValuativeExtension ℚ_[p] (v.adicCompletion F)]
      [IsCyclotomicExtension {p} ℚ_[p] (v.adicCompletion F)],
      let _ : FinitePadicExtension (v.adicCompletion F) p :=
        cyclotomicPrimeFinitePadicExtension p (v.adicCompletion F)
      let _ : Module ℤ_[p] (Additive (unitFiltration (v.adicCompletion F) 1)) :=
        (isProP_unitFiltration_one (v.adicCompletion F) p).module
      let _ : Module ℤ_[p] (𝓂[v.adicCompletion F] : Ideal 𝒪[v.adicCompletion F]) :=
        integerIdealPadicIntModule (v.adicCompletion F) p 𝓂[v.adicCompletion F]
      IsProP p (Multiplicative ((unitFiltrationOneLogMaximalIdealMap (v.adicCompletion F) p
          (absoluteRamificationIndex_cyclotomic_prime p (v.adicCompletion F)).le).toAddMonoidHom
        ).range) ∧
      ((unitFiltrationOneLogMaximalIdealMap (v.adicCompletion F) p
        (absoluteRamificationIndex_cyclotomic_prime p (v.adicCompletion F)).le).toAddMonoidHom
      ).range.index = p := by
  intro _ _ _ _ _ _
  exact ⟨isProP_range_unitFiltrationOneLogMaximalIdealMap p (v.adicCompletion F) _,
    index_range_unitFiltrationOneLogMaximalIdealMap_cyclotomic_prime p (v.adicCompletion F)⟩

/-- **Cyclotomic completion regulator index via bare field isomorphism `F_v ≃+* ℚ_[p](ζ_p)`.** -/
theorem adicCompletion_index_range_log_of_ringEquiv_cyclotomic (F : Type*) [Field F]
    [NumberField F] (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F))
    (hpv : (p : 𝓞 F) ∈ v.asIdeal) (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclotomicExtension {p} ℚ_[p] L] (e : v.adicCompletion F ≃+* L) :
    let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    let _ : FinitePadicExtension (v.adicCompletion F) p :=
      adicCompletionFinitePadicExtension F p v hpv
    IsCyclotomicExtension {p} ℚ_[p] (v.adicCompletion F) ∧
      absoluteRamificationIndex (v.adicCompletion F) p = p - 1 ∧
      NormedSpace.log '' {((u : (v.adicCompletion F)ˣ) : v.adicCompletion F) |
        u ∈ unitFiltration (v.adicCompletion F) 1} =
        {((x : 𝒪[v.adicCompletion F]) : v.adicCompletion F) |
          x ∈ 𝓂[v.adicCompletion F] ^ 2} ∧
      (∃ he : absoluteRamificationIndex (v.adicCompletion F) p ≤ p - 1,
        let _ : Module ℤ_[p] (Additive (unitFiltration (v.adicCompletion F) 1)) :=
          (isProP_unitFiltration_one (v.adicCompletion F) p).module
        let _ : Module ℤ_[p] (𝓂[v.adicCompletion F] : Ideal 𝒪[v.adicCompletion F]) :=
          integerIdealPadicIntModule (v.adicCompletion F) p 𝓂[v.adicCompletion F]
        IsProP p (Multiplicative
          ((unitFiltrationOneLogMaximalIdealMap (v.adicCompletion F) p he).toAddMonoidHom).range) ∧
        ((unitFiltrationOneLogMaximalIdealMap (v.adicCompletion F) p
          he).toAddMonoidHom).range.index = p) := by
  intro _ extK
  let _ : CharZero (v.adicCompletion F) := charZero_adicCompletion F v
  let _ : CharP 𝓀[v.adicCompletion F] p := charP_residueField_adicCompletion F p v hpv
  let _ : Algebra ℚ_[p] (v.adicCompletion F) := extK.algebra
  have _ : IsCyclotomicExtension {p} ℚ_[p] (v.adicCompletion F) :=
    isCyclotomicExtension_of_ringEquiv e
  have he_eq : absoluteRamificationIndex (v.adicCompletion F) p = p - 1 :=
    absoluteRamificationIndex_cyclotomic_prime p (v.adicCompletion F)
  refine ⟨inferInstance, he_eq,
    image_log_unitFiltration_one_eq_maximalIdeal_sq p (v.adicCompletion F), ⟨he_eq.le,
      isProP_range_unitFiltrationOneLogMaximalIdealMap p (v.adicCompletion F) he_eq.le, ?_⟩⟩
  have hsub : extK = cyclotomicPrimeFinitePadicExtension p (v.adicCompletion F) :=
    Subsingleton.elim _ _
  simpa [hsub] using
    index_range_unitFiltrationOneLogMaximalIdealMap_cyclotomic_prime p (v.adicCompletion F)

/-- Every number field `F` and prime `p` admits a height-one prime `v` of `𝓞 F` lying over `p`.
-/
theorem exists_heightOneSpectrum_lyingOver_prime (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    ∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp Fact.out).irreducible
  obtain ⟨P, hPmax, hPlo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (Ideal.span {(p : ℤ)}) (S := 𝓞 F)
  have hp_mem : (p : 𝓞 F) ∈ P := by
    have hmem : (p : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 F)) P := by
      rw [← Ideal.under_def, ← hPlo.over]
      exact Ideal.mem_span_singleton_self (p : ℤ)
    simpa [Ideal.mem_comap] using hmem
  have hP_ne_bot : P ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Ideal.mem_bot] at hp_mem
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero hp_mem
  exact ⟨⟨P, hPmax.isPrime, hP_ne_bot⟩, hp_mem⟩

/-- Literal `1 + 𝓂_K` version of `c211`: for every prime `p` and `K = ℚ_[p](ζ_p)`,
`NormedSpace.log '' (1 + 𝓂[K]) = 𝓂[K] ^ 2`. -/
theorem image_log_one_add_maximalIdeal_eq_maximalIdeal_sq (p : ℕ) [Fact p.Prime] (K : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] :
    NormedSpace.log '' {x : K | ∃ m ∈ 𝓂[K], x = 1 + (m : K)} =
      {((x : 𝒪[K]) : K) | x ∈ 𝓂[K] ^ 2} := by
  rw [← coe_unitFiltration_one_eq_one_add_maximalIdeal K]
  exact image_log_unitFiltration_one_eq_maximalIdeal_sq p K

end RegulatorCompletions

end Papers.arxiv_2601_18187
