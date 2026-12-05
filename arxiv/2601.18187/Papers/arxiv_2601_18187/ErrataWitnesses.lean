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

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2601_18187.GlobalUnitsLog
public import Papers.arxiv_2601_18187.RegulatorIndex
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import TauCeti.Topology.Algebra.ValuativeRel.HasSum

/-!
# Section 3.1 Counterexamples Beyond `e(F_v / ℚ_p) ≤ p - 1`

Section 3.1 (`main.tex` lines 209, 212–214) states for an arbitrary number field `F`, prime `p`,
and place `v ∣ p` that `log_p` maps `1 + 𝓂_{F_v}` into `𝓂_{F_v}` as a finite-index submodule.
While `Papers.arxiv_2601_18187.adicCompletion_finiteIndex_range_log_of_le` proves this holds
whenever `e(F_v / ℚ_p) ≤ p - 1`, it fails for `e ≥ p`:

* `Papers.arxiv_2601_18187.CubeRootThreeField` (`ℚ(∛3)`, `e = 3` at `p = 3`): for
  `u = 1 + ∛3 ∈ U(F_v, 1)`, the cube term `∛3^3 / 3 = 1` dominates the series while all other
  terms lie in `𝓂[F_v]`, so `log_3(u) ∈ 𝒪[F_v]ˣ \ 𝓂[F_v]`
  (`Papers.arxiv_2601_18187.errata_cuberoot_three_log_not_mem_maximalIdeal`).
* `Papers.arxiv_2601_18187.FourthRootThreeField` (`ℚ(∜3)`, `e = 4` at `p = 3`): for
  `u = 1 + ∜3 ∈ U(F_v, 1)`, the cube term `∜3^3 / 3` has valuation strictly exceeding `1` while
  all other terms lie in `𝒪[F_v]`, so `log_3(u) ∉ 𝒪[F_v]`
  (`Papers.arxiv_2601_18187.errata_fourthroot_three_log_not_mem_integerRing`).
* `Papers.arxiv_2601_18187.not_forall_adicCompletion_log_unitFiltration_one_mem_maximalIdeal` and
  `Papers.arxiv_2601_18187.not_forall_adicCompletion_log_unitFiltration_one_mem_integerRing`:
  explicit universal negations of the unrestricted Section 3.1 range claims.

## Main declarations

* `Papers.arxiv_2601_18187.CubeRootThreeField`,
  `Papers.arxiv_2601_18187.CubeRootThreeField.alpha`,
  `Papers.arxiv_2601_18187.CubeRootThreeField.alpha_pow_three`: Eisenstein cubic number field
  `ℚ(∛3)`.
* `Papers.arxiv_2601_18187.FourthRootThreeField`,
  `Papers.arxiv_2601_18187.FourthRootThreeField.alpha`,
  `Papers.arxiv_2601_18187.FourthRootThreeField.alpha_pow_four`: Eisenstein quartic number field
  `ℚ(∜3)`.
* `Papers.arxiv_2601_18187.errata_cuberoot_three_log_not_mem_maximalIdeal`: `e = p` counterexample
  (`log_3 u ∈ 𝒪ˣ \ 𝓂`).
* `Papers.arxiv_2601_18187.errata_fourthroot_three_log_not_mem_integerRing`: `e = p + 1`
  counterexample (`log_3 u ∉ 𝒪`).
* `Papers.arxiv_2601_18187.not_forall_adicCompletion_log_unitFiltration_one_mem_maximalIdeal`,
  `Papers.arxiv_2601_18187.not_forall_adicCompletion_log_unitFiltration_one_mem_integerRing`:
  explicit universal disproofs under standard Lean axioms.

## Source correspondence

* `arXiv:2601.18187v1` Section 3.1 (`main.tex` lines 209, 212–214).

## Formalization Notes

Disproves the unrestricted `log_p : 1 + 𝓂_{F_v} → 𝓂_{F_v}` and finite-index submodule claims of
Section 3.1 when `e(F_v / ℚ_p) ≥ p`; see
`Papers.arxiv_2601_18187.adicCompletion_finiteIndex_range_log_of_le`
for the sharp repaired statement under `e(F_v / ℚ_p) ≤ p - 1`.
-/

@[expose] public section

namespace Papers.arxiv_2601_18187

open Filter Polynomial Topology ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open IsDedekindDomain NumberField NormedSpace TauCeti
open scoped Nat WithZero

section ErrataCounterexamples

private lemma irreducible_X_pow_sub_three_rat (d : ℕ) (hd : 2 ≤ d) :
    Irreducible (X ^ d - C (3 : ℚ)) := by
  let fZ : ℤ[X] := X ^ d - C 3
  have hfZ_monic : fZ.Monic := Polynomial.monic_X_pow_sub_C (3 : ℤ) (by omega)
  have hdeg : fZ.natDegree = d := Polynomial.natDegree_X_pow_sub_C (n := d) (a := (3 : ℤ))
  have hprim : fZ.IsPrimitive := hfZ_monic.isPrimitive
  let P : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have hP_prime : P.IsPrime := Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0) |>.mpr
    Int.prime_three
  have hfZ_eis : fZ.IsEisensteinAt P :=
    { leading := by
        rw [hfZ_monic.leadingCoeff, Ideal.mem_span_singleton]
        norm_num
      mem := fun {n} hn ↦ by
        rw [hdeg] at hn
        rw [show fZ.coeff n = -(C (3 : ℤ)).coeff n by
          dsimp only [fZ]
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
          simp [hn.ne], Ideal.neg_mem_iff]
        by_cases hn0 : n = 0
        · subst hn0
          simp [P]
        · rw [Polynomial.coeff_C_of_ne_zero hn0]
          exact P.zero_mem
      notMem := by
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        rw [show fZ.coeff 0 = -(3 : ℤ) by
          dsimp only [fZ]
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero]
          simp [show (0 : ℕ) ≠ d by omega]]
        omega }
  have hirrZ : Irreducible fZ := hfZ_eis.irreducible hP_prime hprim (by rw [hdeg]; omega)
  have hmap_eq : fZ.map (algebraMap ℤ ℚ) = X ^ d - C (3 : ℚ) := by
    dsimp only [fZ]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_ofNat]
  rw [← hmap_eq]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirrZ

/-- The cubic number field `ℚ(∛3)`, modeled as `AdjoinRoot (X ^ 3 - C (3 : ℚ))`. -/
def CubeRootThreeField : Type := AdjoinRoot (X ^ 3 - C (3 : ℚ))

namespace CubeRootThreeField

local instance factIrreducible : Fact (Irreducible (X ^ 3 - C (3 : ℚ))) :=
  ⟨irreducible_X_pow_sub_three_rat 3 (by omega)⟩

/-- Field structure on `CubeRootThreeField` inherited from `AdjoinRoot`. -/
noncomputable instance : Field CubeRootThreeField :=
  inferInstanceAs (Field (AdjoinRoot (X ^ 3 - C (3 : ℚ))))

/-- `ℚ`-algebra structure on `CubeRootThreeField` inherited from `AdjoinRoot`. -/
noncomputable instance : Algebra ℚ CubeRootThreeField :=
  inferInstanceAs (Algebra ℚ (AdjoinRoot (X ^ 3 - C (3 : ℚ))))

/-- `CubeRootThreeField` is a number field (`[CubeRootThreeField : ℚ] = 3`). -/
noncomputable instance : NumberField CubeRootThreeField :=
  let pb : PowerBasis ℚ CubeRootThreeField :=
    AdjoinRoot.powerBasis (Fact.out : Irreducible (X ^ 3 - C (3 : ℚ))).ne_zero
  let _ : FiniteDimensional ℚ CubeRootThreeField := pb.finite
  { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ CubeRootThreeField).injective
    to_finiteDimensional := inferInstance }

/-- The distinguished cube root `∛3` in `CubeRootThreeField`. -/
noncomputable def alpha : CubeRootThreeField := AdjoinRoot.root (X ^ 3 - C (3 : ℚ))

/-- Defining relation `alpha ^ 3 = 3` in `CubeRootThreeField`. -/
theorem alpha_pow_three : alpha ^ 3 = 3 :=
  (_root_.root_X_pow_sub_C_pow 3 (3 : ℚ)).trans (map_ofNat (AdjoinRoot.of _) 3)

end CubeRootThreeField

/-- The quartic number field `ℚ(∜3)`, modeled as `AdjoinRoot (X ^ 4 - C (3 : ℚ))`. -/
def FourthRootThreeField : Type := AdjoinRoot (X ^ 4 - C (3 : ℚ))

namespace FourthRootThreeField

local instance factIrreducible : Fact (Irreducible (X ^ 4 - C (3 : ℚ))) :=
  ⟨irreducible_X_pow_sub_three_rat 4 (by omega)⟩

/-- Field structure on `FourthRootThreeField` inherited from `AdjoinRoot`. -/
noncomputable instance : Field FourthRootThreeField :=
  inferInstanceAs (Field (AdjoinRoot (X ^ 4 - C (3 : ℚ))))

/-- `ℚ`-algebra structure on `FourthRootThreeField` inherited from `AdjoinRoot`. -/
noncomputable instance : Algebra ℚ FourthRootThreeField :=
  inferInstanceAs (Algebra ℚ (AdjoinRoot (X ^ 4 - C (3 : ℚ))))

/-- `FourthRootThreeField` is a number field (`[FourthRootThreeField : ℚ] = 4`). -/
noncomputable instance : NumberField FourthRootThreeField :=
  let pb : PowerBasis ℚ FourthRootThreeField :=
    AdjoinRoot.powerBasis (Fact.out : Irreducible (X ^ 4 - C (3 : ℚ))).ne_zero
  let _ : FiniteDimensional ℚ FourthRootThreeField := pb.finite
  { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ FourthRootThreeField).injective
    to_finiteDimensional := inferInstance }

/-- The distinguished fourth root `∜3` in `FourthRootThreeField`. -/
noncomputable def alpha : FourthRootThreeField := AdjoinRoot.root (X ^ 4 - C (3 : ℚ))

/-- Defining relation `alpha ^ 4 = 3` in `FourthRootThreeField`. -/
theorem alpha_pow_four : alpha ^ 4 = 3 :=
  (_root_.root_X_pow_sub_C_pow 4 (3 : ℚ)).trans (map_ofNat (AdjoinRoot.of _) 3)

end FourthRootThreeField

private lemma exists_unitFiltration_one_of_root_pow_eq_three {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (hpv : (3 : 𝓞 F) ∈ v.asIdeal) {d : ℕ}
    {α : F} (hα : α ^ d = 3) :
    let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    let αE : v.adicCompletion F := algebraMap F (v.adicCompletion F) α
    αE ^ d = (3 : v.adicCompletion F) ∧
      0 < valuation (v.adicCompletion F) (3 : v.adicCompletion F) ∧
      valuation (v.adicCompletion F) (3 : v.adicCompletion F) < 1 ∧
      valuation (v.adicCompletion F) αE < 1 ∧
      ∃ u : unitFiltration (v.adicCompletion F) 1, ((u : (v.adicCompletion F)ˣ) : _) = 1 + αE := by
  intro _ αE
  let _ : CharZero (v.adicCompletion F) := charZero_adicCompletion F v
  have hαE_pow : αE ^ d = (3 : v.adicCompletion F) := by
    rw [← map_pow, hα, map_ofNat]
  have h3_val_lt_one : Valued.v (3 : v.adicCompletion F) < 1 := by
    have hcoe : (3 : v.adicCompletion F) =
        algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F (3 : 𝓞 F)) := by
      rw [map_ofNat, map_ofNat]
    rw [hcoe, v.algebraMap_adicCompletion (K := F), Function.comp_apply,
      v.valuedAdicCompletion_eq_valuation' (K := F), Algebra.algebraMap_self_apply,
      v.valuation_of_algebraMap]
    exact (v.intValuation_lt_one_iff_mem (3 : 𝓞 F)).mpr hpv
  have hequiv := ValuativeRel.isEquiv (valuation (v.adicCompletion F))
    (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)
  have h3_lt_one : valuation (v.adicCompletion F) (3 : v.adicCompletion F) < 1 :=
    hequiv.lt_one_iff_lt_one.mpr h3_val_lt_one
  have h3_pos : 0 < valuation (v.adicCompletion F) (3 : v.adicCompletion F) :=
    zero_lt_iff.mpr ((valuation (v.adicCompletion F)).ne_zero_iff.mpr (by norm_num))
  have hα_lt_one : valuation (v.adicCompletion F) αE < 1 := by
    by_contra hge
    rw [not_lt] at hge
    have hpow : 1 ≤ valuation (v.adicCompletion F) (αE ^ d) := by
      rw [map_pow]
      exact one_le_pow₀ hge
    rw [hαE_pow] at hpow
    exact h3_lt_one.not_ge hpow
  have h1α_int : (1 + αE : v.adicCompletion F) ∈ 𝒪[v.adicCompletion F] := by
    rw [Valuation.mem_integer_iff]
    exact (valuation _).map_add_le (by simp) hα_lt_one.le
  have hα_mem : (⟨αE, (Valuation.mem_integer_iff _ _).mpr hα_lt_one.le⟩ :
      𝒪[v.adicCompletion F]) ∈ 𝓂[v.adicCompletion F] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    exact hα_lt_one
  have h1α_res : residue 𝒪[v.adicCompletion F]
      (⟨1 + αE, h1α_int⟩ : 𝒪[v.adicCompletion F]) = 1 := by
    have hsum : (⟨1 + αE, h1α_int⟩ : 𝒪[v.adicCompletion F]) =
        1 + ⟨αE, (Valuation.mem_integer_iff _ _).mpr hα_lt_one.le⟩ := Subtype.ext rfl
    rw [hsum, map_add, map_one, (IsLocalRing.residue_eq_zero_iff _).mpr hα_mem, add_zero]
  have h1α_unit : IsUnit (⟨1 + αE, h1α_int⟩ : 𝒪[v.adicCompletion F]) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by rw [h1α_res]; exact one_ne_zero)
  let u : (v.adicCompletion F)ˣ :=
    Units.map (Subring.subtype 𝒪[v.adicCompletion F] : 𝒪[v.adicCompletion F] →* v.adicCompletion F)
      h1α_unit.unit
  have hu : u ∈ unitFiltration (v.adicCompletion F) 1 :=
    (mem_unitFiltration_one_iff_residue_eq_one _).mpr (by simpa [IsUnit.unit_spec] using h1α_res)
  exact ⟨hαE_pow, h3_pos, h3_lt_one, hα_lt_one, ⟨u, hu⟩, by simp [u, IsUnit.unit_spec]⟩

private lemma three_mul_padicValNat_lt {n : ℕ} (hn0 : n ≠ 0) (hn3 : n ≠ 3) :
    3 * padicValNat 3 n < n := by
  set k := padicValNat 3 n
  rcases eq_or_ne k 0 with hk0 | hk0
  · simp [hk0]; omega
  · rcases eq_or_ne k 1 with hk1 | hk1
    · have hdvd : 3 ∣ n := by
        have h := pow_multiplicity_dvd 3 n
        rw [← Nat.padicValNat_def, show padicValNat 3 n = 1 from hk1, pow_one] at h
        exact h
      obtain ⟨m, rfl⟩ := hdvd
      have hm2 : 2 ≤ m := by
        rcases m with _ | _ | m
        · simp at hn0
        · exact absurd rfl hn3
        · omega
      rw [hk1, mul_one]; omega
    · have hk2 : 2 ≤ k := by omega
      have hle : 3 ^ k ≤ n :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
          (by simp [k, Nat.padicValNat_def, pow_multiplicity_dvd])
      suffices hpow : ∀ m : ℕ, 2 ≤ m → 3 * m < 3 ^ m from (hpow k hk2).trans_le hle
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_ne m 1 with rfl | hm1
        · norm_num
        · have ih' := ih (by omega)
          have hm3 : 3 ≤ 3 ^ m := le_self_pow₀ (by norm_num) (by omega)
          calc 3 * (m + 1) = 3 * m + 3 := by ring
            _ < 3 ^ m + 3 ^ m := by omega
            _ ≤ 3 ^ m * 3 := by omega
            _ = 3 ^ (m + 1) := (pow_succ 3 m).symm

private lemma four_mul_padicValNat_le {n : ℕ} (hn0 : n ≠ 0) (hn3 : n ≠ 3) :
    4 * padicValNat 3 n ≤ n := by
  set k := padicValNat 3 n
  rcases eq_or_ne k 0 with hk0 | hk0
  · simp [hk0]
  · rcases eq_or_ne k 1 with hk1 | hk1
    · have hdvd : 3 ∣ n := by
        have h := pow_multiplicity_dvd 3 n
        rw [← Nat.padicValNat_def, show padicValNat 3 n = 1 from hk1, pow_one] at h
        exact h
      obtain ⟨m, rfl⟩ := hdvd
      have hm2 : 2 ≤ m := by
        rcases m with _ | _ | m
        · simp at hn0
        · exact absurd rfl hn3
        · omega
      rw [hk1, mul_one]; omega
    · have hk2 : 2 ≤ k := by omega
      have hle : 3 ^ k ≤ n :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
          (by simp [k, Nat.padicValNat_def, pow_multiplicity_dvd])
      suffices hpow : ∀ m : ℕ, 2 ≤ m → 4 * m ≤ 3 ^ m from le_trans (hpow k hk2) hle
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_ne m 1 with rfl | hm1
        · norm_num
        · have ih' := ih (by omega)
          have h4 : 4 ≤ 3 ^ m := (by norm_num : 4 ≤ 3 ^ 2).trans
            (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ m))
          calc 4 * (m + 1) = 4 * m + 4 := by ring
            _ ≤ 3 ^ m + 3 ^ m := by omega
            _ ≤ 3 ^ m * 3 := by omega
            _ = 3 ^ (m + 1) := (pow_succ 3 m).symm

private lemma valuation_logSeries_term_pow_eq {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [FinitePadicExtension E 3]
    {αE : E} {d : ℕ} (hα_pow : αE ^ d = (3 : E)) {n : ℕ} (hn0 : n ≠ 0) :
    have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (valuation E ((-1 : E) ^ (n + 1) / (n : E) * αE ^ n) *
      valuation E (3 : E) ^ padicValNat 3 n) ^ d = valuation E (3 : E) ^ n := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  have hval3_term : valuation E (n : E) = valuation E (3 : E) ^ padicValNat 3 n := by
    rw [valuation_natCast_eq_pow_mul_padicValNat (p := 3) hπ hn0,
      show (3 : E) = ((3 : ℕ) : E) from rfl,
      valuation_natCast_eq_pow_mul_padicValNat (p := 3) hπ (n := 3) (by norm_num),
      show padicValNat 3 3 = 1 from by simp [Nat.padicValNat_def], mul_one, ← pow_mul]
  have hmul : valuation E ((-1 : E) ^ (n + 1) / (n : E) * αE ^ n) * valuation E (n : E) =
      valuation E (αE ^ n) := by
    have := FinitePadicExtension.charZero E 3
    have hnE : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    rw [← map_mul]
    have hcancel : ((-1 : E) ^ (n + 1) / (n : E) * αE ^ n) * (n : E) =
        (-1 : E) ^ (n + 1) * αE ^ n := by
      field_simp
    rw [hcancel, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
  rw [← hval3_term, hmul, map_pow, ← pow_mul, mul_comm n d, pow_mul, ← map_pow, hα_pow]

/-- **Counterexample on `F = ℚ(∛3)` at `p = 3`:** there exist a place `v ∣ 3` of
`CubeRootThreeField` and a principal unit `u ∈ U(F_v, 1)` such that `log_3(u)` is a unit in
`𝒪[F_v]ˣ` (`Valued.v (log_3 u) = 1`), hence `log_3(u) ∉ 𝓂[F_v]`. -/
theorem errata_cuberoot_three_log_not_mem_maximalIdeal :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ v : HeightOneSpectrum (𝓞 CubeRootThreeField),
      (3 : 𝓞 CubeRootThreeField) ∈ v.asIdeal ∧
      let _ : Finite (𝓞 CubeRootThreeField ⧸ v.asIdeal) :=
        Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      ∃ u : unitFiltration (v.adicCompletion CubeRootThreeField) 1,
        Valued.v (NormedSpace.log ((u : (v.adicCompletion CubeRootThreeField)ˣ) :
          v.adicCompletion CubeRootThreeField)) = 1 ∧
        IsUnit (NormedSpace.log ((u : (v.adicCompletion CubeRootThreeField)ˣ) :
          v.adicCompletion CubeRootThreeField)) ∧
        ¬ ∃ z ∈ 𝓂[v.adicCompletion CubeRootThreeField],
          (z : v.adicCompletion CubeRootThreeField) =
            NormedSpace.log ((u : (v.adicCompletion CubeRootThreeField)ˣ) :
              v.adicCompletion CubeRootThreeField) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨v, hv3⟩ := exists_heightOneSpectrum_lyingOver_prime CubeRootThreeField 3
  let E := v.adicCompletion CubeRootThreeField
  let _ : Finite (𝓞 CubeRootThreeField ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : CharZero E := charZero_adicCompletion CubeRootThreeField v
  let _ : CharP 𝓀[E] 3 := charP_residueField_adicCompletion CubeRootThreeField 3 v hv3
  let _ : FinitePadicExtension E 3 := finitePadicExtensionOfCharZero E 3
  obtain ⟨hα_pow, h3_pos, h3_lt, _, u, hu_coe⟩ :=
    exists_unitFiltration_one_of_root_pow_eq_three v hv3 CubeRootThreeField.alpha_pow_three
  let αE : E := algebraMap CubeRootThreeField E CubeRootThreeField.alpha
  let f : ℕ → E := fun n ↦ (-1 : E) ^ (n + 1) / (n : E) * (((u : Eˣ) : E) - 1) ^ n
  have hf : HasSum f (NormedSpace.log ((u : Eˣ) : E)) :=
    hasSum_log_of_mem_unitFiltration_one 3 u.2
  have hsub1 : ((u : Eˣ) : E) - 1 = αE := by rw [hu_coe, add_sub_cancel_left]
  have hf3 : f 3 = 1 := by
    simp only [f, hsub1]
    rw [show (-1 : E) ^ (3 + 1) = 1 from by norm_num, show αE ^ 3 = (3 : E) from hα_pow]
    norm_num
  let g : ℕ → E := Function.update f 3 0
  have hg : HasSum g (NormedSpace.log ((u : Eˣ) : E) - 1) := by
    simpa [hf3, sub_eq_add_neg, add_comm] using hf.update 3 0
  have hterm_lt : ∀ n, valuation E (g n) < 1 := fun n ↦ by
    rcases eq_or_ne n 3 with rfl | hn3
    · simp [g]
    · dsimp only [g]
      rw [Function.update_of_ne hn3]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [f]
      · have hfn_pow : valuation E (f n) ^ 3 < 1 := by
          have hpeq := valuation_logSeries_term_pow_eq hα_pow hn0
          have hfn_eq : f n = (-1 : E) ^ (n + 1) / (n : E) * αE ^ n := by simp [f, hsub1]
          rw [← hfn_eq] at hpeq
          rw [← mul_lt_mul_iff_left₀ (pow_pos (pow_pos h3_pos (padicValNat 3 n)) 3), one_mul,
            ← mul_pow, hpeq, ← pow_mul, mul_comm (padicValNat 3 n) 3]
          exact pow_lt_pow_right_of_lt_one₀ h3_pos h3_lt (three_mul_padicValNat_lt hn0 hn3)
        by_contra hge
        rw [not_lt] at hge
        exact hfn_pow.not_ge (one_le_pow₀ hge)
  have hsub_lt : valuation E (NormedSpace.log ((u : Eˣ) : E) - 1) < 1 := by
    simpa using valuation_lt_of_hasSum hg 1 hterm_lt
  have hval_log : valuation E (NormedSpace.log ((u : Eˣ) : E)) = 1 := by
    rw [← sub_add_cancel (NormedSpace.log ((u : Eˣ) : E)) 1]
    exact (Valuation.map_add_eq_of_lt_right _ (by simpa [map_one] using hsub_lt)).trans
      (map_one _)
  have hequiv := ValuativeRel.isEquiv (valuation E) (Valued.v : Valuation E ℤᵐ⁰)
  have hv_one : Valued.v (NormedSpace.log ((u : Eˣ) : E)) = 1 :=
    hequiv.eq_one_iff_eq_one.mp hval_log
  have hlog_ne : NormedSpace.log ((u : Eˣ) : E) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hv_one
    exact zero_ne_one hv_one
  refine ⟨v, hv3, u, hv_one, isUnit_iff_ne_zero.mpr hlog_ne, ?_⟩
  rintro ⟨z, hz, hzlog⟩
  have hz_lt : valuation E (z : E) < 1 := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one] at hz
    exact hz
  rw [hzlog, hval_log] at hz_lt
  exact lt_irrefl 1 hz_lt

/-- **Counterexample on `F = ℚ(∜3)` at `p = 3`:** there exist a place `v ∣ 3` of
`FourthRootThreeField` and a principal unit `u ∈ U(F_v, 1)` such that
`1 < valuation F_v (log_3 u)`, hence `log_3(u) ∉ 𝒪[F_v]` (and a fortiori `log_3(u) ∉ 𝓂[F_v]`). -/
theorem errata_fourthroot_three_log_not_mem_integerRing :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ v : HeightOneSpectrum (𝓞 FourthRootThreeField),
      (3 : 𝓞 FourthRootThreeField) ∈ v.asIdeal ∧
      let _ : Finite (𝓞 FourthRootThreeField ⧸ v.asIdeal) :=
        Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      ∃ u : unitFiltration (v.adicCompletion FourthRootThreeField) 1,
        1 < valuation (v.adicCompletion FourthRootThreeField)
          (NormedSpace.log ((u : (v.adicCompletion FourthRootThreeField)ˣ) :
            v.adicCompletion FourthRootThreeField)) ∧
        NormedSpace.log ((u : (v.adicCompletion FourthRootThreeField)ˣ) :
          v.adicCompletion FourthRootThreeField) ∉ 𝒪[v.adicCompletion FourthRootThreeField] ∧
        ¬ ∃ z ∈ 𝓂[v.adicCompletion FourthRootThreeField],
          (z : v.adicCompletion FourthRootThreeField) =
            NormedSpace.log ((u : (v.adicCompletion FourthRootThreeField)ˣ) :
              v.adicCompletion FourthRootThreeField) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨v, hv3⟩ := exists_heightOneSpectrum_lyingOver_prime FourthRootThreeField 3
  let E := v.adicCompletion FourthRootThreeField
  let _ : Finite (𝓞 FourthRootThreeField ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : CharZero E := charZero_adicCompletion FourthRootThreeField v
  let _ : CharP 𝓀[E] 3 := charP_residueField_adicCompletion FourthRootThreeField 3 v hv3
  let _ : FinitePadicExtension E 3 := finitePadicExtensionOfCharZero E 3
  obtain ⟨hα_pow, h3_pos, h3_lt, _, u, hu_coe⟩ :=
    exists_unitFiltration_one_of_root_pow_eq_three v hv3 FourthRootThreeField.alpha_pow_four
  let αE : E := algebraMap FourthRootThreeField E FourthRootThreeField.alpha
  let f : ℕ → E := fun n ↦ (-1 : E) ^ (n + 1) / (n : E) * (((u : Eˣ) : E) - 1) ^ n
  have hf : HasSum f (NormedSpace.log ((u : Eˣ) : E)) :=
    hasSum_log_of_mem_unitFiltration_one 3 u.2
  have hsub1 : ((u : Eˣ) : E) - 1 = αE := by rw [hu_coe, add_sub_cancel_left]
  have hf3_gt : 1 < valuation E (f 3) := by
    have hpow : 1 < valuation E (f 3) ^ 4 := by
      have hpeq := valuation_logSeries_term_pow_eq hα_pow (n := 3) (by norm_num)
      have hf3_eq : f 3 = (-1 : E) ^ (3 + 1) / ((3 : ℕ) : E) * αE ^ 3 := by simp [f, hsub1]
      rw [← hf3_eq, show padicValNat 3 3 = 1 from by simp [Nat.padicValNat_def], pow_one] at hpeq
      rw [← mul_lt_mul_iff_left₀ (pow_pos h3_pos 4), one_mul, ← mul_pow, hpeq]
      exact pow_lt_pow_right_of_lt_one₀ h3_pos h3_lt (by omega : 3 < 4)
    by_contra hle
    rw [not_lt] at hle
    exact hpow.not_ge (pow_le_one₀ zero_le hle)
  have hf3_ne : valuation E (f 3) ≠ 0 := (zero_lt_one.trans hf3_gt).ne'
  let g : ℕ → E := Function.update f 3 0
  have hg : HasSum g (NormedSpace.log ((u : Eˣ) : E) - f 3) := by
    simpa [sub_eq_add_neg, add_comm] using hf.update 3 0
  have hterm_le : ∀ n, valuation E (g n) ≤ 1 := fun n ↦ by
    rcases eq_or_ne n 3 with rfl | hn3
    · simp [g]
    · dsimp only [g]
      rw [Function.update_of_ne hn3]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [f]
      · have hfn_pow : valuation E (f n) ^ 4 ≤ 1 := by
          have hpeq := valuation_logSeries_term_pow_eq hα_pow hn0
          have hfn_eq : f n = (-1 : E) ^ (n + 1) / (n : E) * αE ^ n := by simp [f, hsub1]
          rw [← hfn_eq] at hpeq
          rw [← mul_le_mul_iff_left₀ (pow_pos (pow_pos h3_pos (padicValNat 3 n)) 4), one_mul,
            ← mul_pow, hpeq, ← pow_mul, mul_comm (padicValNat 3 n) 4]
          exact pow_le_pow_right_of_le_one' h3_lt.le (four_mul_padicValNat_le hn0 hn3)
        by_contra hgt
        rw [not_le] at hgt
        exact hfn_pow.not_gt (one_lt_pow₀ hgt (by norm_num))
  have hsub_lt : valuation E (NormedSpace.log ((u : Eˣ) : E) - f 3) < valuation E (f 3) :=
    valuation_lt_of_hasSum hg (Units.mk0 _ hf3_ne) fun n ↦ (hterm_le n).trans_lt hf3_gt
  have hval_log : valuation E (NormedSpace.log ((u : Eˣ) : E)) = valuation E (f 3) := by
    rw [← sub_add_cancel (NormedSpace.log ((u : Eˣ) : E)) (f 3)]
    exact Valuation.map_add_eq_of_lt_right _ hsub_lt
  have hlog_gt : 1 < valuation E (NormedSpace.log ((u : Eˣ) : E)) := hval_log ▸ hf3_gt
  have hlog_not_mem : NormedSpace.log ((u : Eˣ) : E) ∉ 𝒪[E] := by
    rw [Valuation.mem_integer_iff, not_le]
    exact hlog_gt
  exact ⟨v, hv3, u, hlog_gt, hlog_not_mem, fun ⟨z, _, hzlog⟩ ↦
    hlog_not_mem (hzlog ▸ z.2)⟩

/-- **Universal disproof of the unrestricted Section 3.1 inclusion
(`main.tex` lines 209, 212–214):** it is false that for every number field `F`, prime `p`,
place `v ∣ p`, and principal unit `u ∈ U(F_v, 1)`, `NormedSpace.log (u : F_v)` lies in
`𝓂[F_v]`. -/
theorem not_forall_adicCompletion_log_unitFiltration_one_mem_maximalIdeal :
    ¬ ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
      (v : HeightOneSpectrum (𝓞 F)) (_hpv : (p : 𝓞 F) ∈ v.asIdeal),
      let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      ∀ u : unitFiltration (v.adicCompletion F) 1,
        ∃ z ∈ 𝓂[v.adicCompletion F],
          (z : v.adicCompletion F) =
            NormedSpace.log ((u : (v.adicCompletion F)ˣ) : v.adicCompletion F) := by
  intro h
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨v, hv3, u, _, _, hnot⟩ := errata_cuberoot_three_log_not_mem_maximalIdeal
  exact hnot (h CubeRootThreeField 3 v hv3 u)

/-- **Universal disproof of integrality of `log_p(1 + 𝓂_{F_v})` without ramification bounds
(`main.tex` lines 209, 212–214):** it is false that `NormedSpace.log (u : F_v)` always lies in
`𝒪[F_v]` for arbitrary number fields `F` and places `v ∣ p`. -/
theorem not_forall_adicCompletion_log_unitFiltration_one_mem_integerRing :
    ¬ ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
      (v : HeightOneSpectrum (𝓞 F)) (_hpv : (p : 𝓞 F) ∈ v.asIdeal),
      let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      ∀ u : unitFiltration (v.adicCompletion F) 1,
        NormedSpace.log ((u : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈
          𝒪[v.adicCompletion F] := by
  intro h
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨v, hv3, u, _, hnot, _⟩ := errata_fourthroot_three_log_not_mem_integerRing
  exact hnot (h FourthRootThreeField 3 v hv3 u)

end ErrataCounterexamples

end Papers.arxiv_2601_18187
