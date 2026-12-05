module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Digambar Patil, "Unique
   decomposition of orders", arXiv:2606.10521 (v1), https://arxiv.org/abs/2606.10521. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.DedekindDomain.SpRankOverring
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import TauCeti.RingTheory.Localization.Integral

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.DedekindDomain.Overring

/-!
# Subrings and Integral Closures in Number Fields

Formalization of Section 2, Part 1 (lines 200–279) of `Part1-FTO.tex`
(`arXiv:2606.10521v1`). All declarations live inside `namespace Papers.arxiv_2606_10521`.

## Main declarations

- `localSubringAt`, `localSubringAtEquiv`, `localSubringAt_eq_valuationSubring`,
  `iInf_localSubringAt_eq_range`, `iInf_localSubringAt_eq_self`: localizations at nonzero prime
  ideals inside the fraction field and their intersection.
- `finite_quotient_span_prime`, `natCard_quotient_span_prime_le`: finiteness and cardinality bound
  for `R ⧸ pR` when `Frac(R)` is a number field.
- `finite_quotient_span_prime_pow`, `natCard_quotient_span_prime_pow`,
  `erratum_lem2_noeth_char_p_counterexample`: finiteness and cardinality formula for `R ⧸ p^k R`
  under `[CharZero R]`, plus a counterexample in characteristic `p`.
- `finite_quotient_span_int_of_ne_zero`, `finite_quotient_of_ne_bot`,
  `finite_quotient_ideal_span_of_ne_zero`, `hasFiniteQuotients_of_numberField`,
  `isNoetherianRing_of_subring_numberField`, `dimensionLEOne_of_subring_numberField`,
  `isDedekindDomain_integralClosure_of_subring_numberField`,
  `isDedekindDomain_integralClosure_of_isFractionRing`: finite quotients, Noetherianity, Krull
  dimension at most one, and Dedekind integral closure for subrings of number fields.
- `isLocalization_integralClosure_ofField`, `localization_integralClosure_eq`: commutation of
  localization and integral closure inside the fraction field.

## Source correspondence

- `\label{lem1-noeth}`: `finite_quotient_span_prime`, `natCard_quotient_span_prime_le`.
- `\label{lem2-noeth}`: `finite_quotient_span_prime_pow`, `natCard_quotient_span_prime_pow`,
  `erratum_lem2_noeth_char_p_counterexample`.
- `\label{R/I-finite}`: `finite_quotient_span_int_of_ne_zero`, `finite_quotient_of_ne_bot`,
  `finite_quotient_ideal_span_of_ne_zero`, `hasFiniteQuotients_of_numberField`,
  `isNoetherianRing_of_subring_numberField`, `dimensionLEOne_of_subring_numberField`,
  `isDedekindDomain_integralClosure_of_subring_numberField`,
  `isDedekindDomain_integralClosure_of_isFractionRing`.
- `\label{localintersection}`: `iInf_localSubringAt_eq_range`, `iInf_localSubringAt_eq_self`.
- `\label{localizationofintegralclosure}`: `isLocalization_integralClosure_ofField`,
  `localization_integralClosure_eq`.

## Formalization Notes

- In `\label{lem2-noeth}` (`Part1-FTO.tex`, lines 231–239 of `arXiv:2606.10521v1`), the statement
  omits characteristic zero (or `(p : R) ≠ 0`), under which multiplication by `p^m` is injective.
  In `R = ZMod p` for a prime `p`, `|R / pR| = p` is finite yet `|R / p^2 R| = p ≠ p^2`
  (`erratum_lem2_noeth_char_p_counterexample`); the proof also writes `\sum` in place of `\prod`.
  The repaired lemmas assume `[CharZero R]`.
-/

@[expose] public section

namespace Papers.arxiv_2606_10521

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

section LocalSubringAt

section Domain

variable (R K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The localization of an integral domain `R` at a nonzero prime ideal `ρ`, viewed as a
subring of its fraction field `K`. -/
noncomputable def localSubringAt (ρ : HeightOneSpectrum R) : Subring K :=
  (Localization.subalgebra.ofField K ρ.asIdeal.primeCompl
    ρ.asIdeal.primeCompl_le_nonZeroDivisors).toSubring

/-- Definitional characterization of `localSubringAt`. -/
lemma localSubringAt_def (ρ : HeightOneSpectrum R) :
    localSubringAt R K ρ = (Localization.subalgebra.ofField K ρ.asIdeal.primeCompl
      ρ.asIdeal.primeCompl_le_nonZeroDivisors).toSubring :=
  rfl

variable {R K}

/-- Membership in `localSubringAt R K ρ` is characterized by fractions `a * s⁻¹` with `a ∈ R`
and `s ∉ ρ.asIdeal`. -/
@[simp, grind =] lemma mem_localSubringAt_iff {ρ : HeightOneSpectrum R} {x : K} :
    x ∈ localSubringAt R K ρ ↔
      ∃ a : R, ∃ s ∉ ρ.asIdeal, x = algebraMap R K a * (algebraMap R K s)⁻¹ :=
  ⟨fun ⟨a, s, hs, hx⟩ ↦ ⟨a, s, hs, hx⟩, fun ⟨a, s, hs, hx⟩ ↦ ⟨a, s, hs, hx⟩⟩

/-- Every element of `R` maps into `localSubringAt R K ρ`. -/
lemma algebraMap_mem_localSubringAt (ρ : HeightOneSpectrum R) (r : R) :
    algebraMap R K r ∈ localSubringAt R K ρ :=
  mem_localSubringAt_iff.mpr ⟨r, 1, ρ.isPrime.one_notMem, by simp⟩

variable (R K) in
/-- The canonical ring isomorphism between `localSubringAt R K ρ` and
`Localization.AtPrime ρ.asIdeal`. -/
noncomputable def localSubringAtEquiv (ρ : HeightOneSpectrum R) :
    localSubringAt R K ρ ≃+* Localization.AtPrime ρ.asIdeal :=
  (IsLocalization.algEquiv ρ.asIdeal.primeCompl
    (Localization.subalgebra.ofField K ρ.asIdeal.primeCompl
      ρ.asIdeal.primeCompl_le_nonZeroDivisors)
    (Localization.AtPrime ρ.asIdeal)).toRingEquiv

/-- Definitional characterization of `localSubringAtEquiv`. -/
lemma localSubringAtEquiv_def (ρ : HeightOneSpectrum R) :
    localSubringAtEquiv R K ρ = (IsLocalization.algEquiv ρ.asIdeal.primeCompl
      (Localization.subalgebra.ofField K ρ.asIdeal.primeCompl
        ρ.asIdeal.primeCompl_le_nonZeroDivisors)
      (Localization.AtPrime ρ.asIdeal)).toRingEquiv :=
  rfl

/-- Evaluating `localSubringAtEquiv R K ρ` on an element of `R` gives its canonical image in
`Localization.AtPrime ρ.asIdeal`. -/
@[simp, grind =] lemma localSubringAtEquiv_algebraMap (ρ : HeightOneSpectrum R) (r : R) :
    localSubringAtEquiv R K ρ ⟨algebraMap R K r, algebraMap_mem_localSubringAt ρ r⟩ =
      algebraMap R (Localization.AtPrime ρ.asIdeal) r :=
  (IsLocalization.algEquiv ρ.asIdeal.primeCompl
    (Localization.subalgebra.ofField K ρ.asIdeal.primeCompl
      ρ.asIdeal.primeCompl_le_nonZeroDivisors)
    (Localization.AtPrime ρ.asIdeal)).commutes r

/-- The inverse of `localSubringAtEquiv R K ρ` sends `algebraMap R _ r` to `algebraMap R K r`
inside `localSubringAt R K ρ`. -/
@[simp, grind =] lemma localSubringAtEquiv_symm_algebraMap (ρ : HeightOneSpectrum R) (r : R) :
    ((localSubringAtEquiv R K ρ).symm (algebraMap R (Localization.AtPrime ρ.asIdeal) r) : K) =
      algebraMap R K r := by
  have h := congrArg (Subtype.val : localSubringAt R K ρ → K)
    ((localSubringAtEquiv R K ρ).symm_apply_apply ⟨algebraMap R K r,
      algebraMap_mem_localSubringAt ρ r⟩)
  simpa [localSubringAtEquiv_algebraMap] using h

private lemma localSubringAt_fractionRing_eq_localOverring (ρ : HeightOneSpectrum R) :
    localSubringAt R (FractionRing R) ρ = Ideal.localOverring R ρ.asIdeal := by
  rw [localSubringAt_def, Ideal.localOverring_of_isPrime (hM := ρ.isPrime)]

variable (R K) in
/-- The intersection of the localizations of an integral domain `R` at all its nonzero prime
ideals inside its fraction field `K` equals the image of `R`. -/
theorem iInf_localSubringAt_eq_range :
    (⨅ ρ : HeightOneSpectrum R, localSubringAt R K ρ) = (algebraMap R K).range := by
  refine le_antisymm ?_ (le_iInf fun ρ _ ⟨r, hr⟩ ↦ hr ▸ algebraMap_mem_localSubringAt ρ r)
  intro x hx
  rw [Subring.mem_iInf] at hx
  let e : FractionRing R ≃ₐ[R] K := FractionRing.algEquiv R K
  let y : FractionRing R := e.symm x
  have hy_inter : y ∈ Ideal.interOverring R (Ideal.maxSpectrum R) := by
    rw [Ideal.mem_interOverring_iff]
    intro M hM
    let ρ : HeightOneSpectrum R := ⟨M, hM.1.isPrime, hM.2⟩
    rw [← localSubringAt_fractionRing_eq_localOverring ρ]
    obtain ⟨a, s, hs, hxs⟩ := mem_localSubringAt_iff.mp (hx ρ)
    refine mem_localSubringAt_iff.mpr ⟨a, s, hs, ?_⟩
    have ha : e.symm (algebraMap R K a) = algebraMap R (FractionRing R) a :=
      e.symm.commutes a
    have hs' : e.symm (algebraMap R K s) = algebraMap R (FractionRing R) s :=
      e.symm.commutes s
    simp only [y, hxs, map_mul, map_inv₀, ha, hs']
  rw [Ideal.interOverring_maxSpectrum_eq_range R] at hy_inter
  obtain ⟨r, hr⟩ := hy_inter
  refine ⟨r, ?_⟩
  calc algebraMap R K r
      = e (algebraMap R (FractionRing R) r) := (e.commutes r).symm
    _ = e y := by rw [hr]
    _ = x := e.apply_symm_apply x

end Domain

section Dedekind

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Over a Dedekind domain `R`, `localSubringAt R K ρ` equals the underlying subring of the
`ρ`-adic valuation subring. -/
theorem localSubringAt_eq_valuationSubring (ρ : HeightOneSpectrum R) :
    localSubringAt R K ρ = (ρ.valuation K).valuationSubring.toSubring := by
  rw [localSubringAt_def, ← ρ.valuationSubringAtPrime_toSubring (K := K),
    ρ.valuationSubringAtPrime_eq_valuationSubring (K := K)]

end Dedekind


/-- The intersection of the localizations of a subring `R ≤ K` with fraction field `K` at all
its nonzero prime ideals equals `R`. -/
theorem iInf_localSubringAt_eq_self {K : Type*} [Field K] (R : Subring K)
    [IsFractionRing R K] :
    (⨅ ρ : IsDedekindDomain.HeightOneSpectrum R,
      localSubringAt R K ρ) = R := by
  rw [iInf_localSubringAt_eq_range]
  exact R.range_subtype

end LocalSubringAt

section Lemma1Noeth


private abbrev quotientSpanPrimeZModModule (R : Type*) [CommRing R] (p : ℕ) :
    Module (ZMod p) (R ⧸ Ideal.span {(p : R)}) :=
  QuotientAddGroup.zmodModule (fun r ↦ by
    rw [nsmul_eq_mul]
    exact Ideal.mul_mem_right r _ (Ideal.subset_span rfl))

private lemma linearIndependent_map_of_quotient_linearIndependent
    {R K : Type*} [CommRing R] [Field K] [NumberField K]
    [Algebra R K] [IsFractionRing R K] {p : ℕ} (hp : p.Prime)
    {m : ℕ} (x : Fin m → R)
    (hli : let _ := quotientSpanPrimeZModModule R p
      LinearIndependent (ZMod p)
        (fun i ↦ Ideal.Quotient.mk (Ideal.span {(p : R)}) (x i))) :
    LinearIndependent ℚ (fun i ↦ algebraMap R K (x i)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ := quotientSpanPrimeZModModule R p
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra! hne
  obtain ⟨i₀, hi₀⟩ := hne
  let v : Fin m →₀ ℚ := Finsupp.equivFunOnFinite.symm c
  have hv : Finsupp.linearCombination ℚ (fun i ↦ algebraMap R K (x i)) v = 0 := by
    simpa [v, Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hc
  obtain ⟨b, hb, v', hv', hv'sum⟩ :=
    IsFractionRing.exists_linearCombination_eq_zero ℤ (fun i ↦ algebraMap R K (x i)) v hv
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  let g : ℕ := Finset.univ.gcd (fun i ↦ (v' i).natAbs)
  have hvi₀ : v' i₀ ≠ 0 := by
    intro h0
    have hmul : algebraMap ℤ ℚ (b : ℤ) * c i₀ = 0 := by
      have := hv' i₀
      rw [h0, map_zero] at this
      simpa [v, Algebra.smul_def] using this.symm
    rcases mul_eq_zero.mp hmul with hb' | hc'
    · exact hb0 (by simpa using hb')
    · exact hi₀ hc'
  have hg_pos : 0 < g := by
    refine Nat.pos_of_ne_zero fun hg0 ↦ hvi₀ ?_
    have hdvd : g ∣ (v' i₀).natAbs := Finset.gcd_dvd (Finset.mem_univ i₀)
    rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
    exact hdvd
  let d : Fin m → ℤ := fun i ↦ v' i / (g : ℤ)
  have hd_mul (i : Fin m) : (g : ℤ) * d i = v' i := by
    apply Int.mul_ediv_cancel'
    exact Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  have hsum_R : ∑ i, d i • x i = 0 := by
    apply IsFractionRing.injective R K
    rw [map_zero, map_sum]
    have hgK : ((g : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr hg_pos.ne')
    apply mul_left_cancel₀ hgK
    rw [mul_zero, Finset.mul_sum]
    calc ∑ i, ((g : ℤ) : K) * algebraMap R K (d i • x i)
        = ∑ i, v' i • algebraMap R K (x i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [zsmul_eq_mul, map_mul, map_intCast, ← mul_assoc, ← Int.cast_mul, hd_mul i,
            zsmul_eq_mul]
      _ = 0 := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype, zsmul_eq_mul] using hv'sum
  have hsum_Q : ∑ i, (d i : ZMod p) • Ideal.Quotient.mk (Ideal.span {(p : R)}) (x i) = 0 := by
    have hmk := congrArg (Ideal.Quotient.mk (Ideal.span {(p : R)})) hsum_R
    rw [map_zero, map_sum] at hmk
    refine hmk.symm.trans ?_ |>.symm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, ← ZMod.intCast_zmod_cast (d i : ZMod p), Int.cast_smul_eq_zsmul,
      ZMod.coe_intCast, eq_comm, ← sub_eq_zero]
    have heq_int : d i % (p : ℤ) - d i = (p : ℤ) * -(d i / (p : ℤ)) := by
      have hmod := Int.emod_add_mul_ediv (d i) (p : ℤ)
      linarith
    have heq : ((d i % (p : ℤ) : ℤ) : R) - (d i : R) = (p : R) * (-(d i / (p : ℤ)) : ℤ) := by
      have hcast := congrArg (Int.cast : ℤ → R) heq_int
      simpa using hcast
    have hsmul_diff :
        ((d i % (p : ℤ) : ℤ) • Ideal.Quotient.mk (Ideal.span {(p : R)}) (x i)) -
          (d i • Ideal.Quotient.mk (Ideal.span {(p : R)}) (x i)) =
          Ideal.Quotient.mk (Ideal.span {(p : R)})
            ((((d i % (p : ℤ) : ℤ) : R) - (d i : R)) * x i) := by
      rw [← map_zsmul, ← map_zsmul, ← map_sub, zsmul_eq_mul, zsmul_eq_mul, sub_mul]
    rw [hsmul_diff, heq, mul_assoc, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hd_zero := (Fintype.linearIndependent_iff.mp hli) (fun i ↦ (d i : ZMod p)) hsum_Q
  have hpdvd (i : Fin m) : p ∣ (d i).natAbs := by
    have hi := hd_zero i
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
    exact Int.ofNat_dvd_left.mp hi
  have hgp : g * p ∣ g := by
    refine Finset.dvd_gcd fun i _ ↦ ?_
    obtain ⟨k, hk⟩ := hpdvd i
    refine ⟨k, ?_⟩
    have habs : (v' i).natAbs = g * (d i).natAbs := by
      rw [← hd_mul i, Int.natAbs_mul, Int.natAbs_natCast]
    rw [habs, hk, mul_assoc]
  have hle : g * p ≤ g := Nat.le_of_dvd hg_pos hgp
  nlinarith [hp.one_lt]

private lemma quotient_linearIndependent_card_le
    {R K : Type*} [CommRing R] [Field K] [NumberField K]
    [Algebra R K] [IsFractionRing R K] {p : ℕ} (hp : p.Prime)
    {m : ℕ} (v : Fin m → R ⧸ Ideal.span {(p : R)})
    (hv : let _ := quotientSpanPrimeZModModule R p; LinearIndependent (ZMod p) v) :
    m ≤ Module.finrank ℚ K := by
  let _ := quotientSpanPrimeZModModule R p
  choose x hx using fun i ↦ Ideal.Quotient.mk_surjective (v i)
  have hv' : LinearIndependent (ZMod p)
      (fun i ↦ Ideal.Quotient.mk (Ideal.span {(p : R)}) (x i)) :=
    (funext hx : (fun i ↦ Ideal.Quotient.mk (Ideal.span {(p : R)}) (x i)) = v) ▸ hv
  simpa using (linearIndependent_map_of_quotient_linearIndependent hp x hv').fintype_card_le_finrank

/-- For a ring `R` whose fraction field `K` is a number field and any rational prime `p`,
the quotient `R ⧸ pR` is finite. -/
theorem finite_quotient_span_prime {R K : Type*} [CommRing R] [Field K]
    [NumberField K] [Algebra R K] [IsFractionRing R K] {p : ℕ} (hp : p.Prime) :
    Finite (R ⧸ Ideal.span {(p : R)}) := by
  have : Fact p.Prime := ⟨hp⟩
  let _ := quotientSpanPrimeZModModule R p
  have hrank : Module.rank (ZMod p) (R ⧸ Ideal.span {(p : R)}) < Cardinal.aleph0 := by
    refine lt_of_le_of_lt (le_of_not_gt fun hgt ↦ ?_)
      (Cardinal.natCast_lt_aleph0 (n := Module.finrank ℚ K + 1))
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hgt.le
    have hcard := quotient_linearIndependent_card_le (K := K) hp v hv
    omega
  have hfin : Module.Finite (ZMod p) (R ⧸ Ideal.span {(p : R)}) :=
    IsNoetherian.iff_fg.mp (IsNoetherian.iff_rank_lt_aleph0.mpr hrank)
  exact @Module.finite_of_finite (ZMod p) (R ⧸ Ideal.span {(p : R)}) _ _ _ _ hfin

/-- For a ring `R` whose fraction field `K` is a number field and any rational prime `p`,
`|R ⧸ pR| ≤ p ^ [K : ℚ]`. -/
theorem natCard_quotient_span_prime_le {R K : Type*} [CommRing R] [Field K]
    [NumberField K] [Algebra R K] [IsFractionRing R K] {p : ℕ} (hp : p.Prime) :
    Nat.card (R ⧸ Ideal.span {(p : R)}) ≤ p ^ Module.finrank ℚ K := by
  have : Fact p.Prime := ⟨hp⟩
  let _ := quotientSpanPrimeZModModule R p
  have hfinQ : Finite (R ⧸ Ideal.span {(p : R)}) := finite_quotient_span_prime (K := K) hp
  have hfinMod : Module.Finite (ZMod p) (R ⧸ Ideal.span {(p : R)}) := Module.Finite.of_finite
  rw [@Module.natCard_eq_pow_finrank (ZMod p) (R ⧸ Ideal.span {(p : R)}) _ _ _ hfinMod,
    Nat.card_zmod]
  obtain ⟨v, hv⟩ :=
    exists_linearIndependent_of_le_finrank (R := ZMod p) (M := R ⧸ Ideal.span {(p : R)}) le_rfl
  exact Nat.pow_le_pow_right hp.pos (quotient_linearIndependent_card_le hp v hv)


end Lemma1Noeth

section Lemma2Noeth


private noncomputable def powMulQuotEquiv (R : Type*) [CommRing R] [IsDomain R] [CharZero R]
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (R ⧸ (Ideal.span {(p : R)} : Submodule R R)) ≃ₗ[R]
      ↥(Submodule.map (Ideal.span {((p ^ (k + 1) : ℕ) : R)}).mkQ
        (Ideal.span {((p ^ k : ℕ) : R)})) := by
  let Ik : Ideal R := Ideal.span {((p ^ k : ℕ) : R)}
  let Ik1 : Ideal R := Ideal.span {((p ^ (k + 1) : ℕ) : R)}
  let I1 : Ideal R := Ideal.span {(p : R)}
  have hpR : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpkR : ((p ^ k : ℕ) : R) ≠ 0 := by push_cast; exact pow_ne_zero k hpR
  let f : R →ₗ[R] ↥(Submodule.map Ik1.mkQ Ik) :=
    { toFun := fun r ↦ ⟨Ik1.mkQ ((p : R) ^ k * r),
        Submodule.mem_map.mpr ⟨(p : R) ^ k * r, by
          refine Ideal.mul_mem_right r Ik ?_
          rw [← Nat.cast_pow]
          exact Ideal.subset_span rfl, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (by simp [mul_add])
      map_smul' := fun c a ↦ Subtype.ext (by
        simp only [RingHom.id_apply, SetLike.val_smul, Submodule.mkQ_apply]
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_left_comm]
        simp [smul_eq_mul]) }
  have hsurj : Function.Surjective f := by
    rintro ⟨_, ⟨z, hz, rfl⟩⟩
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hz
    refine ⟨r, Subtype.ext ?_⟩
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    push_cast at hr
    rw [mul_comm r ((p : R) ^ k)] at hr
    rw [hr]
  have hker : LinearMap.ker f = I1 := by
    ext r
    simp only [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero, f, LinearMap.coe_mk,
      AddHom.coe_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, I1, Ik1,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      push_cast at hc
      rw [pow_succ, mul_assoc] at hc
      exact ⟨c, mul_left_cancel₀ (by simpa using hpkR) hc⟩
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      push_cast
      rw [pow_succ, mul_assoc]
  exact ((LinearMap.quotKerEquivOfSurjective f hsurj).symm.trans
    (Submodule.quotEquivOfEq (LinearMap.ker f) I1 hker)).symm

private lemma card_quotient_span_prime_pow_succ {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.card (R ⧸ Ideal.span {(p : R)}) * Nat.card (R ⧸ Ideal.span {((p ^ k : ℕ) : R)}) =
      Nat.card (R ⧸ Ideal.span {((p ^ (k + 1) : ℕ) : R)}) := by
  let Ik : Ideal R := Ideal.span {((p ^ k : ℕ) : R)}
  let Ik1 : Ideal R := Ideal.span {((p ^ (k + 1) : ℕ) : R)}
  have hle : Ik1 ≤ Ik := by
    rw [Ideal.span_singleton_le_span_singleton]
    push_cast
    rw [pow_succ]
    exact dvd_mul_right _ _
  rw [Nat.card_congr (powMulQuotEquiv R hp k).toEquiv]
  exact Submodule.card_quotient_mul_card_quotient Ik Ik1 hle

/-- For a characteristic-zero integral domain `R` with `R ⧸ pR` finite, `R ⧸ p^k R` is finite for
every `k : ℕ`. -/
theorem finite_quotient_span_prime_pow {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {p : ℕ} (hp : p.Prime) [Finite (R ⧸ Ideal.span {(p : R)})] (k : ℕ) :
    Finite (R ⧸ Ideal.span {((p ^ k : ℕ) : R)}) := by
  induction k with
  | zero =>
    rw [show Ideal.span {((p ^ 0 : ℕ) : R)} = ⊤ by simp]
    exact Finite.of_subsingleton
  | succ k _ =>
    have hpos1 : 0 < Nat.card (R ⧸ Ideal.span {(p : R)}) := Nat.card_pos
    have hpos2 : 0 < Nat.card (R ⧸ Ideal.span {((p ^ k : ℕ) : R)}) := Nat.card_pos
    exact Nat.finite_of_card_ne_zero
      (card_quotient_span_prime_pow_succ (R := R) hp k ▸ Nat.mul_ne_zero hpos1.ne' hpos2.ne')

/-- For a characteristic-zero integral domain `R` and prime `p`,
`|R ⧸ p^k R| = |R ⧸ pR| ^ k`. -/
theorem natCard_quotient_span_prime_pow {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.card (R ⧸ Ideal.span {((p ^ k : ℕ) : R)}) = Nat.card (R ⧸ Ideal.span {(p : R)}) ^ k := by
  induction k with
  | zero =>
    rw [show Ideal.span {((p ^ 0 : ℕ) : R)} = ⊤ by simp, pow_zero]
    exact Nat.card_unique
  | succ k ih =>
    rw [← card_quotient_span_prime_pow_succ hp k, ih, pow_succ']

/-- **Erratum counterexample for Lemma `\label{lem2-noeth}` (`Part1-FTO.tex`, lines 231–239)**:
without characteristic zero (or `(p : R) ≠ 0`), for `R = ZMod p` (`p` prime) the quotient `R ⧸ pR`
is finite of cardinality `p`, yet `|R ⧸ p^2 R| = p ≠ p ^ 2`. -/
theorem erratum_lem2_noeth_char_p_counterexample (p : ℕ) [Fact p.Prime] :
    IsDomain (ZMod p) ∧ Finite (ZMod p ⧸ Ideal.span {(p : ZMod p)}) ∧
      Nat.card (ZMod p ⧸ Ideal.span {((p ^ 2 : ℕ) : ZMod p)}) ≠
        Nat.card (ZMod p ⧸ Ideal.span {(p : ZMod p)}) ^ 2 := by
  have hp1 : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hp2 : ((p ^ 2 : ℕ) : ZMod p) = 0 := by rw [Nat.cast_pow, hp1, zero_pow (by norm_num)]
  have hbot1 : Ideal.span {(p : ZMod p)} = ⊥ := by rw [hp1, Ideal.span_singleton_zero]
  have hbot2 : Ideal.span {((p ^ 2 : ℕ) : ZMod p)} = ⊥ := by rw [hp2, Ideal.span_singleton_zero]
  have hcard1 : Nat.card (ZMod p ⧸ Ideal.span {(p : ZMod p)}) = p := by
    rw [hbot1, Nat.card_congr (RingEquiv.quotientBot (R := ZMod p) : _ ≃+* ZMod p).toEquiv,
      Nat.card_zmod]
  have hcard2 : Nat.card (ZMod p ⧸ Ideal.span {((p ^ 2 : ℕ) : ZMod p)}) = p := by
    rw [hbot2, Nat.card_congr (RingEquiv.quotientBot (R := ZMod p) : _ ≃+* ZMod p).toEquiv,
      Nat.card_zmod]
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [hcard1, hcard2]
  have hlt : p < p ^ 2 := by nlinarith [(Fact.out : p.Prime).one_lt]
  exact hlt.ne


end Lemma2Noeth

section FiniteQuotientsAndDedekind


private instance numberField_fractionRing_of_subring {K : Type*} [Field K] [NumberField K]
    (R : Subring K) : NumberField (FractionRing R) := by
  let φ : FractionRing R →+* K := IsFractionRing.lift (Subring.subtype_injective R)
  have hchar : CharZero (FractionRing R) := φ.charZero
  let _ : Algebra (FractionRing R) K := RingHom.toAlgebra φ
  have : IsScalarTower ℚ (FractionRing R) K := IsScalarTower.of_algebraMap_eq fun q ↦ by
    change algebraMap ℚ K q = φ (algebraMap ℚ (FractionRing R) q)
    rw [eq_ratCast, eq_ratCast, map_ratCast]
  exact NumberField.of_tower ℚ K (FractionRing R)

/-- For any subring `R` of a number field `K` and any nonzero integer `n`, `R ⧸ nR` is finite. -/
theorem finite_quotient_span_int_of_ne_zero {K : Type*} [Field K] [NumberField K] (R : Subring K)
    {n : ℤ} (hn : n ≠ 0) : Finite (R ⧸ Ideal.span {(n : R)}) := by
  have hspan : Ideal.span {(n : R)} = Ideal.span {((n.natAbs : ℕ) : R)} := by
    rcases Int.natAbs_eq n with h | h
    · rw [← Int.cast_natCast (R := R), ← h]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, Ideal.span_singleton_neg]
  rw [hspan]
  have hm0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  suffices h : ∀ m : ℕ, m ≠ 0 → Finite (R ⧸ Ideal.span {(m : R)}) from h n.natAbs hm0
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 1 with rfl | hm1
    · have htop : Ideal.span {((1 : ℕ) : R)} = ⊤ := by simp
      rw [htop]
      exact Finite.of_subsingleton
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      let k := m / p
      have hk_pos : 0 < k := Nat.div_pos (Nat.minFac_le (Nat.pos_of_ne_zero hm)) hp.pos
      have hk_lt : k < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) hp.one_lt
      have hmk : m = p * k := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
      have hfin_k : Finite (R ⧸ Ideal.span {(k : R)}) := ih k hk_lt hk_pos.ne'
      have hfin_p : Finite (R ⧸ Ideal.span {(p : R)}) :=
        finite_quotient_span_prime (R := R) (K := FractionRing R) hp
      let Ik : Ideal R := Ideal.span {(k : R)}
      let Im : Ideal R := Ideal.span {(m : R)}
      have hle : Im ≤ Ik := by
        rw [Ideal.span_singleton_le_span_singleton, hmk, Nat.cast_mul]
        exact dvd_mul_left _ _
      let f : R →ₗ[R] ↥(Submodule.map Im.mkQ Ik) :=
        { toFun := fun r ↦ ⟨Im.mkQ ((k : R) * r),
            Submodule.mem_map.mpr ⟨(k : R) * r,
              Ideal.mul_mem_right r Ik (Ideal.subset_span rfl), rfl⟩⟩
          map_add' := fun a b ↦ Subtype.ext (by simp [mul_add])
          map_smul' := fun c a ↦ Subtype.ext (by
            simp only [RingHom.id_apply, SetLike.val_smul, Submodule.mkQ_apply]
            rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_left_comm]
            simp [smul_eq_mul]) }
      let g : R ⧸ Ideal.span {(p : R)} →ₗ[R] ↥(Submodule.map Im.mkQ Ik) :=
        (Ideal.span {(p : R)}).liftQ f fun r hr ↦ by
          rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero]
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hr
          simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero, Im, Ideal.mem_span_singleton]
          refine ⟨c, ?_⟩
          rw [← hc, hmk, Nat.cast_mul]
          ring
      have hsurj : Function.Surjective g := by
        rintro ⟨_, ⟨z, hz, rfl⟩⟩
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hz
        refine ⟨Submodule.Quotient.mk r, Subtype.ext ?_⟩
        simp only [g, Submodule.liftQ_apply, f, LinearMap.coe_mk, AddHom.coe_mk,
          Submodule.mkQ_apply]
        rw [← hr, mul_comm]
      have hfin_ker : Finite ↥(Submodule.map Im.mkQ Ik) := Finite.of_surjective g hsurj
      have hcard := Submodule.card_quotient_mul_card_quotient Ik Im hle
      have hpos1 : 0 < Nat.card ↥(Submodule.map Im.mkQ Ik) := Nat.card_pos
      have hpos2 : 0 < Nat.card (R ⧸ Ik) := Nat.card_pos
      exact Nat.finite_of_card_ne_zero
        (show Nat.card (R ⧸ Im) ≠ 0 from hcard ▸ Nat.mul_ne_zero hpos1.ne' hpos2.ne')

private lemma exists_ne_zero_int_mem_span {K : Type*} [Field K] [NumberField K]
    {R : Subring K} {α : R} (hα0 : α ≠ 0) :
    ∃ n : ℤ, n ≠ 0 ∧ (n : R) ∈ Ideal.span {α} := by
  have halg : IsAlgebraic ℤ (α : K) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic (α : K))
  obtain ⟨p, hp0, hp⟩ := halg
  have hαK0 : (α : K) ≠ 0 := fun h ↦ hα0 (Subtype.ext h)
  suffices h : ∀ (q : Polynomial ℤ), q ≠ 0 → Polynomial.aeval (α : K) q = 0 →
      ∃ n : ℤ, n ≠ 0 ∧ (n : R) ∈ Ideal.span {α} from h p hp0 hp
  intro q hq0 hq
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | ind deg ih =>
    by_cases hq0_coeff : q.coeff 0 = 0
    · have hXdvd : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr hq0_coeff
      obtain ⟨q', hq'⟩ := hXdvd
      have hq'0 : q' ≠ 0 := fun h ↦ hq0 (by rw [hq', h, mul_zero])
      have hdeg_lt : q'.natDegree < deg := by
        rw [← hn, hq', Polynomial.natDegree_X_mul hq'0]
        omega
      have hq'eval : Polynomial.aeval (α : K) q' = 0 := by
        have := hq
        rw [hq', map_mul, Polynomial.aeval_X] at this
        exact (mul_eq_zero.mp this).resolve_left hαK0
      exact ih q'.natDegree hdeg_lt q' hq'0 hq'eval rfl
    · have hdecomp : q = Polynomial.C (q.coeff 0) + Polynomial.X * q.divX :=
        (Polynomial.X_mul_divX_add q).symm.trans (add_comm _ _)
      have heval : ((q.coeff 0 : ℤ) : K) + (α : K) * Polynomial.aeval (α : K) q.divX = 0 := by
        have := hq
        conv_lhs at this => rw [hdecomp]
        simpa [map_add, map_mul] using this
      refine ⟨-q.coeff 0, neg_ne_zero.mpr hq0_coeff, Ideal.mem_span_singleton.mpr ?_⟩
      refine ⟨Polynomial.aeval α q.divX, Subtype.ext ?_⟩
      push_cast
      have hcoe_eval : Polynomial.aeval (α : K) q.divX = ((Polynomial.aeval α q.divX : R) : K) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def]
        change Polynomial.eval₂ (algebraMap ℤ K) (R.subtype α) q.divX =
          R.subtype (Polynomial.eval₂ (algebraMap ℤ R) α q.divX)
        rw [Polynomial.hom_eval₂]
        congr 1
      rw [← hcoe_eval]
      linear_combination -heval

/-- For a subring `R` of a number field `K`, an ideal `I`, and a nonzero element `α : R`,
the quotient `I ⧸ (I ∩ R·α)` (modeled as `↥I ⧸ Submodule.comap I.subtype (Ideal.span {α})`)
is finite (generalizing `Part1-FTO.tex`, lines 243–248, without requiring `α ∈ I` or
integrality of `α`). -/
theorem finite_quotient_ideal_span_of_ne_zero {K : Type*} [Field K] [NumberField K]
    {R : Subring K} {I : Ideal R} {α : R} (hα0 : α ≠ 0) :
    Finite (↥I ⧸ Submodule.comap I.subtype (Ideal.span {α})) := by
  obtain ⟨n, hn0, hn_mem⟩ := exists_ne_zero_int_mem_span hα0
  have hfin_n : Finite (R ⧸ Ideal.span {(n : R)}) :=
    finite_quotient_span_int_of_ne_zero R hn0
  have hle : Ideal.span {(n : R)} ≤ Ideal.span {α} :=
    (Ideal.span_singleton_le_iff_mem _).mpr hn_mem
  have hfin_α : Finite (R ⧸ Ideal.span {α}) :=
    Finite.of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
  let φ : ↥I ⧸ Submodule.comap I.subtype (Ideal.span {α}) →ₗ[R] R ⧸ Ideal.span {α} :=
    Submodule.mapQ (Submodule.comap I.subtype (Ideal.span {α})) (Ideal.span {α}) I.subtype le_rfl
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot]
    refine eq_bot_iff.mpr fun q hq ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    exact (Submodule.Quotient.mk_eq_zero _).mpr hq
  exact Finite.of_injective φ hinj

/-- Every quotient of a subring `R` of a number field `K` by a nonzero ideal `I` is finite. -/
theorem finite_quotient_of_ne_bot {K : Type*} [Field K] [NumberField K] {R : Subring K}
    {I : Ideal R} (hI : I ≠ ⊥) : Finite (R ⧸ I) := by
  obtain ⟨x, hxI, hx0⟩ := I.ne_bot_iff.mp hI
  obtain ⟨n, hn0, hn_mem⟩ := exists_ne_zero_int_mem_span hx0
  have hfin_n : Finite (R ⧸ Ideal.span {(n : R)}) :=
    finite_quotient_span_int_of_ne_zero R hn0
  have hle : Ideal.span {(n : R)} ≤ I :=
    ((Ideal.span_singleton_le_iff_mem _).mpr hn_mem).trans
      ((Ideal.span_singleton_le_iff_mem _).mpr hxI)
  exact Finite.of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)

/-- Every subring `R` of a number field `K` has finite quotients. -/
theorem hasFiniteQuotients_of_numberField {K : Type*} [Field K] [NumberField K] (R : Subring K) :
    Ring.HasFiniteQuotients R :=
  ⟨fun hI ↦ finite_quotient_of_ne_bot hI⟩

/-- Every subring `R` of a number field `K` is Noetherian. -/
theorem isNoetherianRing_of_subring_numberField {K : Type*} [Field K] [NumberField K]
    (R : Subring K) : IsNoetherianRing R :=
  have := hasFiniteQuotients_of_numberField R
  inferInstance

/-- Every subring `R` of a number field `K` has Krull dimension at most one. -/
theorem dimensionLEOne_of_subring_numberField {K : Type*} [Field K] [NumberField K]
    (R : Subring K) : Ring.DimensionLEOne R :=
  have := hasFiniteQuotients_of_numberField R
  inferInstance

/-- The integral closure of a subring `R` of a number field `K` in its fraction field is a
Dedekind domain. -/
theorem isDedekindDomain_integralClosure_of_subring_numberField {K : Type*} [Field K]
    [NumberField K] (R : Subring K) :
    IsDedekindDomain (integralClosure R (FractionRing R)) :=
  have := isNoetherianRing_of_subring_numberField R
  have := dimensionLEOne_of_subring_numberField R
  TauCeti.integralClosure.isDedekindDomain_fractionRing

/-- When a subring `R` of a number field `K` has fraction field `K`, its integral closure in `K`
is a Dedekind domain. -/
theorem isDedekindDomain_integralClosure_of_isFractionRing {K : Type*} [Field K] [NumberField K]
    (R : Subring K) [IsFractionRing R K] :
    IsDedekindDomain (integralClosure R K) :=
  have := isNoetherianRing_of_subring_numberField R
  have := dimensionLEOne_of_subring_numberField R
  TauCeti.integralClosure.isDedekindDomain R K K


end FiniteQuotientsAndDedekind

section LocalizationOfIntegralClosure


/-- Localization commutes with integral closure for submonoids avoiding `0`, expressed as an
`IsLocalization` instance on `integralClosure (Localization.subalgebra.ofField K J hJ) K`. -/
theorem isLocalization_integralClosure_ofField {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (J : Submonoid R) (hJ : J ≤ nonZeroDivisors R) :
    let RJ := Localization.subalgebra.ofField K J hJ
    let Rbar := integralClosure R K
    let _ := TauCeti.integralClosureMapAlgebra R K RJ K
    IsLocalization (Algebra.algebraMapSubmonoid Rbar J) (integralClosure RJ K) := by
  intro RJ Rbar
  let _ := TauCeti.integralClosureMapAlgebra R K RJ K
  have := TauCeti.isScalarTower_integralClosureMapAlgebra_right R K RJ K
  have := TauCeti.isScalarTower_integralClosureMapAlgebra_left R K RJ K
  have hJK : IsLocalization (Algebra.algebraMapSubmonoid K J) K := by
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · rintro ⟨_, j, hj, rfl⟩
      exact IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := R) (hJ hj))
    · intro x
      exact ⟨⟨x, 1, one_mem _⟩, by simp⟩
    · intro _ _ hab
      exact ⟨1, by simpa using hab⟩
  exact IsLocalization.integralClosure J (Rf := RJ) (Sf := K)

/-- Inside the fraction field `K` of an integral domain `R`, localizing the integral closure
`integralClosure R K` at a submonoid `J ≤ R⁰` equals the integral closure of the localization
`J⁻¹ R`. -/
theorem localization_integralClosure_eq {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (J : Submonoid R) (hJ : J ≤ nonZeroDivisors R) :
    let RJ := Localization.subalgebra.ofField K J hJ
    let Rbar := integralClosure R K
    let Jbar := Algebra.algebraMapSubmonoid Rbar J
    have hJbar : Jbar ≤ nonZeroDivisors Rbar := by
      rintro _ ⟨j, hj, rfl⟩
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      have h0' := congrArg (algebraMap Rbar K) h0
      rw [← IsScalarTower.algebraMap_apply R Rbar K j, map_zero,
        ← (algebraMap R K).map_zero] at h0'
      exact nonZeroDivisors.ne_zero (hJ hj) (IsFractionRing.injective R K h0')
    (Localization.subalgebra.ofField K Jbar hJbar).toSubring =
      (integralClosure RJ K).toSubring := by
  intro RJ Rbar Jbar hJbar
  let _ := TauCeti.integralClosureMapAlgebra R K RJ K
  have hloc := isLocalization_integralClosure_ofField (K := K) J hJ
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨a, s, hs, rfl⟩
    obtain ⟨j, hj, rfl⟩ := hs
    have ha : (a : K) ∈ integralClosure RJ K := IsIntegral.tower_top (R := R) a.2
    have hs_inv : (algebraMap R K j)⁻¹ ∈ RJ := ⟨1, j, hj, by simp⟩
    have hs_int : (algebraMap R K j)⁻¹ ∈ integralClosure RJ K :=
      Subalgebra.algebraMap_mem (integralClosure RJ K) ⟨_, hs_inv⟩
    exact mul_mem ha hs_int
  · intro hx
    let _ := hloc
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj Jbar (⟨x, hx⟩ : integralClosure RJ K)
    refine ⟨a, s, s.2, ?_⟩
    have hs_K : (s : K) ≠ 0 := by
      intro h0
      have h0' : (s : Rbar) = 0 := Subtype.ext h0
      exact nonZeroDivisors.ne_zero (hJbar s.2) h0'
    have hs' := congrArg (algebraMap (integralClosure RJ K) K) hs
    rw [map_mul] at hs'
    have hs_eq : x * (s : K) = (a : K) := hs'
    calc x = x * (s : K) * (s : K)⁻¹ := (mul_inv_cancel_right₀ hs_K x).symm
      _ = (a : K) * (s : K)⁻¹ := by rw [hs_eq]


end LocalizationOfIntegralClosure

end Papers.arxiv_2606_10521
