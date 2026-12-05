module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Patrick Cégielski and Irène Guessarian,
"Preorder Preservation versus Congruence Preservation", arXiv:2608.22424 (v1),
https://arxiv.org/abs/2608.22424. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Papers.arxiv_2608_22424.GeneralLattices
public import Papers.arxiv_2608_22424.Integers
public import Papers.arxiv_2608_22424.ResiduallyFiniteMalcev
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition

import Mathlib.Data.Nat.Find
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $p$-Adic Integers and Profinite Integers

Formalization of Section 6 (`\label{s ZpZhat}`, lines 2508–2743) of Patrick Cégielski and Irène
Guessarian, *Preorder Preservation versus Congruence Preservation*, `arXiv:2608.22424v1`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- Section 6.1 (`\label{ss p-adicBasics}`, lines 2518–2534): `padicInt_proj_compat`,
  `padicInt_ext_iff_forall_toZModPow`, `carryExampleElem`, `carryExampleElem_add_neg`,
  `carryNegSixDigits`, `neg_carryExampleElem_appr_of_five_le`,
  `neg_carryExampleElem_toZModPow_six`, `neg_carryExampleElem_appr_six`,
  `neg_carryExampleElem_three_appr_six`.
- Section 6.2 (`\label{ss residual finite in p-adic}`, lines 2576–2618):
  - Valuation and units remark (lines 2579–2588): `padicInt_isUnit_iff_valuation_eq_zero`,
    `padicInt_isUnit_iff_toZMod_ne_zero`, `padicInt_exists_pow_mul_unit`.
  - Lemma `\label{ZpPrincipal}` (lines 2591–2600): `isPrincipalIdealRing_padicInt`,
    `padicInt_ideal_eq_bot_or_span_pow`.
  - Corollary `\label{congZp}` (lines 2602–2610): `padicModPowCong`,
    `padicModPowCongQuotientEquivZMod`, `natCard_padicModPowCong_quotient`,
    `hasFiniteIndex_padicModPowCong`,
    `addMulLanguage_congruence_padicInt_eq_bot_or_padicModPowCong`,
    `padicInt_bot_eq_iInf_padicModPowCong`, `isCResiduallyFinite_addMulLanguage_padicInt`,
    `isSPResiduallyFinite_addMulLanguage_padicInt`.
  - Proposition `\label{th:CP-IDRsurZp}` (lines 2615–2617):
    `isUnaryCongPreserving_addMulLanguage_padicInt_iff`,
    `isCongPreserving_addMulLanguage_padicInt_iff`.
- Section 6.3 (`\label{ss rec in Zp+}`, lines 2638–2743):
  - Proposition `\label{prop:contZp}` (lines 2642–2683): `padicToZModPowHom`,
    `isRecognizable_addMulLanguage_padicInt_iff`.
  - Proposition `\label{prop:CPlatZp}` (lines 2695–2703): `tfae_addMulLanguage_padicInt`,
    `isUnaryCongPreserving_addMulLanguage_padicInt_iff_forall_preimageLattice`,
    `isUnaryCongPreserving_addMulLanguage_padicInt_iff_isClosedPreimage`.
  - Finite-index ideals of profinite integers (lines 2710–2712): `addMulCongKernelIdeal`,
    `piPadicInt_finiteIndex_ideal_classification`, `zHat_finiteIndex_ideal_classification`,
    `zHat_recognizable_syntacticCong_kernel_classification`.
  - Theorem `\label{th Zhat}` (lines 2714–2742):
    `tfae_nonFiniteIndex_addMulLanguage_of_commRing`,
    `tfae_finiteIndex_addMulLanguage_of_commRing`,
    `thm_zHat_addMulLanguage_nonFiniteIndex_tfae`, `thm_zHat_addMulLanguage_finiteIndex_tfae`,
    `thm_zHat_addGroupLanguage_nonFiniteIndex_tfae`, `thm_zHat_addGroupLanguage_finiteIndex_tfae`,
    `thm_piPadicInt_addMulLanguage_nonFiniteIndex_tfae`,
    `thm_piPadicInt_addMulLanguage_finiteIndex_tfae`,
    `thm_piPadicInt_addGroupLanguage_nonFiniteIndex_tfae`,
    `thm_piPadicInt_addGroupLanguage_finiteIndex_tfae`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2608_22424

open FirstOrder FirstOrder.Language

/-! ### Section 6.1: Projective-limit projections and base-$p$ carry identities -/

section PadicBasics

/-- Compatibility of the projective-limit projections `toZModPow n : ℤ_[p] →+* ZMod (p ^ n)`. -/
theorem padicInt_proj_compat {p m n : ℕ} [Fact p.Prime] (hmn : m ≤ n) :
    (ZMod.castHom (Nat.pow_dvd_pow p hmn) (ZMod (p ^ m))).comp (PadicInt.toZModPow (p := p) n) =
      PadicInt.toZModPow m :=
  PadicInt.zmod_cast_comp_toZModPow m n hmn
/-- Two $p$-adic integers are equal iff all their modular projections `toZModPow n` agree. -/
theorem padicInt_ext_iff_forall_toZModPow {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} :
    x = y ↔ ∀ n : ℕ, PadicInt.toZModPow n x = PadicInt.toZModPow n y :=
  PadicInt.ext_of_toZModPow.symm

/-- The element `1 + p^3 + p^4 : ℤ_[p]` (`100110^ω` in base $p$). -/
noncomputable def carryExampleElem (p : ℕ) [Fact p.Prime] : ℤ_[p] :=
  1 + (p : ℤ_[p]) ^ 3 + (p : ℤ_[p]) ^ 4
theorem carryExampleElem_def (p : ℕ) [Fact p.Prime] :
    carryExampleElem p = 1 + (p : ℤ_[p]) ^ 3 + (p : ℤ_[p]) ^ 4 := by rfl
/-- Additive inverse cancellation `carryExampleElem p + (-carryExampleElem p) = 0`. -/
theorem carryExampleElem_add_neg (p : ℕ) [Fact p.Prime] :
    carryExampleElem p + (-carryExampleElem p) = 0 := add_neg_cancel _

/-- Natural-number value of the six leading base-$p$ digits `(p-1)(p-1)(p-1)(p-2)(p-2)(p-1)`. -/
def carryNegSixDigits (p : ℕ) : ℕ :=
  (p - 1) + (p - 1) * p + (p - 1) * p ^ 2 + (p - 2) * p ^ 3 + (p - 2) * p ^ 4 + (p - 1) * p ^ 5
theorem carryNegSixDigits_def (p : ℕ) :
    carryNegSixDigits p =
      (p - 1) + (p - 1) * p + (p - 1) * p ^ 2 + (p - 2) * p ^ 3 + (p - 2) * p ^ 4 +
        (p - 1) * p ^ 5 := by rfl
private theorem carryNegSixDigits_add_eq_pow (p : ℕ) (hp : 2 ≤ p) :
    carryNegSixDigits p + (1 + p ^ 3 + p ^ 4) = p ^ 6 := by
  rw [carryNegSixDigits_def]; zify [show 1 ≤ p by omega, hp]; ring
private theorem carryExample_lt_pow {p n : ℕ} (hp : 2 ≤ p) (hn : 5 ≤ n) :
    1 + p ^ 3 + p ^ 4 < p ^ n := by
  have h1 : 1 < p ^ 3 := one_lt_pow₀ (by omega) (by decide)
  have h2 : p ^ 3 + p ^ 3 ≤ p ^ 4 := by rw [pow_succ]; nlinarith
  have h3 : p ^ 4 + p ^ 4 ≤ p ^ 5 := by rw [pow_succ]; nlinarith
  exact lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) hn)

/-- For every prime `p` and `n ≥ 5`, `(-carryExampleElem p).appr n = p^n - (1 + p^3 + p^4)`. -/
theorem neg_carryExampleElem_appr_of_five_le (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 5 ≤ n) :
    (-carryExampleElem p).appr n = p ^ n - (1 + p ^ 3 + p ^ 4) := by
  have hlt : 1 + p ^ 3 + p ^ 4 < p ^ n := carryExample_lt_pow (Fact.out : p.Prime).two_le hn
  have hsub_lt : p ^ n - (1 + p ^ 3 + p ^ 4) < p ^ n := Nat.sub_lt (by omega) (by omega)
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  have hmod : PadicInt.toZModPow n (-carryExampleElem p) =
      ((p ^ n - (1 + p ^ 3 + p ^ 4) : ℕ) : ZMod (p ^ n)) := by
    rw [carryExampleElem_def, map_neg, map_add, map_add, map_one, map_pow, map_pow, map_natCast]
    apply neg_eq_iff_add_eq_zero.mpr
    have hcast : ((p ^ n - (1 + p ^ 3 + p ^ 4) : ℕ) : ZMod (p ^ n)) +
        ((1 + p ^ 3 + p ^ 4 : ℕ) : ZMod (p ^ n)) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hlt), ZMod.natCast_self]
    simpa only [add_comm, Nat.cast_add, Nat.cast_one, Nat.cast_pow] using hcast
  rw [← PadicInt.val_toZModPow_eq_appr, hmod, ZMod.val_natCast_of_lt hsub_lt]
/-- Exact 6-digit approximation of `-(1 + p^3 + p^4)` for every prime `p`. -/
theorem neg_carryExampleElem_appr_six (p : ℕ) [Fact p.Prime] :
    (-carryExampleElem p).appr 6 = carryNegSixDigits p := by
  have hsum : carryNegSixDigits p = p ^ 6 - (1 + p ^ 3 + p ^ 4) := by
    have := carryNegSixDigits_add_eq_pow p (Fact.out : p.Prime).two_le; omega
  rw [neg_carryExampleElem_appr_of_five_le p (by decide), hsum]
/-- Modular projection modulo `p^6` of `-(1 + p^3 + p^4)` equals `carryNegSixDigits p`. -/
theorem neg_carryExampleElem_toZModPow_six (p : ℕ) [Fact p.Prime] :
    PadicInt.toZModPow 6 (-carryExampleElem p) = (carryNegSixDigits p : ZMod (p ^ 6)) := by
  rw [PadicInt.toZModPow_eq_natCast_appr, neg_carryExampleElem_appr_six]
/-- Concrete base-`3` carry identity `100110^ω + 222112^ω = 0^ω` (`620 = 729 - 109`). -/
theorem neg_carryExampleElem_three_appr_six :
    (-carryExampleElem 3).appr 6 = 2 + 2 * 3 + 2 * 3 ^ 2 + 1 * 3 ^ 3 + 1 * 3 ^ 4 + 2 * 3 ^ 5 := by
  rw [neg_carryExampleElem_appr_six, carryNegSixDigits_def]

end PadicBasics

/-! ### Section 6.2: Valuation, units, ideals, and c-residual finiteness of `ℤ_[p]` -/

section PadicIdealsAndCongruences

/-- A nonzero $p$-adic integer is a unit iff its valuation is `0` (guarding `valuation 0 = 0`). -/
theorem padicInt_isUnit_iff_valuation_eq_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0) :
    IsUnit x ↔ x.valuation = 0 := by
  refine ⟨PadicInt.valuation_eq_zero_of_isUnit, fun hv ↦ ?_⟩
  rw [PadicInt.isUnit_iff, PadicInt.norm_eq_zpow_neg_valuation hx, hv]; simp
/-- A $p$-adic integer is a unit iff its leading base-$p$ digit `toZMod x` is nonzero. -/
theorem padicInt_isUnit_iff_toZMod_ne_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} :
    IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  rw [PadicInt.isUnit_iff, ne_eq, PadicInt.toZMod_eq_zero_iff_dvd, ← PadicInt.norm_lt_one_iff_dvd]
  exact ⟨fun h hlt ↦ hlt.ne h, fun h ↦ le_antisymm (PadicInt.norm_le_one x) (not_lt.mp h)⟩
/-- Every nonzero $p$-adic integer factors as `p^n * u` with `n : ℕ` and `u : ℤ_[p]ˣ`. -/
theorem padicInt_exists_pow_mul_unit {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : ℤ_[p]ˣ), x = (p : ℤ_[p]) ^ n * u :=
  ⟨x.valuation, PadicInt.unitCoeff hx, by rw [mul_comm]; exact PadicInt.unitCoeff_spec hx⟩
/-- `ℤ_[p]` is a principal ideal ring. -/
theorem isPrincipalIdealRing_padicInt (p : ℕ) [Fact p.Prime] : IsPrincipalIdealRing ℤ_[p] :=
  inferInstance

/-- Every ideal of `ℤ_[p]` is either `⊥` or `Ideal.span {p ^ n}` for a unique `n : ℕ`. -/
theorem padicInt_ideal_eq_bot_or_span_pow {p : ℕ} [Fact p.Prime] (I : Ideal ℤ_[p]) :
    I = ⊥ ∨ ∃! n : ℕ, I = Ideal.span {(p : ℤ_[p]) ^ n} := by
  classical
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    have hne : ∃ n : ℕ, ∃ a ∈ I, a ≠ 0 ∧ a.valuation = n := by
      have : ∃ a ∈ I, a ≠ 0 := by
        by_contra hall; push Not at hall
        exact hI (le_antisymm (fun a ha ↦ by rw [Ideal.mem_bot]; exact hall a ha) bot_le)
      rcases this with ⟨a, haI, ha0⟩; exact ⟨a.valuation, a, haI, ha0, rfl⟩
    let n : ℕ := Nat.find hne
    obtain ⟨a, haI, ha0, haval⟩ := Nat.find_spec hne
    have hmin : ∀ b ∈ I, b ≠ 0 → n ≤ b.valuation := fun b hbI hb0 ↦
      Nat.find_min' hne ⟨b, hbI, hb0, rfl⟩
    have hIeq : I = Ideal.span {(p : ℤ_[p]) ^ n} := by
      refine le_antisymm (fun b hbI ↦ ?_) ?_
      · by_cases hb0 : b = 0
        · subst hb0; exact Submodule.zero_mem _
        · exact (PadicInt.mem_span_pow_iff_le_valuation b hb0 n).mpr (hmin b hbI hb0)
      · dsimp only [n]
        rw [← haval, ← PadicInt.span_singleton_eq_span_pow_valuation ha0,
          Ideal.span_singleton_le_iff_mem]
        exact haI
    refine ⟨n, hIeq, fun m hm ↦ ?_⟩
    have hspan : Ideal.span {(p : ℤ_[p]) ^ m} = Ideal.span {(p : ℤ_[p]) ^ n} := hm.symm.trans hIeq
    have hp0 : (p : ℤ_[p]) ≠ 0 := NeZero.ne _
    have hmn : n ≤ m := by
      have hmem : (p : ℤ_[p]) ^ m ∈ Ideal.span {(p : ℤ_[p]) ^ n} :=
        hspan ▸ Ideal.subset_span (Set.mem_singleton _)
      simpa [PadicInt.valuation_pow, PadicInt.valuation_p] using
        (PadicInt.mem_span_pow_iff_le_valuation ((p : ℤ_[p]) ^ m) (pow_ne_zero m hp0) n).mp hmem
    have hnm : m ≤ n := by
      have hmem : (p : ℤ_[p]) ^ n ∈ Ideal.span {(p : ℤ_[p]) ^ m} :=
        hspan.symm ▸ Ideal.subset_span (Set.mem_singleton _)
      simpa [PadicInt.valuation_pow, PadicInt.valuation_p] using
        (PadicInt.mem_span_pow_iff_le_valuation ((p : ℤ_[p]) ^ n) (pow_ne_zero n hp0) m).mp hmem
    exact le_antisymm hnm hmn

/-- The modular congruence `x ~_n y ↔ p^n ∣ x - y` on `⟨ℤ_[p]; +, ×⟩`. -/
noncomputable def padicModPowCong (p : ℕ) [Fact p.Prime] (n : ℕ) :
    addMulLanguage.Congruence ℤ_[p] := idealDivCong ((p : ℤ_[p]) ^ n)
theorem padicModPowCong_def (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicModPowCong p n = idealDivCong ((p : ℤ_[p]) ^ n) := by rfl
@[simp, grind =] theorem padicModPowCong_rel (p : ℕ) [Fact p.Prime] (n : ℕ) (x y : ℤ_[p]) :
    padicModPowCong p n x y ↔ (p : ℤ_[p]) ^ n ∣ x - y := by
  rw [padicModPowCong_def, idealDivCong_rel]
/-- Congruence modulo `p^n` in `ℤ_[p]` is equality of modular projections `toZModPow n`. -/
theorem padicModPowCong_rel_iff_toZModPow (p : ℕ) [Fact p.Prime] (n : ℕ) (x y : ℤ_[p]) :
    padicModPowCong p n x y ↔ PadicInt.toZModPow n x = PadicInt.toZModPow n y := by
  rw [padicModPowCong_rel, PadicInt.toZModPow_eq_iff_dvd_sub, dvd_sub_comm]

/-- Equivalence between `(padicModPowCong p n).Quotient` and `ZMod (p ^ n)`. -/
noncomputable def padicModPowCongQuotientEquivZMod (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicModPowCong p n).Quotient ≃ ZMod (p ^ n) :=
  (Quotient.congrRight fun x y ↦ by
    change padicModPowCong p n x y ↔
      Submodule.quotientRel (Ideal.span {(p : ℤ_[p]) ^ n}) x y
    rw [padicModPowCong_rel, Submodule.quotientRel_def, Ideal.mem_span_singleton,
      dvd_sub_comm]).trans (PadicInt.quotientSpanPowEquivZMod (p := p) n).toEquiv
@[simp] theorem padicModPowCongQuotientEquivZMod_toQuotient (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : ℤ_[p]) :
    padicModPowCongQuotientEquivZMod p n ((padicModPowCong p n).toQuotient x) =
      PadicInt.toZModPow n x := PadicInt.quotientSpanPowEquivZMod_mk n x
/-- The quotient of `ℤ_[p]` by `padicModPowCong p n` has cardinality `p ^ n`. -/
theorem natCard_padicModPowCong_quotient (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.card (padicModPowCong p n).Quotient = p ^ n := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  rw [Nat.card_congr (padicModPowCongQuotientEquivZMod p n), Nat.card_zmod]
/-- Every congruence `padicModPowCong p n` has finite index. -/
theorem hasFiniteIndex_padicModPowCong (p : ℕ) [Fact p.Prime] (n : ℕ) :
    HasFiniteIndex addMulLanguage (padicModPowCong p n) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  exact hasFiniteIndex_iff.mpr
    (Finite.of_equiv (ZMod (p ^ n)) (padicModPowCongQuotientEquivZMod p n).symm)

/-- Every `addMulLanguage`-congruence on `ℤ_[p]` is `⊥` or `padicModPowCong p n` for a unique
`n : ℕ`. -/
theorem addMulLanguage_congruence_padicInt_eq_bot_or_padicModPowCong {p : ℕ} [Fact p.Prime]
    (c : addMulLanguage.Congruence ℤ_[p]) :
    c = ⊥ ∨ ∃! n : ℕ, c = padicModPowCong p n := by
  obtain ⟨k, hk⟩ := addMulLanguage_congruence_exists_span c
  by_cases hk0 : k = 0
  · left; ext x y
    rw [hk, hk0, Ideal.span_singleton_zero, Ideal.mem_bot, sub_eq_zero, Congruence.bot_rel]
  · right
    have heq : c = padicModPowCong p k.valuation := by
      ext x y
      rw [hk, PadicInt.span_singleton_eq_span_pow_valuation hk0, Ideal.mem_span_singleton,
        padicModPowCong_rel]
    refine ⟨k.valuation, heq, fun m hm ↦ ?_⟩
    have hcard : p ^ m = p ^ k.valuation := by
      rw [← natCard_padicModPowCong_quotient (p := p) m, ← hm, heq,
        natCard_padicModPowCong_quotient]
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard
/-- The equality congruence `⊥` on `ℤ_[p]` is the infimum of all `padicModPowCong p n`. -/
theorem padicInt_bot_eq_iInf_padicModPowCong {p : ℕ} [Fact p.Prime] :
    (⊥ : addMulLanguage.Congruence ℤ_[p]) = ⨅ n : ℕ, padicModPowCong p n := by
  ext x y; rw [Congruence.bot_rel, Congruence.iInf_rel]
  simp only [padicModPowCong_rel_iff_toZModPow]; exact padicInt_ext_iff_forall_toZModPow
/-- The ring `⟨ℤ_[p]; +, ×⟩` is c-residually finite. -/
theorem isCResiduallyFinite_addMulLanguage_padicInt {p : ℕ} [Fact p.Prime] :
    IsCResiduallyFinite addMulLanguage ℤ_[p] := by
  rw [isCResiduallyFinite_iff]; intro c; rw [isCResiduallyFiniteCong_iff]
  rcases addMulLanguage_congruence_padicInt_eq_bot_or_padicModPowCong c with rfl | ⟨n, rfl, _⟩
  · refine ⟨Set.range (padicModPowCong p), ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩; exact hasFiniteIndex_padicModPowCong p n
    · rw [padicInt_bot_eq_iInf_padicModPowCong, sInf_range]
  · exact ⟨{padicModPowCong p n}, fun _ hd ↦ hd ▸ hasFiniteIndex_padicModPowCong p n, by simp⟩
/-- Every `addMulLanguage`-stable preorder on `ℤ_[p]` is sp-residually finite. -/
theorem isSPResiduallyFinite_addMulLanguage_padicInt {p : ℕ} [Fact p.Prime] :
    IsSPResiduallyFinite addMulLanguage ℤ_[p] := by
  rw [isSPResiduallyFinite_iff]; intro r hr; rw [isSPResiduallyFinitePreorder_iff]
  obtain ⟨c, hc⟩ := isStablePreorder_addMulLanguage_iff_exists_congruence.mp hr
  rcases (isCResiduallyFiniteCong_iff addMulLanguage).mp
      ((isCResiduallyFinite_iff addMulLanguage ℤ_[p]).mp
        isCResiduallyFinite_addMulLanguage_padicInt c) with
    ⟨I, hIfin, rfl⟩
  refine ⟨{ q : ℤ_[p] → ℤ_[p] → Prop | ∃ d ∈ I, q = fun x y ↦ d x y }, ?_, fun x y ↦ ?_⟩
  · rintro q ⟨d, hdI, rfl⟩
    refine ⟨isStablePreorder_congruence d, ?_⟩
    have hassoc : assocCong addMulLanguage (isStablePreorder_congruence d) = d := by
      ext u v; rw [assocCong_rel]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, d.symm h⟩⟩
    rw [hasFiniteIndexPreorder_iff, hassoc, ← hasFiniteIndex_iff]; exact hIfin d hdI
  · rw [hc, Congruence.sInf_rel]
    exact ⟨fun h q ⟨d, hdI, hq⟩ ↦ hq ▸ h d hdI, fun h d hdI ↦ h (fun u v ↦ d u v) ⟨d, hdI, rfl⟩⟩

/-- Unary difference-divisibility characterization of congruence preservation on `ℤ_[p]`. -/
theorem isUnaryCongPreserving_addMulLanguage_padicInt_iff {p : ℕ} [Fact p.Prime]
    (f : ℤ_[p] → ℤ_[p]) :
    IsUnaryCongPreserving addMulLanguage f ↔ ∀ x y : ℤ_[p], (x - y) ∣ (f x - f y) :=
  isUnaryCongPreserving_addMulLanguage_of_pir f
/-- Multi-ary difference-divisibility characterization of congruence preservation on `ℤ_[p]`. -/
theorem isCongPreserving_addMulLanguage_padicInt_iff {p k : ℕ} [Fact p.Prime]
    (f : (Fin k → ℤ_[p]) → ℤ_[p]) :
    IsCongPreserving addMulLanguage f ↔
      ∀ (i : Fin k) (v : Fin k → ℤ_[p]) (x y : ℤ_[p]),
        (x - y) ∣ (freeze1 f i v x - freeze1 f i v y) :=
  isCongPreserving_addMulLanguage_of_pir f

end PadicIdealsAndCongruences

/-! ### Section 6.3a: Recognizability and preimage lattices on `⟨ℤ_[p]; +, ×⟩` -/

section PadicRecognizableAndLattices

/-- Modular projection `PadicInt.toZModPow n` bundled as an `addMulLanguage`-homomorphism. -/
noncomputable def padicToZModPowHom (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ℤ_[p] →[addMulLanguage] ZMod (p ^ n) where
  toFun := PadicInt.toZModPow n
  map_fun' f x := by cases f <;> simp [map_add, map_mul]
  map_rel' r := r.elim

@[simp, grind =] theorem padicToZModPowHom_apply (p : ℕ) [Fact p.Prime] (n : ℕ) (x : ℤ_[p]) :
    padicToZModPowHom p n x = PadicInt.toZModPow n x := by rfl

/-- A subset `X ⊆ ℤ_[p]` is `addMulLanguage`-recognizable iff `X = F + p^n ℤ_[p]` for some
`n : ℕ` and `F ⊆ {0, ..., p^n - 1}`. -/
theorem isRecognizable_addMulLanguage_padicInt_iff {p : ℕ} [Fact p.Prime] (X : Set ℤ_[p]) :
    IsRecognizable addMulLanguage X ↔
      ∃ (n : ℕ) (F : Finset ℕ), (∀ a ∈ F, a < p ^ n) ∧
        X = { x : ℤ_[p] | ∃ a ∈ F, ∃ y : ℤ_[p], x = (a : ℤ_[p]) + (p : ℤ_[p]) ^ n * y } := by
  classical
  constructor
  · intro hrec
    obtain ⟨c, hfin, hsat⟩ := isRecognizable_iff_exists_finiteIndex_saturated.mp hrec
    have hc_ne_bot : c ≠ ⊥ := by
      rintro rfl
      have : Finite (⊥ : addMulLanguage.Congruence ℤ_[p]).Quotient := hasFiniteIndex_iff.mp hfin
      have hinj : Function.Injective (⊥ : addMulLanguage.Congruence ℤ_[p]).quotMk :=
        fun _ _ hxy ↦ Congruence.bot_rel.mp (Congruence.quotMk_eq_iff.mp hxy)
      have : Finite ℤ_[p] := Finite.of_injective _ hinj
      have : Infinite ℤ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
      exact not_finite ℤ_[p]
    rcases addMulLanguage_congruence_padicInt_eq_bot_or_padicModPowCong c with hbot | ⟨n, rfl, _⟩
    · exact (hc_ne_bot hbot).elim
    · refine ⟨n, (Finset.range (p ^ n)).filter fun a ↦ (a : ℤ_[p]) ∈ X,
        fun a ha ↦ Finset.mem_range.mp (Finset.mem_filter.mp ha).1, ?_⟩
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨fun hx ↦ ?_, fun ⟨a, ⟨_, haX⟩, y, hy⟩ ↦ ?_⟩
      · have hdvd : (p : ℤ_[p]) ^ n ∣ x - (x.appr n : ℤ_[p]) := PadicInt.dvd_sub_appr x n
        have hrel : padicModPowCong p n x (x.appr n : ℤ_[p]) :=
          (padicModPowCong_rel p n x _).mpr hdvd
        obtain ⟨y, hy⟩ := hdvd
        exact ⟨x.appr n, ⟨PadicInt.appr_lt x n, isRelSaturated_iff.mp hsat hx hrel⟩, y,
          eq_add_of_sub_eq' hy⟩
      · subst hy
        exact isRelSaturated_iff.mp hsat haX ((padicModPowCong_rel p n _ _).mpr ⟨-y, by ring⟩)
  · rintro ⟨n, F, _, rfl⟩
    have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
    refine isRecognizable_of_hom (padicToZModPowHom p n)
      (T := (fun a : ℕ ↦ (a : ZMod (p ^ n))) '' (F : Set ℕ)) ?_
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Finset.mem_coe, padicToZModPowHom_apply,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨a, haF, y, hy⟩ ↦ ⟨a, haF, ?_⟩, fun ⟨a, haF, haeq⟩ ↦ ?_⟩
    · subst hy
      rw [map_add, map_natCast, (PadicInt.toZModPow_eq_zero_iff_dvd n _).mpr (dvd_mul_right _ _),
        add_zero]
    · have hsub : (p : ℤ_[p]) ^ n ∣ x - (a : ℤ_[p]) := by
        rw [← PadicInt.toZModPow_eq_iff_dvd_sub, map_natCast, haeq]
      obtain ⟨y, hy⟩ := hsub; exact ⟨a, haF, y, eq_add_of_sub_eq' hy⟩

/-- Half-collapse of non-finite-index conditions for `addMulLanguage` on any commutative ring. -/
theorem tfae_nonFiniteIndex_addMulLanguage_of_commRing {R : Type u} [CommRing R] (f : R → R) :
    List.TFAE
      [IsUnaryStablePreorderPreserving addMulLanguage f, IsUnaryCongPreserving addMulLanguage f,
       ∀ S : Set R, f ⁻¹' S ∈ preimageCompleteLattice addMulLanguage S,
       ∀ S : Set R, f ⁻¹' S ∈ preimageCompleteBoolAlg addMulLanguage S] := by
  tfae_have 1 ↔ 2 := isUnaryStablePreorderPreserving_addMulLanguage_iff_isUnaryCongPreserving f
  tfae_have 1 ↔ 3 := isUnaryStablePreorderPreserving_iff_forall_preimageCompleteLattice _ f
  tfae_have 2 ↔ 4 := isUnaryCongPreserving_iff_forall_preimageCompleteBoolAlg _ f; tfae_finish

/-- Half-collapse of finite-index conditions for `addMulLanguage` on any commutative ring. -/
theorem tfae_finiteIndex_addMulLanguage_of_commRing {R : Type u} [CommRing R] (f : R → R) :
    List.TFAE
      [∀ ⦃r : R → R → Prop⦄ (hr : IsStablePreorder addMulLanguage r),
         HasFiniteIndexPreorder addMulLanguage hr → ∀ ⦃x y : R⦄, r x y → r (f x) (f y),
       ∀ (c : addMulLanguage.Congruence R), HasFiniteIndex addMulLanguage c →
         ∀ ⦃x y : R⦄, c x y → c (f x) (f y),
       ∀ S : Set R, IsRecognizable addMulLanguage S → f ⁻¹' S ∈ preimageLattice addMulLanguage S,
       ∀ S : Set R, IsRecognizable addMulLanguage S →
         f ⁻¹' S ∈ preimageBoolAlg addMulLanguage S] := by
  tfae_have 1 → 2 := preserves_finiteIndex_congruence_of_preserves_finiteIndex_stablePreorder
  tfae_have 2 → 1 := fun hcp r hr hfin x y hxy ↦ by
    have hsymm : ∀ u v : R, assocCong addMulLanguage hr u v ↔ r u v := fun u v ↦ by
      rw [assocCong_rel]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hr.equivalence_addMulLanguage.symm h⟩⟩
    exact (hsymm _ _).mp (hcp (assocCong addMulLanguage hr)
      (hasFiniteIndex_iff.mpr (hasFiniteIndexPreorder_iff.mp hfin)) ((hsymm _ _).mpr hxy))
  tfae_have 1 ↔ 3 := preserves_finiteIndex_stablePreorder_iff_forall_preimageLattice _ f
  tfae_have 2 ↔ 4 := preserves_finiteIndex_congruence_iff_forall_preimageBoolAlg _ f; tfae_finish

/-- Full 8-way equivalence theorem on `⟨ℤ_[p]; +, ×⟩`. -/
theorem tfae_addMulLanguage_padicInt {p : ℕ} [Fact p.Prime] (f : ℤ_[p] → ℤ_[p]) :
    List.TFAE
      [IsUnaryStablePreorderPreserving addMulLanguage f,
       ∀ ⦃r : ℤ_[p] → ℤ_[p] → Prop⦄ (hr : IsStablePreorder addMulLanguage r),
         HasFiniteIndexPreorder addMulLanguage hr → ∀ ⦃x y : ℤ_[p]⦄, r x y → r (f x) (f y),
       IsUnaryCongPreserving addMulLanguage f,
       ∀ (c : addMulLanguage.Congruence ℤ_[p]), HasFiniteIndex addMulLanguage c →
         ∀ ⦃x y : ℤ_[p]⦄, c x y → c (f x) (f y),
       ∀ S : Set ℤ_[p], IsRecognizable addMulLanguage S →
         f ⁻¹' S ∈ preimageLattice addMulLanguage S,
       ∀ S : Set ℤ_[p], IsRecognizable addMulLanguage S →
         f ⁻¹' S ∈ preimageBoolAlg addMulLanguage S,
       ∀ S : Set ℤ_[p], f ⁻¹' S ∈ preimageCompleteLattice addMulLanguage S,
       ∀ S : Set ℤ_[p], f ⁻¹' S ∈ preimageCompleteBoolAlg addMulLanguage S] := by
  have h1 := tfae_nonFiniteIndex_addMulLanguage_of_commRing f
  have h2 := tfae_finiteIndex_addMulLanguage_of_commRing f
  tfae_have 1 ↔ 3 := h1.out 1 2; tfae_have 1 ↔ 7 := h1.out 1 3; tfae_have 1 ↔ 8 := h1.out 1 4
  tfae_have 2 ↔ 4 := h2.out 1 2; tfae_have 2 ↔ 5 := h2.out 1 3; tfae_have 2 ↔ 6 := h2.out 1 4
  tfae_have 3 ↔ 4 := isCResiduallyFinite_addMulLanguage_padicInt.isUnaryCongPreserving_iff f
  tfae_finish

/-- Preimage-lattice membership characterization of congruence preservation on `⟨ℤ_[p]; +, ×⟩`. -/
theorem isUnaryCongPreserving_addMulLanguage_padicInt_iff_forall_preimageLattice {p : ℕ}
    [Fact p.Prime] (f : ℤ_[p] → ℤ_[p]) :
    IsUnaryCongPreserving addMulLanguage f ↔
      ∀ L : Set ℤ_[p], IsRecognizable addMulLanguage L →
        f ⁻¹' L ∈ preimageLattice addMulLanguage L :=
  (tfae_addMulLanguage_padicInt f).out 3 5

/-- Preimage-lattice closure characterization of congruence preservation on `⟨ℤ_[p]; +, ×⟩`. -/
theorem isUnaryCongPreserving_addMulLanguage_padicInt_iff_isClosedPreimage {p : ℕ} [Fact p.Prime]
    (f : ℤ_[p] → ℤ_[p]) :
    IsUnaryCongPreserving addMulLanguage f ↔
      ∀ L : Set ℤ_[p], IsRecognizable addMulLanguage L →
        IsClosedPreimage f (preimageLattice addMulLanguage L : Set (Set ℤ_[p])) := by
  rw [isUnaryCongPreserving_addMulLanguage_padicInt_iff_forall_preimageLattice]
  exact ⟨fun h L hL ↦ isClosedPreimage_iff.mpr fun X hX ↦
      preimageLattice_le hX (fun _ hγ ↦ isClosedPreimage_preimageLattice addMulLanguage L hγ)
        (h X (hL.of_mem_preimageLattice hX)),
    fun h L hL ↦ isClosedPreimage_iff.mp (h L hL) (self_mem_preimageLattice addMulLanguage L)⟩

end PadicRecognizableAndLattices

/-! ### Section 6.3b: Profinite integers `ℤ̂`, finite-index ideals, and `\label{th Zhat}` -/

section ProfiniteIntegers

/-- The kernel ideal `{ x | c x 0 }` of an `addMulLanguage`-congruence on a commutative ring. -/
def addMulCongKernelIdeal {R : Type u} [CommRing R] (c : addMulLanguage.Congruence R) :
    Ideal R where
  carrier := { x : R | c x 0 }
  add_mem' {x y} hx hy := by
    simpa using c.fun_equiv AddMulFunc.add (x := ![x, y]) (y := ![0, 0])
      (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
  zero_mem' := c.refl 0
  smul_mem' r {x} hx := by
    simpa using c.fun_equiv AddMulFunc.mul (x := ![r, x]) (y := ![r, 0])
      (Fin.forall_fin_two.mpr ⟨c.refl r, hx⟩)

theorem addMulCongKernelIdeal_def {R : Type u} [CommRing R] (c : addMulLanguage.Congruence R) :
    (addMulCongKernelIdeal c : Set R) = { x : R | c x 0 } := by rfl

@[simp, grind =] theorem mem_addMulCongKernelIdeal {R : Type u} [CommRing R]
    (c : addMulLanguage.Congruence R) (x : R) : x ∈ addMulCongKernelIdeal c ↔ c x 0 := by rfl

/-- An `addMulLanguage`-congruence on a commutative ring is determined by its kernel ideal. -/
theorem addMulCong_rel_iff_sub_mem_kernelIdeal {R : Type u} [CommRing R]
    (c : addMulLanguage.Congruence R) (x y : R) : c x y ↔ x - y ∈ addMulCongKernelIdeal c := by
  rw [mem_addMulCongKernelIdeal]
  exact ⟨fun h ↦ by
      simpa [← sub_eq_add_neg] using c.fun_equiv AddMulFunc.add (x := ![x, -y]) (y := ![y, -y])
        (Fin.forall_fin_two.mpr ⟨h, c.refl (-y)⟩),
    fun h ↦ by
      simpa using c.fun_equiv AddMulFunc.add (x := ![x - y, y]) (y := ![0, y])
        (Fin.forall_fin_two.mpr ⟨h, c.refl y⟩)⟩

/-- Equivalence between `c.Quotient` and `R ⧸ addMulCongKernelIdeal c`. -/
def addMulCongQuotientEquivIdealQuotient {R : Type u} [CommRing R]
    (c : addMulLanguage.Congruence R) : c.Quotient ≃ (R ⧸ addMulCongKernelIdeal c) :=
  Quotient.congrRight fun x y ↦ by
    change c x y ↔ Submodule.quotientRel (addMulCongKernelIdeal c) x y
    rw [Submodule.quotientRel_def, addMulCong_rel_iff_sub_mem_kernelIdeal]

/-- Finite index of `c` is equivalent to finiteness of `R ⧸ addMulCongKernelIdeal c`. -/
theorem hasFiniteIndex_iff_finite_quotient_kernelIdeal {R : Type u} [CommRing R]
    (c : addMulLanguage.Congruence R) :
    HasFiniteIndex addMulLanguage c ↔ Finite (R ⧸ addMulCongKernelIdeal c) :=
  ⟨fun h ↦ have : Finite c.Quotient := hasFiniteIndex_iff.mp h
     Finite.of_equiv c.Quotient (addMulCongQuotientEquivIdealQuotient c),
   fun _ ↦ hasFiniteIndex_iff.mpr (Finite.of_equiv (R ⧸ addMulCongKernelIdeal c)
     (addMulCongQuotientEquivIdealQuotient c).symm)⟩

private def piPadicSliceIdeal (I : Ideal (∀ ℓ : Nat.Primes, ℤ_[ℓ])) (ℓ : Nat.Primes) :
    Ideal ℤ_[ℓ] where
  carrier := { a : ℤ_[ℓ] | Pi.single ℓ a ∈ I }
  add_mem' {a b} ha hb := by
    change Pi.single ℓ (a + b) ∈ I; rw [Pi.single_add]; exact I.add_mem ha hb
  zero_mem' := by change Pi.single ℓ (0 : ℤ_[ℓ]) ∈ I; rw [Pi.single_zero]; exact I.zero_mem
  smul_mem' c {a} ha := by
    change Pi.single ℓ (c * a) ∈ I
    have hmul : Pi.single ℓ (c * a) =
        (Pi.single ℓ c : ∀ ℓ' : Nat.Primes, ℤ_[ℓ']) * Pi.single ℓ a := by
      ext ℓ'; by_cases h : ℓ' = ℓ; · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    rw [hmul]; exact I.mul_mem_left _ ha

private theorem mem_piPadicSliceIdeal_of_mem {I : Ideal (∀ ℓ : Nat.Primes, ℤ_[ℓ])}
    {x : ∀ ℓ : Nat.Primes, ℤ_[ℓ]} (hx : x ∈ I) (ℓ : Nat.Primes) :
    x ℓ ∈ piPadicSliceIdeal I ℓ := by
  change Pi.single ℓ (x ℓ) ∈ I
  have hmul : Pi.single ℓ (x ℓ) = (Pi.single ℓ (1 : ℤ_[ℓ]) : ∀ ℓ' : Nat.Primes, ℤ_[ℓ']) * x := by
    ext ℓ'; by_cases h : ℓ' = ℓ; · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  rw [hmul]; exact I.mul_mem_left _ hx

private theorem exists_pos_natCast_mem_of_finite_quotient {R : Type u} [CommRing R]
    (I : Ideal R) [Finite (R ⧸ I)] : ∃ N : ℕ, 0 < N ∧ (N : R) ∈ I := by
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ Ideal.Quotient.mk I (n : R))
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
    have hsub : ((b : R) - (a : R)) ∈ I := Ideal.Quotient.eq.mp heq.symm
    rwa [← Nat.cast_sub (le_of_lt hlt)] at hsub
  · refine ⟨a - b, Nat.sub_pos_of_lt hgt, ?_⟩
    have hsub : ((a : R) - (b : R)) ∈ I := Ideal.Quotient.eq.mp heq
    rwa [← Nat.cast_sub (le_of_lt hgt)] at hsub

private theorem padicInt_isUnit_natCast_of_not_dvd {p N : ℕ} [Fact p.Prime] (h : ¬ p ∣ N) :
    IsUnit (N : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr h

/-- Every finite-index ideal of `∀ ℓ : Nat.Primes, ℤ_[ℓ]` equals `∏ ℓ^{n ℓ} ℤ_[ℓ]` with `n ℓ = 0`
for all but finitely many `ℓ`, and in particular is principal. -/
theorem piPadicInt_finiteIndex_ideal_classification (I : Ideal (∀ ℓ : Nat.Primes, ℤ_[ℓ]))
    [Finite ((∀ ℓ : Nat.Primes, ℤ_[ℓ]) ⧸ I)] :
    ∃ n : Nat.Primes → ℕ, { ℓ : Nat.Primes | 0 < n ℓ }.Finite ∧
      I = Ideal.span {(fun ℓ : Nat.Primes ↦ (ℓ : ℤ_[ℓ]) ^ (n ℓ))} ∧
      ∀ x : ∀ ℓ : Nat.Primes, ℤ_[ℓ], x ∈ I ↔ ∀ ℓ : Nat.Primes, (ℓ : ℤ_[ℓ]) ^ (n ℓ) ∣ x ℓ := by
  classical
  obtain ⟨N, hNpos, hNI⟩ := exists_pos_natCast_mem_of_finite_quotient I
  have hslice_ne : ∀ ℓ : Nat.Primes, piPadicSliceIdeal I ℓ ≠ ⊥ := fun ℓ hbot ↦ by
    have hmem : (N : ℤ_[ℓ]) ∈ piPadicSliceIdeal I ℓ := by
      simpa using mem_piPadicSliceIdeal_of_mem hNI ℓ
    rw [hbot, Ideal.mem_bot] at hmem; exact hNpos.ne' (Nat.cast_eq_zero.mp hmem)
  have hex : ∀ ℓ : Nat.Primes, ∃ k : ℕ, piPadicSliceIdeal I ℓ = Ideal.span {(ℓ : ℤ_[ℓ]) ^ k} :=
    fun ℓ ↦ (padicInt_ideal_eq_bot_or_span_pow (piPadicSliceIdeal I ℓ)).resolve_left
      (hslice_ne ℓ) |>.imp fun _ h ↦ h.1
  let n : Nat.Primes → ℕ := fun ℓ ↦ (hex ℓ).choose
  have hn_spec : ∀ ℓ : Nat.Primes, piPadicSliceIdeal I ℓ = Ideal.span {(ℓ : ℤ_[ℓ]) ^ (n ℓ)} :=
    fun ℓ ↦ (hex ℓ).choose_spec
  have hn_zero_of_not_dvd : ∀ ℓ : Nat.Primes, ¬ (ℓ : ℕ) ∣ N → n ℓ = 0 := by
    intro ℓ hndvd
    have hmem : (N : ℤ_[ℓ]) ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ (n ℓ)} := by
      rw [← hn_spec ℓ]; simpa using mem_piPadicSliceIdeal_of_mem hNI ℓ
    have htop : Ideal.span {(ℓ : ℤ_[ℓ]) ^ (n ℓ)} = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ hmem (padicInt_isUnit_natCast_of_not_dvd hndvd)
    have htop0 : Ideal.span {(ℓ : ℤ_[ℓ]) ^ (0 : ℕ)} = ⊤ := by simp
    obtain ⟨m, _, hmu⟩ := (padicInt_ideal_eq_bot_or_span_pow (p := ℓ) ⊤).resolve_left top_ne_bot
    exact (hmu (n ℓ) htop.symm).trans (hmu 0 htop0.symm).symm
  have hdiv_fin : { ℓ : Nat.Primes | (ℓ : ℕ) ∣ N }.Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    refine (Finset.finite_toSet (Finset.range (N + 1))).subset ?_
    rintro _ ⟨ℓ, hℓ, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hNpos hℓ)))
  have hsupp_fin : { ℓ : Nat.Primes | 0 < n ℓ }.Finite :=
    hdiv_fin.subset fun ℓ hℓ ↦ by by_contra hndvd; exact hℓ.ne' (hn_zero_of_not_dvd ℓ hndvd)
  have hmem_iff : ∀ x : ∀ ℓ : Nat.Primes, ℤ_[ℓ],
      x ∈ I ↔ ∀ ℓ : Nat.Primes, (ℓ : ℤ_[ℓ]) ^ (n ℓ) ∣ x ℓ := by
    intro x
    refine ⟨fun hx ℓ ↦ Ideal.mem_span_singleton.mp
        (hn_spec ℓ ▸ mem_piPadicSliceIdeal_of_mem hx ℓ),
      fun hdvd ↦ ?_⟩
    let S : Finset Nat.Primes := hdiv_fin.toFinset
    let xS : ∀ ℓ : Nat.Primes, ℤ_[ℓ] := ∑ ℓ ∈ S, Pi.single ℓ (x ℓ)
    let xR : ∀ ℓ : Nat.Primes, ℤ_[ℓ] := fun ℓ ↦ if ℓ ∈ S then 0 else x ℓ
    have hx_eq : x = xS + xR := by
      ext ℓ; simp only [xS, xR, Pi.add_apply, Finset.sum_apply]
      by_cases hℓ : ℓ ∈ S
      · rw [Finset.sum_eq_single_of_mem ℓ hℓ (fun ℓ' _ hne ↦ Pi.single_eq_of_ne' hne _)]
        simp [hℓ]
      · rw [Finset.sum_eq_zero (fun ℓ' hℓ' ↦ Pi.single_eq_of_ne' (ne_of_mem_of_not_mem hℓ' hℓ) _)]
        simp [hℓ]
    have hxS_mem : xS ∈ I := Submodule.sum_mem I fun ℓ _ ↦ by
      change x ℓ ∈ piPadicSliceIdeal I ℓ; rw [hn_spec ℓ, Ideal.mem_span_singleton]; exact hdvd ℓ
    let y : ∀ ℓ : Nat.Primes, ℤ_[ℓ] := fun ℓ ↦
      if h : ℓ ∈ S then 0
      else x ℓ * ((padicInt_isUnit_natCast_of_not_dvd (p := ℓ)
        (by simpa [S, hdiv_fin.mem_toFinset] using h)).unit⁻¹).1
    have hxR_eq : (N : ∀ ℓ : Nat.Primes, ℤ_[ℓ]) * y = xR := by
      ext ℓ; simp only [Pi.mul_apply, Pi.natCast_apply, y, xR]
      split_ifs with h
      · simp
      · rw [mul_left_comm, IsUnit.mul_val_inv, mul_one]
    exact hx_eq ▸ I.add_mem hxS_mem (hxR_eq ▸ I.mul_mem_right y hNI)
  refine ⟨n, hsupp_fin, ?_, hmem_iff⟩
  ext x; rw [hmem_iff, Ideal.mem_span_singleton]
  exact ⟨fun h ↦ ⟨fun ℓ ↦ (h ℓ).choose, funext fun ℓ ↦ (h ℓ).choose_spec⟩,
    fun ⟨y, hy⟩ ↦ fun ℓ ↦ ⟨y ℓ, congr_fun hy ℓ⟩⟩

/-- Finite-index ideal classification on the profinite integers `Additive TauCeti.zHat.{u}`. -/
theorem zHat_finiteIndex_ideal_classification (I : Ideal (Additive TauCeti.zHat.{u}))
    [Finite (Additive TauCeti.zHat.{u} ⧸ I)] :
    ∃ n : Nat.Primes → ℕ, { ℓ : Nat.Primes | 0 < n ℓ }.Finite ∧
      I = Ideal.span {(TauCeti.zHat.ringEquivPiPadicInt.{u}.symm
        (fun ℓ : Nat.Primes ↦ (ℓ : ℤ_[ℓ]) ^ (n ℓ)))} ∧
      ∀ x : Additive TauCeti.zHat.{u}, x ∈ I ↔
        ∀ ℓ : Nat.Primes, (ℓ : ℤ_[ℓ]) ^ (n ℓ) ∣ TauCeti.zHat.component ℓ x := by
  let e := TauCeti.zHat.ringEquivPiPadicInt.{u}
  let J : Ideal (∀ ℓ : Nat.Primes, ℤ_[ℓ]) := I.map e.toRingHom
  have hIeq : I = J.comap e.toRingHom := by
    ext x; rw [Ideal.mem_comap]
    refine ⟨fun hx ↦ Ideal.mem_map_of_mem e.toRingHom hx, fun hx ↦ ?_⟩
    obtain ⟨y, hyI, hyx⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hx
    exact e.injective hyx ▸ hyI
  have : Finite ((∀ ℓ : Nat.Primes, ℤ_[ℓ]) ⧸ J) :=
    Finite.of_equiv _ (Ideal.quotientEquiv I J e (by simp [J])).toEquiv
  obtain ⟨n, hfin, hJspan, hJmem⟩ := piPadicInt_finiteIndex_ideal_classification J
  refine ⟨n, hfin, ?_, fun x ↦ ?_⟩
  · ext x; rw [hIeq, Ideal.mem_comap, hJspan, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    let g : ∀ ℓ : Nat.Primes, ℤ_[ℓ] := fun ℓ ↦ (ℓ : ℤ_[ℓ]) ^ (n ℓ)
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, e.injective ?_⟩, fun ⟨y, hy⟩ ↦ ⟨e y, ?_⟩⟩
    · calc e x = g * y := hy
        _ = e (e.symm g) * e (e.symm y) := by rw [e.apply_symm_apply, e.apply_symm_apply]
        _ = e (e.symm g * e.symm y) := (map_mul e _ _).symm
    · calc e x = e (e.symm g * y) := by rw [hy]
        _ = e (e.symm g) * e y := map_mul e _ _
        _ = g * e y := by rw [e.apply_symm_apply]
  · rw [hIeq, Ideal.mem_comap, hJmem]; simp [e, TauCeti.zHat.ringEquivPiPadicInt_apply]

/-- Syntactic congruence kernel classification for recognizable subsets of `ℤ̂`. -/
theorem zHat_recognizable_syntacticCong_kernel_classification
    {L : Set (Additive TauCeti.zHat.{u})} (hL : IsRecognizable addMulLanguage L) :
    ∃ n : Nat.Primes → ℕ, { ℓ : Nat.Primes | 0 < n ℓ }.Finite ∧
      addMulCongKernelIdeal (syntacticCong addMulLanguage L) =
        Ideal.span {(TauCeti.zHat.ringEquivPiPadicInt.{u}.symm
          (fun ℓ : Nat.Primes ↦ (ℓ : ℤ_[ℓ]) ^ (n ℓ)))} ∧
      ∀ x y : Additive TauCeti.zHat.{u},
        syntacticCong addMulLanguage L x y ↔
          ∀ ℓ : Nat.Primes, (ℓ : ℤ_[ℓ]) ^ (n ℓ) ∣ TauCeti.zHat.component ℓ (x - y) := by
  have : Finite (Additive TauCeti.zHat.{u} ⧸
      addMulCongKernelIdeal (syntacticCong addMulLanguage L)) :=
    (hasFiniteIndex_iff_finite_quotient_kernelIdeal _).mp
      (isRecognizable_iff_hasFiniteIndex_syntacticCong.mp hL)
  obtain ⟨n, hsupp, hspan, hmem⟩ := zHat_finiteIndex_ideal_classification
    (addMulCongKernelIdeal (syntacticCong addMulLanguage L))
  exact ⟨n, hsupp, hspan, fun x y ↦
    (addMulCong_rel_iff_sub_mem_kernelIdeal _ x y).trans (hmem (x - y))⟩

/-- Non-finite-index 4-way equivalence on `⟨ℤ̂; +, ×⟩`. -/
theorem thm_zHat_addMulLanguage_nonFiniteIndex_tfae
    (f : Additive TauCeti.zHat.{u} → Additive TauCeti.zHat.{u}) :
    List.TFAE [IsUnaryStablePreorderPreserving addMulLanguage f,
      IsUnaryCongPreserving addMulLanguage f,
      ∀ S, f ⁻¹' S ∈ preimageCompleteLattice addMulLanguage S,
      ∀ S, f ⁻¹' S ∈ preimageCompleteBoolAlg addMulLanguage S] :=
  tfae_nonFiniteIndex_addMulLanguage_of_commRing f
/-- Finite-index 4-way equivalence on `⟨ℤ̂; +, ×⟩`. -/
theorem thm_zHat_addMulLanguage_finiteIndex_tfae
    (f : Additive TauCeti.zHat.{u} → Additive TauCeti.zHat.{u}) :
    List.TFAE
      [∀ ⦃r : Additive TauCeti.zHat.{u} → Additive TauCeti.zHat.{u} → Prop⦄
         (hr : IsStablePreorder addMulLanguage r), HasFiniteIndexPreorder addMulLanguage hr →
           ∀ ⦃x y : Additive TauCeti.zHat.{u}⦄, r x y → r (f x) (f y),
       ∀ (c : addMulLanguage.Congruence (Additive TauCeti.zHat.{u})),
         HasFiniteIndex addMulLanguage c → ∀ ⦃x y⦄, c x y → c (f x) (f y),
       ∀ S, IsRecognizable addMulLanguage S → f ⁻¹' S ∈ preimageLattice addMulLanguage S,
       ∀ S, IsRecognizable addMulLanguage S → f ⁻¹' S ∈ preimageBoolAlg addMulLanguage S] :=
  tfae_finiteIndex_addMulLanguage_of_commRing f
/-- Non-finite-index 4-way equivalence on `⟨ℤ̂; +, -, 0⟩` via the Malcev term `x - y + z`. -/
theorem thm_zHat_addGroupLanguage_nonFiniteIndex_tfae
    (f : Additive TauCeti.zHat.{u} → Additive TauCeti.zHat.{u}) :
    List.TFAE [IsUnaryStablePreorderPreserving addGroupLanguage f,
      IsUnaryCongPreserving addGroupLanguage f,
      ∀ S, f ⁻¹' S ∈ preimageCompleteLattice addGroupLanguage S,
      ∀ S, f ⁻¹' S ∈ preimageCompleteBoolAlg addGroupLanguage S] :=
  tfae_nonFiniteIndex_of_hasMalcevTerm
    (hasMalcevTerm_addGroupLanguage (Additive TauCeti.zHat.{u})) f
/-- Finite-index 4-way equivalence on `⟨ℤ̂; +, -, 0⟩` via the Malcev term `x - y + z`. -/
theorem thm_zHat_addGroupLanguage_finiteIndex_tfae
    (f : Additive TauCeti.zHat.{u} → Additive TauCeti.zHat.{u}) :
    List.TFAE
      [∀ ⦃r : Additive TauCeti.zHat.{u} → Additive TauCeti.zHat.{u} → Prop⦄
         (hr : IsStablePreorder addGroupLanguage r), HasFiniteIndexPreorder addGroupLanguage hr →
           ∀ ⦃x y : Additive TauCeti.zHat.{u}⦄, r x y → r (f x) (f y),
       ∀ (c : addGroupLanguage.Congruence (Additive TauCeti.zHat.{u})),
         HasFiniteIndex addGroupLanguage c → ∀ ⦃x y⦄, c x y → c (f x) (f y),
       ∀ S, IsRecognizable addGroupLanguage S → f ⁻¹' S ∈ preimageLattice addGroupLanguage S,
       ∀ S, IsRecognizable addGroupLanguage S → f ⁻¹' S ∈ preimageBoolAlg addGroupLanguage S] :=
  tfae_finiteIndex_of_hasMalcevTerm
    (hasMalcevTerm_addGroupLanguage (Additive TauCeti.zHat.{u})) f
/-- Non-finite-index 4-way equivalence on `∏ ℓ, ℤ_[ℓ]` in `addMulLanguage`. -/
theorem thm_piPadicInt_addMulLanguage_nonFiniteIndex_tfae
    (f : (∀ ℓ : Nat.Primes, ℤ_[ℓ]) → ∀ ℓ : Nat.Primes, ℤ_[ℓ]) :
    List.TFAE [IsUnaryStablePreorderPreserving addMulLanguage f,
      IsUnaryCongPreserving addMulLanguage f,
      ∀ S, f ⁻¹' S ∈ preimageCompleteLattice addMulLanguage S,
      ∀ S, f ⁻¹' S ∈ preimageCompleteBoolAlg addMulLanguage S] :=
  tfae_nonFiniteIndex_addMulLanguage_of_commRing f
/-- Finite-index 4-way equivalence on `∏ ℓ, ℤ_[ℓ]` in `addMulLanguage`. -/
theorem thm_piPadicInt_addMulLanguage_finiteIndex_tfae
    (f : (∀ ℓ : Nat.Primes, ℤ_[ℓ]) → ∀ ℓ : Nat.Primes, ℤ_[ℓ]) :
    List.TFAE
      [∀ ⦃r : (∀ ℓ : Nat.Primes, ℤ_[ℓ]) → (∀ ℓ : Nat.Primes, ℤ_[ℓ]) → Prop⦄
         (hr : IsStablePreorder addMulLanguage r), HasFiniteIndexPreorder addMulLanguage hr →
           ∀ ⦃x y : ∀ ℓ : Nat.Primes, ℤ_[ℓ]⦄, r x y → r (f x) (f y),
       ∀ (c : addMulLanguage.Congruence (∀ ℓ : Nat.Primes, ℤ_[ℓ])),
         HasFiniteIndex addMulLanguage c → ∀ ⦃x y⦄, c x y → c (f x) (f y),
       ∀ S, IsRecognizable addMulLanguage S → f ⁻¹' S ∈ preimageLattice addMulLanguage S,
       ∀ S, IsRecognizable addMulLanguage S → f ⁻¹' S ∈ preimageBoolAlg addMulLanguage S] :=
  tfae_finiteIndex_addMulLanguage_of_commRing f
/-- Non-finite-index 4-way equivalence on `∏ ℓ, ℤ_[ℓ]` in `addGroupLanguage`. -/
theorem thm_piPadicInt_addGroupLanguage_nonFiniteIndex_tfae
    (f : (∀ ℓ : Nat.Primes, ℤ_[ℓ]) → ∀ ℓ : Nat.Primes, ℤ_[ℓ]) :
    List.TFAE [IsUnaryStablePreorderPreserving addGroupLanguage f,
      IsUnaryCongPreserving addGroupLanguage f,
      ∀ S, f ⁻¹' S ∈ preimageCompleteLattice addGroupLanguage S,
      ∀ S, f ⁻¹' S ∈ preimageCompleteBoolAlg addGroupLanguage S] :=
  tfae_nonFiniteIndex_of_hasMalcevTerm
    (hasMalcevTerm_addGroupLanguage (∀ ℓ : Nat.Primes, ℤ_[ℓ])) f
/-- Finite-index 4-way equivalence on `∏ ℓ, ℤ_[ℓ]` in `addGroupLanguage`. -/
theorem thm_piPadicInt_addGroupLanguage_finiteIndex_tfae
    (f : (∀ ℓ : Nat.Primes, ℤ_[ℓ]) → ∀ ℓ : Nat.Primes, ℤ_[ℓ]) :
    List.TFAE
      [∀ ⦃r : (∀ ℓ : Nat.Primes, ℤ_[ℓ]) → (∀ ℓ : Nat.Primes, ℤ_[ℓ]) → Prop⦄
         (hr : IsStablePreorder addGroupLanguage r), HasFiniteIndexPreorder addGroupLanguage hr →
           ∀ ⦃x y : ∀ ℓ : Nat.Primes, ℤ_[ℓ]⦄, r x y → r (f x) (f y),
       ∀ (c : addGroupLanguage.Congruence (∀ ℓ : Nat.Primes, ℤ_[ℓ])),
         HasFiniteIndex addGroupLanguage c → ∀ ⦃x y⦄, c x y → c (f x) (f y),
       ∀ S, IsRecognizable addGroupLanguage S → f ⁻¹' S ∈ preimageLattice addGroupLanguage S,
       ∀ S, IsRecognizable addGroupLanguage S → f ⁻¹' S ∈ preimageBoolAlg addGroupLanguage S] :=
  tfae_finiteIndex_of_hasMalcevTerm
    (hasMalcevTerm_addGroupLanguage (∀ ℓ : Nat.Primes, ℤ_[ℓ])) f

end ProfiniteIntegers

end Papers.arxiv_2608_22424
