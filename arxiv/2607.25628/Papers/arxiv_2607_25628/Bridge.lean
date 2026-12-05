module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Mian, Shayaan Siddique,
   "Kernel-Checked Exclusions for the Erdős-Selfridge Odd Covering Problem: Any Odd Covering of
   $\mathbb{Z}$ Has lcm Exceeding 10000", arXiv:2607.25628 (v1),
   https://arxiv.org/abs/2607.25628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Int.CoveringSystem
public import PaperLib.RingTheory.Ideal.CoveringSystem
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2607_25628.Enumeration

import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Periodicity Bridge over `ZMod N` and Ideal-Theoretic Covering System Transport

This module formalizes Section 5 of Mian and Siddique (`arXiv:2607.25628v1`) under standard Lean
axioms: the bidirectional periodicity bridge between integer coverings (`CoversInt`) and finite
checks over `ZMod N` (`CoversZMod`), decidable finite-residue refutation interfaces for consuming
exhaustive or SAT-style search outputs, end-to-end kernel-checked smoke tests in both directions,
and the bidirectional transport between concrete covering families, list-based congruence systems
(`Int.CongruenceClass.IsCoveringSystem`), and ideal-theoretic strict covering systems
(`Ideal.IsStrictCoveringSystem`, `Ideal.ErdosSelfridgeOddCoveringConjecture`), culminating in
`fc_odd_strictCoveringSystem_lcm_gt_10000` and `odd_congruenceClass_lcmModuli_gt_10000`.

## Main declarations

- `Papers.arxiv_2607_25628.CoversZMod`, `Papers.arxiv_2607_25628.coversZMod_of_coversInt`,
  `Papers.arxiv_2607_25628.coversInt_of_coversZMod`,
  `Papers.arxiv_2607_25628.coversInt_iff_coversZMod`: bidirectional `ℤ ↔ ZMod N` bridge.
- `Papers.arxiv_2607_25628.covering_density_zmod`,
  `Papers.arxiv_2607_25628.covering_density_rat_of_coversZMod`: density bounds over `ZMod N`.
- `Papers.arxiv_2607_25628.forall_not_coversInt_of_range`,
  `Papers.arxiv_2607_25628.forall_not_coversInt_of_zmod`,
  `Papers.arxiv_2607_25628.forall_not_coversInt_of_fin`: finite-residue refutation principles.
- `Papers.arxiv_2607_25628.erdos12_coversZMod`,
  `Papers.arxiv_2607_25628.erdos12_coversInt_via_zmod`,
  `Papers.arxiv_2607_25628.not_coversZMod_three_five`,
  `Papers.arxiv_2607_25628.not_coversInt_three_five`,
  `Papers.arxiv_2607_25628.forall_not_coversInt_three_five`: positive and negative smoke tests.
- `Papers.arxiv_2607_25628.mem_coset_iff_dvd`,
  `Papers.arxiv_2607_25628.not_le_span_two_iff_odd`,
  `Papers.arxiv_2607_25628.isStrictCoveringSystem_of_coversInt`,
  `Papers.arxiv_2607_25628.exists_strictCoveringSystem_odd`,
  `Papers.arxiv_2607_25628.concrete_of_isStrictCoveringSystem`,
  `Papers.arxiv_2607_25628.fc_concrete_of_strictCoveringSystem`,
  `Papers.arxiv_2607_25628.fc_odd_strictCoveringSystem_lcm_gt_10000`,
  `Papers.arxiv_2607_25628.exists_coversInt_lcm_gt_10000_of_isStrictCoveringSystem`,
  `Papers.arxiv_2607_25628.iInf_moduli_odd_strictCoveringSystem_gt_10000`,
  `Papers.arxiv_2607_25628.erdosSelfridgeOddCoveringConjecture_iff_exists_coversInt`,
  `Papers.arxiv_2607_25628.erdosSelfridgeOddCoveringConjecture_exists_lcm_gt_10000`:
  transport with `Ideal.IsStrictCoveringSystem` and `Ideal.ErdosSelfridgeOddCoveringConjecture`.
- `Papers.arxiv_2607_25628.congruenceClass_isCoveringSystem_iff`,
  `Papers.arxiv_2607_25628.isStrictCoveringSystem_iff_congruenceClass`,
  `Papers.arxiv_2607_25628.lcmModuli_eq_finset_lcm`,
  `Papers.arxiv_2607_25628.odd_congruenceClass_lcmModuli_gt_10000`,
  `Papers.arxiv_2607_25628.erdosSelfridgeOddCoveringConjecture_iff_congruenceClass`:
  transport with `Int.CongruenceClass.IsCoveringSystem`.

## Source correspondence

From `erdos7-odd-covering.tex` (`arXiv:2607.25628v1`):
- Section 4.1 (line 331): `covering_density_zmod`, `covering_density_rat_of_coversZMod`.
- Section 5.1 (`\label{sec:bridge}`, lines 513–529): `CoversZMod`, `coversInt_of_coversZMod`,
  `coversZMod_of_coversInt`, `coversInt_iff_coversZMod`, `forall_not_coversInt_of_range`,
  `forall_not_coversInt_of_zmod`, `forall_not_coversInt_of_fin`, `erdos12_coversZMod`,
  `erdos12_coversInt_via_zmod`, `not_coversZMod_three_five`, `not_coversInt_three_five`,
  `forall_not_coversInt_three_five`.
- Section 5.2 (lines 530–566): `mem_coset_iff_dvd`, `not_le_span_two_iff_odd`,
  `isStrictCoveringSystem_of_coversInt` (`buildStrict`), `exists_strictCoveringSystem_odd`,
  `concrete_of_isStrictCoveringSystem`, `fc_concrete_of_strictCoveringSystem`,
  `fc_odd_strictCoveringSystem_lcm_gt_10000`,
  `exists_coversInt_lcm_gt_10000_of_isStrictCoveringSystem`,
  `iInf_span_natCast_eq_span_lcm`, `iInf_moduli_eq_span_lcm`,
  `iInf_moduli_odd_strictCoveringSystem_gt_10000`,
  `erdosSelfridgeOddCoveringConjecture_iff_exists_coversInt`,
  `erdosSelfridgeOddCoveringConjecture_exists_lcm_gt_10000`,
  `congruenceClass_isCoveringSystem_iff`, `isStrictCoveringSystem_iff_congruenceClass`,
  `lcmModuli_eq_finset_lcm`, `odd_congruenceClass_lcmModuli_gt_10000`,
  `erdosSelfridgeOddCoveringConjecture_iff_congruenceClass`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25628

open Ideal
open scoped Pointwise BigOperators

section PeriodicityBridge

/-- A family of moduli `n : ι → ℕ` and integer residues `a : ι → ℤ` covers `ZMod N` if every
residue class `x : ZMod N` satisfies `(n i : ZMod N) ∣ (x - (a i : ZMod N))` for some `i : ι`. -/
def CoversZMod {ι : Type*} (N : ℕ) (n : ι → ℕ) (a : ι → ℤ) : Prop :=
  ∀ x : ZMod N, ∃ i : ι, (n i : ZMod N) ∣ (x - (a i : ZMod N))

lemma coversZMod_def {ι : Type*} (N : ℕ) (n : ι → ℕ) (a : ι → ℤ) :
    CoversZMod N n a = ∀ x : ZMod N, ∃ i : ι, (n i : ZMod N) ∣ (x - (a i : ZMod N)) := by
  rfl

@[simp, grind =]
theorem coversZMod_iff {ι : Type*} {N : ℕ} {n : ι → ℕ} {a : ι → ℤ} :
    CoversZMod N n a ↔ ∀ x : ZMod N, ∃ i : ι, (n i : ZMod N) ∣ (x - (a i : ZMod N)) := by
  rfl

private lemma natCast_zmod_dvd_iff {N m : ℕ} [NeZero N] (y : ZMod N) :
    (m : ZMod N) ∣ y ↔ Nat.gcd m N ∣ y.val := by
  constructor
  · rintro ⟨q, hq⟩
    have h0 : (((y.val : ℤ) - (m : ℤ) * (q.val : ℤ) : ℤ) : ZMod N) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hq, sub_self]
    have hN := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp h0
    have hgN : (Nat.gcd m N : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m N)
    have hgm : (Nat.gcd m N : ℤ) ∣ (m : ℤ) * (q.val : ℤ) :=
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m N)) _
    exact Int.natCast_dvd_natCast.mp
      (by simpa [sub_add_cancel] using dvd_add (dvd_trans hgN hN) hgm)
  · rintro ⟨k, hk⟩
    refine ⟨(Nat.gcdA m N : ZMod N) * (k : ZMod N), ?_⟩
    have hbez : ((Nat.gcd m N : ℤ) : ZMod N) = (m : ZMod N) * (Nat.gcdA m N : ZMod N) := by
      have h := congrArg (Int.cast : ℤ → ZMod N) (Nat.gcd_eq_gcd_ab m N)
      simpa [ZMod.natCast_self] using h
    calc
      y = (y.val : ZMod N) := (ZMod.natCast_zmod_val y).symm
      _ = ((Nat.gcd m N : ℤ) : ZMod N) * (k : ZMod N) := by rw [hk, Nat.cast_mul, Int.cast_natCast]
      _ = (m : ZMod N) * ((Nat.gcdA m N : ZMod N) * (k : ZMod N)) := by rw [hbez, mul_assoc]

/-- Decidability of `CoversZMod N n a` over a finite index type `ι` when `NeZero N`. -/
instance instDecidableCoversZMod {ι : Type*} [Fintype ι] (N : ℕ) [NeZero N]
    (n : ι → ℕ) (a : ι → ℤ) : Decidable (CoversZMod N n a) :=
  decidable_of_iff
    (∀ k < N, ∃ i : ι, Nat.gcd (n i) N ∣ ((k : ZMod N) - (a i : ZMod N)).val)
    (by
      rw [coversZMod_iff]
      refine ⟨fun h x ↦ ?_, fun h k _ ↦ ?_⟩
      · rcases h x.val (ZMod.val_lt x) with ⟨i, hi⟩
        exact ⟨i, (natCast_zmod_dvd_iff _).mpr (by simpa [ZMod.natCast_zmod_val] using hi)⟩
      · rcases h (k : ZMod N) with ⟨i, hi⟩
        exact ⟨i, (natCast_zmod_dvd_iff _).mp hi⟩)

/-- Projecting an integer covering `CoversInt n a` to `ZMod N` yields `CoversZMod N n a` for
every modulus `N : ℕ`. -/
theorem coversZMod_of_coversInt {ι : Type*} {N : ℕ} {n : ι → ℕ} {a : ι → ℤ}
    (hcov : CoversInt n a) : CoversZMod N n a := by
  rw [coversZMod_iff]
  intro x
  rcases ZMod.intCast_surjective x with ⟨z, rfl⟩
  rcases coversInt_iff.mp hcov z with ⟨i, q, hq⟩
  exact ⟨i, (q : ZMod N), by simpa using congrArg (Int.cast : ℤ → ZMod N) hq⟩

/-- Lifting a finite covering `CoversZMod N n a` over `ZMod N` to all of `ℤ` when `0 < N` and
every modulus divides `N`. -/
theorem coversInt_of_coversZMod {ι : Type*} {N : ℕ} (hN : 0 < N) {n : ι → ℕ} {a : ι → ℤ}
    (hdvd : ∀ i, n i ∣ N) (hcov : CoversZMod N n a) : CoversInt n a := by
  have : NeZero N := ⟨hN.ne'⟩
  rw [coversInt_iff]
  intro x
  rcases coversZMod_iff.mp hcov (x : ZMod N) with ⟨i, q, hq⟩
  have hzero : ((x - a i - (n i : ℤ) * (q.val : ℤ) : ℤ) : ZMod N) = 0 := by
    push_cast; rw [ZMod.natCast_zmod_val, ← hq, sub_self]
  have hNdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hzero
  have hnidvd := dvd_trans (Int.natCast_dvd_natCast.mpr (hdvd i)) hNdvd
  exact ⟨i, by simpa [sub_add_cancel] using dvd_add hnidvd (dvd_mul_right (n i : ℤ) (q.val : ℤ))⟩

/-- Bidirectional periodicity equivalence between `CoversInt n a` and `CoversZMod N n a` when
`0 < N` and every modulus divides `N`. -/
theorem coversInt_iff_coversZMod {ι : Type*} {N : ℕ} (hN : 0 < N) {n : ι → ℕ} {a : ι → ℤ}
    (hdvd : ∀ i, n i ∣ N) : CoversInt n a ↔ CoversZMod N n a :=
  ⟨coversZMod_of_coversInt, coversInt_of_coversZMod hN hdvd⟩

/-- Equivalence between `[0, N)` interval coverage and `ZMod N` coverage when `0 < N` and every
modulus divides `N`. -/
theorem coversRange_iff_coversZMod {ι : Type*} {N : ℕ} (hN : 0 < N) {n : ι → ℕ} {a : ι → ℤ}
    (hdvd : ∀ i, n i ∣ N) : CoversRange N n a ↔ CoversZMod N n a :=
  (coversInt_iff_coversRange hN hdvd).symm.trans (coversInt_iff_coversZMod hN hdvd)

/-- **Density lemma over `ZMod N`**: if classes `(d i, r i)` with `d i ∣ N` cover `ZMod N`, then
`N ≤ ∑ i, N / d i`. -/
theorem covering_density_zmod {ι : Type*} [Fintype ι] {N : ℕ}
    (d : ι → ℕ) (r : ι → ℤ) (hdvd : ∀ i, d i ∣ N) (hcov : CoversZMod N d r) :
    N ≤ ∑ i : ι, N / d i := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact covering_density d r hdvd ((coversRange_iff_coversZMod hN hdvd).mpr hcov)

/-- **Rational density lemma over `ZMod N`**: if `0 < N` and classes `(d i, r i)` with `d i ∣ N`
cover `ZMod N`, then `1 ≤ ∑ i, 1 / d i` in `ℚ`. -/
theorem covering_density_rat_of_coversZMod {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (d : ι → ℕ) (r : ι → ℤ) (hdvd : ∀ i, d i ∣ N) (hcov : CoversZMod N d r) :
    (1 : ℚ) ≤ ∑ i : ι, (1 : ℚ) / (d i : ℚ) :=
  covering_density_rat hN d r hdvd ((coversRange_iff_coversZMod hN hdvd).mpr hcov)

/-- Canonical-residue reduction: any covering `CoversInt n a` with positive moduli reduces to
nonnegative residues `r : ι → ℕ` satisfying `∀ i, r i < n i`. -/
theorem exists_lt_coversInt_of_coversInt {ι : Type*} {n : ι → ℕ} {a : ι → ℤ}
    (hpos : ∀ i, 0 < n i) (hcov : CoversInt n a) :
    ∃ r : ι → ℕ, (∀ i, r i < n i) ∧ CoversInt n (fun i ↦ (r i : ℤ)) := by
  let r : ι → ℕ := fun i ↦ (a i % (n i : ℤ)).toNat
  have hcast : ∀ i, (r i : ℤ) = a i % (n i : ℤ) := fun i ↦
    Int.toNat_of_nonneg (Int.emod_nonneg (a i) (Nat.cast_pos.mpr (hpos i)).ne')
  refine ⟨r, fun i ↦ ?_, coversInt_iff.mpr fun x ↦ ?_⟩
  · have hlt := Int.emod_lt_of_pos (a i) (Nat.cast_pos.mpr (hpos i))
    have hc := hcast i; omega
  · rcases coversInt_iff.mp hcov x with ⟨i, hi⟩
    have hsub : (n i : ℤ) ∣ (a i - (r i : ℤ)) := by
      rw [hcast i]; refine ⟨a i / (n i : ℤ), ?_⟩
      have := Int.mul_ediv_add_emod (a i) (n i : ℤ); omega
    exact ⟨i, by simpa [sub_add_sub_cancel] using dvd_add hi hsub⟩

/-- Finite-period refutation via `CoversRange`: if `0 < N`, every `n i ∣ N`, and no residue
assignment `r : ι → ℕ` with `∀ i, r i < n i` covers `[0, N)`, then `∀ a, ¬ CoversInt n a`. -/
theorem forall_not_coversInt_of_range {ι : Type*} {N : ℕ} (hN : 0 < N) {n : ι → ℕ}
    (hdvd : ∀ i, n i ∣ N)
    (hunsat : ∀ r : ι → ℕ, (∀ i, r i < n i) → ¬ CoversRange N n (fun i ↦ (r i : ℤ)))
    (a : ι → ℤ) : ¬ CoversInt n a := fun hcov ↦ by
  rcases exists_lt_coversInt_of_coversInt (fun i ↦ Nat.pos_of_dvd_of_pos (hdvd i) hN) hcov with
    ⟨r, hr, hcov'⟩
  exact hunsat r hr (coversRange_of_coversInt hcov' N)

/-- Finite-period refutation via `CoversZMod`: if `0 < N`, every `n i ∣ N`, and no residue
assignment `r : ι → ℕ` with `∀ i, r i < n i` covers `ZMod N`, then `∀ a, ¬ CoversInt n a`. -/
theorem forall_not_coversInt_of_zmod {ι : Type*} {N : ℕ} (hN : 0 < N) {n : ι → ℕ}
    (hdvd : ∀ i, n i ∣ N)
    (hunsat : ∀ r : ι → ℕ, (∀ i, r i < n i) → ¬ CoversZMod N n (fun i ↦ (r i : ℤ)))
    (a : ι → ℤ) : ¬ CoversInt n a := fun hcov ↦ by
  rcases exists_lt_coversInt_of_coversInt (fun i ↦ Nat.pos_of_dvd_of_pos (hdvd i) hN) hcov with
    ⟨r, hr, hcov'⟩
  exact hunsat r hr (coversZMod_of_coversInt hcov')

/-- Kernel-decidable finite-residue refutation: if `0 < N`, every `n i ∣ N`, and no bounded
assignment `r : (i : ι) → Fin (n i)` covers `ZMod N`, then `∀ a : ι → ℤ, ¬ CoversInt n a`. -/
theorem forall_not_coversInt_of_fin {ι : Type*} {N : ℕ} (hN : 0 < N) {n : ι → ℕ}
    (hdvd : ∀ i, n i ∣ N)
    (hunsat : ∀ r : (i : ι) → Fin (n i), ¬ CoversZMod N n (fun i ↦ ((r i : ℕ) : ℤ)))
    (a : ι → ℤ) : ¬ CoversInt n a :=
  forall_not_coversInt_of_zmod hN hdvd (fun r hr hcov ↦ hunsat (fun i ↦ ⟨r i, hr i⟩) hcov) a

end PeriodicityBridge

section SmokeTests

/-- Positive smoke test: Erdős's classic period-12 covering system covers `ZMod 12` by `decide`. -/
theorem erdos12_coversZMod : CoversZMod 12 erdos12Moduli erdos12Residues := by decide

/-- End-to-end positive lift: Erdős's period-12 system covers `ℤ` via `coversInt_of_coversZMod`. -/
theorem erdos12_coversInt_via_zmod : CoversInt erdos12Moduli erdos12Residues :=
  coversInt_of_coversZMod (by decide : 0 < 12) erdos12_dvd_12 erdos12_coversZMod

/-- Negative smoke test: the fixture `{0 mod 3, 0 mod 5}` fails to cover `ZMod 15` by `decide`. -/
theorem not_coversZMod_three_five : ¬ CoversZMod 15 ![3, 5] ![0, 0] := by decide

/-- End-to-end negative refutation of `{0 mod 3, 0 mod 5}` over `ℤ` via `ZMod 15`. -/
theorem not_coversInt_three_five : ¬ CoversInt ![3, 5] ![0, 0] :=
  mt (coversZMod_of_coversInt (N := 15)) not_coversZMod_three_five

/-- Exhaustive negative smoke test: no choice of residues `a : Fin 2 → ℤ` allows moduli `![3, 5]`
to cover `ℤ`, discharged by `decide` over `ZMod 15` via `forall_not_coversInt_of_fin`. -/
theorem forall_not_coversInt_three_five (a : Fin 2 → ℤ) : ¬ CoversInt ![3, 5] a := by
  refine forall_not_coversInt_of_fin (N := 15) (by decide) (by decide) (fun r ↦ ?_) a
  have h : ∀ (r₀ : Fin 3) (r₁ : Fin 5),
      ¬ CoversZMod 15 ![3, 5] ![((r₀ : ℕ) : ℤ), ((r₁ : ℕ) : ℤ)] := by decide
  have hr : (fun i : Fin 2 ↦ ((r i : ℕ) : ℤ)) = ![((r 0 : ℕ) : ℤ), ((r 1 : ℕ) : ℤ)] :=
    funext fun | 0 => rfl | 1 => rfl
  exact hr ▸ h (r 0) (r 1)

end SmokeTests

section StrictCoveringSystemTransport

/-- Membership in the additive coset `a +ᵥ (Ideal.span {(n : ℤ)} : Set ℤ)` is equivalent to
integer divisibility `(n : ℤ) ∣ (x - a)`. -/
theorem mem_coset_iff_dvd (a x : ℤ) (n : ℕ) :
    x ∈ a +ᵥ (Ideal.span {(n : ℤ)} : Set ℤ) ↔ (n : ℤ) ∣ (x - a) := by
  rw [Ideal.mem_vadd_ideal_iff, Ideal.mem_span_singleton]

/-- Ideal-theoretic oddness over `ℤ`: the principal ideal `((n : ℤ))` avoids `(2)` iff `Odd n`. -/
theorem not_le_span_two_iff_odd (n : ℕ) :
    ¬ Ideal.span {(n : ℤ)} ≤ Ideal.span {(2 : ℤ)} ↔ Odd n := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  refine ⟨fun h ↦ Nat.odd_iff.mpr ?_, fun ⟨k, hk⟩ ⟨q, hq⟩ ↦ by omega⟩
  by_contra hmod; exact h ⟨n / 2, by omega⟩

private lemma span_natCast_ne_bot {n : ℕ} (hn : 0 < n) :
    Ideal.span {(n : ℤ)} ≠ (⊥ : Ideal ℤ) := fun h ↦ by
  have hmem : (n : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ Ideal.subset_span (Set.mem_singleton (n : ℤ))
  rw [Ideal.mem_bot] at hmem; omega

private lemma span_natCast_ne_top {n : ℕ} (hn : 1 < n) :
    Ideal.span {(n : ℤ)} ≠ (⊤ : Ideal ℤ) := fun h ↦ by
  have hmem : (1 : ℤ) ∈ Ideal.span {(n : ℤ)} := h.symm ▸ Submodule.mem_top
  rw [Ideal.mem_span_singleton] at hmem
  exact absurd (Nat.le_of_dvd Nat.one_pos (Int.natCast_dvd_natCast.mp hmem)) (by omega)

private lemma span_natCast_inj {m n : ℕ}
    (h : (Ideal.span {(m : ℤ)} : Ideal ℤ) = Ideal.span {(n : ℤ)}) : m = n := by
  have hm : (m : ℤ) ∈ Ideal.span {(n : ℤ)} := h ▸ Ideal.subset_span (Set.mem_singleton (m : ℤ))
  have hn : (n : ℤ) ∈ Ideal.span {(m : ℤ)} :=
    h.symm ▸ Ideal.subset_span (Set.mem_singleton (n : ℤ))
  rw [Ideal.mem_span_singleton] at hm hn
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hn) (Int.natCast_dvd_natCast.mp hm)

/-- Any concrete covering of `ℤ` with moduli `> 1` yields an `Ideal.IsCoveringSystem` of `ℤ`. -/
theorem isCoveringSystem_of_coversInt {ι : Type*} {n : ι → ℕ} {a : ι → ℤ}
    (hgt : ∀ i, 1 < n i) (hcov : CoversInt n a) :
    Ideal.IsCoveringSystem a (fun i ↦ Ideal.span {(n i : ℤ)}) := by
  rw [Ideal.isCoveringSystem_iff]
  refine ⟨fun x ↦ ?_, fun i ↦ span_natCast_ne_bot (lt_trans Nat.zero_lt_one (hgt i)),
    fun i ↦ span_natCast_ne_top (hgt i)⟩
  rcases coversInt_iff.mp hcov x with ⟨i, hi⟩
  exact ⟨i, (mem_coset_iff_dvd (a i) x (n i)).mpr hi⟩

/-- **Soundness transport**: any concrete covering of `ℤ` with distinct moduli `> 1` packages into
an `Ideal.IsStrictCoveringSystem` via principal ideals `fun i ↦ Ideal.span {(n i : ℤ)}`. -/
theorem isStrictCoveringSystem_of_coversInt {ι : Type*} {n : ι → ℕ} {a : ι → ℤ}
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    Ideal.IsStrictCoveringSystem a (fun i ↦ Ideal.span {(n i : ℤ)}) :=
  Ideal.isStrictCoveringSystem_iff.mpr
    ⟨isCoveringSystem_of_coversInt hgt hcov, fun _ _ h ↦ hinj (span_natCast_inj h)⟩

/-- Packaging a concrete finite odd covering of `ℤ` with distinct moduli `> 1` into a
`Fin k`-indexed `Ideal.IsStrictCoveringSystem` avoiding `(2)`. -/
theorem exists_strictCoveringSystem_odd {ι : Type*} [Finite ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hodd : ∀ i, Odd (n i)) (hinj : Function.Injective n)
    (hcov : CoversInt n a) :
    ∃ (k : ℕ) (residues : Fin k → ℤ) (moduli : Fin k → Ideal ℤ),
      Ideal.IsStrictCoveringSystem residues moduli ∧
        ∀ i : Fin k, ¬ moduli i ≤ Ideal.span {(2 : ℤ)} := by
  have hS := isStrictCoveringSystem_of_coversInt hgt hinj hcov
  exact Ideal.erdosSelfridgeOddCoveringConjecture_iff.mp
    (hS.erdosSelfridgeOddCoveringConjecture_of_odd
      fun i ↦ (not_le_span_two_iff_odd (n i)).mpr (hodd i))

/-- A concrete finite odd covering of `ℤ` with distinct moduli `> 1` implies
`Ideal.ErdosSelfridgeOddCoveringConjecture`. -/
theorem erdosSelfridgeOddCoveringConjecture_of_coversInt {ι : Type*} [Finite ι]
    (n : ι → ℕ) (a : ι → ℤ) (hgt : ∀ i, 1 < n i) (hodd : ∀ i, Odd (n i))
    (hinj : Function.Injective n) (hcov : CoversInt n a) :
    Ideal.ErdosSelfridgeOddCoveringConjecture :=
  Ideal.erdosSelfridgeOddCoveringConjecture_iff.mpr
    (exists_strictCoveringSystem_odd n a hgt hodd hinj hcov)

private noncomputable def idealNatModulus (I : Ideal ℤ) : ℕ :=
  (Submodule.IsPrincipal.generator I).natAbs

private lemma span_idealNatModulus (I : Ideal ℤ) :
    Ideal.span {(idealNatModulus I : ℤ)} = I := by
  dsimp [idealNatModulus]
  rcases Int.natAbs_eq (Submodule.IsPrincipal.generator I) with hg | hg
  · rw [← hg, Ideal.span_singleton_generator]
  · rw [← Ideal.span_singleton_neg, ← hg, Ideal.span_singleton_generator]

private lemma one_lt_idealNatModulus {I : Ideal ℤ} (hbot : I ≠ ⊥) (htop : I ≠ ⊤) :
    1 < idealNatModulus I := by
  have h0 : idealNatModulus I ≠ 0 := fun h0 ↦ hbot (by
    rw [← span_idealNatModulus I, h0, Nat.cast_zero, Ideal.span_singleton_eq_bot])
  have h1 : idealNatModulus I ≠ 1 := fun h1 ↦ htop (by
    rw [← span_idealNatModulus I, h1, Nat.cast_one, Ideal.span_singleton_one])
  omega

/-- **Completeness transport (general strict coverings)**: every finite
`Ideal.IsStrictCoveringSystem` over `ℤ` arises via PID generator extraction from concrete data
`(k, e, a, n)` with distinct moduli `> 1` satisfying `CoversInt n a`. -/
theorem concrete_of_isStrictCoveringSystem {ι : Type*} [Finite ι]
    (residues : ι → ℤ) (moduli : ι → Ideal ℤ)
    (hC : Ideal.IsStrictCoveringSystem residues moduli) :
    ∃ (k : ℕ) (e : Fin k ≃ ι) (a : Fin k → ℤ) (n : Fin k → ℕ),
      (∀ j, moduli (e j) = Ideal.span {(n j : ℤ)}) ∧ (∀ j, a j = residues (e j)) ∧
        (∀ j, 1 < n j) ∧ Function.Injective n ∧ CoversInt n a := by
  classical
  cases nonempty_fintype ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let n : Fin (Fintype.card ι) → ℕ := fun j ↦ idealNatModulus (moduli (e j))
  let a : Fin (Fintype.card ι) → ℤ := fun j ↦ residues (e j)
  have hspan : ∀ j, moduli (e j) = Ideal.span {(n j : ℤ)} :=
    fun j ↦ (span_idealNatModulus (moduli (e j))).symm
  refine ⟨Fintype.card ι, e, a, n, hspan, fun _ ↦ rfl, fun j ↦ one_lt_idealNatModulus
    (hC.isCoveringSystem.ne_bot (e j)) (hC.isCoveringSystem.ne_top (e j)),
    fun j₁ j₂ hj ↦ e.injective (hC.injective (by rw [hspan j₁, hspan j₂, hj])),
    coversInt_iff.mpr fun x ↦ ?_⟩
  rcases hC.isCoveringSystem.covers x with ⟨i, hi⟩
  exact ⟨e.symm i, (mem_coset_iff_dvd _ _ _).mp (by simpa [a, ← hspan (e.symm i)] using hi)⟩

/-- **Completeness transport (odd strict coverings)**: every finite odd
`Ideal.IsStrictCoveringSystem` over `ℤ` arises from concrete `(k, e, a, n)` with distinct odd
moduli `> 1` covering `ℤ`. -/
theorem fc_concrete_of_strictCoveringSystem {ι : Type*} [Finite ι]
    (residues : ι → ℤ) (moduli : ι → Ideal ℤ)
    (hC : Ideal.IsStrictCoveringSystem residues moduli)
    (hodd : ∀ i, ¬ moduli i ≤ Ideal.span {(2 : ℤ)}) :
    ∃ (k : ℕ) (e : Fin k ≃ ι) (a : Fin k → ℤ) (n : Fin k → ℕ),
      (∀ j, moduli (e j) = Ideal.span {(n j : ℤ)}) ∧ (∀ j, a j = residues (e j)) ∧
        (∀ j, 1 < n j) ∧ (∀ j, Odd (n j)) ∧ Function.Injective n ∧ CoversInt n a := by
  rcases concrete_of_isStrictCoveringSystem residues moduli hC with
    ⟨k, e, a, n, hmod, ha, hgt, hinj, hcov⟩
  exact ⟨k, e, a, n, hmod, ha, hgt,
    fun j ↦ (not_le_span_two_iff_odd (n j)).mp (hmod j ▸ hodd (e j)), hinj, hcov⟩

/-- The intersection of finitely many principal ideals `((n i : ℤ))` in `ℤ` is generated by
`Finset.univ.lcm n`. -/
theorem iInf_span_natCast_eq_span_lcm {ι : Type*} [Fintype ι] (n : ι → ℕ) :
    (⨅ i : ι, Ideal.span {(n i : ℤ)}) = Ideal.span {((Finset.univ.lcm n : ℕ) : ℤ)} := by
  ext x
  simp only [Ideal.mem_iInf, Ideal.mem_span_singleton, Int.ofNat_dvd_left]
  exact ⟨fun h ↦ Finset.lcm_dvd fun i _ ↦ h i,
    fun h i ↦ dvd_trans (Finset.dvd_lcm (Finset.mem_univ i)) h⟩

/-- For any reindexed modulus family `moduli (e j) = Ideal.span {(n j : ℤ)}`, the intersection
`⨅ i, moduli i` equals `Ideal.span {(Finset.univ.lcm n : ℤ)}`. -/
theorem iInf_moduli_eq_span_lcm {ι : Type*} {k : ℕ} (e : Fin k ≃ ι)
    (moduli : ι → Ideal ℤ) (n : Fin k → ℕ)
    (hmod : ∀ j, moduli (e j) = Ideal.span {(n j : ℤ)}) :
    (⨅ i : ι, moduli i) = Ideal.span {((Finset.univ.lcm n : ℕ) : ℤ)} := by
  rw [← e.iInf_comp, funext hmod, iInf_span_natCast_eq_span_lcm]

/-- **Transported headline exclusion (`fc_odd_strictCoveringSystem_lcm_gt_10000`)**: any finite odd
`Ideal.IsStrictCoveringSystem` over `ℤ` arises via a bijection `e : Fin k ≃ ι` from concrete
residues `a` and pairwise distinct odd moduli `n` (`> 1`) covering `ℤ` with
`10000 < Finset.univ.lcm n`. -/
theorem fc_odd_strictCoveringSystem_lcm_gt_10000 {ι : Type*} [Finite ι]
    (residues : ι → ℤ) (moduli : ι → Ideal ℤ)
    (hC : Ideal.IsStrictCoveringSystem residues moduli)
    (hodd : ∀ i, ¬ moduli i ≤ Ideal.span {(2 : ℤ)}) :
    ∃ (k : ℕ) (e : Fin k ≃ ι) (a : Fin k → ℤ) (n : Fin k → ℕ),
      (∀ j, moduli (e j) = Ideal.span {(n j : ℤ)}) ∧ (∀ j, a j = residues (e j)) ∧
        (∀ j, 1 < n j) ∧ (∀ j, Odd (n j)) ∧ Function.Injective n ∧
          CoversInt n a ∧ 10000 < Finset.univ.lcm n := by
  rcases fc_concrete_of_strictCoveringSystem residues moduli hC hodd with
    ⟨k, e, a, n, hmod, ha, hgt, hodd', hinj, hcov⟩
  exact ⟨k, e, a, n, hmod, ha, hgt, hodd', hinj, hcov,
    odd_coversInt_lcm_gt_10000 n a hgt hodd' hinj hcov⟩

/-- Unindexed existential corollary of `fc_odd_strictCoveringSystem_lcm_gt_10000`. -/
theorem exists_coversInt_lcm_gt_10000_of_isStrictCoveringSystem {ι : Type*} [Finite ι]
    (residues : ι → ℤ) (moduli : ι → Ideal ℤ)
    (hC : Ideal.IsStrictCoveringSystem residues moduli)
    (hodd : ∀ i, ¬ moduli i ≤ Ideal.span {(2 : ℤ)}) :
    ∃ (k : ℕ) (a : Fin k → ℤ) (n : Fin k → ℕ),
      (∀ i, 1 < n i) ∧ (∀ i, Odd (n i)) ∧ Function.Injective n ∧
        CoversInt n a ∧ 10000 < Finset.univ.lcm n := by
  rcases fc_odd_strictCoveringSystem_lcm_gt_10000 residues moduli hC hodd with
    ⟨k, _, a, n, _, _, hgt, hodd', hinj, hcov, hlcm⟩
  exact ⟨k, a, n, hgt, hodd', hinj, hcov, hlcm⟩

/-- Intrinsic period-ideal formulation of `fc_odd_strictCoveringSystem_lcm_gt_10000`: for any
finite odd `Ideal.IsStrictCoveringSystem` over `ℤ`, the intersection `⨅ i, moduli i` is generated
by an odd natural number `L > 10000`. -/
theorem iInf_moduli_odd_strictCoveringSystem_gt_10000 {ι : Type*} [Finite ι]
    (residues : ι → ℤ) (moduli : ι → Ideal ℤ)
    (hC : Ideal.IsStrictCoveringSystem residues moduli)
    (hodd : ∀ i, ¬ moduli i ≤ Ideal.span {(2 : ℤ)}) :
    ∃ L : ℕ, 10000 < L ∧ Odd L ∧ (⨅ i : ι, moduli i) = Ideal.span {(L : ℤ)} := by
  rcases fc_odd_strictCoveringSystem_lcm_gt_10000 residues moduli hC hodd with
    ⟨_, e, _, n, hmod, _, _, hodd', _, _, hlcm⟩
  exact ⟨Finset.univ.lcm n, hlcm, odd_lcm_of_odd n hodd',
    iInf_moduli_eq_span_lcm e moduli n hmod⟩

/-- Equivalence between `Ideal.ErdosSelfridgeOddCoveringConjecture` and the existence of a
concrete finite odd covering family of `ℤ` with distinct moduli `> 1`. -/
theorem erdosSelfridgeOddCoveringConjecture_iff_exists_coversInt :
    Ideal.ErdosSelfridgeOddCoveringConjecture ↔
      ∃ (k : ℕ) (n : Fin k → ℕ) (a : Fin k → ℤ),
        (∀ i, 1 < n i) ∧ (∀ i, Odd (n i)) ∧ Function.Injective n ∧ CoversInt n a := by
  refine ⟨fun h ↦ ?_, fun ⟨k, n, a, hgt, hodd, hinj, hcov⟩ ↦
    erdosSelfridgeOddCoveringConjecture_of_coversInt n a hgt hodd hinj hcov⟩
  rcases Ideal.erdosSelfridgeOddCoveringConjecture_iff.mp h with ⟨_, residues, moduli, hC, hodd⟩
  rcases fc_concrete_of_strictCoveringSystem residues moduli hC hodd with
    ⟨k', _, a, n, _, _, hgt, hodd', hinj, hcov⟩
  exact ⟨k', n, a, hgt, hodd', hinj, hcov⟩

/-- Conditional consequence under `Ideal.ErdosSelfridgeOddCoveringConjecture`: any witness yields a
concrete odd covering family of `ℤ` with distinct moduli `> 1` and `10000 < Finset.univ.lcm n`. -/
theorem erdosSelfridgeOddCoveringConjecture_exists_lcm_gt_10000
    (h : Ideal.ErdosSelfridgeOddCoveringConjecture) :
    ∃ (k : ℕ) (a : Fin k → ℤ) (n : Fin k → ℕ),
      (∀ i, 1 < n i) ∧ (∀ i, Odd (n i)) ∧ Function.Injective n ∧
        CoversInt n a ∧ 10000 < Finset.univ.lcm n := by
  rcases Ideal.erdosSelfridgeOddCoveringConjecture_iff.mp h with ⟨_, residues, moduli, hC, hodd⟩
  exact exists_coversInt_lcm_gt_10000_of_isStrictCoveringSystem residues moduli hC hodd

end StrictCoveringSystemTransport

section CongruenceClassTransport

/-- Equivalence between `Int.CongruenceClass.CoversAllInt S` and `CoversInt` on `Fin S.length`. -/
theorem coversAllInt_iff_coversInt (S : List Int.CongruenceClass) :
    Int.CongruenceClass.CoversAllInt S ↔
      CoversInt (fun i : Fin S.length ↦ (S.get i).modulus)
        (fun i : Fin S.length ↦ (S.get i).residue) := by
  rw [Int.CongruenceClass.coversAllInt_iff, coversInt_iff]
  refine forall_congr' fun z ↦ exists_congr fun i ↦ ?_
  rw [Int.CongruenceClass.covers_iff, Int.modEq_iff_dvd, dvd_sub_comm]

/-- Bidirectional characterization of `Int.CongruenceClass.IsCoveringSystem S` via positive moduli
and `CoversInt`. -/
theorem congruenceClass_isCoveringSystem_iff (S : List Int.CongruenceClass) :
    Int.CongruenceClass.IsCoveringSystem S ↔
      (∀ i : Fin S.length, 0 < (S.get i).modulus) ∧
        CoversInt (fun i : Fin S.length ↦ (S.get i).modulus)
          (fun i : Fin S.length ↦ (S.get i).residue) := by
  rw [Int.CongruenceClass.isCoveringSystem_iff, coversAllInt_iff_coversInt]
  refine and_congr_left' ⟨fun h i ↦ h (S.get i) (List.get_mem S i), fun h c hc ↦ ?_⟩
  rcases List.mem_iff_get.mp hc with ⟨i, rfl⟩; exact h i

private lemma nodup_moduli_iff_injective (S : List Int.CongruenceClass) :
    (Int.CongruenceClass.moduli S).Nodup ↔
      Function.Injective (fun i : Fin S.length ↦ (S.get i).modulus) := by
  rw [Int.CongruenceClass.moduli_def, List.nodup_iff_injective_get]
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · have hij' : (S.map Int.CongruenceClass.modulus).get ⟨i.1, by simp⟩ =
        (S.map Int.CongruenceClass.modulus).get ⟨j.1, by simp⟩ := by simpa using hij
    exact Fin.ext (by simpa using congrArg Fin.val (h hij'))
  · have hij' : (S.get ⟨i.1, by simpa using i.2⟩).modulus =
        (S.get ⟨j.1, by simpa using j.2⟩).modulus := by simpa using hij
    exact Fin.ext (by simpa using congrArg Fin.val (h hij'))

/-- Bidirectional equivalence between `Ideal.IsStrictCoveringSystem` induced by a congruence-class
list `S : List Int.CongruenceClass` and `Int.CongruenceClass.IsCoveringSystem S` with distinct
moduli `> 1`. -/
theorem isStrictCoveringSystem_iff_congruenceClass (S : List Int.CongruenceClass) :
    Ideal.IsStrictCoveringSystem
        (fun i : Fin S.length ↦ (S.get i).residue)
        (fun i : Fin S.length ↦ Ideal.span {((S.get i).modulus : ℤ)}) ↔
      Int.CongruenceClass.IsCoveringSystem S ∧ (∀ c ∈ S, 1 < c.modulus) ∧
        (Int.CongruenceClass.moduli S).Nodup := by
  rw [nodup_moduli_iff_injective]
  refine ⟨fun hS ↦ ?_, fun ⟨hcovSys, hgt, hinj⟩ ↦ ?_⟩
  · have hgt : ∀ i : Fin S.length, 1 < (S.get i).modulus := fun i ↦ by
      have h0 : (S.get i).modulus ≠ 0 := fun h0 ↦ hS.isCoveringSystem.ne_bot i (by rw [h0]; simp)
      have h1 : (S.get i).modulus ≠ 1 := fun h1 ↦ hS.isCoveringSystem.ne_top i (by rw [h1]; simp)
      omega
    have hcov : CoversInt (fun i : Fin S.length ↦ (S.get i).modulus)
        (fun i : Fin S.length ↦ (S.get i).residue) :=
      coversInt_iff.mpr fun x ↦ by
        rcases hS.isCoveringSystem.covers x with ⟨i, hi⟩
        exact ⟨i, (mem_coset_iff_dvd _ _ _).mp hi⟩
    refine ⟨(congruenceClass_isCoveringSystem_iff S).mpr
      ⟨fun i ↦ lt_trans Nat.zero_lt_one (hgt i), hcov⟩, fun c hc ↦ ?_,
      fun i j hij ↦ hS.injective (by dsimp at hij ⊢; rw [hij])⟩
    rcases List.mem_iff_get.mp hc with ⟨i, rfl⟩; exact hgt i
  · rcases (congruenceClass_isCoveringSystem_iff S).mp hcovSys with ⟨_, hcov⟩
    exact isStrictCoveringSystem_of_coversInt
      (fun i ↦ hgt (S.get i) (List.get_mem S i)) hinj hcov

/-- Agreement of `Int.CongruenceClass.lcmModuli S` with `Finset.univ.lcm` over `Fin S.length`. -/
theorem lcmModuli_eq_finset_lcm (S : List Int.CongruenceClass) :
    Int.CongruenceClass.lcmModuli S =
      Finset.univ.lcm (fun i : Fin S.length ↦ (S.get i).modulus) := by
  apply Nat.dvd_antisymm
  · induction S with
    | nil => simp [Int.CongruenceClass.lcmModuli_nil]
    | cons c T ih =>
        rw [Int.CongruenceClass.lcmModuli_cons]
        exact Nat.lcm_dvd (Finset.dvd_lcm (Finset.mem_univ (0 : Fin (c :: T).length)))
          (dvd_trans ih (Finset.lcm_dvd fun i _ ↦ Finset.dvd_lcm (Finset.mem_univ i.succ)))
  · exact Finset.lcm_dvd fun i _ ↦ Int.CongruenceClass.dvd_lcmModuli (List.get_mem S i)

/-- Headline `10000 < lcm` exclusion transported to `Int.CongruenceClass.IsCoveringSystem`: any
odd covering system `S` with pairwise distinct moduli `> 1` satisfies
`10000 < Int.CongruenceClass.lcmModuli S`. -/
theorem odd_congruenceClass_lcmModuli_gt_10000 (S : List Int.CongruenceClass)
    (hcov : Int.CongruenceClass.IsCoveringSystem S)
    (hnodup : (Int.CongruenceClass.moduli S).Nodup)
    (hgt : ∀ c ∈ S, 1 < c.modulus) (hodd : ∀ c ∈ S, Odd c.modulus) :
    10000 < Int.CongruenceClass.lcmModuli S := by
  rw [lcmModuli_eq_finset_lcm]
  rcases (congruenceClass_isCoveringSystem_iff S).mp hcov with ⟨_, hcov'⟩
  exact odd_coversInt_lcm_gt_10000 _ _
    (fun i ↦ hgt _ (List.get_mem S i)) (fun i ↦ hodd _ (List.get_mem S i))
    ((nodup_moduli_iff_injective S).mp hnodup) hcov'

/-- Equivalence between `Ideal.ErdosSelfridgeOddCoveringConjecture` and the existence of an odd
`Int.CongruenceClass.IsCoveringSystem` with distinct moduli `> 1`. -/
theorem erdosSelfridgeOddCoveringConjecture_iff_congruenceClass :
    Ideal.ErdosSelfridgeOddCoveringConjecture ↔
      ∃ S : List Int.CongruenceClass,
        Int.CongruenceClass.IsCoveringSystem S ∧ (Int.CongruenceClass.moduli S).Nodup ∧
          ∀ c ∈ S, 1 < c.modulus ∧ Odd c.modulus := by
  rw [erdosSelfridgeOddCoveringConjecture_iff_exists_coversInt]
  refine ⟨fun ⟨k, n, a, hgt, hodd, hinj, hcov⟩ ↦ ?_, fun ⟨S, hcovSys, hnodup, hmod⟩ ↦ ?_⟩
  · let S : List Int.CongruenceClass := List.ofFn fun i : Fin k ↦ ⟨a i, n i⟩
    refine ⟨S, (congruenceClass_isCoveringSystem_iff S).mpr ⟨fun i ↦ ?_, coversInt_iff.mpr
      fun x ↦ ?_⟩, ?_, fun c hc ↦ ?_⟩
    · have hi : (S.get i).modulus = n ⟨i.1, by simpa [S] using i.2⟩ := by simp [S]
      exact hi ▸ lt_trans Nat.zero_lt_one (hgt _)
    · rcases coversInt_iff.mp hcov x with ⟨i, hi⟩
      exact ⟨Fin.cast (by simp [S]) i, by simpa [S] using hi⟩
    · rw [Int.CongruenceClass.moduli_def, List.map_ofFn]; exact List.nodup_ofFn.mpr hinj
    · rcases List.mem_ofFn.mp hc with ⟨i, rfl⟩; exact ⟨hgt i, hodd i⟩
  · rcases (congruenceClass_isCoveringSystem_iff S).mp hcovSys with ⟨_, hcov⟩
    exact ⟨S.length, fun i ↦ (S.get i).modulus, fun i ↦ (S.get i).residue,
      fun i ↦ (hmod _ (List.get_mem S i)).1, fun i ↦ (hmod _ (List.get_mem S i)).2,
      (nodup_moduli_iff_injective S).mp hnodup, hcov⟩

end CongruenceClassTransport

end Papers.arxiv_2607_25628
