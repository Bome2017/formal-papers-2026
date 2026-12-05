module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Andrews, Manosij Ghosh Dastidar,
   "The Partition Pairing Theorems I", arXiv:2608.22291, https://arxiv.org/abs/2608.22291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import Papers.arxiv_2608_22291.JointPairing

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Pairing-Rank Parity and Self-Conjugate Partitions

This module formalizes the generating-series identity and pairing-rank parity theorem equating
`E(n) - O(n)` with `(-1)^n \mathrm{sc}(n)`, where `E(n)` and `O(n)` count partitions of `n`
with even and odd pairing rank `ρ(λ) = r(λ) - s(λ)` and `\mathrm{sc}(n)` counts self-conjugate
partitions of `n`.

## Main declarations

- `rankParityDiffSeries`: signed pairing-rank difference series
  `∑_{n ≥ 0} (E(n) - O(n)) X^n ∈ R⟦X⟧`, with `_def`, `coeff_`, `constantCoeff_`, and `map_` API.
- `rankParityDiffSeries_eq_pairingKernel`, `rankParityDiffSeries_mul_tprod_even_odd`,
  `rankParityDiffSeries_mul_tprod_one_add`, `rankParityDiffSeries_mul_distinctsSeries`,
  `rankParityDiffSeries_eq_rescale_oddDistinctsSeries`, `rankParityDiffSeries_eq_tprod`:
  identification with `pairingKernel (-1) (-1)`, reciprocal product formulas against `(-q; q)_∞`
  and `distinctsSeries`, and expansion `∏_{j ≥ 1} (1 - q^{2j - 1})`.
- `selfConjugateEquivOddDistincts`, `selfConjugateCount_eq_card_oddDistincts`: canonical
  main-diagonal hook bijection between self-conjugate partitions of `n` and partitions of `n` into
  distinct odd parts.
- `selfConjugateSeries`, `selfConjugateSeries_eq_oddDistinctsSeries`,
  `selfConjugateSeries_eq_tprod`, `signedSelfConjugateSeries`,
  `signedSelfConjugateSeries_eq_rescale`, `signedSelfConjugateSeries_eq_tprod`,
  `signedSelfConjugateSeries_eq_rankParityDiffSeries`: generating functions for `\mathrm{sc}(n)`
  and `(-1)^n \mathrm{sc}(n)`.
- `evenPairingRankCount_sub_oddPairingRankCount`: main pairing-rank parity theorem
  `(E(n) : ℤ) - (O(n) : ℤ) = (-1)^n (\mathrm{sc}(n) : ℤ)`, together with concrete checks on
  `n = 0, 1, 2, 3, 4` and the partitions `(2, 2)`, `(3, 1)`, and `(4, 3, 1)`.

## Source correspondence

Formalizes Section "Pairing-rank parity and self-conjugate partitions" of
`main.tex` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2608_22291

/-! ### Signed Pairing-Rank Generating Series and Reciprocal Product Identity -/

/-- The signed pairing-rank difference generating series
`∑_{n ≥ 0} (E(n) - O(n)) X^n ∈ R⟦X⟧`. -/
@[expose] noncomputable def rankParityDiffSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (evenPairingRankCount n : R) - (oddPairingRankCount n : R)

/-- Definitional unfolding of `rankParityDiffSeries`. -/
theorem rankParityDiffSeries_def (R : Type*) [CommRing R] :
    rankParityDiffSeries R =
      PowerSeries.mk fun n ↦ (evenPairingRankCount n : R) - (oddPairingRankCount n : R) := rfl

/-- Coefficient extraction for `rankParityDiffSeries`. -/
@[simp, grind =]
theorem coeff_rankParityDiffSeries (R : Type*) [CommRing R] (n : ℕ) :
    (rankParityDiffSeries R).coeff n = (evenPairingRankCount n : R) - (oddPairingRankCount n : R) :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `rankParityDiffSeries R` is `1`. -/
@[simp]
theorem constantCoeff_rankParityDiffSeries (R : Type*) [CommRing R] :
    (rankParityDiffSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_rankParityDiffSeries]; simp

/-- Ring homomorphisms commute coefficientwise with `rankParityDiffSeries`. -/
@[simp]
theorem map_rankParityDiffSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (rankParityDiffSeries R) = rankParityDiffSeries S := by
  ext n; simp

/-- Over any commutative ring `R`, `rankParityDiffSeries R` equals `pairingKernel (-1 : R) (-1)`. -/
theorem rankParityDiffSeries_eq_pairingKernel (R : Type*) [CommRing R] :
    rankParityDiffSeries R = pairingKernel (-1 : R) (-1) := by
  ext n
  rw [coeff_rankParityDiffSeries, coeff_pairingKernel]
  have hcast := congrArg (Int.cast : ℤ → R) (evenPairingRankCount_sub_oddPairingRankCount_eq_sum n)
  push_cast at hcast
  rw [hcast]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [pairingIndex_def, pow_add]

/-- Split even/odd infinite-product reciprocal identity for `rankParityDiffSeries R`:
`rankParityDiffSeries R * ((-q^2; q^2)_∞ * (-q; q^2)_∞) = 1`. -/
theorem rankParityDiffSeries_mul_tprod_even_odd (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    rankParityDiffSeries R *
      ((∏' j : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * (j + 1)))) *
        (∏' j : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * j + 1)))) = 1 := by
  rw [rankParityDiffSeries_eq_pairingKernel]
  have h := pairingKernel_mul_qPochhammerInf (-1 : R) (-1)
  simpa only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add] using h

/-- Reciprocal `(-q; q)_∞` identity for `rankParityDiffSeries R` in `PowerSeries.WithPiTopology`:
`rankParityDiffSeries R * ∏_{j ≥ 0} (1 + X^{j + 1}) = 1`. -/
theorem rankParityDiffSeries_mul_tprod_one_add (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    rankParityDiffSeries R * (∏' j : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (j + 1))) = 1 := by
  rw [rankParityDiffSeries_eq_pairingKernel]
  have h := pairingKernel_self_mul_qPochhammerInf (-1 : R)
  simpa only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add] using h

/-- Over any commutative ring `R`, `rankParityDiffSeries R` is the reciprocal of
`Nat.Partition.distinctsSeries R`. -/
theorem rankParityDiffSeries_mul_distinctsSeries (R : Type*) [CommRing R] :
    rankParityDiffSeries R * Nat.Partition.distinctsSeries R = 1 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  rw [Nat.Partition.distinctsSeries_eq_tprod R]
  exact rankParityDiffSeries_mul_tprod_one_add R

/-- Over any commutative ring `R`, `rankParityDiffSeries R` equals the `q ↦ -q` rescaling of
`Nat.Partition.oddDistinctsSeries R`. -/
theorem rankParityDiffSeries_eq_rescale_oddDistinctsSeries (R : Type*) [CommRing R] :
    rankParityDiffSeries R = PowerSeries.rescale (-1) (Nat.Partition.oddDistinctsSeries R) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hmul :
      Nat.Partition.distinctsSeries R *
          PowerSeries.rescale (-1) (Nat.Partition.oddDistinctsSeries R) = 1 := by
    rw [Nat.Partition.distinctsSeries_eq_tprod R,
      (Nat.Partition.hasProd_one_sub_X_pow_odd R).tprod_eq.symm]
    exact PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd
  calc rankParityDiffSeries R
      = rankParityDiffSeries R * (Nat.Partition.distinctsSeries R *
          PowerSeries.rescale (-1) (Nat.Partition.oddDistinctsSeries R)) := by rw [hmul, mul_one]
    _ = (rankParityDiffSeries R * Nat.Partition.distinctsSeries R) *
          PowerSeries.rescale (-1) (Nat.Partition.oddDistinctsSeries R) := (mul_assoc _ _ _).symm
    _ = PowerSeries.rescale (-1) (Nat.Partition.oddDistinctsSeries R) := by
          rw [rankParityDiffSeries_mul_distinctsSeries, one_mul]

/-- Direct identification of `E(n) - O(n)` with signed counts of distinct odd-part partitions,
extracted from `rankParityDiffSeries_eq_rescale_oddDistinctsSeries`. -/
theorem evenPairingRankCount_sub_oddPairingRankCount_eq_oddDistincts (n : ℕ) :
    (evenPairingRankCount n : ℤ) - (oddPairingRankCount n : ℤ) =
      (-1 : ℤ) ^ n * ((Nat.Partition.oddDistincts n).card : ℤ) := by
  have h := congrArg (PowerSeries.coeff n) (rankParityDiffSeries_eq_rescale_oddDistinctsSeries ℤ)
  rwa [coeff_rankParityDiffSeries, PowerSeries.coeff_rescale,
    Nat.Partition.coeff_oddDistinctsSeries] at h

/-- Infinite product expansion `rankParityDiffSeries R = ∏_{j ≥ 0} (1 - X^{2j + 1})` in
`PowerSeries.WithPiTopology` over any Hausdorff commutative topological ring `R`. -/
theorem rankParityDiffSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    rankParityDiffSeries R = ∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * j + 1)) := by
  rw [rankParityDiffSeries_eq_rescale_oddDistinctsSeries,
    (Nat.Partition.hasProd_one_sub_X_pow_odd R).tprod_eq]

/-! ### Self-Conjugate Partitions and Distinct Odd Partitions -/

private theorem sigma_rec_snd_eq {n : ℕ}
    (s : Σ k : ℕ, {r : Nat.Partition k // r.IsSelfConjugate})
    (h : s.1 = n) {p : {r : Nat.Partition n // r.IsSelfConjugate}}
    (hs : s = ⟨n, p⟩) : h ▸ s.2 = p := by
  rcases s with ⟨m, q⟩
  dsimp only at h hs ⊢
  subst h
  exact eq_of_heq (Sigma.mk.inj hs).2

private theorem mk_sigma_rec_eq {n : ℕ}
    (s : Σ k : ℕ, {r : Nat.Partition k // r.IsSelfConjugate})
    (h : s.1 = n) :
    (⟨n, h ▸ s.2⟩ : Σ k : ℕ, {r : Nat.Partition k // r.IsSelfConjugate}) = s := by
  rcases s with ⟨m, q⟩
  dsimp only at h
  subst h
  rfl

private theorem odd_parts_toFinset_of_mem_oddDistincts {n : ℕ} {δ : Nat.Partition n}
    (hδ : δ ∈ Nat.Partition.oddDistincts n) : ∀ h ∈ δ.parts.toFinset, Odd h := by
  intro h hh
  rw [Multiset.mem_toFinset] at hh
  have hmem := Finset.mem_inter.mp hδ
  exact Nat.not_even_iff_odd.mp ((Finset.mem_filter.mp hmem.1).2 h hh)

private theorem sum_parts_toFinset_of_mem_oddDistincts {n : ℕ} {δ : Nat.Partition n}
    (hδ : δ ∈ Nat.Partition.oddDistincts n) : ∑ h ∈ δ.parts.toFinset, h = n := by
  have hnodup : δ.parts.Nodup := (Finset.mem_filter.mp (Finset.mem_inter.mp hδ).2).2
  rw [Finset.sum_eq_multiset_sum, Multiset.map_id', Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr hnodup, δ.parts_sum]

private theorem sum_mainDiagHooks_eq_of_isSelfConjugate {n : ℕ} {p : Nat.Partition n} :
    (YoungDiagram.ofPartition p).mainDiagHooks.val.sum = n := by
  have h := Nat.Partition.sum_mainDiagHooks_eq p
  rwa [Finset.sum_eq_multiset_sum, Multiset.map_id'] at h

private theorem mem_oddDistincts_of_odd_finset {n : ℕ} (S : Finset ℕ)
    (hS : ∀ h ∈ S, Odd h) (hsum : S.val.sum = n) :
    ({ parts := S.val
       parts_pos := fun ha ↦ Odd.pos (hS _ (Finset.mem_def.mpr ha))
       parts_sum := hsum } : Nat.Partition n) ∈ Nat.Partition.oddDistincts n := by
  refine Finset.mem_inter.mpr ⟨?_, ?_⟩
  · simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
      true_and]
    intro a ha
    exact Nat.not_even_iff_odd.mpr (hS a (Finset.mem_def.mpr ha))
  · simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact S.nodup

private def selfConjugateToOddDistincts (n : ℕ)
    (p : {p : Nat.Partition n // p.IsSelfConjugate}) : ↥(Nat.Partition.oddDistincts n) :=
  let y := Nat.Partition.selfConjugateEquivOddFinset ⟨n, p⟩
  ⟨{ parts := y.1.val
     parts_pos := fun ha ↦ Odd.pos (y.2 _ (Finset.mem_def.mpr ha))
     parts_sum := sum_mainDiagHooks_eq_of_isSelfConjugate },
   mem_oddDistincts_of_odd_finset y.1 y.2 sum_mainDiagHooks_eq_of_isSelfConjugate⟩

private def oddDistinctsToOddFinset {n : ℕ} (δ : ↥(Nat.Partition.oddDistincts n)) :
    {S : Finset ℕ // ∀ h ∈ S, Odd h} :=
  ⟨δ.1.parts.toFinset, odd_parts_toFinset_of_mem_oddDistincts δ.2⟩

private theorem selfConjugateEquivOddFinset_symm_fst_oddDistincts {n : ℕ}
    (δ : ↥(Nat.Partition.oddDistincts n)) :
    (Nat.Partition.selfConjugateEquivOddFinset.symm (oddDistinctsToOddFinset δ)).1 = n := by
  rw [Nat.Partition.selfConjugateEquivOddFinset_symm_fst,
    YoungDiagram.card_ofMainDiagHooks (oddDistinctsToOddFinset δ).2]
  exact sum_parts_toFinset_of_mem_oddDistincts δ.2

private def oddDistinctsToSelfConjugate (n : ℕ) (δ : ↥(Nat.Partition.oddDistincts n)) :
    {p : Nat.Partition n // p.IsSelfConjugate} :=
  (selfConjugateEquivOddFinset_symm_fst_oddDistincts δ) ▸
    (Nat.Partition.selfConjugateEquivOddFinset.symm (oddDistinctsToOddFinset δ)).2

private theorem oddDistinctsToSelfConjugate_apply (n : ℕ)
    (δ : ↥(Nat.Partition.oddDistincts n)) :
    oddDistinctsToSelfConjugate n δ =
      (selfConjugateEquivOddFinset_symm_fst_oddDistincts δ) ▸
        (Nat.Partition.selfConjugateEquivOddFinset.symm (oddDistinctsToOddFinset δ)).2 :=
  rfl

private theorem selfConjugateToOddDistincts_apply (n : ℕ)
    (p : {p : Nat.Partition n // p.IsSelfConjugate}) :
    selfConjugateToOddDistincts n p =
      let y := Nat.Partition.selfConjugateEquivOddFinset ⟨n, p⟩
      ⟨{ parts := y.1.val
         parts_pos := fun ha ↦ Odd.pos (y.2 _ (Finset.mem_def.mpr ha))
         parts_sum := sum_mainDiagHooks_eq_of_isSelfConjugate },
       mem_oddDistincts_of_odd_finset y.1 y.2 sum_mainDiagHooks_eq_of_isSelfConjugate⟩ :=
  rfl

private theorem oddDistinctsToOddFinset_selfConjugateToOddDistincts (n : ℕ)
    (p : {p : Nat.Partition n // p.IsSelfConjugate}) :
    oddDistinctsToOddFinset (selfConjugateToOddDistincts n p) =
      Nat.Partition.selfConjugateEquivOddFinset ⟨n, p⟩ := by
  refine Subtype.ext (Finset.ext fun a ↦ ?_)
  rw [oddDistinctsToOddFinset, selfConjugateToOddDistincts_apply]
  simp only [Multiset.mem_toFinset, Finset.mem_val]

/-- Canonical main-diagonal hook bijection between self-conjugate partitions of `n` and
partitions of `n` into distinct odd parts. -/
def selfConjugateEquivOddDistincts (n : ℕ) :
    {p : Nat.Partition n // p.IsSelfConjugate} ≃ ↥(Nat.Partition.oddDistincts n) where
  toFun := selfConjugateToOddDistincts n
  invFun := oddDistinctsToSelfConjugate n
  left_inv p := by
    rw [oddDistinctsToSelfConjugate_apply]
    have hinv : Nat.Partition.selfConjugateEquivOddFinset.symm
        (oddDistinctsToOddFinset (selfConjugateToOddDistincts n p)) = ⟨n, p⟩ := by
      rw [oddDistinctsToOddFinset_selfConjugateToOddDistincts]
      exact Nat.Partition.selfConjugateEquivOddFinset.left_inv ⟨n, p⟩
    exact sigma_rec_snd_eq
      (Nat.Partition.selfConjugateEquivOddFinset.symm
        (oddDistinctsToOddFinset (selfConjugateToOddDistincts n p)))
      (selfConjugateEquivOddFinset_symm_fst_oddDistincts
        (selfConjugateToOddDistincts n p)) hinv
  right_inv δ := by
    rw [selfConjugateToOddDistincts_apply]
    have hsig :
        (⟨n, oddDistinctsToSelfConjugate n δ⟩ :
          Σ k : ℕ, {r : Nat.Partition k // r.IsSelfConjugate}) =
        Nat.Partition.selfConjugateEquivOddFinset.symm (oddDistinctsToOddFinset δ) := by
      rw [oddDistinctsToSelfConjugate_apply]
      exact mk_sigma_rec_eq
        (Nat.Partition.selfConjugateEquivOddFinset.symm (oddDistinctsToOddFinset δ))
        (selfConjugateEquivOddFinset_symm_fst_oddDistincts δ)
    have happ :
        Nat.Partition.selfConjugateEquivOddFinset ⟨n, oddDistinctsToSelfConjugate n δ⟩ =
          oddDistinctsToOddFinset δ := by
      rw [hsig]
      exact Nat.Partition.selfConjugateEquivOddFinset.right_inv (oddDistinctsToOddFinset δ)
    have hnodup : δ.1.parts.Nodup :=
      (Finset.mem_filter.mp (Finset.mem_inter.mp δ.2).2).2
    refine Subtype.ext (Nat.Partition.ext ?_)
    change (Nat.Partition.selfConjugateEquivOddFinset
      ⟨n, oddDistinctsToSelfConjugate n δ⟩).1.val = δ.1.parts
    rw [happ]
    change δ.1.parts.toFinset.val = δ.1.parts
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]

/-- The parts multiset of `selfConjugateEquivOddDistincts n p` consists of the main-diagonal hook
lengths of `YoungDiagram.ofPartition p.1`. -/
@[simp]
theorem selfConjugateEquivOddDistincts_apply_parts (n : ℕ)
    (p : {p : Nat.Partition n // p.IsSelfConjugate}) :
    (selfConjugateEquivOddDistincts n p).1.parts =
      (YoungDiagram.ofPartition p.1).mainDiagHooks.val := by
  change (Nat.Partition.selfConjugateEquivOddFinset ⟨n, p⟩).1.val =
    (YoungDiagram.ofPartition p.1).mainDiagHooks.val
  rw [Nat.Partition.selfConjugateEquivOddFinset_apply]

/-- The main-diagonal hook finset of `(selfConjugateEquivOddDistincts n).symm δ` equals
`δ.1.parts.toFinset`. -/
@[simp]
theorem mainDiagHooks_selfConjugateEquivOddDistincts_symm (n : ℕ)
    (δ : ↥(Nat.Partition.oddDistincts n)) :
    (YoungDiagram.ofPartition ((selfConjugateEquivOddDistincts n).symm δ).1).mainDiagHooks =
      δ.1.parts.toFinset := by
  have h := congrArg (fun x : ↥(Nat.Partition.oddDistincts n) ↦ x.1.parts.toFinset)
    ((selfConjugateEquivOddDistincts n).apply_symm_apply δ)
  rw [selfConjugateEquivOddDistincts_apply_parts] at h
  simpa using h

/-- Self-conjugate partitions of `n` are equinumerous with partitions of `n` into distinct odd
parts. -/
theorem selfConjugateCount_eq_card_oddDistincts (n : ℕ) :
    selfConjugateCount n = (Nat.Partition.oddDistincts n).card := by
  rw [selfConjugateCount_def, ← Fintype.card_subtype,
    Fintype.card_congr (selfConjugateEquivOddDistincts n), Fintype.card_coe]

/-! ### Self-Conjugate Generating Series and the Pairing-Rank Parity Theorem -/

/-- Ordinary generating series `∑_{n ≥ 0} \mathrm{sc}(n) X^n ∈ R⟦X⟧` of self-conjugate
partitions. -/
@[expose] noncomputable def selfConjugateSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (selfConjugateCount n : R)

/-- Definitional unfolding of `selfConjugateSeries`. -/
theorem selfConjugateSeries_def (R : Type*) [Semiring R] :
    selfConjugateSeries R = PowerSeries.mk fun n ↦ (selfConjugateCount n : R) := rfl

/-- Coefficient extraction for `selfConjugateSeries`. -/
@[simp, grind =]
theorem coeff_selfConjugateSeries (R : Type*) [Semiring R] (n : ℕ) :
    (selfConjugateSeries R).coeff n = (selfConjugateCount n : R) :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `selfConjugateSeries R` is `1`. -/
@[simp]
theorem constantCoeff_selfConjugateSeries (R : Type*) [Semiring R] :
    (selfConjugateSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_selfConjugateSeries]; simp

/-- Ring homomorphisms commute coefficientwise with `selfConjugateSeries`. -/
@[simp]
theorem map_selfConjugateSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    PowerSeries.map φ (selfConjugateSeries R) = selfConjugateSeries S := by
  ext n; simp

/-- `selfConjugateSeries R` coincides with `Nat.Partition.oddDistinctsSeries R`. -/
theorem selfConjugateSeries_eq_oddDistinctsSeries (R : Type*) [Semiring R] :
    selfConjugateSeries R = Nat.Partition.oddDistinctsSeries R := by
  ext n; simp [selfConjugateCount_eq_card_oddDistincts]

/-- Infinite product convergence `HasProd (fun n ↦ 1 + X^{2n + 1}) (selfConjugateSeries R)`. -/
theorem hasProd_selfConjugateSeries (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun n : ℕ ↦ (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) (selfConjugateSeries R) := by
  rw [selfConjugateSeries_eq_oddDistinctsSeries]
  exact Nat.Partition.hasProd_oddDistinctsSeries R

/-- Infinite product identity `selfConjugateSeries R = ∏_{n ≥ 0} (1 + X^{2n + 1})`. -/
theorem selfConjugateSeries_eq_tprod (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [T2Space R] :
    selfConjugateSeries R = ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1)) := by
  rw [selfConjugateSeries_eq_oddDistinctsSeries, Nat.Partition.oddDistinctsSeries_eq_tprod]

/-- Signed generating series `∑_{n ≥ 0} (-1)^n \mathrm{sc}(n) X^n ∈ R⟦X⟧`. -/
@[expose] noncomputable def signedSelfConjugateSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (-1 : R) ^ n * (selfConjugateCount n : R)

/-- Definitional unfolding of `signedSelfConjugateSeries`. -/
theorem signedSelfConjugateSeries_def (R : Type*) [CommRing R] :
    signedSelfConjugateSeries R =
      PowerSeries.mk fun n ↦ (-1 : R) ^ n * (selfConjugateCount n : R) := rfl

/-- Coefficient extraction for `signedSelfConjugateSeries`. -/
@[simp, grind =]
theorem coeff_signedSelfConjugateSeries (R : Type*) [CommRing R] (n : ℕ) :
    (signedSelfConjugateSeries R).coeff n = (-1 : R) ^ n * (selfConjugateCount n : R) :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `signedSelfConjugateSeries R` is `1`. -/
@[simp]
theorem constantCoeff_signedSelfConjugateSeries (R : Type*) [CommRing R] :
    (signedSelfConjugateSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_signedSelfConjugateSeries]; simp

/-- Ring homomorphisms commute coefficientwise with `signedSelfConjugateSeries`. -/
@[simp]
theorem map_signedSelfConjugateSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (signedSelfConjugateSeries R) = signedSelfConjugateSeries S := by
  ext n; simp

/-- Rescaling identity `signedSelfConjugateSeries R = PowerSeries.rescale (-1)
(selfConjugateSeries R)`. -/
theorem signedSelfConjugateSeries_eq_rescale (R : Type*) [CommRing R] :
    signedSelfConjugateSeries R = PowerSeries.rescale (-1) (selfConjugateSeries R) := by
  ext n; rw [coeff_signedSelfConjugateSeries, PowerSeries.coeff_rescale, coeff_selfConjugateSeries]

/-- Infinite product convergence `HasProd (fun n ↦ 1 - X^{2n + 1})
(signedSelfConjugateSeries R)`. -/
theorem hasProd_signedSelfConjugateSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun n : ℕ ↦ (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1)))
      (signedSelfConjugateSeries R) := by
  rw [signedSelfConjugateSeries_eq_rescale, selfConjugateSeries_eq_oddDistinctsSeries]
  exact Nat.Partition.hasProd_one_sub_X_pow_odd R

/-- Infinite product identity `signedSelfConjugateSeries R = ∏_{n ≥ 0} (1 - X^{2n + 1})`. -/
theorem signedSelfConjugateSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    signedSelfConjugateSeries R = ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1)) :=
  (hasProd_signedSelfConjugateSeries R).tprod_eq.symm

/-- Generating-series identity equating the signed self-conjugate series
`∑_{n ≥ 0} (-1)^n \mathrm{sc}(n) X^n` with `rankParityDiffSeries R`. -/
theorem signedSelfConjugateSeries_eq_rankParityDiffSeries (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (-1 : R) ^ n * (selfConjugateCount n : R)) =
      rankParityDiffSeries R := by
  change signedSelfConjugateSeries R = rankParityDiffSeries R
  rw [signedSelfConjugateSeries_eq_rescale, selfConjugateSeries_eq_oddDistinctsSeries,
    rankParityDiffSeries_eq_rescale_oddDistinctsSeries]

/-- **Pairing-rank parity theorem**: for every `n : ℕ`,
`(E(n) : ℤ) - (O(n) : ℤ) = (-1 : ℤ) ^ n * (\mathrm{sc}(n) : ℤ)`. -/
theorem evenPairingRankCount_sub_oddPairingRankCount (n : ℕ) :
    (evenPairingRankCount n : ℤ) - (oddPairingRankCount n : ℤ) =
      (-1 : ℤ) ^ n * (selfConjugateCount n : ℤ) := by
  have h := congrArg (PowerSeries.coeff n) (signedSelfConjugateSeries_eq_rankParityDiffSeries ℤ)
  rw [PowerSeries.coeff_mk, coeff_rankParityDiffSeries] at h
  exact h.symm

/-! ### Benchmark Evaluations and Consistency Checks -/

private theorem mem_oddDistincts_iff_parts_odd_nodup {n : ℕ} {p : Nat.Partition n} :
    p ∈ Nat.Partition.oddDistincts n ↔ (∀ a ∈ p.parts, Odd a) ∧ p.parts.Nodup := by
  simp only [Nat.Partition.oddDistincts, Nat.Partition.odds, Nat.Partition.restricted,
    Nat.Partition.distincts, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.not_even_iff_odd]

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

/-- Exact evaluation `\mathrm{sc}(2) = 0`. -/
theorem selfConjugateCount_two : selfConjugateCount 2 = 0 := by
  rw [selfConjugateCount_eq_card_oddDistincts, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨hodd, hnodup⟩ := mem_oddDistincts_iff_parts_odd_nodup.mp hp
  have hsub : p.parts.toFinset ⊆ {1} := by
    intro a ha
    rw [Multiset.mem_toFinset] at ha
    have hle := p.le_of_mem_parts ha
    obtain ⟨k, rfl⟩ := hodd a ha
    rw [Finset.mem_singleton]
    omega
  have hsum : p.parts.sum = ∑ a ∈ p.parts.toFinset, a := by
    rw [Finset.sum_eq_multiset_sum, Multiset.map_id', Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hnodup]
  have hle : ∑ a ∈ p.parts.toFinset, a ≤ ∑ a ∈ ({1} : Finset ℕ), a :=
    Finset.sum_le_sum_of_subset hsub
  rw [← hsum, p.parts_sum, Finset.sum_singleton] at hle
  omega

/-- Exact evaluation `\mathrm{sc}(3) = 1`. -/
theorem selfConjugateCount_three : selfConjugateCount 3 = 1 := by
  rw [selfConjugateCount_eq_card_oddDistincts]
  have heq : Nat.Partition.oddDistincts 3 = {Nat.Partition.indiscrete 3} := by
    ext p
    rw [mem_oddDistincts_iff_parts_odd_nodup, Finset.mem_singleton]
    constructor
    · rintro ⟨hodd, hnodup⟩
      have hsub : p.parts.toFinset ⊆ {1, 3} := by
        intro a ha
        rw [Multiset.mem_toFinset] at ha
        have hle := p.le_of_mem_parts ha
        obtain ⟨k, rfl⟩ := hodd a ha
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hsum : p.parts.sum = ∑ a ∈ p.parts.toFinset, a := by
        rw [Finset.sum_eq_multiset_sum, Multiset.map_id', Multiset.toFinset_val,
          Multiset.dedup_eq_self.mpr hnodup]
      by_cases h3 : 3 ∈ p.parts
      · have hto : p.parts.toFinset = {3} := by
          refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Multiset.mem_toFinset.mpr h3, ?_⟩
          intro b hb
          by_contra hb3
          have hsub13 := hsub hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsub13
          have hb1 : b = 1 := hsub13.resolve_right hb3
          subst hb1
          have hpair : ({1, 3} : Finset ℕ) ⊆ p.parts.toFinset := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> [exact hb; exact Multiset.mem_toFinset.mpr h3]
          have hge : ∑ a ∈ ({1, 3} : Finset ℕ), a ≤ ∑ a ∈ p.parts.toFinset, a :=
            Finset.sum_le_sum_of_subset hpair
          rw [← hsum, p.parts_sum] at hge
          norm_num at hge
        have hparts : p.parts = {3} := by
          rw [← Multiset.dedup_eq_self.mpr hnodup, ← Multiset.toFinset_val, hto]; rfl
        exact Nat.Partition.ext (hparts.trans (Nat.Partition.indiscrete_parts (by decide)).symm)
      · have hsub1 : p.parts.toFinset ⊆ {1} := fun a ha ↦ by
          have := hsub ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          exact this.resolve_right fun h ↦ h3 (Multiset.mem_toFinset.mp (h ▸ ha))
        have hle : ∑ a ∈ p.parts.toFinset, a ≤ ∑ a ∈ ({1} : Finset ℕ), a :=
          Finset.sum_le_sum_of_subset hsub1
        rw [← hsum, p.parts_sum, Finset.sum_singleton] at hle
        omega
    · rintro rfl
      refine ⟨fun a ha ↦ ?_, by simp [Nat.Partition.indiscrete_parts]⟩
      rw [Nat.Partition.indiscrete_parts (by decide), Multiset.mem_singleton] at ha
      subst ha; decide
  rw [heq, Finset.card_singleton]

/-- Exact evaluation `\mathrm{sc}(4) = 1`. -/
theorem selfConjugateCount_four : selfConjugateCount 4 = 1 := by
  rw [selfConjugateCount_eq_card_oddDistincts]
  have heq : Nat.Partition.oddDistincts 4 = {partition31} := by
    ext p
    rw [mem_oddDistincts_iff_parts_odd_nodup, Finset.mem_singleton]
    constructor
    · rintro ⟨hodd, hnodup⟩
      have hsub : p.parts.toFinset ⊆ {1, 3} := by
        intro a ha
        rw [Multiset.mem_toFinset] at ha
        have hle := p.le_of_mem_parts ha
        obtain ⟨k, rfl⟩ := hodd a ha
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hsum : p.parts.sum = ∑ a ∈ p.parts.toFinset, a := by
        rw [Finset.sum_eq_multiset_sum, Multiset.map_id', Multiset.toFinset_val,
          Multiset.dedup_eq_self.mpr hnodup]
      have hto : p.parts.toFinset = {1, 3} := by
        refine Finset.eq_of_subset_of_card_le hsub ?_
        by_contra! hlt
        have h13 : (({1, 3} : Finset ℕ).card) = 2 := by decide
        rw [h13] at hlt
        have hle1 : p.parts.toFinset.card ≤ 1 := by omega
        have hsum_le : ∑ a ∈ p.parts.toFinset, a ≤ 3 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
          · rw [Finset.card_eq_zero.mp h0]; simp
          · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
            rw [ha, Finset.sum_singleton]
            have ha' := hsub (ha ▸ Finset.mem_singleton_self a)
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
            rcases ha' with rfl | rfl <;> omega
        rw [← hsum, p.parts_sum] at hsum_le
        omega
      have hparts : p.parts = {3, 1} := by
        rw [← Multiset.dedup_eq_self.mpr hnodup, ← Multiset.toFinset_val, hto]
        have hfin : ({1, 3} : Finset ℕ).val = ({3, 1} : Multiset ℕ) := by decide
        exact hfin
      exact Nat.Partition.ext (hparts.trans partition31_parts.symm)
    · rintro rfl
      refine ⟨fun a ha ↦ ?_, by rw [partition31_parts]; decide⟩
      rw [partition31_parts, Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> decide
  rw [heq, Finset.card_singleton]

private theorem card_partition_three : Fintype.card (Nat.Partition 3) = 3 := by
  rw [← Finset.card_univ,
    ← Finset.card_image_of_injective Finset.univ (Nat.Partition.sort_parts_injective (n := 3))]
  have himg :
      (Finset.univ : Finset (Nat.Partition 3)).image (fun μ ↦ μ.parts.sort (· ≥ ·)) =
        {[3], [2, 1], [1, 1, 1]} := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨μ, rfl⟩
      have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
      have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦
        μ.parts_pos (by simpa using hx)
      have hsum : (μ.parts.sort (· ≥ ·)).sum = 3 := Nat.Partition.sum_sort_parts μ
      generalize μ.parts.sort (· ≥ ·) = l at hs hp hsum ⊢
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp_all <;> omega
    · rintro (rfl | rfl | rfl)
      · refine ⟨Nat.Partition.indiscrete 3, ?_⟩
        rw [Nat.Partition.indiscrete_parts (by decide)]
        exact sort_coe_of_pairwise (by decide)
      · exact ⟨⟨([2, 1] : List ℕ), fun ha ↦ by simp at ha; omega, by simp⟩,
          sort_coe_of_pairwise (by decide)⟩
      · exact ⟨⟨([1, 1, 1] : List ℕ), fun ha ↦ by simp at ha; omega, by simp⟩,
          sort_coe_of_pairwise (by decide)⟩
  rw [himg]; decide

/-- Consistency benchmarks for `thm:rank-parity` on `n = 0, 1, 2, 3, 4` and on the concrete
partitions `partition22 = (2, 2)`, `partition31 = (3, 1)`, and `partition431 = (4, 3, 1)`. -/
theorem rankParity_benchmarks :
    (evenPairingRankCount 0 = 1 ∧ oddPairingRankCount 0 = 0 ∧ selfConjugateCount 0 = 1) ∧
    (evenPairingRankCount 1 = 0 ∧ oddPairingRankCount 1 = 1 ∧ selfConjugateCount 1 = 1) ∧
    (selfConjugateCount 2 = 0 ∧
      (evenPairingRankCount 2 : ℤ) - (oddPairingRankCount 2 : ℤ) = 0) ∧
    (evenPairingRankCount 3 = 1 ∧ oddPairingRankCount 3 = 2 ∧ selfConjugateCount 3 = 1 ∧
      (evenPairingRankCount 3 : ℤ) - (oddPairingRankCount 3 : ℤ) = -1) ∧
    (selfConjugateCount 4 = 1 ∧
      (evenPairingRankCount 4 : ℤ) - (oddPairingRankCount 4 : ℤ) = 1) ∧
    (∃ (h22 : partition22.IsSelfConjugate) (h31 : partition31 ∈ Nat.Partition.oddDistincts 4),
      selfConjugateEquivOddDistincts 4 ⟨partition22, h22⟩ = ⟨partition31, h31⟩) ∧
    Even (pairingRank partition431) := by
  have h1odd : Odd (pairingRank (Nat.Partition.indiscrete 1)) := by
    have hunp : unpairedFinset (Nat.Partition.indiscrete 1) = {1} := by
      ext a
      rw [mem_unpairedFinset_iff, Nat.Partition.indiscrete_parts (by decide)]
      rcases eq_or_ne a 1 with rfl | hne
      · simp
      · simp [hne]
    have hlist : unpairedPartsList (Nat.Partition.indiscrete 1) = [1] := by
      rw [unpairedPartsList_def, hunp, Finset.sort_singleton]
    have hR : pairingR (Nat.Partition.indiscrete 1) = 0 := by
      rw [pairingR_eq_zero_iff, Nat.Partition.distincts, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp⟩
    have hS : pairingS (Nat.Partition.indiscrete 1) = 1 := by
      rw [pairingS_def, hlist]; decide
    rw [pairingRank_def, hR, hS]
    decide
  have hE1 : evenPairingRankCount 1 = 0 := by
    rw [evenPairingRankCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    rw [Subsingleton.elim p (Nat.Partition.indiscrete 1)] at hp
    exact Int.not_even_iff_odd.mpr h1odd hp
  have hO1 : oddPairingRankCount 1 = 1 := by
    have hsum := evenPairingRankCount_add_oddPairingRankCount 1
    rw [hE1, zero_add, Fintype.card_unique] at hsum
    exact hsum
  have hdiff2 : (evenPairingRankCount 2 : ℤ) - (oddPairingRankCount 2 : ℤ) = 0 := by
    rw [evenPairingRankCount_sub_oddPairingRankCount, selfConjugateCount_two]; simp
  have hdiff3 : (evenPairingRankCount 3 : ℤ) - (oddPairingRankCount 3 : ℤ) = -1 := by
    rw [evenPairingRankCount_sub_oddPairingRankCount, selfConjugateCount_three]; simp
  have hsum3 : evenPairingRankCount 3 + oddPairingRankCount 3 = 3 := by
    rw [evenPairingRankCount_add_oddPairingRankCount, card_partition_three]
  have hE3 : evenPairingRankCount 3 = 1 := by omega
  have hO3 : oddPairingRankCount 3 = 2 := by omega
  have hdiff4 : (evenPairingRankCount 4 : ℤ) - (oddPairingRankCount 4 : ℤ) = 1 := by
    rw [evenPairingRankCount_sub_oddPairingRankCount, selfConjugateCount_four]; simp
  have hsort22 : partition22.parts.sort (· ≥ ·) = [2, 2] := by
    rw [partition22_parts, show ({2, 2} : Multiset ℕ) = ([2, 2] : List ℕ) by decide]
    exact sort_coe_of_pairwise (by decide)
  have h22 : partition22.IsSelfConjugate := by
    rw [Nat.Partition.isSelfConjugate_iff_ofPartition, YoungDiagram.isSelfConjugate_iff,
      YoungDiagram.ext_iff, Finset.ext_iff]
    intro ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose]
    dsimp only [Prod.swap]
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition, hsort22]
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp
  have h31 : partition31 ∈ Nat.Partition.oddDistincts 4 := by
    rw [mem_oddDistincts_iff_parts_odd_nodup, partition31_parts]
    refine ⟨fun a ha ↦ ?_, by decide⟩
    rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> decide
  have hbij : selfConjugateEquivOddDistincts 4 ⟨partition22, h22⟩ = ⟨partition31, h31⟩ := by
    refine Subtype.ext (Nat.Partition.ext ?_)
    rw [selfConjugateEquivOddDistincts_apply_parts]
    set μ := YoungDiagram.ofPartition partition22
    have hsc : μ.IsSelfConjugate := Nat.Partition.isSelfConjugate_iff_ofPartition.mp h22
    have hrow0 : μ.rowLen 0 = 2 := by
      rw [YoungDiagram.rowLen_ofPartition, hsort22]; rfl
    have hrow1 : μ.rowLen 1 = 2 := by
      rw [YoungDiagram.rowLen_ofPartition, hsort22]; rfl
    have hrow2 : μ.rowLen 2 = 0 := by
      rw [YoungDiagram.rowLen_ofPartition, hsort22]; rfl
    have hdur : μ.durfee = 2 := by
      refine le_antisymm ?_ ?_
      · rw [← not_lt, YoungDiagram.lt_durfee_iff, YoungDiagram.mem_iff_lt_rowLen, hrow2]
        omega
      · rw [YoungDiagram.le_durfee_iff_subset]
        intro i hi j hj
        rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition, hsort22]
        rcases i with _ | _ | _ <;> rcases j with _ | _ | _ <;> simp at hi hj ⊢
    have hhook0 : μ.mainDiagHook 0 = 3 := by
      rw [hsc.mainDiagHook_eq_two_mul_frobeniusArm_add_one,
        YoungDiagram.frobeniusArm_eq_rowLen_sub, hrow0]
    have hhook1 : μ.mainDiagHook 1 = 1 := by
      rw [hsc.mainDiagHook_eq_two_mul_frobeniusArm_add_one,
        YoungDiagram.frobeniusArm_eq_rowLen_sub, hrow1]
    have hmd : μ.mainDiagHooks = {3, 1} := by
      rw [YoungDiagram.mainDiagHooks_def, hdur,
        show Finset.range 2 = {0, 1} from by decide,
        Finset.image_insert, Finset.image_singleton, hhook0, hhook1]
    rw [hmd, partition31_parts]
    decide
  have h431 : Even (pairingRank partition431) := by
    rw [partition431_stats.2.2.2.2.2.2.2.2.2.1]
    exact ⟨-1, rfl⟩
  exact ⟨⟨evenPairingRankCount_zero, oddPairingRankCount_zero, selfConjugateCount_zero⟩,
    ⟨hE1, hO1, selfConjugateCount_one⟩, ⟨selfConjugateCount_two, hdiff2⟩,
    ⟨hE3, hO3, selfConjugateCount_three, hdiff3⟩, ⟨selfConjugateCount_four, hdiff4⟩,
    ⟨h22, h31, hbij⟩, h431⟩

end Papers.arxiv_2608_22291
