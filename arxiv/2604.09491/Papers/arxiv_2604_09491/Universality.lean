module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Roldan, "Graph Energy Maximisation
   for Integral Circulant Graphs of Order $n = p^2q^3$", arXiv:2604.09491,
   https://arxiv.org/abs/2604.09491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.IntegralCirculantSpectrum
public import Papers.arxiv_2604_09491.Defs

import Papers.arxiv_2604_09491.ClosedFormEnergy
import Papers.arxiv_2604_09491.KroneckerFactorisation
import Papers.arxiv_2604_09491.UniversalityCert1
import Papers.arxiv_2604_09491.UniversalityCert2

/-!
# Unconditional Proof of Conjecture 1.3 (`conj:universal`) and Sharpness Witness

This module proves Conjecture 1.3 (`conj:universal`) of `arXiv:2604.09491` unconditionally under
standard Lean axioms: for every pair of distinct odd primes `(p, q)`, `dStar p q` is the unique
integral circulant energy maximizer at order `n = p^2 q^3`.

It also proves the `(p, q) = (3, 2)` sharpness witness (`n = 72`), showing that
`{1, 2, 4, 9, 18, 24, 36}` ties `dStar 3 2` at energy `286`, so the oddness condition on both
primes in Conjecture 1.3 cannot be omitted.

## Main declarations

* `Papers.arxiv_2604_09491.icgIntEnergy_lt_dStar_of_odd_primes`: strict integer-energy
  dominance over every nonempty proper-divisor subset `D' ≠ dStarFinset p q`.
* `Papers.arxiv_2604_09491.universality`: unconditional proof of the universality conjecture
  (`conj:universal`).
* `Papers.arxiv_2604_09491.not_isUniqueIcgEnergyMaximizer_three_two`: sharpness tie witness at
  `(p, q) = (3, 2)` (`E = 286`).

## Source correspondence

`icg_p2q3_arxiv__1_.tex` (`arXiv:2604.09491`):
* `\label{conj:universal}`: `universality` (promoted from conjecture to unconditional theorem).

## Formalization Notes

None in this module (see `Computation.lean` for the Proposition 1.4 count erratum).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2604_09491

private lemma maskToFinset_subset_properExpPairs (m : ℕ) :
    maskToFinset m ⊆ properExpPairs := by
  intro x hx
  rw [maskToFinset_def, Finset.mem_image] at hx
  rcases hx with ⟨i, _, rfl⟩
  exact expPairArr_mem_properExpPairs i

private lemma odd_prime_ge_three_and_mod_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    3 ≤ p ∧ p % 2 = 1 := by
  have htwo := hp.two_le
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact absurd rfl hp2
  · exact ⟨by omega, hodd⟩

private lemma cone_cell_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (isCone1 : Bool)
    (items : ℕ → CellSums)
    (hitems : ∀ i : Fin 11, items i.val = itemCell isCone1 (expPairC i) (expPairF i))
    {m : ℕ} (hm_lt : m < 2048) (u v : ℕ)
    (hp_eq : (p : ℤ) = if isCone1 then 3 + (u : ℤ) else 5 + u + v)
    (hq_eq : (q : ℤ) = if isCone1 then 5 + (u : ℤ) + v else 3 + u)
    (a : Fin 3) (b : Fin 4) :
    ((p ^ (2 - a.val)).totient : ℤ) * ((q ^ (3 - b.val)).totient : ℤ) *
        |∑ x ∈ maskToFinset m, pRamFactor p a.val x.1 * qRamFactor q b.val x.2| =
      |((leafAcc items 11 m CellSums.zero).at a.val b.val).eval u v| := by
  have htot_nonneg : 0 ≤ ((p ^ (2 - a.val)).totient : ℤ) * ((q ^ (3 - b.val)).totient : ℤ) :=
    mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  conv_lhs =>
    rw [← abs_of_nonneg htot_nonneg, ← abs_mul, Finset.mul_sum]
  congr 1
  rw [maskToFinset_def, Finset.sum_image (fun i _ j _ h ↦ expPairArr_injective h)]
  rw [eval_at_leafAcc items hm_lt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [expPairArr_eq_cf i]
  calc ((p ^ (2 - a.val)).totient : ℤ) * ((q ^ (3 - b.val)).totient : ℤ) *
        (pRamFactor p a.val (expPairC i).val * qRamFactor q b.val (expPairF i).val)
      = (((p ^ (2 - a.val)).totient : ℤ) * pRamFactor p a.val (expPairC i).val) *
          (((q ^ (3 - b.val)).totient : ℤ) * qRamFactor q b.val (expPairF i).val) := by ring
    _ = pFactorPoly a (expPairC i) (p : ℤ) * qFactorPoly b (expPairF i) (q : ℤ) := by
        rw [← pFactorPoly_eq hp, ← qFactorPoly_eq hq]
    _ = ((itemCell isCone1 (expPairC i) (expPairF i)).at a.val b.val).eval u v := by
        rw [eval_at_itemCell, hp_eq, hq_eq]
    _ = ((items i.val).at a.val b.val).eval u v := by
        rw [hitems i]

private lemma cone_energy_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (isCone1 : Bool) (items : ℕ → CellSums) (eStar : UVNat)
    (hitems : ∀ i : Fin 11, items i.val = itemCell isCone1 (expPairC i) (expPairF i))
    (hcert : checkTreeAcc items eStar 11 0 CellSums.zero = true)
    {m : ℕ} (hm_lt : m < 2048) (hm0 : m ≠ 0) (hmd : m ≠ dStarMask) (u v : ℕ)
    (hp_eq : (p : ℤ) = if isCone1 then 3 + (u : ℤ) else 5 + u + v)
    (hq_eq : (q : ℤ) = if isCone1 then 5 + (u : ℤ) + v else 3 + u)
    (heStar : (eStar.eval u v : ℤ) = closedFormEnergy p q) :
    SimpleGraph.icgIntEnergy (p ^ 2 * q ^ 3)
        (((maskToFinset m).image (expPairToDiv p q) : Finset ℕ) : Set ℕ) <
      SimpleGraph.icgIntEnergy (p ^ 2 * q ^ 3) (dStar p q) := by
  rw [← Int.ofNat_lt, icgIntEnergy_dStar_eq_closedForm hp hq hpq, ← heStar,
    icgIntEnergy_p2q3_int_eq_sum hp hq hpq (maskToFinset_subset_properExpPairs m)]
  have hgrid :
      ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 4,
          ((p ^ (2 - a)).totient : ℤ) * ((q ^ (3 - b)).totient : ℤ) *
            |∑ x ∈ maskToFinset m, pRamFactor p a x.1 * qRamFactor q b x.2| =
        ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 4,
          |((leafAcc items 11 m CellSums.zero).at a b).eval u v| := by
    rw [← Fin.sum_univ_eq_sum_range (n := 3), ← Fin.sum_univ_eq_sum_range (n := 3)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range (n := 4), ← Fin.sum_univ_eq_sum_range (n := 4)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact cone_cell_eq hp hq isCone1 items hitems hm_lt u v hp_eq hq_eq a b
  rw [hgrid]
  refine lt_of_le_of_lt (CellSums.sum_abs_le_totalAbs (leafAcc items 11 m CellSums.zero) u v) ?_
  exact Int.ofNat_lt.mpr
    (UVNat.eval_lt_of_strictLt (checkTreeAcc_sound hcert hm_lt hm0 hmd) u v)

/-- Strict integer-energy dominance of `dStar p q` over every nonempty proper-divisor subset
`D' ≠ dStarFinset p q` for distinct odd primes `p, q`. -/
theorem icgIntEnergy_lt_dStar_of_odd_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    {D' : Finset ℕ} (hsub : D' ⊆ (p ^ 2 * q ^ 3).properDivisors)
    (hne : D'.Nonempty) (hne_dStar : D' ≠ dStarFinset p q) :
    SimpleGraph.icgIntEnergy (p ^ 2 * q ^ 3) (D' : Set ℕ) <
      SimpleGraph.icgIntEnergy (p ^ 2 * q ^ 3) (dStar p q) := by
  let S : Finset (ℕ × ℕ) := properExpPairs.filter fun x ↦ expPairToDiv p q x ∈ D'
  have hS : S ⊆ properExpPairs := Finset.filter_subset _ _
  have hS_img : S.image (expPairToDiv p q) = D' := by
    ext d
    simp only [Finset.mem_image, S, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxd⟩, rfl⟩; exact hxd
    · intro hd
      have hmem : d ∈ properExpPairs.image (expPairToDiv p q) := by
        rw [image_properExpPairs_eq_properDivisors hp hq hpq]
        exact hsub hd
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, hd⟩, rfl⟩
  have hSne : S.Nonempty := by
    rcases hne with ⟨d, hd⟩
    rw [← hS_img, Finset.mem_image] at hd
    rcases hd with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  have hSnd : S ≠ dStarExpPairs := by
    intro heq
    apply hne_dStar
    rw [← hS_img, heq, dStarFinset_def]
  obtain ⟨m, hm_lt, hm0, hmd, hm_eq⟩ := exists_mask_of_subset hS hSne hSnd
  have hD'_eq :
      (D' : Set ℕ) = (((maskToFinset m).image (expPairToDiv p q) : Finset ℕ) : Set ℕ) := by
    rw [hm_eq, hS_img]
  have hcongr :
      SimpleGraph.icgIntEnergy (p ^ 2 * q ^ 3) (D' : Set ℕ) =
        SimpleGraph.icgIntEnergy (p ^ 2 * q ^ 3)
          (((maskToFinset m).image (expPairToDiv p q) : Finset ℕ) : Set ℕ) :=
    SimpleGraph.icgIntEnergy_congr_set fun d _ ↦ by rw [hD'_eq]
  rw [hcongr]
  obtain ⟨hp3, hpmod⟩ := odd_prime_ge_three_and_mod_two hp hp2
  obtain ⟨hq3, hqmod⟩ := odd_prime_ge_three_and_mod_two hq hq2
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have hqge : p + 2 ≤ q := by omega
    let u := p - 3
    let v := q - (p + 2)
    have hp_nat : p = 3 + u := by omega
    have hq_nat : q = 5 + u + v := by omega
    refine cone_energy_lt hp hq hpq true cone1Item eStarCone1Nat cone1Item_eq checkTreeAcc_cone1
      hm_lt hm0 hmd u v ?_ ?_ ?_
    · simp [hp_nat]
    · simp [hq_nat]
    · rw [eStarCone1Nat_eval, ← hp_nat, ← hq_nat]
  · have hpge : q + 2 ≤ p := by omega
    let u := q - 3
    let v := p - (q + 2)
    have hq_nat : q = 3 + u := by omega
    have hp_nat : p = 5 + u + v := by omega
    refine cone_energy_lt hp hq hpq false cone2Item eStarCone2Nat cone2Item_eq checkTreeAcc_cone2
      hm_lt hm0 hmd u v ?_ ?_ ?_
    · simp [hp_nat]
    · simp [hq_nat]
    · rw [eStarCone2Nat_eval, ← hp_nat, ← hq_nat]

/-- Unconditional proof of uniqueness of the energy maximizer (`conj:universal`): for every pair
of distinct odd primes `(p, q)`, `dStar p q = {1, p^2, pq, q^2, p^2 q^2, pq^3}` is the unique
integral circulant graph energy maximizer at order `n = p^2 q^3`. -/
theorem universality {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) :
    let _ : NeZero (p ^ 2 * q ^ 3) := ⟨p2q3_ne_zero hp hq⟩
    SimpleGraph.IsUniqueIcgEnergyMaximizer (p ^ 2 * q ^ 3) (dStar p q) := by
  dsimp only
  let _ : NeZero (p ^ 2 * q ^ 3) := ⟨p2q3_ne_zero hp hq⟩
  rw [dStar_eq_coe_dStarFinset, SimpleGraph.isUniqueIcgEnergyMaximizer_iff_icgIntEnergy]
  refine ⟨dStarFinset_subset_properDivisors hp hq hpq, dStarFinset_nonempty p q, ?_⟩
  intro D' hsub hne hne_dStar
  have hlt := icgIntEnergy_lt_dStar_of_odd_primes hp hq hp2 hq2 hpq hsub hne hne_dStar
  exact lt_of_lt_of_eq hlt
    (SimpleGraph.icgIntEnergy_congr_set fun d _ ↦ by rw [dStar_eq_coe_dStarFinset])

/-- Sharpness of the oddness hypothesis for universality: at `(p, q) = (3, 2)` (`n = 72`), the
seven-element divisor set `{1, 2, 4, 9, 18, 24, 36}` ties `dStar 3 2` at energy `286`, so
`dStar 3 2` is not the unique maximizer. -/
theorem not_isUniqueIcgEnergyMaximizer_three_two :
    ¬ SimpleGraph.IsUniqueIcgEnergyMaximizer (3 ^ 2 * 2 ^ 3) (dStar 3 2) := by
  rw [dStar_eq_coe_dStarFinset, SimpleGraph.isUniqueIcgEnergyMaximizer_iff_icgIntEnergy]
  rintro ⟨_, _, hmax⟩
  let S : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (0, 2), (1, 3), (2, 0), (2, 1), (2, 2)}
  let D' : Finset ℕ := S.image (expPairToDiv 3 2)
  have hS : S ⊆ properExpPairs := by decide
  have hD'sub : D' ⊆ (3 ^ 2 * 2 ^ 3 : ℕ).properDivisors := by
    rw [← image_properExpPairs_eq_properDivisors (by decide) (by decide) (by decide)]
    exact Finset.image_subset_image hS
  have hD'ne : D'.Nonempty := by decide
  have hD'neD : D' ≠ dStarFinset 3 2 := by decide
  have hlt := hmax D' hD'sub hD'ne hD'neD
  have heD' : (SimpleGraph.icgIntEnergy (3 ^ 2 * 2 ^ 3) (D' : Set ℕ) : ℤ) = 286 := by
    rw [icgIntEnergy_p2q3_int_eq_sum (by decide) (by decide) (by decide) hS]
    rcases pRamFactor_eval (by decide : Nat.Prime 3) with
      ⟨p00, p01, p02, p10, p11, p12, p20, p21, p22⟩
    rcases qRamFactor_eval (by decide : Nat.Prime 2) with
      ⟨⟨q00, q01, q02, q03⟩, ⟨q10, q11, q12, q13⟩, ⟨q20, q21, q22, q23⟩, ⟨q30, q31, q32, q33⟩⟩
    have ht0 : ((3 ^ 2 : ℕ).totient : ℤ) = 6 := by decide
    have ht1 : ((3 ^ 1 : ℕ).totient : ℤ) = 2 := by decide
    have ht2 : ((3 ^ 0 : ℕ).totient : ℤ) = 1 := by decide
    have hq0 : ((2 ^ 3 : ℕ).totient : ℤ) = 4 := by decide
    have hq1 : ((2 ^ 2 : ℕ).totient : ℤ) = 2 := by decide
    have hq2 : ((2 ^ 1 : ℕ).totient : ℤ) = 1 := by decide
    have hq3 : ((2 ^ 0 : ℕ).totient : ℤ) = 1 := by decide
    simp only [S, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Nat.reduceEqDiff, and_false, false_and, or_self, not_false_eq_true, Finset.sum_singleton,
      Nat.sub_zero, Nat.reduceSub, Nat.sub_self,
      p00, p01, p02, p10, p11, p12, p20, p21, p22,
      q00, q01, q02, q03, q10, q11, q12, q13, q20, q21, q22, q23, q30, q31, q32, q33,
      ht0, ht1, ht2, hq0, hq1, hq2, hq3]
    norm_num
  have heStar : (SimpleGraph.icgIntEnergy (3 ^ 2 * 2 ^ 3)
      ((dStarFinset 3 2 : Finset ℕ) : Set ℕ) : ℤ) = 286 := by
    rw [SimpleGraph.icgIntEnergy_congr_set (D₂ := dStar 3 2)
        (fun d _ ↦ by rw [dStar_eq_coe_dStarFinset]),
      icgIntEnergy_dStar_eq_closedForm (by decide) (by decide) (by decide)]
    norm_num [closedFormEnergy_def]
  omega

end Papers.arxiv_2604_09491
