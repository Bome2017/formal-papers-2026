module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjil P. Saikia, Abhishek Sarma, "On the
   positivity of truncated pentagonal number series and some conjectures of Merca",
   arXiv:2609.25739 (v1), https://arxiv.org/abs/2609.25739. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_25739/README.md.
-/

public import PaperLib.NumberTheory.QSeries.PentagonalTailPositivity
public import Papers.arxiv_2609_25739.CubicDefs
public import Papers.arxiv_2609_25739.OrbitTelescoping

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Section 2: Orbit Telescoping Reduction and Theorem 1 (`seriesC`)

Formalization of Section 2 and Theorem 1 of Saikia
and Sarma (`arXiv:2609.25739v1`):

- **Lemma 1 (`seriesB`)**: literal definition of
  $B_k(q) = \frac{1}{(1 - q)(1 - q^4)(1 - q^5)} \sum_{j \notin [-k, k-1]} (-1)^{j+k} q^{j(3j+1)/2}$,
  nonnegativity `coeff_seriesB_nonneg`, and canonical `ℕ⟦X⟧` lift `seriesB_eq_mk_natCast`.
- **Orbit analysis for $e(m) = m(\nu_2(m) + 2)$**: explicit characterization of
  $\mathcal{O}_1, \mathcal{O}_4, \mathcal{O}_5$ (`\eqref{eq:O4}`, `\eqref{eq:O1O5}`,
  `\eqref{eq:O5}`), pairwise disjointness (`pairwiseDisjoint_orbit_145`), merge remark
  $\mathcal{O}_3$ meeting $\mathcal{O}_1$ (`orbit_three_meet_orbit_one`), and single-orbit collapse
  `\eqref{eq:orbit-collapse}`.
- **Lemma 2 (`seriesH`, `coeffH`)**: product formula `\eqref{eq:H-product}`,
  nonnegativity `coeffH_nonneg`, small coefficients `coeffH 0 = coeffH 3 = 1` and
  `coeffH 1 = coeffH 2 = coeffH 4 = coeffH 5 = coeffH 6 = 0`, strict positivity
  `coeffH_pos_of_ge_seven`, and exact support `coeffH_pos_iff`.
- **Theorem 1**: factorization `C_k = H * B_k` (`\eqref{eq:Ck-tail}`,
  `\eqref{eq:factorization}`), nonnegativity `coeff_seriesC_nonneg`, canonical `ℕ⟦X⟧` lift
  `seriesC_eq_mk_natCast`, and exact support characterization `coeff_seriesC_pos_iff`.

## Main declarations

- `Papers.arxiv_2609_25739.seriesB`,
  `Papers.arxiv_2609_25739.seriesB_eq_inv145Series_mul_tsum`,
  `Papers.arxiv_2609_25739.coeff_seriesB_nonneg`,
  `Papers.arxiv_2609_25739.seriesB_eq_mk_natCast`.
- `Papers.arxiv_2609_25739.orbitSet145`, `Papers.arxiv_2609_25739.mem_orbit_four_dvd`,
  `Papers.arxiv_2609_25739.orbit_one_iterate_succ`,
  `Papers.arxiv_2609_25739.orbit_five_iterate_succ`,
  `Papers.arxiv_2609_25739.orbit_three_meet_orbit_one`,
  `Papers.arxiv_2609_25739.pairwiseDisjoint_orbit_145`.
- `Papers.arxiv_2609_25739.seriesH`, `Papers.arxiv_2609_25739.coeffH`,
  `Papers.arxiv_2609_25739.seriesH_eq_poly145_mul_pNuSeries`,
  `Papers.arxiv_2609_25739.seriesH_eq_boundedRestrictedSeries`,
  `Papers.arxiv_2609_25739.hasProd_seriesH`, `Papers.arxiv_2609_25739.coeffH_nonneg`,
  `Papers.arxiv_2609_25739.coeffH_pos_of_ge_seven`, `Papers.arxiv_2609_25739.coeffH_pos_iff`.
- `Papers.arxiv_2609_25739.seriesC_eq_prodOneSubPow_mul_inv_mul_tail`,
  `Papers.arxiv_2609_25739.seriesC_eq_seriesH_mul_seriesB`,
  `Papers.arxiv_2609_25739.coeff_seriesB_low_values`,
  `Papers.arxiv_2609_25739.coeff_seriesC_nonneg`,
  `Papers.arxiv_2609_25739.seriesC_eq_mk_natCast`,
  `Papers.arxiv_2609_25739.coeff_seriesC_eq_zero_of_lt`,
  `Papers.arxiv_2609_25739.coeff_seriesC_pos_iff`.

## Source correspondence

Corresponds to Section 2 (`\label{sec:reduction}`,
`edit.tex:294–691`, including Lemma 1 `\label{lem:liu}`, Lemma 2
`\label{lem:H}`, and Remark 4 at `edit.tex:526–537`) and Theorem 1 (`\label{thm:main}`,
`edit.tex:164–181`) in `arXiv:2609.25739v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25739

open PowerSeries Nat.Partition PaperLib.PowerSeries
open scoped Finset PowerSeries.WithPiTopology

/-! ### Lemma 1: The `(1, 4, 5)` Quotient Series `B_k(q)` -/

/-- The `(1, 4, 5)` quotient series
$B_k(q) := \frac{1}{(1 - q)(1 - q^4)(1 - q^5)} \sum_{j \notin [-k, k-1]} (-1)^{j+k} q^{j(3j+1)/2}$.
-/
noncomputable def seriesB (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  inv145Series R * pentagonalTail R k

/-- Definitional unfolding of `seriesB`. -/
lemma seriesB_def (R : Type*) [CommRing R] (k : ℕ) :
    seriesB R k = inv145Series R * pentagonalTail R k := by rfl

/-- Commutativity bridge identifying `seriesB R k` with `PowerSeries.pentagonalTailQuot145 R k`. -/
@[simp, grind =]
lemma seriesB_eq_pentagonalTailQuot145 (R : Type*) [CommRing R] (k : ℕ) :
    seriesB R k = pentagonalTailQuot145 R k := by
  rw [seriesB_def, pentagonalTailQuot145_def, mul_comm]

/-- Literal infinite-sum quotient representation
$B_k(q) = \frac{1}{(1 - q)(1 - q^4)(1 - q^5)} \sum_{j \notin [-k, k-1]} (-1)^{j+k} q^{j(3j+1)/2}$
over any Hausdorff commutative ring `R`. -/
theorem seriesB_eq_inv145Series_mul_tsum (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (k : ℕ) :
    seriesB R k =
      inv145Series R *
        ∑' j : {j : ℤ // j ∉ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1)},
          (((j.1 + (k : ℤ)).negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal (-j.1) := by
  rw [seriesB_def, pentagonalTail_eq_tsum]

/-- Nonnegativity of all coefficients of `seriesB ℤ k` for every `k ≥ 1`. -/
theorem coeff_seriesB_nonneg {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    0 ≤ (seriesB ℤ k).coeff n := by
  rw [seriesB_eq_pentagonalTailQuot145]
  exact coeff_pentagonalTailQuot145_nonneg hk n

/-- Canonical `ℕ⟦X⟧` lift of `seriesB R k` for every commutative ring `R` and `k ≥ 1`. -/
theorem seriesB_eq_mk_natCast (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    seriesB R k = PowerSeries.mk fun n ↦ (((seriesB ℤ k).coeff n).toNat : R) := by
  simp_rw [seriesB_eq_pentagonalTailQuot145]
  exact pentagonalTailQuot145_eq_mk_natCast R hk

/-! ### Orbit Analysis for `e(m) = m * (valTwo m + 2)` -/

/-- The union $\mathcal{R} = \mathcal{O}_1 \cup \mathcal{O}_4 \cup \mathcal{O}_5$ of the three
forward orbits under $e(m) = m(\nu_2(m) + 2)$. -/
noncomputable def orbitSet145 : Set ℕ :=
  orbit orbitExp 1 ∪ orbit orbitExp 4 ∪ orbit orbitExp 5

/-- Definitional unfolding of `orbitSet145`. -/
lemma orbitSet145_def :
    orbitSet145 = orbit orbitExp 1 ∪ orbit orbitExp 4 ∪ orbit orbitExp 5 := by rfl

@[simp, grind =]
lemma mem_orbitSet145 (m : ℕ) :
    m ∈ orbitSet145 ↔ m ∈ orbit orbitExp 1 ∨ m ∈ orbit orbitExp 4 ∨ m ∈ orbit orbitExp 5 := by
  rw [orbitSet145_def]
  simp only [Set.mem_union]
  tauto

/-- Every positive integer divides every element of its forward orbit under `orbitExp`. -/
lemma dvd_of_mem_orbit {s m : ℕ} (hm : m ∈ orbit orbitExp s) : s ∣ m := by
  rw [mem_orbit] at hm
  obtain ⟨r, rfl⟩ := hm
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', orbitExp_def]
    exact dvd_mul_of_dvd_left ih _

/-- Every member of $\mathcal{O}_4$ is divisible by `4`. -/
lemma mem_orbit_four_dvd {m : ℕ} (hm : m ∈ orbit orbitExp 4) : 4 ∣ m :=
  dvd_of_mem_orbit hm

/-- For integers with `valTwo m = 1`, `orbitExp m = 3 * m`. -/
lemma orbitExp_of_valTwo_eq_one {m : ℕ} (hm : valTwo m = 1) : orbitExp m = 3 * m := by
  rw [orbitExp_eq_mul, hm]

/-- `orbitExp` preserves `{m | valTwo m = 1}`. -/
lemma valTwo_orbitExp_of_valTwo_eq_one {m : ℕ} (hm : valTwo m = 1) :
    valTwo (orbitExp m) = 1 := by
  have hm0 : m ≠ 0 := fun h0 ↦ by rw [h0, valTwo_zero] at hm; exact one_ne_zero hm.symm
  rw [orbitExp_of_valTwo_eq_one hm, valTwo_odd_mul (by decide : Odd 3) hm0]
  exact hm

/-- Iterates from any `m` with `valTwo m = 1` grow by powers of `3`:
`orbitExp^[r] m = m * 3 ^ r`. -/
lemma iterate_orbitExp_of_valTwo_eq_one {m : ℕ} (hm : valTwo m = 1) (r : ℕ) :
    orbitExp^[r] m = m * 3 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hval : valTwo (orbitExp^[r] m) = 1 := by
      clear ih
      induction r with
      | zero => exact hm
      | succ r ihr =>
        rw [Function.iterate_succ_apply']
        exact valTwo_orbitExp_of_valTwo_eq_one ihr
    rw [Function.iterate_succ_apply', orbitExp_of_valTwo_eq_one hval, ih]
    ring

/-- Closed form for iterates of `1` under `orbitExp`: `orbitExp^[r + 1] 1 = 2 * 3 ^ r`. -/
lemma orbit_one_iterate_succ (r : ℕ) : orbitExp^[r + 1] 1 = 2 * 3 ^ r := by
  rw [Function.iterate_succ_apply, orbitExp_one]
  exact iterate_orbitExp_of_valTwo_eq_one valTwo_two r

/-- Set characterization of `orbit orbitExp 1`:
`m ∈ orbit orbitExp 1 ↔ m = 1 ∨ ∃ r, m = 2 * 3 ^ r`. -/
lemma mem_orbit_one_iff (m : ℕ) : m ∈ orbit orbitExp 1 ↔ m = 1 ∨ ∃ r : ℕ, m = 2 * 3 ^ r := by
  rw [mem_orbit]
  constructor
  · rintro ⟨r, rfl⟩
    cases r with
    | zero => exact Or.inl rfl
    | succ r => exact Or.inr ⟨r, orbit_one_iterate_succ r⟩
  · rintro (rfl | ⟨r, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨r + 1, orbit_one_iterate_succ r⟩

/-- Closed form for iterates of `5` under `orbitExp`: `orbitExp^[r + 1] 5 = 10 * 3 ^ r`. -/
lemma orbit_five_iterate_succ (r : ℕ) : orbitExp^[r + 1] 5 = 10 * 3 ^ r := by
  rw [Function.iterate_succ_apply, orbitExp_five]
  have h10 : valTwo 10 = 1 := by
    rw [show (10 : ℕ) = 2 ^ 1 * 5 by decide]
    exact valTwo_two_pow_mul_odd (by decide : Odd 5)
  exact iterate_orbitExp_of_valTwo_eq_one h10 r

/-- Set characterization of `orbit orbitExp 5`:
`m ∈ orbit orbitExp 5 ↔ m = 5 ∨ ∃ r, m = 10 * 3 ^ r`. -/
lemma mem_orbit_five_iff (m : ℕ) : m ∈ orbit orbitExp 5 ↔ m = 5 ∨ ∃ r : ℕ, m = 10 * 3 ^ r := by
  rw [mem_orbit]
  constructor
  · rintro ⟨r, rfl⟩
    cases r with
    | zero => exact Or.inl rfl
    | succ r => exact Or.inr ⟨r, orbit_five_iterate_succ r⟩
  · rintro (rfl | ⟨r, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨r + 1, orbit_five_iterate_succ r⟩

/-- The forward orbit of `3` under `orbitExp` merges with $\mathcal{O}_1$ from its
second element onwards (`orbitExp^[r + 1] 3 ∈ orbit orbitExp 1`). -/
theorem orbit_three_meet_orbit_one (r : ℕ) :
    orbitExp^[r + 1] 3 ∈ orbit orbitExp 1 := by
  rw [Function.iterate_succ_apply, orbitExp_three]
  have h6 : valTwo 6 = 1 := by
    rw [show (6 : ℕ) = 2 ^ 1 * 3 by decide]
    exact valTwo_two_pow_mul_odd (by decide : Odd 3)
  rw [iterate_orbitExp_of_valTwo_eq_one h6 r, mem_orbit_one_iff]
  right
  refine ⟨r + 1, ?_⟩
  ring

private lemma not_four_dvd_two_mul_three_pow (a r : ℕ) (ha : Odd a) : ¬ 4 ∣ 2 * a * 3 ^ r := by
  intro ⟨k, hk⟩
  have h2 : 2 ∣ a * 3 ^ r := ⟨k, by rw [mul_assoc] at hk; omega⟩
  have hodd : Odd (a * 3 ^ r) := ha.mul ((by decide : Odd 3).pow)
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)

/-- The only odd elements of `orbitSet145` are `1` and `5`. -/
lemma mem_orbitSet145_of_odd {m : ℕ} (hm_odd : Odd m) (hm : m ∈ orbitSet145) :
    m = 1 ∨ m = 5 := by
  rw [mem_orbitSet145, mem_orbit_one_iff, mem_orbit_five_iff] at hm
  rcases hm with (rfl | ⟨r, rfl⟩) | h4 | (rfl | ⟨r, rfl⟩)
  · left; rfl
  · exfalso
    have hev : Even (2 * 3 ^ r) := ⟨3 ^ r, by ring⟩
    exact (Nat.not_even_iff_odd.mpr hm_odd) hev
  · exfalso
    obtain ⟨k, hk⟩ := mem_orbit_four_dvd h4
    have hev : Even m := ⟨2 * k, by omega⟩
    exact (Nat.not_even_iff_odd.mpr hm_odd) hev
  · right; rfl
  · exfalso
    have hev : Even (10 * 3 ^ r) := ⟨5 * 3 ^ r, by ring⟩
    exact (Nat.not_even_iff_odd.mpr hm_odd) hev

/-- Pairwise disjointness of $\mathcal{O}_1$, $\mathcal{O}_4$, and $\mathcal{O}_5$ under
`orbitExp`. -/
theorem pairwiseDisjoint_orbit_145 :
    ({1, 4, 5} : Set ℕ).PairwiseDisjoint (orbit orbitExp) := by
  have hnot14 : Disjoint (orbit orbitExp 1) (orbit orbitExp 4) := by
    rw [Set.disjoint_left]
    intro x hx1 hx4
    have hd4 : 4 ∣ x := mem_orbit_four_dvd hx4
    rw [mem_orbit_one_iff] at hx1
    rcases hx1 with rfl | ⟨r, rfl⟩
    · exact absurd hd4 (by decide)
    · exact not_four_dvd_two_mul_three_pow 1 r (by decide) (by simpa using hd4)
  have hnot54 : Disjoint (orbit orbitExp 5) (orbit orbitExp 4) := by
    rw [Set.disjoint_left]
    intro x hx5 hx4
    have hd4 : 4 ∣ x := mem_orbit_four_dvd hx4
    rw [mem_orbit_five_iff] at hx5
    rcases hx5 with rfl | ⟨r, rfl⟩
    · exact absurd hd4 (by decide)
    · exact not_four_dvd_two_mul_three_pow 5 r (by decide)
        (by simpa [show 2 * 5 * 3 ^ r = 10 * 3 ^ r by ring] using hd4)
  have hnot15 : Disjoint (orbit orbitExp 1) (orbit orbitExp 5) := by
    rw [Set.disjoint_left]
    intro x hx1 hx5
    rw [mem_orbit_one_iff] at hx1
    rw [mem_orbit_five_iff] at hx5
    rcases hx1 with rfl | ⟨r, rfl⟩ <;> rcases hx5 with h5 | ⟨s, hs⟩
    · omega
    · omega
    · have : 2 ∣ 5 := by rw [← h5]; exact dvd_mul_right 2 _
      exact absurd this (by decide)
    · have h5dvd : 5 ∣ 3 ^ r := by
        have hmul : 5 ∣ 2 * 3 ^ r := ⟨2 * 3 ^ s, by linarith⟩
        exact (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp hmul |>.resolve_left (by decide)
      have h53 : 5 ∣ 3 := (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5) h5dvd)
      exact absurd h53 (by decide)
  intro a ha b hb hab
  dsimp only [Function.onFun]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact hnot14
  · exact hnot15
  · exact hnot14.symm
  · exact absurd rfl hab
  · exact hnot54.symm
  · exact hnot15.symm
  · exact hnot54
  · exact absurd rfl hab

/-! ### Lemma 2: The Series `H(q)` and Its Exact Coefficient Support -/

/-- The auxiliary series
$H(q) := (1 - q)(1 - q^4)(1 - q^5) \frac{\prod_{m \ge 1}(1 - q^{2N_m})}{(q; q)_\infty}$. -/
noncomputable def seriesH (R : Type*) [CommRing R] : R⟦X⟧ :=
  poly145 R * prodOneSubPow R (fun m ↦ 2 * halfExp m) * invPentagonalSeries R

/-- Definitional unfolding of `seriesH`. -/
lemma seriesH_def (R : Type*) [CommRing R] :
    seriesH R =
      poly145 R * prodOneSubPow R (fun m ↦ 2 * halfExp m) * invPentagonalSeries R := by rfl

@[simp, grind =]
lemma map_seriesH {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (seriesH R) = seriesH S := by
  rw [seriesH_def, seriesH_def, map_mul, map_mul, map_poly145, map_prodOneSubPow,
    map_invPentagonalSeries]

/-- The `n`-th integer coefficient $h(n) := [q^n] H(q)$ defined by $H(q) = \sum_{n \ge 0} h(n) q^n$.
-/
noncomputable def coeffH (n : ℕ) : ℤ :=
  (seriesH ℤ).coeff n

/-- Definitional unfolding of `coeffH`. -/
lemma coeffH_def (n : ℕ) : coeffH n = (seriesH ℤ).coeff n := by rfl

@[simp, grind =]
lemma coeff_seriesH_int (n : ℕ) : (seriesH ℤ).coeff n = coeffH n := by
  rw [coeffH_def]

/-- Product relation $H(q) = D(q) \sum_{n \ge 0} p_\nu(n) q^n$. -/
theorem seriesH_eq_poly145_mul_pNuSeries (R : Type*) [CommRing R] :
    seriesH R = poly145 R * pNuSeries R := by
  rw [seriesH_def, pNuSeries_eq_prodOneSubPow_mul_inv, mul_assoc]

/-- Infinite product orbit collapse with `(1 - X^s)` to `1` in `PowerSeries.WithPiTopology`
for any `1 ≤ s`. -/
theorem hasProd_geomFactor_orbitExp (R : Type*) [CommRing R] [TopologicalSpace R]
    {s : ℕ} (hs : 1 ≤ s) :
    HasProd
      (fun r : ℕ ↦
        if r = 0 then (1 - (X : R⟦X⟧) ^ s) * geomFactor R s (valTwo (2 * s) + 1)
        else geomFactor R (orbitExp^[r] s) (valTwo (2 * orbitExp^[r] s) + 1))
      (1 : R⟦X⟧) := by
  refine hasProd_one_sub_X_pow_mul_geomFactor_orbit R
    (e := orbitExp) (c := fun m ↦ valTwo (2 * m) + 1) hs (fun m hm ↦ lt_orbitExp hm) ?_
  intro m hm
  rw [valTwo_two_mul_add_one (by omega), orbitExp_eq_mul]

/-- Quotient single-orbit collapse
$\prod_{m \in \mathcal{O}_s} \frac{1 - q^{e(m)}}{1 - q^m} = \frac{1}{1 - q^s}$
under `orbitExp` for any `1 ≤ s`. -/
theorem tprod_quot_orbitExp (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {s : ℕ} (hs : 1 ≤ s) :
    (∏' m : orbit orbitExp s, (1 - (X : R⟦X⟧) ^ orbitExp m.1) * invOneSubXPow R m.1) =
      invOneSubXPow R s :=
  tprod_quot_orbit_eq_invOneSubXPow R (e := orbitExp) (c := fun m ↦ valTwo (2 * m) + 1) hs
    (fun m hm ↦ lt_orbitExp hm) fun m hm ↦ by
      rw [valTwo_two_mul_add_one (by omega), orbitExp_eq_mul]

private lemma prod_one_sub_145 (R : Type*) [CommRing R] :
    (∏ s ∈ ({1, 4, 5} : Finset ℕ), (1 - (X : R⟦X⟧) ^ s)) = poly145 R := by
  have h1 : (1 : ℕ) ∉ ({4, 5} : Finset ℕ) := by decide
  have h4 : (4 : ℕ) ∉ ({5} : Finset ℕ) := by decide
  rw [Finset.prod_insert h1, Finset.prod_insert h4, Finset.prod_singleton, poly145_def]
  ring

private lemma biUnion_orbit_145 :
    (⋃ s ∈ ({1, 4, 5} : Finset ℕ), orbit orbitExp s) = orbitSet145 := by
  ext m
  simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, mem_orbitSet145]
  constructor
  · rintro ⟨s, rfl | rfl | rfl, hm⟩
    · exact Or.inl hm
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr hm)
  · rintro (hm | hm | hm)
    · exact ⟨1, Or.inl rfl, hm⟩
    · exact ⟨4, Or.inr (Or.inl rfl), hm⟩
    · exact ⟨5, Or.inr (Or.inr rfl), hm⟩

/-- Generating-series equality:
`seriesH R = boundedRestrictedSeries R (· ∉ orbitSet145) (fun m ↦ valTwo (2 * m) + 1)`. -/
theorem seriesH_eq_boundedRestrictedSeries (R : Type*) [CommRing R] :
    seriesH R =
      boundedRestrictedSeries R (fun m ↦ m ∉ orbitSet145) (fun m ↦ valTwo (2 * m) + 1) := by
  have horb := prod_one_sub_pow_mul_orbit_eq R (e := orbitExp) (c := fun m ↦ valTwo (2 * m) + 1)
    ({1, 4, 5} : Finset ℕ) (fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      omega)
    (fun m hm ↦ lt_orbitExp hm)
    (fun m hm ↦ by rw [valTwo_two_mul_add_one (by omega), orbitExp_eq_mul])
    (by
      convert pairwiseDisjoint_orbit_145 using 1
      ext x
      simp)
  have hfun_exp : (fun m ↦ 2 * halfExp m) = orbitExp :=
    funext fun m ↦ (orbitExp_eq_two_mul_halfExp m).symm
  rw [prod_one_sub_145, biUnion_orbit_145] at horb
  calc
    seriesH R = (poly145 R * prodOneSubPow R orbitExp) * invPentagonalSeries R := by
      rw [seriesH_def, hfun_exp]
    _ = (boundedRestrictedSeries R (fun m ↦ m ∉ orbitSet145) (fun m ↦ valTwo (2 * m) + 1) *
          pentagonalSeries R) * invPentagonalSeries R := by
      rw [horb]
    _ = boundedRestrictedSeries R (fun m ↦ m ∉ orbitSet145) (fun m ↦ valTwo (2 * m) + 1) := by
      rw [mul_assoc, pentagonalSeries_mul_invPentagonalSeries, mul_one]

/-- Combinatorial partition-counting formula for `coeffH n`: number of partitions of `n` into
allowed parts `m ∉ orbitSet145` with multiplicity at most `valTwo m + 1`. -/
theorem coeffH_eq_boundedRestrictedCount (n : ℕ) :
    coeffH n =
      (boundedRestrictedCount (fun m ↦ m ∉ orbitSet145) (fun m ↦ valTwo (2 * m) + 1) n : ℤ) := by
  rw [coeffH_def, seriesH_eq_boundedRestrictedSeries, coeff_boundedRestrictedSeries]

/-- Nonnegativity $h(n) \ge 0$ of all coefficients of $H(q)$. -/
theorem coeffH_nonneg (n : ℕ) : 0 ≤ coeffH n := by
  rw [coeffH_eq_boundedRestrictedCount]
  exact Int.natCast_nonneg _

/-- Infinite product representation
$H(q) = \prod_{m \notin \mathcal{R}} \bigl(1 + q^m + \cdots + q^{(\nu_2(m) + 1)m}\bigr)$
in `PowerSeries.WithPiTopology`. -/
theorem hasProd_seriesH (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd
      (fun m : {m : ℕ // 1 ≤ m ∧ m ∉ orbitSet145} ↦
        ∑ j ∈ Finset.range (valTwo m.1 + 2), (X : R⟦X⟧) ^ (m.1 * j))
      (seriesH R) := by
  classical
  rw [seriesH_eq_boundedRestrictedSeries]
  have h := hasProd_boundedRestrictedSeries R (fun m ↦ m ∉ orbitSet145)
    (fun m ↦ valTwo (2 * m) + 1) (fun _ _ ↦ Nat.le_add_left 1 _)
  let f : ℕ → R⟦X⟧ :=
    fun k ↦ if k + 1 ∉ orbitSet145 then geomFactor R (k + 1) (valTwo (2 * (k + 1)) + 1) else 1
  let φ : {m : ℕ // 1 ≤ m ∧ m ∉ orbitSet145} → ℕ := fun m ↦ m.1 - 1
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    Subtype.ext (by have := a.2.1; have := b.2.1; dsimp only [φ] at hab; omega)
  have hcomp :
      (fun m : {m : ℕ // 1 ≤ m ∧ m ∉ orbitSet145} ↦
        ∑ j ∈ Finset.range (valTwo m.1 + 2), (X : R⟦X⟧) ^ (m.1 * j)) = f ∘ φ := by
    funext m
    have hm1 : 1 ≤ m.1 := m.2.1
    have hme : m.1 - 1 + 1 = m.1 := Nat.sub_add_cancel hm1
    simp only [Function.comp_apply, f, φ, hme, ite_eq_left m.2.2, geomFactor_def,
      valTwo_two_mul_add_one (by omega : m.1 ≠ 0)]
  rw [hcomp, hφ_inj.hasProd_iff]
  · exact h
  · intro k hk
    have hnot : k + 1 ∈ orbitSet145 := by
      by_contra hmem
      exact hk ⟨⟨k + 1, Nat.succ_pos k, hmem⟩, rfl⟩
    simp only [f, hnot, not_true_eq_false, ↓reduceIte]

/-- Infinite `tprod` product representation of `seriesH R` over any Hausdorff commutative ring
`R`. -/
theorem seriesH_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    seriesH R =
      ∏' m : {m : ℕ // 1 ≤ m ∧ m ∉ orbitSet145},
        ∑ j ∈ Finset.range (valTwo m.1 + 2), (X : R⟦X⟧) ^ (m.1 * j) :=
  (hasProd_seriesH R).tprod_eq.symm

/-- Canonical `ℕ⟦X⟧` lift of `seriesH R` over any commutative ring `R`. -/
theorem seriesH_eq_mk_natCast (R : Type*) [CommRing R] :
    seriesH R = PowerSeries.mk fun n ↦ ((coeffH n).toNat : R) := by
  have hcast : seriesH R = PowerSeries.map (Int.castRingHom R) (seriesH ℤ) := by
    rw [map_seriesH]
  rw [hcast]
  ext n
  rw [coeff_map, coeff_mk, coeff_seriesH_int]
  have htoNat : ((coeffH n).toNat : ℤ) = coeffH n := Int.toNat_of_nonneg (coeffH_nonneg n)
  have hcast_eq := congrArg (Int.castRingHom R) htoNat
  simpa only [map_natCast] using hcast_eq.symm

private lemma mem_orbitSet145_small :
    1 ∈ orbitSet145 ∧ 2 ∈ orbitSet145 ∧ 3 ∉ orbitSet145 ∧
      4 ∈ orbitSet145 ∧ 5 ∈ orbitSet145 ∧ 6 ∈ orbitSet145 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_orbitSet145]; left; rw [mem_orbit_one_iff]; left; rfl
  · rw [mem_orbitSet145]; left; rw [mem_orbit_one_iff]; right; exact ⟨0, by decide⟩
  · intro h3
    rcases mem_orbitSet145_of_odd (by decide : Odd 3) h3 with h | h <;> omega
  · rw [mem_orbitSet145]; right; left; exact mem_orbit_self orbitExp 4
  · rw [mem_orbitSet145]; right; right; rw [mem_orbit_five_iff]; left; rfl
  · rw [mem_orbitSet145]; left; rw [mem_orbit_one_iff]; right; exact ⟨1, by decide⟩

private lemma coeffH_eq_coeff_one_add_X_pow_three {n : ℕ} (hn : n ≤ 6) :
    coeffH n = (1 + (X : ℤ⟦X⟧) ^ 3).coeff n := by
  classical
  rw [coeffH_def, seriesH_eq_boundedRestrictedSeries,
    coeff_boundedRestrictedSeries_eq_prod_range ℤ
      (fun m ↦ m ∉ orbitSet145) (fun m ↦ valTwo (2 * m) + 1)
      (fun _ _ ↦ Nat.le_add_left 1 _) hn]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mem_orbitSet145_small
  have hprod :
      (∏ m ∈ Finset.range 6,
        if m + 1 ∉ orbitSet145 then geomFactor ℤ (m + 1) (valTwo (2 * (m + 1)) + 1) else 1) =
        1 + (X : ℤ⟦X⟧) ^ 3 := by
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
    rw [ite_eq_right (not_not.mpr h1), ite_eq_right (not_not.mpr h2),
      ite_eq_left h3, ite_eq_right (not_not.mpr h4), ite_eq_right (not_not.mpr h5),
      ite_eq_right (not_not.mpr h6)]
    have hv3 : valTwo (2 * 3) + 1 = 2 := by
      rw [valTwo_two_mul_add_one (by decide : (3 : ℕ) ≠ 0),
        valTwo_eq_zero_of_odd (by decide : Odd 3)]
    rw [hv3, geomFactor_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      mul_zero, pow_zero, mul_one]
    ring
  rw [hprod]

@[simp, grind =] lemma coeffH_zero : coeffH 0 = 1 := by
  rw [coeffH_eq_coeff_one_add_X_pow_three (by decide : 0 ≤ 6)]; simp
@[simp, grind =] lemma coeffH_one : coeffH 1 = 0 := by
  rw [coeffH_eq_coeff_one_add_X_pow_three (by decide : 1 ≤ 6)]; simp [coeff_X_pow]
@[simp, grind =] lemma coeffH_two : coeffH 2 = 0 := by
  rw [coeffH_eq_coeff_one_add_X_pow_three (by decide : 2 ≤ 6)]; simp [coeff_X_pow]
@[simp, grind =] lemma coeffH_three : coeffH 3 = 1 := by
  rw [coeffH_eq_coeff_one_add_X_pow_three (by decide : 3 ≤ 6)]; simp [coeff_X_pow]
@[simp, grind =] lemma coeffH_four : coeffH 4 = 0 := by
  rw [coeffH_eq_coeff_one_add_X_pow_three (by decide : 4 ≤ 6)]; simp [coeff_X_pow]
@[simp, grind =] lemma coeffH_five : coeffH 5 = 0 := by
  rw [coeffH_eq_coeff_one_add_X_pow_three (by decide : 5 ≤ 6)]; simp [coeff_X_pow]
@[simp, grind =] lemma coeffH_six : coeffH 6 = 0 := by
  rw [coeffH_eq_coeff_one_add_X_pow_three (by decide : 6 ≤ 6)]; simp [coeff_X_pow]

private lemma mem_orbitSet145_of_seven_to_eighteen {n : ℕ} (hn7 : 7 ≤ n) (hn18 : n ≤ 18)
    (hn : n ∈ orbitSet145) :
    n = 10 ∨ n = 16 ∨ n = 18 := by
  rw [mem_orbitSet145, mem_orbit_one_iff, mem_orbit_five_iff] at hn
  rcases hn with (rfl | ⟨r, rfl⟩) | h4 | (rfl | ⟨r, rfl⟩)
  · omega
  · have hr2 : r ≤ 2 := by
      by_contra hlt
      have h3 : 3 ≤ r := by omega
      have hpow : 2 * 3 ^ 3 ≤ 2 * 3 ^ r :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 3) h3)
      omega
    interval_cases r <;> omega
  · rw [mem_orbit] at h4
    obtain ⟨r, rfl⟩ := h4
    have hr1 : r ≤ 1 := by
      by_contra hlt
      have h2 : 2 ≤ r := by omega
      have hmono := (strictMono_iterate (fun m hm ↦ lt_orbitExp hm) (by decide : 1 ≤ 4)).monotone h2
      have hval2 : orbitExp^[2] 4 = 96 := by
        rw [Function.iterate_succ_apply', Function.iterate_one, orbitExp_four, orbitExp_def]
        have h16 : valTwo 16 = 4 := by
          rw [show (16 : ℕ) = 2 ^ 4 by decide, valTwo_two_pow]
        rw [h16]
      omega
    interval_cases r
    · simp only [Function.iterate_zero, id_eq] at hn7; omega
    · rw [Function.iterate_one, orbitExp_four]; right; left; rfl
  · omega
  · have hr0 : r = 0 := by
      by_contra hne
      have h1 : 1 ≤ r := by omega
      have hpow : 10 * 3 ^ 1 ≤ 10 * 3 ^ r :=
        Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by decide : 0 < 3) h1)
      omega
    subst hr0; left; decide

private lemma two_le_valTwo_bound {m : ℕ} (hm : m ≠ 0) : 2 ≤ valTwo (2 * m) + 1 := by
  rw [valTwo_two_mul_add_one hm]
  omega

private lemma not_mem_orbitSet145_of_odd_of_ne {m : ℕ} (hm : Odd m) (h1 : m ≠ 1) (h5 : m ≠ 5) :
    m ∉ orbitSet145 := fun hmem ↦ by
  rcases mem_orbitSet145_of_odd hm hmem with rfl | rfl <;> contradiction

private lemma coeffH_pos_of_two_odd_parts (a b : ℕ) {n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a ≠ b) (hsum : a + b = n) (ha_odd : Odd a) (hb_odd : Odd b) (ha1 : a ≠ 1) (ha5 : a ≠ 5)
    (hb1 : b ≠ 1) (hb5 : b ≠ 5) :
    0 < boundedRestrictedCount (fun m ↦ m ∉ orbitSet145) (fun m ↦ valTwo (2 * m) + 1) n :=
  boundedRestrictedCount_pos_of_add_of_ne ha hb hab hsum
    (not_mem_orbitSet145_of_odd_of_ne ha_odd ha1 ha5)
    (not_mem_orbitSet145_of_odd_of_ne hb_odd hb1 hb5)
    (two_le_valTwo_bound (by omega)) (two_le_valTwo_bound (by omega))

/-- Strict positivity $h(n) > 0$ for every $n \ge 7$. -/
theorem coeffH_pos_of_ge_seven {n : ℕ} (hn : 7 ≤ n) : 0 < coeffH n := by
  rw [coeffH_eq_boundedRestrictedCount, Int.natCast_pos]
  by_cases hmem : n ∈ orbitSet145
  · by_cases hn18 : n ≤ 18
    · rcases mem_orbitSet145_of_seven_to_eighteen hn hn18 hmem with rfl | rfl | rfl
      · exact coeffH_pos_of_two_odd_parts 3 7 (by decide) (by decide) (by decide) rfl
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact coeffH_pos_of_two_odd_parts 7 9 (by decide) (by decide) (by decide) rfl
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact coeffH_pos_of_two_odd_parts 3 15 (by decide) (by decide) (by decide) rfl
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · have heven : Even n := by
        by_contra hne
        rw [Nat.not_even_iff_odd] at hne
        rcases mem_orbitSet145_of_odd hne hmem with rfl | rfl <;> omega
      have hodd : Odd (n - 3) := by
        rcases heven with ⟨k, rfl⟩
        refine ⟨k - 2, ?_⟩
        omega
      exact coeffH_pos_of_two_odd_parts 3 (n - 3) (by decide) (by omega) (by omega) (by omega)
        (by decide) hodd (by decide) (by decide) (by omega) (by omega)
  · exact boundedRestrictedCount_pos_of_mem (by omega) hmem (two_le_valTwo_bound (by omega))

/-- Exact support characterization of `coeffH`:
`0 < coeffH n ↔ n = 0 ∨ n = 3 ∨ 7 ≤ n`. -/
theorem coeffH_pos_iff (n : ℕ) : 0 < coeffH n ↔ n = 0 ∨ n = 3 ∨ 7 ≤ n := by
  by_cases hn : 7 ≤ n
  · exact iff_of_true (coeffH_pos_of_ge_seven hn) (Or.inr (Or.inr hn))
  · have hn6 : n ≤ 6 := by omega
    interval_cases n <;> simp

/-! ### Theorem 1: Factorization and Positivity of `C_k` -/

/-- Pentagonal-tail expression
$C_k(q) = \frac{\prod_{m \ge 1} (1 - q^{2 N_m})}{(q; q)_\infty} T_k(q)$. -/
theorem seriesC_eq_prodOneSubPow_mul_inv_mul_tail (R : Type*) [CommRing R] (k : ℕ) :
    seriesC R k =
      prodOneSubPow R (fun m ↦ 2 * halfExp m) * invPentagonalSeries R * pentagonalTail R k := by
  rw [seriesC_def, pentagonalTail_def]
  have h1 :
      1 - invPentagonalSeries R *
          ∑ r ∈ Finset.Icc (1 - (k : ℤ)) k,
            ((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r =
        invPentagonalSeries R * (pentagonalSeries R -
          ∑ r ∈ Finset.Icc (1 - (k : ℤ)) k,
            ((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r) := by
    rw [mul_sub, invPentagonalSeries_mul_pentagonalSeries]
  rw [h1]
  ring

/-- Multiplicative factorization $C_k(q) = H(q) \, B_k(q)$. -/
theorem seriesC_eq_seriesH_mul_seriesB (R : Type*) [CommRing R] (k : ℕ) :
    seriesC R k = seriesH R * seriesB R k := by
  rw [seriesC_eq_prodOneSubPow_mul_inv_mul_tail, seriesH_def, seriesB_def]
  calc
    prodOneSubPow R (fun m ↦ 2 * halfExp m) * invPentagonalSeries R * pentagonalTail R k
        = (poly145 R * inv145Series R) *
            (prodOneSubPow R (fun m ↦ 2 * halfExp m) * invPentagonalSeries R *
              pentagonalTail R k) := by
          rw [poly145_mul_inv145Series, one_mul]
    _ = poly145 R * prodOneSubPow R (fun m ↦ 2 * halfExp m) * invPentagonalSeries R *
          (inv145Series R * pentagonalTail R k) := by ring

/-- Initial coefficients of `seriesB R k`:
`b_k(g_k) = b_k(g_k + 1) = b_k(g_k + 2) = 1` for `k ≥ 1`,
`b_k(g_k + 3) = 1` for `k ≥ 2`, `b_1(g_1 + 3) = b_1(5) = 0`, and `b_1(8) = 1`. -/
theorem coeff_seriesB_low_values (R : Type*) [CommRing R] :
    (∀ k, 1 ≤ k → (seriesB R k).coeff (genPentagonal k) = 1) ∧
      (∀ k, 1 ≤ k → (seriesB R k).coeff (genPentagonal k + 1) = 1) ∧
      (∀ k, 1 ≤ k → (seriesB R k).coeff (genPentagonal k + 2) = 1) ∧
      (∀ k, 2 ≤ k → (seriesB R k).coeff (genPentagonal k + 3) = 1) ∧
      (seriesB R 1).coeff (genPentagonal 1 + 3) = 0 ∧
      (seriesB R 1).coeff 8 = 1 := by
  simp_rw [seriesB_eq_pentagonalTailQuot145]
  refine ⟨?_, ?_, ?_, ?_, ?_, coeff_pentagonalTailQuot145_one_eight R⟩
  · intro k hk
    simpa using coeff_pentagonalTailQuot145_add_of_lt R k (t := 0) (by omega)
  · intro k hk
    rw [coeff_pentagonalTailQuot145_add_of_lt R k (by omega), countParts145_one, Nat.cast_one]
  · intro k hk
    rw [coeff_pentagonalTailQuot145_add_of_lt R k (by omega), countParts145_two, Nat.cast_one]
  · intro k hk
    rw [coeff_pentagonalTailQuot145_add_of_lt R k (by omega), countParts145_three, Nat.cast_one]
  · rw [pentagonalTailQuot145_def, PowerSeries.coeff_mul, genPentagonal_one]
    change (∑ xy ∈ Finset.antidiagonal 5,
      (pentagonalTail R 1).coeff xy.1 * (inv145Series R).coeff xy.2) = 0
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hzero : ∀ {i : ℕ}, i < 12 → i ≠ 2 → i ≠ 5 → i ≠ 7 →
        (pentagonalTail R 1).coeff i = 0 := fun hi h2 h5 h7 ↦
      coeff_pentagonalTail_eq_zero_of_lt_five_mul_add_five R 1 (by simpa using hi) h2 h5 h7
    have hc0 : (pentagonalTail R 1).coeff 0 = 0 :=
      hzero (by decide) (by decide) (by decide) (by decide)
    have hc1 : (pentagonalTail R 1).coeff 1 = 0 :=
      hzero (by decide) (by decide) (by decide) (by decide)
    have hc3 : (pentagonalTail R 1).coeff 3 = 0 :=
      hzero (by decide) (by decide) (by decide) (by decide)
    have hc4 : (pentagonalTail R 1).coeff 4 = 0 :=
      hzero (by decide) (by decide) (by decide) (by decide)
    have hc2 : (pentagonalTail R 1).coeff 2 = 1 := by
      simpa using coeff_pentagonalTail_genPentagonal R 1
    have hc5 : (pentagonalTail R 1).coeff 5 = -1 := by
      simpa using coeff_pentagonalTail_add_two_mul_add_one R 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hc0, hc1, hc2, hc3, hc4, hc5]
    simp [coeff_inv145Series]

/-- Nonnegativity of all coefficients of `seriesC ℤ k`:
for every $k \ge 1$ and $n \ge 0$, `0 ≤ (seriesC ℤ k).coeff n`. -/
theorem coeff_seriesC_nonneg {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    0 ≤ (seriesC ℤ k).coeff n := by
  rw [seriesC_eq_seriesH_mul_seriesB, PowerSeries.coeff_mul]
  refine Finset.sum_nonneg fun xy _ ↦ ?_
  rw [coeff_seriesH_int]
  exact mul_nonneg (coeffH_nonneg _) (coeff_seriesB_nonneg hk xy.2)

/-- Canonical `ℕ⟦X⟧` coefficient lift of `seriesC R k`:
for every commutative ring `R` and every `k ≥ 1`, `seriesC R k` is the image of a power series
with nonnegative integer coefficients. -/
theorem seriesC_eq_mk_natCast (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    seriesC R k = PowerSeries.mk fun n ↦ (((seriesC ℤ k).coeff n).toNat : R) := by
  have hcast : seriesC R k = PowerSeries.map (Int.castRingHom R) (seriesC ℤ k) := by
    rw [map_seriesC]
  rw [hcast]
  ext n
  rw [coeff_map, coeff_mk]
  have hnn := coeff_seriesC_nonneg hk n
  have htoNat : (((seriesC ℤ k).coeff n).toNat : ℤ) = (seriesC ℤ k).coeff n :=
    Int.toNat_of_nonneg hnn
  have hcast_eq := congrArg (Int.castRingHom R) htoNat
  simpa only [map_natCast] using hcast_eq.symm

/-- All coefficients of `seriesC R k` of degree `< genPentagonal k` vanish. -/
theorem coeff_seriesC_eq_zero_of_lt (R : Type*) [CommRing R] {k n : ℕ} (hn : n < genPentagonal k) :
    (seriesC R k).coeff n = 0 := by
  rw [seriesC_eq_seriesH_mul_seriesB, seriesB_eq_pentagonalTailQuot145, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun xy hxy ↦ ?_
  have hxy2 : xy.2 ≤ n := Finset.mem_antidiagonal.mp hxy ▸ Nat.le_add_left xy.2 xy.1
  rw [coeff_pentagonalTailQuot145_eq_zero_of_lt R k (lt_of_le_of_lt hxy2 hn), mul_zero]

private lemma coeff_seriesC_pos_of_term {k n : ℕ} (ℓ : ℕ) (hk : 1 ≤ k) (hℓn : ℓ ≤ n)
    (hH : 0 < coeffH ℓ) (hB : 0 < (seriesB ℤ k).coeff (n - ℓ)) :
    0 < (seriesC ℤ k).coeff n := by
  rw [seriesC_eq_seriesH_mul_seriesB, PowerSeries.coeff_mul]
  simp_rw [coeff_seriesH_int]
  have hmem : (ℓ, n - ℓ) ∈ Finset.antidiagonal n :=
    Finset.mem_antidiagonal.mpr (Nat.add_sub_cancel' hℓn)
  have hnonneg : ∀ xy ∈ Finset.antidiagonal n,
      0 ≤ coeffH xy.1 * (seriesB ℤ k).coeff xy.2 := fun xy _ ↦
    mul_nonneg (coeffH_nonneg _) (coeff_seriesB_nonneg hk xy.2)
  have hsingle := Finset.single_le_sum hnonneg hmem
  dsimp only at hsingle
  exact lt_of_lt_of_le (mul_pos hH hB) hsingle

/-- Exact positivity characterization for `seriesC ℤ k`:
for every $k \ge 1$ and $n \ge 0$, `0 < (seriesC ℤ k).coeff n ↔ genPentagonal k ≤ n`. -/
theorem coeff_seriesC_pos_iff {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    0 < (seriesC ℤ k).coeff n ↔ genPentagonal k ≤ n := by
  constructor
  · intro hpos
    by_contra hlt
    rw [not_le] at hlt
    rw [coeff_seriesC_eq_zero_of_lt ℤ hlt] at hpos
    exact lt_irrefl 0 hpos
  · intro hge
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hlow := coeff_seriesB_low_values ℤ
    have hb0 : 0 < (seriesB ℤ k).coeff (genPentagonal k) := by
      rw [hlow.1 k hk]; exact zero_lt_one
    have hb1 : 0 < (seriesB ℤ k).coeff (genPentagonal k + 1) := by
      rw [hlow.2.1 k hk]; exact zero_lt_one
    have hb2 : 0 < (seriesB ℤ k).coeff (genPentagonal k + 2) := by
      rw [hlow.2.2.1 k hk]; exact zero_lt_one
    rcases lt_or_ge r 7 with hr7 | hr7
    · interval_cases r
      · exact coeff_seriesC_pos_of_term 0 hk (by omega) (by simp) (by simpa using hb0)
      · exact coeff_seriesC_pos_of_term 0 hk (by omega) (by simp)
          (by simpa [Nat.sub_zero] using hb1)
      · exact coeff_seriesC_pos_of_term 0 hk (by omega) (by simp)
          (by simpa [Nat.sub_zero] using hb2)
      · exact coeff_seriesC_pos_of_term 3 hk (by omega) (by simp)
          (by simpa [Nat.add_sub_cancel] using hb0)
      · exact coeff_seriesC_pos_of_term 3 hk (by omega) (by simp)
          (by simpa [show genPentagonal k + 4 - 3 = genPentagonal k + 1 by omega] using hb1)
      · exact coeff_seriesC_pos_of_term 3 hk (by omega) (by simp)
          (by simpa [show genPentagonal k + 5 - 3 = genPentagonal k + 2 by omega] using hb2)
      · by_cases hk2 : 2 ≤ k
        · have hb3 : 0 < (seriesB ℤ k).coeff (genPentagonal k + 3) := by
            rw [hlow.2.2.2.1 k hk2]; exact zero_lt_one
          exact coeff_seriesC_pos_of_term 3 hk (by omega) (by simp)
            (by simpa [show genPentagonal k + 6 - 3 = genPentagonal k + 3 by omega] using hb3)
        · have hk1 : k = 1 := by omega
          subst hk1
          refine coeff_seriesC_pos_of_term 0 (by omega) (by omega) (by simp) ?_
          simp [genPentagonal_one]
    · refine coeff_seriesC_pos_of_term r hk (by omega) (coeffH_pos_of_ge_seven hr7) ?_
      simpa [show genPentagonal k + r - r = genPentagonal k by omega] using hb0

end Papers.arxiv_2609_25739
