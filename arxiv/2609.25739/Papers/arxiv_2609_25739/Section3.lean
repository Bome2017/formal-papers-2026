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
public import Papers.arxiv_2609_25739.Section2

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Section 3: Cubic-Partition Orbit Telescoping and Theorem 3 (`cubicSeriesC`)

Formalization of Section 3 and Theorem 3 of Saikia and
Sarma (`arXiv:2609.25739v1`):

- **Orbit analysis for `cubicF`**: `cubicXSeq` ($x_r = f^{(r)}(1)$), `cubicASeq`
  ($a_r = \nu_2(x_r)$), strictly increasing valuation recurrence
  `\eqref{eq:cubic-valuation-recurrence}`, omission of `2` `\eqref{eq:cubic-no-valuation-two}`,
  odd-multiplier equivariance `\eqref{eq:cubic-odd-scaling}`, explicit scaling identities
  `\eqref{eq:cubic-O5-scaling}` and `\eqref{eq:cubic-O4-scaling}`, and pairwise disjointness
  (`pairwiseDisjoint_cubicOrbit_145`).
- **Lemma 3 (`cubicSeriesH`, `cubicCoeffH`)**: product formula
  `\eqref{eq:H-cubic-product}`, nonnegativity `cubicCoeffH_nonneg`, exact low coefficients `0..8`
  (`1` at `0, 3, 6, 7` and `0` at `1, 2, 4, 5, 8`), positivity for `n ≥ 9`, and support
  characterization `cubicCoeffH_pos_iff` (`\eqref{eq:H-cubic-support}`).
- **Theorem 3**: factorization `\eqref{eq:C-cubic-tail}`,
  `\eqref{eq:C-cubic-factorization}`, nonnegativity `coeff_cubicSeriesC_nonneg`, canonical `ℕ⟦X⟧`
  lift `cubicSeriesC_eq_mk_natCast`, and exact support characterization
  `coeff_cubicSeriesC_pos_iff`.

## Main declarations

- `Papers.arxiv_2609_25739.cubicOrbitSet145`, `Papers.arxiv_2609_25739.cubicXSeq`,
  `Papers.arxiv_2609_25739.cubicASeq`, `Papers.arxiv_2609_25739.cubicASeq_succ`,
  `Papers.arxiv_2609_25739.strictMono_cubicASeq`, `Papers.arxiv_2609_25739.cubicASeq_ne_two`,
  `Papers.arxiv_2609_25739.cubicF_odd_mul`, `Papers.arxiv_2609_25739.cubicF_iterate_five`,
  `Papers.arxiv_2609_25739.cubicF_iterate_four`,
  `Papers.arxiv_2609_25739.pairwiseDisjoint_cubicOrbit_145`.
- `Papers.arxiv_2609_25739.cubicSeriesH`, `Papers.arxiv_2609_25739.cubicCoeffH`,
  `Papers.arxiv_2609_25739.cubicSeriesH_eq_boundedRestrictedSeries`,
  `Papers.arxiv_2609_25739.hasProd_cubicSeriesH`, `Papers.arxiv_2609_25739.cubicCoeffH_nonneg`,
  `Papers.arxiv_2609_25739.cubicCoeffH_pos_of_ge_nine`,
  `Papers.arxiv_2609_25739.cubicCoeffH_pos_iff`.
- `Papers.arxiv_2609_25739.cubicSeriesC_eq_cubicP_mul_inv_mul_tail`,
  `Papers.arxiv_2609_25739.cubicSeriesC_eq_cubicSeriesH_mul_seriesB`,
  `Papers.arxiv_2609_25739.coeff_cubicSeriesC_nonneg`,
  `Papers.arxiv_2609_25739.cubicSeriesC_eq_mk_natCast`,
  `Papers.arxiv_2609_25739.coeff_cubicSeriesC_eq_zero_of_lt`,
  `Papers.arxiv_2609_25739.coeff_cubicSeriesC_pos_iff`.

## Source correspondence

Corresponds to Section 3 (`\label{sec:main3}`, `edit.tex:756–1039`,
including Lemma 3 `\label{lem:H-cubic}`) and Theorem 3 (`\label{thm:main3}`, `edit.tex:250–267`)
in `arXiv:2609.25739v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25739

open PowerSeries Nat.Partition
open scoped Finset PowerSeries.WithPiTopology

/-! ### Orbit Analysis for `cubicF` (`\mathcal{O}^{\mathrm{t}}_s` and `\mathcal{R}_{\mathrm{t}}`) -/

/-- The union $\mathcal{R}_{\mathrm{t}} = \mathcal{O}^{\mathrm{t}}_1 \cup \mathcal{O}^{\mathrm{t}}_4
\cup \mathcal{O}^{\mathrm{t}}_5$ of the three forward orbits under `cubicF`. -/
noncomputable def cubicOrbitSet145 : Set ℕ :=
  orbit cubicF 1 ∪ orbit cubicF 4 ∪ orbit cubicF 5

/-- Definitional unfolding of `cubicOrbitSet145`. -/
lemma cubicOrbitSet145_def :
    cubicOrbitSet145 = orbit cubicF 1 ∪ orbit cubicF 4 ∪ orbit cubicF 5 := by rfl

@[simp, grind =]
lemma mem_cubicOrbitSet145 (m : ℕ) :
    m ∈ cubicOrbitSet145 ↔ m ∈ orbit cubicF 1 ∨ m ∈ orbit cubicF 4 ∨ m ∈ orbit cubicF 5 := by
  rw [cubicOrbitSet145_def]
  simp only [Set.mem_union]
  tauto

/-- The forward orbit sequence $x_r := f^{(r)}(1)$ under `cubicF`. -/
noncomputable def cubicXSeq (r : ℕ) : ℕ :=
  cubicF^[r] 1

/-- Definitional unfolding of `cubicXSeq`. -/
lemma cubicXSeq_def (r : ℕ) : cubicXSeq r = cubicF^[r] 1 := by rfl

/-- The $2$-adic valuation sequence $a_r := \nu_2(x_r)$. -/
noncomputable def cubicASeq (r : ℕ) : ℕ :=
  valTwo (cubicXSeq r)

/-- Definitional unfolding of `cubicASeq`. -/
lemma cubicASeq_def (r : ℕ) : cubicASeq r = valTwo (cubicXSeq r) := by rfl

/-- Lower bound `1 ≤ cubicXSeq r` for all `r : ℕ`. -/
lemma one_le_cubicXSeq (r : ℕ) : 1 ≤ cubicXSeq r := by
  rw [cubicXSeq_def]
  exact one_le_iterate (fun m hm ↦ lt_cubicF hm) (by decide) r

/-- Nonzeroness `cubicXSeq r ≠ 0` for all `r : ℕ`. -/
lemma cubicXSeq_ne_zero (r : ℕ) : cubicXSeq r ≠ 0 := by
  have := one_le_cubicXSeq r
  omega

@[simp, grind =] lemma cubicXSeq_zero : cubicXSeq 0 = 1 := by rfl
@[simp, grind =] lemma cubicXSeq_one : cubicXSeq 1 = 2 := by
  rw [cubicXSeq_def, Function.iterate_one, cubicF_one]
@[simp, grind =] lemma cubicXSeq_two : cubicXSeq 2 = 8 := by
  rw [cubicXSeq_def, Function.iterate_succ_apply', Function.iterate_one, cubicF_one, cubicF_two]
@[simp, grind =] lemma cubicXSeq_three : cubicXSeq 3 = 64 := by
  rw [cubicXSeq_def, Function.iterate_succ_apply', ← cubicXSeq_def, cubicXSeq_two, cubicF_eight]

@[simp, grind =] lemma cubicASeq_zero : cubicASeq 0 = 0 := by simp [cubicASeq_def]
@[simp, grind =] lemma cubicASeq_one : cubicASeq 1 = 1 := by simp [cubicASeq_def]
@[simp, grind =] lemma cubicASeq_two : cubicASeq 2 = 3 := by
  rw [cubicASeq_def, cubicXSeq_two, show (8 : ℕ) = 2 ^ 3 by decide, valTwo_two_pow]

/-- Valuation recurrence $a_{r + 1} = 1 + a_r + \nu_2(a_r + 1)$ for `cubicASeq`. -/
theorem cubicASeq_succ (r : ℕ) :
    cubicASeq (r + 1) = 1 + cubicASeq r + valTwo (cubicASeq r + 1) := by
  rw [cubicASeq_def, cubicXSeq_def, Function.iterate_succ_apply', ← cubicXSeq_def, cubicF_eq,
    cubicASeq_def]
  have hx0 : cubicXSeq r ≠ 0 := cubicXSeq_ne_zero r
  have ha0 : valTwo (cubicXSeq r) + 1 ≠ 0 := by omega
  rw [mul_assoc, valTwo_two_mul (mul_ne_zero hx0 ha0), valTwo_mul hx0 ha0]
  omega

/-- Strict monotonicity of $a_r = \nu_2(f^{(r)}(1))$. -/
lemma strictMono_cubicASeq : StrictMono cubicASeq :=
  strictMono_nat_of_lt_succ fun r ↦ by
    rw [cubicASeq_succ]
    omega

/-- Omission of `2` from the valuation sequence: `cubicASeq r ≠ 2` for every `r : ℕ`. -/
theorem cubicASeq_ne_two (r : ℕ) : cubicASeq r ≠ 2 := by
  rcases lt_trichotomy r 2 with hlt | rfl | hgt
  · interval_cases r <;> simp
  · simp
  · have hmono : cubicASeq 2 < cubicASeq r := strictMono_cubicASeq hgt
    rw [cubicASeq_two] at hmono
    omega

/-- Odd-multiplier equivariance: for odd `u`, `cubicF (u * m) = u * cubicF m`. -/
theorem cubicF_odd_mul {u : ℕ} (hu : Odd u) (m : ℕ) :
    cubicF (u * m) = u * cubicF m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [cubicF_eq, cubicF_eq, valTwo_odd_mul hu hm]
    ring

/-- Iterate odd-multiplier equivariance: for odd `u`, `cubicF^[r] (u * m) = u * cubicF^[r] m`. -/
lemma cubicF_iterate_odd_mul {u : ℕ} (hu : Odd u) (m r : ℕ) :
    cubicF^[r] (u * m) = u * cubicF^[r] m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, cubicF_odd_mul hu]

/-- Orbit scaling from `5`: `cubicF^[r] 5 = 5 * cubicXSeq r` for all `r : ℕ`. -/
theorem cubicF_iterate_five (r : ℕ) : cubicF^[r] 5 = 5 * cubicXSeq r := by
  rw [show (5 : ℕ) = 5 * 1 by decide, cubicF_iterate_odd_mul (by decide : Odd 5), cubicXSeq_def]

/-- Orbit scaling from `4`: `cubicF^[r] 4 = 3 * cubicXSeq (r + 1)` for `1 ≤ r`. -/
theorem cubicF_iterate_four {r : ℕ} (hr : 1 ≤ r) :
    cubicF^[r] 4 = 3 * cubicXSeq (r + 1) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Function.iterate_succ_apply, cubicF_four, show (24 : ℕ) = 3 * 8 by decide,
    cubicF_iterate_odd_mul (by decide : Odd 3), ← cubicXSeq_two, cubicXSeq_def,
    ← Function.iterate_add_apply, cubicXSeq_def]

/-- The only odd elements of `cubicOrbitSet145` are `1` and `5`. -/
lemma mem_cubicOrbitSet145_of_odd {m : ℕ} (hm_odd : Odd m) (hm : m ∈ cubicOrbitSet145) :
    m = 1 ∨ m = 5 := by
  rw [mem_cubicOrbitSet145] at hm
  simp only [mem_orbit] at hm
  rcases hm with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · cases r with
    | zero => left; rfl
    | succ r =>
      exfalso
      rw [Function.iterate_succ_apply'] at hm_odd
      exact (Nat.not_even_iff_odd.mpr hm_odd) (even_cubicF _)
  · cases r with
    | zero =>
      exfalso
      exact (Nat.not_even_iff_odd.mpr hm_odd) (by decide : Even 4)
    | succ r =>
      exfalso
      rw [Function.iterate_succ_apply'] at hm_odd
      exact (Nat.not_even_iff_odd.mpr hm_odd) (even_cubicF _)
  · cases r with
    | zero => right; rfl
    | succ r =>
      exfalso
      rw [Function.iterate_succ_apply'] at hm_odd
      exact (Nat.not_even_iff_odd.mpr hm_odd) (even_cubicF _)

/-- Pairwise disjointness of $\mathcal{O}^{\mathrm{t}}_1$, $\mathcal{O}^{\mathrm{t}}_4$, and
$\mathcal{O}^{\mathrm{t}}_5$ under `cubicF`. -/
theorem pairwiseDisjoint_cubicOrbit_145 :
    ({1, 4, 5} : Set ℕ).PairwiseDisjoint (orbit cubicF) := by
  have hnot15 : Disjoint (orbit cubicF 1) (orbit cubicF 5) := by
    rw [Set.disjoint_left]
    intro x hx1 hx5
    rw [mem_orbit] at hx1 hx5
    obtain ⟨r, hr⟩ := hx1
    obtain ⟨s, hs⟩ := hx5
    have hr' : cubicXSeq r = x := by rw [cubicXSeq_def, hr]
    have hs' : 5 * cubicXSeq s = x := by rw [← cubicF_iterate_five]; exact hs
    have heq : cubicXSeq r = 5 * cubicXSeq s := hr'.trans hs'.symm
    have hval := congrArg valTwo heq
    rw [valTwo_odd_mul (by decide : Odd 5) (cubicXSeq_ne_zero s)] at hval
    have hrs : r = s := strictMono_cubicASeq.injective hval
    subst hrs
    have hpos : 0 < cubicXSeq r := one_le_cubicXSeq r
    omega
  have hnot14 : Disjoint (orbit cubicF 1) (orbit cubicF 4) := by
    rw [Set.disjoint_left]
    intro x hx1 hx4
    rw [mem_orbit] at hx1 hx4
    obtain ⟨s, hs⟩ := hx1
    obtain ⟨r, hr⟩ := hx4
    have hs' : cubicXSeq s = x := by rw [cubicXSeq_def, hs]
    cases r with
    | zero =>
      have hx4' : x = 4 := hr.symm
      rw [hx4'] at hs'
      have hval := congrArg valTwo hs'
      have h4 : valTwo 4 = 2 := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, valTwo_two_pow]
      rw [← cubicASeq_def, h4] at hval
      exact cubicASeq_ne_two s hval
    | succ r =>
      have hr' : 3 * cubicXSeq (r + 2) = x := by
        rw [← cubicF_iterate_four (Nat.succ_pos r)]
        exact hr
      have heq : cubicXSeq s = 3 * cubicXSeq (r + 2) := hs'.trans hr'.symm
      have hval := congrArg valTwo heq
      rw [valTwo_odd_mul (by decide : Odd 3) (cubicXSeq_ne_zero (r + 2))] at hval
      have hrs : s = r + 2 := strictMono_cubicASeq.injective hval
      rw [hrs] at heq
      have hpos : 0 < cubicXSeq (r + 2) := one_le_cubicXSeq (r + 2)
      omega
  have hnot54 : Disjoint (orbit cubicF 5) (orbit cubicF 4) := by
    rw [Set.disjoint_left]
    intro x hx5 hx4
    rw [mem_orbit] at hx5 hx4
    obtain ⟨s, hs⟩ := hx5
    obtain ⟨r, hr⟩ := hx4
    have hs' : 5 * cubicXSeq s = x := by rw [← cubicF_iterate_five]; exact hs
    cases r with
    | zero =>
      have hx4' : x = 4 := hr.symm
      rw [hx4'] at hs'
      have hval := congrArg valTwo hs'
      have h4 : valTwo 4 = 2 := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, valTwo_two_pow]
      rw [valTwo_odd_mul (by decide : Odd 5) (cubicXSeq_ne_zero s),
        ← cubicASeq_def, h4] at hval
      exact cubicASeq_ne_two s hval
    | succ r =>
      have hr' : 3 * cubicXSeq (r + 2) = x := by
        rw [← cubicF_iterate_four (Nat.succ_pos r)]
        exact hr
      have heq : 5 * cubicXSeq s = 3 * cubicXSeq (r + 2) := hs'.trans hr'.symm
      have hval := congrArg valTwo heq
      rw [valTwo_odd_mul (by decide : Odd 5) (cubicXSeq_ne_zero s),
        valTwo_odd_mul (by decide : Odd 3) (cubicXSeq_ne_zero (r + 2))] at hval
      have hrs : s = r + 2 := strictMono_cubicASeq.injective hval
      rw [hrs] at heq
      have hpos : 0 < cubicXSeq (r + 2) := one_le_cubicXSeq (r + 2)
      omega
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

/-! ### Lemma 3: The Series `H_{\mathrm{t}}(q)` and Its Exact Coefficient Support -/

/-- The auxiliary cubic series
$H_{\mathrm{t}}(q) := (1 - q)(1 - q^4)(1 - q^5)
\frac{\mathcal{P}_{\mathrm{t}}(q)}{(q; q)_\infty}$. -/
noncomputable def cubicSeriesH (R : Type*) [CommRing R] : R⟦X⟧ :=
  poly145 R * cubicP R * invPentagonalSeries R

/-- Definitional unfolding of `cubicSeriesH`. -/
lemma cubicSeriesH_def (R : Type*) [CommRing R] :
    cubicSeriesH R = poly145 R * cubicP R * invPentagonalSeries R := by rfl

@[simp, grind =]
lemma map_cubicSeriesH {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (cubicSeriesH R) = cubicSeriesH S := by
  rw [cubicSeriesH_def, cubicSeriesH_def, map_mul, map_mul, map_poly145, map_cubicP,
    map_invPentagonalSeries]

/-- The `n`-th integer coefficient $h_{\mathrm{t}}(n) := [q^n] H_{\mathrm{t}}(q)$ defined by
$H_{\mathrm{t}}(q) = \sum_{n \ge 0} h_{\mathrm{t}}(n) q^n$. -/
noncomputable def cubicCoeffH (n : ℕ) : ℤ :=
  (cubicSeriesH ℤ).coeff n

/-- Definitional unfolding of `cubicCoeffH`. -/
lemma cubicCoeffH_def (n : ℕ) : cubicCoeffH n = (cubicSeriesH ℤ).coeff n := by rfl

@[simp, grind =]
lemma coeff_cubicSeriesH_int (n : ℕ) : (cubicSeriesH ℤ).coeff n = cubicCoeffH n := by
  rw [cubicCoeffH_def]

/-- Relation $H_{\mathrm{t}}(q) = D(q) \sum_{n \ge 0} \ddot{a}(n) q^n$. -/
theorem cubicSeriesH_eq_poly145_mul_aDdotSeries (R : Type*) [CommRing R] :
    cubicSeriesH R = poly145 R * aDdotSeries R := by
  rw [cubicSeriesH_def, aDdotSeries_eq_cubicP_mul_inv, mul_assoc]

private lemma prod_one_sub_145_cubic (R : Type*) [CommRing R] :
    (∏ s ∈ ({1, 4, 5} : Finset ℕ), (1 - (X : R⟦X⟧) ^ s)) = poly145 R := by
  have h1 : (1 : ℕ) ∉ ({4, 5} : Finset ℕ) := by decide
  have h4 : (4 : ℕ) ∉ ({5} : Finset ℕ) := by decide
  rw [Finset.prod_insert h1, Finset.prod_insert h4, Finset.prod_singleton, poly145_def]
  ring

private lemma biUnion_cubicOrbit_145 :
    (⋃ s ∈ ({1, 4, 5} : Finset ℕ), orbit cubicF s) = cubicOrbitSet145 := by
  ext m
  simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, mem_cubicOrbitSet145]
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
`cubicSeriesH R = boundedRestrictedSeries R (· ∉ cubicOrbitSet145) (fun m ↦ 2 * valTwo m + 2)`.
-/
theorem cubicSeriesH_eq_boundedRestrictedSeries (R : Type*) [CommRing R] :
    cubicSeriesH R =
      boundedRestrictedSeries R (fun m ↦ m ∉ cubicOrbitSet145) (fun m ↦ 2 * valTwo m + 2) := by
  have horb := prod_one_sub_pow_mul_orbit_eq R (e := cubicF) (c := fun m ↦ 2 * valTwo m + 2)
    ({1, 4, 5} : Finset ℕ) (fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      omega)
    (fun m hm ↦ lt_cubicF hm)
    (fun m _ ↦ by rw [cubicF_eq]; ring)
    (by
      convert pairwiseDisjoint_cubicOrbit_145 using 1
      ext x
      simp)
  rw [prod_one_sub_145_cubic, biUnion_cubicOrbit_145, prodOneSubPow_cubicF_eq_cubicP] at horb
  calc
    cubicSeriesH R = (poly145 R * cubicP R) * invPentagonalSeries R := by rw [cubicSeriesH_def]
    _ = (boundedRestrictedSeries R (fun m ↦ m ∉ cubicOrbitSet145)
          (fun m ↦ 2 * valTwo m + 2) * pentagonalSeries R) * invPentagonalSeries R := by
      rw [horb]
    _ = boundedRestrictedSeries R (fun m ↦ m ∉ cubicOrbitSet145)
          (fun m ↦ 2 * valTwo m + 2) := by
      rw [mul_assoc, pentagonalSeries_mul_invPentagonalSeries, mul_one]

/-- Combinatorial partition-counting formula for `cubicCoeffH n`: number of partitions of `n`
into allowed parts `m ∉ cubicOrbitSet145` with multiplicity at most `2 * valTwo m + 1`. -/
theorem cubicCoeffH_eq_boundedRestrictedCount (n : ℕ) :
    cubicCoeffH n =
      (boundedRestrictedCount (fun m ↦ m ∉ cubicOrbitSet145)
        (fun m ↦ 2 * valTwo m + 2) n : ℤ) := by
  rw [cubicCoeffH_def, cubicSeriesH_eq_boundedRestrictedSeries, coeff_boundedRestrictedSeries]

/-- Nonnegativity $h_{\mathrm{t}}(n) \ge 0$ of all coefficients of $H_{\mathrm{t}}(q)$. -/
theorem cubicCoeffH_nonneg (n : ℕ) : 0 ≤ cubicCoeffH n := by
  rw [cubicCoeffH_eq_boundedRestrictedCount]
  exact Int.natCast_nonneg _

/-- Infinite product representation
$H_{\mathrm{t}}(q) = \prod_{m \notin \mathcal{R}_{\mathrm{t}}}
\bigl(1 + q^m + \cdots + q^{(2\nu_2(m) + 1)m}\bigr)$ in `PowerSeries.WithPiTopology`. -/
theorem hasProd_cubicSeriesH (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd
      (fun m : {m : ℕ // 1 ≤ m ∧ m ∉ cubicOrbitSet145} ↦
        ∑ j ∈ Finset.range (2 * valTwo m.1 + 2), (X : R⟦X⟧) ^ (m.1 * j))
      (cubicSeriesH R) := by
  classical
  rw [cubicSeriesH_eq_boundedRestrictedSeries]
  have h := hasProd_boundedRestrictedSeries R (fun m ↦ m ∉ cubicOrbitSet145)
    (fun m ↦ 2 * valTwo m + 2) (fun _ _ ↦ by omega)
  let f : ℕ → R⟦X⟧ :=
    fun k ↦
      if k + 1 ∉ cubicOrbitSet145 then geomFactor R (k + 1) (2 * valTwo (k + 1) + 2) else 1
  let φ : {m : ℕ // 1 ≤ m ∧ m ∉ cubicOrbitSet145} → ℕ := fun m ↦ m.1 - 1
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    Subtype.ext (by have := a.2.1; have := b.2.1; dsimp only [φ] at hab; omega)
  have hcomp :
      (fun m : {m : ℕ // 1 ≤ m ∧ m ∉ cubicOrbitSet145} ↦
        ∑ j ∈ Finset.range (2 * valTwo m.1 + 2), (X : R⟦X⟧) ^ (m.1 * j)) = f ∘ φ := by
    funext m
    have hm1 : 1 ≤ m.1 := m.2.1
    have hme : m.1 - 1 + 1 = m.1 := Nat.sub_add_cancel hm1
    simp only [Function.comp_apply, f, φ, hme, ite_eq_left m.2.2, geomFactor_def]
  rw [hcomp, hφ_inj.hasProd_iff]
  · exact h
  · intro k hk
    have hnot : k + 1 ∈ cubicOrbitSet145 := by
      by_contra hmem
      exact hk ⟨⟨k + 1, Nat.succ_pos k, hmem⟩, rfl⟩
    simp only [f, hnot, not_true_eq_false, ↓reduceIte]

/-- Infinite `tprod` product representation of `cubicSeriesH R` over any Hausdorff commutative
ring `R`. -/
theorem cubicSeriesH_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    cubicSeriesH R =
      ∏' m : {m : ℕ // 1 ≤ m ∧ m ∉ cubicOrbitSet145},
        ∑ j ∈ Finset.range (2 * valTwo m.1 + 2), (X : R⟦X⟧) ^ (m.1 * j) :=
  (hasProd_cubicSeriesH R).tprod_eq.symm

/-- Canonical `ℕ⟦X⟧` lift of `cubicSeriesH R` over any commutative ring `R`. -/
theorem cubicSeriesH_eq_mk_natCast (R : Type*) [CommRing R] :
    cubicSeriesH R = PowerSeries.mk fun n ↦ ((cubicCoeffH n).toNat : R) := by
  have hcast : cubicSeriesH R = PowerSeries.map (Int.castRingHom R) (cubicSeriesH ℤ) := by
    rw [map_cubicSeriesH]
  rw [hcast]
  ext n
  rw [coeff_map, coeff_mk, coeff_cubicSeriesH_int]
  have htoNat : ((cubicCoeffH n).toNat : ℤ) = cubicCoeffH n :=
    Int.toNat_of_nonneg (cubicCoeffH_nonneg n)
  have hcast_eq := congrArg (Int.castRingHom R) htoNat
  simpa only [map_natCast] using hcast_eq.symm

private lemma mem_cubicOrbitSet145_of_le_eight {m : ℕ} (hm8 : m ≤ 8) :
    m ∈ cubicOrbitSet145 ↔ m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 5 ∨ m = 8 := by
  constructor
  · intro hm
    rw [mem_cubicOrbitSet145] at hm
    simp only [mem_orbit] at hm
    rcases hm with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hr : r ≤ 2 := by
        by_contra hlt
        have hmono := (strictMono_iterate (fun x hx ↦ lt_cubicF hx) (by decide : 1 ≤ 1)).monotone
          (show 3 ≤ r by omega)
        have h3 : cubicF^[3] 1 = 64 := cubicXSeq_three
        omega
      interval_cases r
      · left; rfl
      · right; left; exact cubicXSeq_one
      · right; right; right; right; exact cubicXSeq_two
    · have hr : r = 0 := by
        by_contra hne
        have hmono := (strictMono_iterate (fun x hx ↦ lt_cubicF hx) (by decide : 1 ≤ 4)).monotone
          (show 1 ≤ r by omega)
        have h1 : cubicF^[1] 4 = 24 := by simp
        omega
      subst hr
      right; right; left; rfl
    · have hr : r = 0 := by
        by_contra hne
        have hmono := (strictMono_iterate (fun x hx ↦ lt_cubicF hx) (by decide : 1 ≤ 5)).monotone
          (show 1 ≤ r by omega)
        have h1 : cubicF^[1] 5 = 10 := by simp
        omega
      subst hr
      right; right; right; left; rfl
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · rw [mem_cubicOrbitSet145]; left; rw [mem_orbit]; exact ⟨0, rfl⟩
    · rw [mem_cubicOrbitSet145]; left; rw [mem_orbit]; exact ⟨1, cubicXSeq_one⟩
    · rw [mem_cubicOrbitSet145]; right; left; rw [mem_orbit]; exact ⟨0, rfl⟩
    · rw [mem_cubicOrbitSet145]; right; right; rw [mem_orbit]; exact ⟨0, rfl⟩
    · rw [mem_cubicOrbitSet145]; left; rw [mem_orbit]; exact ⟨2, cubicXSeq_two⟩

private lemma cubicCoeffH_eq_small {n : ℕ} (hn : n ≤ 8) :
    cubicCoeffH n =
      ((1 + (X : ℤ⟦X⟧) ^ 3 + (X : ℤ⟦X⟧) ^ 6 + (X : ℤ⟦X⟧) ^ 7).coeff n) := by
  classical
  rw [cubicCoeffH_def, cubicSeriesH_eq_boundedRestrictedSeries,
    coeff_boundedRestrictedSeries_eq_prod_range ℤ
      (fun m ↦ m ∉ cubicOrbitSet145) (fun m ↦ 2 * valTwo m + 2)
      (fun _ _ ↦ by omega) hn]
  have hmems :
      1 ∈ cubicOrbitSet145 ∧ 2 ∈ cubicOrbitSet145 ∧ 3 ∉ cubicOrbitSet145 ∧
        4 ∈ cubicOrbitSet145 ∧ 5 ∈ cubicOrbitSet145 ∧ 6 ∉ cubicOrbitSet145 ∧
        7 ∉ cubicOrbitSet145 ∧ 8 ∈ cubicOrbitSet145 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [mem_cubicOrbitSet145_of_le_eight (by decide)] <;> decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hmems
  have hprod :
      (∏ m ∈ Finset.range 8,
        if m + 1 ∉ cubicOrbitSet145 then
          geomFactor ℤ (m + 1) (2 * valTwo (m + 1) + 2)
        else 1) =
        geomFactor ℤ 3 2 * geomFactor ℤ 6 4 * geomFactor ℤ 7 2 := by
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
    rw [ite_eq_right (not_not.mpr h1), ite_eq_right (not_not.mpr h2),
      ite_eq_left h3, ite_eq_right (not_not.mpr h4), ite_eq_right (not_not.mpr h5),
      ite_eq_left h6, ite_eq_left h7, ite_eq_right (not_not.mpr h8)]
    have hv3 : 2 * valTwo 3 + 2 = 2 := by
      rw [valTwo_eq_zero_of_odd (by decide : Odd 3)]
    have hv6 : 2 * valTwo 6 + 2 = 4 := by
      rw [show (6 : ℕ) = 2 ^ 1 * 3 by decide, valTwo_two_pow_mul_odd (by decide : Odd 3)]
    have hv7 : 2 * valTwo 7 + 2 = 2 := by
      rw [valTwo_eq_zero_of_odd (by decide : Odd 7)]
    rw [hv3, hv6, hv7]
    ring
  rw [hprod]
  have hdvd : (X : ℤ⟦X⟧) ^ 9 ∣
      (geomFactor ℤ 3 2 * geomFactor ℤ 6 4 * geomFactor ℤ 7 2) -
        (1 + (X : ℤ⟦X⟧) ^ 3 + (X : ℤ⟦X⟧) ^ 6 + (X : ℤ⟦X⟧) ^ 7) := by
    rw [geomFactor_def, geomFactor_def, geomFactor_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      mul_zero, pow_zero, mul_one]
    have hexp :
        ((1 : ℤ⟦X⟧) + X ^ 3) * (1 + X ^ (6 * 1) + X ^ (6 * 2) + X ^ (6 * 3)) * (1 + X ^ 7) -
          (1 + X ^ 3 + X ^ 6 + X ^ 7) =
        X ^ 9 * (X ^ 0 + X ^ 1 + X ^ 3 + X ^ 4 + X ^ 6 + X ^ 7 + X ^ 9 + X ^ 10 + X ^ 12 +
          X ^ 13 + X ^ 16 + X ^ 19) := by
      ring
    rw [hexp]
    exact dvd_mul_right _ _
  have hc := X_pow_dvd_iff.mp hdvd n (by omega)
  rwa [map_sub, sub_eq_zero] at hc

private lemma cubicCoeffH_of_le_eight {n : ℕ} (hn : n ≤ 8) :
    cubicCoeffH n =
      (if n = 0 then 1 else 0) + (if n = 3 then 1 else 0) +
        (if n = 6 then 1 else 0) + (if n = 7 then 1 else 0) := by
  rw [cubicCoeffH_eq_small hn]
  simp only [map_add, coeff_one, coeff_X_pow]

@[simp, grind =] lemma cubicCoeffH_zero : cubicCoeffH 0 = 1 := by
  rw [cubicCoeffH_of_le_eight (by decide)]; decide

@[simp, grind =] lemma cubicCoeffH_one : cubicCoeffH 1 = 0 := by
  rw [cubicCoeffH_of_le_eight (by decide)]; decide

@[simp, grind =] lemma cubicCoeffH_two : cubicCoeffH 2 = 0 := by
  rw [cubicCoeffH_of_le_eight (by decide)]; decide

@[simp, grind =] lemma cubicCoeffH_three : cubicCoeffH 3 = 1 := by
  rw [cubicCoeffH_of_le_eight (by decide)]; decide

@[simp, grind =] lemma cubicCoeffH_four : cubicCoeffH 4 = 0 := by
  rw [cubicCoeffH_of_le_eight (by decide)]; decide

@[simp, grind =] lemma cubicCoeffH_five : cubicCoeffH 5 = 0 := by
  rw [cubicCoeffH_of_le_eight (by decide)]; decide

@[simp, grind =] lemma cubicCoeffH_six : cubicCoeffH 6 = 1 := by
  rw [cubicCoeffH_of_le_eight (by decide)]; decide

@[simp, grind =] lemma cubicCoeffH_seven : cubicCoeffH 7 = 1 := by
  rw [cubicCoeffH_of_le_eight (by decide)]; decide

@[simp, grind =] lemma cubicCoeffH_eight : cubicCoeffH 8 = 0 := by
  rw [cubicCoeffH_of_le_eight (by decide)]; decide

private lemma two_le_cubicBound (m : ℕ) : 2 ≤ 2 * valTwo m + 2 := by
  omega

private lemma not_mem_cubicOrbitSet145_of_odd_of_ne {m : ℕ} (hm : Odd m) (h1 : m ≠ 1)
    (h5 : m ≠ 5) :
    m ∉ cubicOrbitSet145 := fun hmem ↦ by
  rcases mem_cubicOrbitSet145_of_odd hm hmem with rfl | rfl <;> contradiction

/-- Strict positivity $h_{\mathrm{t}}(n) > 0$ for every $n \ge 9$. -/
theorem cubicCoeffH_pos_of_ge_nine {n : ℕ} (hn : 9 ≤ n) : 0 < cubicCoeffH n := by
  rw [cubicCoeffH_eq_boundedRestrictedCount, Int.natCast_pos]
  by_cases hmem : n ∈ cubicOrbitSet145
  · have heven : Even n := by
      by_contra hne
      rw [Nat.not_even_iff_odd] at hne
      rcases mem_cubicOrbitSet145_of_odd hne hmem with rfl | rfl <;> omega
    have hodd : Odd (n - 3) := by
      rcases heven with ⟨k, rfl⟩
      refine ⟨k - 2, ?_⟩
      omega
    exact boundedRestrictedCount_pos_of_add_of_ne (by decide) (by omega) (by omega) (by omega)
      (not_mem_cubicOrbitSet145_of_odd_of_ne (by decide) (by decide) (by decide))
      (not_mem_cubicOrbitSet145_of_odd_of_ne hodd (by omega) (by omega))
      (two_le_cubicBound 3) (two_le_cubicBound (n - 3))
  · exact boundedRestrictedCount_pos_of_mem (by omega) hmem (two_le_cubicBound n)

/-- Exact support characterization of `cubicCoeffH`:
`0 < cubicCoeffH n ↔ n = 0 ∨ n = 3 ∨ n = 6 ∨ n = 7 ∨ 9 ≤ n`. -/
theorem cubicCoeffH_pos_iff (n : ℕ) :
    0 < cubicCoeffH n ↔ n = 0 ∨ n = 3 ∨ n = 6 ∨ n = 7 ∨ 9 ≤ n := by
  by_cases hn : 9 ≤ n
  · exact iff_of_true (cubicCoeffH_pos_of_ge_nine hn) (Or.inr (Or.inr (Or.inr (Or.inr hn))))
  · have hn8 : n ≤ 8 := by omega
    interval_cases n <;> simp

/-! ### Theorem 3: Factorization and Positivity of `\tilde{C}_k` -/

/-- Pentagonal-tail expression
$\tilde{C}_k(q) = \frac{\mathcal{P}_{\mathrm{t}}(q)}{(q; q)_\infty} T_k(q)$. -/
theorem cubicSeriesC_eq_cubicP_mul_inv_mul_tail (R : Type*) [CommRing R] (k : ℕ) :
    cubicSeriesC R k = cubicP R * invPentagonalSeries R * pentagonalTail R k := by
  rw [cubicSeriesC_def, pentagonalTail_def]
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

/-- Multiplicative factorization $\tilde{C}_k(q) = H_{\mathrm{t}}(q) \, B_k(q)$. -/
theorem cubicSeriesC_eq_cubicSeriesH_mul_seriesB (R : Type*) [CommRing R] (k : ℕ) :
    cubicSeriesC R k = cubicSeriesH R * seriesB R k := by
  rw [cubicSeriesC_eq_cubicP_mul_inv_mul_tail, cubicSeriesH_def, seriesB_def]
  calc
    cubicP R * invPentagonalSeries R * pentagonalTail R k
        = (poly145 R * inv145Series R) *
            (cubicP R * invPentagonalSeries R * pentagonalTail R k) := by
          rw [poly145_mul_inv145Series, one_mul]
    _ = poly145 R * cubicP R * invPentagonalSeries R * (inv145Series R * pentagonalTail R k) := by
          ring

/-- Nonnegativity of all coefficients of `cubicSeriesC ℤ k`:
for every $k \ge 1$ and $n \ge 0$, `0 ≤ (cubicSeriesC ℤ k).coeff n`. -/
theorem coeff_cubicSeriesC_nonneg {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    0 ≤ (cubicSeriesC ℤ k).coeff n := by
  rw [cubicSeriesC_eq_cubicSeriesH_mul_seriesB, PowerSeries.coeff_mul]
  refine Finset.sum_nonneg fun xy _ ↦ ?_
  rw [coeff_cubicSeriesH_int]
  exact mul_nonneg (cubicCoeffH_nonneg _) (coeff_seriesB_nonneg hk xy.2)

/-- Canonical `ℕ⟦X⟧` coefficient lift of `cubicSeriesC R k`:
for every commutative ring `R` and every `k ≥ 1`, `cubicSeriesC R k` is the image of a power
series with nonnegative integer coefficients. -/
theorem cubicSeriesC_eq_mk_natCast (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    cubicSeriesC R k = PowerSeries.mk fun n ↦ (((cubicSeriesC ℤ k).coeff n).toNat : R) := by
  have hcast : cubicSeriesC R k = PowerSeries.map (Int.castRingHom R) (cubicSeriesC ℤ k) := by
    rw [map_cubicSeriesC]
  rw [hcast]
  ext n
  rw [coeff_map, coeff_mk]
  have hnn := coeff_cubicSeriesC_nonneg hk n
  have htoNat : (((cubicSeriesC ℤ k).coeff n).toNat : ℤ) = (cubicSeriesC ℤ k).coeff n :=
    Int.toNat_of_nonneg hnn
  have hcast_eq := congrArg (Int.castRingHom R) htoNat
  simpa only [map_natCast] using hcast_eq.symm

/-- All coefficients of `cubicSeriesC R k` of degree `< genPentagonal k` vanish. -/
theorem coeff_cubicSeriesC_eq_zero_of_lt (R : Type*) [CommRing R] {k n : ℕ}
    (hn : n < genPentagonal k) :
    (cubicSeriesC R k).coeff n = 0 := by
  rw [cubicSeriesC_eq_cubicSeriesH_mul_seriesB, seriesB_eq_pentagonalTailQuot145,
    PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun xy hxy ↦ ?_
  have hxy2 : xy.2 ≤ n := Finset.mem_antidiagonal.mp hxy ▸ Nat.le_add_left xy.2 xy.1
  rw [coeff_pentagonalTailQuot145_eq_zero_of_lt R k (lt_of_le_of_lt hxy2 hn), mul_zero]

private lemma coeff_cubicSeriesC_pos_of_term {k n : ℕ} (ℓ : ℕ) (hk : 1 ≤ k) (hℓn : ℓ ≤ n)
    (hH : 0 < cubicCoeffH ℓ) (hB : 0 < (seriesB ℤ k).coeff (n - ℓ)) :
    0 < (cubicSeriesC ℤ k).coeff n := by
  rw [cubicSeriesC_eq_cubicSeriesH_mul_seriesB, PowerSeries.coeff_mul]
  simp_rw [coeff_cubicSeriesH_int]
  have hmem : (ℓ, n - ℓ) ∈ Finset.antidiagonal n :=
    Finset.mem_antidiagonal.mpr (Nat.add_sub_cancel' hℓn)
  have hnonneg : ∀ xy ∈ Finset.antidiagonal n,
      0 ≤ cubicCoeffH xy.1 * (seriesB ℤ k).coeff xy.2 := fun xy _ ↦
    mul_nonneg (cubicCoeffH_nonneg _) (coeff_seriesB_nonneg hk xy.2)
  have hsingle := Finset.single_le_sum hnonneg hmem
  dsimp only at hsingle
  exact lt_of_lt_of_le (mul_pos hH hB) hsingle

/-- Exact positivity characterization for `cubicSeriesC ℤ k`:
for every $k \ge 1$ and $n \ge 0$, `0 < (cubicSeriesC ℤ k).coeff n ↔ genPentagonal k ≤ n`. -/
theorem coeff_cubicSeriesC_pos_iff {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    0 < (cubicSeriesC ℤ k).coeff n ↔ genPentagonal k ≤ n := by
  constructor
  · intro hpos
    by_contra hlt
    rw [not_le] at hlt
    rw [coeff_cubicSeriesC_eq_zero_of_lt ℤ hlt] at hpos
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
    rcases lt_or_ge r 9 with hr9 | hr9
    · interval_cases r
      · exact coeff_cubicSeriesC_pos_of_term 0 hk (by omega) (by simp) (by simpa using hb0)
      · exact coeff_cubicSeriesC_pos_of_term 0 hk (by omega) (by simp)
          (by simpa [Nat.sub_zero] using hb1)
      · exact coeff_cubicSeriesC_pos_of_term 0 hk (by omega) (by simp)
          (by simpa [Nat.sub_zero] using hb2)
      · exact coeff_cubicSeriesC_pos_of_term 3 hk (by omega) (by simp)
          (by simpa [Nat.add_sub_cancel] using hb0)
      · exact coeff_cubicSeriesC_pos_of_term 3 hk (by omega) (by simp)
          (by simpa [show genPentagonal k + 4 - 3 = genPentagonal k + 1 by omega] using hb1)
      · exact coeff_cubicSeriesC_pos_of_term 3 hk (by omega) (by simp)
          (by simpa [show genPentagonal k + 5 - 3 = genPentagonal k + 2 by omega] using hb2)
      · exact coeff_cubicSeriesC_pos_of_term 6 hk (by omega) (by simp)
          (by simpa [Nat.add_sub_cancel] using hb0)
      · exact coeff_cubicSeriesC_pos_of_term 7 hk (by omega) (by simp)
          (by simpa [Nat.add_sub_cancel] using hb0)
      · exact coeff_cubicSeriesC_pos_of_term 6 hk (by omega) (by simp)
          (by simpa [show genPentagonal k + 8 - 6 = genPentagonal k + 2 by omega] using hb2)
    · refine coeff_cubicSeriesC_pos_of_term r hk (by omega) (cubicCoeffH_pos_of_ge_nine hr9) ?_
      simpa [show genPentagonal k + r - r = genPentagonal k by omega] using hb0

end Papers.arxiv_2609_25739
