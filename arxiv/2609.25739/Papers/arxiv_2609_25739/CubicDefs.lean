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

public import PaperLib.NumberTheory.QSeries.PentagonalTail
public import Papers.arxiv_2609_25739.Defs

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Infinite $q$-Pochhammer Products, Cubic Generating Series, and the Four Main Series

Formal infinite $q$-Pochhammer symbols, the cubic-partition product $\mathcal{P}_{\mathrm{t}}(q)$,
the four truncated pentagonal series $C_k, \overline{C}_k, \tilde{C}_k, \hat{C}_k$, and the cubic
exponent map $f(m) = m\,\nu_2(4 m^2)$ of Saikia and Sarma (`arXiv:2609.25739v1`):

- Formal infinite $q$-Pochhammer product `qPochhammerInf` ($(a; q)_\infty$) and nested product
  `cubicP` ($\mathcal{P}_{\mathrm{t}}(q) = \prod_{r \ge 1} (q^{2^r r}; q^{2^{r+1} r})_\infty$).
- Literal definitions of the four main series `seriesC` ($C_k$), `overlineSeriesC`
  ($\overline{C}_k$), `cubicSeriesC` ($\tilde{C}_k$), and `hatSeriesC` ($\hat{C}_k$).
- Cubic exponent map `cubicF` ($f(m) = m\,\nu_2(4 m^2) = 2 m (\nu_2(m) + 1)$), product identity
  `prodOneSubPow_cubicF_eq_cubicP` ($\prod_{m \ge 1}(1 - q^{f(m)}) = \mathcal{P}_{\mathrm{t}}(q)$),
  and Merca's restricted-partition function `aDdot` ($\ddot{a}(n)$) with generating series
  `aDdotSeries`.

## Main declarations

- `Papers.arxiv_2609_25739.qPochhammerInf`, `Papers.arxiv_2609_25739.hasProd_qPochhammerInf`,
  `Papers.arxiv_2609_25739.cubicP`, `Papers.arxiv_2609_25739.hasProd_cubicP`.
- `Papers.arxiv_2609_25739.seriesC`, `Papers.arxiv_2609_25739.overlineSeriesC`,
  `Papers.arxiv_2609_25739.cubicSeriesC`, `Papers.arxiv_2609_25739.hatSeriesC`.
- `Papers.arxiv_2609_25739.cubicF`, `Papers.arxiv_2609_25739.cubicF_eq`,
  `Papers.arxiv_2609_25739.prodOneSubPow_cubicF_eq_cubicP`,
  `Papers.arxiv_2609_25739.hasProd_cubicF_eq_cubicP`.
- `Papers.arxiv_2609_25739.aDdot`, `Papers.arxiv_2609_25739.aDdot_eq_card_partition`,
  `Papers.arxiv_2609_25739.aDdotSeries`, `Papers.arxiv_2609_25739.hasProd_aDdotSeries`,
  `Papers.arxiv_2609_25739.one_sub_X_pow_mul_geomFactor_aDdot`,
  `Papers.arxiv_2609_25739.geomFactor_aDdot_eq_quot`,
  `Papers.arxiv_2609_25739.hasProd_aDdotSeries_quot`,
  `Papers.arxiv_2609_25739.aDdotSeries_mul_pentagonalSeries`,
  `Papers.arxiv_2609_25739.aDdotSeries_eq_cubicP_mul_inv`.

## Source correspondence

Corresponds to the series definitions of Section 1 (`edit.tex:96–98`,
`164–289`) and the product and generating-series identities of Section 3 (`edit.tex:700–755`, Eqs.
`\eqref{eq:cubic-product}`–`\eqref{eq:cubic-geometric}`) in `arXiv:2609.25739v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25739

open PowerSeries Nat.Partition PaperLib.PowerSeries
open scoped Finset PowerSeries.WithPiTopology

/-! ### Formal Infinite $q$-Pochhammer Symbol and Cubic Infinite Product -/

/-- Formal infinite $q$-Pochhammer product $(a; q)_\infty := \prod_{i \ge 0} (1 - a q^i) \in R⟦X⟧$,
defined algebraically via finite cutoffs when `constantCoeff q = 0`. -/
noncomputable def qPochhammerInf (R : Type*) [CommRing R] (a q : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (∏ i ∈ Finset.range (n + 1), (1 - a * q ^ i)).coeff n

/-- Definitional unfolding of `qPochhammerInf`. -/
lemma qPochhammerInf_def (R : Type*) [CommRing R] (a q : R⟦X⟧) :
    qPochhammerInf R a q =
      PowerSeries.mk fun n ↦ (∏ i ∈ Finset.range (n + 1), (1 - a * q ^ i)).coeff n := by rfl

@[simp, grind =]
lemma coeff_qPochhammerInf (R : Type*) [CommRing R] (a q : R⟦X⟧) (n : ℕ) :
    (qPochhammerInf R a q).coeff n =
      (∏ i ∈ Finset.range (n + 1), (1 - a * q ^ i)).coeff n :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
lemma constantCoeff_qPochhammerInf {R : Type*} [CommRing R] {a q : R⟦X⟧}
    (ha : constantCoeff a = 0) :
    constantCoeff (qPochhammerInf R a q) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_qPochhammerInf]
  simp [ha]

/-- Divisibility `X ^ d ∣ qPochhammerInf R a q - 1` whenever `X ^ d ∣ a` and
`constantCoeff a = 0`. -/
lemma X_pow_dvd_qPochhammerInf_sub_one {R : Type*} [CommRing R] {a q : R⟦X⟧}
    (ha : constantCoeff a = 0) {d : ℕ} (hd : X ^ d ∣ a) :
    (X : R⟦X⟧) ^ d ∣ qPochhammerInf R a q - 1 := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [map_sub, coeff_qPochhammerInf]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [ha]
  · rw [coeff_one, ite_eq_right hk0, sub_zero]
    have hprod_dvd : (X : R⟦X⟧) ^ d ∣ (∏ i ∈ Finset.range (k + 1), (1 - a * q ^ i)) - 1 := by
      have hterm : ∀ i : ℕ, (X : R⟦X⟧) ^ d ∣ a * q ^ i := fun i ↦ dvd_mul_of_dvd_left hd _
      clear hk hk0
      induction (Finset.range (k + 1)) using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj]
        have hstep : (1 - a * q ^ j) * (∏ i ∈ s, (1 - a * q ^ i)) - 1 =
            -(a * q ^ j) * (∏ i ∈ s, (1 - a * q ^ i)) + ((∏ i ∈ s, (1 - a * q ^ i)) - 1) := by
          ring
        rw [hstep]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr (hterm j)) _) ih
    have hk_eq := X_pow_dvd_iff.mp hprod_dvd k hk
    simpa only [map_sub, coeff_one, ite_eq_right hk0, sub_zero] using hk_eq

/-- Finite cutoff `X ^ (n + 1) ∣ qPochhammerInf R a q - ∏ i < M, (1 - a * q^i)` for `n + 1 ≤ M`.
-/
lemma X_pow_dvd_qPochhammerInf_sub_prod {R : Type*} [CommRing R] {a q : R⟦X⟧}
    (hq : constantCoeff q = 0) (M n : ℕ) (hMn : n + 1 ≤ M) :
    (X : R⟦X⟧) ^ (n + 1) ∣ qPochhammerInf R a q - ∏ i ∈ Finset.range M, (1 - a * q ^ i) := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [map_sub, coeff_qPochhammerInf, sub_eq_zero]
  have hle : k + 1 ≤ M := by omega
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (g := fun i : ℕ ↦ 1 - a * q ^ i)
    (Finset.range_mono hle) fun i hi ↦ ?_).symm
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hi
  rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right
    ((pow_dvd_pow (X : R⟦X⟧) hi.2).trans (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) i)) a)

/-- Convergence of $\prod_{i \ge 0} (1 - a q^i) = (a; q)_\infty$ in `PowerSeries.WithPiTopology`
when `constantCoeff q = 0`. -/
theorem hasProd_qPochhammerInf (R : Type*) [CommRing R] [TopologicalSpace R]
    (a : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    HasProd (fun i : ℕ ↦ 1 - a * q ^ i) (qPochhammerInf R a q) := by
  rw [qPochhammerInf_def]
  refine WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (n + 1)) fun n i hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right
    ((pow_dvd_pow (X : R⟦X⟧) hi).trans (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) i)) a)

/-- `tprod` form of `hasProd_qPochhammerInf` over any Hausdorff commutative ring `R`. -/
theorem tprod_qPochhammerInf (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (a : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    qPochhammerInf R a q = ∏' i : ℕ, (1 - a * q ^ i) :=
  (hasProd_qPochhammerInf R a hq).tprod_eq.symm

@[simp, grind =]
lemma map_qPochhammerInf {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a q : R⟦X⟧) :
    PowerSeries.map φ (qPochhammerInf R a q) =
      qPochhammerInf S (PowerSeries.map φ a) (PowerSeries.map φ q) := by
  ext n
  rw [coeff_map, coeff_qPochhammerInf, coeff_qPochhammerInf]
  have hprod :
      PowerSeries.map φ (∏ i ∈ Finset.range (n + 1), (1 - a * q ^ i)) =
        ∏ i ∈ Finset.range (n + 1), (1 - PowerSeries.map φ a * PowerSeries.map φ q ^ i) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  rw [← hprod, coeff_map]

/-- The infinite $q$-Pochhammer product
$\mathcal{P}_{\mathrm{t}}(q) := \prod_{r \ge 1} (q^{2^r r}; q^{2^{r+1} r})_\infty$. -/
noncomputable def cubicP (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (∏ r ∈ Finset.range n,
      qPochhammerInf R ((X : R⟦X⟧) ^ (2 ^ (r + 1) * (r + 1)))
        ((X : R⟦X⟧) ^ (2 ^ (r + 2) * (r + 1)))).coeff n

/-- Definitional unfolding of `cubicP`. -/
lemma cubicP_def (R : Type*) [CommRing R] :
    cubicP R = PowerSeries.mk fun n ↦
      (∏ r ∈ Finset.range n,
        qPochhammerInf R ((X : R⟦X⟧) ^ (2 ^ (r + 1) * (r + 1)))
          ((X : R⟦X⟧) ^ (2 ^ (r + 2) * (r + 1)))).coeff n := by rfl

@[simp, grind =]
lemma coeff_cubicP (R : Type*) [CommRing R] (n : ℕ) :
    (cubicP R).coeff n =
      (∏ r ∈ Finset.range n,
        qPochhammerInf R ((X : R⟦X⟧) ^ (2 ^ (r + 1) * (r + 1)))
          ((X : R⟦X⟧) ^ (2 ^ (r + 2) * (r + 1)))).coeff n :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
lemma constantCoeff_cubicP (R : Type*) [CommRing R] :
    constantCoeff (cubicP R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_cubicP]
  simp

/-- Divisibility of the `r`-th factor in `cubicP R` modulo `X ^ (n + 1)` when `n ≤ r`. -/
lemma X_pow_dvd_cubicFactor_sub_one (R : Type*) [CommRing R] (n r : ℕ) (hnr : n ≤ r) :
    (X : R⟦X⟧) ^ (n + 1) ∣
      qPochhammerInf R ((X : R⟦X⟧) ^ (2 ^ (r + 1) * (r + 1)))
        ((X : R⟦X⟧) ^ (2 ^ (r + 2) * (r + 1))) - 1 := by
  have hle : n + 1 ≤ 2 ^ (r + 1) * (r + 1) := by
    have h2 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
    nlinarith
  have hca : constantCoeff ((X : R⟦X⟧) ^ (2 ^ (r + 1) * (r + 1))) = 0 := by
    simp [show 2 ^ (r + 1) * (r + 1) ≠ 0 by positivity]
  exact X_pow_dvd_qPochhammerInf_sub_one hca (pow_dvd_pow (X : R⟦X⟧) hle)

/-- Convergence of $\prod_{r \ge 1} (q^{2^r r}; q^{2^{r+1} r})_\infty = \mathcal{P}_{\mathrm{t}}(q)$
in `PowerSeries.WithPiTopology`. -/
theorem hasProd_cubicP (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd
      (fun r : ℕ ↦
        qPochhammerInf R ((X : R⟦X⟧) ^ (2 ^ (r + 1) * (r + 1)))
          ((X : R⟦X⟧) ^ (2 ^ (r + 2) * (r + 1))))
      (cubicP R) := by
  rw [cubicP_def]
  refine WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range fun n r hr ↦ ?_
  rw [Finset.mem_range, not_lt] at hr
  exact X_pow_dvd_cubicFactor_sub_one R n r hr

/-- Infinite `tprod` representation of `cubicP R` over any Hausdorff commutative ring `R`. -/
theorem tprod_cubicP (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    cubicP R =
      ∏' r : ℕ, qPochhammerInf R ((X : R⟦X⟧) ^ (2 ^ (r + 1) * (r + 1)))
        ((X : R⟦X⟧) ^ (2 ^ (r + 2) * (r + 1))) :=
  (hasProd_cubicP R).tprod_eq.symm

@[simp, grind =]
lemma map_cubicP {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (cubicP R) = cubicP S := by
  ext n
  rw [coeff_map, coeff_cubicP, coeff_cubicP]
  have hprod :
      PowerSeries.map φ
        (∏ r ∈ Finset.range n,
          qPochhammerInf R ((X : R⟦X⟧) ^ (2 ^ (r + 1) * (r + 1)))
            ((X : R⟦X⟧) ^ (2 ^ (r + 2) * (r + 1)))) =
        ∏ r ∈ Finset.range n,
          qPochhammerInf S ((X : S⟦X⟧) ^ (2 ^ (r + 1) * (r + 1)))
            ((X : S⟦X⟧) ^ (2 ^ (r + 2) * (r + 1))) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp
  rw [← hprod, coeff_map]

/-! ### The Four Main Truncated Pentagonal Series -/

private lemma map_pentagonalPartialSum {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b : ℤ) :
    PowerSeries.map φ
        (∑ r ∈ Finset.Icc a b, ((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r) =
      ∑ r ∈ Finset.Icc a b, ((r.negOnePow : ℤ) : S⟦X⟧) * (X : S⟦X⟧) ^ pentagonal r := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [Int.coe_negOnePow]

/-- The truncated pentagonal series $C_k(q) = (-1)^k \left(1 - \frac{1}{(q; q)_\infty}
\sum_{r = 1 - k}^k (-1)^r q^{r(3r - 1)/2}\right) \prod_{m \ge 1} (1 - q^{2 N_m})$. -/
noncomputable def seriesC (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  (-1 : R⟦X⟧) ^ k *
    (1 - invPentagonalSeries R *
      ∑ r ∈ Finset.Icc (1 - (k : ℤ)) k,
        ((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r) *
    prodOneSubPow R (fun m ↦ 2 * halfExp m)

/-- Definitional unfolding of `seriesC`. -/
lemma seriesC_def (R : Type*) [CommRing R] (k : ℕ) :
    seriesC R k =
      (-1 : R⟦X⟧) ^ k *
        (1 - invPentagonalSeries R *
          ∑ r ∈ Finset.Icc (1 - (k : ℤ)) k,
            ((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r) *
        prodOneSubPow R (fun m ↦ 2 * halfExp m) := by rfl

@[simp, grind =]
lemma map_seriesC {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (seriesC R k) = seriesC S k := by
  rw [seriesC_def, seriesC_def, map_mul, map_mul, map_pow, map_neg, map_one, map_sub, map_one,
    map_mul, map_invPentagonalSeries, map_pentagonalPartialSum, map_prodOneSubPow]

/-- The symmetric truncated pentagonal series $\overline{C}_k(q) = (-1)^{k - 1}
\left(1 - \frac{1}{(q; q)_\infty} \sum_{n = -k}^k (-1)^n q^{n(3n - 1)/2}\right)
\prod_{n = 1}^\infty (1 - q^{2 N_n})$. -/
noncomputable def overlineSeriesC (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  (-1 : R⟦X⟧) ^ (k - 1) *
    (1 - invPentagonalSeries R *
      ∑ r ∈ Finset.Icc (-(k : ℤ)) k,
        ((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r) *
    prodOneSubPow R (fun m ↦ 2 * halfExp m)

/-- Definitional unfolding of `overlineSeriesC`. -/
lemma overlineSeriesC_def (R : Type*) [CommRing R] (k : ℕ) :
    overlineSeriesC R k =
      (-1 : R⟦X⟧) ^ (k - 1) *
        (1 - invPentagonalSeries R *
          ∑ r ∈ Finset.Icc (-(k : ℤ)) k,
            ((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r) *
        prodOneSubPow R (fun m ↦ 2 * halfExp m) := by rfl

@[simp, grind =]
lemma map_overlineSeriesC {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (overlineSeriesC R k) = overlineSeriesC S k := by
  rw [overlineSeriesC_def, overlineSeriesC_def, map_mul, map_mul, map_pow, map_neg, map_one,
    map_sub, map_one, map_mul, map_invPentagonalSeries, map_pentagonalPartialSum,
    map_prodOneSubPow]

/-- The cubic truncated pentagonal series $\tilde{C}_k(q) = (-1)^k
\left(1 - \frac{1}{(q; q)_\infty} \sum_{r = 1 - k}^k (-1)^r q^{r(3r - 1)/2}\right)
\prod_{r \ge 1} (q^{2^r r}; q^{2^{r+1} r})_\infty$. -/
noncomputable def cubicSeriesC (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  (-1 : R⟦X⟧) ^ k *
    (1 - invPentagonalSeries R *
      ∑ r ∈ Finset.Icc (1 - (k : ℤ)) k,
        ((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r) *
    cubicP R

/-- Definitional unfolding of `cubicSeriesC`. -/
lemma cubicSeriesC_def (R : Type*) [CommRing R] (k : ℕ) :
    cubicSeriesC R k =
      (-1 : R⟦X⟧) ^ k *
        (1 - invPentagonalSeries R *
          ∑ r ∈ Finset.Icc (1 - (k : ℤ)) k,
            ((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r) *
        cubicP R := by rfl

@[simp, grind =]
lemma map_cubicSeriesC {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (cubicSeriesC R k) = cubicSeriesC S k := by
  rw [cubicSeriesC_def, cubicSeriesC_def, map_mul, map_mul, map_pow, map_neg, map_one, map_sub,
    map_one, map_mul, map_invPentagonalSeries, map_pentagonalPartialSum, map_cubicP]

/-- The symmetric cubic truncated pentagonal series $\hat{C}_k(q) = (-1)^{k - 1}
\left(1 - \frac{1}{(q; q)_\infty} \sum_{n = -k}^k (-1)^n q^{n(3n - 1)/2}\right)
\prod_{n = 1}^\infty (q^{2^n n}; q^{2^{n+1} n})_\infty$. -/
noncomputable def hatSeriesC (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  (-1 : R⟦X⟧) ^ (k - 1) *
    (1 - invPentagonalSeries R *
      ∑ r ∈ Finset.Icc (-(k : ℤ)) k,
        ((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r) *
    cubicP R

/-- Definitional unfolding of `hatSeriesC`. -/
lemma hatSeriesC_def (R : Type*) [CommRing R] (k : ℕ) :
    hatSeriesC R k =
      (-1 : R⟦X⟧) ^ (k - 1) *
        (1 - invPentagonalSeries R *
          ∑ r ∈ Finset.Icc (-(k : ℤ)) k,
            ((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r) *
        cubicP R := by rfl

@[simp, grind =]
lemma map_hatSeriesC {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (hatSeriesC R k) = hatSeriesC S k := by
  rw [hatSeriesC_def, hatSeriesC_def, map_mul, map_mul, map_pow, map_neg, map_one, map_sub,
    map_one, map_mul, map_invPentagonalSeries, map_pentagonalPartialSum, map_cubicP]

/-! ### The Cubic Exponent Map `f(m) = m * ν_2(4 m^2)` and Generating Series -/

/-- The cubic exponent map $f(m) := m\,\nu_2(4 m^2)$. -/
noncomputable def cubicF (m : ℕ) : ℕ :=
  m * valTwo (4 * m ^ 2)

/-- Definitional unfolding of `cubicF`. -/
lemma cubicF_def (m : ℕ) : cubicF m = m * valTwo (4 * m ^ 2) := by rfl

@[simp, grind =]
lemma cubicF_zero : cubicF 0 = 0 := by
  simp [cubicF_def]

/-- Exact formula `cubicF m = 2 * m * (valTwo m + 1)` for all `m : ℕ`. -/
lemma cubicF_eq (m : ℕ) : cubicF m = 2 * m * (valTwo m + 1) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [cubicF_def, valTwo_mul (by decide : (4 : ℕ) ≠ 0) (pow_ne_zero 2 hm),
      show (4 : ℕ) = 2 ^ 2 by rfl, valTwo_two_pow, valTwo_pow hm 2]
    ring

/-- Evaluation of `cubicF` on `2 ^ a * u` with `u` odd: `cubicF (2^a * u) = 2^(a+1) * (a+1) * u`.
-/
lemma cubicF_two_pow_mul_odd {a u : ℕ} (hu : Odd u) :
    cubicF (2 ^ a * u) = 2 ^ (a + 1) * (a + 1) * u := by
  rw [cubicF_eq, valTwo_two_pow_mul_odd hu, pow_succ]
  ring

/-- `cubicF` is strictly expanding on positive integers: `m < cubicF m` for `1 ≤ m`. -/
lemma lt_cubicF {m : ℕ} (hm : 1 ≤ m) : m < cubicF m := by
  rw [cubicF_eq]
  nlinarith

/-- Every value of `cubicF` is even. -/
lemma even_cubicF (m : ℕ) : Even (cubicF m) := by
  rw [cubicF_eq]
  exact ⟨m * (valTwo m + 1), by ring⟩

@[simp, grind =] lemma cubicF_one : cubicF 1 = 2 := by rw [cubicF_eq]; simp
@[simp, grind =] lemma cubicF_two : cubicF 2 = 8 := by rw [cubicF_eq]; simp
@[simp, grind =] lemma cubicF_four : cubicF 4 = 24 := by
  rw [cubicF_eq, show (4 : ℕ) = 2 ^ 2 by rfl, valTwo_two_pow]; decide
@[simp, grind =] lemma cubicF_five : cubicF 5 = 10 := by
  rw [cubicF_eq, valTwo_eq_zero_of_odd (by decide : Odd 5)]
@[simp, grind =] lemma cubicF_eight : cubicF 8 = 64 := by
  rw [cubicF_eq, show (8 : ℕ) = 2 ^ 3 by rfl, valTwo_two_pow]; decide

private lemma coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub {R ι : Type*} [CommRing R]
    (s : Finset ι) {f g : ι → R⟦X⟧} {n : ℕ}
    (hfg : ∀ i ∈ s, (X : R⟦X⟧) ^ (n + 1) ∣ f i - g i) :
    (∏ i ∈ s, f i).coeff n = (∏ i ∈ s, g i).coeff n := by
  classical
  have hdvd : (X : R⟦X⟧) ^ (n + 1) ∣ (∏ i ∈ s, f i) - (∏ i ∈ s, g i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hid :
          f a * (∏ i ∈ t, f i) - g a * (∏ i ∈ t, g i) =
            (f a - g a) * (∏ i ∈ t, f i) + g a * ((∏ i ∈ t, f i) - (∏ i ∈ t, g i)) := by ring
      rw [hid]
      exact dvd_add
        (dvd_mul_of_dvd_left (hfg a (Finset.mem_insert_self a t)) _)
        (dvd_mul_of_dvd_right (ih fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)) _)
  have hc := X_pow_dvd_iff.mp hdvd n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at hc

/-- Algebraic infinite-product identity
$\prod_{m \ge 1} (1 - q^{f(m)}) = \mathcal{P}_{\mathrm{t}}(q)$
as formal power series over any commutative ring `R`. -/
theorem prodOneSubPow_cubicF_eq_cubicP (R : Type*) [CommRing R] :
    prodOneSubPow R cubicF = cubicP R := by
  classical
  ext n
  rw [coeff_prodOneSubPow, coeff_cubicP]
  have hL :
      (∏ m ∈ Finset.range n, (1 - (X : R⟦X⟧) ^ cubicF (m + 1))) =
        ∏ m ∈ Finset.Icc 1 n, (1 - (X : R⟦X⟧) ^ cubicF m) := by
    have hbij : Finset.Icc 1 n = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
      constructor
      · intro ⟨hm1, hmn⟩
        exact ⟨m - 1, by omega, by change (m - 1) + 1 = m; omega⟩
      · rintro ⟨a, ha, h⟩
        change a + 1 = m at h
        omega
    rw [hbij, Finset.prod_map]
    rfl
  rw [hL]
  let φ : ℕ × ℕ → ℕ := fun p ↦ 2 ^ p.1 * (2 * p.2 + 1)
  have hφ_inj : Function.Injective φ := by
    intro ⟨r₁, ℓ₁⟩ ⟨r₂, ℓ₂⟩ h
    dsimp only [φ] at h
    have hval := congrArg valTwo h
    rw [valTwo_two_pow_mul_odd ⟨ℓ₁, rfl⟩, valTwo_two_pow_mul_odd ⟨ℓ₂, rfl⟩] at hval
    subst hval
    have hmul := Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) r₁) h
    ext
    · rfl
    · dsimp only; omega
  have hRHS_cut :
      (∏ r ∈ Finset.range n,
          qPochhammerInf R ((X : R⟦X⟧) ^ (2 ^ (r + 1) * (r + 1)))
            ((X : R⟦X⟧) ^ (2 ^ (r + 2) * (r + 1)))).coeff n =
        (∏ r ∈ Finset.range n,
          ∏ ℓ ∈ Finset.range (n + 1),
            (1 - (X : R⟦X⟧) ^ cubicF (φ (r, ℓ)))).coeff n := by
    refine coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub (Finset.range n) fun r _ ↦ ?_
    have hqr : constantCoeff ((X : R⟦X⟧) ^ (2 ^ (r + 2) * (r + 1))) = 0 := by
      simp [show 2 ^ (r + 2) * (r + 1) ≠ 0 by positivity]
    have hsub := X_pow_dvd_qPochhammerInf_sub_prod
      (a := (X : R⟦X⟧) ^ (2 ^ (r + 1) * (r + 1))) hqr (n + 1) n le_rfl
    have hprod_eq :
        (∏ ℓ ∈ Finset.range (n + 1),
          (1 - (X : R⟦X⟧) ^ (2 ^ (r + 1) * (r + 1)) *
            ((X : R⟦X⟧) ^ (2 ^ (r + 2) * (r + 1))) ^ ℓ)) =
          ∏ ℓ ∈ Finset.range (n + 1), (1 - (X : R⟦X⟧) ^ cubicF (φ (r, ℓ))) := by
      refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
      dsimp only [φ]
      rw [cubicF_two_pow_mul_odd ⟨ℓ, rfl⟩, ← pow_mul, ← pow_add]
      congr 2
      rw [pow_succ]
      ring
    rwa [hprod_eq] at hsub
  rw [hRHS_cut]
  let P : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.range (n + 1)
  have hprod_pair :
      (∏ r ∈ Finset.range n, ∏ ℓ ∈ Finset.range (n + 1), (1 - (X : R⟦X⟧) ^ cubicF (φ (r, ℓ)))) =
        ∏ m ∈ P.image φ, (1 - (X : R⟦X⟧) ^ cubicF m) := by
    rw [Finset.prod_image (fun x _ y _ h ↦ hφ_inj h)]
    exact (Finset.prod_product (Finset.range n) (Finset.range (n + 1))
      fun p : ℕ × ℕ ↦ (1 - (X : R⟦X⟧) ^ cubicF (φ p))).symm
  rw [hprod_pair]
  have hIcc_sub : Finset.Icc 1 n ⊆ P.image φ := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    let r : ℕ := valTwo m
    have hdvd : 2 ^ r ∣ m := two_pow_valTwo_dvd m
    obtain ⟨u, hu_eq⟩ := hdvd
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu_eq; omega
    have hu_odd : Odd u := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro ⟨v, hv⟩
      have hdvd' : 2 ^ (r + 1) ∣ m := ⟨v, by rw [hu_eq, hv, pow_succ]; ring⟩
      exact pow_succ_valTwo_not_dvd hm0 hdvd'
    obtain ⟨ℓ, hℓ⟩ := hu_odd
    have hr_lt : r < n := by
      have h2r : r < 2 ^ r := Nat.lt_two_pow_self
      have hle : 2 ^ r ≤ m := Nat.le_mul_of_pos_right (2 ^ r) (Nat.pos_of_ne_zero hu0) |>.trans
        (le_of_eq hu_eq.symm)
      omega
    have hℓ_lt : ℓ < n + 1 := by
      have hle : u ≤ m := Nat.le_mul_of_pos_left u (pow_pos (by decide : 0 < 2) r) |>.trans
        (le_of_eq hu_eq.symm)
      omega
    rw [Finset.mem_image]
    refine ⟨(r, ℓ), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr_lt,
      Finset.mem_range.mpr hℓ_lt⟩, ?_⟩
    dsimp only [φ]
    rw [← hℓ, ← hu_eq]
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one hIcc_sub fun m hm ↦ ?_).symm
  rw [Finset.mem_sdiff, Finset.mem_image, Finset.mem_Icc] at hm
  obtain ⟨⟨⟨r, ℓ⟩, _, rfl⟩, hnot⟩ := hm
  have hm_pos : 1 ≤ φ (r, ℓ) := Nat.mul_pos (pow_pos (by decide : 0 < 2) r) (Nat.succ_pos _)
  have hm_gt : n < φ (r, ℓ) := by omega
  have hlt : n + 1 ≤ cubicF (φ (r, ℓ)) := by
    have := lt_cubicF hm_pos
    omega
  rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) hlt)

/-- Topological infinite-product equality
$\prod_{m \ge 1} (1 - q^{f(m)}) = \mathcal{P}_{\mathrm{t}}(q)$ in `PowerSeries.WithPiTopology`. -/
theorem hasProd_cubicF_eq_cubicP (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun m : ℕ ↦ (1 - (X : R⟦X⟧) ^ cubicF (m + 1))) (cubicP R) := by
  rw [← prodOneSubPow_cubicF_eq_cubicP]
  exact hasProd_prodOneSubPow R fun m hm ↦ (lt_cubicF hm).le

/-! ### Merca's `\ddot{a}(n)` and Generating-Series Identities -/

/-- Merca's restricted-partition function $\ddot{a}(n)$ counting partitions of `n` in which each
part `m` appears at most $2 \nu_2(m) + 1$ times. -/
noncomputable def aDdot (n : ℕ) : ℕ :=
  boundedRestrictedCount (fun _ ↦ True) (fun m ↦ 2 * valTwo m + 2) n

/-- Definitional unfolding of `aDdot`. -/
lemma aDdot_def (n : ℕ) :
    aDdot n = boundedRestrictedCount (fun _ ↦ True) (fun m ↦ 2 * valTwo m + 2) n := by rfl

/-- Explicit partition-cardinality characterization of `aDdot n`: partitions of `n` in which every
part `m` appears at most `2 * valTwo m + 1` times. -/
theorem aDdot_eq_card_partition (n : ℕ) :
    aDdot n = Nat.card {p : n.Partition // ∀ m ∈ p.parts, p.parts.count m ≤ 2 * valTwo m + 1} := by
  rw [aDdot_def, boundedRestrictedCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ ?_)
  refine ⟨fun h m hm ↦ Nat.lt_succ_iff.mp (h m hm).2,
    fun h m hm ↦ ⟨trivial, Nat.lt_succ_iff.mpr (h m hm)⟩⟩

@[simp, grind =]
lemma aDdot_zero : aDdot 0 = 1 := by
  rw [aDdot_def, boundedRestrictedCount_zero]

/-- Ordinary generating series $\sum_{n \ge 0} \ddot{a}(n) X^n \in R[\![X]\!]$. -/
noncomputable def aDdotSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (aDdot n : R)

/-- Definitional unfolding of `aDdotSeries`. -/
lemma aDdotSeries_def (R : Type*) [Semiring R] :
    aDdotSeries R = PowerSeries.mk fun n ↦ (aDdot n : R) := by rfl

@[simp, grind =]
lemma coeff_aDdotSeries (R : Type*) [Semiring R] (n : ℕ) :
    (aDdotSeries R).coeff n = (aDdot n : R) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
lemma constantCoeff_aDdotSeries (R : Type*) [Semiring R] :
    constantCoeff (aDdotSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_aDdotSeries, aDdot_zero, Nat.cast_one]

@[simp, grind =]
lemma map_aDdotSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    PowerSeries.map φ (aDdotSeries R) = aDdotSeries S := by
  ext n
  simp

/-- Equivalence between `aDdotSeries R` and `boundedRestrictedSeries`. -/
lemma aDdotSeries_eq_boundedRestrictedSeries (R : Type*) [Semiring R] :
    aDdotSeries R =
      boundedRestrictedSeries R (fun _ ↦ True) (fun m ↦ 2 * valTwo m + 2) := by
  ext n
  rw [coeff_aDdotSeries, coeff_boundedRestrictedSeries, aDdot_def]

/-- Infinite product representation of $\sum_{n \ge 0} \ddot{a}(n) q^n$ in
`PowerSeries.WithPiTopology`. -/
theorem hasProd_aDdotSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd
      (fun m : ℕ ↦ ∑ j ∈ Finset.range (2 * valTwo (m + 1) + 2),
        (X : R⟦X⟧) ^ ((m + 1) * j))
      (aDdotSeries R) := by
  rw [aDdotSeries_eq_boundedRestrictedSeries]
  have hb : ∀ m, 1 ≤ m → 1 ≤ 2 * valTwo m + 2 := fun _ _ ↦ by omega
  have h := hasProd_boundedRestrictedSeries R (fun _ ↦ True) (fun m ↦ 2 * valTwo m + 2) hb
  convert h using 2 with m
  rw [ite_eq_left trivial, geomFactor_def]

/-- Denominator-free geometric factor identity
$(1 - q^m)(1 + q^m + \cdots + q^{(2\nu_2(m)+1)m}) = 1 - q^{f(m)}$ for every $m \in \mathbb{N}$. -/
theorem one_sub_X_pow_mul_geomFactor_aDdot (R : Type*) [CommRing R] (m : ℕ) :
    (1 - (X : R⟦X⟧) ^ m) * geomFactor R m (2 * valTwo m + 2) =
      1 - (X : R⟦X⟧) ^ cubicF m := by
  rw [one_sub_X_pow_mul_geomFactor, cubicF_eq]
  congr 2
  ring

/-- Quotient geometric factor identity
$1 + q^m + \cdots + q^{(2\nu_2(m)+1)m} = (1 - q^{f(m)}) / (1 - q^m)$ for $m \ge 1$. -/
theorem geomFactor_aDdot_eq_quot (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    geomFactor R m (2 * valTwo m + 2) =
      (1 - (X : R⟦X⟧) ^ cubicF m) * invOneSubXPow R m := by
  calc
    geomFactor R m (2 * valTwo m + 2)
        = (invOneSubXPow R m * (1 - (X : R⟦X⟧) ^ m)) *
            geomFactor R m (2 * valTwo m + 2) := by
          rw [mul_one_sub_X_pow_invOneSubXPow (Nat.ne_of_gt hm), one_mul]
    _ = invOneSubXPow R m *
          ((1 - (X : R⟦X⟧) ^ m) * geomFactor R m (2 * valTwo m + 2)) := by ring
    _ = (1 - (X : R⟦X⟧) ^ cubicF m) * invOneSubXPow R m := by
          rw [one_sub_X_pow_mul_geomFactor_aDdot, mul_comm]

/-- Quotient-factor infinite product representation
$\frac{\mathcal{P}_{\mathrm{t}}(q)}{(q; q)_\infty} = \prod_{m \ge 1} \frac{1 - q^{f(m)}}{1 - q^m}$
in `PowerSeries.WithPiTopology`. -/
theorem hasProd_aDdotSeries_quot (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd
      (fun m : ℕ ↦ (1 - (X : R⟦X⟧) ^ cubicF (m + 1)) * invOneSubXPow R (m + 1))
      (aDdotSeries R) := by
  have h := hasProd_aDdotSeries R
  convert h using 2 with m
  rw [← geomFactor_aDdot_eq_quot R (Nat.succ_pos m), geomFactor_def]

/-- Denominator-free generating-series identity
$\left(\sum_{n \ge 0} \ddot{a}(n) q^n\right) (q; q)_\infty = \mathcal{P}_{\mathrm{t}}(q)$. -/
theorem aDdotSeries_mul_pentagonalSeries (R : Type*) [CommRing R] :
    aDdotSeries R * pentagonalSeries R = cubicP R := by
  rw [aDdotSeries_eq_boundedRestrictedSeries, ← prodOneSubPow_cubicF_eq_cubicP]
  refine boundedRestrictedSeries_mul_pentagonalSeries R
    (fun m hm ↦ (lt_cubicF hm).le) fun m _ ↦ ?_
  rw [cubicF_eq]
  ring

/-- Quotient generating-series identity
$\sum_{n \ge 0} \ddot{a}(n) q^n = \frac{\mathcal{P}_{\mathrm{t}}(q)}{(q; q)_\infty}$. -/
theorem aDdotSeries_eq_cubicP_mul_inv (R : Type*) [CommRing R] :
    aDdotSeries R = cubicP R * invPentagonalSeries R := by
  calc
    aDdotSeries R = aDdotSeries R * (pentagonalSeries R * invPentagonalSeries R) := by
      rw [pentagonalSeries_mul_invPentagonalSeries, mul_one]
    _ = (aDdotSeries R * pentagonalSeries R) * invPentagonalSeries R := by ring
    _ = cubicP R * invPentagonalSeries R := by rw [aDdotSeries_mul_pentagonalSeries]

end Papers.arxiv_2609_25739
