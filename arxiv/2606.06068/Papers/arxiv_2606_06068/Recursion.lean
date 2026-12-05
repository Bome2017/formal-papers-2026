module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "An
   Elementary Analysis of the Prime Partition Function", arXiv:2606.06068 (v1),
   https://arxiv.org/abs/2606.06068v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Instances.ENat
public import Papers.arxiv_2606_06068.Defs

import PaperLib.AlgebraicGeometry.DonaldsonThomas.Plethystic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.ENatENNReal
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Recursive Formulas for Plane and Restricted Partitions

This module establishes the recursive identities corresponding to Step `(R1)` of Asaf Cohen Antonir
and Asaf Shapira, *An Elementary Analysis of the Prime Partition Function* (`arXiv:2606.06068v1`):

* MacMahon's recursion for plane partitions
  `planePartitionCount_recursion`, proved from the generating series identity
  `PlanePartition.generatingSeries_eq_macMahonSeries` and the formal logarithmic derivative
  coefficients `PowerSeries.coeff_logOf_macMahonSeries`;
* the general $\sigma$-restricted partition recursion in $\mathbb{N}_\infty$,
  `Papers.arxiv_2606_06068.sigmaPartitionCard_recursion`, holding
  unconditionally for every sequence $\sigma : \mathbb{N}_+ \to \mathbb{N}_+$ by double counting;
* the finite $\mathbb{N}$-valued specializations
  `Papers.arxiv_2606_06068.sigmaPartitionCount_tsum_recursion` and
  `Papers.arxiv_2606_06068.sigmaPartitionCount_recursion`, and concrete specializations
  `Papers.arxiv_2606_06068.powerPartitionCount_recursion`,
  `Papers.arxiv_2606_06068.powerPartitionCount_nat_recursion`, and
  `Papers.arxiv_2606_06068.primePartitionCount_recursion`.

## Main declarations

- `Papers.arxiv_2606_06068.planePartitionCount_recursion`
- `Papers.arxiv_2606_06068.sigmaPartitionCard_recursion`
- `Papers.arxiv_2606_06068.sigmaPartitionCount_tsum_recursion`
- `Papers.arxiv_2606_06068.sigmaPartitionCount_recursion`
- `Papers.arxiv_2606_06068.sigmaPartitionCount_recursion_of_tendsto`
- `Papers.arxiv_2606_06068.powerPartitionCount_recursion`
- `Papers.arxiv_2606_06068.powerPartitionCount_nat_recursion`
- `Papers.arxiv_2606_06068.primePartitionCount_recursion`

## Source correspondence

- `PrimePartitionsFinal.tex`, Section 2, Lemma
  (`\label{lem:recursion_plane_partitions}`, lines 239–244):
  `Papers.arxiv_2606_06068.planePartitionCount_recursion`
- `PrimePartitionsFinal.tex`, Section 3, Lemma
  (`\label{lem:recursion}`, lines 282–297):
  `Papers.arxiv_2606_06068.sigmaPartitionCard_recursion`,
  `Papers.arxiv_2606_06068.sigmaPartitionCount_tsum_recursion`,
  `Papers.arxiv_2606_06068.sigmaPartitionCount_recursion`
- `PrimePartitionsFinal.tex`, Sections 3–6 specializations:
  `Papers.arxiv_2606_06068.powerPartitionCount_nat_recursion`,
  `Papers.arxiv_2606_06068.powerPartitionCount_recursion`,
  `Papers.arxiv_2606_06068.primePartitionCount_recursion`

## Formalization Notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2606_06068

section PlanePartitionRecursion

open PlanePartition PowerSeries

private lemma sum_Icc_divisors_mul_swap (n : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ r ∈ Finset.Icc 1 n, ∑ t ∈ r.divisors, f t (r / t)) =
      ∑ t ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (n / t), f t k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 / p.2⟩) (fun q ↦ ⟨q.1 * q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r, t⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hr1, hrn⟩, ⟨htr, hr0⟩⟩ := hp
    have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos htr (by omega)
    have hrt_pos : 0 < r / t := Nat.div_pos (Nat.le_of_dvd (by omega) htr) ht_pos
    have ht_le_r : t ≤ r := Nat.le_of_dvd (by omega) htr
    have hrt_le : r / t ≤ n / t := Nat.div_le_div_right hrn
    exact ⟨⟨ht_pos, ht_le_r.trans hrn⟩, ⟨hrt_pos, hrt_le⟩⟩
  · rintro ⟨t, k⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
    obtain ⟨⟨ht1, _⟩, ⟨hk1, hknt⟩⟩ := hq
    have htk_le : t * k ≤ n := (Nat.mul_le_mul_left t hknt).trans (Nat.mul_div_le n t)
    have htk_pos : 0 < t * k := Nat.mul_pos ht1 hk1
    exact ⟨⟨htk_pos, htk_le⟩, ⟨dvd_mul_right t k, htk_pos.ne'⟩⟩
  · rintro ⟨r, t⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
    ext
    · dsimp only
      exact Nat.mul_div_cancel' hp.2.1
    · rfl
  · rintro ⟨t, k⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left k hq.1.1))
  · rintro ⟨r, t⟩ _
    rfl

/-- MacMahon's plane partition recursion: for every positive integer $n$,
$n \cdot \mathrm{PL}(n) = \sum_{t=1}^n \sum_{k=1}^{\lfloor n/t \rfloor}
t^2 \cdot \mathrm{PL}(n - t k)$. -/
theorem planePartitionCount_recursion {n : ℕ} (hn : 0 < n) :
    n * planePartitionCount n =
      ∑ t ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (n / t),
        t ^ 2 * planePartitionCount (n - t * k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hgen : generatingSeries ℚ = macMahonSeries ℚ := generatingSeries_eq_macMahonSeries ℚ
  have hconst : constantCoeff (generatingSeries ℚ) = 1 := by
    rw [hgen, constantCoeff_macMahonSeries]
  have hlogderiv : logDeriv (generatingSeries ℚ) * generatingSeries ℚ =
      d⁄dX (generatingSeries ℚ) := logDeriv_mul (generatingSeries ℚ) hconst
  have hcoeff := congrArg (coeff (R := ℚ) m) hlogderiv
  rw [coeff_derivative, coeff_generatingSeries, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  have hterm (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
      coeff j (logDeriv (generatingSeries ℚ)) * coeff (m - j) (generatingSeries ℚ) =
        (((∑ t ∈ (j + 1).divisors, t ^ 2) * planePartitionCount (m + 1 - (j + 1)) : ℕ) : ℚ) := by
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_logDeriv, coeff_generatingSeries, hgen,
      coeff_logOf_macMahonSeries (Nat.succ_ne_zero j), ← planePartitionCount_def]
    change (((∑ d ∈ (j + 1).divisors, d ^ 2 : ℕ) : ℚ) / ((j + 1 : ℕ) : ℚ)) * ((j : ℚ) + 1) *
        (planePartitionCount (m - j) : ℚ) =
      (((∑ t ∈ (j + 1).divisors, t ^ 2) * planePartitionCount (m + 1 - (j + 1)) : ℕ) : ℚ)
    have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hdiv_mul : (((∑ d ∈ (j + 1).divisors, d ^ 2 : ℕ) : ℚ) / (j + 1 : ℕ)) * (j + 1 : ℕ) =
        ((∑ d ∈ (j + 1).divisors, d ^ 2 : ℕ) : ℚ) := by
      field_simp
    have hcast : ((j : ℚ) + 1) = ((j + 1 : ℕ) : ℚ) := by push_cast; rfl
    rw [hcast, hdiv_mul, show m - j = m + 1 - (j + 1) by omega]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hterm] at hcoeff
  have hrhs_cast : (Nat.card {π : PlanePartition // π.volume = m + 1} : ℚ) * ((m : ℚ) + 1) =
      (((m + 1) * planePartitionCount (m + 1) : ℕ) : ℚ) := by
    rw [← planePartitionCount_def]
    push_cast
    ring
  rw [hrhs_cast, ← Nat.cast_sum] at hcoeff
  have hnat : (m + 1) * planePartitionCount (m + 1) =
      ∑ j ∈ Finset.range (m + 1), (∑ t ∈ (j + 1).divisors, t ^ 2) *
        planePartitionCount (m + 1 - (j + 1)) :=
    Nat.cast_injective hcoeff.symm
  have hreindex :
      (∑ j ∈ Finset.range (m + 1), (∑ t ∈ (j + 1).divisors, t ^ 2) *
          planePartitionCount (m + 1 - (j + 1))) =
        ∑ r ∈ Finset.Icc 1 (m + 1), ∑ t ∈ r.divisors,
          t ^ 2 * planePartitionCount (m + 1 - t * (r / t)) := by
    refine Finset.sum_nbij' (fun j ↦ j + 1) (fun r ↦ r - 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      rw [Finset.mem_range]
      omega
    · intro j _
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      omega
    · intro j _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ht)]
  rw [hnat, hreindex, sum_Icc_divisors_mul_swap (m + 1)
    fun t k ↦ t ^ 2 * planePartitionCount (m + 1 - t * k)]

end PlanePartitionRecursion

private lemma sigmaPartition_count_mul_sum_eq {σ : ℕ+ → ℕ+} {n : ℕ} (p : SigmaPartition σ n) :
    ∑' s : ℕ+, ((σ s : ℕ) * p.1.count s : ℝ≥0∞) = (n : ℝ≥0∞) := by
  classical
  have hzero : ∀ s : ℕ+, s ∉ p.1.toFinset → ((σ s : ℕ) * p.1.count s : ℝ≥0∞) = 0 := by
    intro s hs
    rw [Multiset.mem_toFinset] at hs
    simp [Multiset.count_eq_zero.mpr hs]
  rw [tsum_eq_sum hzero]
  norm_cast
  have hsum : ∀ m : Multiset ℕ+,
      ∑ s ∈ m.toFinset, (σ s : ℕ) * m.count s = (m.map fun a ↦ (σ a : ℕ)).sum := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons a m ih =>
      by_cases ha : a ∈ m
      · have hto : (a ::ₘ m).toFinset = m.toFinset := by
          ext x
          simp [ha]
        rw [hto, Multiset.map_cons, Multiset.sum_cons, ← ih,
          ← Finset.add_sum_erase _ _ (Multiset.mem_toFinset.mpr ha),
          ← Finset.add_sum_erase m.toFinset _ (Multiset.mem_toFinset.mpr ha)]
        simp only [Multiset.count_cons_self]
        have hrest : ∀ x ∈ m.toFinset.erase a,
            (σ x : ℕ) * (a ::ₘ m).count x = (σ x : ℕ) * m.count x := fun x hx ↦ by
          rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1]
        rw [Finset.sum_congr rfl hrest]
        ring
      · have hto : (a ::ₘ m).toFinset = insert a m.toFinset := Multiset.toFinset_cons a m
        rw [hto, Finset.sum_insert (mt Multiset.mem_toFinset.mp ha), Multiset.map_cons,
          Multiset.sum_cons, ← ih, Multiset.count_cons_self,
          Multiset.count_eq_zero.mpr ha, Nat.zero_add, Nat.mul_one]
        congr 1
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ a := fun h ↦ ha (h ▸ Multiset.mem_toFinset.mp hx)
        rw [Multiset.count_cons_of_ne hne]
  rw [hsum p.1, p.2]

private noncomputable def sigmaPartitionGeEquiv (σ : ℕ+ → ℕ+) (n : ℕ) (s : ℕ+) {k : ℕ}
    (hkn : k ≤ n / σ s) :
    {p : SigmaPartition σ n // k ≤ p.1.count s} ≃ SigmaPartition σ (n - σ s * k) where
  toFun p :=
    ⟨p.1.1 - Multiset.replicate k s, by
      have hsub : Multiset.replicate k s ≤ p.1.1 := by
        rw [Multiset.le_iff_count]
        intro a
        simp only [Multiset.count_replicate]
        split_ifs with ha
        · subst ha; exact p.2
        · exact Nat.zero_le _
      have hadd := Multiset.sub_add_cancel hsub
      have hsum_add := congrArg (fun m : Multiset ℕ+ ↦ (m.map fun a ↦ (σ a : ℕ)).sum) hadd
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
        Multiset.sum_replicate, smul_eq_mul, p.1.2] at hsum_add
      have hmul_le : (σ s : ℕ) * k ≤ n := (Nat.mul_le_mul_left _ hkn).trans (Nat.mul_div_le n _)
      rw [Nat.mul_comm k (σ s : ℕ)] at hsum_add
      omega⟩
  invFun q :=
    ⟨⟨q.1 + Multiset.replicate k s, by
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
        Multiset.sum_replicate, smul_eq_mul, q.2]
      have hmul_le : (σ s : ℕ) * k ≤ n := (Nat.mul_le_mul_left _ hkn).trans (Nat.mul_div_le n _)
      rw [Nat.mul_comm k (σ s : ℕ)]
      omega⟩, by
      simp⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    refine Multiset.sub_add_cancel ?_
    rw [Multiset.le_iff_count]
    intro a
    simp only [Multiset.count_replicate]
    split_ifs with ha
    · subst ha; exact p.2
    · exact Nat.zero_le _
  right_inv q := by
    apply Subtype.ext
    exact add_tsub_cancel_right q.1 (Multiset.replicate k s)

private noncomputable def enatToENNRealHom : ℕ∞ →+ ℝ≥0∞ where
  toFun := ENat.toENNReal
  map_zero' := ENat.toENNReal_zero
  map_add' := ENat.toENNReal_add

private lemma enat_tsum_toENNReal {ι : Type*} (f : ι → ℕ∞) :
    ((∑' i, f i : ℕ∞) : ℝ≥0∞) = ∑' i, (f i : ℝ≥0∞) :=
  ((CompleteLattice.summable : Summable f).hasSum.map
    enatToENNRealHom ENat.continuous_toENNReal).tsum_eq.symm

private lemma enat_sum_toENNReal {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) :
    ((∑ i ∈ s, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ s, (f i : ℝ≥0∞) :=
  map_sum enatToENNRealHom f s

/-- Generalized $\sigma$-restricted partition recursion in $\mathbb{N}_\infty$:
for every sequence $\sigma \colon \mathbb{N}_+ \to \mathbb{N}_+$ and every $n \in \mathbb{N}$,
$n \cdot p_\sigma(n) = \sum_{s \in \mathbb{N}_+} \sigma(s) \sum_{k=1}^{\lfloor n/\sigma(s) \rfloor}
p_\sigma(n - \sigma(s) k)$. -/
theorem sigmaPartitionCard_recursion (σ : ℕ+ → ℕ+) (n : ℕ) :
    (n : ℕ∞) * sigmaPartitionCard σ n =
      ∑' s : ℕ+, (σ s : ℕ∞) *
        ∑ k ∈ Finset.Icc 1 (n / σ s), sigmaPartitionCard σ (n - σ s * k) := by
  rw [← ENat.toENNReal_inj, ENat.toENNReal_mul, ENat.toENNReal_coe, enat_tsum_toENNReal]
  simp only [ENat.toENNReal_mul, ENat.toENNReal_coe, enat_sum_toENNReal]
  rw [sigmaPartitionCard_def, mul_comm, ← ENNReal.tsum_const]
  have h_lhs : (∑' p : SigmaPartition σ n, (n : ℝ≥0∞)) =
      ∑' s : ℕ+, ((σ s : ℝ≥0∞) * ∑' p : SigmaPartition σ n, (p.1.count s : ℝ≥0∞)) := by
    calc (∑' p : SigmaPartition σ n, (n : ℝ≥0∞))
        = ∑' p : SigmaPartition σ n, ∑' s : ℕ+, ((σ s : ℕ) * p.1.count s : ℝ≥0∞) :=
          tsum_congr fun p ↦ (sigmaPartition_count_mul_sum_eq p).symm
      _ = ∑' s : ℕ+, ∑' p : SigmaPartition σ n, ((σ s : ℝ≥0∞) * (p.1.count s : ℝ≥0∞)) := by
          rw [tsum_comm]
      _ = ∑' s : ℕ+, ((σ s : ℝ≥0∞) * ∑' p : SigmaPartition σ n, (p.1.count s : ℝ≥0∞)) := by
          exact tsum_congr fun s ↦ ENNReal.tsum_mul_left
  rw [h_lhs]
  refine tsum_congr fun s ↦ ?_
  congr 1
  have hcount_bound (p : SigmaPartition σ n) : p.1.count s ≤ n / σ s := by
    have hns : (p.1.count s) * (σ s : ℕ) ≤ n := by
      have hrep : Multiset.replicate (p.1.count s) s ≤ p.1 := by
        rw [Multiset.le_iff_count]
        intro a
        simp only [Multiset.count_replicate]
        split_ifs with ha
        · subst ha; exact le_rfl
        · exact Nat.zero_le _
      have hadd := Multiset.sub_add_cancel hrep
      have hsum := congrArg (fun m : Multiset ℕ+ ↦ (m.map fun a ↦ (σ a : ℕ)).sum) hadd
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
        Multiset.sum_replicate, smul_eq_mul, p.2] at hsum
      omega
    exact (Nat.le_div_iff_mul_le (σ s).pos).mpr hns
  have hnat_eq (p : SigmaPartition σ n) :
      (p.1.count s : ℝ≥0∞) =
        ∑ k ∈ Finset.Icc 1 (n / σ s), if k ≤ p.1.count s then (1 : ℝ≥0∞) else 0 := by
    have hb := hcount_bound p
    rw [Finset.sum_boole]
    have hfilt : (Finset.Icc 1 (n / σ s)).filter (fun k ↦ k ≤ p.1.count s) =
        Finset.Icc 1 (p.1.count s) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel]
  calc (∑' p : SigmaPartition σ n, (p.1.count s : ℝ≥0∞))
      = ∑' p : SigmaPartition σ n,
          ∑ k ∈ Finset.Icc 1 (n / σ s), if k ≤ p.1.count s then (1 : ℝ≥0∞) else 0 :=
        tsum_congr hnat_eq
    _ = ∑ k ∈ Finset.Icc 1 (n / σ s),
          ∑' p : SigmaPartition σ n, if k ≤ p.1.count s then (1 : ℝ≥0∞) else 0 :=
        Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable
    _ = ∑ k ∈ Finset.Icc 1 (n / σ s), (sigmaPartitionCard σ (n - σ s * k) : ℝ≥0∞) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hind : (fun p : SigmaPartition σ n ↦ if k ≤ p.1.count s then (1 : ℝ≥0∞) else 0) =
            {p : SigmaPartition σ n | k ≤ p.1.count s}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext p
          simp [Set.indicator]
        rw [hind, ← tsum_subtype {p : SigmaPartition σ n | k ≤ p.1.count s} (fun _ ↦ (1 : ℝ≥0∞)),
          ENNReal.tsum_one, sigmaPartitionCard_def]
        exact congrArg ENat.toENNReal (ENat.card_congr (sigmaPartitionGeEquiv σ n s hk.2))

/-- Finite $\sigma$-restricted partition recursion over the sublevel finset: whenever all sublevel
fibers $\{s \in \mathbb{N}_+ \mid \sigma(s) \le m\}$ are finite, for every $n \in \mathbb{N}$,
$n \cdot p_\sigma(n) = \sum_{s : \sigma(s) \le n} \sigma(s)
\sum_{k=1}^{\lfloor n/\sigma(s) \rfloor} p_\sigma(n - \sigma(s) k)$. -/
theorem sigmaPartitionCount_recursion {σ : ℕ+ → ℕ+}
    (hσ : ∀ m : ℕ, {s : ℕ+ | (σ s : ℕ) ≤ m}.Finite) (n : ℕ) :
    n * sigmaPartitionCount σ n =
      ∑ s ∈ (hσ n).toFinset, (σ s : ℕ) *
        ∑ k ∈ Finset.Icc 1 (n / σ s), sigmaPartitionCount σ (n - σ s * k) := by
  have hcard := sigmaPartitionCard_recursion σ n
  have hzero : ∀ s : ℕ+, s ∉ (hσ n).toFinset →
      (σ s : ℕ∞) * ∑ k ∈ Finset.Icc 1 (n / σ s), sigmaPartitionCard σ (n - σ s * k) = 0 := by
    intro s hs
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hs
    have hdiv : n / (σ s : ℕ) = 0 := Nat.div_eq_of_lt hs
    simp [hdiv]
  rw [tsum_eq_sum hzero, sigmaPartitionCard_eq_coe_sigmaPartitionCount hσ n] at hcard
  have hsum_cast :
      (∑ s ∈ (hσ n).toFinset, (σ s : ℕ∞) *
          ∑ k ∈ Finset.Icc 1 (n / σ s), sigmaPartitionCard σ (n - σ s * k)) =
        ((∑ s ∈ (hσ n).toFinset, (σ s : ℕ) *
          ∑ k ∈ Finset.Icc 1 (n / σ s), sigmaPartitionCount σ (n - σ s * k) : ℕ) : ℕ∞) := by
    push_cast
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact sigmaPartitionCard_eq_coe_sigmaPartitionCount hσ _
  rw [hsum_cast, ← Nat.cast_mul] at hcard
  exact Nat.cast_injective hcard

/-- Finite $\sigma$-restricted partition recursion as an indexed series in $\mathbb{N}$: whenever
all sublevel fibers $\{s \in \mathbb{N}_+ \mid \sigma(s) \le m\}$ are finite, for every
$n \in \mathbb{N}$,
$n \cdot p_\sigma(n) = \sum_{s \in \mathbb{N}_+} \sigma(s)
\sum_{k=1}^{\lfloor n/\sigma(s) \rfloor} p_\sigma(n - \sigma(s) k)$. -/
theorem sigmaPartitionCount_tsum_recursion {σ : ℕ+ → ℕ+}
    (hσ : ∀ m : ℕ, {s : ℕ+ | (σ s : ℕ) ≤ m}.Finite) (n : ℕ) :
    n * sigmaPartitionCount σ n =
      ∑' s : ℕ+, (σ s : ℕ) *
        ∑ k ∈ Finset.Icc 1 (n / σ s), sigmaPartitionCount σ (n - σ s * k) := by
  rw [sigmaPartitionCount_recursion hσ n, tsum_eq_sum]
  intro s hs
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hs
  simp [Nat.div_eq_of_lt hs]

/-- Finite $\sigma$-restricted partition recursion when $\sigma(s) \to \infty$ as $s \to \infty$.
-/
theorem sigmaPartitionCount_recursion_of_tendsto {σ : ℕ+ → ℕ+}
    (hσ : Filter.Tendsto (fun s : ℕ+ ↦ (σ s : ℕ)) Filter.atTop Filter.atTop) (n : ℕ) :
    ∃ F : Finset ℕ+,
      (∀ s, s ∈ F ↔ (σ s : ℕ) ≤ n) ∧
      n * sigmaPartitionCount σ n =
        ∑ s ∈ F, (σ s : ℕ) *
          ∑ k ∈ Finset.Icc 1 (n / σ s), sigmaPartitionCount σ (n - σ s * k) := by
  have hfin : ∀ m : ℕ, {s : ℕ+ | (σ s : ℕ) ≤ m}.Finite := by
    intro m
    obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp hσ (m + 1)
    have hsub : {s : ℕ+ | (σ s : ℕ) ≤ m} ⊆ PNat.val ⁻¹' Set.Iio (B : ℕ) := by
      intro s hs
      by_contra hnot
      have hge : B ≤ s := not_lt.mp hnot
      have := hB s hge
      simp only [Set.mem_ofPred_eq] at hs
      omega
    exact ((Set.finite_Iio (B : ℕ)).preimage PNat.coe_injective.injOn).subset hsub
  refine ⟨(hfin n).toFinset, fun s ↦ by simp, sigmaPartitionCount_recursion hfin n⟩

/-- Recursion for $d$-th power partitions: for all real $d > 0$ and $n \in \mathbb{N}$,
$n \cdot p_d(n) = \sum_{m=1}^{\lfloor (n+1)^{1/d} \rfloor} \lfloor m^d \rfloor
\sum_{k=1}^{\lfloor n / \lfloor m^d \rfloor \rfloor} p_d(n - \lfloor m^d \rfloor k)$. -/
theorem powerPartitionCount_recursion {d : ℝ} (hd : 0 < d) (n : ℕ) :
    n * powerPartitionCount d hd n =
      ∑ m ∈ Finset.Icc 1 (Nat.floor ((n + 1 : ℝ) ^ (1 / d))),
        Nat.floor ((m : ℝ) ^ d) *
          ∑ k ∈ Finset.Icc 1 (n / Nat.floor ((m : ℝ) ^ d)),
            powerPartitionCount d hd (n - Nat.floor ((m : ℝ) ^ d) * k) := by
  obtain ⟨F, hF, hrec⟩ := sigmaPartitionCount_recursion_of_tendsto (powerSeq_tendsto_atTop d hd) n
  rw [powerPartitionCount_def, hrec]
  simp_rw [← powerPartitionCount_def, coe_powerSeq]
  let M : ℕ := Nat.floor ((n + 1 : ℝ) ^ (1 / d))
  let g : ℕ → ℕ := fun m ↦ Nat.floor ((m : ℝ) ^ d) *
    ∑ k ∈ Finset.Icc 1 (n / Nat.floor ((m : ℝ) ^ d)),
      powerPartitionCount d hd (n - Nat.floor ((m : ℝ) ^ d) * k)
  have hfilt : ∑ m ∈ Finset.Icc 1 M, g m =
      ∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ ↦ Nat.floor ((m : ℝ) ^ d) ≤ n), g m := by
    refine (Finset.sum_filter_of_ne (fun m _ hm_ne ↦ ?_)).symm
    by_contra! hgt
    have hdiv : n / Nat.floor ((m : ℝ) ^ d) = 0 := Nat.div_eq_of_lt hgt
    simp [g, hdiv] at hm_ne
  rw [hfilt]
  refine Finset.sum_nbij' (fun s : ℕ+ ↦ (s : ℕ)) (fun m : ℕ ↦ Nat.succPNat (m - 1)) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    rw [hF, coe_powerSeq] at hs
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨s.pos, Nat.le_floor ?_⟩, hs⟩
    have hlt : ((s : ℝ) ^ d) < (n + 1 : ℝ) := by
      by_contra! hge
      have hge' : ((n + 1 : ℕ) : ℝ) ≤ (s : ℝ) ^ d := by push_cast; exact hge
      have hle : n + 1 ≤ Nat.floor ((s : ℝ) ^ d) := Nat.le_floor hge'
      omega
    calc (s : ℝ) = ((s : ℝ) ^ d) ^ (1 / d) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hd.ne', Real.rpow_one]
      _ ≤ (n + 1 : ℝ) ^ (1 / d) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlt.le (by positivity)
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rw [hF, coe_powerSeq, Nat.succPNat_coe, Nat.succ_eq_add_one, Nat.sub_add_cancel hm.1.1]
    exact hm.2
  · intro s _
    apply PNat.eq
    rw [Nat.succPNat_coe, Nat.succ_eq_add_one]
    exact Nat.sub_add_cancel s.pos
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rw [Nat.succPNat_coe, Nat.succ_eq_add_one]
    exact Nat.sub_add_cancel hm.1.1
  · intro s _
    rfl

/-- Recursion for positive-integer power partitions: for $d \ge 1$ and $n \in \mathbb{N}$,
$n \cdot p_d(n) = \sum_{m=1}^{\lfloor n^{1/d} \rfloor} m^d
\sum_{k=1}^{\lfloor n / m^d \rfloor} p_d(n - m^d k)$. -/
theorem powerPartitionCount_nat_recursion {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    n * powerPartitionCount (d : ℝ) (by positivity) n =
      ∑ m ∈ Finset.Icc 1 (Nat.floor ((n : ℝ) ^ (1 / (d : ℝ)))),
        m ^ d * ∑ k ∈ Finset.Icc 1 (n / m ^ d),
          powerPartitionCount (d : ℝ) (by positivity) (n - m ^ d * k) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [powerPartitionCount_recursion hd_pos n]
  have hsub : Finset.Icc 1 (Nat.floor ((n : ℝ) ^ (1 / (d : ℝ)))) ⊆
      Finset.Icc 1 (Nat.floor ((n + 1 : ℝ) ^ (1 / (d : ℝ)))) := by
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    refine ⟨hm.1, hm.2.trans (Nat.floor_mono ?_)⟩
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by positivity)
  have hzero : ∀ m ∈ Finset.Icc 1 (Nat.floor ((n + 1 : ℝ) ^ (1 / (d : ℝ)))),
      m ∉ Finset.Icc 1 (Nat.floor ((n : ℝ) ^ (1 / (d : ℝ)))) →
        Nat.floor ((m : ℝ) ^ (d : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (n / Nat.floor ((m : ℝ) ^ (d : ℝ))),
            powerPartitionCount (d : ℝ) hd_pos (n - Nat.floor ((m : ℝ) ^ (d : ℝ)) * k) = 0 := by
    intro m hm hnot
    rw [Finset.mem_Icc] at hm hnot
    have hgt : Nat.floor ((n : ℝ) ^ (1 / (d : ℝ))) < m := by omega
    have hreal_gt : (n : ℝ) ^ (1 / (d : ℝ)) < (m : ℝ) :=
      (Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg _) _)).mp hgt
    have hpow_gt : (n : ℝ) < (m : ℝ) ^ (d : ℝ) := by
      calc (n : ℝ) = ((n : ℝ) ^ (1 / (d : ℝ))) ^ (d : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
        _ < (m : ℝ) ^ (d : ℝ) :=
            Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hreal_gt hd_pos
    have hnat_gt : n < m ^ d := by
      rw [Real.rpow_natCast] at hpow_gt
      exact_mod_cast hpow_gt
    have hfloor_eq : Nat.floor ((m : ℝ) ^ (d : ℝ)) = m ^ d := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.floor_natCast (m ^ d)
    rw [hfloor_eq, Nat.div_eq_of_lt hnat_gt]
    simp
  rw [← Finset.sum_subset hsub hzero]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfloor_eq : Nat.floor ((m : ℝ) ^ (d : ℝ)) = m ^ d := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.floor_natCast (m ^ d)
  rw [hfloor_eq]

/-- Recursion for prime partitions: for every $n \in \mathbb{N}$,
$n \cdot pp(n) = \sum_{p \in \mathcal{P} \cap [n]} p \sum_{k=1}^{\lfloor n/p \rfloor} pp(n - p k)$.
-/
theorem primePartitionCount_recursion (n : ℕ) :
    n * primePartitionCount n =
      ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
        p * ∑ k ∈ Finset.Icc 1 (n / p), primePartitionCount (n - p * k) := by
  classical
  obtain ⟨F, hF, hrec⟩ := sigmaPartitionCount_recursion_of_tendsto primeSeq_tendsto_atTop n
  rw [primePartitionCount_eq_sigmaPartitionCount, hrec]
  simp_rw [← primePartitionCount_eq_sigmaPartitionCount, coe_primeSeq]
  refine Finset.sum_nbij' (fun s : ℕ+ ↦ Nat.nth Nat.Prime ((s : ℕ) - 1))
    (fun p : ℕ ↦ Nat.succPNat (Nat.count Nat.Prime p)) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    rw [hF, coe_primeSeq] at hs
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hp := Nat.prime_nth_prime ((s : ℕ) - 1)
    exact ⟨⟨hp.two_le, hs⟩, hp⟩
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [hF, coe_primeSeq, Nat.succPNat_coe, Nat.succ_sub_one, Nat.nth_count hp.2]
    exact hp.1.2
  · intro s _
    apply PNat.eq
    rw [Nat.succPNat_coe, Nat.succ_eq_add_one,
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    exact Nat.sub_add_cancel s.pos
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Nat.succPNat_coe, Nat.succ_sub_one, Nat.nth_count hp.2]
  · intro s _
    rfl

end Papers.arxiv_2606_06068

