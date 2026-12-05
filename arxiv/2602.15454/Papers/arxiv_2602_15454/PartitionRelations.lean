module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurab Bardhan, Nipen Saikia, "Relations
   for partitions with distinct even parts except the largest part which is even",
   arXiv:2602.15454, https://arxiv.org/abs/2602.15454. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Papers.arxiv_2602_15454.DeGeneratingFunctions

/-!
# Partition Relations Connecting `DE_e`, `DE_{e1}`, `DE_{e\ge 2}`, `DE_2`, `DE_{\ge 3}` with `reg_4`

Formal generating-series identities, linear recurrences, and finite alternating $4$-regular sums
from Section 1 (Andrews--Bachraoui identities `\eqref{an1}`, `\eqref{an2}`, `\eqref{kj}`, and
Corollaries 1--4) and Section 3 (Theorems 5, 6, and 7) of Bardhan--Saikia (`arXiv:2602.15454`).

## Main declarations

- `one_add_X_mul_de1Series`, `one_add_X_cube_mul_de3Series`, `one_add_X_cube_mul_de2Series`:
  generating series identities `\eqref{an2}`, `\eqref{an1}`, and `\eqref{kj}`.
- `andrews_bachraoui_cor1`, `andrews_bachraoui_cor2`, `andrews_bachraoui_cor3`,
  `andrews_bachraoui_cor4`: Andrews--Bachraoui partition relations (Section 1).
- `one_add_X_cube_mul_deESeries`, `deECount_add_deECount_sub_three`, `theorem_five_repaired`:
  generating series `\eqref{pt5e3}`, recurrence `\eqref{pt5e4}`, and repaired Theorem 5
  (`\eqref{t5e}`, including the boundary term `(-1)^{n/3}` when `3 ∣ n`).
- `one_add_X_mul_deE1Series`, `deE1Count_succ_add_deE1Count`, `theorem_six`:
  generating series `\eqref{pt6e3}`, recurrence `\eqref{pt6e4}`, and Theorem 6 (`\eqref{t6e}`).
- `theorem_seven_repaired`: repaired Theorem 7 (`\eqref{t7e}`, with upper summation limit
  `(n - 1) / 3`).
-/

@[expose] public section

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Papers.arxiv_2602_15454

/-! ### Telescoping Identities and Andrews--Bachraoui Series (`\eqref{an1}`, `\eqref{an2}`) -/

private lemma hasSum_of_X_pow_dvd' {R : Type*} [CommRing R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} (hf : ∀ n m : ℕ, n < m → (X : R⟦X⟧) ^ (n + 1) ∣ f m) :
    HasSum f (PowerSeries.mk fun n ↦ ∑ m ∈ Finset.range (n + 1), coeff n (f m)) := by
  rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  refine tendsto_atTop_of_eventually_const (i₀ := Finset.range (n + 1)) fun s hs ↦ ?_
  rw [coeff_mk, map_sum, ← Finset.sum_subset hs]
  intro m _ hm
  have hlt : n < m := by
    rw [Finset.mem_range] at hm
    omega
  exact (X_pow_dvd_iff.mp (hf n m hlt)) n (Nat.lt_succ_self n)

private lemma mul_inv_oneSubXPowUnit (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    (1 - (X : R⟦X⟧) ^ k) * (((oneSubXPowUnit R k hk)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
  have hval : ((oneSubXPowUnit R k hk : R⟦X⟧ˣ) : R⟦X⟧) = 1 - (X : R⟦X⟧) ^ k := rfl
  rw [← hval, ← Units.val_mul, mul_inv_cancel, Units.val_one]

private lemma isUnit_one_add_X_pow (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    IsUnit (1 + (X : R⟦X⟧) ^ k) := by
  rw [isUnit_iff_constantCoeff, map_add, map_one, map_pow, constantCoeff_X, zero_pow hk, add_zero]
  exact isUnit_one

private lemma telescope_evenDistinct_oddLe (R : Type*) [CommRing R] (m : ℕ) :
    (1 + (X : R⟦X⟧)) * (evenDistinctPoly R m * oddLeSeries R (m + 1) * (X : R⟦X⟧) ^ (2 * m + 1)) =
      evenDistinctPoly R (m + 1) * oddLeSeries R (m + 1) -
        evenDistinctPoly R m * oddLeSeries R m := by
  set E := evenDistinctPoly R m
  set O := oddLeSeries R m
  set u := (((oneSubXPowUnit R (2 * m + 1) (by omega))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hE : evenDistinctPoly R (m + 1) = E * (1 + (X : R⟦X⟧) ^ (2 * m + 2)) :=
    Finset.prod_range_succ _ m
  have hO : oddLeSeries R (m + 1) = O * u :=
    Finset.prod_range_succ _ m
  have hu : (1 - (X : R⟦X⟧) ^ (2 * m + 1)) * u = 1 :=
    mul_inv_oneSubXPowUnit R (2 * m + 1) (by omega)
  rw [hE, hO]
  calc (1 + (X : R⟦X⟧)) * (E * (O * u) * (X : R⟦X⟧) ^ (2 * m + 1))
      = E * O * u * ((1 + (X : R⟦X⟧)) * (X : R⟦X⟧) ^ (2 * m + 1)) := by ring
    _ = E * O * u * ((1 + (X : R⟦X⟧) ^ (2 * m + 2)) - (1 - (X : R⟦X⟧) ^ (2 * m + 1))) := by
        congr 1
        rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]
        ring
    _ = E * (1 + (X : R⟦X⟧) ^ (2 * m + 2)) * (O * u) -
          E * O * ((1 - (X : R⟦X⟧) ^ (2 * m + 1)) * u) := by ring
    _ = E * (1 + (X : R⟦X⟧) ^ (2 * m + 2)) * (O * u) - E * O := by rw [hu, mul_one]

private lemma telescope_de3_step (R : Type*) [CommRing R] (m : ℕ) :
    evenDistinctPoly R (m + 1) * oddLeSeries R (m + 1) * (X : R⟦X⟧) ^ (2 * (m + 1) + 1) +
      (X : R⟦X⟧) ^ 3 * (evenDistinctPoly R m * oddLeSeries R m * (X : R⟦X⟧) ^ (2 * m + 1)) =
      (X : R⟦X⟧) ^ 2 *
        (evenDistinctPoly R (m + 1) * oddLeSeries R (m + 1) -
          evenDistinctPoly R m * oddLeSeries R m) := by
  set E := evenDistinctPoly R m
  set O := oddLeSeries R m
  set u := (((oneSubXPowUnit R (2 * m + 1) (by omega))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hE : evenDistinctPoly R (m + 1) = E * (1 + (X : R⟦X⟧) ^ (2 * m + 2)) :=
    Finset.prod_range_succ _ m
  have hO : oddLeSeries R (m + 1) = O * u :=
    Finset.prod_range_succ _ m
  have hu : (1 - (X : R⟦X⟧) ^ (2 * m + 1)) * u = 1 :=
    mul_inv_oneSubXPowUnit R (2 * m + 1) (by omega)
  have hp1 : (X : R⟦X⟧) ^ (2 * m + 2) = (X : R⟦X⟧) ^ (2 * m + 1) * (X : R⟦X⟧) := by
    rw [← pow_succ]
  have hp2 : (X : R⟦X⟧) ^ (2 * m + 3) = (X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ (2 * m + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [← telescope_evenDistinct_oddLe R m, hE, hO]
  calc E * (1 + (X : R⟦X⟧) ^ (2 * m + 2)) * (O * u) * (X : R⟦X⟧) ^ (2 * (m + 1) + 1) +
        (X : R⟦X⟧) ^ 3 * (E * O * (X : R⟦X⟧) ^ (2 * m + 1))
      = E * (1 + (X : R⟦X⟧) ^ (2 * m + 2)) * (O * u) * (X : R⟦X⟧) ^ (2 * m + 3) +
          (X : R⟦X⟧) ^ 3 * (E * (O * ((1 - (X : R⟦X⟧) ^ (2 * m + 1)) * u)) *
            (X : R⟦X⟧) ^ (2 * m + 1)) := by rw [hu, mul_one]; ring_nf
    _ = E * (O * u) * (X : R⟦X⟧) ^ (2 * m + 3) *
          ((1 + (X : R⟦X⟧) ^ (2 * m + 2)) + (X : R⟦X⟧) * (1 - (X : R⟦X⟧) ^ (2 * m + 1))) := by
        rw [hp2, show (X : R⟦X⟧) ^ 3 = (X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) by ring]
        ring
    _ = (X : R⟦X⟧) ^ 2 * ((1 + (X : R⟦X⟧)) * (E * (O * u) * (X : R⟦X⟧) ^ (2 * m + 1))) := by
        rw [hp1, hp2]
        ring

private lemma tendsto_evenDistinct_mul_oddLe (R : Type*) [CommRing R] [TopologicalSpace R] :
    Filter.Tendsto (fun m : ℕ ↦ evenDistinctPoly R m * oddLeSeries R m)
      Filter.atTop (nhds (pedSeries R)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro r
  refine tendsto_atTop_of_eventually_const (i₀ := r) fun m hm ↦ ?_
  rw [coeff_evenDistinctPoly_mul_oddLeSeries, coeff_pedSeries, pedCount_def]
  congr 2
  ext p
  simp only [mem_oddMaxBoundedFinset, mem_pedFinset]
  refine ⟨fun h a ha hae ↦ h.2 a ha hae, fun h ↦ ⟨fun a ha ↦ ?_, h⟩⟩
  have hle : a ≤ r := p.le_of_mem_parts ha
  exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩

private lemma tendsto_zero_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    {g : ℕ → R⟦X⟧} (hg : ∀ n m : ℕ, n < m → (X : R⟦X⟧) ^ (n + 1) ∣ g m) :
    Filter.Tendsto g Filter.atTop (nhds 0) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  refine tendsto_atTop_of_eventually_const (i₀ := n + 1) fun m hm ↦ ?_
  rw [map_zero]
  exact (X_pow_dvd_iff.mp (hg n m (by omega))) n (Nat.lt_succ_self n)

/-- **Andrews--Bachraoui `\eqref{an2}`**:
`(1 + X) * ∑_{n ≥ 0} DE1(n) X^n = ∑_{n ≥ 0} reg_4(n) X^n - 1` in `R⟦X⟧`. -/
theorem one_add_X_mul_de1Series (R : Type*) [CommRing R] :
    (1 + (X : R⟦X⟧)) * deGeSeries R 1 = regSeries R 4 - 1 := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  rw [de1Series_eq_tsum R, ← pedSeries_eq_regSeries_four R]
  have hsum := hasSum_of_X_pow_dvd'
    (f := fun m : ℕ ↦ evenDistinctPoly R m * oddLeSeries R (m + 1) * (X : R⟦X⟧) ^ (2 * m + 1))
    fun d m hm ↦ dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by omega)) _
  rw [hsum.tsum_eq]
  have hmul := hsum.mul_left (1 + (X : R⟦X⟧))
  have htend : Filter.Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (1 + (X : R⟦X⟧)) *
        (evenDistinctPoly R m * oddLeSeries R (m + 1) * (X : R⟦X⟧) ^ (2 * m + 1)))
      Filter.atTop (nhds (pedSeries R - 1)) := by
    have hsub : ∀ N : ℕ,
        (∑ m ∈ Finset.range N, (1 + (X : R⟦X⟧)) *
          (evenDistinctPoly R m * oddLeSeries R (m + 1) * (X : R⟦X⟧) ^ (2 * m + 1))) =
        evenDistinctPoly R N * oddLeSeries R N - 1 := by
      intro N
      simp_rw [telescope_evenDistinct_oddLe R]
      rw [Finset.sum_range_sub (fun m ↦ evenDistinctPoly R m * oddLeSeries R m) N]
      simp [evenDistinctPoly_def, oddLeSeries_def]
    simp_rw [hsub]
    exact (tendsto_evenDistinct_mul_oddLe R).sub tendsto_const_nhds
  exact tendsto_nhds_unique hmul.tendsto_sum_nat htend

/-- **Andrews--Bachraoui `\eqref{an1}`**:
`(1 + X^3) * ∑_{n ≥ 0} DE3(n) X^n = X^2 * ∑_{n ≥ 0} reg_4(n) X^n - X^2 + X` in `R⟦X⟧`. -/
theorem one_add_X_cube_mul_de3Series (R : Type*) [CommRing R] :
    (1 + (X : R⟦X⟧) ^ 3) * deEqSeries R 1 =
      (X : R⟦X⟧) ^ 2 * regSeries R 4 - (X : R⟦X⟧) ^ 2 + (X : R⟦X⟧) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  rw [de3Series_eq_tsum R, ← pedSeries_eq_regSeries_four R]
  set u : ℕ → R⟦X⟧ := fun m ↦ evenDistinctPoly R m * oddLeSeries R m * (X : R⟦X⟧) ^ (2 * m + 1)
  have hu_dvd : ∀ d m : ℕ, d < m → (X : R⟦X⟧) ^ (d + 1) ∣ u m :=
    fun d m hm ↦ dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by omega)) _
  have hsum := hasSum_of_X_pow_dvd' hu_dvd
  rw [hsum.tsum_eq]
  have hmul := hsum.mul_left (1 + (X : R⟦X⟧) ^ 3)
  have htend_shift : Filter.Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), (1 + (X : R⟦X⟧) ^ 3) * u m)
      Filter.atTop (nhds ((1 + (X : R⟦X⟧) ^ 3) *
        (PowerSeries.mk fun n ↦ ∑ m ∈ Finset.range (n + 1), coeff n (u m)))) :=
    hmul.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have htend_rhs : Filter.Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), (1 + (X : R⟦X⟧) ^ 3) * u m)
      Filter.atTop (nhds ((X : R⟦X⟧) ^ 2 * pedSeries R - (X : R⟦X⟧) ^ 2 + (X : R⟦X⟧))) := by
    have hsum_id : ∀ N : ℕ,
        (∑ m ∈ Finset.range (N + 1), (1 + (X : R⟦X⟧) ^ 3) * u m) =
        (X : R⟦X⟧) ^ 2 * (evenDistinctPoly R N * oddLeSeries R N) - (X : R⟦X⟧) ^ 2 +
          (X : R⟦X⟧) + (X : R⟦X⟧) ^ 3 * u N := by
      intro N
      have h1 : (∑ m ∈ Finset.range (N + 1), (1 + (X : R⟦X⟧) ^ 3) * u m) =
          (∑ m ∈ Finset.range (N + 1), u m) +
            (X : R⟦X⟧) ^ 3 * (∑ m ∈ Finset.range (N + 1), u m) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [h1]
      nth_rw 1 [Finset.sum_range_succ' u N]
      nth_rw 1 [Finset.sum_range_succ u N]
      have hadd : (∑ k ∈ Finset.range N, u (k + 1)) + u 0 +
          (X : R⟦X⟧) ^ 3 * ((∑ x ∈ Finset.range N, u x) + u N) =
          (∑ m ∈ Finset.range N, (u (m + 1) + (X : R⟦X⟧) ^ 3 * u m)) +
            u 0 + (X : R⟦X⟧) ^ 3 * u N := by
        rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum]; ring
      rw [hadd]
      have hu0 : u 0 = (X : R⟦X⟧) := by simp [u, evenDistinctPoly_def, oddLeSeries_def]
      have hstep : ∀ m ∈ Finset.range N,
          u (m + 1) + (X : R⟦X⟧) ^ 3 * u m =
            (X : R⟦X⟧) ^ 2 *
              (evenDistinctPoly R (m + 1) * oddLeSeries R (m + 1) -
                evenDistinctPoly R m * oddLeSeries R m) := fun m _ ↦ telescope_de3_step R m
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum,
        Finset.sum_range_sub (fun m ↦ evenDistinctPoly R m * oddLeSeries R m) N, hu0]
      simp only [evenDistinctPoly_def, oddLeSeries_def, Finset.range_zero, Finset.prod_empty,
        mul_one]
      ring
    simp_rw [hsum_id]
    have hlim1 : Filter.Tendsto
        (fun N : ℕ ↦ (X : R⟦X⟧) ^ 2 * (evenDistinctPoly R N * oddLeSeries R N) -
          (X : R⟦X⟧) ^ 2 + (X : R⟦X⟧))
        Filter.atTop (nhds ((X : R⟦X⟧) ^ 2 * pedSeries R - (X : R⟦X⟧) ^ 2 + (X : R⟦X⟧))) :=
      (((tendsto_evenDistinct_mul_oddLe R).const_mul ((X : R⟦X⟧) ^ 2)).sub
        tendsto_const_nhds).add tendsto_const_nhds
    have hlim2 : Filter.Tendsto (fun N : ℕ ↦ (X : R⟦X⟧) ^ 3 * u N) Filter.atTop (nhds 0) := by
      simpa using (tendsto_zero_of_X_pow_dvd hu_dvd).const_mul ((X : R⟦X⟧) ^ 3)
    simpa using hlim1.add hlim2
  exact tendsto_nhds_unique htend_shift htend_rhs

/-- **Andrews--Bachraoui `\eqref{kj}`**:
`(1 + X^3) * ∑_{n ≥ 0} DE2(n) X^n = ∑_{n ≥ 0} reg_{4>1}(n) X^n - 1` in `R⟦X⟧`. -/
theorem one_add_X_cube_mul_de2Series (R : Type*) [CommRing R] :
    (1 + (X : R⟦X⟧) ^ 3) * deGeSeries R 2 = regGtOneSeries R 4 - 1 := by
  have hdecomp : deGeSeries R 1 = deEqSeries R 1 + deGeSeries R 2 := by
    ext n
    simp [deGeCount_eq_deEqCount_add_deGeCount_succ 1 n]
  have hge2 : deGeSeries R 2 = deGeSeries R 1 - deEqSeries R 1 :=
    eq_sub_of_add_eq' hdecomp.symm
  refine (isUnit_one_add_X_pow R (k := 1) one_ne_zero).mul_left_cancel ?_
  rw [pow_one]
  calc (1 + (X : R⟦X⟧)) * ((1 + (X : R⟦X⟧) ^ 3) * deGeSeries R 2)
      = (1 + (X : R⟦X⟧) ^ 3) * ((1 + (X : R⟦X⟧)) * deGeSeries R 1) -
          (1 + (X : R⟦X⟧)) * ((1 + (X : R⟦X⟧) ^ 3) * deEqSeries R 1) := by rw [hge2]; ring
    _ = (1 + (X : R⟦X⟧) ^ 3) * (regSeries R 4 - 1) -
          (1 + (X : R⟦X⟧)) * ((X : R⟦X⟧) ^ 2 * regSeries R 4 - (X : R⟦X⟧) ^ 2 + (X : R⟦X⟧)) := by
        rw [one_add_X_mul_de1Series R, one_add_X_cube_mul_de3Series R]
    _ = (1 + (X : R⟦X⟧)) * ((1 - (X : R⟦X⟧)) * regSeries R 4 - 1) := by ring
    _ = (1 + (X : R⟦X⟧)) * (regGtOneSeries R 4 - 1) := by
        rw [regGtOneSeries_eq_one_sub_X_mul_regSeries R (t := 4) (by decide)]

/-! ### Andrews--Bachraoui Corollaries 1--4 (`Section 1`) -/

/-- **Andrews--Bachraoui Corollary 1**: for `0 < n`, `DE1(n) + DE1(n - 1) = reg_4(n)`. -/
theorem andrews_bachraoui_cor1 {n : ℕ} (hn : 0 < n) :
    de1Count n + de1Count (n - 1) = regPartitionCount 4 n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := congrArg (coeff (m + 1)) (one_add_X_mul_de1Series ℤ)
  rw [add_mul, one_mul, map_add, coeff_deGeSeries, coeff_succ_X_mul, coeff_deGeSeries,
    map_sub, coeff_regSeries, coeff_one, ite_eq_right (by omega), sub_zero] at h
  exact Nat.cast_injective (R := ℤ) (by simpa using h)

/-- **Andrews--Bachraoui Corollary 2**: for `0 < n`, `DE2(n) + DE2(n - 3) = reg_{4>1}(n)`. -/
theorem andrews_bachraoui_cor2 {n : ℕ} (hn : 0 < n) :
    de2Count n + de2Count (n - 3) = regGtOneCount 4 n := by
  have h := congrArg (coeff n) (one_add_X_cube_mul_de2Series ℤ)
  rw [add_mul, one_mul, map_add, coeff_deGeSeries, mul_comm ((X : ℤ⟦X⟧) ^ 3), coeff_mul_X_pow',
    map_sub, coeff_regGtOneSeries, coeff_one] at h
  rw [ite_eq_right (Nat.ne_of_gt hn), sub_zero] at h
  by_cases h3 : 3 ≤ n
  · rw [ite_eq_left h3, coeff_deGeSeries] at h
    exact Nat.cast_injective (R := ℤ) (by simpa using h)
  · have hsub0 : n - 3 = 0 := by omega
    rw [ite_eq_right h3, add_zero] at h
    rw [hsub0]
    simp only [de2Count_eq_deGeCount, deGeCount_zero_right, add_zero]
    exact Nat.cast_injective (R := ℤ) (by simpa using h)

/-- **Andrews--Bachraoui Corollary 3**: for `1 < n`, `DE3(n + 2) + DE3(n - 1) = reg_4(n)`. -/
theorem andrews_bachraoui_cor3 {n : ℕ} (hn : 1 < n) :
    de3Count (n + 2) + de3Count (n - 1) = regPartitionCount 4 n := by
  have h := congrArg (coeff (n + 2)) (one_add_X_cube_mul_de3Series ℤ)
  rw [add_mul, one_mul, map_add, coeff_deEqSeries, mul_comm ((X : ℤ⟦X⟧) ^ 3), coeff_mul_X_pow',
    ite_eq_left (by omega), show n + 2 - 3 = n - 1 by omega, coeff_deEqSeries,
    map_add, map_sub, mul_comm ((X : ℤ⟦X⟧) ^ 2), coeff_mul_X_pow', ite_eq_left (by omega),
    show n + 2 - 2 = n by omega, coeff_regSeries, coeff_X_pow, ite_eq_right (by omega),
    coeff_X, ite_eq_right (by omega), sub_zero, add_zero] at h
  exact Nat.cast_injective (R := ℤ) (by simpa using h)

/-- **Andrews--Bachraoui Corollary 4**: for `1 < n`,
`DE3(n + 2) + DE3(n - 1) = DE1(n) + DE1(n - 1)`. -/
theorem andrews_bachraoui_cor4 {n : ℕ} (hn : 1 < n) :
    de3Count (n + 2) + de3Count (n - 1) = de1Count n + de1Count (n - 1) := by
  rw [andrews_bachraoui_cor3 hn, andrews_bachraoui_cor1 (by omega)]

/-! ### Repaired Theorems 4 and 3 (`Section 2`, `\eqref{t4e}` and `\eqref{t3e}`) -/

/-- **Repaired Theorem 4 (`\ref{t4}`, `\eqref{t4e}`)**: because `\eqref{pt3e1}` in the source
inherits the missing `(q^2; q^2)_n` denominator from `\eqref{ie4}`, `DE_2(n)` alone does not
satisfy the pure `reg_4`-recurrence `\eqref{t4e}` (refuted at `n = 12` by
`erratum_theorem4_counterexample`; its true `q`-series is given by `theorem_two` at `k = 2`).
Combined with `DE_{\ge 3}(n)` via `DE_{\ge 2}(n) = DE_2(n) + DE_{\ge 3}(n)`, `DE_2(n)` satisfies
the exact `4`-regular relation
$$DE_2(n) + DE_2(n - 3) = reg_4(n) - reg_4(n - 1) - DE_{\ge 3}(n) - DE_{\ge 3}(n - 3)
  \qquad (n \ge 3).$$ -/
theorem theorem_four_repaired {n : ℕ} (hn : 3 ≤ n) :
    (deEqCount 2 n : ℤ) + (deEqCount 2 (n - 3) : ℤ) =
      (regPartitionCount 4 n : ℤ) - (regPartitionCount 4 (n - 1) : ℤ) -
        (deGeCount 3 n : ℤ) - (deGeCount 3 (n - 3) : ℤ) := by
  have hcor := andrews_bachraoui_cor2 (n := n) (by omega)
  have hgt := regGtOneCount_add_regPartitionCount_pred (t := 4) (by decide) (n := n) (by omega)
  have hd1 := deGeCount_eq_deEqCount_add_deGeCount_succ 2 n
  have hd2 := deGeCount_eq_deEqCount_add_deGeCount_succ 2 (n - 3)
  have hcor_z : (de2Count n : ℤ) + (de2Count (n - 3) : ℤ) = (regGtOneCount 4 n : ℤ) := by
    exact_mod_cast hcor
  have hgt_z : (regGtOneCount 4 n : ℤ) + (regPartitionCount 4 (n - 1) : ℤ) =
      (regPartitionCount 4 n : ℤ) := by
    exact_mod_cast hgt
  have hd1_z : (deGeCount 2 n : ℤ) = (deEqCount 2 n : ℤ) + (deGeCount 3 n : ℤ) := by
    exact_mod_cast hd1
  have hd2_z : (deGeCount 2 (n - 3) : ℤ) =
      (deEqCount 2 (n - 3) : ℤ) + (deGeCount 3 (n - 3) : ℤ) := by
    exact_mod_cast hd2
  rw [de2Count_eq_deGeCount, de2Count_eq_deGeCount, hd1_z, hd2_z] at hcor_z
  linarith

/-- **Repaired Theorem 3 (`\ref{t3}`, `\eqref{t3e}`)**: because `\eqref{pt4e1}` in the source
substitutes the misstated `\eqref{pt3e1}`, `DE_{\ge 3}(n)` alone does not satisfy the pure
`reg_4`-recurrence `\eqref{t3e}` (refuted at `n = 10` by `erratum_theorem3_counterexample`; its
true `q`-series is given by `theorem_one` at `k = 3`). Combined with `DE_2(n)`, `DE_{\ge 3}(n)`
satisfies the exact `4`-regular relation
$$DE_{\ge 3}(n) + DE_{\ge 3}(n - 3) = reg_4(n) - reg_4(n - 1) - DE_2(n) - DE_2(n - 3)
  \qquad (n \ge 3).$$ -/
theorem theorem_three_repaired {n : ℕ} (hn : 3 ≤ n) :
    (deGeCount 3 n : ℤ) + (deGeCount 3 (n - 3) : ℤ) =
      (regPartitionCount 4 n : ℤ) - (regPartitionCount 4 (n - 1) : ℤ) -
        (deEqCount 2 n : ℤ) - (deEqCount 2 (n - 3) : ℤ) := by
  have h4 := theorem_four_repaired hn
  linarith

/-! ### Generating Series, Recurrences, and Theorems 5, 6, and 7 (`Section 3`) -/

/-- **Equation `\eqref{pt5e3}`**:
`(1 + X^3) * ∑_{n ≥ 0} DE_e(n) X^n = X * ∑_{n ≥ 0} reg_4(n) X^n - X + 1` in `R⟦X⟧`. -/
theorem one_add_X_cube_mul_deESeries (R : Type*) [CommRing R] :
    (1 + (X : R⟦X⟧) ^ 3) * deESeries R =
      (X : R⟦X⟧) * regSeries R 4 - (X : R⟦X⟧) + 1 := by
  have hshift : (X : R⟦X⟧) * deESeries R = deEqSeries R 1 := by
    ext n
    rcases n with _ | n
    · rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul,
        ← coeff_zero_eq_constantCoeff, coeff_deEqSeries, deEqCount_zero_right, Nat.cast_zero]
    · rw [coeff_succ_X_mul, coeff_deESeries, coeff_deEqSeries, deECount_eq_deEqCount_one_succ]
  have hX : (X : R⟦X⟧) * ((1 + (X : R⟦X⟧) ^ 3) * deESeries R) =
      (X : R⟦X⟧) * ((X : R⟦X⟧) * regSeries R 4 - (X : R⟦X⟧) + 1) := by
    calc (X : R⟦X⟧) * ((1 + (X : R⟦X⟧) ^ 3) * deESeries R)
        = (1 + (X : R⟦X⟧) ^ 3) * ((X : R⟦X⟧) * deESeries R) := by ring
      _ = (1 + (X : R⟦X⟧) ^ 3) * deEqSeries R 1 := by rw [hshift]
      _ = (X : R⟦X⟧) ^ 2 * regSeries R 4 - (X : R⟦X⟧) ^ 2 + (X : R⟦X⟧) :=
          one_add_X_cube_mul_de3Series R
      _ = (X : R⟦X⟧) * ((X : R⟦X⟧) * regSeries R 4 - (X : R⟦X⟧) + 1) := by ring
  ext n
  have hn := congrArg (coeff (n + 1)) hX
  simpa only [coeff_succ_X_mul] using hn

/-- **Equation `\eqref{pt5e4}`**: for `3 ≤ n`, `DE_e(n) + DE_e(n - 3) = reg_4(n - 1)`. -/
theorem deECount_add_deECount_sub_three {n : ℕ} (hn : 3 ≤ n) :
    deECount n + deECount (n - 3) = regPartitionCount 4 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h := congrArg (coeff (m + 3)) (one_add_X_cube_mul_deESeries ℤ)
  rw [add_mul, one_mul, map_add, coeff_deESeries, mul_comm ((X : ℤ⟦X⟧) ^ 3), coeff_mul_X_pow',
    ite_eq_left (by omega), show m + 3 - 3 = m by omega, coeff_deESeries,
    map_add, map_sub, show m + 3 = (m + 2) + 1 by omega, coeff_succ_X_mul, coeff_regSeries,
    coeff_X, ite_eq_right (by omega), coeff_one, ite_eq_right (by omega), sub_zero, add_zero] at h
  exact Nat.cast_injective (R := ℤ) (by simpa using h)

private lemma regPartitionCount_four_zero_one :
    regPartitionCount 4 0 = 1 ∧ regPartitionCount 4 1 = 1 := by
  have h0 : regPartitionFinset 4 0 = Finset.univ := by
    ext p; simp only [mem_regPartitionFinset, Finset.mem_univ, iff_true]
    intro a ha; have := p.parts_pos ha; have := p.le_of_mem_parts ha; omega
  have h1 : regPartitionFinset 4 1 = Finset.univ := by
    ext p; simp only [mem_regPartitionFinset, Finset.mem_univ, iff_true]
    intro a ha; have := p.le_of_mem_parts ha; have := p.parts_pos ha
    have ha1 : a = 1 := by omega
    subst ha1; decide
  rw [regPartitionCount_def, h0, regPartitionCount_def, h1, Finset.card_univ, Finset.card_univ]
  exact ⟨by simp, by simp⟩

private lemma deECount_zero_one_two :
    deECount 0 = 1 ∧ deECount 1 = 0 ∧ deECount 2 = 1 := by
  have h0 := congrArg (coeff 0) (one_add_X_cube_mul_deESeries ℤ)
  have h1 := congrArg (coeff 1) (one_add_X_cube_mul_deESeries ℤ)
  have h2 := congrArg (coeff 2) (one_add_X_cube_mul_deESeries ℤ)
  rw [add_mul, one_mul, map_add, coeff_deESeries, mul_comm ((X : ℤ⟦X⟧) ^ 3), coeff_mul_X_pow',
    ite_eq_right (by omega), add_zero, map_add, map_sub, coeff_zero_eq_constantCoeff, map_mul,
    constantCoeff_X, zero_mul, sub_zero, constantCoeff_one, zero_add] at h0
  rw [add_mul, one_mul, map_add, coeff_deESeries, mul_comm ((X : ℤ⟦X⟧) ^ 3), coeff_mul_X_pow',
    ite_eq_right (by omega), add_zero, map_add, map_sub, coeff_succ_X_mul, coeff_regSeries,
    coeff_X, ite_eq_left rfl, coeff_one, ite_eq_right (by omega), add_zero] at h1
  rw [add_mul, one_mul, map_add, coeff_deESeries, mul_comm ((X : ℤ⟦X⟧) ^ 3), coeff_mul_X_pow',
    ite_eq_right (by omega), add_zero, map_add, map_sub, coeff_succ_X_mul, coeff_regSeries,
    coeff_X, ite_eq_right (by omega), coeff_one, ite_eq_right (by omega), sub_zero, add_zero] at h2
  obtain ⟨hr0, hr1⟩ := regPartitionCount_four_zero_one
  rw [hr0] at h1; rw [hr1] at h2
  norm_num at h1 h2
  exact ⟨Nat.cast_injective (R := ℤ) h0, h1, h2⟩

/-- **Repaired Theorem 5 (`\ref{t5}`, `\eqref{t5e}`)**: for `3 ≤ n`,
$$DE_e(n) = \sum_{i=0}^{\lfloor (n-2)/3 \rfloor} (-1)^i reg_4(n - 1 - 3i) +
  \begin{cases} (-1)^{n/3} & \text{if } 3 \mid n, \\ 0 & \text{otherwise.} \end{cases}$$ -/
theorem theorem_five_repaired {n : ℕ} (hn : 3 ≤ n) :
    (deECount n : ℤ) =
      (∑ i ∈ Finset.range ((n + 1) / 3),
        (-1 : ℤ) ^ i * (regPartitionCount 4 (n - 1 - 3 * i) : ℤ)) +
        if 3 ∣ n then (-1 : ℤ) ^ (n / 3) else 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hrec := deECount_add_deECount_sub_three hn
    have hrec_z : (deECount n : ℤ) =
        (regPartitionCount 4 (n - 1) : ℤ) - (deECount (n - 3) : ℤ) := by
      have := congrArg (Nat.cast : ℕ → ℤ) hrec; push_cast at this; linarith
    obtain ⟨h0, h1, h2⟩ := deECount_zero_one_two
    obtain ⟨hr0, hr1⟩ := regPartitionCount_four_zero_one
    by_cases h6 : n < 6
    · interval_cases n
      · rw [hrec_z, h0]
        simp; ring
      · rw [hrec_z, h1]
        simp
      · rw [hrec_z, h2]
        have : (5 + 1) / 3 = 2 := by omega
        rw [this, Finset.sum_range_succ, Finset.sum_range_one]
        simp [hr1]; ring
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hm3 : 3 ≤ m := by omega
      have ihm := ih m (by omega) hm3
      rw [hrec_z, show m + 3 - 3 = m by omega, ihm]
      have hdiv : (m + 3 + 1) / 3 = (m + 1) / 3 + 1 := by omega
      conv_rhs => rw [hdiv, Finset.sum_range_succ']
      have hdvd_iff : (3 ∣ m + 3) ↔ (3 ∣ m) :=
        ⟨fun ⟨c, hc⟩ ↦ ⟨c - 1, by omega⟩, fun ⟨c, hc⟩ ↦ ⟨c + 1, by omega⟩⟩
      have hquot : (m + 3) / 3 = m / 3 + 1 := by omega
      have hsum_neg :
          (∑ i ∈ Finset.range ((m + 1) / 3),
            (-1 : ℤ) ^ (i + 1) * (regPartitionCount 4 (m + 3 - 1 - 3 * (i + 1)) : ℤ)) =
          -(∑ i ∈ Finset.range ((m + 1) / 3),
            (-1 : ℤ) ^ i * (regPartitionCount 4 (m - 1 - 3 * i) : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ, show m + 3 - 1 - 3 * (i + 1) = m - 1 - 3 * i by omega]
        ring
      rw [hsum_neg]
      simp only [pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero, hdvd_iff, hquot]
      split_ifs with hd
      · rw [pow_succ]; ring
      · ring

/-- **Equation `\eqref{pt6e3}`**:
`(1 + X) * ∑_{n ≥ 0} DE_{e1}(n) X^n = X * ∑_{n ≥ 0} reg_4(n) X^n - X` in `R⟦X⟧`. -/
theorem one_add_X_mul_deE1Series (R : Type*) [CommRing R] :
    (1 + (X : R⟦X⟧)) * deEkSeries R 1 = (X : R⟦X⟧) * regSeries R 4 - (X : R⟦X⟧) := by
  have hshift : deEkSeries R 1 = (X : R⟦X⟧) * deGeSeries R 1 := by
    ext n
    rcases n with _ | n
    · rw [coeff_deEkSeries, deEkCount_zero_right, Nat.cast_zero,
        coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
    · rw [coeff_deEkSeries, deEkCount_one_succ_eq_deGeCount_one, coeff_succ_X_mul, coeff_deGeSeries]
  calc (1 + (X : R⟦X⟧)) * deEkSeries R 1
      = (X : R⟦X⟧) * ((1 + (X : R⟦X⟧)) * deGeSeries R 1) := by rw [hshift]; ring
    _ = (X : R⟦X⟧) * (regSeries R 4 - 1) := by rw [one_add_X_mul_de1Series R]
    _ = (X : R⟦X⟧) * regSeries R 4 - (X : R⟦X⟧) := by ring

/-- **Equation `\eqref{pt6e4}`**: for `1 ≤ n`, `DE_{e1}(n + 1) + DE_{e1}(n) = reg_4(n)`. -/
theorem deE1Count_succ_add_deE1Count {n : ℕ} (hn : 1 ≤ n) :
    deEkCount 1 (n + 1) + deEkCount 1 n = regPartitionCount 4 n := by
  have h := congrArg (coeff (n + 1)) (one_add_X_mul_deE1Series ℤ)
  rw [add_mul, one_mul, map_add, coeff_deEkSeries, coeff_succ_X_mul, coeff_deEkSeries,
    map_sub, coeff_succ_X_mul, coeff_regSeries, coeff_X, ite_eq_right (by omega), sub_zero] at h
  exact Nat.cast_injective (R := ℤ) (by simpa using h)

/-- **Theorem 6 (`\ref{t6}`, `\eqref{t6e}`)**: for `2 ≤ n`,
$$DE_{e1}(n) = \sum_{i=0}^{n-2} (-1)^i reg_4(n - 1 - i).$$ -/
theorem theorem_six {n : ℕ} (hn : 2 ≤ n) :
    (deEkCount 1 n : ℤ) =
      ∑ i ∈ Finset.range (n - 1), (-1 : ℤ) ^ i * (regPartitionCount 4 (n - 1 - i) : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  induction k with
  | zero =>
    have h2 : deEkCount 1 2 = regPartitionCount 4 1 := by
      have h1 := deE1Count_succ_add_deE1Count (n := 1) le_rfl
      have h0 : deEkCount 1 1 = 0 := by
        rw [deEkCount_one_succ_eq_deGeCount_one 0, deGeCount_zero_right]
      simp only [Nat.reduceAdd] at h1
      omega
    simp [h2]
  | succ k ih =>
    have hrec := deE1Count_succ_add_deE1Count (n := k + 2) (by omega)
    have hrec_z : (deEkCount 1 (k + 2 + 1) : ℤ) =
        (regPartitionCount 4 (k + 2) : ℤ) - (deEkCount 1 (k + 2) : ℤ) := by
      have := congrArg (Nat.cast : ℕ → ℤ) hrec; push_cast at this; linarith
    rw [hrec_z, ih (by omega), show k + 2 + 1 - 1 = (k + 2 - 1) + 1 by omega,
      Finset.sum_range_succ', show k + 2 - 1 + 1 = k + 2 by omega]
    have hsum_neg :
        (∑ i ∈ Finset.range (k + 2 - 1),
          (-1 : ℤ) ^ (i + 1) * (regPartitionCount 4 (k + 2 - (i + 1)) : ℤ)) =
        -(∑ i ∈ Finset.range (k + 2 - 1),
          (-1 : ℤ) ^ i * (regPartitionCount 4 (k + 2 - 1 - i) : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ, show k + 2 - (i + 1) = k + 2 - 1 - i by omega]
      ring
    rw [hsum_neg]
    simp only [pow_zero, one_mul, Nat.sub_zero]
    ring

private lemma de2Count_eq_alternating_regGtOne {n : ℕ} (hn : 1 ≤ n) :
    (deGeCount 2 n : ℤ) =
      ∑ i ∈ Finset.range ((n - 1) / 3 + 1),
        (-1 : ℤ) ^ i * (regGtOneCount 4 (n - 3 * i) : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hcor := andrews_bachraoui_cor2 hn
    have hcor_z : (deGeCount 2 n : ℤ) =
        (regGtOneCount 4 n : ℤ) - (deGeCount 2 (n - 3) : ℤ) := by
      have := congrArg (Nat.cast : ℕ → ℤ) hcor; push_cast at this; linarith
    by_cases h4 : n < 4
    · have hsub0 : n - 3 = 0 := by omega
      have hdiv0 : (n - 1) / 3 + 1 = 1 := by omega
      rw [hcor_z, hsub0, deGeCount_zero_right, hdiv0, Finset.sum_range_one]
      simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hm1 : 1 ≤ m := by omega
      rw [hcor_z, show m + 3 - 3 = m by omega, ih m (by omega) hm1]
      conv_rhs =>
        rw [show (m + 3 - 1) / 3 + 1 = ((m - 1) / 3 + 1) + 1 by omega, Finset.sum_range_succ']
      have hsum_neg :
          (∑ i ∈ Finset.range ((m - 1) / 3 + 1),
            (-1 : ℤ) ^ (i + 1) * (regGtOneCount 4 (m + 3 - 3 * (i + 1)) : ℤ)) =
          -(∑ i ∈ Finset.range ((m - 1) / 3 + 1),
            (-1 : ℤ) ^ i * (regGtOneCount 4 (m - 3 * i) : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ, show m + 3 - 3 * (i + 1) = m - 3 * i by omega]
        ring
      rw [hsum_neg]
      simp only [pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero]
      ring

/-- **Repaired Theorem 7 (`\ref{t7}`, `\eqref{t7e}`)**: for `2 ≤ n`,
$$DE_{e\ge 2}(n - 2) + DE_{\ge 3}(n) =
  \sum_{i=0}^{\lfloor (n-1)/3 \rfloor} (-1)^i reg_{4>1}(n - 3i).$$ -/
theorem theorem_seven_repaired {n : ℕ} (hn : 2 ≤ n) :
    (deEGeCount 2 (n - 2) + deGeCount 3 n : ℤ) =
      ∑ i ∈ Finset.range ((n - 1) / 3 + 1),
        (-1 : ℤ) ^ i * (regGtOneCount 4 (n - 3 * i) : ℤ) := by
  have hshift : deEGeCount 2 (n - 2) + deGeCount 3 n = deGeCount 2 n :=
    deEGeCount_two_sub_two_add_deGeCount_three hn
  exact_mod_cast (congrArg Nat.cast hshift).trans (de2Count_eq_alternating_regGtOne (by omega))

end Papers.arxiv_2602_15454
