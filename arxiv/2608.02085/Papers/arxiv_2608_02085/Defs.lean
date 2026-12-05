module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Jinlong Tang, Guoce Xin, Chen
   Zhang, "Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions",
   arXiv:2608.02085, https://arxiv.org/abs/2608.02085. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
public import Papers.arxiv_2608_02085.QuasiPolynomial
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars

import Mathlib.Analysis.Analytic.Constructions

/-!
# Restricted Partitions, Generating Functions, and the Beck–Sam–Woods Conjecture

This module formalizes Sections 1.3 and 1.4 of Feihu Liu, Jinlong Tang, Guoce Xin, and Chen Zhang,
*Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions*
(`PeriodCollapseBeck5.tex`, `arXiv:2608.02085`):

1. **Restricted partition functions and generating series (`restrictedPartition`,
   `restrictedPartitionGenFun`, `restrictedPartitionCoeff`)**: finite-tuple definition of
   $q_{\boldsymbol{a}}(k)$, bridge to `Combinatorics.weightedPartitionCount`, Cauchy product
   recurrence, generating function $R_{\boldsymbol{a}}(x) = \prod_i (1 - x^{a_i})^{-1}$,
   unit-disk power series convergence (`HasSum`, `HasFPowerSeriesOnBall`), analyticity away from
   roots of unity, and quasi-polynomial coefficient functions $c_j(k)$.
2. **Divisor multiplicities, predicted periods, and `BeckSamWoodsConjecture`**: list LCM
   `listLcm`, list GCD `listGcd`, divisor multiplicity `divMultiplicity` ($b_m$), predicted period
   `bswPredictedPeriod` ($p_j = \mathrm{lcm}\{m > 0 : b_m > j\}$), and the statement of
   `BeckSamWoodsConjecture`.

## Main declarations

* `Papers.arxiv_2608_02085.restrictedPartition`, `restrictedPartition_eq_natCard_subtype`,
  `restrictedPartition_nil`, `restrictedPartition_single`, `restrictedPartition_cons`,
  `restrictedPartition_eq_weightedPartitionCount`: restricted partition counts and
  weighted-partition bridge.
* `Papers.arxiv_2608_02085.restrictedPartitionGenFun`, `hasSum_restrictedPartition_mul_pow`,
  `summable_norm_restrictedPartition_mul_pow`, `hasFPowerSeriesOnBall_restrictedPartitionGenFun`,
  `analyticAt_restrictedPartitionGenFun`, `analyticAt_restrictedPartitionGenFun_of_norm_lt_one`,
  `restrictedPartitionCoeff`, `isPeriodicZ_restrictedPartitionCoeff`: generating function, power
  series, analyticity, and periodic coefficients.
* `Papers.arxiv_2608_02085.listLcm`, `listGcd`, `divMultiplicity`, `le_foldr_max`,
  `bswPredictedPeriod`, `bswPredictedPeriod_zero_eq_listLcm`, `BeckSamWoodsConjecture`:
  list LCM/GCD, multiplicities, predicted periods, and the Beck–Sam–Woods conjecture.

## Source correspondence

Corresponds to `PeriodCollapseBeck5.tex` (Sections 1.3–1.4):
* Section 1.3 (lines 171–186, ,
  ): `restrictedPartition`, `restrictedPartitionGenFun`,
  `hasSum_restrictedPartition_mul_pow`, `hasFPowerSeriesOnBall_restrictedPartitionGenFun`,
  `analyticAt_restrictedPartitionGenFun`, `restrictedPartitionCoeff`.
* Section 1.4 (lines 191–205, , ):
  `listLcm`, `listGcd`, `divMultiplicity`, `bswPredictedPeriod`, `BeckSamWoodsConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_02085

open scoped Finset Topology ENNReal NNReal
open Combinatorics Complex

/-! ### Section 1.3: Restricted partition function and generating series -/

/-- The **restricted partition function** `q_a(k)`, counting tuples `u : Fin a.length → ℕ` with
entries bounded by `k` satisfying `∑ i, a[i] * u i = k`. When all entries of `a` are positive,
this equals the cardinality of all solutions `u : Fin a.length → ℕ`. -/
def restrictedPartition (a : List ℕ) (k : ℕ) : ℕ :=
  #((Fintype.piFinset fun _ : Fin a.length ↦ Finset.range (k + 1)).filter
    fun u ↦ ∑ i : Fin a.length, a[i] * u i = k)

/-- Definitional formula for `restrictedPartition`. -/
theorem restrictedPartition_def (a : List ℕ) (k : ℕ) :
    restrictedPartition a k =
      #((Fintype.piFinset fun _ : Fin a.length ↦ Finset.range (k + 1)).filter
        fun u ↦ ∑ i : Fin a.length, a[i] * u i = k) :=
  rfl

private lemma le_of_sum_mul_eq {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) {u : Fin a.length → ℕ} {k : ℕ}
    (hu : ∑ i : Fin a.length, a[i] * u i = k) (i : Fin a.length) :
    u i < k + 1 := by
  have hai : 1 ≤ a[i] := ha a[i] (List.getElem_mem i.isLt)
  have hle : u i ≤ a[i] * u i := Nat.le_mul_of_pos_left (u i) hai
  have hsum : a[i] * u i ≤ ∑ j : Fin a.length, a[j] * u j :=
    Finset.single_le_sum (f := fun j : Fin a.length ↦ a[j] * u j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- When all entries of `a` are strictly positive, `restrictedPartition a k` equals
`Nat.card {u : Fin a.length → ℕ // ∑ i : Fin a.length, a[i] * u i = k}`. -/
theorem restrictedPartition_eq_natCard_subtype {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) (k : ℕ) :
    restrictedPartition a k =
      Nat.card {u : Fin a.length → ℕ // ∑ i : Fin a.length, a[i] * u i = k} := by
  let S := (Fintype.piFinset fun _ : Fin a.length ↦ Finset.range (k + 1)).filter
    fun u ↦ ∑ i : Fin a.length, a[i] * u i = k
  have heq : S.card = Nat.card {u : Fin a.length → ℕ // u ∈ S} := by
    rw [← Fintype.card_coe S, Nat.card_eq_fintype_card]
  rw [restrictedPartition_def, heq]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun u ↦ ?_)
  simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun i ↦ le_of_sum_mul_eq ha h i, h⟩⟩

/-- For the empty list `[]`, `restrictedPartition [] k` is `1` at `k = 0` and `0` for `k > 0`. -/
@[simp, grind =]
theorem restrictedPartition_nil (k : ℕ) :
    restrictedPartition [] k = if k = 0 then 1 else 0 := by
  rw [restrictedPartition_def]
  have hpi : (Fintype.piFinset fun _ : Fin ([] : List ℕ).length ↦ Finset.range (k + 1)) =
      {Fin.elim0} := by
    ext u
    simp only [Fintype.mem_piFinset, Finset.mem_singleton, funext_iff]
    exact ⟨fun _ i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
  rw [hpi, Finset.filter_singleton]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, eq_comm]

/-- For a singleton list `[m]`, `restrictedPartition [m] k` is `1` if `m ∣ k` and `0` otherwise. -/
theorem restrictedPartition_single (m k : ℕ) :
    restrictedPartition [m] k = if m ∣ k then 1 else 0 := by
  rw [restrictedPartition_def]
  by_cases hm : m = 0
  · subst hm
    by_cases hk : k = 0
    · subst hk
      have hfilt :
          ((Fintype.piFinset fun _ : Fin ([0] : List ℕ).length ↦ Finset.range 1).filter
            fun u ↦ ∑ i : Fin ([0] : List ℕ).length, ([0] : List ℕ)[i] * u i = 0) =
              {fun _ ↦ 0} := by
        ext u
        simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_range,
          Finset.mem_singleton, funext_iff]
        constructor
        · intro ⟨hu, _⟩ i
          fin_cases i
          exact Nat.lt_one_iff.mp (hu 0)
        · intro hu
          refine ⟨fun i ↦ ?_, ?_⟩
          · rw [hu i]; exact zero_lt_one
          · simp
      rw [hfilt, Finset.card_singleton, ite_eq_left (dvd_zero 0)]
    · have hemp :
          ((Fintype.piFinset fun _ : Fin ([0] : List ℕ).length ↦ Finset.range (k + 1)).filter
            fun u ↦ ∑ i : Fin ([0] : List ℕ).length, ([0] : List ℕ)[i] * u i = k) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.notMem_empty, iff_false,
          not_and]
        intro _
        simpa using Ne.symm hk
      rw [hemp, Finset.card_empty, ite_eq_right (zero_dvd_iff.not.mpr hk)]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    by_cases hdvd : m ∣ k
    · obtain ⟨q, hq⟩ := hdvd
      have hq_lt : q < k + 1 := by
        have hle : q ≤ m * q := Nat.le_mul_of_pos_left q hm_pos
        omega
      have hfilt :
          ((Fintype.piFinset fun _ : Fin ([m] : List ℕ).length ↦ Finset.range (k + 1)).filter
            fun u ↦ ∑ i : Fin ([m] : List ℕ).length, ([m] : List ℕ)[i] * u i = k) =
              {fun _ ↦ q} := by
        ext u
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Finset.mem_singleton, funext_iff]
        constructor
        · intro ⟨_, hsum⟩ i
          fin_cases i
          have heq : m * u 0 = m * q := by simpa [hq] using hsum
          exact Nat.mul_left_cancel hm_pos heq
        · intro hu
          refine ⟨fun i ↦ ?_, ?_⟩
          · rw [hu i]; exact hq_lt
          · have h0 : u 0 = q := hu 0
            simpa [h0] using hq.symm
      rw [hfilt, Finset.card_singleton, ite_eq_left ⟨q, hq⟩]
    · have hemp :
          ((Fintype.piFinset fun _ : Fin ([m] : List ℕ).length ↦ Finset.range (k + 1)).filter
            fun u ↦ ∑ i : Fin ([m] : List ℕ).length, ([m] : List ℕ)[i] * u i = k) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.notMem_empty, iff_false,
          not_and]
        intro _ hsum
        exact hdvd ⟨u 0, by simpa using hsum.symm⟩
      rw [hemp, Finset.card_empty, ite_eq_right hdvd]

/-- Cauchy convolution formula for prepending a positive part `m` to a list `a` of positive parts:
`restrictedPartition (m :: a) k` equals the antidiagonal sum of `restrictedPartition [m]` and
`restrictedPartition a`. -/
theorem restrictedPartition_cons {m : ℕ} (hm : 0 < m) {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    (k : ℕ) :
    restrictedPartition (m :: a) k =
      ∑ ij ∈ Finset.antidiagonal k,
        restrictedPartition [m] ij.1 * restrictedPartition a ij.2 := by
  let S (b : List ℕ) (n : ℕ) : Finset (Fin b.length → ℕ) :=
    (Fintype.piFinset fun _ : Fin b.length ↦ Finset.range (n + 1)).filter
      fun u ↦ ∑ i : Fin b.length, b[i] * u i = n
  let T : Finset (Σ ij : ℕ × ℕ, (Fin ([m].length) → ℕ) × (Fin a.length → ℕ)) :=
    (Finset.antidiagonal k).sigma fun ij ↦ S [m] ij.1 ×ˢ S a ij.2
  have hT_card : T.card = ∑ ij ∈ Finset.antidiagonal k,
      restrictedPartition [m] ij.1 * restrictedPartition a ij.2 := by
    simp only [T, Finset.card_sigma, Finset.card_product, restrictedPartition_def, S]
  rw [← hT_card, restrictedPartition_def]
  change (S (m :: a) k).card = T.card
  refine Finset.card_bij
    (fun u _ ↦
      ⟨(m * u 0, ∑ j : Fin a.length, a[j] * u j.succ), (fun _ ↦ u 0, fun j ↦ u j.succ)⟩)
    ?_ ?_ ?_
  · intro u hu
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hu
    have hsum : m * u 0 + ∑ j : Fin a.length, a[j] * u j.succ = k :=
      (Fin.sum_univ_succ (n := a.length)
        (fun i : Fin (m :: a).length ↦ (m :: a)[i] * u i)).symm.trans hu.2
    simp only [T, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product, S,
      Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨hsum, ⟨fun _ ↦ ?_, ?_⟩, ⟨fun j ↦ ?_, trivial⟩⟩
    · exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left (u 0) hm)
    · simp
    · exact le_of_sum_mul_eq ha (rfl : (∑ j : Fin a.length, a[j] * u j.succ) = _) j
  · intro u₁ _ u₂ _ heq
    have hfst : (fun _ : Fin [m].length ↦ u₁ 0) = (fun _ ↦ u₂ 0) :=
      congrArg (fun p ↦ p.2.1) heq
    have hsnd : (fun j : Fin a.length ↦ u₁ j.succ) = (fun j ↦ u₂ j.succ) :=
      congrArg (fun p ↦ p.2.2) heq
    funext i
    refine Fin.cases ?_ (fun j ↦ congrFun hsnd j) i
    exact congrFun hfst 0
  · rintro ⟨⟨k₁, k₂⟩, ⟨u₁, u₂⟩⟩ hmem
    simp only [T, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product, S,
      Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hmem
    rcases hmem with ⟨hk, ⟨_, hu₁⟩, ⟨_, hu₂⟩⟩
    have hu₁' : m * u₁ 0 = k₁ := by simpa using hu₁
    let u : Fin (m :: a).length → ℕ := Fin.cons (u₁ 0) u₂
    refine ⟨u, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      have hsum : ∑ i : Fin (m :: a).length, (m :: a)[i] * u i = k := by
        refine (Fin.sum_univ_succ (n := a.length)
          (fun i : Fin (m :: a).length ↦ (m :: a)[i] * u i)).trans ?_
        change m * u 0 + ∑ i : Fin a.length, a[i] * u i.succ = k
        simp only [u, Fin.cons_zero, Fin.cons_succ]
        rw [hu₁', hu₂, hk]
      refine ⟨fun i ↦ ?_, hsum⟩
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [u, Fin.cons_zero]
        have hle : u₁ 0 ≤ k₁ := by rw [← hu₁']; exact Nat.le_mul_of_pos_left _ hm
        omega
      · simp only [u, Fin.cons_succ]
        have ha' : ∀ x ∈ m :: a, 0 < x := fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hxa
          · exact hm
          · exact ha x hxa
        simpa [u] using le_of_sum_mul_eq ha' hsum j.succ
    · refine Sigma.ext (Prod.ext (by simpa [u] using hu₁') (by simpa [u] using hu₂)) ?_
      apply heq_of_eq
      refine Prod.ext (funext fun i ↦ by fin_cases i; simp [u]) (funext fun j ↦ by simp [u])

/-- Bridge between `restrictedPartition` and `Combinatorics.weightedPartitionCount`:
for any list `a` of positive integers, `restrictedPartition a k` equals
`weightedPartitionCount (fun m ↦ a.count m) k`. -/
theorem restrictedPartition_eq_weightedPartitionCount {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    (k : ℕ) :
    restrictedPartition a k = weightedPartitionCount (fun m ↦ a.count m) k := by
  induction a generalizing k with
  | nil =>
    rw [restrictedPartition_nil]
    simp
  | cons m rest ih =>
    have hm : 0 < m := ha m (by simp)
    have hrest : ∀ x ∈ rest, 0 < x := fun x hx ↦ ha x (by simp [hx])
    rw [restrictedPartition_cons hm hrest k]
    have hsingle : ∀ n : ℕ, restrictedPartition [m] n =
        weightedPartitionCount (fun t ↦ if t = m then 1 else 0) n := fun n ↦ by
      rw [restrictedPartition_single, weightedPartitionCount_single_eq_ite_dvd hm n]
    have hadd : (fun t : ℕ ↦ (m :: rest).count t) =
        fun t : ℕ ↦ (if t = m then 1 else 0) + rest.count t := by
      funext t
      rw [List.count_cons]
      by_cases ht : m = t
      · subst ht; simp [Nat.add_comm]
      · simp [ht, Ne.symm ht]
    rw [hadd, weightedPartitionCount_add]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [hsingle ij.1, ih hrest ij.2]

/-- The ordinary generating function of `restrictedPartition a`:
$R_{\boldsymbol{a}}(x) = \prod_{i} (1 - x^{a_i})^{-1}$. -/
noncomputable def restrictedPartitionGenFun (a : List ℕ) (x : ℂ) : ℂ :=
  ∏ i : Fin a.length, (1 - x ^ a[i])⁻¹

/-- Definitional formula for `restrictedPartitionGenFun`. -/
theorem restrictedPartitionGenFun_def (a : List ℕ) (x : ℂ) :
    restrictedPartitionGenFun a x = ∏ i : Fin a.length, (1 - x ^ a[i])⁻¹ :=
  rfl

/-- Generating function of the empty list `[]` is `1`. -/
@[simp, grind =]
theorem restrictedPartitionGenFun_nil (x : ℂ) : restrictedPartitionGenFun [] x = 1 := by
  simp [restrictedPartitionGenFun]

/-- Cons formula for `restrictedPartitionGenFun`. -/
@[simp, grind =]
theorem restrictedPartitionGenFun_cons (m : ℕ) (a : List ℕ) (x : ℂ) :
    restrictedPartitionGenFun (m :: a) x = (1 - x ^ m)⁻¹ * restrictedPartitionGenFun a x := by
  rw [restrictedPartitionGenFun_def, restrictedPartitionGenFun_def]
  exact Fin.prod_univ_succ (n := a.length) fun i : Fin (m :: a).length ↦ (1 - x ^ (m :: a)[i])⁻¹

/-- Multiplicativity of `restrictedPartitionGenFun` under list concatenation. -/
theorem restrictedPartitionGenFun_append (a b : List ℕ) (x : ℂ) :
    restrictedPartitionGenFun (a ++ b) x =
      restrictedPartitionGenFun a x * restrictedPartitionGenFun b x := by
  induction a with
  | nil => simp
  | cons m rest ih => simp [ih, mul_assoc]

/-- Power formula for `restrictedPartitionGenFun` on `List.replicate n m`. -/
theorem restrictedPartitionGenFun_replicate (n m : ℕ) (x : ℂ) :
    restrictedPartitionGenFun (List.replicate n m) x = (1 - x ^ m)⁻¹ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, pow_succ']

/-- Absolute summability of `∑ k, ‖(restrictedPartition a k : ℂ) * z ^ k‖` on `‖z‖ < 1` for any
list `a` of positive integers. -/
theorem summable_norm_restrictedPartition_mul_pow {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ ↦ ‖(restrictedPartition a k : ℂ) * z ^ k‖) := by
  have hα : HasPolyWeightGrowth (fun m ↦ a.count m) :=
    (hasPolyWeightGrowth_const a.length).mono fun m _ ↦ by
      simpa using List.count_le_length
  have hsum := summable_norm_complex_weightedPartitionCount_mul_pow hα hz
  exact hsum.congr fun k ↦ by rw [restrictedPartition_eq_weightedPartitionCount ha k]

/-- On the open unit disk `‖z‖ < 1`, the generating series of `restrictedPartition a` sums to
`restrictedPartitionGenFun a z` whenever all entries of `a` are positive. -/
theorem hasSum_restrictedPartition_mul_pow {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ (restrictedPartition a k : ℂ) * z ^ k)
      (restrictedPartitionGenFun a z) := by
  induction a with
  | nil =>
    rw [restrictedPartitionGenFun_nil]
    refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun k ↦ ?_
    by_cases hk : k = 0 <;> simp [hk]
  | cons m rest ih =>
    have hm : 0 < m := ha m (by simp)
    have hrest : ∀ x ∈ rest, 0 < x := fun x hx ↦ ha x (by simp [hx])
    have hlt : ‖z ^ m‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz hm.ne'
    have hgeom : HasSum (fun j : ℕ ↦ (z ^ m) ^ j) (1 - z ^ m)⁻¹ := by
      simpa only [Ring.inverse_eq_inv'] using hasSum_geometric_of_norm_lt_one hlt
    have hinj : Function.Injective (fun j : ℕ ↦ m * j) := mul_right_injective₀ hm.ne'
    have hsup : ∀ k : ℕ, k ∉ Set.range (fun j : ℕ ↦ m * j) →
        (restrictedPartition [m] k : ℂ) * z ^ k = 0 := fun k hk ↦ by
      have hndvd : ¬ m ∣ k := fun ⟨j, hj⟩ ↦ hk ⟨j, hj.symm⟩
      rw [restrictedPartition_single, ite_eq_right hndvd, Nat.cast_zero, zero_mul]
    have hsingle : HasSum (fun k : ℕ ↦ (restrictedPartition [m] k : ℂ) * z ^ k) (1 - z ^ m)⁻¹ := by
      rw [← hinj.hasSum_iff hsup]
      refine hgeom.congr_fun fun j ↦ ?_
      rw [Function.comp_apply, restrictedPartition_single, ite_eq_left (dvd_mul_right m j),
        Nat.cast_one, one_mul, pow_mul]
    have h1norm : Summable (fun k : ℕ ↦ ‖(restrictedPartition [m] k : ℂ) * z ^ k‖) :=
      summable_norm_restrictedPartition_mul_pow (fun x hx ↦ by
        simp only [List.mem_singleton] at hx; subst hx; exact hm) hz
    have h2norm : Summable (fun k : ℕ ↦ ‖(restrictedPartition rest k : ℂ) * z ^ k‖) :=
      summable_norm_restrictedPartition_mul_pow hrest hz
    have hih := ih hrest
    have hprod_sum : HasSum (fun k : ℕ ↦ ∑ ij ∈ Finset.antidiagonal k,
        ((restrictedPartition [m] ij.1 : ℂ) * z ^ ij.1) *
          ((restrictedPartition rest ij.2 : ℂ) * z ^ ij.2))
        ((1 - z ^ m)⁻¹ * restrictedPartitionGenFun rest z) := by
      have hs := summable_sum_mul_antidiagonal_of_summable_mul
        (summable_mul_of_summable_norm h1norm h2norm)
      have heq : (1 - z ^ m)⁻¹ * restrictedPartitionGenFun rest z =
          ∑' k : ℕ, ∑ ij ∈ Finset.antidiagonal k,
            ((restrictedPartition [m] ij.1 : ℂ) * z ^ ij.1) *
              ((restrictedPartition rest ij.2 : ℂ) * z ^ ij.2) := by
        rw [← hsingle.tsum_eq, ← hih.tsum_eq]
        exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1norm h2norm
      rw [heq]
      exact hs.hasSum
    rw [restrictedPartitionGenFun_cons]
    refine hprod_sum.congr_fun fun k ↦ ?_
    rw [restrictedPartition_cons hm hrest k, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [Nat.cast_mul, ← Finset.mem_antidiagonal.mp hij, pow_add, mul_mul_mul_comm]

/-- On the unit disk around `0`, `restrictedPartitionGenFun a` has the formal power series with
coefficients `(restrictedPartition a k : ℂ)` whenever all entries of `a` are positive. -/
theorem hasFPowerSeriesOnBall_restrictedPartitionGenFun {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) :
    HasFPowerSeriesOnBall (restrictedPartitionGenFun a)
      (FormalMultilinearSeries.ofScalars ℂ fun k ↦ (restrictedPartition a k : ℂ)) 0 1 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun k ↦ (restrictedPartition a k : ℂ)
  have hr_le : (1 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_real : (r : ℝ) < 1 := ENNReal.coe_lt_one_iff.mp hr
    have hr_lt : ‖((r : ℝ) : ℂ)‖ < 1 := by
      rwa [Complex.norm_of_nonneg r.coe_nonneg]
    refine p.le_radius_of_summable_norm (r := r) ?_
    refine (summable_norm_restrictedPartition_mul_pow ha hr_lt).congr fun k ↦ ?_
    have hnorm : ‖(r : ℂ)‖ = (r : ℝ) := by
      rw [show (r : ℂ) = ((r : ℝ) : ℂ) from rfl, Complex.norm_of_nonneg r.coe_nonneg]
    simp only [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, hnorm]
  refine ⟨hr_le, zero_lt_one, fun {z} hz ↦ ?_⟩
  have hz_lt : ‖z‖ < 1 := by
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one] at hz
  simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
    hasSum_restrictedPartition_mul_pow ha hz_lt

/-- `restrictedPartitionGenFun a` is analytic at every point `z : ℂ` where `z ^ x ≠ 1` for all
`x ∈ a`. -/
theorem analyticAt_restrictedPartitionGenFun (a : List ℕ) {z : ℂ}
    (hz : ∀ x ∈ a, z ^ x ≠ 1) :
    AnalyticAt ℂ (restrictedPartitionGenFun a) z := by
  have hfn : restrictedPartitionGenFun a = fun w : ℂ ↦ ∏ i : Fin a.length, (1 - w ^ a[i])⁻¹ :=
    funext (restrictedPartitionGenFun_def a)
  rw [hfn]
  refine Finset.analyticAt_fun_prod (𝕜 := ℂ) (E := ℂ) (A := ℂ)
    (Finset.univ : Finset (Fin a.length)) fun i _ ↦ ?_
  have hpow : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w ^ a[i]) z :=
    analyticAt_const.sub (analyticAt_id.pow a[i])
  have hne : (1 - z ^ a[i]) ≠ 0 :=
    sub_ne_zero.mpr (hz a[i] (List.getElem_mem i.isLt)).symm
  exact hpow.inv hne

/-- `restrictedPartitionGenFun a` is analytic on the open unit disk `‖z‖ < 1` whenever all entries
of `a` are positive. -/
theorem analyticAt_restrictedPartitionGenFun_of_norm_lt_one {a : List ℕ}
    (ha : ∀ x ∈ a, 0 < x) {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (restrictedPartitionGenFun a) z :=
  analyticAt_restrictedPartitionGenFun a fun x hx hpow ↦ by
    have hlt : ‖z ^ x‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz (ha x hx).ne'
    have h1 : ‖z ^ x‖ = 1 := by rw [hpow, norm_one]
    linarith

/-- The `j`-th periodic coefficient function `c_j : ℤ → ℂ` in the quasi-polynomial expansion of
the restricted partition function `restrictedPartition a` (of degree at most `a.length - 1`). -/
noncomputable def restrictedPartitionCoeff (a : List ℕ) (j : ℕ) : ℤ → ℂ :=
  quasiPolyCoeff (a.length - 1) (fun k ↦ (restrictedPartition a k : ℂ)) j

/-- Definitional formula for `restrictedPartitionCoeff`. -/
theorem restrictedPartitionCoeff_def (a : List ℕ) (j : ℕ) :
    restrictedPartitionCoeff a j =
      quasiPolyCoeff (a.length - 1) (fun k ↦ (restrictedPartition a k : ℂ)) j :=
  rfl

/-- Every coefficient function `restrictedPartitionCoeff a j` is periodic on `ℤ`. -/
theorem isPeriodicZ_restrictedPartitionCoeff (a : List ℕ) (j : ℕ) :
    IsPeriodicZ (restrictedPartitionCoeff a j) :=
  isPeriodicZ_quasiPolyCoeff (a.length - 1) (fun k ↦ (restrictedPartition a k : ℂ)) j

/-! ### Section 1.4: Divisor multiplicities, predicted periods, and the Beck–Sam–Woods conjecture -/

/-- Least common multiple of all entries of a list `a : List ℕ`, defaulting to `1` on `[]`. -/
def listLcm (a : List ℕ) : ℕ :=
  a.foldr Nat.lcm 1

/-- Definitional formula for `listLcm`. -/
theorem listLcm_def (a : List ℕ) : listLcm a = a.foldr Nat.lcm 1 :=
  rfl

/-- `listLcm` of the empty list `[]` is `1`. -/
@[simp, grind =]
theorem listLcm_nil : listLcm [] = 1 :=
  rfl

/-- `listLcm` of `m :: a` is `Nat.lcm m (listLcm a)`. -/
@[simp, grind =]
theorem listLcm_cons (m : ℕ) (a : List ℕ) : listLcm (m :: a) = Nat.lcm m (listLcm a) :=
  rfl

/-- If every entry of `a` is strictly positive, then `0 < listLcm a`. -/
theorem listLcm_pos {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) : 0 < listLcm a := by
  induction a with
  | nil => simp
  | cons m rest ih =>
    rw [listLcm_cons]
    exact Nat.lcm_pos (ha m (by simp)) (ih fun x hx ↦ ha x (by simp [hx]))

/-- Every entry `x ∈ a` divides `listLcm a`. -/
theorem dvd_listLcm_of_mem {a : List ℕ} {x : ℕ} (hx : x ∈ a) : x ∣ listLcm a := by
  induction a with
  | nil => simp at hx
  | cons m rest ih =>
    rw [listLcm_cons]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Nat.dvd_lcm_left x (listLcm rest)
    · exact (ih hrest).trans (Nat.dvd_lcm_right m (listLcm rest))

/-- `listLcm a` divides `N` whenever every entry of `a` divides `N`. -/
theorem listLcm_dvd {a : List ℕ} {N : ℕ} (h : ∀ x ∈ a, x ∣ N) : listLcm a ∣ N := by
  induction a with
  | nil => simp
  | cons m rest ih =>
    rw [listLcm_cons]
    exact Nat.lcm_dvd (h m (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

/-- `listLcm` distributes over list concatenation via `Nat.lcm`. -/
theorem listLcm_append (a b : List ℕ) :
    listLcm (a ++ b) = Nat.lcm (listLcm a) (listLcm b) := by
  induction a with
  | nil => simp
  | cons m rest ih => simp [ih, Nat.lcm_assoc]

/-- `listLcm (List.replicate n m)` equals `1` if `n = 0` and `m` otherwise. -/
theorem listLcm_replicate (n m : ℕ) :
    listLcm (List.replicate n m) = if n = 0 then 1 else m := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ k =>
      have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [List.replicate_succ, listLcm_cons] at ih ⊢
      rw [ih, ite_eq_right hk, Nat.lcm_self, ite_eq_right (Nat.succ_ne_zero _)]

/-- Greatest common divisor of all entries of a list `a : List ℕ`, defaulting to `0` on `[]`. -/
def listGcd (a : List ℕ) : ℕ :=
  a.foldr Nat.gcd 0

/-- Definitional formula for `listGcd`. -/
theorem listGcd_def (a : List ℕ) : listGcd a = a.foldr Nat.gcd 0 :=
  rfl

/-- `listGcd` of the empty list `[]` is `0`. -/
@[simp, grind =]
theorem listGcd_nil : listGcd [] = 0 :=
  rfl

/-- `listGcd` of `m :: a` is `Nat.gcd m (listGcd a)`. -/
@[simp, grind =]
theorem listGcd_cons (m : ℕ) (a : List ℕ) : listGcd (m :: a) = Nat.gcd m (listGcd a) :=
  rfl

/-- `listGcd a` divides every entry `x ∈ a`. -/
theorem listGcd_dvd_of_mem {a : List ℕ} {x : ℕ} (hx : x ∈ a) : listGcd a ∣ x := by
  induction a with
  | nil => simp at hx
  | cons m rest ih =>
    rw [listGcd_cons]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Nat.gcd_dvd_left x (listGcd rest)
    · exact (Nat.gcd_dvd_right m (listGcd rest)).trans (ih hrest)

/-- `d` divides `listGcd a` whenever `d` divides every entry of `a`. -/
theorem dvd_listGcd {a : List ℕ} {d : ℕ} (h : ∀ x ∈ a, d ∣ x) : d ∣ listGcd a := by
  induction a with
  | nil => simp
  | cons m rest ih =>
    rw [listGcd_cons]
    exact Nat.dvd_gcd (h m (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

/-- The divisor multiplicity `b_m = #{i | m ∣ a[i]}` of `m : ℕ` in a list `a : List ℕ`. -/
def divMultiplicity (a : List ℕ) (m : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin a.length)).filter fun i ↦ m ∣ a[i]).card

/-- Definitional formula for `divMultiplicity`. -/
theorem divMultiplicity_def (a : List ℕ) (m : ℕ) :
    divMultiplicity a m = ((Finset.univ : Finset (Fin a.length)).filter fun i ↦ m ∣ a[i]).card :=
  rfl

/-- Divisor multiplicity in `[]` is `0`. -/
@[simp, grind =]
theorem divMultiplicity_nil (m : ℕ) : divMultiplicity [] m = 0 := by
  simp [divMultiplicity]

/-- Cons formula for `divMultiplicity`. -/
@[simp, grind =]
theorem divMultiplicity_cons (x : ℕ) (a : List ℕ) (m : ℕ) :
    divMultiplicity (x :: a) m = (if m ∣ x then 1 else 0) + divMultiplicity a m := by
  rw [divMultiplicity_def, divMultiplicity_def]
  have hsum :
      ((Finset.univ : Finset (Fin (x :: a).length)).filter fun i ↦ m ∣ (x :: a)[i]).card =
        ∑ i : Fin (x :: a).length, if m ∣ (x :: a)[i] then 1 else 0 := by
    rw [Finset.card_filter]
  have hsum' :
      ((Finset.univ : Finset (Fin a.length)).filter fun i ↦ m ∣ a[i]).card =
        ∑ i : Fin a.length, if m ∣ a[i] then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hsum, hsum']
  exact Fin.sum_univ_succ (n := a.length)
    fun i : Fin (x :: a).length ↦ if m ∣ (x :: a)[i] then 1 else 0

/-- Divisor multiplicity of `1` in `a` equals `a.length`. -/
@[simp, grind =]
theorem divMultiplicity_one (a : List ℕ) : divMultiplicity a 1 = a.length := by
  simp [divMultiplicity]

/-- `divMultiplicity a m` never exceeds `a.length`. -/
theorem divMultiplicity_le_length (a : List ℕ) (m : ℕ) : divMultiplicity a m ≤ a.length := by
  rw [divMultiplicity_def]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin a.length)

/-- If all entries of `a` are positive and strictly less than `m`,
then `divMultiplicity a m = 0`. -/
theorem divMultiplicity_eq_zero_of_lt {a : List ℕ} {m : ℕ} (ha : ∀ x ∈ a, 0 < x)
    (hm : ∀ x ∈ a, x < m) : divMultiplicity a m = 0 := by
  rw [divMultiplicity_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hdvd
  have hmem : a[i] ∈ a := List.getElem_mem i.isLt
  have hle : m ≤ a[i] := Nat.le_of_dvd (ha a[i] hmem) hdvd
  have hlt : a[i] < m := hm a[i] hmem
  omega

/-- If all entries of `a` are positive, then `divMultiplicity a 0 = 0`. -/
theorem divMultiplicity_eq_zero_of_zero {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) :
    divMultiplicity a 0 = 0 := by
  rw [divMultiplicity_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hdvd
  have hpos : 0 < a[i] := ha a[i] (List.getElem_mem i.isLt)
  have hz : a[i] = 0 := zero_dvd_iff.mp hdvd
  omega

/-- Additivity of `divMultiplicity` under list concatenation. -/
theorem divMultiplicity_append (a b : List ℕ) (m : ℕ) :
    divMultiplicity (a ++ b) m = divMultiplicity a m + divMultiplicity b m := by
  induction a with
  | nil => simp
  | cons x rest ih => simp [ih, Nat.add_assoc]

/-- Divisor multiplicity in `List.replicate n x` is `n` if `m ∣ x` and `0` otherwise. -/
theorem divMultiplicity_replicate (n x m : ℕ) :
    divMultiplicity (List.replicate n x) m = if m ∣ x then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, divMultiplicity_cons, ih]
    split_ifs <;> omega

/-- `0 < divMultiplicity a m` if and only if `m` divides some entry `x ∈ a`. -/
theorem divMultiplicity_pos_iff (a : List ℕ) (m : ℕ) :
    0 < divMultiplicity a m ↔ ∃ x ∈ a, m ∣ x := by
  rw [divMultiplicity_def, Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    rw [Finset.mem_filter] at hi
    exact ⟨a[i], List.getElem_mem i.isLt, hi.2⟩
  · rintro ⟨x, hx, hdvd⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩⟩

/-- Every element `x ∈ a` is bounded above by `a.foldr max 0`. -/
theorem le_foldr_max {a : List ℕ} {x : ℕ} (hx : x ∈ a) : x ≤ a.foldr max 0 := by
  induction a with
  | nil => simp at hx
  | cons y rest ih =>
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact le_max_left x _
    · exact (ih hrest).trans (le_max_right y _)

/-- The period `p_j = lcm {m > 0 | j < b_m}` predicted by the Beck–Sam–Woods conjecture for the
`j`-th periodic coefficient function of `restrictedPartition a` (computed over the finite range
`Finset.Icc 1 (a.foldr max 0)`). -/
def bswPredictedPeriod (a : List ℕ) (j : ℕ) : ℕ :=
  ((Finset.Icc 1 (a.foldr max 0)).filter fun m ↦ j < divMultiplicity a m).lcm id

/-- Definitional formula for `bswPredictedPeriod`. -/
theorem bswPredictedPeriod_def (a : List ℕ) (j : ℕ) :
    bswPredictedPeriod a j =
      ((Finset.Icc 1 (a.foldr max 0)).filter fun m ↦ j < divMultiplicity a m).lcm id :=
  rfl

/-- `bswPredictedPeriod a j` is always strictly positive. -/
theorem bswPredictedPeriod_pos (a : List ℕ) (j : ℕ) : 0 < bswPredictedPeriod a j := by
  rw [bswPredictedPeriod_def, Nat.pos_iff_ne_zero]
  refine Finset.lcm_ne_zero_iff.mpr fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  dsimp only [id_eq]
  omega

/-- If all entries of `a` are positive, then any `m > 0` with `j < divMultiplicity a m` divides
`bswPredictedPeriod a j`. -/
theorem dvd_bswPredictedPeriod {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) {j m : ℕ} (hm : 0 < m)
    (hdiv : j < divMultiplicity a m) : m ∣ bswPredictedPeriod a j := by
  have hpos : 0 < divMultiplicity a m := lt_of_le_of_lt (Nat.zero_le j) hdiv
  obtain ⟨x, hx, hmx⟩ := (divMultiplicity_pos_iff a m).mp hpos
  have hm_le : m ≤ a.foldr max 0 := (Nat.le_of_dvd (ha x hx) hmx).trans (le_foldr_max hx)
  have hmem : m ∈ (Finset.Icc 1 (a.foldr max 0)).filter fun k ↦ j < divMultiplicity a k :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hm_le⟩, hdiv⟩
  rw [bswPredictedPeriod_def]
  exact Finset.dvd_lcm hmem

/-- Divisibility characterization of `bswPredictedPeriod a j` when all entries of `a` are
positive. -/
theorem bswPredictedPeriod_dvd_iff {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) (j d : ℕ) :
    bswPredictedPeriod a j ∣ d ↔ ∀ m : ℕ, 0 < m → j < divMultiplicity a m → m ∣ d := by
  constructor
  · intro hd m hm hdiv
    exact (dvd_bswPredictedPeriod ha hm hdiv).trans hd
  · intro h
    rw [bswPredictedPeriod_def]
    refine Finset.lcm_dvd fun m hm ↦ ?_
    obtain ⟨hmIcc, hdiv⟩ := Finset.mem_filter.mp hm
    exact h m (Finset.mem_Icc.mp hmIcc).1 hdiv

/-- For any finite set `S : Finset ℕ` characterizing `{m > 0 | j < divMultiplicity a m}` when all
entries of `a` are positive, `bswPredictedPeriod a j = S.lcm id`. -/
theorem bswPredictedPeriod_eq_lcm_of_finset {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) {j : ℕ}
    {S : Finset ℕ} (hS : ∀ m : ℕ, m ∈ S ↔ 0 < m ∧ j < divMultiplicity a m) :
    bswPredictedPeriod a j = S.lcm id := by
  rw [bswPredictedPeriod_def]
  have hset : ((Finset.Icc 1 (a.foldr max 0)).filter fun m ↦ j < divMultiplicity a m) = S := by
    ext m
    rw [Finset.mem_filter, Finset.mem_Icc, hS]
    constructor
    · rintro ⟨⟨hm1, _⟩, hdiv⟩
      exact ⟨hm1, hdiv⟩
    · rintro ⟨hm0, hdiv⟩
      have hpos : 0 < divMultiplicity a m := lt_of_le_of_lt (Nat.zero_le j) hdiv
      obtain ⟨x, hx, hmx⟩ := (divMultiplicity_pos_iff a m).mp hpos
      have hm_le : m ≤ a.foldr max 0 := (Nat.le_of_dvd (ha x hx) hmx).trans (le_foldr_max hx)
      exact ⟨⟨hm0, hm_le⟩, hdiv⟩
  rw [hset]

/-- For `j = 0` and any list `a` of positive integers, `bswPredictedPeriod a 0 = listLcm a`. -/
theorem bswPredictedPeriod_zero_eq_listLcm {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) :
    bswPredictedPeriod a 0 = listLcm a := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [bswPredictedPeriod_dvd_iff ha 0 (listLcm a)]
    intro m _ hdiv
    obtain ⟨x, hx, hmx⟩ := (divMultiplicity_pos_iff a m).mp hdiv
    exact hmx.trans (dvd_listLcm_of_mem hx)
  · refine listLcm_dvd fun x hx ↦ ?_
    have hx_pos : 0 < x := ha x hx
    have hdiv : 0 < divMultiplicity a x := (divMultiplicity_pos_iff a x).mpr ⟨x, hx, dvd_rfl⟩
    exact dvd_bswPredictedPeriod ha hx_pos hdiv

/-- The **Beck–Sam–Woods conjecture**: for every nonempty list `a` of positive integers and every
degree `j < a.length`, the minimum period of the `j`-th coefficient function
`restrictedPartitionCoeff a j` equals `bswPredictedPeriod a j`. -/
def BeckSamWoodsConjecture : Prop :=
  ∀ (a : List ℕ), (∀ x ∈ a, 0 < x) → a ≠ [] → ∀ j : ℕ, j < a.length →
    minPeriodZ (restrictedPartitionCoeff a j) = bswPredictedPeriod a j

/-- Definitional equality for `BeckSamWoodsConjecture`. -/
theorem beckSamWoodsConjecture_def :
    BeckSamWoodsConjecture =
      (∀ (a : List ℕ), (∀ x ∈ a, 0 < x) → a ≠ [] → ∀ j : ℕ, j < a.length →
        minPeriodZ (restrictedPartitionCoeff a j) = bswPredictedPeriod a j) :=
  rfl

/-- Characterization of `BeckSamWoodsConjecture`. -/
@[simp, grind =]
theorem beckSamWoodsConjecture_iff :
    BeckSamWoodsConjecture ↔
      ∀ (a : List ℕ), (∀ x ∈ a, 0 < x) → a ≠ [] → ∀ j : ℕ, j < a.length →
        minPeriodZ (restrictedPartitionCoeff a j) = bswPredictedPeriod a j :=
  Iff.rfl

end Papers.arxiv_2608_02085
