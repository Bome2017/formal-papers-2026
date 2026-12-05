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

public import Papers.arxiv_2608_02085.PeriodBounds

/-!
# The Two-Parameter Counterexample Family

This module formalizes Section 4 of Feihu Liu, Jinlong Tang, Guoce Xin, and Chen Zhang,
*Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions*
(`PeriodCollapseBeck5.tex`, `arXiv:2608.02085`):

1. **Family definition and structural API (`twoParamList`)**: the list consisting of four copies of
   `2`, `u` copies of `1`, and one copy of `M`, its length `u + 5`, positivity, explicit generating
   function $(1 - x^2)^{-4} (1 - x)^{-u} (1 - x^M)^{-1}$, quasi-polynomial degree `u + 4`, divisor
   multiplicities at `1`, `2`, and `M`, pole order `4` at `-1`, list LCM `2 * M`, and predicted
   period `bswPredictedPeriod (twoParamList u M) 0 = 2 * M`.
2. **Exact Fourier coefficient at `-1` (`prop:minus-one-coefficient`)**: explicit evaluation of
   `localFourierCoeff (twoParamList u M) (-1) 0` as
   `2 ^ (-(u + 5 : ℤ)) * (lam ^ 3 / 6 - alpha * lam)` with
   `lam = 4 + (u + M) / 2` and `alpha = 2 / 3 + u / 8 + M ^ 2 / 8`, and the exact vanishing
   criterion `(8 + u + M) ^ 2 = 16 + 3 * u + 3 * M ^ 2`.
3. **Nonvanishing at primitive `M`-th roots of unity (`prop:primitive-M-nonzero`)**: for every
   `M ≥ 3`, `u : ℕ`, and primitive `M`-th root of unity `η : ℂ`, `η` is a simple pole of
   `restrictedPartitionGenFun (twoParamList u M)` with nonzero local Fourier coefficient
   `((M : ℂ) * (1 - η ^ 2) ^ 4 * (1 - η) ^ u)⁻¹`.
4. **Counterexample criterion (`thm:counterexample-criterion`)**: whenever `u : ℕ` and odd `M ≥ 3`
   satisfy `(8 + u + M) ^ 2 = 16 + 3 * u + 3 * M ^ 2`, we have
   `minPeriodZ (restrictedPartitionCoeff (twoParamList u M) 0) = M` whereas
   `bswPredictedPeriod (twoParamList u M) 0 = 2 * M`, refuting `BeckSamWoodsConjecture`.

## Main declarations

* `Papers.arxiv_2608_02085.twoParamList`, `twoParamList_def`, `twoParamList_length`,
  `twoParamList_ne_nil`, `twoParamList_pos`, `restrictedPartitionGenFun_twoParamList`,
  `quasiPolyDegree_twoParamList`, `divMultiplicity_twoParamList_neg_one_order`,
  `divMultiplicity_twoParamList_one`, `divMultiplicity_twoParamList_M`,
  `meromorphicOrderAt_twoParamList_neg_one`, `listLcm_twoParamList`,
  `bswPredictedPeriod_twoParamList_zero`: definition and structural API for the two-parameter
  family.
* `Papers.arxiv_2608_02085.localFourierCoeff_twoParamList_neg_one`,
  `localFourierCoeff_twoParamList_neg_one_eq_zero_iff`: explicit formula and vanishing criterion
  for the Fourier coefficient at `-1`.
* `Papers.arxiv_2608_02085.meromorphicOrderAt_twoParamList_of_isPrimitiveRoot`,
  `localFourierCoeff_twoParamList_of_isPrimitiveRoot`: simple-pole order and nonzero Fourier
  coefficient at primitive `M`-th roots of unity.
* `Papers.arxiv_2608_02085.minPeriodZ_twoParamList_zero_eq_of_sq_eq`,
  `not_beckSamWoodsConjecture_of_twoParam_solution`: counterexample period-collapse criterion and
  refutation of `BeckSamWoodsConjecture`.

## Source correspondence

Corresponds to `PeriodCollapseBeck5.tex`
(Section 4 ):
* : `twoParamList`, `restrictedPartitionGenFun_twoParamList`,
  `quasiPolyDegree_twoParamList`, `divMultiplicity_twoParamList_neg_one_order`,
  `divMultiplicity_twoParamList_one`, `divMultiplicity_twoParamList_M`,
  `meromorphicOrderAt_twoParamList_neg_one`, `listLcm_twoParamList`,
  `bswPredictedPeriod_twoParamList_zero`.
* , ,
  : `localFourierCoeff_twoParamList_neg_one`,
  `localFourierCoeff_twoParamList_neg_one_eq_zero_iff`.
* : `meromorphicOrderAt_twoParamList_of_isPrimitiveRoot`,
  `localFourierCoeff_twoParamList_of_isPrimitiveRoot`.
* , :
  `minPeriodZ_twoParamList_zero_eq_of_sq_eq`, `not_beckSamWoodsConjecture_of_twoParam_solution`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_02085

/-! ### Family definition and structural API -/

/-- The two-parameter list consisting of four copies of `2`, `u` copies of `1`, and one copy of
`M`, corresponding to the generating function
`(1 - x ^ 2)⁻¹ ^ 4 * (1 - x)⁻¹ ^ u * (1 - x ^ M)⁻¹`. -/
def twoParamList (u M : ℕ) : List ℕ :=
  List.replicate 4 2 ++ List.replicate u 1 ++ [M]

/-- Definitional formula for `twoParamList`. -/
theorem twoParamList_def (u M : ℕ) :
    twoParamList u M = List.replicate 4 2 ++ List.replicate u 1 ++ [M] :=
  rfl

/-- The list `twoParamList u M` has length `u + 5`. -/
@[simp, grind =]
theorem twoParamList_length (u M : ℕ) : (twoParamList u M).length = u + 5 := by
  rw [twoParamList_def, List.length_append, List.length_append, List.length_replicate,
    List.length_replicate, List.length_singleton]
  omega

/-- The list `twoParamList u M` is always nonempty. -/
@[simp]
theorem twoParamList_ne_nil (u M : ℕ) : twoParamList u M ≠ [] := by
  intro h
  have hlen : (twoParamList u M).length = 0 := by rw [h, List.length_nil]
  rw [twoParamList_length] at hlen
  omega

/-- Every entry of `twoParamList u M` is strictly positive whenever `0 < M`. -/
theorem twoParamList_pos {M : ℕ} (hM : 0 < M) (u : ℕ) : ∀ x ∈ twoParamList u M, 0 < x := by
  intro x hx
  simp only [twoParamList_def, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
  rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl
  · norm_num
  · norm_num
  · exact hM

/-- Explicit generating function formula for `twoParamList u M`:
`restrictedPartitionGenFun (twoParamList u M) x = (1 - x ^ 2)⁻¹ ^ 4 * (1 - x)⁻¹ ^ u *
(1 - x ^ M)⁻¹`. -/
theorem restrictedPartitionGenFun_twoParamList (u M : ℕ) (x : ℂ) :
    restrictedPartitionGenFun (twoParamList u M) x =
      (1 - x ^ 2)⁻¹ ^ 4 * (1 - x)⁻¹ ^ u * (1 - x ^ M)⁻¹ := by
  rw [twoParamList_def, restrictedPartitionGenFun_append, restrictedPartitionGenFun_append,
    restrictedPartitionGenFun_replicate, restrictedPartitionGenFun_replicate,
    restrictedPartitionGenFun_cons, restrictedPartitionGenFun_nil, pow_one, mul_one]

/-- For `0 < M` and any `u : ℕ`, the restricted partition function of `twoParamList u M` is a
quasi-polynomial of exact degree `u + 4`. -/
theorem quasiPolyDegree_twoParamList {M : ℕ} (hM : 0 < M) (u : ℕ) :
    quasiPolyDegree (fun k ↦ (restrictedPartition (twoParamList u M) k : ℂ)) =
      ((u + 4 : ℕ) : WithBot ℕ) := by
  rw [quasiPolyDegree_restrictedPartition (twoParamList_pos hM u) (twoParamList_ne_nil u M),
    twoParamList_length]
  rfl

private lemma odd_pos {M : ℕ} (hModd : Odd M) : 0 < M := by
  rcases hModd with ⟨k, rfl⟩
  omega

/-- For any odd `M : ℕ` and any `u : ℕ`, the divisor multiplicity of `2` (the order of `-1`) in
`twoParamList u M` is `4`. -/
theorem divMultiplicity_twoParamList_neg_one_order {M : ℕ} (hModd : Odd M) (u : ℕ) :
    divMultiplicity (twoParamList u M) 2 = 4 := by
  have h2M : ¬ 2 ∣ M := fun h ↦ Nat.not_even_iff_odd.mpr hModd (even_iff_two_dvd.mpr h)
  rw [twoParamList_def, divMultiplicity_append, divMultiplicity_append, divMultiplicity_replicate,
    divMultiplicity_replicate, divMultiplicity_cons, divMultiplicity_nil]
  simp only [dvd_rfl, ↓reduceIte, Nat.dvd_one, OfNat.ofNat_ne_one, h2M, add_zero]

/-- For all `u M : ℕ`, the divisor multiplicity of `1` in `twoParamList u M` is `u + 5`. -/
theorem divMultiplicity_twoParamList_one (u M : ℕ) :
    divMultiplicity (twoParamList u M) 1 = u + 5 := by
  rw [divMultiplicity_one, twoParamList_length]

/-- For any `M ≥ 3` and any `u : ℕ`, the divisor multiplicity of `M` in `twoParamList u M` is
`1`. -/
theorem divMultiplicity_twoParamList_M {M : ℕ} (hM : 3 ≤ M) (u : ℕ) :
    divMultiplicity (twoParamList u M) M = 1 := by
  have hM2 : ¬ M ∣ 2 := fun h ↦ by
    have hle := Nat.le_of_dvd (by norm_num) h
    omega
  have hM1 : ¬ M ∣ 1 := fun h ↦ by
    have hle := Nat.le_of_dvd (by norm_num) h
    omega
  rw [twoParamList_def, divMultiplicity_append, divMultiplicity_append, divMultiplicity_replicate,
    divMultiplicity_replicate, divMultiplicity_cons, divMultiplicity_nil]
  simp only [hM2, ↓reduceIte, hM1, dvd_rfl, zero_add, add_zero]

/-- For any odd `M : ℕ` and any `u : ℕ`, `restrictedPartitionGenFun (twoParamList u M)` has a pole
of exact order `4` at `-1`. -/
theorem meromorphicOrderAt_twoParamList_neg_one {M : ℕ} (hModd : Odd M) (u : ℕ) :
    meromorphicOrderAt (restrictedPartitionGenFun (twoParamList u M)) (-1) = -4 := by
  rw [meromorphicOrderAt_restrictedPartitionGenFun (twoParamList_pos (odd_pos hModd) u) (-1),
    orderOf_neg_one_complex, divMultiplicity_twoParamList_neg_one_order hModd u]
  rfl

/-- For any odd `M : ℕ` and any `u : ℕ`, the list LCM of `twoParamList u M` equals `2 * M`. -/
theorem listLcm_twoParamList {M : ℕ} (hModd : Odd M) (u : ℕ) :
    listLcm (twoParamList u M) = 2 * M := by
  rw [twoParamList_def, listLcm_append, listLcm_append, listLcm_replicate, listLcm_replicate,
    listLcm_cons, listLcm_nil]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, ite_self, Nat.lcm_one_right]
  exact (Nat.coprime_two_left.mpr hModd).lcm_eq_mul

/-- For any odd `M : ℕ` and any `u : ℕ`, the Beck–Sam–Woods predicted period of
`restrictedPartitionCoeff (twoParamList u M) 0` is `2 * M`. -/
theorem bswPredictedPeriod_twoParamList_zero {M : ℕ} (hModd : Odd M) (u : ℕ) :
    bswPredictedPeriod (twoParamList u M) 0 = 2 * M := by
  rw [bswPredictedPeriod_zero_eq_listLcm (twoParamList_pos (odd_pos hModd) u),
    listLcm_twoParamList hModd u]

/-! ### Exact Fourier coefficient at `-1` (`prop:minus-one-coefficient`) -/

private lemma phiFun_twoParamList_neg_one_zero (u : ℕ) {M : ℕ} (hModd : Odd M) :
    phiFun (twoParamList u M) (-1) 0 = (2 : ℂ) ^ (-(u + 5 : ℤ)) := by
  have h2 : ((-1 : ℂ) ^ 2) = 1 := by norm_num
  have h1 : ((-1 : ℂ) ^ 1) ≠ 1 := by norm_num
  have hMpow : ((-1 : ℂ) ^ M) = -1 := hModd.neg_one_pow
  have hMne : ((-1 : ℂ) ^ M) ≠ 1 := by rw [hMpow]; norm_num
  rw [twoParamList_def, phiFun_append, phiFun_append, phiFun_replicate, phiFun_replicate,
    phiFun_cons, phiFun_nil, mul_one, phiFactor_zero_of_pow_eq_one h2,
    phiFactor_zero_of_pow_ne_one h1, phiFactor_zero_of_pow_ne_one hMne, hMpow]
  have hinv : (2 : ℂ) ^ (-(u + 5 : ℤ)) = ((2 : ℂ)⁻¹) ^ (u + 5) := by
    have hexp : -(u + 5 : ℤ) = -((u + 5 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast, inv_pow]
  rw [hinv, show (1 - (-1 : ℂ) ^ 1) = 2 by norm_num, show (1 - (-1 : ℂ)) = 2 by norm_num,
    show u + 5 = 4 + u + 1 by omega, pow_add, pow_add, pow_one]
  norm_num

private lemma coeff_logDeriv_twoParamList_neg_one (u : ℕ) {M : ℕ} (hM : 0 < M) (k : ℕ) :
    PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFun (twoParamList u M) (-1))) 0) =
      (4 : ℂ) * PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor (-1) 2)) 0) +
        (u : ℂ) * PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor (-1) 1)) 0) +
        PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor (-1) M)) 0) := by
  have ha2 : ∀ x ∈ List.replicate 4 2, 0 < x := fun x hx ↦ by
    rw [(List.mem_replicate.mp hx).2]
    norm_num
  have ha1 : ∀ x ∈ List.replicate u 1, 0 < x := fun x hx ↦ by
    rw [(List.mem_replicate.mp hx).2]
    norm_num
  have haM : ∀ x ∈ ([M] : List ℕ), 0 < x := fun x hx ↦ by
    rw [List.mem_singleton.mp hx]
    exact hM
  rw [twoParamList_def,
    coeff_taylorSeries_logDeriv_phiFun_append
      (fun x hx ↦ (List.mem_append.mp hx).elim (ha2 x) (ha1 x)) haM,
    coeff_taylorSeries_logDeriv_phiFun_append ha2 ha1,
    coeff_taylorSeries_logDeriv_phiFun_replicate 4 (by norm_num) (-1) k,
    coeff_taylorSeries_logDeriv_phiFun_replicate u (by norm_num) (-1) k,
    coeff_taylorSeries_logDeriv_phiFun_cons hM (fun _ h ↦ by simp at h) (-1) k,
    coeff_taylorSeries_logDeriv_phiFun_nil, add_zero]
  norm_num

/-- Exact Fourier coefficient at `-1` for the two-parameter family: for any `u : ℕ` and odd
`M : ℕ`, with `lam = 4 + (u + M) / 2` and `alpha = 2 / 3 + u / 8 + M ^ 2 / 8`, the local Fourier
coefficient of `twoParamList u M` at `-1` for `j = 0` equals
`2 ^ (-(u + 5 : ℤ)) * (lam ^ 3 / 6 - alpha * lam) = 2 ^ (-(u + 5 : ℤ)) * lam * (lam ^ 2 / 6 -
alpha)`. -/
theorem localFourierCoeff_twoParamList_neg_one (u : ℕ) {M : ℕ} (hModd : Odd M) :
    let lam : ℂ := 4 + ((u : ℂ) + (M : ℂ)) / 2
    let alpha : ℂ := 2 / 3 + (u : ℂ) / 8 + (M : ℂ) ^ 2 / 8
    localFourierCoeff (twoParamList u M) (-1) 0 =
        (2 : ℂ) ^ (-(u + 5 : ℤ)) * (lam ^ 3 / 6 - alpha * lam) ∧
      localFourierCoeff (twoParamList u M) (-1) 0 =
        (2 : ℂ) ^ (-(u + 5 : ℤ)) * lam * (lam ^ 2 / 6 - alpha) := by
  intro lam alpha
  have hMpos : 0 < M := odd_pos hModd
  have ha : ∀ x ∈ twoParamList u M, 0 < x := twoParamList_pos hMpos u
  have hmult : divMultiplicity (twoParamList u M) (orderOf (-1 : ℂ)) = 4 := by
    rw [orderOf_neg_one_complex, divMultiplicity_twoParamList_neg_one_order hModd u]
  have h2 : ((-1 : ℂ) ^ 2) = 1 := by norm_num
  have h1 : ((-1 : ℂ) ^ 1) ≠ 1 := by norm_num
  have hMpow : ((-1 : ℂ) ^ M) = -1 := hModd.neg_one_pow
  have hMne : ((-1 : ℂ) ^ M) ≠ 1 := by rw [hMpow]; norm_num
  have hl0 : PowerSeries.coeff 0
      (TauCeti.taylorSeries (logDeriv (phiFun (twoParamList u M) (-1))) 0) = lam := by
    rw [coeff_logDeriv_twoParamList_neg_one u hMpos 0,
      coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_eq_one (by norm_num) h2,
      coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_ne_one h1,
      coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hMne, hMpow]
    dsimp only [lam]
    norm_num
    ring
  have hl1 : PowerSeries.coeff 1
      (TauCeti.taylorSeries (logDeriv (phiFun (twoParamList u M) (-1))) 0) = -2 * alpha := by
    rw [coeff_logDeriv_twoParamList_neg_one u hMpos 1,
      coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_eq_one (by norm_num) h2,
      coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_ne_one h1,
      coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hMne, hMpow]
    dsimp only [alpha]
    norm_num
    ring
  have hl2 : PowerSeries.coeff 2
      (TauCeti.taylorSeries (logDeriv (phiFun (twoParamList u M) (-1))) 0) = 0 := by
    rw [coeff_logDeriv_twoParamList_neg_one u hMpos 2,
      coeff_two_taylorSeries_logDeriv_phiFactor_of_pow_eq_one (by norm_num) h2,
      coeff_two_taylorSeries_logDeriv_phiFactor_of_pow_ne_one h1,
      coeff_two_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hMne, hMpow]
    norm_num
  have hmain :
      localFourierCoeff (twoParamList u M) (-1) 0 =
        (2 : ℂ) ^ (-(u + 5 : ℤ)) * (lam ^ 3 / 6 - alpha * lam) := by
    rw [localFourierCoeff_eq_of_lt (by rw [hmult]; norm_num), hmult]
    simp only [Nat.reduceSub, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
    rw [coeff_taylorSeries_three_eq (analyticAt_phiFun_zero ha (-1)) (phiFun_zero_ne_zero ha (-1)),
      phiFun_twoParamList_neg_one_zero u hModd, hl0, hl1, hl2]
    ring
  exact ⟨hmain, by rw [hmain]; ring⟩

/-- Vanishing criterion for the `-1` Fourier coefficient: for any `u : ℕ` and odd `M : ℕ`,
`localFourierCoeff (twoParamList u M) (-1) 0 = 0` if and only if
`(8 + u + M) ^ 2 = 16 + 3 * u + 3 * M ^ 2`. -/
theorem localFourierCoeff_twoParamList_neg_one_eq_zero_iff (u : ℕ) {M : ℕ} (hModd : Odd M) :
    localFourierCoeff (twoParamList u M) (-1) 0 = 0 ↔
      (8 + u + M) ^ 2 = 16 + 3 * u + 3 * M ^ 2 := by
  let lam : ℂ := 4 + ((u : ℂ) + (M : ℂ)) / 2
  let alpha : ℂ := 2 / 3 + (u : ℂ) / 8 + (M : ℂ) ^ 2 / 8
  have hfac : localFourierCoeff (twoParamList u M) (-1) 0 =
      (2 : ℂ) ^ (-(u + 5 : ℤ)) * lam * (lam ^ 2 / 6 - alpha) :=
    (localFourierCoeff_twoParamList_neg_one u hModd).2
  have h2ne : (2 : ℂ) ^ (-(u + 5 : ℤ)) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have hre : lam.re = 0 := by rw [h0, Complex.zero_re]
    have hre_eq : lam.re = 4 + ((u : ℝ) + (M : ℝ)) / 2 := by
      simp [lam, Complex.add_re, Complex.div_ofNat_re]
    have hpos : (0 : ℝ) < 4 + ((u : ℝ) + (M : ℝ)) / 2 := by positivity
    linarith
  have hdiff :
      lam ^ 2 / 6 - alpha =
        ((8 + (u : ℂ) + (M : ℂ)) ^ 2 - (16 + 3 * (u : ℂ) + 3 * (M : ℂ) ^ 2)) / 24 := by
    dsimp only [lam, alpha]
    ring
  rw [hfac, mul_eq_zero, mul_eq_zero]
  simp only [h2ne, hlam_ne, false_or, hdiff, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false,
    sub_eq_zero]
  have hcast :
      ((8 + (u : ℂ) + (M : ℂ)) ^ 2 = 16 + 3 * (u : ℂ) + 3 * (M : ℂ) ^ 2) ↔
        ((((8 + u + M) ^ 2 : ℕ) : ℂ) = (((16 + 3 * u + 3 * M ^ 2 : ℕ) : ℂ))) := by
    push_cast
    rfl
  rw [hcast, Nat.cast_inj]

/-! ### Nonvanishing at primitive `M`-th roots of unity (`prop:primitive-M-nonzero`) -/

/-- For any `M ≥ 3`, `u : ℕ`, and primitive `M`-th root of unity `η : ℂ`, `η` is a simple pole of
`restrictedPartitionGenFun (twoParamList u M)`. -/
theorem meromorphicOrderAt_twoParamList_of_isPrimitiveRoot {M : ℕ} (hM : 3 ≤ M) (u : ℕ)
    {η : ℂ} (hη : IsPrimitiveRoot η M) :
    meromorphicOrderAt (restrictedPartitionGenFun (twoParamList u M)) η = -1 := by
  rw [meromorphicOrderAt_restrictedPartitionGenFun_of_isPrimitiveRoot
    (twoParamList_pos (by omega) u) hη, divMultiplicity_twoParamList_M hM u]
  rfl

/-- Nonvanishing at primitive `M`-th roots of unity: for any `M ≥ 3`, `u : ℕ`, and primitive
`M`-th root of unity `η : ℂ`, the `j = 0` local Fourier coefficient of `twoParamList u M` at `η`
equals `((M : ℂ) * (1 - η ^ 2) ^ 4 * (1 - η) ^ u)⁻¹` and is nonzero. -/
theorem localFourierCoeff_twoParamList_of_isPrimitiveRoot {M : ℕ} (hM : 3 ≤ M) (u : ℕ)
    {η : ℂ} (hη : IsPrimitiveRoot η M) :
    localFourierCoeff (twoParamList u M) η 0 =
        ((M : ℂ) * (1 - η ^ 2) ^ 4 * (1 - η) ^ u)⁻¹ ∧
      localFourierCoeff (twoParamList u M) η 0 ≠ 0 := by
  have hord : orderOf η = M := hη.eq_orderOf.symm
  have hmult : divMultiplicity (twoParamList u M) (orderOf η) = 1 := by
    rw [hord, divMultiplicity_twoParamList_M hM u]
  have hη1 : η ^ 1 ≠ 1 := fun h ↦ by
    have hd := hη.dvd_of_pow_eq_one 1 h
    have hle := Nat.le_of_dvd (by norm_num) hd
    omega
  have hη2 : η ^ 2 ≠ 1 := fun h ↦ by
    have hd := hη.dvd_of_pow_eq_one 2 h
    have hle := Nat.le_of_dvd (by norm_num) hd
    omega
  have hηM : η ^ M = 1 := hη.pow_eq_one
  have hcoeff :
      localFourierCoeff (twoParamList u M) η 0 =
        ((M : ℂ) * (1 - η ^ 2) ^ 4 * (1 - η) ^ u)⁻¹ := by
    rw [localFourierCoeff_eq_of_lt (by rw [hmult]; exact zero_lt_one), hmult, Nat.sub_self,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, TauCeti.coeff_taylorSeries]
    change phiFun (twoParamList u M) η 0 = _
    rw [twoParamList_def, phiFun_append, phiFun_append, phiFun_replicate, phiFun_replicate,
      phiFun_cons, phiFun_nil, mul_one, phiFactor_zero_of_pow_ne_one hη2,
      phiFactor_zero_of_pow_ne_one hη1, phiFactor_zero_of_pow_eq_one hηM, pow_one,
      inv_pow, inv_pow, ← mul_inv, ← mul_inv]
    congr 1
    ring
  have hne : localFourierCoeff (twoParamList u M) η 0 ≠ 0 := by
    rw [hcoeff]
    refine inv_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
    · exact Nat.cast_ne_zero.mpr (by omega)
    · exact pow_ne_zero 4 (sub_ne_zero.mpr hη2.symm)
    · exact pow_ne_zero u (sub_ne_zero.mpr (by simpa [pow_one] using hη1.symm))
  exact ⟨hcoeff, hne⟩

/-! ### Counterexample criterion (`thm:counterexample-criterion`) -/

/-- Counterexample criterion for the two-parameter family: for every `u : ℕ` and odd `M ≥ 3`
satisfying `(8 + u + M) ^ 2 = 16 + 3 * u + 3 * M ^ 2`, the minimal period of
`restrictedPartitionCoeff (twoParamList u M) 0` is `M`, whereas
`bswPredictedPeriod (twoParamList u M) 0 = 2 * M`. -/
theorem minPeriodZ_twoParamList_zero_eq_of_sq_eq (u : ℕ) {M : ℕ} (hM : 3 ≤ M)
    (hModd : Odd M) (hsq : (8 + u + M) ^ 2 = 16 + 3 * u + 3 * M ^ 2) :
    minPeriodZ (restrictedPartitionCoeff (twoParamList u M) 0) = M ∧
      bswPredictedPeriod (twoParamList u M) 0 = 2 * M := by
  have hMpos : 0 < M := by omega
  have ha : ∀ x ∈ twoParamList u M, 0 < x := twoParamList_pos hMpos u
  have hne : twoParamList u M ≠ [] := twoParamList_ne_nil u M
  have h0_lt : 0 < (twoParamList u M).length := by
    rw [twoParamList_length]
    omega
  have hdvd_M : minPeriodZ (restrictedPartitionCoeff (twoParamList u M) 0) ∣ M := by
    refine minPeriodZ_restrictedPartitionCoeff_dvd_of_forall_zero ha hne h0_lt
      fun ζ hζ hdiv hndvd ↦ ?_
    have hord_pos : 0 < orderOf ζ := orderOf_pos_of_mem_muFinset (listLcm_pos ha) hζ
    obtain ⟨x, hx, hord_dvd⟩ := (divMultiplicity_pos_iff (twoParamList u M) (orderOf ζ)).mp hdiv
    simp only [twoParamList_def, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    have hord2 : orderOf ζ = 2 := by
      rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl
      · have hle : orderOf ζ ≤ 2 := Nat.le_of_dvd (by norm_num) hord_dvd
        have hne1 : orderOf ζ ≠ 1 := fun h1 ↦ hndvd (by rw [h1]; exact one_dvd M)
        omega
      · have h1 : orderOf ζ = 1 := Nat.dvd_one.mp hord_dvd
        exact absurd (by rw [h1]; exact one_dvd M) hndvd
      · exact absurd hord_dvd hndvd
    have hζ_neg : ζ = -1 := eq_neg_one_of_orderOf_eq_two hord2
    subst hζ_neg
    have hγ0 : localFourierCoeff (twoParamList u M) (-1) 0 = 0 :=
      (localFourierCoeff_twoParamList_neg_one_eq_zero_iff u hModd).mpr hsq
    by_contra hcoeff_ne
    exact ((localFourierCoeff_ne_zero_iff (twoParamList u M) (-1) 0).mpr ⟨hdiv, hcoeff_ne⟩) hγ0
  have hM_dvd : M ∣ minPeriodZ (restrictedPartitionCoeff (twoParamList u M) 0) := by
    let η : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)
    have hη : IsPrimitiveRoot η M := Complex.isPrimitiveRoot_exp M hMpos.ne'
    have hγ_ne : localFourierCoeff (twoParamList u M) η 0 ≠ 0 :=
      (localFourierCoeff_twoParamList_of_isPrimitiveRoot hM u hη).2
    obtain ⟨hdivM, hcoeffM⟩ := (localFourierCoeff_ne_zero_iff (twoParamList u M) η 0).mp hγ_ne
    rw [hη.eq_orderOf.symm] at hdivM hcoeffM
    exact dvd_minPeriodZ_restrictedPartitionCoeff_of_isPrimitiveRoot ha hne h0_lt hη hdivM hcoeffM
  exact ⟨Nat.dvd_antisymm hdvd_M hM_dvd, bswPredictedPeriod_twoParamList_zero hModd u⟩

/-- Any pair `(u, M)` with `u : ℕ` and odd `M ≥ 3` satisfying
`(8 + u + M) ^ 2 = 16 + 3 * u + 3 * M ^ 2` refutes `BeckSamWoodsConjecture`. -/
theorem not_beckSamWoodsConjecture_of_twoParam_solution (u : ℕ) {M : ℕ} (hM : 3 ≤ M)
    (hModd : Odd M) (hsq : (8 + u + M) ^ 2 = 16 + 3 * u + 3 * M ^ 2) :
    ¬ BeckSamWoodsConjecture := by
  intro hconj
  obtain ⟨hper, hpred⟩ := minPeriodZ_twoParamList_zero_eq_of_sq_eq u hM hModd hsq
  have hMpos : 0 < M := by omega
  have h0_lt : 0 < (twoParamList u M).length := by
    rw [twoParamList_length]
    omega
  have heq := hconj (twoParamList u M) (twoParamList_pos hMpos u) (twoParamList_ne_nil u M) 0 h0_lt
  rw [hper, hpred] at heq
  omega

end Papers.arxiv_2608_02085
