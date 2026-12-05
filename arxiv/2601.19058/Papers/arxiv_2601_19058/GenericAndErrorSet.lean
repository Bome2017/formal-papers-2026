module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arantha Ranu, "Failure of the Gibbs
   inequality for continuous potentials", arXiv:2601.19058, https://arxiv.org/abs/2601.19058.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19058.GenericPoints

import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Generic Points in $\Phi(X)$ and Error-Set Asymptotic Density

This module formalizes Lemma `\label{generic}` and Lemma `\label{5.1}` from Section 4
(`\label{mu}`) of Arantha Ranu, *Failure of the Gibbs inequality for continuous potentials*
(`arXiv:2601.19058`):

1. **Lemma 4.1 (`\label{generic}`)**: `mem_range_codingMap_of_generic_ne_dirac` — any forward and
   backward generic point $y \in Y$ of an ergodic measure $\mu' \ne \delta_o$ lies in $\Phi(X)$.
2. **Lemma 4.2 (`\label{5.1}`)**: `liminf_birkhoffAverage_errorSet_le` — along the orbit of
   $x \in X$ with $\Phi(x) = y$ generic for $\mu' \ne \delta_o$,
   $\liminf_{N \to \infty} \frac{1}{N} \sum_{i=0}^{N-1} \mathbf{1}_{E_k}(T^i x) \le \frac{k+2}{2^k}$
   for every $k \ge 5$.

## Main declarations

- `Papers.arxiv_2601_19058.mem_range_codingMap_of_generic_ne_dirac`,
- `Papers.arxiv_2601_19058.birkhoffAverage_shift_sub_tendsto_zero`,
- `Papers.arxiv_2601_19058.liminf_birkhoffAverage_errorSet_le`.

## Source correspondence

Corresponds to Section 4 (`\label{mu}`, Lemmas `\label{generic}` and `\label{5.1}`) of
`main.tex`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set SymbolicDynamics.FullShift
open scoped ENNReal Topology

namespace Papers.arxiv_2601_19058

/-! ### 1. Lemma 4.1 (`\label{generic}`) -/

private theorem eq_dirac_allBeta_of_forall_wordCyl_true {η : Measure FullShiftSpace}
    [IsProbabilityMeasure η] (hmp : MeasurePreserving fullShiftMap η η)
    (hall : ∀ m : ℕ, η (wordCyl (List.replicate m true)) = 1) :
    η = Measure.dirac allBeta := by
  have hsymm_one : ∀ m : ℕ, η (symmCyl m allBeta) = 1 := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm0
    · have huniv : symmCyl 0 allBeta = Set.univ := by
        ext z
        simp only [mem_symmCyl_iff, Nat.cast_zero, Set.mem_univ, iff_true]
        intro i hi
        exfalso
        have := abs_nonneg i
        linarith
      rw [huniv, measure_univ]
    · let r := m - 1
      have hpre : symmCyl m allBeta =
          (fullShiftMap.toEquiv ^ (-(r : ℤ))) ⁻¹' wordCyl (List.replicate (2 * m - 1) true) := by
        ext z
        simp only [mem_symmCyl_iff, allBeta_apply, Set.mem_preimage, mem_wordCyl_iff,
          List.length_replicate, List.getElem_replicate, fullShiftMap_zpow_apply, abs_lt]
        refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
        · exact h ((i : ℤ) + -(r : ℤ)) ⟨by dsimp only [r]; omega, by dsimp only [r]; omega⟩
        · have hpos : 0 ≤ i + (r : ℤ) := by dsimp only [r]; omega
          have hlt2m : (i + (r : ℤ)).toNat < 2 * m - 1 := by
            zify [hpos]; dsimp only [r]; omega
          have h1 := h (i + (r : ℤ)).toNat hlt2m
          have hidx : (((i + (r : ℤ)).toNat : ℕ) : ℤ) + -(r : ℤ) = i := by
            rw [Int.toNat_of_nonneg hpos]; ring
          rwa [hidx] at h1
      rw [hpre, measure_fullShiftMap_zpow_preimage hmp (-(r : ℤ))
        (measurableSet_wordCyl _), hall (2 * m - 1)]
  have hiInter : (⋂ m : ℕ, symmCyl m allBeta) = {allBeta} := by
    ext z
    simp only [Set.mem_iInter, mem_symmCyl_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ funext fun i ↦ h (i.natAbs + 1) i (by have := Int.natCast_natAbs i; omega),
      fun h m i _ ↦ by rw [h]⟩
  have hlim : Tendsto (fun m : ℕ ↦ η (symmCyl m allBeta)) atTop
      (𝓝 (η (⋂ m : ℕ, symmCyl m allBeta))) :=
    tendsto_measure_iInter_atTop
      (fun m ↦ (isClopen_symmCyl m allBeta).isClosed.measurableSet.nullMeasurableSet)
      (fun m n hmn z hz i hi ↦ hz i (by omega))
      ⟨0, measure_ne_top η _⟩
  simp_rw [hsymm_one] at hlim
  rw [hiInter] at hlim
  have hsing : η {allBeta} = 1 := tendsto_nhds_unique hlim tendsto_const_nhds
  ext s hs
  rw [Measure.dirac_apply' allBeta hs]
  by_cases ho : allBeta ∈ s
  · rw [Set.indicator_of_mem ho, Pi.one_apply]
    exact le_antisymm prob_le_one (hsing ▸ measure_mono (Set.singleton_subset_iff.mpr ho))
  · rw [Set.indicator_of_notMem ho]
    have hcompl : η ({allBeta}ᶜ) = 0 := by
      rw [prob_compl_eq_one_sub (measurableSet_singleton allBeta), hsing]; norm_num
    exact nonpos_iff_eq_zero.mp (hcompl ▸ measure_mono (Set.subset_compl_singleton_iff.mpr ho))

private theorem eq_dirac_allBeta_of_eventually_allBeta {η : Measure FullShiftSpace}
    [IsProbabilityMeasure η] (hmp : MeasurePreserving fullShiftMap η η)
    {T : FullShiftSpace → FullShiftSpace} {y : FullShiftSpace}
    (hgenT : ∀ f : FullShiftSpace → ℝ, Continuous f →
      Tendsto (fun N ↦ birkhoffAverage ℝ T f N y) atTop (𝓝 (∫ z, f z ∂η)))
    (hev : ∀ m : ℕ, ∃ M : ℕ, ∀ k ≥ M, (T^[k]) y ∈ wordCyl (List.replicate m true)) :
    η = Measure.dirac allBeta := by
  refine eq_dirac_allBeta_of_forall_wordCyl_true hmp fun m ↦ ?_
  let w := List.replicate m true
  have hcont : Continuous ((wordCyl w).indicator (1 : FullShiftSpace → ℝ)) :=
    (isClopen_wordCyl w).continuous_indicator continuous_const
  obtain ⟨M, hM⟩ := hev m
  have hone : Tendsto (fun N ↦ birkhoffAverage ℝ T
      ((wordCyl w).indicator (1 : FullShiftSpace → ℝ)) N y) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ ↦ 1 - (M : ℝ) / (N : ℝ)) (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    · filter_upwards [Filter.eventually_gt_atTop M] with N hMN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun k ↦ (wordCyl w).indicator (1 : FullShiftSpace → ℝ) ((T^[k]) y)) hMN.le
      have htail : ∑ k ∈ Finset.Ico M N,
          (wordCyl w).indicator (1 : FullShiftSpace → ℝ) ((T^[k]) y) =
          ((N - M : ℕ) : ℝ) := by
        calc ∑ k ∈ Finset.Ico M N, (wordCyl w).indicator (1 : FullShiftSpace → ℝ) ((T^[k]) y)
            = ∑ _k ∈ Finset.Ico M N, (1 : ℝ) := Finset.sum_congr rfl fun k hk ↦ by
                rw [Set.indicator_of_mem (hM k (Finset.mem_Ico.mp hk).1), Pi.one_apply]
          _ = ((N - M : ℕ) : ℝ) := by simp
      have hhead_nonneg : 0 ≤ ∑ k ∈ Finset.range M,
          (wordCyl w).indicator (1 : FullShiftSpace → ℝ) ((T^[k]) y) :=
        Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, ← hsplit, htail]
      rw [Nat.cast_sub hMN.le, ← div_eq_inv_mul, sub_le_iff_le_add, ← add_div,
        le_div_iff₀ hN_pos, one_mul]
      linarith
    · filter_upwards [Filter.eventually_gt_atTop 0] with N hN0
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, ← div_eq_inv_mul]
      rw [div_le_one hN_pos]
      calc ∑ k ∈ Finset.range N, (wordCyl w).indicator (1 : FullShiftSpace → ℝ) ((T^[k]) y)
          ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
        _ = (N : ℝ) := by simp
  have hint_eq : ∫ z, (wordCyl w).indicator (1 : FullShiftSpace → ℝ) z ∂η = η.real (wordCyl w) := by
    rw [integral_indicator (measurableSet_wordCyl w)]
    change ∫ _z in wordCyl w, (1 : ℝ) ∂η = η.real (wordCyl w)
    rw [setIntegral_const, smul_eq_mul, mul_one]
  have hreal1 : η.real (wordCyl w) = 1 := hint_eq ▸ tendsto_nhds_unique (hgenT _ hcont) hone
  rw [Measure.real, ENNReal.toReal_eq_one_iff] at hreal1
  exact hreal1

/-- **Lemma 4.1 (`\label{generic}`)**: Let $\mu' \ne \delta_o$ be a $\sigma$-invariant probability
measure supported on $Y$. If $y \in Y$ is forward and backward generic for $(Y, \sigma, \mu')$, then
$y \in \Phi(X)$. -/
theorem mem_range_codingMap_of_generic_ne_dirac {η : Measure FullShiftSpace}
    [IsProbabilityMeasure η] (hmp : MeasurePreserving fullShiftMap η η)
    (hne : η ≠ Measure.dirac allBeta)
    {y : FullShiftSpace} (hy : y ∈ subshiftY.carrier)
    (hgen : IsForwardBackwardGeneric fullShiftMap η y) :
    y ∈ Set.range codingMap := by
  rcases mem_subshiftY_trichotomy hy with hrange | ⟨i, _, hright⟩ | ⟨j, _, hleft⟩
  · exact hrange
  · exfalso
    refine hne (eq_dirac_allBeta_of_eventually_allBeta hmp hgen.1 fun m ↦ ⟨i, fun k hk r _ ↦ ?_⟩)
    simp only [List.getElem_replicate, fullShiftMap_iterate_apply]
    exact hright (r + k) (by omega)
  · exfalso
    refine hne (eq_dirac_allBeta_of_eventually_allBeta hmp hgen.2
      fun m ↦ ⟨j + m, fun k hk r hr ↦ ?_⟩)
    simp only [List.length_replicate] at hr
    simp only [List.getElem_replicate, fullShiftMap_symm_iterate_apply]
    have hidx : (r : ℤ) - (k : ℤ) = -(((k - r : ℕ) : ℤ)) := by omega
    rw [hidx]
    exact hleft (k - r) (by omega)

/-! ### 2. Lemma 4.2 (`\label{5.1}`) -/

private theorem sum_Icc_div_two_pow_eq {k M : ℕ} (hkM : k ≤ M) :
    ∑ i ∈ Finset.Icc (k + 1) M, (i : ℝ) / (2 : ℝ) ^ i =
      ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k - ((M + 2 : ℕ) : ℝ) / (2 : ℝ) ^ M := by
  induction M, hkM using Nat.le_induction with
  | base =>
    have hemp : Finset.Icc (k + 1) k = ∅ := Finset.Icc_eq_empty (by omega)
    simp
  | succ M hkM ih =>
    have hIcc : Finset.Icc (k + 1) (M + 1) = insert (M + 1) (Finset.Icc (k + 1) M) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_mem : M + 1 ∉ Finset.Icc (k + 1) M := by simp
    rw [hIcc, Finset.sum_insert hnot_mem, ih, pow_succ]
    push_cast
    have hpow : (2 : ℝ) ^ M ≠ 0 := by positivity
    field_simp
    ring

private theorem sum_Icc_div_two_pow_le (k M : ℕ) :
    ∑ i ∈ Finset.Icc (k + 1) M, (i : ℝ) / (2 : ℝ) ^ i ≤ ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  by_cases hkM : k ≤ M
  · rw [sum_Icc_div_two_pow_eq hkM]
    have hnonneg : (0 : ℝ) ≤ ((M + 2 : ℕ) : ℝ) / (2 : ℝ) ^ M := by positivity
    linarith
  · have hemp : Finset.Icc (k + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

private theorem card_filter_mod_two_pow_lt {i s : ℕ} (his : i ≤ s) :
    (by classical exact ((Finset.range (2 ^ s)).filter fun c ↦ c % 2 ^ i < i).card) =
      i * 2 ^ (s - i) := by
  classical
  have hi_le : i ≤ 2 ^ i := Nat.lt_two_pow_self.le
  let S := Finset.range (2 ^ (s - i)) ×ˢ Finset.range i
  have hcard : S.card = ((Finset.range (2 ^ s)).filter fun c ↦ c % 2 ^ i < i).card := by
    refine Finset.card_bij (fun p _ ↦ p.1 * 2 ^ i + p.2) ?_ ?_ ?_
    · intro ⟨q, r⟩ hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_filter, Finset.mem_range]
      have hlt_s : q * 2 ^ i + r < 2 ^ s := by
        calc q * 2 ^ i + r < (q + 1) * 2 ^ i := by nlinarith
          _ ≤ 2 ^ (s - i) * 2 ^ i := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ s := by rw [← pow_add, show s - i + i = s by omega]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le hp.2 hi_le)]
      exact ⟨hlt_s, hp.2⟩
    · intro ⟨q₁, r₁⟩ hp₁ ⟨q₂, r₂⟩ hp₂ heq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
      have hmod_eq := congrArg (· % 2 ^ i) heq
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le hp₁.2 hi_le),
        Nat.mod_eq_of_lt (lt_of_lt_of_le hp₂.2 hi_le)] at hmod_eq
      subst hmod_eq
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos i) (Nat.add_right_cancel heq)) rfl
    · intro c hc
      rw [Finset.mem_filter, Finset.mem_range] at hc
      refine ⟨(c / 2 ^ i, c % 2 ^ i), ?_, by rw [mul_comm]; exact Nat.div_add_mod c (2 ^ i)⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range,
        Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i), ← pow_add, show s - i + i = s by omega]
      exact ⟨hc.1, hc.2⟩
  rw [← hcard, Finset.card_product, Finset.card_range, Finset.card_range, Nat.mul_comm]

theorem birkhoffAverage_shift_sub_tendsto_zero (T : OdometerSpace → OdometerSpace)
    (S : Set OdometerSpace) (K : ℕ) (x : OdometerSpace) :
    Tendsto (fun N : ℕ ↦
      birkhoffAverage ℝ T (S.indicator (1 : OdometerSpace → ℝ)) N ((T^[K]) x) -
        birkhoffAverage ℝ T (S.indicator (1 : OdometerSpace → ℝ)) N x) atTop (𝓝 0) := by
  let f : OdometerSpace → ℝ := S.indicator 1
  have hbound : ∀ᶠ N in atTop,
      |birkhoffAverage ℝ T f N ((T^[K]) x) - birkhoffAverage ℝ T f N x| ≤ (K : ℝ) / (N : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop K] with N hKN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum1 : ∑ i ∈ Finset.range N, f ((T^[i]) ((T^[K]) x)) =
        ∑ j ∈ Finset.Ico K (N + K), f ((T^[j]) x) := by
      rw [Finset.sum_congr rfl fun i _ ↦ by rw [← Function.iterate_add_apply]]
      refine Finset.sum_bij (fun i _ ↦ i + K)
        (fun i hi ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - K, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
          by have := Finset.mem_Ico.mp hj; omega⟩)
        (fun _ _ ↦ rfl)
    have hsplit_left := Finset.sum_range_add_sum_Ico (fun j ↦ f ((T^[j]) x)) (by omega : K ≤ N + K)
    have hsplit_right := Finset.sum_range_add_sum_Ico (fun j ↦ f ((T^[j]) x)) (by omega : N ≤ N + K)
    have hdiff : ∑ i ∈ Finset.range N, f ((T^[i]) ((T^[K]) x)) -
        ∑ i ∈ Finset.range N, f ((T^[i]) x) =
        ∑ j ∈ Finset.Ico N (N + K), f ((T^[j]) x) - ∑ j ∈ Finset.range K, f ((T^[j]) x) := by
      linarith
    have hnonneg1 : 0 ≤ ∑ j ∈ Finset.Ico N (N + K), f ((T^[j]) x) :=
      Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hnonneg2 : 0 ≤ ∑ j ∈ Finset.range K, f ((T^[j]) x) :=
      Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hle1 : ∑ j ∈ Finset.Ico N (N + K), f ((T^[j]) x) ≤ (K : ℝ) := by
      calc ∑ j ∈ Finset.Ico N (N + K), f ((T^[j]) x)
          ≤ ∑ _j ∈ Finset.Ico N (N + K), (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
        _ = (K : ℝ) := by simp
    have hle2 : ∑ j ∈ Finset.range K, f ((T^[j]) x) ≤ (K : ℝ) := by
      calc ∑ j ∈ Finset.range K, f ((T^[j]) x)
          ≤ ∑ _j ∈ Finset.range K, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
        _ = (K : ℝ) := by simp
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, ← div_eq_inv_mul, ← sub_div, hdiff,
      abs_div, Nat.abs_cast]
    rw [div_le_div_iff_of_pos_right hN_pos, abs_le]
    constructor <;> linarith
  have hzero : Tendsto (fun N : ℕ ↦ (K : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [hbound] with N hN
  simpa [Real.norm_eq_abs] using hN

private theorem liminf_birkhoffAverage_errorSet_le_of_adapted {x : OdometerSpace}
    (hxA : x ∈ odometerTarget) (hx_prev : odometerMap.symm x ∉ odometerTarget)
    (hnot_right : ∀ i : ℕ, 0 < i → ∃ m ≥ i, codingMap x m = false)
    {k : ℕ} (hk : 5 ≤ k) :
    Filter.liminf
      (fun N : ℕ ↦ birkhoffAverage ℝ odometerMap
        (Set.indicator (odometerError k) (1 : OdometerSpace → ℝ)) N x) atTop ≤
      ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  have hne_allZero : ∀ n : ℕ, (odometerMap^[n]) x ≠ allZero := by
    intro n heq
    obtain ⟨m, hm, hfalse⟩ := hnot_right (n + 1) (by omega)
    rw [codingMap_apply_nat, codingBit_eq_false_iff] at hfalse
    apply hfalse
    let r := m - n
    refine Set.mem_iUnion₂.mpr ⟨r + 5, by omega, mem_odometerBlock_iff.mpr ⟨r, by omega, ?_⟩⟩
    have hm_eq : m = r + n := by omega
    rw [hm_eq, Function.iterate_add_apply, heq, odometerMap_symm_iterate_iterate]
    exact mem_zeroCyl_iff.mpr fun _ _ ↦ rfl
  let sAt : ℕ → ℕ := fun n ↦ (leadingZeros ((odometerMap^[n]) x)).toNat
  have hsAt_spec : ∀ n : ℕ,
      (odometerMap^[n]) x ∈ zeroCyl (sAt n) ∧ ((odometerMap^[n]) x) (sAt n) = true := fun n ↦
    leadingZeros_eq_coe_iff.mp
      (ENat.natCast_toNat fun htop ↦ hne_allZero n (leadingZeros_eq_top_iff.mp htop)).symm
  have hsAt_ge_of_zeroCyl : ∀ {n m : ℕ}, (odometerMap^[n]) x ∈ zeroCyl m → m ≤ sAt n := by
    intro n m hcyl
    by_contra hlt; push Not at hlt
    have hfalse := mem_zeroCyl_iff.mp hcyl (sAt n) hlt
    rw [(hsAt_spec n).2] at hfalse; simp at hfalse
  have hx0_zeroCyl5 : x ∈ zeroCyl 5 := by
    obtain ⟨i, hi5, hblock⟩ := Set.mem_iUnion₂.mp hxA
    obtain ⟨j, hj, hcyl⟩ := mem_odometerBlock_iff.mp hblock
    by_cases hj0 : j = 0
    · subst hj0; simpa using zeroCyl_anti hi5 hcyl
    · exfalso; apply hx_prev
      refine Set.mem_iUnion₂.mpr ⟨i, hi5, mem_odometerBlock_iff.mpr ⟨j - 1, by omega, ?_⟩⟩
      rwa [← Function.iterate_succ_apply, show (j - 1).succ = j by omega]
  let nSeq : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ prev + 2 ^ (sAt prev)
  let sSeq : ℕ → ℕ := fun p ↦ sAt (nSeq p)
  have hnSeq_zero : nSeq 0 = 0 := rfl
  have hnSeq_succ : ∀ p : ℕ, nSeq (p + 1) = nSeq p + 2 ^ (sSeq p) := fun _ ↦ rfl
  have hsSeq_step : ∀ p : ℕ, (odometerMap^[nSeq (p + 1)]) x ∈ zeroCyl (sSeq p + 1) := by
    intro p
    rw [hnSeq_succ, add_comm (nSeq p) (2 ^ (sSeq p)), Function.iterate_add_apply,
      iterate_mem_zeroCyl_iff_mod, PiNat.binaryPrefixVal_succ,
      mem_zeroCyl_iff_binaryPrefixVal_eq_zero.mp (hsAt_spec (nSeq p)).1, (hsAt_spec (nSeq p)).2]
    simp only [zero_add, Bool.cond_true, one_mul, pow_succ']
    rw [show 2 ^ sSeq p + 2 ^ sSeq p = 2 * 2 ^ sSeq p by ring, Nat.mod_self]
  have hsSeq_mono : ∀ p : ℕ, sSeq p + 1 ≤ sSeq (p + 1) := fun p ↦
    hsAt_ge_of_zeroCyl (hsSeq_step p)
  have hsSeq_ge : ∀ p : ℕ, p + 5 ≤ sSeq p := by
    intro p; induction p with
    | zero => simpa [sSeq, nSeq] using hsAt_ge_of_zeroCyl (n := 0) hx0_zeroCyl5
    | succ p ih => have := hsSeq_mono p; omega
  have hclaim1 : ∀ (p i : ℕ), nSeq p ≤ i → i < nSeq (p + 1) →
      (odometerMap^[i]) x ∉ zeroCyl (sSeq p + 1) := by
    intro p i hlo hhi hcyl
    rw [show i = (i - nSeq p) + nSeq p by omega, Function.iterate_add_apply,
      iterate_mem_zeroCyl_iff_mod, PiNat.binaryPrefixVal_succ,
      mem_zeroCyl_iff_binaryPrefixVal_eq_zero.mp (hsAt_spec (nSeq p)).1,
      (hsAt_spec (nSeq p)).2] at hcyl
    simp only [zero_add, Bool.cond_true, one_mul, pow_succ'] at hcyl
    have hhi' : i < nSeq p + 2 ^ sSeq p := by rwa [← hnSeq_succ]
    have hsum_pos : 0 < 2 ^ sSeq p + (i - nSeq p) := by have := Nat.two_pow_pos (sSeq p); omega
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ sSeq p + (i - nSeq p) < 2 * 2 ^ sSeq p)] at hcyl
    omega
  have hclaim2 : ∀ (p i : ℕ), i < nSeq p → sAt i < nSeq p - i := by
    intro p i hip
    have hex_r : ∃ r < p, nSeq r ≤ i ∧ i < nSeq (r + 1) := by
      induction p with
      | zero => omega
      | succ p ih =>
        rcases lt_or_ge i (nSeq p) with hlt_p | hge_p
        · obtain ⟨r, hrp, h1, h2⟩ := ih hlt_p; exact ⟨r, by omega, h1, h2⟩
        · exact ⟨p, Nat.lt_succ_self p, hge_p, hip⟩
    obtain ⟨r, hrp, hri_lo, hri_hi⟩ := hex_r
    have hsAt_le_sr : sAt i ≤ sSeq r := by
      by_contra hgt; push Not at hgt
      exact hclaim1 r i hri_lo hri_hi (zeroCyl_anti (by omega) (hsAt_spec i).1)
    have hsr_lt_sp : sSeq r < sSeq p := by
      have hdiff : ∀ d : ℕ, sSeq r + d ≤ sSeq (r + d) := by
        intro d; induction d with
        | zero => simp
        | succ d ihd =>
          rw [show r + (d + 1) = r + d + 1 by omega]
          have := hsSeq_mono (r + d)
          omega
      have h1 := hdiff (p - r); rw [show r + (p - r) = p by omega] at h1; omega
    have hnp_cyl : (odometerMap^[nSeq p]) x ∈ zeroCyl (sAt i) :=
      zeroCyl_anti (lt_of_le_of_lt hsAt_le_sr hsr_lt_sp).le (hsAt_spec (nSeq p)).1
    rw [show (odometerMap^[nSeq p]) x = (odometerMap^[nSeq p - i]) ((odometerMap^[i]) x) by
        rw [← Function.iterate_add_apply, show nSeq p - i + i = nSeq p by omega],
      iterate_mem_zeroCyl_iff_mod, mem_zeroCyl_iff_binaryPrefixVal_eq_zero.mp (hsAt_spec i).1,
      zero_add] at hnp_cyl
    exact lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hnp_cyl))
  have hclaim3 : ∀ (p q : ℕ), nSeq p ≤ q → q < nSeq (p + 1) →
      (odometerMap^[q]) x ∉ odometerError (sSeq p) := by
    intro p q hlo hhi herr
    obtain ⟨m, hm_gt, hblock⟩ := Set.mem_iUnion₂.mp herr
    obtain ⟨j, hjm, hcyl⟩ := mem_odometerBlock_iff.mp hblock
    have hsp5 : 5 ≤ sSeq p := by have := hsSeq_ge p; omega
    have hj_le_q : j ≤ q := by
      by_contra hgt; push Not at hgt
      apply hx_prev
      refine Set.mem_iUnion₂.mpr ⟨m, by omega, mem_odometerBlock_iff.mpr ⟨j - q - 1, by omega, ?_⟩⟩
      rw [← Function.iterate_succ_apply, show (j - q - 1).succ = j - q by omega]
      have hstep : (odometerMap.symm^[j]) ((odometerMap^[q]) x) = (odometerMap.symm^[j - q]) x := by
        conv_lhs => rw [show j = (j - q) + q by omega, Function.iterate_add_apply,
          odometerMap_symm_iterate_iterate]
      rwa [← hstep]
    have hqj_cyl : (odometerMap^[q - j]) x ∈ zeroCyl m := by
      have hstep : (odometerMap.symm^[j]) ((odometerMap^[q]) x) = (odometerMap^[q - j]) x := by
        conv_lhs => rw [show q = j + (q - j) by omega, Function.iterate_add_apply,
          odometerMap_symm_iterate_iterate]
      rwa [← hstep]
    rcases lt_or_ge (q - j) (nSeq p) with hqj_lt | hqj_ge
    · have h1 := hclaim2 p (q - j) hqj_lt; have h2 := hsAt_ge_of_zeroCyl hqj_cyl; omega
    · have hq_lt : q < nSeq p + 2 ^ sSeq p := by rwa [← hnSeq_succ]
      exact hclaim1 p (q - j) hqj_ge (by rw [hnSeq_succ]; omega) (zeroCyl_anti (by omega) hqj_cyl)
  let hk_bound : ℝ := ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k
  have hpiece : ∀ p : ℕ,
      ∑ c ∈ Finset.range (2 ^ sSeq p),
        (odometerError k).indicator (1 : OdometerSpace → ℝ) ((odometerMap^[nSeq p + c]) x) ≤
      (2 : ℝ) ^ sSeq p * hk_bound := by
    intro p
    by_cases hsp_le : sSeq p ≤ k
    · have hzero : ∑ c ∈ Finset.range (2 ^ sSeq p),
          (odometerError k).indicator (1 : OdometerSpace → ℝ)
            ((odometerMap^[nSeq p + c]) x) = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hc_lt := Finset.mem_range.mp hc
        simp [Set.indicator_of_notMem fun hmem ↦
          hclaim3 p (nSeq p + c) (by omega) (by rw [hnSeq_succ]; omega)
            (odometerError_anti hsp_le hmem)]
      rw [hzero]; positivity
    · push Not at hsp_le
      have hpt : ∀ c ∈ Finset.range (2 ^ sSeq p),
          (odometerError k).indicator (1 : OdometerSpace → ℝ) ((odometerMap^[nSeq p + c]) x) ≤
            ∑ i ∈ Finset.Icc (k + 1) (sSeq p), if c % 2 ^ i < i then (1 : ℝ) else 0 := by
        intro c hc
        have hc_lt := Finset.mem_range.mp hc
        by_cases hmem : (odometerMap^[nSeq p + c]) x ∈ odometerError k
        · rw [Set.indicator_of_mem hmem, Pi.one_apply]
          have hnot_sp := hclaim3 p (nSeq p + c) (by omega) (by rw [hnSeq_succ]; omega)
          obtain ⟨i, hik, hblock⟩ := Set.mem_iUnion₂.mp hmem
          have hi_le : i ≤ sSeq p := by
            by_contra hgt; push Not at hgt
            exact hnot_sp (Set.mem_iUnion₂.mpr ⟨i, by omega, hblock⟩)
          have hc_mod : c % 2 ^ i < i := by
            rw [odometerBlock_mem_iff_binaryPrefixVal, add_comm (nSeq p) c,
              Function.iterate_add_apply] at hblock
            have hmod := PiNat.binaryPrefixVal_odometer_iterate_mod i c ((odometerMap^[nSeq p]) x)
            change PiNat.binaryPrefixVal i ((odometerMap^[c]) ((odometerMap^[nSeq p]) x)) % 2 ^ i =
              (PiNat.binaryPrefixVal i ((odometerMap^[nSeq p]) x) + c) % 2 ^ i at hmod
            rw [Nat.mod_eq_of_lt (PiNat.binaryPrefixVal_lt i _),
              mem_zeroCyl_iff_binaryPrefixVal_eq_zero.mp
                (zeroCyl_anti hi_le (hsAt_spec (nSeq p)).1), zero_add] at hmod
            rwa [← hmod]
          calc (1 : ℝ) = if c % 2 ^ i < i then (1 : ℝ) else 0 := by simp [hc_mod]
            _ ≤ ∑ m ∈ Finset.Icc (k + 1) (sSeq p), if c % 2 ^ m < m then (1 : ℝ) else 0 :=
                Finset.single_le_sum (f := fun m ↦ if c % 2 ^ m < m then (1 : ℝ) else 0)
                  (fun _ _ ↦ by split_ifs <;> norm_num)
                  (Finset.mem_Icc.mpr ⟨by omega, hi_le⟩)
        · rw [Set.indicator_of_notMem hmem]
          exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      calc ∑ c ∈ Finset.range (2 ^ sSeq p),
            (odometerError k).indicator (1 : OdometerSpace → ℝ) ((odometerMap^[nSeq p + c]) x)
          ≤ ∑ c ∈ Finset.range (2 ^ sSeq p),
              ∑ i ∈ Finset.Icc (k + 1) (sSeq p), if c % 2 ^ i < i then (1 : ℝ) else 0 :=
            Finset.sum_le_sum hpt
        _ = ∑ i ∈ Finset.Icc (k + 1) (sSeq p),
              (((Finset.range (2 ^ sSeq p)).filter fun c ↦ c % 2 ^ i < i).card : ℝ) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_boole]
        _ = ∑ i ∈ Finset.Icc (k + 1) (sSeq p), ((i * 2 ^ (sSeq p - i) : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [card_filter_mod_two_pow_lt (Finset.mem_Icc.mp hi).2]
        _ = (2 : ℝ) ^ sSeq p * ∑ i ∈ Finset.Icc (k + 1) (sSeq p), (i : ℝ) / (2 : ℝ) ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have his := (Finset.mem_Icc.mp hi).2
            have hpow_eq : (2 : ℝ) ^ sSeq p = (2 : ℝ) ^ (sSeq p - i) * (2 : ℝ) ^ i := by
              rw [← pow_add, show sSeq p - i + i = sSeq p by omega]
            push_cast
            rw [hpow_eq]
            have h2i : (2 : ℝ) ^ i ≠ 0 := by positivity
            field_simp
        _ ≤ (2 : ℝ) ^ sSeq p * hk_bound :=
            mul_le_mul_of_nonneg_left (sum_Icc_div_two_pow_le k (sSeq p)) (by positivity)
  have hprefix_sum : ∀ p : ℕ,
      ∑ i ∈ Finset.range (nSeq p),
        (odometerError k).indicator (1 : OdometerSpace → ℝ) ((odometerMap^[i]) x) ≤
      Nat.cast (nSeq p) * hk_bound := by
    intro p; induction p with
    | zero =>
      rw [hnSeq_zero]
      simp
    | succ p ih =>
      calc ∑ i ∈ Finset.range (nSeq (p + 1)),
            (odometerError k).indicator (1 : OdometerSpace → ℝ) ((odometerMap^[i]) x)
          = (∑ i ∈ Finset.range (nSeq p),
              (odometerError k).indicator (1 : OdometerSpace → ℝ) ((odometerMap^[i]) x)) +
            ∑ c ∈ Finset.range (2 ^ sSeq p),
              (odometerError k).indicator (1 : OdometerSpace → ℝ)
                ((odometerMap^[nSeq p + c]) x) := by
            rw [hnSeq_succ, Finset.sum_range_add]
        _ ≤ Nat.cast (nSeq p) * hk_bound + (2 : ℝ) ^ sSeq p * hk_bound :=
            add_le_add ih (hpiece p)
        _ = Nat.cast (nSeq (p + 1)) * hk_bound := by
            rw [hnSeq_succ, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; ring
  have hnSeq_strictMono : StrictMono nSeq :=
    strictMono_nat_of_lt_succ fun p ↦ by rw [hnSeq_succ]; have := Nat.two_pow_pos (sSeq p); omega
  refine Filter.liminf_le_of_frequently_le ?_ (Filter.isBoundedUnder_of ⟨0, fun N ↦ ?_⟩)
  · rw [Filter.frequently_atTop]
    intro N₀
    obtain ⟨p, hp⟩ := hnSeq_strictMono.tendsto_atTop.eventually_ge_atTop (max N₀ 1) |>.exists
    have hp1 : 1 ≤ p := by
      by_contra hp0; have hpz : p = 0 := by omega
      subst hpz; have hmax := le_trans (le_max_right N₀ 1) hp; simp [hnSeq_zero] at hmax
    have hnp_pos : 0 < nSeq p := lt_of_lt_of_le
      (by
        change 0 < nSeq (0 + 1)
        rw [hnSeq_succ, hnSeq_zero, zero_add]
        exact Nat.two_pow_pos _)
      (hnSeq_strictMono.monotone hp1)
    refine ⟨nSeq p, le_trans (le_max_left _ _) hp, ?_⟩
    calc birkhoffAverage ℝ odometerMap
          (Set.indicator (odometerError k) (1 : OdometerSpace → ℝ)) (nSeq p) x
        = (∑ i ∈ Finset.range (nSeq p),
            (odometerError k).indicator (1 : OdometerSpace → ℝ) ((odometerMap^[i]) x)) /
            Nat.cast (nSeq p) := by
          simp [birkhoffAverage, birkhoffSum, div_eq_inv_mul]
      _ ≤ (Nat.cast (nSeq p) * hk_bound) / Nat.cast (nSeq p) :=
          div_le_div_of_nonneg_right (hprefix_sum p) (Nat.cast_nonneg _)
      _ = hk_bound := mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hnp_pos).ne'
  · simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- **Lemma 4.2 (`\label{5.1}`)**: Let $y = \Phi(x)$ be a forward and backward generic point of an
ergodic measure $\mu' \ne \delta_o$ on $(Y, \sigma)$. For every $k \ge 5$,
$\liminf_{N \to \infty} \frac{1}{N} \sum_{i=0}^{N-1} \mathbf{1}_{E_k}(T^i x) \le
\frac{k+2}{2^k}$. -/
theorem liminf_birkhoffAverage_errorSet_le {η : Measure FullShiftSpace}
    [IsProbabilityMeasure η] (hmp : MeasurePreserving fullShiftMap η η)
    (hne : η ≠ Measure.dirac allBeta)
    {x : OdometerSpace} (hyY : codingMap x ∈ subshiftY.carrier)
    (hgen : IsForwardBackwardGeneric fullShiftMap η (codingMap x))
    {k : ℕ} (hk : 5 ≤ k) :
    Filter.liminf
      (fun N : ℕ ↦ birkhoffAverage ℝ odometerMap
        (Set.indicator (odometerError k) (1 : OdometerSpace → ℝ)) N x) atTop ≤
      ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  have hnot_right : ∀ i : ℕ, 0 < i → ∃ m ≥ i, codingMap x m = false := by
    intro i hi
    by_contra hall_true; push Not at hall_true
    refine hne (eq_dirac_allBeta_of_eventually_allBeta hmp hgen.1 fun m ↦ ⟨i, fun r hr j _ ↦ ?_⟩)
    simp only [List.getElem_replicate, fullShiftMap_iterate_apply]
    cases hval : codingMap x ((j : ℤ) + (r : ℤ)) with
    | true => rfl
    | false =>
      rw [show (j : ℤ) + (r : ℤ) = (((j + r : ℕ) : ℤ)) by omega] at hval
      exact False.elim (hall_true (j + r) (by omega) hval)
  obtain ⟨K, hKm1, hK5⟩ := exists_shift_mem_cyl_alpha_beta_pow le_rfl hyY hnot_right
  let x₀ := (odometerMap^[K]) x
  have hcod_x₀ : codingMap x₀ = (fullShiftMap^[K]) (codingMap x) := by
    clear hKm1 hK5; induction K with
    | zero => simp [x₀]
    | succ K ih => simp only [x₀, Function.iterate_succ_apply']; rw [← fullShiftMap_codingMap, ih]
  have hx₀A : x₀ ∈ odometerTarget := by
    have h0 := hK5 0 (by omega)
    rw [← hcod_x₀, codingMap_apply, Int.ofNat_zero, zpow_zero, codingBit_eq_true_iff] at h0
    exact h0
  have hx₀_prev : odometerMap.symm x₀ ∉ odometerTarget := by
    have hm1 := hKm1
    rw [← hcod_x₀, codingMap_apply, show (-1 : ℤ) = -((1 : ℕ) : ℤ) by rfl,
      ← codingMap_apply, codingMap_apply_neg_nat, codingBit_eq_false_iff] at hm1
    simpa using hm1
  have hnot_right₀ : ∀ i : ℕ, 0 < i → ∃ m ≥ i, codingMap x₀ m = false := by
    intro i hi
    obtain ⟨m, hm, hfalse⟩ := hnot_right (i + K) (by omega)
    refine ⟨m - K, by omega, ?_⟩
    rw [hcod_x₀, fullShiftMap_iterate_apply,
      show ((m - K : ℕ) : ℤ) + (K : ℤ) = (m : ℤ) by omega]
    exact hfalse
  have hadapted := liminf_birkhoffAverage_errorSet_le_of_adapted hx₀A hx₀_prev hnot_right₀ hk
  let u : ℕ → ℝ := fun N ↦ birkhoffAverage ℝ odometerMap
    (Set.indicator (odometerError k) (1 : OdometerSpace → ℝ)) N x
  let v : ℕ → ℝ := fun N ↦ birkhoffAverage ℝ odometerMap
    (Set.indicator (odometerError k) (1 : OdometerSpace → ℝ)) N x₀
  have hdiff_lim : Tendsto (fun N ↦ v N - u N) atTop (𝓝 0) :=
    birkhoffAverage_shift_sub_tendsto_zero odometerMap (odometerError k) K x
  have hu_bdd : atTop.IsBoundedUnder (· ≥ ·) u :=
    Filter.isBoundedUnder_of ⟨0, fun N ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)⟩
  have hv_bdd : atTop.IsBoundedUnder (· ≤ ·) v :=
    Filter.isBoundedUnder_of ⟨1, fun N ↦ by
      rcases eq_or_ne N 0 with rfl | hN0
      · simp [v, birkhoffAverage_zero]
      · simp only [v, birkhoffAverage, birkhoffSum, smul_eq_mul, ← div_eq_inv_mul]
        rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))]
        calc ∑ i ∈ Finset.range N, (odometerError k).indicator (1 : OdometerSpace → ℝ)
                ((odometerMap^[i]) x₀)
            ≤ ∑ _i ∈ Finset.range N, (1 : ℝ) :=
                Finset.sum_le_sum fun i _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
          _ = (N : ℝ) := by simp⟩
  have hv_cobdd : atTop.IsCoboundedUnder (· ≥ ·) v := hv_bdd.isCoboundedUnder_ge
  have hliminf_le : Filter.liminf u atTop ≤ Filter.liminf v atTop := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hfreq_v : ∃ᶠ N in atTop, v N < Filter.liminf v atTop + ε / 2 :=
      Filter.frequently_lt_of_liminf_lt hv_cobdd
        (by linarith : Filter.liminf v atTop < Filter.liminf v atTop + ε / 2)
    have hev_diff : ∀ᶠ N in atTop, u N ≤ v N + ε / 2 := by
      filter_upwards [(tendsto_order.mp hdiff_lim).1 (-(ε / 2)) (by linarith)] with N hN
      linarith
    refine Filter.liminf_le_of_frequently_le ?_ hu_bdd
    exact (hfreq_v.and_eventually hev_diff).mono fun N ⟨hvN, huvN⟩ ↦ by linarith
  exact hliminf_le.trans hadapted

end Papers.arxiv_2601_19058
