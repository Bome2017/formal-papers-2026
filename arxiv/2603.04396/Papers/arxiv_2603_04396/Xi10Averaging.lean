module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Abelian-normal decimal
   expansions", arXiv:2603.04396 (v2), https://arxiv.org/abs/2603.04396. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04396.Xi10Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Properness, Greedy Digits, Normal Averaging, and Parity Splits for `Ξ₁₀`

Analytic, digit-expansion, and Cesàro-averaging foundations for Section 2 of John M. Campbell,
*Abelian-normal decimal expansions* (`arXiv:2603.04396v2`, `PureAbelianV446.tex`, lines 171–181,
247–260, and 311–321), inside `namespace Papers.arxiv_2603_04396` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Properness and greedy digits of `Ξ₁₀` (`\eqref{defineXi10}`)**: `isProperDigits_xi10Digits`,
   `xi10Const_pos`, `xi10Const_lt_one`, `xi10Const_mem_Ico`, `digits_xi10Const`,
   `digits_fract_xi10Const`, and the `24`-digit prefix `infPrefix_xi10Digits_twentyFour`.
2. **Normal window averaging (`\eqref{normalaveraging}`)**: `tendsto_sum_div_of_isNormalWordSeq`
   and its specialization `tendsto_c100Digits_window_avg` to `c100Digits`.
3. **Even/odd starting-position index split and density (`\eqref{dividebyn}`)**:
   `sum_range_split_even_odd`, `tendsto_evenStartCount_div_two`, `tendsto_oddStartCount_div_two`,
   `tendsto_evenOdd_avg_split`, `tendsto_evenOdd_weighted_avg`, and
   `tendsto_sum_range_sub_of_evenOdd`.
-/

public section

namespace Papers.arxiv_2603_04396

open List Real PaperLib

/-! ### 1. Properness, Greedy Digits, and 24-Digit Prefix of `Ξ₁₀` -/

section Xi10ProperDigits

/-- `xi10Digits` is a proper base-`10` digit sequence (infinitely many digits `< 9`). -/
theorem isProperDigits_xi10Digits : Real.IsProperDigits xi10Digits := by
  rw [Real.isProperDigits_iff]
  intro N
  obtain ⟨i, hi, hc⟩ := (Real.isProperDigits_iff.mp isProperDigits_c100Digits) N
  have hne99 : c100Digits i ≠ 99 := by
    intro heq
    have hval : (c100Digits i : ℕ) = 99 := congrArg Fin.val heq
    omega
  have hnot99 : ¬ (phi1 (c100Digits i) = 9 ∧ phi2 (c100Digits i) = 9) :=
    mt (phi1_eq_nine_and_phi2_eq_nine_iff (c100Digits i)).mp hne99
  by_cases h1 : phi1 (c100Digits i) = 9
  · have h2 : phi2 (c100Digits i) ≠ 9 := fun h ↦ hnot99 ⟨h1, h⟩
    refine ⟨2 * i + 1, by omega, ?_⟩
    rw [xi10Digits_two_mul_add_one]
    have hval : (phi2 (c100Digits i) : ℕ) ≠ 9 := fun hv ↦ h2 (Fin.ext hv)
    omega
  · refine ⟨2 * i, by omega, ?_⟩
    rw [xi10Digits_two_mul]
    have hval : (phi1 (c100Digits i) : ℕ) ≠ 9 := fun hv ↦ h1 (Fin.ext hv)
    omega

/-- `xi10Const` is strictly positive. -/
theorem xi10Const_pos : 0 < xi10Const := by
  rw [xi10Const_def]
  refine lt_of_le_of_ne (Real.ofDigits_nonneg xi10Digits) fun h ↦ ?_
  have h1 := (Real.ofDigits_eq_zero_iff.mp h.symm) 1
  have hx1 : (xi10Digits 1 : ℕ) = 1 := by decide
  omega

/-- `xi10Const` is strictly less than `1`. -/
theorem xi10Const_lt_one : xi10Const < 1 :=
  (isProperDigits_xi10Digits.ofDigits_mem_Ico (by decide)).2

/-- `xi10Const` lies in the half-open unit interval `[0, 1)`. -/
theorem xi10Const_mem_Ico : xi10Const ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨xi10Const_pos.le, xi10Const_lt_one⟩

/-- Greedy base-`10` digits of `xi10Const` recover `xi10Digits`. -/
theorem digits_xi10Const : Real.digits xi10Const 10 = xi10Digits :=
  Real.digits_ofDigits_of_isProperDigits (by decide) isProperDigits_xi10Digits

/-- Greedy base-`10` digits of `Int.fract xi10Const` recover `xi10Digits`. -/
@[simp]
theorem digits_fract_xi10Const : Real.digits (Int.fract xi10Const) 10 = xi10Digits := by
  rw [Int.fract_eq_self.mpr xi10Const_mem_Ico, digits_xi10Const]

/-- The first `24` post-decimal base-`10` digits of `Ξ₁₀` (`\eqref{defineXi10}`). -/
theorem infPrefix_xi10Digits_twentyFour :
    List.infPrefix xi10Digits 24 =
      [0, 1, 2, 0, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 1, 1, 1, 1, 2] := by
  decide

end Xi10ProperDigits

/-! ### 2. Normal Window Averaging (`\eqref{normalaveraging}`) -/

section NormalAveraging

/-- Cesàro window-averaging lemma for any normal word sequence (`\eqref{normalaveraging}`):
averaging any observable `F : (Fin s → Fin b) → ℝ` over length-`s` sliding windows of a
base-`b` normal sequence `x` converges to the uniform average over all `b ^ s` words. -/
theorem tendsto_sum_div_of_isNormalWordSeq {b : ℕ} {x : ℕ → Fin b}
    (hx : Nat.IsNormalWordSeq x) (s : ℕ) (hs : 1 ≤ s) (F : (Fin s → Fin b) → ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, F (fun t : Fin s ↦ x (i + (t : ℕ))))
      Filter.atTop (nhds ((1 / (b : ℝ) ^ s) * ∑ u : Fin s → Fin b, F u)) := by
  have hrewrite :
      (fun N : ℕ ↦
        (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, F (fun t : Fin s ↦ x (i + (t : ℕ)))) =
      fun N : ℕ ↦
        ∑ u : Fin s → Fin b, ((Nat.subwordCount x u N : ℝ) / (N : ℝ)) * F u := by
    ext N
    have hfib :
        ∑ i ∈ Finset.range N, F (fun t : Fin s ↦ x (i + (t : ℕ))) =
          ∑ u ∈ (Finset.univ : Finset (Fin s → Fin b)),
            ∑ i ∈ (Finset.range N).filter (fun i ↦ (fun t : Fin s ↦ x (i + (t : ℕ))) = u),
              F (fun t : Fin s ↦ x (i + (t : ℕ))) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hinner :
        ∑ i ∈ (Finset.range N).filter (fun i ↦ (fun t : Fin s ↦ x (i + (t : ℕ))) = u),
            F (fun t : Fin s ↦ x (i + (t : ℕ))) =
          (Nat.subwordCount x u N : ℝ) * F u := by
      have hcongr :
          ∑ i ∈ (Finset.range N).filter (fun i ↦ (fun t : Fin s ↦ x (i + (t : ℕ))) = u),
              F (fun t : Fin s ↦ x (i + (t : ℕ))) =
            ∑ _i ∈ (Finset.range N).filter (fun i ↦ (fun t : Fin s ↦ x (i + (t : ℕ))) = u),
              F u :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, Nat.subwordCount_def]
      simp only [funext_iff]
    rw [hinner]
    ring
  rw [hrewrite, Finset.mul_sum]
  refine tendsto_finsetSum Finset.univ fun u _ ↦ ?_
  have hu := (Nat.isNormalWordSeq_iff x).mp hx s hs u
  have hu' :
      Filter.Tendsto (fun N : ℕ ↦ (Nat.subwordCount x u N : ℝ) / (N : ℝ))
        Filter.atTop (nhds (1 / (b : ℝ) ^ s)) := by
    simpa only [one_div, inv_pow] using hu
  exact hu'.mul_const (F u)

/-- Specialization of the normal window-averaging lemma (`\eqref{normalaveraging}`) to the
base-`100` Champernowne digit stream `c100Digits`. -/
theorem tendsto_c100Digits_window_avg (s : ℕ) (hs : 1 ≤ s) (F : (Fin s → Fin 100) → ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, F (fun t : Fin s ↦ c100Digits (i + (t : ℕ))))
      Filter.atTop (nhds ((1 / (100 : ℝ) ^ s) * ∑ u : Fin s → Fin 100, F u)) := by
  simpa using tendsto_sum_div_of_isNormalWordSeq isNormalWordSeq_c100Digits s hs F

end NormalAveraging

/-! ### 3. Even/Odd Starting-Position Index Split and Density (`\eqref{dividebyn}`) -/

section ParitySplit

/-- Splitting a finite sum over `Finset.range K` into even indices `2 * i` (`(K + 1) / 2` terms)
and odd indices `2 * i + 1` (`K / 2` terms). -/
theorem sum_range_split_even_odd (K : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range K, f j =
      (∑ i ∈ Finset.range ((K + 1) / 2), f (2 * i)) +
        (∑ i ∈ Finset.range (K / 2), f (2 * i + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd K with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h1 : (r + r + 1 + 1) / 2 = r + 1 := by omega
      have h2 : (r + r + 1) / 2 = r := by omega
      have h3 : (r + r) / 2 = r := by omega
      have h4 : r + r = 2 * r := by omega
      rw [h1, h2, h3, h4, Finset.sum_range_succ]
      ring
    · have h1 : (2 * r + 1 + 1 + 1) / 2 = r + 1 := by omega
      have h2 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
      have h3 : (2 * r + 1) / 2 = r := by omega
      rw [h1, h2, h3, add_assoc, ← Finset.sum_range_succ (fun i ↦ f (2 * i + 1)) r]

private lemma tendsto_add_sub_div_two_div_nat (a b : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (((n + a - b) / 2 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
  have hlow :
      Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + ((a : ℝ) - (b : ℝ) - 1) / (2 * (n : ℝ)))
        Filter.atTop (nhds (1 / 2)) := by
    have hzero :
        Filter.Tendsto (fun n : ℕ ↦ ((a : ℝ) - (b : ℝ) - 1) / (2 * (n : ℝ)))
          Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop (by norm_num) (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa using tendsto_const_nhds.add hzero
  have hhigh :
      Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + ((a : ℝ) - (b : ℝ)) / (2 * (n : ℝ)))
        Filter.atTop (nhds (1 / 2)) := by
    have hzero :
        Filter.Tendsto (fun n : ℕ ↦ ((a : ℝ) - (b : ℝ)) / (2 * (n : ℝ)))
          Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop (by norm_num) (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa using tendsto_const_nhds.add hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (b + 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : ((n + a - b : ℕ) : ℝ) = (n : ℝ) + (a : ℝ) - (b : ℝ) := by
      have hle : b ≤ n + a := by omega
      rw [Nat.cast_sub hle, Nat.cast_add]
    have hdiv_ge : ((n + a - b : ℕ) : ℝ) - 1 ≤ 2 * (((n + a - b) / 2 : ℕ) : ℝ) := by
      have hnat : n + a - b ≤ 2 * ((n + a - b) / 2) + 1 := by omega
      have hcast : ((n + a - b : ℕ) : ℝ) ≤ 2 * (((n + a - b) / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hnat
      linarith
    have h1 :
        (1 / 2 : ℝ) + ((a : ℝ) - (b : ℝ) - 1) / (2 * (n : ℝ)) =
          (((n + a - b : ℕ) : ℝ) - 1) / (2 * (n : ℝ)) := by
      rw [hsub]
      field_simp
      ring
    rw [h1, div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop (b + 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : ((n + a - b : ℕ) : ℝ) = (n : ℝ) + (a : ℝ) - (b : ℝ) := by
      have hle : b ≤ n + a := by omega
      rw [Nat.cast_sub hle, Nat.cast_add]
    have hdiv_le : 2 * (((n + a - b) / 2 : ℕ) : ℝ) ≤ ((n + a - b : ℕ) : ℝ) := by
      have hnat : 2 * ((n + a - b) / 2) ≤ n + a - b := by omega
      exact_mod_cast hnat
    have h1 :
        (1 / 2 : ℝ) + ((a : ℝ) - (b : ℝ)) / (2 * (n : ℝ)) =
          ((n + a - b : ℕ) : ℝ) / (2 * (n : ℝ)) := by
      rw [hsub]
      field_simp
      ring
    rw [h1, div_le_div_iff₀ hn_pos (by positivity)]
    nlinarith

/-- Density of even `0`-based starting positions (`\lceil (n - m + 1) / 2 \rceil / n → 1 / 2`,
`\eqref{dividebyn}`). -/
theorem tendsto_evenStartCount_div_two (m : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (((n + 1 - m + 1) / 2 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
  refine (tendsto_add_sub_div_two_div_nat 2 m).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop m] with n hn
  rw [show n + 2 - m = n + 1 - m + 1 by omega]

/-- Density of odd `0`-based starting positions (`\lfloor (n - m + 1) / 2 \rfloor / n → 1 / 2`,
`\eqref{dividebyn}`). -/
theorem tendsto_oddStartCount_div_two (m : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (((n + 1 - m) / 2 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / 2)) :=
  tendsto_add_sub_div_two_div_nat 1 m

/-- Combining separate even-start and odd-start Cesàro limits `(1 / N) * fEven N → L_even` and
`(1 / N) * fOdd N → L_odd` into the full-horizon average with equal asymptotic weights `1 / 2`. -/
theorem tendsto_evenOdd_avg_split (m : ℕ) {fEven fOdd : ℕ → ℝ} {L_even L_odd : ℝ}
    (hEven : Filter.Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * fEven N) Filter.atTop (nhds L_even))
    (hOdd : Filter.Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * fOdd N) Filter.atTop (nhds L_odd)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (1 / (n : ℝ)) * (fEven ((n + 1 - m + 1) / 2) + fOdd ((n + 1 - m) / 2)))
      Filter.atTop (nhds ((1 / 2) * L_even + (1 / 2) * L_odd)) := by
  have hE_top : Filter.Tendsto (fun n : ℕ ↦ (n + 1 - m + 1) / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨2 * M + m, fun n hn ↦ by omega⟩
  have hO_top : Filter.Tendsto (fun n : ℕ ↦ (n + 1 - m) / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨2 * M + m + 1, fun n hn ↦ by omega⟩
  have hcomb :=
    ((tendsto_evenStartCount_div_two m).mul (hEven.comp hE_top)).add
      ((tendsto_oddStartCount_div_two m).mul (hOdd.comp hO_top))
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (m + 2)] with n hn
  have hE_ne : (((n + 1 - m + 1) / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hO_ne : (((n + 1 - m) / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Function.comp_def]
  field_simp

/-- Equal-limit specialization of `tendsto_evenOdd_avg_split`: when both parity sub-averages
converge to `L`, the combined average converges to `L`. -/
theorem tendsto_evenOdd_weighted_avg (m : ℕ) {fEven fOdd : ℕ → ℝ} {L : ℝ}
    (hEven : Filter.Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * fEven N) Filter.atTop (nhds L))
    (hOdd : Filter.Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * fOdd N) Filter.atTop (nhds L)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (1 / (n : ℝ)) * (fEven ((n + 1 - m + 1) / 2) + fOdd ((n + 1 - m) / 2)))
      Filter.atTop (nhds L) := by
  have h := tendsto_evenOdd_avg_split m hEven hOdd
  rwa [show (1 / 2 : ℝ) * L + (1 / 2 : ℝ) * L = L by ring] at h

/-- Full-horizon Cesàro limit over `Finset.range (n + 1 - m)` obtained by splitting into even
and odd starting indices via `sum_range_split_even_odd` and `tendsto_evenOdd_avg_split`. -/
theorem tendsto_sum_range_sub_of_evenOdd (m : ℕ) {f : ℕ → ℝ} {L_even L_odd : ℝ}
    (hEven : Filter.Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, f (2 * i))
      Filter.atTop (nhds L_even))
    (hOdd : Filter.Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, f (2 * i + 1))
      Filter.atTop (nhds L_odd)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ j ∈ Finset.range (n + 1 - m), f j)
      Filter.atTop (nhds ((1 / 2) * L_even + (1 / 2) * L_odd)) := by
  refine (tendsto_evenOdd_avg_split m hEven hOdd).congr fun n ↦ ?_
  rw [sum_range_split_even_odd (n + 1 - m) f]

end ParitySplit

end Papers.arxiv_2603_04396
