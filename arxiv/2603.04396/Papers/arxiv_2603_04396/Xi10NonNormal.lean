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

public import Papers.arxiv_2603_04396.Xi10Averaging

/-!
# Non-Normality of `Ξ₁₀` in Base `10`

Proof of the non-normality half of Theorem 1 in Section 2 of John M.
Campbell, *Abelian-normal decimal expansions* (`arXiv:2603.04396v2`, `PureAbelianV446.tex`,
lines 353–388), inside `namespace Papers.arxiv_2603_04396` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Aligned `01` frequency (`\eqref{aligned01frequency}`)**: `infSlice_two_eq`,
   `phiPair_eq_zero_one_iff`, `aligned01_iff`, and `tendsto_aligned01_freq` (limit `2 / 100`).
2. **Crossing `01` frequency (`\eqref{crossing01frequency}`)**: `crossing01_iff` and
   `tendsto_crossing01_freq` (limit `1 / 100`).
3. **Combined `01` block frequency and non-normality**:
   `tendsto_digitBlockCount_zero_one_xi10Const` (limit `3 / 200`) and
   `not_isNormalInBase_xi10Const`.
-/

public section

namespace Papers.arxiv_2603_04396

/-! ### 1. Aligned `01` Occurrences (`\eqref{aligned01frequency}`) -/

/-- Length-`2` slice of a base-`10` digit sequence at index `j`. -/
theorem infSlice_two_eq (x : ℕ → Fin 10) (j : ℕ) :
    List.infSlice x j 2 = [x j, x (j + 1)] := by
  rw [List.infSlice_succ, List.infSlice_one]
  rfl

/-- Preimages of `(0, 1)` under the digit-pair substitution `ϕ` are precisely `1` and `10`. -/
theorem phiPair_eq_zero_one_iff (u : Fin 100) :
    phiPair u = (0, 1) ↔ u = 1 ∨ u = 10 := by
  fin_cases u <;> decide

/-- An aligned length-`2` slice of `xi10Digits` at `2 * i` equals `[0, 1]` iff
`c100Digits i = 1 ∨ c100Digits i = 10`. -/
theorem aligned01_iff (i : ℕ) :
    List.infSlice xi10Digits (2 * i) 2 = [0, 1] ↔
      (c100Digits i = 1 ∨ c100Digits i = 10) := by
  rw [infSlice_two_eq, xi10Digits_two_mul, xi10Digits_two_mul_add_one]
  have hpair :
      ([phi1 (c100Digits i), phi2 (c100Digits i)] = ([0, 1] : List (Fin 10))) ↔
        phiPair (c100Digits i) = (0, 1) := by
    simp [phi1_def, phi2_def, Prod.ext_iff]
  exact hpair.trans (phiPair_eq_zero_one_iff (c100Digits i))

/-- Limiting frequency `2 / 100` of aligned `[0, 1]` blocks (`\eqref{aligned01frequency}`). -/
theorem tendsto_aligned01_freq :
    Filter.Tendsto
      (fun N : ℕ ↦
        (1 / (N : ℝ)) *
          ∑ i ∈ Finset.range N,
            if List.infSlice xi10Digits (2 * i) 2 = [0, 1] then (1 : ℝ) else 0)
      Filter.atTop (nhds (2 / 100)) := by
  let F : (Fin 1 → Fin 100) → ℝ := fun w ↦ if w 0 = 1 ∨ w 0 = 10 then 1 else 0
  have hlim := tendsto_c100Digits_window_avg 1 le_rfl F
  have hsum : ∑ u : Fin 1 → Fin 100, F u = 2 := by
    have hcard :
        ∑ u : Fin 1 → Fin 100, F u =
          ∑ u : Fin 100, if u = 1 ∨ u = 10 then (1 : ℝ) else 0 :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 100)) _ _ fun _ ↦ rfl
    rw [hcard, Finset.sum_boole]
    have hc : (Finset.univ.filter fun u : Fin 100 ↦ u = 1 ∨ u = 10).card = 2 := by decide
    rw [hc]
    norm_num
  have htarget : (1 / (100 : ℝ) ^ 1) * ∑ u : Fin 1 → Fin 100, F u = 2 / 100 := by
    rw [hsum]
    norm_num
  rw [htarget] at hlim
  refine hlim.congr fun N ↦ ?_
  have hsum_eq :
      (∑ i ∈ Finset.range N, F (fun t : Fin 1 ↦ c100Digits (i + (t : ℕ)))) =
        ∑ i ∈ Finset.range N,
          if List.infSlice xi10Digits (2 * i) 2 = [0, 1] then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcond :
        (c100Digits (i + ((0 : Fin 1) : ℕ)) = 1 ∨ c100Digits (i + ((0 : Fin 1) : ℕ)) = 10) ↔
          List.infSlice xi10Digits (2 * i) 2 = [0, 1] := by
      simp only [Fin.val_zero, add_zero, aligned01_iff]
    dsimp only [F]
    split_ifs <;> first | rfl | simp_all
  rw [hsum_eq]

/-! ### 2. Crossing `01` Occurrences (`\eqref{crossing01frequency}`) -/

/-- A crossing length-`2` slice of `xi10Digits` at `2 * i + 1` equals `[0, 1]` iff
`ϕ₂(c_i) = 0` and `ϕ₁(c_{i+1}) = 1`. -/
theorem crossing01_iff (i : ℕ) :
    List.infSlice xi10Digits (2 * i + 1) 2 = [0, 1] ↔
      (phi2 (c100Digits i) = 0 ∧ phi1 (c100Digits (i + 1)) = 1) := by
  rw [infSlice_two_eq, xi10Digits_two_mul_add_one,
    show 2 * i + 1 + 1 = 2 * (i + 1) by omega, xi10Digits_two_mul]
  simp

/-- Limiting frequency `1 / 100` of crossing `[0, 1]` blocks (`\eqref{crossing01frequency}`). -/
theorem tendsto_crossing01_freq :
    Filter.Tendsto
      (fun N : ℕ ↦
        (1 / (N : ℝ)) *
          ∑ i ∈ Finset.range N,
            if List.infSlice xi10Digits (2 * i + 1) 2 = [0, 1] then (1 : ℝ) else 0)
      Filter.atTop (nhds (1 / 100)) := by
  let G : (Fin 2 → Fin 100) → ℝ :=
    fun w ↦ if phi2 (w 0) = 0 ∧ phi1 (w 1) = 1 then 1 else 0
  have hlim := tendsto_c100Digits_window_avg 2 (by decide) G
  let e : (Fin 2 → Fin 100) ≃ Fin 100 × Fin 100 :=
    { toFun := fun w ↦ (w 0, w 1)
      invFun := fun p t ↦ if t = 0 then p.1 else p.2
      left_inv := fun w ↦ by
        ext t
        fin_cases t <;> rfl
      right_inv := fun p ↦ by
        ext <;> rfl }
  have hsum : ∑ w : Fin 2 → Fin 100, G w = 100 := by
    have hprod :
        ∑ w : Fin 2 → Fin 100, G w =
          ∑ p : Fin 100 × Fin 100,
            (if phi2 p.1 = 0 then (1 : ℝ) else 0) *
              (if phi1 p.2 = 1 then (1 : ℝ) else 0) :=
      Fintype.sum_equiv e _ _ fun w ↦ by
        simp only [G, e, Equiv.coe_fn_mk]
        split_ifs <;> simp_all
    rw [hprod, Fintype.sum_prod_type]
    have hfactor :
        (∑ u : Fin 100, ∑ v : Fin 100,
            (if phi2 u = 0 then (1 : ℝ) else 0) *
              (if phi1 v = 1 then (1 : ℝ) else 0)) =
          (∑ u : Fin 100, if phi2 u = 0 then (1 : ℝ) else 0) *
            (∑ v : Fin 100, if phi1 v = 1 then (1 : ℝ) else 0) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfactor, Finset.sum_boole, Finset.sum_boole, card_filter_phi2_eq_ten 0,
      card_filter_phi1_eq_ten 1]
    norm_num
  have htarget : (1 / (100 : ℝ) ^ 2) * ∑ w : Fin 2 → Fin 100, G w = 1 / 100 := by
    rw [hsum]
    norm_num
  rw [htarget] at hlim
  refine hlim.congr fun N ↦ ?_
  have hsum_eq :
      (∑ i ∈ Finset.range N, G (fun t : Fin 2 ↦ c100Digits (i + (t : ℕ)))) =
        ∑ i ∈ Finset.range N,
          if List.infSlice xi10Digits (2 * i + 1) 2 = [0, 1] then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcond :
        (phi2 (c100Digits (i + ((0 : Fin 2) : ℕ))) = 0 ∧
            phi1 (c100Digits (i + ((1 : Fin 2) : ℕ))) = 1) ↔
          List.infSlice xi10Digits (2 * i + 1) 2 = [0, 1] := by
      simp only [Fin.val_zero, add_zero, Fin.val_one, crossing01_iff]
    dsimp only [G]
    split_ifs <;> first | rfl | simp_all
  rw [hsum_eq]

/-! ### 3. Combined `01` Block Frequency and Non-Normality of `Ξ₁₀` -/

/-- Limiting frequency `3 / 200` of the block `[0, 1]` in the base-`10` expansion of `Ξ₁₀`. -/
theorem tendsto_digitBlockCount_zero_one_xi10Const :
    Filter.Tendsto
      (fun n : ℕ ↦ (digitBlockCount 10 [0, 1] xi10Const n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (3 / 200)) := by
  let f : ℕ → ℝ := fun j ↦ if List.infSlice xi10Digits j 2 = [0, 1] then (1 : ℝ) else 0
  have hcomb :=
    tendsto_sum_range_sub_of_evenOdd (f := f) 2 tendsto_aligned01_freq tendsto_crossing01_freq
  have hlim_val : (1 / 2 : ℝ) * (2 / 100) + (1 / 2 : ℝ) * (1 / 100) = 3 / 200 := by norm_num
  rw [hlim_val] at hcomb
  refine hcomb.congr fun n ↦ ?_
  have hlen : ([0, 1] : List (Fin 10)).length = 2 := rfl
  rw [digitBlockCount_def, digits_fract_xi10Const,
    wordOccCount_infPrefix_eq_card_filter xi10Digits n (by decide), hlen]
  have hcard :
      (∑ j ∈ Finset.range (n + 1 - 2), f j) =
        (((Finset.range (n + 1 - 2)).filter
          fun i ↦ List.infSlice xi10Digits i 2 = [0, 1]).card : ℝ) := by
    simp only [f, Finset.sum_boole]
  rw [hcard]
  ring

/-- `Ξ₁₀` is not normal in base `10` (non-normality half of Theorem 1):
its `[0, 1]` block frequency converges to `3 / 200 ≠ 1 / 10 ^ 2`. -/
theorem not_isNormalInBase_xi10Const : ¬ Real.IsNormalInBase 10 xi10Const := by
  intro hnorm
  have hten := tendsto_digitBlockCount_div_of_isNormalInBase hnorm
    (by decide : ([0, 1] : List (Fin 10)) ≠ [])
  have heq := tendsto_nhds_unique tendsto_digitBlockCount_zero_one_xi10Const hten
  norm_num at heq

end Papers.arxiv_2603_04396
