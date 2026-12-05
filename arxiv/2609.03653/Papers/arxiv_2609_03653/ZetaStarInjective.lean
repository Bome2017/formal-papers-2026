module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "The derived set of multiple
   star polylogarithms", arXiv:2609.03653, https://arxiv.org/abs/2609.03653. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03653.IndexContinuity

/-!
# Strict Monotonicity and Injectivity of Infinite Multiple Zeta-Star Values

Formalizes the strict reverse-lexicographic monotonicity and injectivity of infinite multiple
zeta-star values `infH k 1` on `admInfSet` (used in Proposition `Phiinjective` in Section 5 of
Jiangtao Li's paper *The derived set of multiple star polylogarithms*, `arXiv:2609.03653`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Strict prefix-extension inequality `coeffA_lt_append_singleton` for shifted Taylor coefficients
  at every positive degree `n ≥ 1`.
* Coefficientwise domination `infCoeffA_le_of_revLexInf` and strict inequality
  `infCoeffA_lt_of_revLexInf` at `n ≥ 1` under the reverse-lexicographic order `revLexInf`.
* Real series identity `infH_one_eq_ofReal_tsum_infCoeffA`, strict real comparison
  `infH_one_lt_of_revLexInf`, strict anti-monotonicity of infinite multiple zeta-star values, and
  injectivity `injOn_infH_one_admInfSet`.

## Source correspondence

Corresponds to the `z = 1` injectivity step in Proposition `Phiinjective` (Section 5) of
`The_derived_set_of_multiple_star_polylogarithms.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter

namespace Papers.arxiv_2609_03653

/-! ### Strict Prefix Monotonicity for `coeffA` and `infCoeffA` -/

section CoefficientComparison

private lemma coeffA_cons_lt_append_of_one {ps : List ℕ+} {q : ℕ+}
    (h1 : ∀ {m : ℕ}, 1 ≤ m → coeffA (1 :: ps) m < coeffA ((1 :: ps) ++ [q]) m)
    (a : ℕ+) {n : ℕ} (hn : 1 ≤ n) :
    coeffA (a :: ps) n < coeffA ((a :: ps) ++ [q]) n := by
  induction a using pnat_induction with
  | h1 => exact h1 hn
  | hsucc b ihb =>
    simp only [List.cons_append]
    rw [coeffA_cons_add_one, coeffA_cons_add_one]
    exact mul_lt_mul_of_pos_left ihb (by positivity)

private lemma coeffA_cons_lt_append_singleton (a : ℕ+) (ps : List ℕ+) (q : ℕ+) {n : ℕ}
    (hn : 1 ≤ n) : coeffA (a :: ps) n < coeffA ((a :: ps) ++ [q]) n := by
  induction ps generalizing a n with
  | nil =>
    refine coeffA_cons_lt_append_of_one (fun {m} hm ↦ ?_) a hn
    rw [List.singleton_append, coeffA_singleton_one, coeffA_one_cons (List.cons_ne_nil q [])]
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 1) :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m),
        Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (Nat.succ_lt_succ hm))⟩
    have hsum_ge : 1 + coeffA [q] 1 ≤ ∑ j ∈ Finset.range (m + 1), coeffA [q] j := by
      have hpair : (∑ j ∈ ({0, 1} : Finset ℕ), coeffA [q] j) = 1 + coeffA [q] 1 := by
        rw [Finset.sum_pair (by decide), coeffA_zero (List.cons_ne_nil q [])]
      rw [← hpair]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ coeffA_nonneg [q] _
    have hsum_gt : 1 < ∑ j ∈ Finset.range (m + 1), coeffA [q] j :=
      lt_of_lt_of_le (lt_add_of_pos_right 1 (coeffA_pos (List.cons_ne_nil q []) 1)) hsum_ge
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left hsum_gt (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ))
  | cons b ps' ih =>
    refine coeffA_cons_lt_append_of_one (fun {m} hm ↦ ?_) a hn
    simp only [List.cons_append]
    rw [coeffA_one_cons (List.cons_ne_nil b ps'), coeffA_one_cons (by simp)]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    exact Finset.sum_lt_sum
      (fun j _ ↦ coeffA_le_append_singleton (List.cons_ne_nil b ps') q j)
      ⟨1, Finset.mem_range.mpr (Nat.succ_lt_succ hm), ih b le_rfl⟩

/-- Appending a positive integer `q` to a finite index `p` strictly increases `coeffA p n` at
every positive degree `n ≥ 1`. -/
theorem coeffA_lt_append_singleton (p : List ℕ+) (q : ℕ+) {n : ℕ} (hn : 1 ≤ n) :
    coeffA p n < coeffA (p ++ [q]) n := by
  cases p with
  | nil =>
    rw [List.nil_append, coeffA_nil]
    exact coeffA_pos (List.cons_ne_nil q []) n
  | cons a ps =>
    exact coeffA_cons_lt_append_singleton a ps q hn

private lemma infPrefix_split_of_eq {k l : ℕ → ℕ+} {i : ℕ} (heq : ∀ j < i, k j = l j)
    {r : ℕ} (hir : i ≤ r) :
    infPrefix l (r + 1) =
      infPrefix k i ++ l i :: List.ofFn (fun j : Fin (r - i) ↦ l (i + 1 + j)) := by
  refine List.ext_getElem (by simp; omega) fun m hm _ ↦ ?_
  rw [infPrefix_getElem]
  rcases lt_or_ge m i with hmi | him
  · rw [List.getElem_append_left (by simp [hmi]), infPrefix_getElem, heq m hmi]
  · rw [List.getElem_append_right (by simp [him])]
    simp only [infPrefix_length] at *
    by_cases h0 : m - i = 0
    · simp [show m = i by omega]
    · obtain ⟨d, hd⟩ : ∃ d, m - i = d + 1 := Nat.exists_eq_succ_of_ne_zero h0
      simp [hd]; congr 1; omega

private lemma infCoeffA_le_prefix_succ_of_revLexInf {k l : ℕ → ℕ+} (hkl : revLexInf k l) :
    ∃ i : ℕ, ∀ n : ℕ, infCoeffA l n ≤ coeffA (infPrefix k (i + 1)) n := by
  obtain ⟨i, heq, hlt⟩ := revLexInf_iff.mp hkl
  refine ⟨i, fun n ↦ ?_⟩
  let p : List ℕ+ := infPrefix k i
  let q₁ : ℕ+ := ⟨(l i : ℕ) - 1, by
    have hk_pos : 1 ≤ (k i : ℕ) := (k i).2
    have hlt' : (k i : ℕ) < (l i : ℕ) := hlt
    omega⟩
  have hli : l i = q₁ + 1 := Subtype.ext (Nat.sub_add_cancel (l i).2).symm
  have hqq₁ : k i ≤ q₁ := by
    change (k i : ℕ) ≤ (l i : ℕ) - 1
    have hlt' : (k i : ℕ) < (l i : ℕ) := hlt
    omega
  rw [infPrefix_succ]
  refine le_of_tendsto (tendsto_coeffA_infPrefix l n)
    (eventually_atTop.mpr ⟨i, fun r hr ↦ ?_⟩)
  rw [infPrefix_split_of_eq heq hr, hli]
  exact (coeffA_append_cons_succ_le p q₁ _ n).trans
    (coeffA_append_singleton_antitone p n hqq₁)

/-- If `revLexInf k l`, then `infCoeffA l n ≤ infCoeffA k n` for every degree `n : ℕ`. -/
theorem infCoeffA_le_of_revLexInf {k l : ℕ → ℕ+} (hkl : revLexInf k l) (n : ℕ) :
    infCoeffA l n ≤ infCoeffA k n := by
  obtain ⟨i, hi⟩ := infCoeffA_le_prefix_succ_of_revLexInf hkl
  exact (hi n).trans (coeffA_prefix_le_infCoeffA k i n)

/-- If `revLexInf k l`, then `infCoeffA l n < infCoeffA k n` for every positive degree
`n ≥ 1`. -/
theorem infCoeffA_lt_of_revLexInf {k l : ℕ → ℕ+} (hkl : revLexInf k l) {n : ℕ} (hn : 1 ≤ n) :
    infCoeffA l n < infCoeffA k n := by
  obtain ⟨i, hi⟩ := infCoeffA_le_prefix_succ_of_revLexInf hkl
  calc infCoeffA l n
      ≤ coeffA (infPrefix k (i + 1)) n := hi n
    _ < coeffA (infPrefix k (i + 1) ++ [k (i + 1)]) n :=
        coeffA_lt_append_singleton (infPrefix k (i + 1)) (k (i + 1)) hn
    _ = coeffA (infPrefix k (i + 2)) n := by rw [← infPrefix_succ]
    _ ≤ infCoeffA k n := coeffA_prefix_le_infCoeffA k (i + 1) n

end CoefficientComparison

/-! ### Series Representation, Strict Comparison at `z = 1`, and Injectivity -/

section ZetaStarInjectivity

/-- For every infinite index `k`, the imaginary part of `infH k 1` vanishes. -/
theorem infH_one_im_eq_zero (k : ℕ → ℕ+) : (infH k 1).im = 0 := by
  rw [infH_one, Complex.ofReal_im]

/-- For every infinite index `k`, `infH k 1` is real-valued (`((infH k 1).re : ℂ)`). -/
theorem infH_one_eq_real (k : ℕ → ℕ+) : infH k 1 = ((infH k 1).re : ℂ) := by
  rw [infH_one, Complex.ofReal_re]

/-- For every admissible infinite index `k ∈ admInfSet`, `infH k 1` equals the real series
`∑' n : ℕ, infCoeffA k n` coerced to `ℂ`. -/
theorem infH_one_eq_ofReal_tsum_infCoeffA {k : ℕ → ℕ+} (hk : k ∈ admInfSet) :
    infH k 1 = ((∑' n : ℕ, infCoeffA k n : ℝ) : ℂ) := by
  rw [infH_eq_tsum_of_mem_admInfSet_of_mem_closedUnitDisc hk
    (mem_closedUnitDisc_iff.mpr (by simp))]
  simp only [one_pow, mul_one, ← Complex.ofReal_tsum]

/-- For every admissible infinite index `k ∈ admInfSet`, `(infH k 1).re` equals
`∑' n : ℕ, infCoeffA k n`. -/
theorem infH_one_re_eq_tsum_infCoeffA {k : ℕ → ℕ+} (hk : k ∈ admInfSet) :
    (infH k 1).re = ∑' n : ℕ, infCoeffA k n := by
  rw [infH_one_eq_ofReal_tsum_infCoeffA hk, Complex.ofReal_re]

/-- On `admInfSet`, `k ↦ (infH k 1).re` reverses the strict reverse-lexicographic order
`revLexInf` strictly. -/
theorem infH_one_lt_of_revLexInf {k l : ℕ → ℕ+} (hk : k ∈ admInfSet) (hl : l ∈ admInfSet)
    (hkl : revLexInf k l) : (infH l 1).re < (infH k 1).re := by
  rw [infH_one_re_eq_tsum_infCoeffA hl, infH_one_re_eq_tsum_infCoeffA hk]
  exact Summable.tsum_lt_tsum (infCoeffA_le_of_revLexInf hkl)
    (infCoeffA_lt_of_revLexInf hkl le_rfl)
    (summable_infCoeffA_of_mem_admInfSet hl)
    (summable_infCoeffA_of_mem_admInfSet hk)

/-- The infinite multiple zeta-star limit is strictly antitone with respect to `revLexInf` on
`admInfSet`. -/
theorem multipleZetaStar_inf_strictAnti_revLexInf {k l : ℕ → ℕ+} (hk : k ∈ admInfSet)
    (hl : l ∈ admInfSet) (hkl : revLexInf k l) :
    Filter.limUnder Filter.atTop
        (fun r ↦ MultipleZeta.multipleZetaStar ((infPrefix l (r + 1)).map PNat.val)) <
      Filter.limUnder Filter.atTop
        (fun r ↦ MultipleZeta.multipleZetaStar ((infPrefix k (r + 1)).map PNat.val)) := by
  have h := infH_one_lt_of_revLexInf hk hl hkl
  simp only [infH_one, Complex.ofReal_re] at h
  exact h

/-- The infinite multiple zeta-star evaluation map `k ↦ infH k 1` is injective on `admInfSet`. -/
theorem injOn_infH_one_admInfSet : Set.InjOn (fun k ↦ infH k 1) admInfSet := by
  intro k hk l hl hEq
  rcases revLexInf_trichotomous k l with hkl | rfl | hlk
  · exact absurd (congrArg Complex.re hEq) (infH_one_lt_of_revLexInf hk hl hkl).ne'
  · rfl
  · exact absurd (congrArg Complex.re hEq) (infH_one_lt_of_revLexInf hl hk hlk).ne

end ZetaStarInjectivity

end Papers.arxiv_2609_03653

end
