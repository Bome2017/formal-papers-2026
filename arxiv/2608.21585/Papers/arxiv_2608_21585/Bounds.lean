module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Tommaso Cremaschi, "The
   Asayama-Matsumoto conjecture and a refined discrepancy bound", arXiv:2608.21585,
   https://arxiv.org/abs/2608.21585. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21585.Defs

/-!
# Discrepancy Bounds, Modulo-6 Table, and Constructive Merging Primitives

Integer bound functions $B(n) = n - 2\lceil n / 3 \rceil$ and
$U(n) = n - 2\lceil (n + 2) / 3 \rceil$, exact `ℤ` and `ℝ` ceiling/floor identities, the full
modulo-$6$ residue comparison table, and the constructive $2 + 2$ merging and $3$-color
subset-splitting operations:

1. **Integer bounds and Table 1 modulo-$6$ evaluations**:
   `baselineBound`, `refinedBound`, integer ceiling formulas, floor comparisons
   (`baselineBound_le_floor_div_three`), exact `ℤ` casts (`baselineBound_cast_int_eq`,
   `refinedBound_cast_int_eq`), all twelve modulo-$6$ evaluations, and comparison identities
   (`refinedBound_add_two_eq_baselineBound`, `refinedBound_eq_baselineBound_of_mod_three_eq_one`).
2. **Constructive merging and three-color splitting primitives**:
   `twoPlusTwoMerge`, `twoPlusTwoMerge_bounds`, `threeColorSplit`,
   `isTrianglePolychromatic_threeColorSplit`, and
   `exists_polychromatic_coloring_of_colorable_three`.

## Main declarations

* `Papers.arxiv_2608_21585.baselineBound`,
  `Papers.arxiv_2608_21585.refinedBound`,
  `Papers.arxiv_2608_21585.baselineBound_le_floor_div_three`,
  `Papers.arxiv_2608_21585.baselineBound_cast_int_eq`,
  `Papers.arxiv_2608_21585.refinedBound_cast_int_eq`,
  `Papers.arxiv_2608_21585.refinedBound_add_two_eq_baselineBound`,
  `Papers.arxiv_2608_21585.refinedBound_eq_baselineBound_of_mod_three_eq_one`.
* `Papers.arxiv_2608_21585.twoPlusTwoMerge`,
  `Papers.arxiv_2608_21585.isTrianglePolychromatic_twoPlusTwoMerge`,
  `Papers.arxiv_2608_21585.twoPlusTwoMerge_bounds`,
  `Papers.arxiv_2608_21585.threeColorSplit`,
  `Papers.arxiv_2608_21585.isTrianglePolychromatic_threeColorSplit`,
  `Papers.arxiv_2608_21585.exists_polychromatic_coloring_of_colorable_three`.

## Source correspondence

Corresponds to `asayama_matsumoto_conj.tex` (`arXiv:2608.21585`):
* Section 1 (`\label{eq:baseline-intro}`, lines 82--91):
  `baselineBound`, `refinedBound`, `refinedBound_add_two_eq_baselineBound`, and
  `refinedBound_eq_baselineBound_of_mod_three_eq_one`.
* Section 2:
  the twelve modulo-$6$ evaluations, `twoPlusTwoMerge`, `twoPlusTwoMerge_bounds`,
  `threeColorSplit`, `isTrianglePolychromatic_threeColorSplit`, and
  `exists_polychromatic_coloring_of_colorable_three`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_21585

open SimpleGraph

/-! ### 1. Integer Bounds $B(n)$, $U(n)$, and Residue Table Modulo $6$ -/

section Bounds

/-- The universal discrepancy upper bound $B(n) := n - 2 \lceil n / 3 \rceil$. -/
noncomputable def baselineBound (n : ℕ) : ℕ :=
  n - 2 * ⌈(n : ℝ) / 3⌉₊

/-- Definitional expansion of `baselineBound`. -/
theorem baselineBound_def (n : ℕ) :
    baselineBound n = n - 2 * ⌈(n : ℝ) / 3⌉₊ := by rfl

/-- The refined discrepancy upper bound $U(n) := n - 2 \lceil (n + 2) / 3 \rceil$. -/
noncomputable def refinedBound (n : ℕ) : ℕ :=
  n - 2 * ⌈((n : ℝ) + 2) / 3⌉₊

/-- Definitional expansion of `refinedBound`. -/
theorem refinedBound_def (n : ℕ) :
    refinedBound n = n - 2 * ⌈((n : ℝ) + 2) / 3⌉₊ := by rfl

/-- Exact integer formula for `⌈(n : ℝ) / 3⌉₊`. -/
theorem natCeil_div_three_eq (n : ℕ) : ⌈(n : ℝ) / 3⌉₊ = (n + 2) / 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hne : (n + 2) / 3 ≠ 0 := by omega
    rw [Nat.ceil_eq_iff hne]
    have h1 : 3 * (((n + 2) / 3) - 1) < n := by omega
    have h2 : n ≤ 3 * ((n + 2) / 3) := by omega
    have h1r : ((3 * (((n + 2) / 3) - 1) : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr h1
    have h2r : (n : ℝ) ≤ ((3 * ((n + 2) / 3) : ℕ) : ℝ) := Nat.cast_le.mpr h2
    push_cast at h1r h2r
    constructor <;> linarith

/-- Exact integer formula for `⌈((n : ℝ) + 2) / 3⌉₊`. -/
theorem natCeil_add_two_div_three_eq (n : ℕ) : ⌈((n : ℝ) + 2) / 3⌉₊ = (n + 4) / 3 := by
  have hcast : ((n : ℝ) + 2) / 3 = ((n + 2 : ℕ) : ℝ) / 3 := by push_cast; ring
  rw [hcast, natCeil_div_three_eq (n + 2)]

/-- Integer formula for `baselineBound`. -/
theorem baselineBound_eq (n : ℕ) : baselineBound n = n - 2 * ((n + 2) / 3) := by
  rw [baselineBound_def, natCeil_div_three_eq]

/-- Integer formula for `refinedBound`. -/
theorem refinedBound_eq (n : ℕ) : refinedBound n = n - 2 * ((n + 4) / 3) := by
  rw [refinedBound_def, natCeil_add_two_div_three_eq]

/-- For `2 ≤ n`, `2 * ⌈(n : ℝ) / 3⌉₊ ≤ n`. -/
theorem two_mul_natCeil_div_three_le {n : ℕ} (hn : 2 ≤ n) : 2 * ⌈(n : ℝ) / 3⌉₊ ≤ n := by
  rw [natCeil_div_three_eq]
  omega

/-- For `6 ≤ n`, `2 * ⌈((n : ℝ) + 2) / 3⌉₊ ≤ n`. -/
theorem two_mul_natCeil_add_two_div_three_le {n : ℕ} (hn : 6 ≤ n) :
    2 * ⌈((n : ℝ) + 2) / 3⌉₊ ≤ n := by
  rw [natCeil_add_two_div_three_eq]
  omega

/-- For `2 ≤ n`, casting `baselineBound n` to `ℤ` equals `(n : ℤ) - 2 * ⌈(n : ℝ) / 3⌉`, with
neither `ℕ`-subtraction truncation nor `Nat.ceil` versus `Int.ceil` discrepancy. -/
theorem baselineBound_cast_int_eq {n : ℕ} (hn : 2 ≤ n) :
    (baselineBound n : ℤ) = (n : ℤ) - 2 * ⌈(n : ℝ) / 3⌉ := by
  rw [baselineBound_def, Nat.cast_sub (two_mul_natCeil_div_three_le hn), Nat.cast_mul,
    Nat.cast_ofNat, Int.natCast_ceil_eq_ceil (by positivity)]

/-- For `6 ≤ n`, casting `refinedBound n` to `ℤ` equals `(n : ℤ) - 2 * ⌈((n : ℝ) + 2) / 3⌉`, with
neither `ℕ`-subtraction truncation nor `Nat.ceil` versus `Int.ceil` discrepancy. -/
theorem refinedBound_cast_int_eq {n : ℕ} (hn : 6 ≤ n) :
    (refinedBound n : ℤ) = (n : ℤ) - 2 * ⌈((n : ℝ) + 2) / 3⌉ := by
  rw [refinedBound_def, Nat.cast_sub (two_mul_natCeil_add_two_div_three_le hn), Nat.cast_mul,
    Nat.cast_ofNat, Int.natCast_ceil_eq_ceil (by positivity)]

/-- For every `n : ℕ`, `baselineBound n ≤ n / 3`. -/
theorem baselineBound_le_div_three (n : ℕ) : baselineBound n ≤ n / 3 := by
  rw [baselineBound_eq]
  omega

/-- For `2 ≤ n`, `(baselineBound n : ℝ) ≤ (n : ℝ) / 3`. -/
theorem baselineBound_cast_le_div_three {n : ℕ} (hn : 2 ≤ n) :
    (baselineBound n : ℝ) ≤ (n : ℝ) / 3 := by
  have hle : 2 * ⌈(n : ℝ) / 3⌉₊ ≤ n := two_mul_natCeil_div_three_le hn
  rw [baselineBound_def, Nat.cast_sub hle]
  have hceil : (n : ℝ) / 3 ≤ (⌈(n : ℝ) / 3⌉₊ : ℝ) := Nat.le_ceil _
  push_cast
  linarith

/-- For `2 ≤ n`, `(baselineBound n : ℤ) ≤ ⌊(n : ℝ) / 3⌋`. -/
theorem baselineBound_le_floor_div_three {n : ℕ} (hn : 2 ≤ n) :
    (baselineBound n : ℤ) ≤ ⌊(n : ℝ) / 3⌋ :=
  Int.le_floor.mpr (by simpa using baselineBound_cast_le_div_three hn)

/-- Evaluation of `baselineBound` on multiples of `6`: `baselineBound (6 * k) = 2 * k`. -/
theorem baselineBound_six_mul (k : ℕ) : baselineBound (6 * k) = 2 * k := by
  rw [baselineBound_eq]
  omega

/-- Evaluation of `baselineBound` at `6 * k + 1`: for `1 ≤ k`,
`baselineBound (6 * k + 1) = 2 * k - 1`. -/
theorem baselineBound_six_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    baselineBound (6 * k + 1) = 2 * k - 1 := by
  have hle : 2 * ⌈((6 * k + 1 : ℕ) : ℝ) / 3⌉₊ ≤ 6 * k + 1 :=
    two_mul_natCeil_div_three_le (by omega)
  rw [baselineBound_def, Nat.sub_eq_iff_eq_add hle, natCeil_div_three_eq]
  omega

/-- Evaluation of `baselineBound` at `6 * k + 2`: `baselineBound (6 * k + 2) = 2 * k`. -/
theorem baselineBound_six_mul_add_two (k : ℕ) : baselineBound (6 * k + 2) = 2 * k := by
  rw [baselineBound_eq]
  omega

/-- Evaluation of `baselineBound` at `6 * k + 3`: `baselineBound (6 * k + 3) = 2 * k + 1`. -/
theorem baselineBound_six_mul_add_three (k : ℕ) : baselineBound (6 * k + 3) = 2 * k + 1 := by
  rw [baselineBound_eq]
  omega

/-- Evaluation of `baselineBound` at `6 * k + 4`: `baselineBound (6 * k + 4) = 2 * k`. -/
theorem baselineBound_six_mul_add_four (k : ℕ) : baselineBound (6 * k + 4) = 2 * k := by
  rw [baselineBound_eq]
  omega

/-- Evaluation of `baselineBound` at `6 * k + 5`: `baselineBound (6 * k + 5) = 2 * k + 1`. -/
theorem baselineBound_six_mul_add_five (k : ℕ) : baselineBound (6 * k + 5) = 2 * k + 1 := by
  rw [baselineBound_eq]
  omega

/-- Evaluation of `refinedBound` on multiples of `6`: for `1 ≤ k`,
`refinedBound (6 * k) = 2 * k - 2`. -/
theorem refinedBound_six_mul {k : ℕ} (hk : 1 ≤ k) : refinedBound (6 * k) = 2 * k - 2 := by
  have hle : 2 * ⌈(((6 * k : ℕ) : ℝ) + 2) / 3⌉₊ ≤ 6 * k :=
    two_mul_natCeil_add_two_div_three_le (by omega)
  rw [refinedBound_def, Nat.sub_eq_iff_eq_add hle, natCeil_add_two_div_three_eq]
  omega

/-- Evaluation of `refinedBound` at `6 * k + 1`: for `1 ≤ k`,
`refinedBound (6 * k + 1) = 2 * k - 1`. -/
theorem refinedBound_six_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    refinedBound (6 * k + 1) = 2 * k - 1 := by
  have hle : 2 * ⌈(((6 * k + 1 : ℕ) : ℝ) + 2) / 3⌉₊ ≤ 6 * k + 1 :=
    two_mul_natCeil_add_two_div_three_le (by omega)
  rw [refinedBound_def, Nat.sub_eq_iff_eq_add hle, natCeil_add_two_div_three_eq]
  omega

/-- Evaluation of `refinedBound` at `6 * k + 2`: for `1 ≤ k`,
`refinedBound (6 * k + 2) = 2 * k - 2`. -/
theorem refinedBound_six_mul_add_two {k : ℕ} (hk : 1 ≤ k) :
    refinedBound (6 * k + 2) = 2 * k - 2 := by
  have hle : 2 * ⌈(((6 * k + 2 : ℕ) : ℝ) + 2) / 3⌉₊ ≤ 6 * k + 2 :=
    two_mul_natCeil_add_two_div_three_le (by omega)
  rw [refinedBound_def, Nat.sub_eq_iff_eq_add hle, natCeil_add_two_div_three_eq]
  omega

/-- Evaluation of `refinedBound` at `6 * k + 3`: for `1 ≤ k`,
`refinedBound (6 * k + 3) = 2 * k - 1`. -/
theorem refinedBound_six_mul_add_three {k : ℕ} (hk : 1 ≤ k) :
    refinedBound (6 * k + 3) = 2 * k - 1 := by
  have hle : 2 * ⌈(((6 * k + 3 : ℕ) : ℝ) + 2) / 3⌉₊ ≤ 6 * k + 3 :=
    two_mul_natCeil_add_two_div_three_le (by omega)
  rw [refinedBound_def, Nat.sub_eq_iff_eq_add hle, natCeil_add_two_div_three_eq]
  omega

/-- Evaluation of `refinedBound` at `6 * k + 4`: `refinedBound (6 * k + 4) = 2 * k`. -/
theorem refinedBound_six_mul_add_four (k : ℕ) : refinedBound (6 * k + 4) = 2 * k := by
  rw [refinedBound_eq]
  omega

/-- Evaluation of `refinedBound` at `6 * k + 5`: for `1 ≤ k`,
`refinedBound (6 * k + 5) = 2 * k - 1`. -/
theorem refinedBound_six_mul_add_five {k : ℕ} (hk : 1 ≤ k) :
    refinedBound (6 * k + 5) = 2 * k - 1 := by
  have hle : 2 * ⌈(((6 * k + 5 : ℕ) : ℝ) + 2) / 3⌉₊ ≤ 6 * k + 5 :=
    two_mul_natCeil_add_two_div_three_le (by omega)
  rw [refinedBound_def, Nat.sub_eq_iff_eq_add hle, natCeil_add_two_div_three_eq]
  omega

/-- For `n ≥ 6` with `n ≡ 0` or `2 (mod 3)`, `refinedBound n` improves `baselineBound n` by
exactly `2`. -/
theorem refinedBound_add_two_eq_baselineBound {n : ℕ} (hn : 6 ≤ n)
    (hmod : n % 3 = 0 ∨ n % 3 = 2) : refinedBound n + 2 = baselineBound n := by
  rw [refinedBound_eq, baselineBound_eq]
  omega

/-- Whenever `n ≡ 1 (mod 3)`, `refinedBound n` coincides with `baselineBound n`. -/
theorem refinedBound_eq_baselineBound_of_mod_three_eq_one {n : ℕ} (hmod : n % 3 = 1) :
    refinedBound n = baselineBound n := by
  rw [refinedBound_eq, baselineBound_eq]
  omega

end Bounds

/-! ### 2. Constructive Merging and Three-Color Splitting Primitives -/

section MergingAndSplitting

private lemma card_filter_true_add_false_bounds {V : Type*} [Fintype V] (c : V → Bool) :
    #{v : V | c v = true} + #{v : V | c v = false} = Fintype.card V := by
  have hpart : #{v : V | c v = true} + #{v : V | ¬ c v = true} = Fintype.card V :=
    Finset.card_filter_add_card_filter_not (fun v ↦ c v = true)
  have hneg : #{v : V | ¬ c v = true} = #{v : V | c v = false} :=
    congrArg Finset.card (by ext v; simp)
  rwa [hneg] at hpart

/-- The $2 + 2$ merging map combining colors `{0, 3}` into `true` and `{1, 2}` into `false`. -/
def twoPlusTwoMerge {V : Type*} (c : V → Fin 4) : V → Bool :=
  fun v ↦ decide (c v = 0 ∨ c v = 3)

/-- Definitional expansion of `twoPlusTwoMerge`. -/
theorem twoPlusTwoMerge_def {V : Type*} (c : V → Fin 4) :
    twoPlusTwoMerge c = fun v ↦ decide (c v = 0 ∨ c v = 3) := by rfl

@[simp, grind =]
theorem twoPlusTwoMerge_apply {V : Type*} (c : V → Fin 4) (v : V) :
    twoPlusTwoMerge c v = decide (c v = 0 ∨ c v = 3) := by rfl

/-- Applying `twoPlusTwoMerge` to any proper `4`-coloring yields a triangle-polychromatic
Boolean coloring. -/
theorem isTrianglePolychromatic_twoPlusTwoMerge {V : Type*} {G : SimpleGraph V}
    (χ : G.Coloring (Fin 4)) : IsTrianglePolychromatic G (twoPlusTwoMerge χ) := by
  rw [isTrianglePolychromatic_iff]
  intro u v w huv hvw huw
  have h1 : χ u ≠ χ v := χ.valid huv
  have h2 : χ v ≠ χ w := χ.valid hvw
  have h3 : χ u ≠ χ w := χ.valid huw
  simp only [twoPlusTwoMerge_apply, decide_eq_true_eq, decide_eq_false_iff_not, not_or]
  have ha := (χ u).isLt
  have hb := (χ v).isLt
  have hc := (χ w).isLt
  have hne12 : (χ u).val ≠ (χ v).val := fun h ↦ h1 (Fin.ext h)
  have hne23 : (χ v).val ≠ (χ w).val := fun h ↦ h2 (Fin.ext h)
  have hne13 : (χ u).val ≠ (χ w).val := fun h ↦ h3 (Fin.ext h)
  constructor <;>
    · simp only [Fin.ext_iff]
      omega

private lemma card_filter_sum_fin4 {V : Type*} [Fintype V] (c : V → Fin 4) :
    #{v : V | c v = 0} + #{v : V | c v = 1} + #{v : V | c v = 2} + #{v : V | c v = 3} =
      Fintype.card V := by
  have hsum := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _
  rw [Finset.card_univ, Fin.sum_univ_four] at hsum
  exact hsum.symm

private lemma card_filter_twoPlusTwoMerge_true {V : Type*} [Fintype V] (c : V → Fin 4) :
    #{v : V | twoPlusTwoMerge c v = true} = #{v : V | c v = 0} + #{v : V | c v = 3} := by
  classical
  have hdisj : Disjoint (Finset.univ.filter fun v : V ↦ c v = 0)
      (Finset.univ.filter fun v : V ↦ c v = 3) := by
    rw [Finset.disjoint_filter]
    intro v _ h0 h3
    exact absurd (h0.symm.trans h3) (by decide)
  have hunion : (Finset.univ.filter fun v : V ↦ twoPlusTwoMerge c v = true) =
      (Finset.univ.filter fun v : V ↦ c v = 0) ∪ (Finset.univ.filter fun v : V ↦ c v = 3) := by
    ext v
    simp [twoPlusTwoMerge_apply]
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma card_filter_twoPlusTwoMerge_false {V : Type*} [Fintype V] (c : V → Fin 4) :
    #{v : V | twoPlusTwoMerge c v = false} = #{v : V | c v = 1} + #{v : V | c v = 2} := by
  have hsum1 := card_filter_true_add_false_bounds (twoPlusTwoMerge c)
  have hsum2 := card_filter_sum_fin4 c
  have ht := card_filter_twoPlusTwoMerge_true c
  omega

/-- Balance and discrepancy bounds for `twoPlusTwoMerge` under antitone color-class sizes and
strict sub-half size of the largest class (`2 * #{v | c v = 0} < Fintype.card V`). -/
theorem twoPlusTwoMerge_bounds {V : Type*} [Fintype V] (c : V → Fin 4)
    (hanti : Antitone (fun i : Fin 4 ↦ #{v : V | c v = i}))
    (hlt : 2 * #{v : V | c v = 0} < Fintype.card V) :
    #{v : V | twoPlusTwoMerge c v = true} = #{v : V | c v = 0} + #{v : V | c v = 3} ∧
      #{v : V | twoPlusTwoMerge c v = false} = #{v : V | c v = 1} + #{v : V | c v = 2} ∧
      ((Fintype.card V : ℝ) / 3 ≤ (#{v : V | twoPlusTwoMerge c v = true} : ℝ) ∧
        (#{v : V | twoPlusTwoMerge c v = true} : ℝ) < 2 * (Fintype.card V : ℝ) / 3) ∧
      (⌈(Fintype.card V : ℝ) / 3⌉₊ ≤ #{v : V | twoPlusTwoMerge c v = true} ∧
        ⌈(Fintype.card V : ℝ) / 3⌉₊ ≤ #{v : V | twoPlusTwoMerge c v = false}) ∧
      coloringDiscrepancy (twoPlusTwoMerge c) ≤ baselineBound (Fintype.card V) := by
  set r := #{v : V | twoPlusTwoMerge c v = true}
  set s := #{v : V | twoPlusTwoMerge c v = false}
  have hr_eq : r = #{v : V | c v = 0} + #{v : V | c v = 3} := card_filter_twoPlusTwoMerge_true c
  have hs_eq : s = #{v : V | c v = 1} + #{v : V | c v = 2} := card_filter_twoPlusTwoMerge_false c
  have hsum : r + s = Fintype.card V := card_filter_true_add_false_bounds (twoPlusTwoMerge c)
  have h01 : #{v : V | c v = 1} ≤ #{v : V | c v = 0} := hanti (by decide : (0 : Fin 4) ≤ 1)
  have h12 : #{v : V | c v = 2} ≤ #{v : V | c v = 1} := hanti (by decide : (1 : Fin 4) ≤ 2)
  have h23 : #{v : V | c v = 3} ≤ #{v : V | c v = 2} := hanti (by decide : (2 : Fin 4) ≤ 3)
  have hr_ge : Fintype.card V ≤ 3 * r := by omega
  have hr_lt : 3 * r < 2 * Fintype.card V := by omega
  have hs_ge : Fintype.card V ≤ 3 * s := by omega
  have hr_real : (Fintype.card V : ℝ) / 3 ≤ (r : ℝ) := by
    have h : (Fintype.card V : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hr_ge
    linarith
  have hr_real_lt : (r : ℝ) < 2 * (Fintype.card V : ℝ) / 3 := by
    have h : 3 * (r : ℝ) < 2 * (Fintype.card V : ℝ) := by exact_mod_cast hr_lt
    linarith
  have hs_real : (Fintype.card V : ℝ) / 3 ≤ (s : ℝ) := by
    have h : (Fintype.card V : ℝ) ≤ 3 * (s : ℝ) := by exact_mod_cast hs_ge
    linarith
  have hr_ceil : ⌈(Fintype.card V : ℝ) / 3⌉₊ ≤ r := Nat.ceil_le.mpr hr_real
  have hs_ceil : ⌈(Fintype.card V : ℝ) / 3⌉₊ ≤ s := Nat.ceil_le.mpr hs_real
  have hdisc : coloringDiscrepancy (twoPlusTwoMerge c) ≤ baselineBound (Fintype.card V) := by
    rw [baselineBound_def]
    exact coloringDiscrepancy_le_of_min_le hr_ceil hs_ceil
  exact ⟨hr_eq, hs_eq, ⟨hr_real, hr_real_lt⟩, ⟨hr_ceil, hs_ceil⟩, hdisc⟩

/-- Explicit three-color splitting map assigning `true` to color `1` and a subset `S` of
color `0`, and `false` elsewhere. -/
def threeColorSplit {V : Type*} [DecidableEq V] (χ : V → Fin 4) (S : Finset V) : V → Bool :=
  fun v ↦ decide (χ v = 1 ∨ v ∈ S)

/-- Definitional expansion of `threeColorSplit`. -/
theorem threeColorSplit_def {V : Type*} [DecidableEq V] (χ : V → Fin 4) (S : Finset V) :
    threeColorSplit χ S = fun v ↦ decide (χ v = 1 ∨ v ∈ S) := by rfl

@[simp, grind =]
theorem threeColorSplit_apply {V : Type*} [DecidableEq V] (χ : V → Fin 4) (S : Finset V)
    (v : V) :
    threeColorSplit χ S v = decide (χ v = 1 ∨ v ∈ S) := by rfl

private lemma fin4_ne_three_cases {a : Fin 4} (ha : a ≠ 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  have hlt : a.val < 4 := a.isLt
  have hne : a.val ≠ 3 := fun h ↦ ha (Fin.ext h)
  have hcases : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
  rcases hcases with h | h | h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (Fin.ext h))

/-- Splitting a `3`-coloring embedded in `Fin 4` (with `∀ v, χ v ≠ 3`) along any subset `S` of
color `0` yields a triangle-polychromatic coloring `threeColorSplit χ S` with exact class sizes. -/
theorem isTrianglePolychromatic_threeColorSplit {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (χ : G.Coloring (Fin 4)) (h3 : ∀ v : V, χ v ≠ 3)
    (S : Finset V) (hS : ∀ v ∈ S, χ v = 0) :
    IsTrianglePolychromatic G (threeColorSplit χ S) ∧
      #{v : V | threeColorSplit χ S v = true} = #{v : V | χ v = 1} + S.card ∧
      #{v : V | threeColorSplit χ S v = false} =
        #{v : V | χ v = 2} + (#{v : V | χ v = 0} - S.card) := by
  have hpoly : IsTrianglePolychromatic G (threeColorSplit χ S) := by
    rw [isTrianglePolychromatic_iff]
    intro u v w huv hvw huw
    have hne1 : χ u ≠ χ v := χ.valid huv
    have hne2 : χ v ≠ χ w := χ.valid hvw
    have hne3 : χ u ≠ χ w := χ.valid huw
    have hc_of_one : ∀ x : V, χ x = 1 → threeColorSplit χ S x = true := fun x hx ↦ by
      simp [hx]
    have hc_of_two : ∀ x : V, χ x = 2 → threeColorSplit χ S x = false := fun x hx ↦ by
      have hnotS : x ∉ S := fun hxS ↦ absurd ((hS x hxS).symm.trans hx) (by decide)
      simp [hx, hnotS]
    rcases fin4_ne_three_cases (h3 u) with hu | hu | hu <;>
      rcases fin4_ne_three_cases (h3 v) with hv | hv | hv <;>
      rcases fin4_ne_three_cases (h3 w) with hw | hw | hw <;>
      first
      | exact absurd (hu.trans hv.symm) hne1
      | exact absurd (hv.trans hw.symm) hne2
      | exact absurd (hu.trans hw.symm) hne3
      | exact ⟨.inl (hc_of_one _ hu), .inr (.inl (hc_of_two _ hv))⟩
      | exact ⟨.inl (hc_of_one _ hu), .inr (.inr (hc_of_two _ hw))⟩
      | exact ⟨.inr (.inl (hc_of_one _ hv)), .inl (hc_of_two _ hu)⟩
      | exact ⟨.inr (.inl (hc_of_one _ hv)), .inr (.inr (hc_of_two _ hw))⟩
      | exact ⟨.inr (.inr (hc_of_one _ hw)), .inl (hc_of_two _ hu)⟩
      | exact ⟨.inr (.inr (hc_of_one _ hw)), .inr (.inl (hc_of_two _ hv))⟩
  have hdisj : Disjoint (Finset.univ.filter fun v : V ↦ χ v = 1) S := by
    rw [Finset.disjoint_left]
    intro v hv1 hvS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1
    exact absurd (hv1.symm.trans (hS v hvS)) (by decide)
  have htrue : #{v : V | threeColorSplit χ S v = true} = #{v : V | χ v = 1} + S.card := by
    have heq : (Finset.univ.filter fun v : V ↦ threeColorSplit χ S v = true) =
        (Finset.univ.filter fun v : V ↦ χ v = 1) ∪ S := by
      ext v
      simp
    rw [heq, Finset.card_union_of_disjoint hdisj]
  have hSsub : S ⊆ Finset.univ.filter (fun v : V ↦ χ v = 0) := by
    intro v hv
    simp [hS v hv]
  have hSle : S.card ≤ #{v : V | χ v = 0} := Finset.card_le_card hSsub
  have hsum1 := card_filter_true_add_false_bounds (threeColorSplit χ S)
  have hsum2 := card_filter_sum_fin4 χ
  have hzero : #{v : V | χ v = 3} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    exact h3 v
  have hfalse : #{v : V | threeColorSplit χ S v = false} =
      #{v : V | χ v = 2} + (#{v : V | χ v = 0} - S.card) := by
    omega
  exact ⟨hpoly, htrue, hfalse⟩

private lemma exists_antitone_perm_fin3 (f : Fin 3 → ℕ) :
    ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ f k ≤ f j ∧ f j ≤ f i := by
  by_cases h01 : f 0 ≤ f 1 <;> by_cases h12 : f 1 ≤ f 2 <;> by_cases h02 : f 0 ≤ f 2
  · exact ⟨2, 1, 0, by decide, by decide, by decide, h01, h12⟩
  · exfalso; omega
  · exact ⟨1, 2, 0, by decide, by decide, by decide, h02, Nat.le_of_not_ge h12⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, Nat.le_of_not_ge h02, h01⟩
  · exact ⟨2, 0, 1, by decide, by decide, by decide, Nat.le_of_not_ge h01, h02⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, h12, Nat.le_of_not_ge h02⟩
  · exfalso; omega
  · exact ⟨0, 1, 2, by decide, by decide, by decide,
      Nat.le_of_not_ge h12, Nat.le_of_not_ge h01⟩

/-- Every finite properly `3`-colorable simple graph admits a triangle-polychromatic Boolean
coloring of discrepancy at most `1` (the Asayama--Matsumoto `3`-colorable balance lemma). -/
theorem exists_polychromatic_coloring_of_colorable_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (χ : G.Coloring (Fin 3)) :
    ∃ c : V → Bool, IsTrianglePolychromatic G c ∧ coloringDiscrepancy c ≤ 1 := by
  classical
  let f : Fin 3 → ℕ := fun a ↦ #{v : V | χ v = a}
  obtain ⟨i, j, k, hij, hjk, hik, hkj, hji⟩ := exists_antitone_perm_fin3 f
  have htri : ∀ a : Fin 3, a = i ∨ a = j ∨ a = k := by
    intro a
    have ha := a.isLt
    have hi := i.isLt
    have hj := j.isLt
    have hk := k.isLt
    have hij' : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have hjk' : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
    have hik' : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
    simp only [Fin.ext_iff]
    omega
  have hsum : f i + f j + f k = Fintype.card V := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := χ) (s := Finset.univ) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _
    rw [Finset.card_univ] at hfib
    have h3 : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
      ext a; simp [htri a]
    rw [h3, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hfib
    · dsimp [f]; omega
    · simp [hjk]
    · simp [hij, hik]
  set t := Fintype.card V / 2
  have hle_i : t - f j ≤ f i := by omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle_i
  have hS : ∀ v ∈ S, χ v = i := fun v hv ↦ (Finset.mem_filter.mp (hSsub hv)).2
  let map34 : Fin 3 → Fin 4 := fun a ↦ if a = i then 0 else if a = j then 1 else 2
  have hmap0 : ∀ a : Fin 3, map34 a = 0 ↔ a = i := fun a ↦ by
    dsimp [map34]
    split_ifs with ha1 ha2 <;> simp [ha1]
  have hmap1 : ∀ a : Fin 3, map34 a = 1 ↔ a = j := fun a ↦ by
    dsimp [map34]
    split_ifs with ha1 ha2
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (ha1.symm.trans h) hij⟩
    · simp [ha2]
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h ha2⟩
  have hmap2 : ∀ a : Fin 3, map34 a = 2 ↔ a = k := fun a ↦ by
    dsimp [map34]
    split_ifs with ha1 ha2
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (ha1.symm.trans h) hik⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (ha2.symm.trans h) hjk⟩
    · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      rcases htri a with rfl | rfl | rfl
      · exact absurd rfl ha1
      · exact absurd rfl ha2
      · rfl
  have hmap_inj : Function.Injective map34 := fun a b hab ↦ by
    rcases htri a with ha | ha | ha <;> rw [ha] at hab ⊢
    · exact ((hmap0 b).mp (hab.symm.trans ((hmap0 i).mpr rfl))).symm
    · exact ((hmap1 b).mp (hab.symm.trans ((hmap1 j).mpr rfl))).symm
    · exact ((hmap2 b).mp (hab.symm.trans ((hmap2 k).mpr rfl))).symm
  let χ4 : G.Coloring (Fin 4) :=
    Coloring.mk (fun v ↦ map34 (χ v)) fun hadj h ↦ χ.valid hadj (hmap_inj h)
  have h3 : ∀ v : V, χ4 v ≠ 3 := fun v ↦ by
    change map34 (χ v) ≠ 3
    dsimp [map34]
    split_ifs <;> decide
  have hS0 : ∀ v ∈ S, χ4 v = 0 := fun v hv ↦ by
    change map34 (χ v) = 0
    exact (hmap0 (χ v)).mpr (hS v hv)
  have hcard0 : #{v : V | χ4 v = 0} = f i := congrArg Finset.card <| by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hmap0 (χ v)
  have hcard1 : #{v : V | χ4 v = 1} = f j := congrArg Finset.card <| by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hmap1 (χ v)
  have hcard2 : #{v : V | χ4 v = 2} = f k := congrArg Finset.card <| by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hmap2 (χ v)
  obtain ⟨hpoly, htrue, hfalse⟩ := isTrianglePolychromatic_threeColorSplit χ4 h3 S hS0
  refine ⟨threeColorSplit χ4 S, hpoly, ?_⟩
  rw [coloringDiscrepancy_def, htrue, hfalse, hcard0, hcard1, hcard2, hScard]
  omega

end MergingAndSplitting

end Papers.arxiv_2608_21585
