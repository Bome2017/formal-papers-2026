module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Helmut Prodinger, "Letters of a given type in Catalan words: A continued fraction approach",
arXiv:2603.23378 (v2, 2026), https://arxiv.org/abs/2603.23378. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2603_23378.ContinuedFractions

/-!
# Worked Multivariate Expansions and Blecher–Knopfmacher Single-Letter Generating Functions

Formalizes the remainder of Section 2 (lines 217–248) of Helmut Prodinger,
*"Letters of a given type in Catalan words: A continued fraction approach"* (`arXiv:2603.23378v2`):

* **Worked multivariate examples `h_5 / k_5` and `h_3 / k_3`** (`unwoundNum_five_catalan`,
  `unwoundDen_five_catalan`, `firstNLettersGF_five_coeffs`, `firstNLettersGF_three_coeffs`):
  exact 8-term numerator and 13-term denominator of `F(z; v₁, …, v₅)`, and exact multivariate
  series expansions through `z^4` (and `z^3` for `h_3 / k_3`).
* **Blecher–Knopfmacher single-letter generating functions `𝒜_i(z)`** (`singleLetterGF`,
  `blecherDen`, `singleLetterGF_succ_eq_div`, `prod_singleLetterGF_mul_blecherDen`):
  general consecutive-ratio theorem `𝒜_i(z; V) = D_{i-1}(z, V) / D_i(z, V)` for all `i ≥ 1`,
  explicit binomial-continuant representation of `D_m(z, V)`, all ten displayed rational
  formulas `𝒜_1(z), …, 𝒜_{10}(z)` (lines 228–237), and the complete power-series expansion of
  `𝒜_5(z)` through `z^{10}` (lines 241–246).
-/

@[expose] public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2603_23378

section WorkedAndSingleLetter

variable {A : Type*} [CommRing A]

/-! ### Worked multivariate expansions `h_5 / k_5` and `h_3 / k_3` (lines 217–224) -/

/-- Exact 8-term numerator of `h_5 / k_5` with tail `C(z)` displayed in Section 2 (line 218). -/
theorem unwoundNum_five_catalan (v : ℕ → A) :
    unwoundNum v 5 (catalanGF A) =
      1 - PowerSeries.C (v 5) * PowerSeries.X * catalanGF A -
        PowerSeries.C (v 4) * PowerSeries.X -
        PowerSeries.C (v 3) * PowerSeries.X +
        PowerSeries.C (v 3 * v 5) * PowerSeries.X ^ 2 * catalanGF A -
        PowerSeries.C (v 2) * PowerSeries.X +
        PowerSeries.C (v 2 * v 5) * PowerSeries.X ^ 2 * catalanGF A +
        PowerSeries.C (v 2 * v 4) * PowerSeries.X ^ 2 := by
  rw [unwoundNum_def]
  have h1 : ((5 : ℕ) : ℤ) - 1 = 4 := by decide
  have h2 : ((5 : ℕ) : ℤ) - 2 = 3 := by decide
  rw [h1, h2, tableH_four, tableH_three]
  simp only [map_mul]
  ring

/-- Exact 13-term denominator of `h_5 / k_5` with tail `C(z)` displayed in Section 2 (line 218). -/
theorem unwoundDen_five_catalan (v : ℕ → A) :
    unwoundDen v 5 (catalanGF A) =
      1 - PowerSeries.C (v 5) * PowerSeries.X * catalanGF A -
        PowerSeries.C (v 4) * PowerSeries.X -
        PowerSeries.C (v 3) * PowerSeries.X +
        PowerSeries.C (v 3 * v 5) * PowerSeries.X ^ 2 * catalanGF A -
        PowerSeries.C (v 2) * PowerSeries.X +
        PowerSeries.C (v 2 * v 5) * PowerSeries.X ^ 2 * catalanGF A +
        PowerSeries.C (v 2 * v 4) * PowerSeries.X ^ 2 -
        PowerSeries.C (v 1) * PowerSeries.X +
        PowerSeries.C (v 1 * v 5) * PowerSeries.X ^ 2 * catalanGF A +
        PowerSeries.C (v 1 * v 4) * PowerSeries.X ^ 2 +
        PowerSeries.C (v 1 * v 3) * PowerSeries.X ^ 2 -
        PowerSeries.C (v 1 * v 3 * v 5) * PowerSeries.X ^ 3 * catalanGF A := by
  rw [unwoundDen_def]
  have h1 : ((5 : ℕ) : ℤ) - 1 = 4 := by decide
  have h2 : ((5 : ℕ) : ℤ) - 2 = 3 := by decide
  rw [h1, h2, tableK_four, tableK_three]
  simp only [map_mul]
  ring

/-- Stabilization of `firstNLettersGF n v`: for `m ≤ n`, the coefficient of `z^m` in
`F(z; v₁, …, vₙ)` coincides with that of the full multivariate series `catalanWordGF v`. -/
theorem coeff_firstNLettersGF_of_le {m n : ℕ} (hmn : m ≤ n) (v : ℕ → A) :
    PowerSeries.coeff m (firstNLettersGF n v) = PowerSeries.coeff m (catalanWordGF v) := by
  rw [firstNLettersGF_def, coeff_catalanWordGF, coeff_catalanWordGF]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [CatalanWord.weight_def, CatalanWord.weight_def]
  congr 1
  exact List.map_congr_left fun a ha ↦ by
    have han : a ≤ n := le_trans (w.le_length_of_mem ha) hmn
    simp [han]

private lemma catalanWordListsFrom_zero_zero : catalanWordListsFrom 0 0 = [[]] := rfl
private lemma catalanWordListsFrom_zero_one : catalanWordListsFrom 0 1 = [[1]] := rfl
private lemma catalanWordListsFrom_zero_two : catalanWordListsFrom 0 2 = [[1, 1], [1, 2]] := rfl
private lemma catalanWordListsFrom_zero_four :
    catalanWordListsFrom 0 4 =
      [[1, 1, 1, 1], [1, 1, 1, 2], [1, 1, 2, 1], [1, 1, 2, 2], [1, 1, 2, 3],
       [1, 2, 1, 1], [1, 2, 1, 2], [1, 2, 2, 1], [1, 2, 2, 2], [1, 2, 2, 3],
       [1, 2, 3, 1], [1, 2, 3, 2], [1, 2, 3, 3], [1, 2, 3, 4]] := rfl

/-- Exact multivariate coefficients `[z^0] … [z^4]` of `catalanWordGF v` (Section 2, lines
219–223). -/
theorem coeff_catalanWordGF_zero (v : ℕ → A) :
    PowerSeries.coeff 0 (catalanWordGF v) = 1 := by
  rw [coeff_catalanWordGF, sum_catalanWord_weight_eq_list_sum, catalanWordListsFrom_zero_zero]
  simp

theorem coeff_catalanWordGF_one (v : ℕ → A) :
    PowerSeries.coeff 1 (catalanWordGF v) = v 1 := by
  rw [coeff_catalanWordGF, sum_catalanWord_weight_eq_list_sum, catalanWordListsFrom_zero_one]
  simp

theorem coeff_catalanWordGF_two (v : ℕ → A) :
    PowerSeries.coeff 2 (catalanWordGF v) = v 1 * v 2 + v 1 ^ 2 := by
  rw [coeff_catalanWordGF, sum_catalanWord_weight_eq_list_sum, catalanWordListsFrom_zero_two]
  simp
  ring

theorem coeff_catalanWordGF_three (v : ℕ → A) :
    PowerSeries.coeff 3 (catalanWordGF v) =
      v 1 * v 2 * v 3 + v 1 * v 2 ^ 2 + 2 * v 1 ^ 2 * v 2 + v 1 ^ 3 := by
  rw [coeff_catalanWordGF, sum_catalanWord_weight_eq_list_sum, catalanWordListsFrom_zero_three]
  simp
  ring

theorem coeff_catalanWordGF_four (v : ℕ → A) :
    PowerSeries.coeff 4 (catalanWordGF v) =
      3 * v 1 ^ 2 * v 2 ^ 2 + 3 * v 1 ^ 3 * v 2 + 2 * v 1 ^ 2 * v 2 * v 3 +
        2 * v 1 * v 2 ^ 2 * v 3 + v 1 * v 2 * v 3 * v 4 + v 1 * v 2 * v 3 ^ 2 +
        v 1 * v 2 ^ 3 + v 1 ^ 4 := by
  rw [coeff_catalanWordGF, sum_catalanWord_weight_eq_list_sum, catalanWordListsFrom_zero_four]
  simp
  ring

/-- **Displayed power-series expansion of `h_5 / k_5 = F(z; v₁, …, v₅)` through `z^4`**
(Section 2, lines 219–220). -/
theorem firstNLettersGF_five_coeffs (v : ℕ → A) :
    let F5 := unwoundNum v 5 (catalanGF A) * Ring.inverse (unwoundDen v 5 (catalanGF A))
    PowerSeries.coeff 0 F5 = 1 ∧
      PowerSeries.coeff 1 F5 = v 1 ∧
      PowerSeries.coeff 2 F5 = v 1 * v 2 + v 1 ^ 2 ∧
      PowerSeries.coeff 3 F5 =
        v 1 * v 2 * v 3 + v 1 * v 2 ^ 2 + 2 * v 1 ^ 2 * v 2 + v 1 ^ 3 ∧
      PowerSeries.coeff 4 F5 =
        3 * v 1 ^ 2 * v 2 ^ 2 + 3 * v 1 ^ 3 * v 2 + 2 * v 1 ^ 2 * v 2 * v 3 +
          2 * v 1 * v 2 ^ 2 * v 3 + v 1 * v 2 * v 3 * v 4 + v 1 * v 2 * v 3 ^ 2 +
          v 1 * v 2 ^ 3 + v 1 ^ 4 := by
  dsimp only
  rw [← firstNLettersGF_succ_eq_div 4 v]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_firstNLettersGF_of_le (by decide), coeff_catalanWordGF_zero]
  · rw [coeff_firstNLettersGF_of_le (by decide), coeff_catalanWordGF_one]
  · rw [coeff_firstNLettersGF_of_le (by decide), coeff_catalanWordGF_two]
  · rw [coeff_firstNLettersGF_of_le (by decide), coeff_catalanWordGF_three]
  · rw [coeff_firstNLettersGF_of_le (by decide), coeff_catalanWordGF_four]

/-- **Displayed power-series expansion of `h_3 / k_3 = F(z; v₁, v₂, v₃)` through `z^3`**
(Section 2, lines 222–224; the `5` bold terms correspond to `123, 122, 112, 121, 111`). -/
theorem firstNLettersGF_three_coeffs (v : ℕ → A) :
    let F3 := unwoundNum v 3 (catalanGF A) * Ring.inverse (unwoundDen v 3 (catalanGF A))
    PowerSeries.coeff 0 F3 = 1 ∧
      PowerSeries.coeff 1 F3 = v 1 ∧
      PowerSeries.coeff 2 F3 = v 1 * v 2 + v 1 ^ 2 ∧
      PowerSeries.coeff 3 F3 =
        v 1 * v 2 * v 3 + v 1 * v 2 ^ 2 + 2 * v 1 ^ 2 * v 2 + v 1 ^ 3 := by
  dsimp only
  rw [← firstNLettersGF_succ_eq_div 2 v]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeff_firstNLettersGF_of_le (by decide), coeff_catalanWordGF_zero]
  · rw [coeff_firstNLettersGF_of_le (by decide), coeff_catalanWordGF_one]
  · rw [coeff_firstNLettersGF_of_le (by decide), coeff_catalanWordGF_two]
  · rw [coeff_firstNLettersGF_of_le (by decide), coeff_catalanWordGF_three]

/-! ### Blecher–Knopfmacher single-letter generating functions `𝒜_i(z; V)` (lines 226–248) -/

/-- The **Blecher–Knopfmacher single-letter generating function** `𝒜_i(z; V)` obtained by setting
all `v_j = 1` except `v_i = V` (Section 2, lines 226–238). -/
noncomputable def singleLetterGF (i : ℕ) (V : A) : A⟦X⟧ :=
  catalanWordGF (fun j ↦ if j = i then V else 1)

private lemma list_prod_ite_eq_pow_count (i : ℕ) (V : A) :
    ∀ l : List ℕ, (l.map (fun j ↦ if j = i then V else 1)).prod = V ^ l.count i
  | [] => by simp
  | a :: rest => by
    rw [List.map_cons, List.prod_cons, list_prod_ite_eq_pow_count i V rest]
    by_cases h : a = i
    · subst h
      simp [List.count_cons_self, pow_succ']
    · simp [h, List.count_cons_of_ne h]

/-- Coefficient `n` of `singleLetterGF i V` is `∑_{w ∈ CatalanWord n} V^{\text{count}_i(w)}`,
counting Catalan words of semilength `n` according to occurrences of the letter `i`. -/
@[simp]
theorem coeff_singleLetterGF (i : ℕ) (V : A) (n : ℕ) :
    PowerSeries.coeff n (singleLetterGF i V) =
      ∑ w : CatalanWord n, V ^ w.letterCount i := by
  unfold singleLetterGF
  rw [coeff_catalanWordGF]
  exact Finset.sum_congr rfl fun w _ ↦ list_prod_ite_eq_pow_count i V w.letters

/-- Setting `V = 1` in `singleLetterGF i V` recovers `catalanGF A`. -/
@[simp]
theorem singleLetterGF_at_one (i : ℕ) : singleLetterGF i (1 : A) = catalanGF A := by
  unfold singleLetterGF
  simp

/-- Denominator sequence `D_m(z, V)` governing the Blecher–Knopfmacher rational expressions
`𝒜_i(z; V) = D_{i-1}(z, V) / D_i(z, V)` for all `i ≥ 1`:
`D_0 = 1`, `D_1 = 1 - z V C(z)`, and `D_{m+2} = D_{m+1} - z D_m`. -/
noncomputable def blecherDen (V : A) : ℕ → A⟦X⟧
  | 0 => 1
  | 1 => 1 - PowerSeries.C V * PowerSeries.X * catalanGF A
  | m + 2 => blecherDen V (m + 1) - PowerSeries.X * blecherDen V m

@[simp]
theorem blecherDen_zero (V : A) : blecherDen V 0 = 1 := rfl

@[simp]
theorem blecherDen_one (V : A) :
    blecherDen V 1 = 1 - PowerSeries.C V * PowerSeries.X * catalanGF A := rfl

@[simp]
theorem blecherDen_succ_succ (V : A) (m : ℕ) :
    blecherDen V (m + 2) = blecherDen V (m + 1) - PowerSeries.X * blecherDen V m := rfl

@[simp]
theorem constantCoeff_blecherDen (V : A) (m : ℕ) :
    PowerSeries.constantCoeff (blecherDen V m) = 1 := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m _ ih1 => simp [ih1]

theorem isUnit_blecherDen (V : A) (m : ℕ) : IsUnit (blecherDen V m) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_blecherDen]
  exact isUnit_one

/-- Representation of `blecherDen V (m + 1)` via the unweighted Table 1 continuants `k_m(z)`:
`D_{m+1}(z, V) = k_m(z) - z V C(z) · k_{m-1}(z)`. -/
theorem blecherDen_succ_eq_tableK (V : A) (m : ℕ) :
    blecherDen V (m + 1) =
      tableK (fun _ ↦ (1 : A)) (m : ℤ) -
        PowerSeries.C V * PowerSeries.X * catalanGF A *
          tableK (fun _ ↦ (1 : A)) ((m : ℤ) - 1) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp [blecherDen, tableK_one]
    ring
  | more m ih0 ih1 =>
    rw [blecherDen_succ_succ, ih1, ih0]
    have hrec1 := tableK_succ (fun _ ↦ (1 : A)) (m + 1)
    have hrec0 := tableK_succ (fun _ ↦ (1 : A)) m
    have hm1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    have hm2 : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by omega
    rw [hm1] at hrec1
    simp only [tablePartialNum_succ, map_one, one_mul] at hrec1 hrec0
    rw [hm2, hrec1, hrec0, hm1]
    ring

/-- Polynomial-continuant decomposition of `blecherDen V (m + 2)` in terms of `unweightedKPoly`. -/
theorem blecherDen_succ_succ_eq_unweightedKPoly (V : A) (m : ℕ) :
    blecherDen V (m + 2) =
      (unweightedKPoly A (m + 1)).toPowerSeries -
        PowerSeries.C V * PowerSeries.X * catalanGF A *
          (unweightedKPoly A m).toPowerSeries := by
  rw [blecherDen_succ_eq_tableK V (m + 1)]
  have hm1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  rw [hm1, tableK_natCast, tableK_natCast, toPowerSeries_unweightedKPoly,
    toPowerSeries_unweightedKPoly]

/-- **General Blecher–Knopfmacher–Prodinger single-letter theorem** (Section 2, lines 226–238):
for every letter `i = m + 1 ≥ 1` and variable `V`, the single-letter generating function equals
the consecutive continuant ratio `𝒜_{m+1}(z; V) = D_m(z, V) / D_{m+1}(z, V)`. -/
theorem singleLetterGF_succ_eq_div (m : ℕ) (V : A) :
    singleLetterGF (m + 1) V =
      blecherDen V m * Ring.inverse (blecherDen V (m + 1)) := by
  let vS : ℕ → A := fun j ↦ if j = m + 1 then V else 1
  have hv_eq : (fun j ↦ if j ≤ m + 1 then vS j else 1) = vS := by
    funext j
    by_cases hj : j = m + 1
    · subst hj; simp [vS]
    · simp [vS, hj]
  have hF : singleLetterGF (m + 1) V = firstNLettersGF (m + 1) vS := by
    unfold singleLetterGF
    rw [firstNLettersGF_def, hv_eq]
  rw [hF, firstNLettersGF_succ_eq_div]
  have hden : unwoundDen vS (m + 1) (catalanGF A) = blecherDen V (m + 1) := by
    rw [unwoundDen_def, blecherDen_succ_eq_tableK]
    have hm1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    have hm2 : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by omega
    rw [hm1, hm2, tableK_natCast, tableK_natCast]
    have hk1 : tableKNat vS m = tableKNat (fun _ ↦ (1 : A)) m :=
      tableKNat_congr_prefix fun j _ hjm ↦ by
        have hne : j ≠ m + 1 := by omega
        simp [vS, hne]
    have hvS : vS (m + 1) = V := by simp [vS]
    have hk2 : tableK vS ((m : ℤ) - 1) = tableK (fun _ ↦ (1 : A)) ((m : ℤ) - 1) := by
      cases m with
      | zero => rfl
      | succ m' =>
        have hsub : ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℤ) := by omega
        rw [hsub, tableK_natCast, tableK_natCast]
        exact tableKNat_congr_prefix fun j _ hjm ↦ by
          have hne : j ≠ m' + 1 + 1 := by omega
          simp [vS, hne]
    rw [hk1, hvS, hk2]
  have hnum : unwoundNum vS (m + 1) (catalanGF A) = blecherDen V m := by
    rw [unwoundNum_def]
    have hm1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    have hm2 : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by omega
    have hvS : vS (m + 1) = V := by simp [vS]
    rw [hm1, hm2, hvS, tableH_natCast]
    cases m with
    | zero => simp
    | succ m' =>
      rw [blecherDen_succ_eq_tableK V m']
      have hsub : ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℤ) := by omega
      rw [hsub, tableH_natCast, tableK_natCast]
      have hh1 : tableHNat vS (m' + 1) = tableKNat (fun _ ↦ (1 : A)) m' := by
        rw [tableHNat_congr_prefix (v₂ := fun _ ↦ (1 : A))
          (fun j _ hjm ↦ by
            have hne : j ≠ m' + 1 + 1 := by omega
            simp [vS, hne]), tableHNat_one_succ]
      have hh2 : tableHNat vS m' = tableK (fun _ ↦ (1 : A)) ((m' : ℤ) - 1) := by
        rw [tableHNat_congr_prefix (v₂ := fun _ ↦ (1 : A))
          (fun j _ hjm ↦ by
            have hne : j ≠ m' + 1 + 1 := by omega
            simp [vS, hne])]
        cases m' with
        | zero => rfl
        | succ m'' =>
          have hsub2 : ((m'' + 1 : ℕ) : ℤ) - 1 = (m'' : ℤ) := by omega
          rw [hsub2, tableK_natCast, tableHNat_one_succ]
      rw [hh1, hh2]
  rw [hnum, hden]

/-- Clearing-denominator form `𝒜_{m+1}(z; V) · D_{m+1}(z, V) = D_m(z, V)`. -/
theorem singleLetterGF_succ_mul_blecherDen (m : ℕ) (V : A) :
    singleLetterGF (m + 1) V * blecherDen V (m + 1) = blecherDen V m := by
  rw [singleLetterGF_succ_eq_div, mul_assoc,
    Ring.inverse_mul_cancel _ (isUnit_blecherDen V (m + 1)), mul_one]

/-- Telescoping product identity `(∏_{i=1}^m 𝒜_i(z; V)) · D_m(z, V) = 1`. -/
theorem prod_singleLetterGF_mul_blecherDen (m : ℕ) (V : A) :
    (∏ k ∈ Finset.range m, singleLetterGF (k + 1) V) * blecherDen V m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_assoc, singleLetterGF_succ_mul_blecherDen, ih]

/-! ### Explicit rational formulas for `𝒜_1(z), …, 𝒜_{10}(z)` (Section 2, lines 228–237) -/

theorem blecherDen_two (V : A) :
    blecherDen V 2 =
      1 - PowerSeries.C V * PowerSeries.X * catalanGF A - PowerSeries.X := by
  simp [blecherDen]

theorem blecherDen_three (V : A) :
    blecherDen V 3 =
      1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 2 * PowerSeries.X +
        PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A := by
  rw [blecherDen_succ_succ, blecherDen_two, blecherDen_one]
  ring

theorem blecherDen_four (V : A) :
    blecherDen V 4 =
      1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 3 * PowerSeries.X +
        2 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + PowerSeries.X ^ 2 := by
  rw [blecherDen_succ_succ, blecherDen_three, blecherDen_two]
  ring

theorem blecherDen_five (V : A) :
    blecherDen V 5 =
      1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 4 * PowerSeries.X +
        3 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + 3 * PowerSeries.X ^ 2 -
        PowerSeries.C V * PowerSeries.X ^ 3 * catalanGF A := by
  rw [blecherDen_succ_succ, blecherDen_four, blecherDen_three]
  ring

theorem blecherDen_six (V : A) :
    blecherDen V 6 =
      1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 5 * PowerSeries.X +
        4 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + 6 * PowerSeries.X ^ 2 -
        3 * PowerSeries.C V * PowerSeries.X ^ 3 * catalanGF A - PowerSeries.X ^ 3 := by
  rw [blecherDen_succ_succ, blecherDen_five, blecherDen_four]
  ring

theorem blecherDen_seven (V : A) :
    blecherDen V 7 =
      1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 6 * PowerSeries.X +
        5 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + 10 * PowerSeries.X ^ 2 -
        6 * PowerSeries.C V * PowerSeries.X ^ 3 * catalanGF A - 4 * PowerSeries.X ^ 3 +
        PowerSeries.C V * PowerSeries.X ^ 4 * catalanGF A := by
  rw [blecherDen_succ_succ, blecherDen_six, blecherDen_five]
  ring

theorem blecherDen_eight (V : A) :
    blecherDen V 8 =
      1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 7 * PowerSeries.X +
        6 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + 15 * PowerSeries.X ^ 2 -
        10 * PowerSeries.C V * PowerSeries.X ^ 3 * catalanGF A - 10 * PowerSeries.X ^ 3 +
        4 * PowerSeries.C V * PowerSeries.X ^ 4 * catalanGF A + PowerSeries.X ^ 4 := by
  rw [blecherDen_succ_succ, blecherDen_seven, blecherDen_six]
  ring

theorem blecherDen_nine (V : A) :
    blecherDen V 9 =
      1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 8 * PowerSeries.X +
        7 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + 21 * PowerSeries.X ^ 2 -
        15 * PowerSeries.C V * PowerSeries.X ^ 3 * catalanGF A - 20 * PowerSeries.X ^ 3 +
        10 * PowerSeries.C V * PowerSeries.X ^ 4 * catalanGF A + 5 * PowerSeries.X ^ 4 -
        PowerSeries.C V * PowerSeries.X ^ 5 * catalanGF A := by
  rw [blecherDen_succ_succ, blecherDen_eight, blecherDen_seven]
  ring

theorem blecherDen_ten (V : A) :
    blecherDen V 10 =
      1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 9 * PowerSeries.X +
        8 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + 28 * PowerSeries.X ^ 2 -
        21 * PowerSeries.C V * PowerSeries.X ^ 3 * catalanGF A - 35 * PowerSeries.X ^ 3 +
        20 * PowerSeries.C V * PowerSeries.X ^ 4 * catalanGF A + 15 * PowerSeries.X ^ 4 -
        5 * PowerSeries.C V * PowerSeries.X ^ 5 * catalanGF A - PowerSeries.X ^ 5 := by
  rw [blecherDen_succ_succ, blecherDen_nine, blecherDen_eight]
  ring

/-- `𝒜_1(z) = 1 / (1 - z V C)` (Section 2, line 228). -/
theorem singleLetterGF_one_eq (V : A) :
    singleLetterGF 1 V =
      Ring.inverse (1 - PowerSeries.C V * PowerSeries.X * catalanGF A) := by
  rw [singleLetterGF_succ_eq_div 0 V, blecherDen_zero, blecherDen_one, one_mul]

/-- `𝒜_2(z) = (1 - z V C) / (1 - z V C - z)` (Section 2, line 229). -/
theorem singleLetterGF_two_eq (V : A) :
    singleLetterGF 2 V =
      (1 - PowerSeries.C V * PowerSeries.X * catalanGF A) *
        Ring.inverse (1 - PowerSeries.C V * PowerSeries.X * catalanGF A - PowerSeries.X) := by
  rw [singleLetterGF_succ_eq_div 1 V, blecherDen_one, blecherDen_two]

/-- `𝒜_3(z)` rational formula (Section 2, line 230). -/
theorem singleLetterGF_three_eq (V : A) :
    singleLetterGF 3 V =
      (1 - PowerSeries.C V * PowerSeries.X * catalanGF A - PowerSeries.X) *
        Ring.inverse
          (1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 2 * PowerSeries.X +
            PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A) := by
  rw [singleLetterGF_succ_eq_div 2 V, blecherDen_two, blecherDen_three]

/-- `𝒜_4(z)` rational formula (Section 2, line 231). -/
theorem singleLetterGF_four_eq (V : A) :
    singleLetterGF 4 V =
      (1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 2 * PowerSeries.X +
          PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A) *
        Ring.inverse
          (1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 3 * PowerSeries.X +
            2 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + PowerSeries.X ^ 2) := by
  rw [singleLetterGF_succ_eq_div 3 V, blecherDen_three, blecherDen_four]

/-- `𝒜_5(z)` rational formula (Section 2, line 232). -/
theorem singleLetterGF_five_eq (V : A) :
    singleLetterGF 5 V =
      (1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 3 * PowerSeries.X +
          2 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + PowerSeries.X ^ 2) *
        Ring.inverse
          (1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 4 * PowerSeries.X +
            3 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + 3 * PowerSeries.X ^ 2 -
            PowerSeries.C V * PowerSeries.X ^ 3 * catalanGF A) := by
  rw [singleLetterGF_succ_eq_div 4 V, blecherDen_four, blecherDen_five]

/-- `𝒜_6(z)` rational formula (Section 2, line 233). -/
theorem singleLetterGF_six_eq (V : A) :
    singleLetterGF 6 V =
      (1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 4 * PowerSeries.X +
          3 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + 3 * PowerSeries.X ^ 2 -
          PowerSeries.C V * PowerSeries.X ^ 3 * catalanGF A) *
        Ring.inverse
          (1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 5 * PowerSeries.X +
            4 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + 6 * PowerSeries.X ^ 2 -
            3 * PowerSeries.C V * PowerSeries.X ^ 3 * catalanGF A - PowerSeries.X ^ 3) := by
  rw [singleLetterGF_succ_eq_div 5 V, blecherDen_five, blecherDen_six]

/-- `𝒜_7(z)` rational formula (Section 2, line 234). -/
theorem singleLetterGF_seven_eq (V : A) :
    singleLetterGF 7 V =
      (1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 5 * PowerSeries.X +
          4 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + 6 * PowerSeries.X ^ 2 -
          3 * PowerSeries.C V * PowerSeries.X ^ 3 * catalanGF A - PowerSeries.X ^ 3) *
        Ring.inverse
          (1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 6 * PowerSeries.X +
            5 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + 10 * PowerSeries.X ^ 2 -
            6 * PowerSeries.C V * PowerSeries.X ^ 3 * catalanGF A - 4 * PowerSeries.X ^ 3 +
            PowerSeries.C V * PowerSeries.X ^ 4 * catalanGF A) := by
  rw [singleLetterGF_succ_eq_div 6 V, blecherDen_six, blecherDen_seven]

/-- `𝒜_8(z)` rational formula (Section 2, line 235). -/
theorem singleLetterGF_eight_eq (V : A) :
    singleLetterGF 8 V =
      (1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 6 * PowerSeries.X +
          5 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + 10 * PowerSeries.X ^ 2 -
          6 * PowerSeries.C V * PowerSeries.X ^ 3 * catalanGF A - 4 * PowerSeries.X ^ 3 +
          PowerSeries.C V * PowerSeries.X ^ 4 * catalanGF A) *
        Ring.inverse
          (1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 7 * PowerSeries.X +
            6 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + 15 * PowerSeries.X ^ 2 -
            10 * PowerSeries.C V * PowerSeries.X ^ 3 * catalanGF A - 10 * PowerSeries.X ^ 3 +
            4 * PowerSeries.C V * PowerSeries.X ^ 4 * catalanGF A + PowerSeries.X ^ 4) := by
  rw [singleLetterGF_succ_eq_div 7 V, blecherDen_seven, blecherDen_eight]

/-- `𝒜_9(z)` rational formula (Section 2, line 236). -/
theorem singleLetterGF_nine_eq (V : A) :
    singleLetterGF 9 V =
      (1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 7 * PowerSeries.X +
          6 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + 15 * PowerSeries.X ^ 2 -
          10 * PowerSeries.C V * PowerSeries.X ^ 3 * catalanGF A - 10 * PowerSeries.X ^ 3 +
          4 * PowerSeries.C V * PowerSeries.X ^ 4 * catalanGF A + PowerSeries.X ^ 4) *
        Ring.inverse
          (1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 8 * PowerSeries.X +
            7 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + 21 * PowerSeries.X ^ 2 -
            15 * PowerSeries.C V * PowerSeries.X ^ 3 * catalanGF A - 20 * PowerSeries.X ^ 3 +
            10 * PowerSeries.C V * PowerSeries.X ^ 4 * catalanGF A + 5 * PowerSeries.X ^ 4 -
            PowerSeries.C V * PowerSeries.X ^ 5 * catalanGF A) := by
  rw [singleLetterGF_succ_eq_div 8 V, blecherDen_eight, blecherDen_nine]

/-- `𝒜_{10}(z)` rational formula (Section 2, line 237). -/
theorem singleLetterGF_ten_eq (V : A) :
    singleLetterGF 10 V =
      (1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 8 * PowerSeries.X +
          7 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + 21 * PowerSeries.X ^ 2 -
          15 * PowerSeries.C V * PowerSeries.X ^ 3 * catalanGF A - 20 * PowerSeries.X ^ 3 +
          10 * PowerSeries.C V * PowerSeries.X ^ 4 * catalanGF A + 5 * PowerSeries.X ^ 4 -
          PowerSeries.C V * PowerSeries.X ^ 5 * catalanGF A) *
        Ring.inverse
          (1 - PowerSeries.C V * PowerSeries.X * catalanGF A - 9 * PowerSeries.X +
            8 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A + 28 * PowerSeries.X ^ 2 -
            21 * PowerSeries.C V * PowerSeries.X ^ 3 * catalanGF A - 35 * PowerSeries.X ^ 3 +
            20 * PowerSeries.C V * PowerSeries.X ^ 4 * catalanGF A + 15 * PowerSeries.X ^ 4 -
            5 * PowerSeries.C V * PowerSeries.X ^ 5 * catalanGF A - PowerSeries.X ^ 5) := by
  rw [singleLetterGF_succ_eq_div 9 V, blecherDen_nine, blecherDen_ten]

/-! ### Complete power-series expansion of `𝒜_5(z)` through `z^{10}` (Section 2, lines 241–246) -/

private lemma catalan_small_vals :
    catalan 0 = 1 ∧ catalan 1 = 1 ∧ catalan 2 = 2 ∧ catalan 3 = 5 ∧ catalan 4 = 14 ∧
      catalan 5 = 42 ∧ catalan 6 = 132 ∧ catalan 7 = 429 ∧ catalan 8 = 1430 ∧
      catalan 9 = 4862 := by
  refine ⟨catalan_zero, catalan_one, catalan_two, catalan_three, ?_⟩
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom]
  decide

private lemma coeff_X_sq_mul_catalanGF (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ 2 * catalanGF A) =
      if 2 ≤ n then (catalan (n - 2) : A) else 0 := by
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  | succ k =>
    rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul]
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      simp
    | succ r =>
      have hr2 : 2 ≤ r + 1 + 1 := by omega
      rw [PowerSeries.coeff_succ_X_mul, coeff_catalanGF]
      simp [hr2]

private lemma coeff_blecherDen_four (V : A) (n : ℕ) :
    PowerSeries.coeff n (blecherDen V 4) =
      (if n = 0 then 1 else 0) - 3 * (if n = 1 then 1 else 0) +
        (if n = 2 then 1 else 0) -
        (if 1 ≤ n then V * (catalan (n - 1) : A) else 0) +
        (if 2 ≤ n then 2 * V * (catalan (n - 2) : A) else 0) := by
  rw [blecherDen_four]
  have hX : PowerSeries.coeff n (PowerSeries.X : A⟦X⟧) = if n = 1 then 1 else 0 := by
    rw [PowerSeries.coeff_X]
  have hX2 : PowerSeries.coeff n (PowerSeries.X ^ 2 : A⟦X⟧) = if n = 2 then 1 else 0 := by
    rw [PowerSeries.coeff_X_pow]
  have hC1 : PowerSeries.coeff n (PowerSeries.C V * PowerSeries.X * catalanGF A) =
      if 1 ≤ n then V * (catalan (n - 1) : A) else 0 := by
    cases n with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ m =>
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_catalanGF]
      simp
  have hC2 : PowerSeries.coeff n (2 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A) =
      if 2 ≤ n then 2 * V * (catalan (n - 2) : A) else 0 := by
    have hrw : 2 * PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A =
        PowerSeries.C (2 * V) * (PowerSeries.X ^ 2 * catalanGF A) := by
      rw [map_mul, map_ofNat]
      ring
    rw [hrw, PowerSeries.coeff_C_mul, coeff_X_sq_mul_catalanGF]
    by_cases h2 : 2 ≤ n <;> simp [h2, mul_assoc]
  have h3 : PowerSeries.coeff n (3 * PowerSeries.X : A⟦X⟧) = 3 * (if n = 1 then 1 else 0) := by
    rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul, hX]
  simp only [map_add, map_sub, PowerSeries.coeff_one, hX2, hC1, hC2, h3]
  ring

private lemma coeff_blecherDen_five (V : A) (n : ℕ) :
    PowerSeries.coeff n (blecherDen V 5) =
      (if n = 0 then 1 else 0) - 4 * (if n = 1 then 1 else 0) +
        3 * (if n = 2 then 1 else 0) -
        (if 1 ≤ n then V * (catalan (n - 1) : A) else 0) +
        (if 2 ≤ n then 3 * V * (catalan (n - 2) : A) else 0) -
        (if 3 ≤ n then V * (catalan (n - 3) : A) else 0) := by
  rw [blecherDen_succ_succ, map_sub, coeff_blecherDen_four]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
    simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, blecherDen_three]
    have hX : PowerSeries.coeff m (PowerSeries.X : A⟦X⟧) = if m = 1 then 1 else 0 := by
      rw [PowerSeries.coeff_X]
    have h2X : PowerSeries.coeff m (2 * PowerSeries.X : A⟦X⟧) = 2 * (if m = 1 then 1 else 0) := by
      rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul, hX]
    have hC1 : PowerSeries.coeff m (PowerSeries.C V * PowerSeries.X * catalanGF A) =
        if 1 ≤ m then V * (catalan (m - 1) : A) else 0 := by
      cases m with
      | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
      | succ k =>
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_catalanGF]
        simp
    have hC2 : PowerSeries.coeff m (PowerSeries.C V * PowerSeries.X ^ 2 * catalanGF A) =
        if 2 ≤ m then V * (catalan (m - 2) : A) else 0 := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_sq_mul_catalanGF]
      by_cases h2 : 2 ≤ m <;> simp [h2]
    simp only [map_add, map_sub, PowerSeries.coeff_one, h2X, hC1, hC2]
    cases m with
    | zero => simp; ring
    | succ k =>
      cases k with
      | zero => simp; ring
      | succ l =>
        cases l with
        | zero => simp; ring
        | succ r => simp; ring

private lemma eq_coeff_of_mul_unit_eq_up_to {F P D : A⟦X⟧}
    (hD : PowerSeries.constantCoeff D = 1) (N : ℕ)
    (hmul : ∀ n ≤ N, PowerSeries.coeff n (F * D) = PowerSeries.coeff n (P * D)) :
    ∀ n ≤ N, PowerSeries.coeff n F = PowerSeries.coeff n P := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have heq := hmul n hn
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ] at heq
    have htail :
        ∑ k ∈ Finset.range n, PowerSeries.coeff k F * PowerSeries.coeff (n - k) D =
          ∑ k ∈ Finset.range n, PowerSeries.coeff k P * PowerSeries.coeff (n - k) D := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [ih k hkn (le_trans hkn.le hn)]
    rw [htail, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, hD,
      mul_one, mul_one] at heq
    exact add_left_cancel heq

/-- **Complete power-series expansion of `𝒜_5(z)` through `z^{10}`** (Section 2, lines 241–246):
verifies every polynomial coefficient in `V` up to semilength `10` over any commutative ring `A`. -/
theorem singleLetterGF_five_coeffs (V : A) :
    PowerSeries.coeff 0 (singleLetterGF 5 V) = 1 ∧
      PowerSeries.coeff 1 (singleLetterGF 5 V) = 1 ∧
      PowerSeries.coeff 2 (singleLetterGF 5 V) = 2 ∧
      PowerSeries.coeff 3 (singleLetterGF 5 V) = 5 ∧
      PowerSeries.coeff 4 (singleLetterGF 5 V) = 14 ∧
      PowerSeries.coeff 5 (singleLetterGF 5 V) = 41 + V ∧
      PowerSeries.coeff 6 (singleLetterGF 5 V) = 122 + 9 * V + V ^ 2 ∧
      PowerSeries.coeff 7 (singleLetterGF 5 V) = 365 + 52 * V + 11 * V ^ 2 + V ^ 3 ∧
      PowerSeries.coeff 8 (singleLetterGF 5 V) =
        1094 + 247 * V + 75 * V ^ 2 + 13 * V ^ 3 + V ^ 4 ∧
      PowerSeries.coeff 9 (singleLetterGF 5 V) =
        3281 + 1053 * V + 410 * V ^ 2 + 102 * V ^ 3 + 15 * V ^ 4 + V ^ 5 ∧
      PowerSeries.coeff 10 (singleLetterGF 5 V) =
        9842 + 4199 * V + 1975 * V ^ 2 + 629 * V ^ 3 + 133 * V ^ 4 + 17 * V ^ 5 + V ^ 6 := by
  let c : ℕ → A
    | 0 => 1
    | 1 => 1
    | 2 => 2
    | 3 => 5
    | 4 => 14
    | 5 => 41 + V
    | 6 => 122 + 9 * V + V ^ 2
    | 7 => 365 + 52 * V + 11 * V ^ 2 + V ^ 3
    | 8 => 1094 + 247 * V + 75 * V ^ 2 + 13 * V ^ 3 + V ^ 4
    | 9 => 3281 + 1053 * V + 410 * V ^ 2 + 102 * V ^ 3 + 15 * V ^ 4 + V ^ 5
    | 10 => 9842 + 4199 * V + 1975 * V ^ 2 + 629 * V ^ 3 + 133 * V ^ 4 + 17 * V ^ 5 + V ^ 6
    | _ => 0
  let P : A⟦X⟧ := PowerSeries.mk c
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩ := catalan_small_vals
  have hmain : ∀ n ≤ 10, PowerSeries.coeff n (singleLetterGF 5 V) = PowerSeries.coeff n P := by
    apply eq_coeff_of_mul_unit_eq_up_to (constantCoeff_blecherDen V 5) 10
    intro n hn
    rw [singleLetterGF_succ_mul_blecherDen 4 V, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
        n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.succ_eq_add_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, P,
        PowerSeries.coeff_mk, c, coeff_blecherDen_five, coeff_blecherDen_four,
        hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9,
        ↓reduceIte, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd,
        Nat.cast_one, Nat.cast_ofNat] <;>
      ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [P, c] using hmain 0 (by decide)
  · simpa [P, c] using hmain 1 (by decide)
  · simpa [P, c] using hmain 2 (by decide)
  · simpa [P, c] using hmain 3 (by decide)
  · simpa [P, c] using hmain 4 (by decide)
  · simpa [P, c] using hmain 5 (by decide)
  · simpa [P, c] using hmain 6 (by decide)
  · simpa [P, c] using hmain 7 (by decide)
  · simpa [P, c] using hmain 8 (by decide)
  · simpa [P, c] using hmain 9 (by decide)
  · simpa [P, c] using hmain 10 (by decide)

end WorkedAndSingleLetter

end Papers.arxiv_2603_23378
