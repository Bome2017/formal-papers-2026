module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kupavskii, Fedor Noskov, Georgy
   Sokolov, Nikolai Terekhov, "Families that intersect in an arithmetic progression",
   arXiv:2610.26243 (v1), https://arxiv.org/abs/2610.26243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2610_26243/README.md.
-/

public import PaperLib.Combinatorics.SetFamily.ArithmeticProgression
public import PaperLib.Combinatorics.SetFamily.Katona

/-!
# Section 1 Background: Katona's Theorem and the Simonovits–Sós Conjecture

Formalizes the Section 1 background of Andrey Kupavskii, Fedor Noskov, Georgy Sokolov, and Nikolai
Terekhov, *Families that intersect in an arithmetic progression* (`arXiv:2610.26243v1`):

1. **Katona's non-uniform `k`-intersection theorem**: both even-parity (`n + k = 2 * s`) and
   odd-parity (`n + k = 2 * s + 1`) upper bounds on `Finset (Fin n)` and on families of subsets
   of `Icc 1 n` (`Finset ℕ`), together with explicit extremal attainment via
   `Finset.katonaEvenFamily` and `Finset.katonaOddFamily`.
2. **Asymptotic density of Katona's extremal bound**: proves
   `((2 * m).choose m : ℝ) ^ 2 / ((4 : ℝ) ^ m) ^ 2 ≤ 1 / (2 * m + 1)`, deduces
   `(n.choose (n / 2) : ℝ) / 2 ^ n → 0`, and establishes that the uniform cube measure of
   Katona's extremal families converges to `1 / 2` as `n → ∞` for fixed `k ≥ 1`.
3. **Simonovits–Sós Conjecture**: connects directly to the canonical predicate
   `Finset.SimonovitsSosConjecture` and provides bridges to explicit `3`-AP intersection on
   `Icc 1 n`, the uniform cube measure `1 / 8` bound, and convergence of `m_{3, n} → 1 / 8`.

## Main declarations

- `Finset.katona_intersection_even`, `Finset.katona_intersection_odd`: Katona's `k`-intersection
  theorem on `Finset (Fin n)` in even and odd parity forms.
- `Finset.katona_intersection_icc_even`, `Finset.katona_intersection_icc_odd`: Katona's
  `k`-intersection theorem for families of subsets of `Icc 1 n` via `Finset.finSubsetOfIccOne`.
- `Finset.exists_katona_extremal`, `Finset.exists_katona_extremal_icc`: attainment of
  `Finset.katonaBound n k` for `1 ≤ k ≤ n`.
- `Finset.tendsto_uniformCubeMeasure_katonaBound_half`,
  `Finset.tendsto_uniformCubeMeasure_eq_half_of_card_eq_katonaBound`: asymptotic limit `1 / 2` of
  `(katonaBound n k : ℝ) / 2 ^ n` and of any extremal sequence as `n → ∞`.
- `Finset.simonovitsSosConjecture_iff_icc_threeAP`,
  `Finset.simonovitsSosConjecture_iff_uniformCubeMeasure`,
  `Finset.simonovitsSosConjecture_iff_tendsto_apIntersectingMaxDensity`: Section 1 bridges from
  `Finset.SimonovitsSosConjecture` to explicit `3`-AP intersection on `Icc 1 n`, uniform cube
  measure bounds, and `m_{3, n} → 1 / 8`.

## Source correspondence

From `Families_that_intersect_in_an_arithmetic_progression.tex`
(`arXiv:2610.26243v1`, Section 1, lines 64–95):

-  (Theorem 1.1): `Finset.katona_intersection_even`,
  `Finset.katona_intersection_odd`, `Finset.katona_intersection_icc_even`,
  `Finset.katona_intersection_icc_odd`.
- Section 1 extremal attainment and asymptotic limit (lines 72–74):
  `Finset.exists_katona_extremal`, `Finset.exists_katona_extremal_icc`,
  `Finset.tendsto_uniformCubeMeasure_katonaBound_half`,
  `Finset.tendsto_uniformCubeMeasure_eq_half_of_card_eq_katonaBound`.
-  (Conjecture 1.2, Simonovits–Sós): `Finset.SimonovitsSosConjecture`,
  `Finset.simonovitsSosConjecture_iff_icc`, `Finset.simonovitsSosConjecture_iff_icc_threeAP`,
  `Finset.simonovitsSosConjecture_iff_uniformCubeMeasure`,
  `Finset.simonovitsSosConjecture_iff_apIntersectingLimitDensity_eq`,
  `Finset.simonovitsSosConjecture_iff_tendsto_apIntersectingMaxDensity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Finset

/-! ### 1. Katona's non-uniform `k`-intersection theorem and extremal attainment -/

section KatonaBackground

/-- Katona's non-uniform `k`-intersection bound on `Fin n` in the even parity case `n + k = 2 * s`:
for `1 ≤ k ≤ n`, any `k`-intersecting family `ℱ` satisfies `#ℱ ≤ ∑ i ∈ Icc s n, n.choose i`. -/
theorem katona_intersection_even {n k s : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hsum : n + k = 2 * s)
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).IsTIntersecting k) :
    #ℱ ≤ ∑ i ∈ Icc s n, n.choose i := by
  have heven : Even (Fintype.card (Fin n) + k) := ⟨s, by rw [Fintype.card_fin]; omega⟩
  have hle := card_le_sum_choose_of_isTIntersecting_even hk
    (by simpa [Fintype.card_fin] using hkn) heven hℱ
  simpa [Fintype.card_fin, show (n + k) / 2 = s by omega] using hle

/-- Katona's non-uniform `k`-intersection bound on `Fin n` in the odd parity case
`n + k = 2 * s + 1`: for `1 ≤ k ≤ n`, any `k`-intersecting family `ℱ` satisfies
`#ℱ ≤ (n - 1).choose s + ∑ i ∈ Icc (s + 1) n, n.choose i`. -/
theorem katona_intersection_odd {n k s : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hsum : n + k = 2 * s + 1) {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).IsTIntersecting k) :
    #ℱ ≤ (n - 1).choose s + ∑ i ∈ Icc (s + 1) n, n.choose i := by
  have hodd : Odd (Fintype.card (Fin n) + k) := ⟨s, by rw [Fintype.card_fin]; exact hsum⟩
  have hle := card_le_sum_choose_add_choose_of_isTIntersecting_odd hk
    (by simpa [Fintype.card_fin] using hkn) hodd hℱ
  rw [Fintype.card_fin, show (n + k + 1) / 2 = s + 1 by omega,
    show (n + k - 1) / 2 = s by omega, add_comm] at hle
  exact hle

private lemma card_image_finSubsetOfIccOne {n : ℕ} {ℱ : Finset (Finset ℕ)}
    (hsub : ∀ F ∈ ℱ, F ⊆ Icc 1 n) :
    #(ℱ.image (finSubsetOfIccOne n)) = #ℱ := by
  refine card_image_of_injOn fun F₁ hF₁ F₂ hF₂ hEq ↦ ?_
  have h1 := congrArg (iccOneOfFinSubset n) hEq
  rwa [iccOneOfFinSubset_finSubsetOfIccOne (hsub F₁ (mem_coe.mp hF₁)),
    iccOneOfFinSubset_finSubsetOfIccOne (hsub F₂ (mem_coe.mp hF₂))] at h1

private lemma isTIntersecting_image_finSubsetOfIccOne {n k : ℕ} {ℱ : Finset (Finset ℕ)}
    (hsub : ∀ F ∈ ℱ, F ⊆ Icc 1 n) (hinter : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, k ≤ #(F₁ ∩ F₂)) :
    ((ℱ.image (finSubsetOfIccOne n) : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))).IsTIntersecting k := by
  intro A hA B hB
  rcases mem_image.mp (mem_coe.mp hA) with ⟨F₁, hF₁, rfl⟩
  rcases mem_image.mp (mem_coe.mp hB) with ⟨F₂, hF₂, rfl⟩
  rw [← finSubsetOfIccOne_inter,
    card_finSubsetOfIccOne (inter_subset_left.trans (hsub F₁ hF₁))]
  exact hinter F₁ hF₁ F₂ hF₂

/-- Katona's non-uniform `k`-intersection bound on `Icc 1 n` in the even parity case
`n + k = 2 * s`: for `1 ≤ k ≤ n`, any family `ℱ` of subsets of `Icc 1 n` with
`k ≤ #(F₁ ∩ F₂)` for all `F₁, F₂ ∈ ℱ` satisfies `#ℱ ≤ ∑ i ∈ Icc s n, n.choose i`. -/
theorem katona_intersection_icc_even {n k s : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hsum : n + k = 2 * s) {ℱ : Finset (Finset ℕ)} (hsub : ∀ F ∈ ℱ, F ⊆ Icc 1 n)
    (hinter : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, k ≤ #(F₁ ∩ F₂)) :
    #ℱ ≤ ∑ i ∈ Icc s n, n.choose i := by
  rw [← card_image_finSubsetOfIccOne hsub]
  exact katona_intersection_even hk hkn hsum
    (isTIntersecting_image_finSubsetOfIccOne hsub hinter)

/-- Katona's non-uniform `k`-intersection bound on `Icc 1 n` in the odd parity case
`n + k = 2 * s + 1`: for `1 ≤ k ≤ n`, any family `ℱ` of subsets of `Icc 1 n` with
`k ≤ #(F₁ ∩ F₂)` for all `F₁, F₂ ∈ ℱ` satisfies
`#ℱ ≤ (n - 1).choose s + ∑ i ∈ Icc (s + 1) n, n.choose i`. -/
theorem katona_intersection_icc_odd {n k s : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hsum : n + k = 2 * s + 1) {ℱ : Finset (Finset ℕ)} (hsub : ∀ F ∈ ℱ, F ⊆ Icc 1 n)
    (hinter : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, k ≤ #(F₁ ∩ F₂)) :
    #ℱ ≤ (n - 1).choose s + ∑ i ∈ Icc (s + 1) n, n.choose i := by
  rw [← card_image_finSubsetOfIccOne hsub]
  exact katona_intersection_odd hk hkn hsum
    (isTIntersecting_image_finSubsetOfIccOne hsub hinter)

/-- Attainment of Katona's bound on `Fin n`: for `1 ≤ k ≤ n`, either `katonaEvenFamily (Fin n) k`
or `katonaOddFamily ⟨0, _⟩ k` is `k`-intersecting and has cardinality `katonaBound n k`. -/
theorem exists_katona_extremal {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ ℱ : Finset (Finset (Fin n)),
      (ℱ : Set (Finset (Fin n))).IsTIntersecting k ∧ #ℱ = katonaBound n k := by
  rcases Nat.even_or_odd (n + k) with heven | hodd
  · have heven' : Even (Fintype.card (Fin n) + k) := by simpa [Fintype.card_fin] using heven
    refine ⟨katonaEvenFamily (Fin n) k, isTIntersecting_katonaEvenFamily heven', ?_⟩
    rw [card_katonaEvenFamily, katonaBound_of_even heven, Fintype.card_fin]
  · have hodd' : Odd (Fintype.card (Fin n) + k) := by simpa [Fintype.card_fin] using hodd
    let x₀ : Fin n := ⟨0, hk.trans hkn⟩
    refine ⟨katonaOddFamily x₀ k, isTIntersecting_katonaOddFamily x₀ hodd', ?_⟩
    rw [card_katonaOddFamily, katonaBound_of_odd hodd, Fintype.card_fin]

/-- Attainment of Katona's bound on subsets of `Icc 1 n` for `1 ≤ k ≤ n`. -/
theorem exists_katona_extremal_icc {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ ℱ : Finset (Finset ℕ),
      (∀ F ∈ ℱ, F ⊆ Icc 1 n) ∧
      (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, k ≤ #(F₁ ∩ F₂)) ∧
      #ℱ = katonaBound n k := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_katona_extremal hk hkn
  refine ⟨ℱ.image (iccOneOfFinSubset n), ?_, ?_, ?_⟩
  · intro F hF
    rcases mem_image.mp hF with ⟨A, _, rfl⟩
    exact iccOneOfFinSubset_subset_Icc n A
  · intro F₁ hF₁ F₂ hF₂
    rcases mem_image.mp hF₁ with ⟨A₁, hA₁, rfl⟩
    rcases mem_image.mp hF₂ with ⟨A₂, hA₂, rfl⟩
    rw [← iccOneOfFinSubset_inter, card_iccOneOfFinSubset]
    exact hℱ hA₁ hA₂
  · rw [card_image_of_injective _ fun A₁ A₂ hEq ↦ by
      simpa using congrArg (finSubsetOfIccOne n) hEq, hcard]

end KatonaBackground

/-! ### 2. Asymptotic density of Katona's extremal families -/

section AsymptoticDensity

private lemma choose_two_mul_succ (m : ℕ) :
    (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ,
    show (2 * m + 1).choose m.succ = (2 * m + 1).choose m by
      rw [Nat.succ_eq_add_one, ← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1),
        show 2 * m + 1 - (m + 1) = m by omega],
    ← two_mul]

private lemma succ_mul_two_mul_choose_succ (m : ℕ) :
    (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have hmul := Nat.choose_mul_succ_eq (2 * m) m
  rw [show 2 * m + 1 - m = m + 1 by omega] at hmul
  rw [choose_two_mul_succ]
  calc (m + 1) * (2 * (2 * m + 1).choose m)
      = 2 * ((2 * m + 1).choose m * (m + 1)) := by ring
    _ = 2 * ((2 * m).choose m * (2 * m + 1)) := by rw [hmul]
    _ = 2 * (2 * m + 1) * (2 * m).choose m := by ring

private lemma central_choose_sq_div_four_pow_sq_le (m : ℕ) :
    ((2 * m).choose m : ℝ) ^ 2 / ((4 : ℝ) ^ m) ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
    have hm3 : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 1 := by positivity
    have hrec_nat := succ_mul_two_mul_choose_succ m
    have hrec : ((2 * (m + 1)).choose (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) := by
      have hcast : ((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
        exact_mod_cast hrec_nat
      have hm_succ : (m : ℝ) + 1 ≠ 0 := by positivity
      have hpow : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by ring
      rw [hpow]
      calc ((2 * (m + 1)).choose (m + 1) : ℝ) / (4 * (4 : ℝ) ^ m)
          = (((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ)) /
              (4 * ((m : ℝ) + 1) * (4 : ℝ) ^ m) := by field_simp
        _ = (2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ)) /
              (4 * ((m : ℝ) + 1) * (4 : ℝ) ^ m) := by rw [hcast]
        _ = ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
              (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) := by field_simp; ring
    have hsq_eq : ((2 * (m + 1)).choose (m + 1) : ℝ) ^ 2 / ((4 : ℝ) ^ (m + 1)) ^ 2 =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 *
          (((2 * m).choose m : ℝ) ^ 2 / ((4 : ℝ) ^ m) ^ 2) := by
      rw [← div_pow, hrec, mul_pow, div_pow]
      congr 1
      rw [div_pow]
    have hstep : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (1 / (2 * (m : ℝ) + 1)) ≤
        1 / (2 * ((m : ℝ) + 1) + 1) := by
      have hred : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (1 / (2 * (m : ℝ) + 1)) =
          (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) ^ 2 := by
        field_simp
      rw [hred, div_le_div_iff₀ (by positivity) hm3]
      nlinarith
    push_cast
    calc ((2 * (m + 1)).choose (m + 1) : ℝ) ^ 2 / ((4 : ℝ) ^ (m + 1)) ^ 2
        = ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 *
            (((2 * m).choose m : ℝ) ^ 2 / ((4 : ℝ) ^ m) ^ 2) := hsq_eq
      _ ≤ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (1 / (2 * (m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ ≤ 1 / (2 * ((m : ℝ) + 1) + 1) := hstep

private lemma middle_choose_div_two_pow_sq_le (n : ℕ) :
    ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n) ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : m + m = 2 * m := by omega
    rw [hm, show (2 * m) / 2 = m by omega, div_pow]
    have hpow : ((2 : ℝ) ^ (2 * m)) ^ 2 = ((4 : ℝ) ^ m) ^ 2 := by
      rw [pow_mul]; norm_num
    rw [hpow]
    exact (central_choose_sq_div_four_pow_sq_le m).trans_eq (by push_cast; ring_nf)
  · rw [show (2 * m + 1) / 2 = m by omega]
    have hch := choose_two_mul_succ m
    have heq : ((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1) =
        ((2 * (m + 1)).choose (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) := by
      have hch' : ((2 * (m + 1)).choose (m + 1) : ℝ) = 2 * ((2 * m + 1).choose m : ℝ) := by
        exact_mod_cast hch
      have hpow : (4 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ (2 * m + 1) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        ring
      rw [hch', hpow]
      field_simp
    rw [heq, div_pow]
    refine (central_choose_sq_div_four_pow_sq_le (m + 1)).trans ?_
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast
    linarith

private lemma tendsto_middle_choose_div_two_pow_zero :
    Filter.Tendsto (fun n : ℕ ↦ (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun n : ℕ ↦ ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n) ^ 2)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun n ↦ sq_nonneg _) middle_choose_div_two_pow_sq_le
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun n ↦ ?_
  exact Real.sqrt_sq (by positivity)

private lemma sum_Icc_choose_symm {n s : ℕ} (hsn : s ≤ n) :
    ∑ i ∈ Icc s n, n.choose i = ∑ j ∈ Icc 0 (n - s), n.choose j := by
  refine sum_nbij' (fun i ↦ n - i) (fun j ↦ n - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_Icc] at hi ⊢; omega
  · intro j hj; rw [mem_Icc] at hj ⊢; omega
  · intro i hi; rw [mem_Icc] at hi; omega
  · intro j hj; rw [mem_Icc] at hj; omega
  · intro i hi; rw [mem_Icc] at hi; exact (Nat.choose_symm hi.2).symm

private lemma sum_Icc_zero_choose (n : ℕ) :
    ∑ i ∈ Icc 0 n, n.choose i = 2 ^ n := by
  rw [show Icc 0 n = range (n + 1) by ext i; simp only [mem_Icc, mem_range]; omega,
    Nat.sum_range_choose]

private lemma sum_Ico_choose_le_mul_middle (n a b : ℕ) :
    ∑ i ∈ Ico a b, n.choose i ≤ (b - a) * n.choose (n / 2) := by
  calc ∑ i ∈ Ico a b, n.choose i
      ≤ ∑ _ ∈ Ico a b, n.choose (n / 2) := sum_le_sum fun i _ ↦ Nat.choose_le_middle i n
    _ = (b - a) * n.choose (n / 2) := by rw [sum_const, Nat.card_Ico, smul_eq_mul]

private lemma two_mul_sum_Icc_add_gap {n t : ℕ} (htn : t ≤ n) (hnt : n - t < t) :
    2 * (∑ i ∈ Icc t n, n.choose i) + ∑ i ∈ Ico (n - t + 1) t, n.choose i = 2 ^ n := by
  have hsymm := sum_Icc_choose_symm htn
  have hsplit1 : Icc 0 (n - t) ∪ Ico (n - t + 1) t = Ico 0 t := by
    ext i; simp only [mem_union, mem_Icc, mem_Ico]; omega
  have hdisj1 : Disjoint (Icc 0 (n - t)) (Ico (n - t + 1) t) := by
    rw [disjoint_left]; intro i hi1 hi2; rw [mem_Icc] at hi1; rw [mem_Ico] at hi2; omega
  have hsplit2 : Ico 0 t ∪ Icc t n = Icc 0 n := by
    ext i; simp only [mem_union, mem_Ico, mem_Icc]; omega
  have hdisj2 : Disjoint (Ico 0 t) (Icc t n) := by
    rw [disjoint_left]; intro i hi1 hi2; rw [mem_Ico] at hi1; rw [mem_Icc] at hi2; omega
  calc 2 * (∑ i ∈ Icc t n, n.choose i) + ∑ i ∈ Ico (n - t + 1) t, n.choose i
      = (∑ i ∈ Icc 0 (n - t), n.choose i + ∑ i ∈ Ico (n - t + 1) t, n.choose i) +
          ∑ i ∈ Icc t n, n.choose i := by rw [← hsymm]; ring
    _ = ∑ i ∈ Ico 0 t, n.choose i + ∑ i ∈ Icc t n, n.choose i := by
          rw [← sum_union hdisj1, hsplit1]
    _ = ∑ i ∈ Icc 0 n, n.choose i := by rw [← sum_union hdisj2, hsplit2]
    _ = 2 ^ n := sum_Icc_zero_choose n

private lemma two_mul_katonaBound_bounds {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    2 * katonaBound n k ≤ 2 ^ n ∧ 2 ^ n ≤ 2 * katonaBound n k + k * n.choose (n / 2) := by
  rcases Nat.even_or_odd (n + k) with heven | hodd
  · rw [katonaBound_of_even heven]
    obtain ⟨s, hs⟩ := heven
    rw [show (n + k) / 2 = s by omega]
    have htotal := two_mul_sum_Icc_add_gap (by omega : s ≤ n) (by omega : n - s < s)
    have hgap : ∑ i ∈ Ico (n - s + 1) s, n.choose i ≤ k * n.choose (n / 2) :=
      (sum_Ico_choose_le_mul_middle n (n - s + 1) s).trans
        (Nat.mul_le_mul_right _ (by omega : s - (n - s + 1) ≤ k))
    omega
  · rw [katonaBound_of_odd hodd]
    obtain ⟨s, hs⟩ := hodd
    rw [show (n + k + 1) / 2 = s + 1 by omega, show (n + k - 1) / 2 = s by omega]
    have htotal :=
      two_mul_sum_Icc_add_gap (by omega : s + 1 ≤ n) (by omega : n - (s + 1) < s + 1)
    have hmid_le : 2 * (n - 1).choose s ≤ n.choose s := by
      have hmul := Nat.choose_mul_succ_eq (n - 1) s
      rw [show n - 1 + 1 = n by omega] at hmul
      refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < n)
      calc 2 * (n - 1).choose s * n = 2 * ((n - 1).choose s * n) := by ring
        _ = 2 * (n.choose s * (n - s)) := by rw [hmul]
        _ = n.choose s * (2 * (n - s)) := by ring
        _ ≤ n.choose s * n := Nat.mul_le_mul_left _ (by omega : 2 * (n - s) ≤ n)
    have hs_mem : s ∈ Ico (n - (s + 1) + 1) (s + 1) := by rw [mem_Ico]; omega
    have hchoose_le_gap : n.choose s ≤ ∑ i ∈ Ico (n - (s + 1) + 1) (s + 1), n.choose i :=
      single_le_sum (fun _ _ ↦ Nat.zero_le _) hs_mem
    have hgap : ∑ i ∈ Ico (n - (s + 1) + 1) (s + 1), n.choose i ≤ k * n.choose (n / 2) :=
      (sum_Ico_choose_le_mul_middle n (n - (s + 1) + 1) (s + 1)).trans
        (Nat.mul_le_mul_right _ (by omega : s + 1 - (n - (s + 1) + 1) ≤ k))
    omega

/-- Asymptotic density of Katona's extremal bound: for every fixed `k ≥ 1`,
`(katonaBound n k : ℝ) / 2 ^ n → 1 / 2` as `n → ∞`. -/
theorem tendsto_uniformCubeMeasure_katonaBound_half {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun n ↦ (katonaBound n k : ℝ) / 2 ^ n) Filter.atTop (nhds (1 / 2)) := by
  have hlower_lim : Filter.Tendsto
      (fun n : ℕ ↦ 1 / 2 - (k : ℝ) / 2 * ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n))
      Filter.atTop (nhds (1 / 2)) := by
    have hmul : Filter.Tendsto
        (fun n : ℕ ↦ (k : ℝ) / 2 * ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n))
        Filter.atTop (nhds ((k : ℝ) / 2 * 0)) :=
      tendsto_const_nhds.mul tendsto_middle_choose_div_two_pow_zero
    simpa using tendsto_const_nhds.sub hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop k] with n hn
    have hlow : (2 : ℝ) ^ n ≤ 2 * (katonaBound n k : ℝ) + (k : ℝ) * (n.choose (n / 2) : ℝ) := by
      exact_mod_cast (two_mul_katonaBound_bounds hk hn).2
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [sub_le_iff_le_add]
    calc (1 : ℝ) / 2
        = (2 : ℝ) ^ n / (2 * (2 : ℝ) ^ n) := by field_simp
      _ ≤ (2 * (katonaBound n k : ℝ) + (k : ℝ) * (n.choose (n / 2) : ℝ)) /
            (2 * (2 : ℝ) ^ n) := by gcongr
      _ = (katonaBound n k : ℝ) / 2 ^ n +
            (k : ℝ) / 2 * ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n) := by ring
  · filter_upwards [Filter.eventually_ge_atTop k] with n hn
    have hup : 2 * (katonaBound n k : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (two_mul_katonaBound_bounds hk hn).1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith

/-- Any sequence of set families `ℱ n` on `Fin n` attaining `#(ℱ n) = katonaBound n k` for
all `n ≥ k` (with fixed `k ≥ 1`) satisfies `uniformCubeMeasure n (ℱ n) → 1 / 2` as `n → ∞`. -/
theorem tendsto_uniformCubeMeasure_eq_half_of_card_eq_katonaBound {k : ℕ} (hk : 1 ≤ k)
    (ℱ : (n : ℕ) → Finset (Finset (Fin n))) (hcard : ∀ n ≥ k, #(ℱ n) = katonaBound n k) :
    Filter.Tendsto (fun n ↦ uniformCubeMeasure n (ℱ n)) Filter.atTop (nhds (1 / 2)) := by
  refine (tendsto_uniformCubeMeasure_katonaBound_half hk).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  rw [uniformCubeMeasure_def, hcard n hn]

end AsymptoticDensity

/-! ### 3. Bridges to the canonical Simonovits–Sós Conjecture -/

section SimonovitsSosBackground

private lemma arithProg_three_eq (a d : ℕ) : arithProg a d 3 = {a, a + d, a + 2 * d} := by
  ext x
  simp only [mem_arithProg, mem_insert, mem_singleton]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simp⟩
    · exact ⟨2, by omega, rfl⟩

/-- Equivalence between `Finset.SimonovitsSosConjecture` and the explicit `[1, n]` `3`-AP
formulation using `{a, a + d, a + 2 * d} ⊆ F₁ ∩ F₂`. -/
theorem simonovitsSosConjecture_iff_icc_threeAP :
    SimonovitsSosConjecture ↔
      ∀ n : ℕ, 3 ≤ n → ∀ ℱ : Finset (Finset ℕ),
        (∀ F ∈ ℱ, F ⊆ Icc 1 n) →
        (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∃ a d : ℕ,
          1 ≤ a ∧ 1 ≤ d ∧ a + 2 * d ≤ n ∧ {a, a + d, a + 2 * d} ⊆ F₁ ∩ F₂) →
        #ℱ ≤ 2 ^ (n - 3) := by
  rw [simonovitsSosConjecture_iff_icc]
  refine forall₂_congr fun n _ ↦ forall_congr' fun ℱ ↦ ?_
  have hiff : (ℱ : Set (Finset ℕ)).IsAPIntersectingIcc 3 n ↔
      (∀ F ∈ ℱ, F ⊆ Icc 1 n) ∧
      (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∃ a d : ℕ,
        1 ≤ a ∧ 1 ≤ d ∧ a + 2 * d ≤ n ∧ {a, a + d, a + 2 * d} ⊆ F₁ ∩ F₂) := by
    rw [Set.isAPIntersectingIcc_iff]
    refine and_congr (by simp) ⟨fun h F₁ hF₁ F₂ hF₂ ↦ ?_, fun h F₁ hF₁ F₂ hF₂ ↦ ?_⟩
    · rcases h (mem_coe.mpr hF₁) (mem_coe.mpr hF₂) with ⟨Q, hQ, hQsub⟩
      rcases mem_arithProgs.mp hQ with ⟨_, a, d, ha, hd, hle, rfl⟩
      rw [arithProg_three_eq] at hQsub
      exact ⟨a, d, ha, hd, by simpa using hle, hQsub⟩
    · rcases h F₁ (mem_coe.mp hF₁) F₂ (mem_coe.mp hF₂) with ⟨a, d, ha, hd, hle, hsub⟩
      refine ⟨arithProg a d 3, mem_arithProgs.mpr ⟨by omega, a, d, ha, hd, by simpa, rfl⟩, ?_⟩
      rwa [arithProg_three_eq]
  rw [hiff, and_imp]

/-- Equivalence between `Finset.SimonovitsSosConjecture` and the uniform cube measure bound
`uniformCubeMeasure n ℱ ≤ 1 / 8` for `n ≥ 3`. -/
theorem simonovitsSosConjecture_iff_uniformCubeMeasure :
    SimonovitsSosConjecture ↔
      ∀ n : ℕ, 3 ≤ n → ∀ ℱ : Finset (Finset (Fin n)),
        (ℱ : Set (Finset (Fin n))).IsAPIntersecting 3 n → uniformCubeMeasure n ℱ ≤ 1 / 8 := by
  rw [simonovitsSosConjecture_iff]
  refine forall₂_congr fun n hn ↦ forall₂_congr fun ℱ _ ↦ ?_
  have hpow : (2 : ℝ) ^ n = 8 * (2 : ℝ) ^ (n - 3) := by
    calc (2 : ℝ) ^ n = (2 : ℝ) ^ (3 + (n - 3)) := by rw [Nat.add_sub_cancel' hn]
      _ = 8 * (2 : ℝ) ^ (n - 3) := by rw [pow_add]; norm_num
  rw [uniformCubeMeasure_def, div_le_div_iff₀ (by positivity) (by norm_num), hpow]
  constructor
  · intro h
    have hreal : (#ℱ : ℝ) ≤ (2 : ℝ) ^ (n - 3) := by exact_mod_cast h
    linarith
  · intro h
    exact_mod_cast (by push_cast; linarith : (#ℱ : ℝ) ≤ ((2 ^ (n - 3) : ℕ) : ℝ))

/-- Equivalence between `Finset.SimonovitsSosConjecture` and `m_{3, n} → 1 / 8` as `n → ∞`. -/
theorem simonovitsSosConjecture_iff_tendsto_apIntersectingMaxDensity :
    SimonovitsSosConjecture ↔
      Filter.Tendsto (apIntersectingMaxDensity 3) Filter.atTop (nhds (1 / 8)) := by
  rw [simonovitsSosConjecture_iff_apIntersectingLimitDensity_eq]
  exact ⟨fun h ↦ h ▸ tendsto_apIntersectingMaxDensity 3,
    fun h ↦ tendsto_nhds_unique (tendsto_apIntersectingMaxDensity 3) h⟩

end SimonovitsSosBackground

end Finset
