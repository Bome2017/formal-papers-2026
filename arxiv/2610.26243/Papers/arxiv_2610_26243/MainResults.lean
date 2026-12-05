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

public import Papers.arxiv_2610_26243.FinalEstimate

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems and Intended-Domain Witnesses (`arXiv:2610.26243v1`)

Collects the main results of Andrey Kupavskii, Fedor Noskov, Georgy Sokolov, and Nikolai Terekhov,
*Families that intersect in an arithmetic progression* (`arXiv:2610.26243v1`):

- Theorem 2.1 on `[1, n]` (`Finset.Icc 1 n`):
  `APIntersecting.reduced_cross_ap_bound_icc` (complementing
  `APIntersecting.product_measure_bound_reduced` on `Fin n`, which strictly generalizes Theorem 2.1
  by dropping the unused up-set assumption on `𝒜`).
- Theorem 1.3: `APIntersecting.cross_ap_intersecting_mul_le`,
  `APIntersecting.cross_ap_intersecting_icc_mul_le`,
  `APIntersecting.crossAPIntersectingMaxDensity_le` (`\widetilde m_{k, n} ≤ 1024 · 4^{-k}` for
  `k ≥ 4`), and `APIntersecting.crossAPIntersectingSupDensity_le`
  (`\widetilde m_k ≤ 1024 · 4^{-k}`).
- Self-intersection corollary (Abstract and Section 1, lines 48 and 129–131):
  `APIntersecting.apIntersectingMaxDensity_le`, `APIntersecting.apIntersectingLimitDensity_bounds`
  (`2^{-k} ≤ m_k ≤ 32 · 2^{-k}` for all `k ≥ 3`),
  `APIntersecting.uniformCubeMeasure_le_of_isAPIntersecting`, and
  `APIntersecting.density_le_of_isAPIntersectingIcc`.
- Intended-domain non-vacuity witnesses: `APIntersecting.exists_nontrivial_reduced_pair`,
  `APIntersecting.exists_nontrivial_crossAPIntersecting`, and
  `APIntersecting.exists_nontrivial_reduced_pair_fin_six`.

## Main declarations

- `APIntersecting.reduced_cross_ap_bound_icc`.
- `APIntersecting.cross_ap_intersecting_mul_le`, `APIntersecting.cross_ap_intersecting_icc_mul_le`,
  `APIntersecting.crossAPIntersectingMaxDensity_le`,
  `APIntersecting.crossAPIntersectingSupDensity_le`.
- `APIntersecting.apIntersectingMaxDensity_le`, `APIntersecting.apIntersectingLimitDensity_bounds`,
  `APIntersecting.uniformCubeMeasure_le_of_isAPIntersecting`,
  `APIntersecting.density_le_of_isAPIntersectingIcc`.
- `APIntersecting.exists_nontrivial_reduced_pair`,
  `APIntersecting.exists_nontrivial_crossAPIntersecting`,
  `APIntersecting.exists_nontrivial_reduced_pair_fin_six`.

## Source correspondence

From `Families_that_intersect_in_an_arithmetic_progression.tex`
(`arXiv:2610.26243v1`):

-  (Theorem 2.1, lines 172–182):
  `APIntersecting.product_measure_bound_reduced`, `APIntersecting.reduced_cross_ap_bound_icc`.
-  (Theorem 1.3, lines 122–127):
  `APIntersecting.cross_ap_intersecting_mul_le`,
  `APIntersecting.cross_ap_intersecting_icc_mul_le`,
  `APIntersecting.crossAPIntersectingMaxDensity_le`,
  `APIntersecting.crossAPIntersectingSupDensity_le`.
- Self-intersection bounds (Abstract line 48; Section 1 lines 129–131):
  `APIntersecting.apIntersectingMaxDensity_le`, `APIntersecting.apIntersectingLimitDensity_bounds`,
  `APIntersecting.uniformCubeMeasure_le_of_isAPIntersecting`,
  `APIntersecting.density_le_of_isAPIntersectingIcc`.
- Non-vacuity and extremal trivial family witnesses (line 130):
  `APIntersecting.exists_nontrivial_reduced_pair`,
  `APIntersecting.exists_nontrivial_crossAPIntersecting`,
  `APIntersecting.exists_nontrivial_reduced_pair_fin_six`.

## Formalization Notes

None.
-/

@[expose] public section

namespace APIntersecting

/-! ### 1. Theorem 2.1 (`thm:reduced`) on `[1, n]` and Theorem 1.3 (`thm:main`) -/

section MainTheorems

private lemma card_image_finSubsetOfIccOne_eq {n : ℕ} {ℱ : Finset (Finset ℕ)}
    (hsub : ∀ F ∈ ℱ, F ⊆ Finset.Icc 1 n) :
    (ℱ.image (Finset.finSubsetOfIccOne n)).card = ℱ.card := by
  refine Finset.card_image_of_injOn fun A hA B hB hEq ↦ ?_
  have h1 := congrArg (Finset.iccOneOfFinSubset n) hEq
  rwa [Finset.iccOneOfFinSubset_finSubsetOfIccOne (hsub A (Finset.mem_coe.mp hA)),
    Finset.iccOneOfFinSubset_finSubsetOfIccOne (hsub B (Finset.mem_coe.mp hB))] at h1

/-- Theorem 2.1 on `[1, n]` (`Finset.Icc 1 n`): for `k ≥ 4`, any family
`𝒜` and down-set `𝒞` of subsets of `[1, n]` such that `A \ C` contains a `k`-AP for every
`A ∈ 𝒜` and `C ∈ 𝒞` satisfy `(|𝒜| / 2^n) * (|𝒞| / 2^n) ≤ 1024 * 4^{-k}` (generalizing
Theorem 2.1 by not requiring `𝒜` to be an up-set). -/
theorem reduced_cross_ap_bound_icc {n k : ℕ} (hk : 4 ≤ k)
    {𝒜 𝒞 : Finset (Finset ℕ)}
    (h𝒜_sub : ∀ A ∈ 𝒜, A ⊆ Finset.Icc 1 n)
    (h𝒞_sub : ∀ C ∈ 𝒞, C ⊆ Finset.Icc 1 n)
    (h𝒞_low : ∀ C₁ ⊆ Finset.Icc 1 n, ∀ C₂ ∈ 𝒞, C₁ ⊆ C₂ → C₁ ∈ 𝒞)
    (hdiff : ∀ A ∈ 𝒜, ∀ C ∈ 𝒞, ∃ Q ∈ Finset.arithProgs n k, Q ⊆ A \ C) :
    (𝒜.card : ℝ) / 2 ^ n * ((𝒞.card : ℝ) / 2 ^ n) ≤ 1024 * (4 : ℝ)⁻¹ ^ k := by
  let 𝒜' : Finset (Finset (Fin n)) := 𝒜.image (Finset.finSubsetOfIccOne n)
  let 𝒞' : Finset (Finset (Fin n)) := 𝒞.image (Finset.finSubsetOfIccOne n)
  have h𝒞'_low : IsLowerSet (𝒞' : Set (Finset (Fin n))) := by
    intro C₂ C₁ hle hC₂
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₂) with ⟨D₂, hD₂, rfl⟩
    let D₁ := Finset.iccOneOfFinSubset n C₁
    have hD₁_sub : D₁ ⊆ Finset.Icc 1 n := Finset.iccOneOfFinSubset_subset_Icc n C₁
    have hD₁₂ : D₁ ⊆ D₂ := by
      have himg : Finset.iccOneOfFinSubset n C₁ ⊆
          Finset.iccOneOfFinSubset n (Finset.finSubsetOfIccOne n D₂) :=
        Finset.iccOneOfFinSubset_subset_iff.mpr hle
      rwa [Finset.iccOneOfFinSubset_finSubsetOfIccOne (h𝒞_sub D₂ hD₂)] at himg
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨D₁, h𝒞_low D₁ hD₁_sub D₂ hD₂ hD₁₂, ?_⟩)
    exact Finset.finSubsetOfIccOne_iccOneOfFinSubset n C₁
  have hdiff' : ∀ A' ∈ 𝒜', ∀ C' ∈ 𝒞', ∃ Q' ∈ Finset.arithProgsFin n k, Q' ⊆ A' \ C' := by
    intro A' hA' C' hC'
    rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
    rcases hdiff A hA C hC with ⟨Q, hQ, hQsub⟩
    refine ⟨Finset.finSubsetOfIccOne n Q,
      (Finset.mem_arithProgsFin_finSubsetOfIccOne_iff
        (Finset.subset_Icc_of_mem_arithProgs hQ)).mpr hQ, ?_⟩
    rw [← Finset.finSubsetOfIccOne_sdiff]
    exact Finset.finSubsetOfIccOne_mono hQsub
  have hbound := product_measure_bound_reduced hk h𝒞'_low hdiff'
  rwa [Finset.uniformCubeMeasure_def, Finset.uniformCubeMeasure_def,
    card_image_finSubsetOfIccOne_eq h𝒜_sub, card_image_finSubsetOfIccOne_eq h𝒞_sub] at hbound

/-- Explicit cross-`k`-AP-intersecting product bound on `Fin n`: for `k ≥ 4`, any
cross-`k`-AP-intersecting pair `(𝒜, ℬ)` satisfies `μ_n(𝒜) * μ_n(ℬ) ≤ 1024 * 4^{-k}`. -/
theorem cross_ap_intersecting_mul_le {n k : ℕ} (hk : 4 ≤ k)
    {𝒜 ℬ : Finset (Finset (Fin n))}
    (h : (𝒜 : Set (Finset (Fin n))).IsCrossAPIntersecting k n (ℬ : Set (Finset (Fin n)))) :
    Finset.uniformCubeMeasure n 𝒜 * Finset.uniformCubeMeasure n ℬ ≤ 1024 * (4 : ℝ)⁻¹ ^ k :=
  crossAPIntersecting_mul_le_of_reduced
    (fun _ _ _ hlow hdiff ↦ product_measure_bound_reduced hk hlow hdiff) h

/-- Cross-`k`-AP-intersecting product bound on `[1, n]` (`Finset.Icc 1 n`): for `k ≥ 4`, any
cross-`k`-AP-intersecting pair `(𝒜, ℬ)` satisfies
`(|𝒜| / 2^n) * (|ℬ| / 2^n) ≤ 1024 * 4^{-k}`. -/
theorem cross_ap_intersecting_icc_mul_le {n k : ℕ} (hk : 4 ≤ k)
    {𝒜 ℬ : Finset (Finset ℕ)}
    (h : (𝒜 : Set (Finset ℕ)).IsCrossAPIntersectingIcc k n (ℬ : Set (Finset ℕ))) :
    (𝒜.card : ℝ) / 2 ^ n * ((ℬ.card : ℝ) / 2 ^ n) ≤ 1024 * (4 : ℝ)⁻¹ ^ k := by
  have hbridge := Set.isCrossAPIntersectingIcc_iff_image_finSubsetOfIccOne.mp h
  have himgA : ((𝒜.image (Finset.finSubsetOfIccOne n) : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))) = Finset.finSubsetOfIccOne n '' (𝒜 : Set (Finset ℕ)) := by simp
  have himgB : ((ℬ.image (Finset.finSubsetOfIccOne n) : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))) = Finset.finSubsetOfIccOne n '' (ℬ : Set (Finset ℕ)) := by simp
  have hbound := cross_ap_intersecting_mul_le hk (himgA ▸ himgB ▸ hbridge.2.2)
  rwa [Finset.uniformCubeMeasure_def, Finset.uniformCubeMeasure_def,
    card_image_finSubsetOfIccOne_eq hbridge.1,
    card_image_finSubsetOfIccOne_eq hbridge.2.1] at hbound

/-- Theorem 1.3: for every `k ≥ 4` and every `n : ℕ` (in particular `n ≥ 1`),
`\widetilde{m}_{k, n} ≤ 1024 * 4^{-k}`. -/
theorem crossAPIntersectingMaxDensity_le {k n : ℕ} (hk : 4 ≤ k) :
    Finset.crossAPIntersectingMaxDensity k n ≤ 1024 * (4 : ℝ)⁻¹ ^ k := by
  obtain ⟨𝒜, ℬ, hcross, hEq⟩ := Finset.exists_eq_crossAPIntersectingMaxDensity k n
  exact hEq ▸ cross_ap_intersecting_mul_le hk hcross

/-- Asymptotic cross-AP corollary of Theorem 1.3: for every `k ≥ 4`,
`\widetilde{m}_k ≤ 1024 * 4^{-k}`. -/
theorem crossAPIntersectingSupDensity_le {k : ℕ} (hk : 4 ≤ k) :
    Finset.crossAPIntersectingSupDensity k ≤ 1024 * (4 : ℝ)⁻¹ ^ k := by
  rw [Finset.crossAPIntersectingSupDensity_def]
  exact ciSup_le fun _ ↦ crossAPIntersectingMaxDensity_le hk

end MainTheorems

/-! ### 2. Self-intersection exponential bounds (`k ≥ 3`) -/

section SelfIntersectionBounds

private lemma apIntersectingMaxDensity_le_of_four_le {k n : ℕ} (hk : 4 ≤ k) :
    Finset.apIntersectingMaxDensity k n ≤ 32 * (2 : ℝ)⁻¹ ^ k := by
  have hsq : Finset.apIntersectingMaxDensity k n ^ 2 ≤ (32 * (2 : ℝ)⁻¹ ^ k) ^ 2 := by
    have h1 := (Finset.apIntersectingMaxDensity_sq_le_crossAPIntersectingMaxDensity k n).trans
      (crossAPIntersectingMaxDensity_le hk)
    have hpow : (1024 : ℝ) * (4 : ℝ)⁻¹ ^ k = (32 * (2 : ℝ)⁻¹ ^ k) ^ 2 := by
      have h4 : (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ 2 := by norm_num
      rw [h4, ← pow_mul, mul_pow, ← pow_mul, mul_comm 2 k]
      norm_num
    exact h1.trans_eq hpow
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Finite-`n` exponential upper bound on `k`-AP-intersecting families: for every `k ≥ 3` and
`n : ℕ`, `m_{k, n} ≤ 32 * 2^{-k}`. -/
theorem apIntersectingMaxDensity_le {k n : ℕ} (hk : 3 ≤ k) :
    Finset.apIntersectingMaxDensity k n ≤ 32 * (2 : ℝ)⁻¹ ^ k := by
  by_cases hk4 : 4 ≤ k
  · exact apIntersectingMaxDensity_le_of_four_le hk4
  · have hk3 : k = 3 := by omega
    subst hk3
    have hhalf := Finset.apIntersectingMaxDensity_le_half (by omega : 1 ≤ 3) n
    have hnum : (1 / 2 : ℝ) ≤ 32 * (2 : ℝ)⁻¹ ^ 3 := by norm_num
    exact hhalf.trans hnum

/-- Abstract / Section 1 Corollary (lines 48 and 130): for every `k ≥ 3`,
`2^{-k} ≤ m_k ≤ 32 * 2^{-k}`. -/
theorem apIntersectingLimitDensity_bounds {k : ℕ} (hk : 3 ≤ k) :
    (2 : ℝ)⁻¹ ^ k ≤ Finset.apIntersectingLimitDensity k ∧
      Finset.apIntersectingLimitDensity k ≤ 32 * (2 : ℝ)⁻¹ ^ k := by
  refine ⟨Finset.pow_neg_le_apIntersectingLimitDensity (by omega : 1 ≤ k), ?_⟩
  by_cases hk4 : 4 ≤ k
  · have hsqrt := (Finset.apIntersectingLimitDensity_le_sqrt_crossAPIntersectingSupDensity k).trans
      (Real.sqrt_le_sqrt (crossAPIntersectingSupDensity_le hk4))
    have hpow : (1024 : ℝ) * (4 : ℝ)⁻¹ ^ k = (32 * (2 : ℝ)⁻¹ ^ k) ^ 2 := by
      have h4 : (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ 2 := by norm_num
      rw [h4, ← pow_mul, mul_pow, ← pow_mul, mul_comm 2 k]
      norm_num
    rw [hpow, Real.sqrt_sq (by positivity)] at hsqrt
    exact hsqrt
  · have hk3 : k = 3 := by omega
    subst hk3
    have hhalf := Finset.apIntersectingLimitDensity_le_half (by omega : 1 ≤ 3)
    have hnum : (1 / 2 : ℝ) ≤ 32 * (2 : ℝ)⁻¹ ^ 3 := by norm_num
    exact hhalf.trans hnum

/-- Uniform cube measure bound for any `k`-AP-intersecting family (`k ≥ 3`) on `Fin n`. -/
theorem uniformCubeMeasure_le_of_isAPIntersecting {n k : ℕ} (hk : 3 ≤ k)
    {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).IsAPIntersecting k n) :
    Finset.uniformCubeMeasure n ℱ ≤ 32 * (2 : ℝ)⁻¹ ^ k :=
  (Finset.uniformCubeMeasure_le_apIntersectingMaxDensity hℱ).trans
    (apIntersectingMaxDensity_le hk)

/-- Density bound for any `k`-AP-intersecting family (`k ≥ 3`) on `[1, n]` (`Finset.Icc 1 n`). -/
theorem density_le_of_isAPIntersectingIcc {n k : ℕ} (hk : 3 ≤ k)
    {ℱ : Finset (Finset ℕ)}
    (hℱ : (ℱ : Set (Finset ℕ)).IsAPIntersectingIcc k n) :
    (ℱ.card : ℝ) / 2 ^ n ≤ 32 * (2 : ℝ)⁻¹ ^ k := by
  have hbridge := Set.isAPIntersectingIcc_iff_image_finSubsetOfIccOne.mp hℱ
  have himg : ((ℱ.image (Finset.finSubsetOfIccOne n) : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))) = Finset.finSubsetOfIccOne n '' (ℱ : Set (Finset ℕ)) := by simp
  have hbound := uniformCubeMeasure_le_of_isAPIntersecting hk (himg ▸ hbridge.2)
  rwa [Finset.uniformCubeMeasure_def, card_image_finSubsetOfIccOne_eq hbridge.1] at hbound

end SelfIntersectionBounds

/-! ### 3. Joint intended-domain non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Joint intended-domain non-vacuity witness for Theorem 2.1 (`thm:reduced`): for every
`4 ≤ k ≤ n`, there exist nonempty families `𝒜, 𝒞 ⊆ Finset (Fin n)` with `𝒜` upward closed,
`𝒞` downward closed, `A \ C` containing a `k`-AP for every `A ∈ 𝒜` and `C ∈ 𝒞`,
`𝒜.card = 2^(n - k)`, `𝒞.card = 2^(n - k)`, and `μ_n(𝒜) * μ_n(𝒞) = 4^{-k} > 0`. -/
theorem exists_nontrivial_reduced_pair {n k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ n) :
    ∃ 𝒜 𝒞 : Finset (Finset (Fin n)),
      IsUpperSet (𝒜 : Set (Finset (Fin n))) ∧
      IsLowerSet (𝒞 : Set (Finset (Fin n))) ∧
      (∀ A ∈ 𝒜, ∀ C ∈ 𝒞, ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ A \ C) ∧
      𝒜.card = 2 ^ (n - k) ∧
      𝒞.card = 2 ^ (n - k) ∧
      Finset.uniformCubeMeasure n 𝒜 * Finset.uniformCubeMeasure n 𝒞 = (4 : ℝ)⁻¹ ^ k := by
  classical
  let Q₀ : Finset (Fin n) := Finset.arithProgFin n 0 1 k
  have hQ₀_mem : Q₀ ∈ Finset.arithProgsFin n k :=
    Finset.mem_arithProgsFin.mpr ⟨by omega, 0, 1, le_rfl, by omega, rfl⟩
  have hQ₀_card : Q₀.card = k := Finset.card_mem_arithProgsFin hQ₀_mem
  let 𝒜 : Finset (Finset (Fin n)) := Finset.univ.filter (fun A ↦ Q₀ ⊆ A)
  let 𝒞 : Finset (Finset (Fin n)) := Finset.univ.filter (fun C ↦ Disjoint C Q₀)
  have h𝒜_up : IsUpperSet (𝒜 : Set (Finset (Fin n))) := fun A B hAB hA ↦
    Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2.trans hAB⟩)
  have h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n))) := fun C₂ C₁ hle hC₂ ↦
    Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hC₂)).2.mono_left hle⟩)
  have hdiff : ∀ A ∈ 𝒜, ∀ C ∈ 𝒞, ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ A \ C := by
    intro A hA C hC
    have hQA : Q₀ ⊆ A := (Finset.mem_filter.mp hA).2
    have hdisj : Disjoint C Q₀ := (Finset.mem_filter.mp hC).2
    refine ⟨Q₀, hQ₀_mem, fun x hx ↦ Finset.mem_sdiff.mpr ⟨hQA hx, ?_⟩⟩
    exact Finset.disjoint_right.mp hdisj hx
  have h𝒜_card : 𝒜.card = 2 ^ (n - k) := by
    have hbij : 𝒜.card = (Q₀ᶜ.powerset).card := by
      refine Finset.card_nbij' (fun F ↦ F \ Q₀) (fun G ↦ Q₀ ∪ G)
        (fun F _ ↦ Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun _ hx ↦
          Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2))
        (fun G _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.subset_union_left⟩))
        (fun F hF ↦ Finset.union_sdiff_of_subset (Finset.mem_filter.mp (Finset.mem_coe.mp hF)).2)
        (fun G hG ↦ Finset.union_sdiff_cancel_left (disjoint_compl_right.mono_right
          (Finset.mem_powerset.mp (Finset.mem_coe.mp hG))))
    rw [hbij, Finset.card_powerset, Finset.card_compl, Fintype.card_fin, hQ₀_card]
  have h𝒞_card : 𝒞.card = 2 ^ (n - k) := by
    have hbij : 𝒞.card = (Q₀ᶜ.powerset).card := by
      refine Finset.card_nbij' (fun C ↦ C) (fun G ↦ G)
        (fun C hC ↦ Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun x hx ↦
          Finset.mem_compl.mpr (Finset.disjoint_left.mp
            (Finset.mem_filter.mp (Finset.mem_coe.mp hC)).2 hx)))
        (fun G hG ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (disjoint_compl_left.mono_left
            (Finset.mem_powerset.mp (Finset.mem_coe.mp hG)))⟩))
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [hbij, Finset.card_powerset, Finset.card_compl, Fintype.card_fin, hQ₀_card]
  have hmeas : ∀ ℱ : Finset (Finset (Fin n)), ℱ.card = 2 ^ (n - k) →
      Finset.uniformCubeMeasure n ℱ = (2 : ℝ)⁻¹ ^ k := fun ℱ hc ↦ by
    rw [Finset.uniformCubeMeasure_def, hc, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    rw [hpow, inv_pow]
    have hk0 : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hnk0 : (2 : ℝ) ^ (n - k) ≠ 0 := by positivity
    field_simp
  refine ⟨𝒜, 𝒞, h𝒜_up, h𝒞_low, hdiff, h𝒜_card, h𝒞_card, ?_⟩
  rw [hmeas 𝒜 h𝒜_card, hmeas 𝒞 h𝒞_card, ← mul_pow]
  norm_num

/-- Joint intended-domain non-vacuity witness for Theorem 1.3 (`thm:main`): for every
`4 ≤ k ≤ n`, there exists a nonempty cross-`k`-AP-intersecting pair `(𝒜, ℬ)` on `Fin n` with
`μ_n(𝒜) * μ_n(ℬ) = 4^{-k} > 0`. -/
theorem exists_nontrivial_crossAPIntersecting {n k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ n) :
    ∃ 𝒜 ℬ : Finset (Finset (Fin n)),
      (𝒜 : Set (Finset (Fin n))).IsCrossAPIntersecting k n (ℬ : Set (Finset (Fin n))) ∧
      𝒜.Nonempty ∧ ℬ.Nonempty ∧
      0 < Finset.uniformCubeMeasure n 𝒜 * Finset.uniformCubeMeasure n ℬ ∧
      Finset.uniformCubeMeasure n 𝒜 * Finset.uniformCubeMeasure n ℬ = (4 : ℝ)⁻¹ ^ k := by
  obtain ⟨𝒜, 𝒞, _, _, hdiff, h𝒜_card, h𝒞_card, hprod⟩ := exists_nontrivial_reduced_pair hk hkn
  let ℬ := 𝒞.image compl
  have hcross :
      (𝒜 : Set (Finset (Fin n))).IsCrossAPIntersecting k n (ℬ : Set (Finset (Fin n))) := by
    rw [Finset.isCrossAPIntersecting_image_compl_iff]
    exact hdiff
  have h𝒜_ne : 𝒜.Nonempty := Finset.card_pos.mp (h𝒜_card ▸ Nat.pow_pos (by omega))
  have hℬ_ne : ℬ.Nonempty := (Finset.card_pos.mp (h𝒞_card ▸ Nat.pow_pos (by omega))).image compl
  have hprod' : Finset.uniformCubeMeasure n 𝒜 * Finset.uniformCubeMeasure n ℬ = (4 : ℝ)⁻¹ ^ k := by
    simpa [ℬ, Finset.uniformCubeMeasure_image_compl] using hprod
  exact ⟨𝒜, ℬ, hcross, h𝒜_ne, hℬ_ne, hprod'.symm ▸ by positivity, hprod'⟩

/-- Concrete non-degenerate witness on `Fin 6` for `k = 4`: exhibits `𝒜, 𝒞` with
`𝒜.card = 4`, `𝒞.card = 4`, `IsUpperSet 𝒜`, `IsLowerSet 𝒞`, every `A \ C` containing a
`4`-AP, and `μ_6(𝒜) * μ_6(𝒞) = 1 / 256`. -/
theorem exists_nontrivial_reduced_pair_fin_six :
    ∃ 𝒜 𝒞 : Finset (Finset (Fin 6)),
      IsUpperSet (𝒜 : Set (Finset (Fin 6))) ∧
      IsLowerSet (𝒞 : Set (Finset (Fin 6))) ∧
      (∀ A ∈ 𝒜, ∀ C ∈ 𝒞, ∃ Q ∈ Finset.arithProgsFin 6 4, Q ⊆ A \ C) ∧
      𝒜.card = 4 ∧ 𝒞.card = 4 ∧
      Finset.uniformCubeMeasure 6 𝒜 * Finset.uniformCubeMeasure 6 𝒞 = (1 / 256 : ℝ) := by
  obtain ⟨𝒜, 𝒞, hup, hlow, hdiff, hAc, hCc, hprod⟩ :=
    exists_nontrivial_reduced_pair (n := 6) (k := 4) le_rfl (by omega)
  exact ⟨𝒜, 𝒞, hup, hlow, hdiff, by simpa using hAc, by simpa using hCc,
    by norm_num at hprod; exact hprod⟩

end NonVacuityWitnesses

end APIntersecting
