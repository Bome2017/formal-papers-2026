module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihui Chen, "Weighted density bounds for
   covering systems over Dedekind domains", arXiv:2610.35139, https://arxiv.org/abs/2610.35139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2610_35139.PrimeStages

/-!
# Distortion Weights, Moments, and Abstract Distortion Criterion

This module develops the multiplicative weights (`distortNu`), expectations (`distortExp`),
first and second stage moments (`stageMoment1`, `stageMoment2`), stage error bounds (`stageBeta`,
`totalBeta`), Lemma 3.2 (`lem:BiMoment`), Lemma 3.3 (`lem:classBound`), pointwise/average
distortion (`pointwiseDistortion`, Lemma 3.4 / `lem:averageDistortion`), and Theorem 3.5
(`thm:abstractDistortion`) over a Dedekind domain `D` with finite residue quotients.

## Main declarations

- `Papers.arxiv_2610_35139.distortNu`, `Papers.arxiv_2610_35139.pointwiseDistortion`,
  `Papers.arxiv_2610_35139.distortExp`, `Papers.arxiv_2610_35139.stageMoment1`,
  `Papers.arxiv_2610_35139.stageMoment2`, `Papers.arxiv_2610_35139.stageBeta`,
  `Papers.arxiv_2610_35139.totalBeta`,
  `Papers.arxiv_2610_35139.stageMoment1_eq_distortSetMeas`,
  `Papers.arxiv_2610_35139.distortSetMeas_stageSet_le_stageMoment1`,
  `Papers.arxiv_2610_35139.distortSetMeas_stageSet_le_stageMoment2`,
  `Papers.arxiv_2610_35139.distortSetMeas_stageSet_le_stageBeta`,
  `Papers.arxiv_2610_35139.distortSetMeas_coset_le`,
  `Papers.arxiv_2610_35139.distortExp_pointwiseDistortion_le`,
  `Papers.arxiv_2610_35139.uncoveredSet_nonempty_of_totalBeta_lt_one`,
  `Papers.arxiv_2610_35139.periodicDensity_uncoveredSet_ge_of_totalBeta_lt_one`, and
  `Papers.arxiv_2610_35139.periodicDensity_uncoveredSet_ge_of_totalBeta_le_half`.

## Source correspondence

- `arXiv:2610.35139`: Section 3 (`\label{sec:distortion}`, from `\eqref{eq:nuDef}` through
  `\label{thm:abstractDistortion}` / `\eqref{eq:abstractDensity}`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped nonZeroDivisors

namespace Papers.arxiv_2610_35139

open IsDedekindDomain

section LocalHelpers

private lemma ideal_ne_bot {D : Type*} [CommRing D] [IsDedekindDomain D] (Q : (Ideal D)⁰) :
    (Q : Ideal D) ≠ ⊥ := by
  simpa only [Submodule.zero_eq_bot] using nonZeroDivisors.ne_zero Q.2

private lemma quot_finite {D : Type*} [CommRing D] [IsDedekindDomain D]
    [Ring.HasFiniteQuotients D] (Q : (Ideal D)⁰) : Finite (D ⧸ (Q : Ideal D)) :=
  Ring.HasFiniteQuotients.finiteQuotient (ideal_ne_bot Q)

private lemma natCard_quot {D : Type*} [CommRing D] [IsDedekindDomain D] (Q : (Ideal D)⁰) :
    Nat.card (D ⧸ (Q : Ideal D)) = Ideal.absNorm (Q : Ideal D) := by
  rw [Ideal.absNorm_of_ne_bot (ideal_ne_bot Q), Submodule.cardQuot_apply]

private lemma natCard_factor_fiber {D : Type*} [CommRing D] [IsDedekindDomain D]
    {I J : (Ideal D)⁰} (hIJ : (I : Ideal D) ≤ (J : Ideal D)) (y : D ⧸ (J : Ideal D)) :
    Nat.card {x : D ⧸ (I : Ideal D) // Ideal.Quotient.factor hIJ x = y} *
      Ideal.absNorm (J : Ideal D) = Ideal.absNorm (I : Ideal D) := by
  let g := (Ideal.Quotient.factor hIJ).toAddMonoidHom
  have hg := Ideal.Quotient.factor_surjective hIJ
  have hpre : ∀ t : Set (D ⧸ (J : Ideal D)),
      Nat.card (g ⁻¹' t) = Nat.card g.ker * Nat.card t := fun t ↦ by
    let e := QuotientAddGroup.quotientKerEquivOfSurjective g hg
    have hp : g ⁻¹' t = QuotientAddGroup.mk ⁻¹' (e ⁻¹' t) := rfl
    rw [hp, Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet g.ker (e ⁻¹' t)),
      Nat.card_prod, Nat.card_preimage_of_injective e.injective (by simp [e.surjective.range_eq])]
  have hnum := hpre {y}; have hden := hpre Set.univ
  rw [Set.preimage_univ, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_coe_set_eq,
    Set.ncard_univ, natCard_quot I, natCard_quot J] at hden
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq {y}, Set.ncard_singleton, mul_one] at hnum
  have hset : g ⁻¹' {y} = {x : D ⧸ (I : Ideal D) | Ideal.Quotient.factor hIJ x = y} := rfl
  rw [← Nat.card_coe_set_eq, hset, Set.coe_ofPred] at hnum; rw [hden, ← hnum]

private lemma sum_fiberwise_ite {α β : Type*} [Fintype α] [Fintype β]
    (g : α → β) (f : α → ℝ) :
    ∑ a : α, f a = ∑ b : β, ∑ a : α, @ite ℝ (g a = b) (Classical.propDecidable _) (f a) 0 := by
  classical
  rw [← Fintype.sum_fiberwise g f]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_subtype (Finset.univ.filter fun a ↦ g a = b)
    (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f, Finset.sum_filter]

private lemma sum_ite_const {α : Type*} [Fintype α] (P : α → Prop) (c : ℝ) :
    (∑ a : α, @ite ℝ (P a) (Classical.propDecidable _) c 0) =
      (Nat.card {a : α // P a} : ℝ) * c := by
  classical rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]

private lemma stageFiber_norm_pos {D Λ : Type*} [CommRing D] [IsDedekindDomain D]
    [Ring.HasFiniteQuotients D] [Fintype Λ] (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) :
    (0 : ℝ) < ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ) := by
  have h1 := one_lt_absNorm_stagePrime I i; positivity

end LocalHelpers

section NuWeights

variable {D Λ : Type*} [CommRing D] [IsDedekindDomain D] [Fintype Λ]

/-- Multiplicative stage weight `ν(J) = ∏_{p_i ∣ J} (1 - θ_i)⁻¹`. -/
noncomputable def distortNu (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ)
    (J : Ideal D) : ℝ := by
  classical exact ∏ i : Fin (stageCount I) with (stagePrime I i).asIdeal ∣ J, (1 - θ i)⁻¹

/-- Definitional expansion of `Papers.arxiv_2610_35139.distortNu`. -/
theorem distortNu_def (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ) (J : Ideal D) :
    distortNu I θ J =
      ∏ i ∈ @Finset.filter (Fin (stageCount I)) (fun i ↦ (stagePrime I i).asIdeal ∣ J)
        (Classical.decPred _) Finset.univ, (1 - θ i)⁻¹ := by classical rw [distortNu]

/-- `distortNu I θ ⊤ = 1`. -/
@[simp] theorem distortNu_top (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ) :
    distortNu I θ (⊤ : Ideal D) = 1 := by
  classical
  have hfilt : @Finset.filter (Fin (stageCount I))
      (fun i ↦ (stagePrime I i).asIdeal ∣ (⊤ : Ideal D))
      (Classical.decPred _) Finset.univ = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro h; rw [← Ideal.one_eq_top] at h
    exact (stagePrime I i).isPrime.ne_top (Ideal.isUnit_iff.mp (isUnit_of_dvd_one h))
  rw [distortNu_def, hfilt, Finset.prod_empty]

/-- For a stage prime `stagePrime I i` and `1 ≤ r`, `distortNu I θ (p_i^r) = (1 - θ_i)⁻¹`. -/
theorem distortNu_stagePrime_pow (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ)
    (i : Fin (stageCount I)) {r : ℕ} (hr : 1 ≤ r) :
    distortNu I θ ((stagePrime I i).asIdeal ^ r) = (1 - θ i)⁻¹ := by
  classical
  have hfilt : @Finset.filter (Fin (stageCount I))
      (fun j ↦ (stagePrime I j).asIdeal ∣ (stagePrime I i).asIdeal ^ r)
      (Classical.decPred _) Finset.univ = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hd ↦ stagePrime_injective I (HeightOneSpectrum.ext
      ((stagePrime I i).isMaximal.eq_of_le (stagePrime I j).isPrime.ne_top
        (Ideal.dvd_iff_le.mp ((stagePrime I j).prime.dvd_of_dvd_pow hd))).symm),
      fun h ↦ h ▸ dvd_pow_self _ (Nat.pos_iff_ne_zero.mp hr)⟩
  rw [distortNu_def, hfilt, Finset.prod_singleton]

/-- For a prime `p` not dividing `coveringLcm I`, `distortNu I θ (p^r) = 1`. -/
theorem distortNu_prime_pow_of_notMem (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ)
    {p : HeightOneSpectrum D} (hp : p ∉ Set.range (stagePrime I)) (r : ℕ) :
    distortNu I θ (p.asIdeal ^ r) = 1 := by
  classical
  have hfilt : @Finset.filter (Fin (stageCount I))
      (fun j ↦ (stagePrime I j).asIdeal ∣ p.asIdeal ^ r)
      (Classical.decPred _) Finset.univ = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun hd ↦ hp ⟨j, HeightOneSpectrum.ext (p.isMaximal.eq_of_le
      (stagePrime I j).isPrime.ne_top
      (Ideal.dvd_iff_le.mp ((stagePrime I j).prime.dvd_of_dvd_pow hd))).symm⟩
  rw [distortNu_def, hfilt, Finset.prod_empty]

/-- Multiplicativity of `distortNu` on coprime ideals. -/
theorem distortNu_mul_of_isCoprime (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ)
    {J₁ J₂ : Ideal D} (hcop : IsCoprime J₁ J₂) :
    distortNu I θ (J₁ * J₂) = distortNu I θ J₁ * distortNu I θ J₂ := by
  classical
  let s (K : Ideal D) := @Finset.filter (Fin (stageCount I))
    (fun i ↦ (stagePrime I i).asIdeal ∣ K) (Classical.decPred _) Finset.univ
  have hunion : s (J₁ * J₂) = s J₁ ∪ s J₂ := by
    ext i; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun h ↦ (stagePrime I i).prime.dvd_or_dvd h,
      fun h ↦ h.elim (fun h1 ↦ dvd_mul_of_dvd_left h1 J₂) (fun h2 ↦ dvd_mul_of_dvd_right h2 J₁)⟩
  have hdisj : Disjoint (s J₁) (s J₂) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have hm1 := (Finset.mem_filter.mp h1).2; have hm2 := (Finset.mem_filter.mp h2).2
    have hsup : J₁ ⊔ J₂ ≤ (stagePrime I i).asIdeal :=
      sup_le (Ideal.dvd_iff_le.mp hm1) (Ideal.dvd_iff_le.mp hm2)
    rw [hcop.sup_eq] at hsup; exact (stagePrime I i).isPrime.ne_top (top_le_iff.mp hsup)
  rw [distortNu_def, distortNu_def, distortNu_def]
  change ∏ i ∈ s (J₁ * J₂), (1 - θ i)⁻¹ = (∏ i ∈ s J₁, (1 - θ i)⁻¹) * (∏ i ∈ s J₂, (1 - θ i)⁻¹)
  rw [hunion, Finset.prod_union hdisj]

/-- `1 ≤ distortNu I θ J` whenever `θ i ∈ [0, 1/2]` for all `i`. -/
theorem one_le_distortNu (I : Λ → (Ideal D)⁰) {θ : Fin (stageCount I) → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Icc 0 (1 / 2)) (J : Ideal D) : 1 ≤ distortNu I θ J := by
  classical rw [distortNu_def]
  exact Finset.one_le_prod₀ fun i _ ↦
    (one_le_inv₀ (by linarith [(hθ i).2])).mpr (by linarith [(hθ i).1])

/-- Divisibility monotonicity of `distortNu`: `J₁ ∣ J₂ → ν(J₁) ≤ ν(J₂)`. -/
theorem distortNu_mono_dvd (I : Λ → (Ideal D)⁰) {θ : Fin (stageCount I) → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Icc 0 (1 / 2)) {J₁ J₂ : Ideal D} (hJ : J₁ ∣ J₂) :
    distortNu I θ J₁ ≤ distortNu I θ J₂ := by
  classical rw [distortNu_def, distortNu_def]
  have hsub : @Finset.filter (Fin (stageCount I)) (fun i ↦ (stagePrime I i).asIdeal ∣ J₁)
      (Classical.decPred _) Finset.univ ⊆
      @Finset.filter (Fin (stageCount I)) (fun i ↦ (stagePrime I i).asIdeal ∣ J₂)
        (Classical.decPred _) Finset.univ := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact dvd_trans hi hJ
  exact Finset.prod_mono_of_subset_of_one_le₀ hsub
    (f := fun i ↦ (1 - θ i)⁻¹) (g := fun i ↦ (1 - θ i)⁻¹)
    (fun i _ ↦ inv_nonneg.mpr (by linarith [(hθ i).2])) (fun _ _ ↦ le_rfl)
    (fun i _ _ ↦ (one_le_inv₀ (by linarith [(hθ i).2])).mpr (by linarith [(hθ i).1]))

/-- Pointwise distortion `Δ_k(z) = max 0 (log (P_k^{ext}(z) / P_0^{ext}(z)))`. -/
noncomputable def pointwiseDistortion (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (k : Fin (stageCount I + 1))
    (z : D ⧸ (coveringLcm I : Ideal D)) : ℝ :=
  max 0 (Real.log (distortExtMeas a I θ k z / distortExtMeas a I θ 0 z))

/-- Definitional expansion of `Papers.arxiv_2610_35139.pointwiseDistortion`. -/
theorem pointwiseDistortion_def (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (k : Fin (stageCount I + 1))
    (z : D ⧸ (coveringLcm I : Ideal D)) :
    pointwiseDistortion a I θ k z =
      max 0 (Real.log (distortExtMeas a I θ k z / distortExtMeas a I θ 0 z)) := rfl

private noncomputable def idealPrefix (I : Λ → (Ideal D)⁰) (J : Ideal D) (k : ℕ) : (Ideal D)⁰ :=
  ⟨∏ j : Fin (stageCount I) with j.1 < k, (stagePrime I j).asIdeal ^
    Multiset.count (stagePrime I j).asIdeal (UniqueFactorizationMonoid.normalizedFactors J), by
    rw [mem_nonZeroDivisors_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro j _; rw [Submodule.zero_eq_bot]; exact pow_ne_zero _ (stagePrime I j).ne_bot⟩

private noncomputable def idealSuffix (I : Λ → (Ideal D)⁰) (J : Ideal D) (k : ℕ) : (Ideal D)⁰ :=
  ⟨∏ j : Fin (stageCount I) with k ≤ j.1, (stagePrime I j).asIdeal ^
    Multiset.count (stagePrime I j).asIdeal (UniqueFactorizationMonoid.normalizedFactors J), by
    rw [mem_nonZeroDivisors_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro j _; rw [Submodule.zero_eq_bot]; exact pow_ne_zero _ (stagePrime I j).ne_bot⟩

private lemma idealPrefix_mul_idealSuffix (I : Λ → (Ideal D)⁰) {J : (Ideal D)⁰}
    (hJ : (J : Ideal D) ∣ (coveringLcm I : Ideal D)) (k : ℕ) :
    (idealPrefix I (J : Ideal D) k : Ideal D) * (idealSuffix I (J : Ideal D) k : Ideal D) =
      (J : Ideal D) := by
  have hfp := prod_stagePrime_pow_count_eq I hJ
  change (∏ j : Fin (stageCount I) with j.1 < k, _) *
    (∏ j : Fin (stageCount I) with k ≤ j.1, _) = (J : Ideal D)
  have hnot : (Finset.univ.filter fun j : Fin (stageCount I) ↦ ¬ j.1 < k) =
      Finset.univ.filter fun j : Fin (stageCount I) ↦ k ≤ j.1 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [← hnot, Finset.prod_filter_mul_prod_filter_not (p := fun j : Fin (stageCount I) ↦ j.1 < k)]
  exact hfp

private lemma isCoprime_idealPrefix_idealSuffix (I : Λ → (Ideal D)⁰) (J : Ideal D) (k : ℕ) :
    IsCoprime (idealPrefix I J k : Ideal D) (idealSuffix I J k : Ideal D) :=
  IsCoprime.prod_left fun _ hj ↦ IsCoprime.prod_right fun _ hi ↦
    HeightOneSpectrum.isCoprime_pow_of_ne _ _ (fun h ↦
      (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2).ne
        (congrArg Fin.val (stagePrime_injective I h))) _ _

private lemma idealPrefix_dvd_stageModulus (I : Λ → (Ideal D)⁰) {J : (Ideal D)⁰}
    (hJ : (J : Ideal D) ∣ (coveringLcm I : Ideal D)) (k : ℕ) :
    (idealPrefix I (J : Ideal D) k : Ideal D) ∣ (stageModulus I k : Ideal D) := by
  rw [coe_stageModulus]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ pow_dvd_pow _
    (Ideal.count_le_of_ideal_ge (Ideal.le_of_dvd hJ) (ideal_ne_bot (coveringLcm I)) _)

private lemma idealSuffix_eq_stagePrime_pow (I : Λ → (Ideal D)⁰) {J : (Ideal D)⁰}
    {i : Fin (stageCount I)} (hJ : (J : Ideal D) ∣ (stageModulus I (i.1 + 1) : Ideal D)) :
    (idealSuffix I (J : Ideal D) i.1 : Ideal D) = (stagePrime I i).asIdeal ^
      Multiset.count (stagePrime I i).asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (J : Ideal D)) := by
  change (∏ j : Fin (stageCount I) with i.1 ≤ j.1, _) = _
  refine Finset.prod_eq_single i (fun j hj hji ↦ ?_)
    (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩) hnot)
  have hnot : (stagePrime I j).asIdeal ∉
      UniqueFactorizationMonoid.normalizedFactors (J : Ideal D) := fun hm ↦ by
    have hdvd := Ideal.dvd_iff_le.mpr ((Ideal.mem_normalizedFactors_iff (ideal_ne_bot J)).mp hm).2
    have hpQ : (stagePrime I j).asIdeal ∣ (stageModulus I (i.1 + 1) : Ideal D) := dvd_trans hdvd hJ
    rw [coe_stageModulus] at hpQ
    obtain ⟨j', hj', hpj'⟩ := (stagePrime I j).prime.exists_mem_finset_dvd hpQ
    have heq := stagePrime_injective I (HeightOneSpectrum.ext ((stagePrime I j').isMaximal.eq_of_le
      (stagePrime I j).isPrime.ne_top
      (Ideal.dvd_iff_le.mp ((stagePrime I j).prime.dvd_of_dvd_pow hpj'))).symm)
    have h1 := (Finset.mem_filter.mp hj).2; have h2 := (Finset.mem_filter.mp hj').2
    subst heq; exact hji (Fin.ext (by omega))
  rw [Multiset.count_eq_zero_of_notMem hnot, pow_zero, Ideal.one_eq_top]

end NuWeights

section ExpectationsAndBounds

variable {D Λ : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D] [Fintype Λ]

/-- Expectation `E_k[f]` of a function `f : D / Q → ℝ` under `distortExtMeas a I θ k`. -/
noncomputable def distortExp (a : Λ → D) (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ)
    (k : Fin (stageCount I + 1)) (f : D ⧸ (coveringLcm I : Ideal D) → ℝ) : ℝ := by
  classical
  have hfin : Finite (D ⧸ (coveringLcm I : Ideal D)) :=
    Ring.HasFiniteQuotients.finiteQuotient
      (by simpa only [Submodule.zero_eq_bot] using nonZeroDivisors.ne_zero (coveringLcm I).2)
  have hft : Fintype (D ⧸ (coveringLcm I : Ideal D)) := Fintype.ofFinite _
  exact ∑ z : D ⧸ (coveringLcm I : Ideal D), distortExtMeas a I θ k z * f z

/-- Sum formula for `Papers.arxiv_2610_35139.distortExp` with an arbitrary `Fintype` instance. -/
theorem distortExp_eq_sum (a : Λ → D) (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ)
    (k : Fin (stageCount I + 1)) (f : D ⧸ (coveringLcm I : Ideal D) → ℝ)
    [Fintype (D ⧸ (coveringLcm I : Ideal D))] :
    distortExp a I θ k f = ∑ z : D ⧸ (coveringLcm I : Ideal D), distortExtMeas a I θ k z * f z := by
  classical rw [distortExp]; convert Fintype.sum_congr _ _ (fun _ ↦ rfl)

/-- Linearity of `distortExp` on finite sums. -/
theorem distortExp_sum {ι : Type*} (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (k : Fin (stageCount I + 1)) (s : Finset ι)
    (f : ι → D ⧸ (coveringLcm I : Ideal D) → ℝ) :
    distortExp a I θ k (fun z ↦ ∑ j ∈ s, f j z) = ∑ j ∈ s, distortExp a I θ k (f j) := by
  classical
  have hft : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  have hmul : ∀ z : D ⧸ (coveringLcm I : Ideal D),
      distortExtMeas a I θ k z * ∑ j ∈ s, f j z =
      ∑ j ∈ s, distortExtMeas a I θ k z * f j z := fun _ ↦ Finset.mul_sum _ _ _
  rw [distortExp_eq_sum]; simp_rw [hmul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ (distortExp_eq_sum a I θ k (f j)).symm

/-- Scalar multiplication law for `distortExp`. -/
theorem distortExp_const_mul (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (k : Fin (stageCount I + 1)) (c : ℝ)
    (f : D ⧸ (coveringLcm I : Ideal D) → ℝ) :
    distortExp a I θ k (fun z ↦ c * f z) = c * distortExp a I θ k f := by
  classical
  have hft : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  rw [distortExp_eq_sum, distortExp_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Monotonicity of `distortExp`. -/
theorem distortExp_mono (a : Λ → D) (I : Λ → (Ideal D)⁰) {θ : Fin (stageCount I) → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Icc 0 (1 / 2)) (k : Fin (stageCount I + 1))
    {f g : D ⧸ (coveringLcm I : Ideal D) → ℝ} (hfg : ∀ z, f z ≤ g z) :
    distortExp a I θ k f ≤ distortExp a I θ k g := by
  classical
  have hft : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  rw [distortExp_eq_sum, distortExp_eq_sum]
  exact Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hfg z)
    (distortExtMeas_nonneg a I hθ k z)

/-- Formula for `distortExp a I θ k (g ∘ quotProj I k.1)` as a sum on `D / Q_k`. -/
theorem distortExp_comp_quotProj_eq_sum (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (k : Fin (stageCount I + 1))
    (g : D ⧸ (stageModulus I k.1 : Ideal D) → ℝ) [Fintype (D ⧸ (stageModulus I k.1 : Ideal D))] :
    distortExp a I θ k (fun z ↦ g (quotProj I k.1 z)) =
      ∑ x : D ⧸ (stageModulus I k.1 : Ideal D), distortMeas a I θ k x * g x := by
  classical
  have hftQ : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  rw [distortExp_eq_sum, sum_fiberwise_ite (quotProj I k.1)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcongr : (∑ z : D ⧸ (coveringLcm I : Ideal D),
      if quotProj I k.1 z = x then distortExtMeas a I θ k z * g (quotProj I k.1 z) else 0) =
      (∑ z : D ⧸ (coveringLcm I : Ideal D),
        if quotProj I k.1 z = x then distortExtMeas a I θ k z else 0) * g x := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with h <;> [rw [h]; rw [zero_mul]]
  rw [hcongr, sum_distortExtMeas_quotFiber_eq a I θ k x]

/-- Expectation invariance for `Q_k`-measurable functions lifted to `D / Q`. -/
theorem distortExp_comp_quotProj_eq (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc 0 (1 / 2))
    {k m : Fin (stageCount I + 1)} (hkm : k.1 ≤ m.1)
    (g : D ⧸ (stageModulus I k.1 : Ideal D) → ℝ) :
    distortExp a I θ m (fun z ↦ g (quotProj I k.1 z)) =
      distortExp a I θ k (fun z ↦ g (quotProj I k.1 z)) := by
  classical
  have hftQ : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  have hftK : Fintype (D ⧸ (stageModulus I k.1 : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  rw [distortExp_eq_sum, sum_fiberwise_ite (quotProj I k.1), distortExp_comp_quotProj_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcongr : (∑ z : D ⧸ (coveringLcm I : Ideal D),
      if quotProj I k.1 z = x then distortExtMeas a I θ m z * g (quotProj I k.1 z) else 0) =
      (∑ z : D ⧸ (coveringLcm I : Ideal D),
        if quotProj I k.1 z = x then distortExtMeas a I θ m z else 0) * g x := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with h <;> [rw [h]; rw [zero_mul]]
  rw [hcongr, sum_distortExtMeas_quotFiber_of_le a I hθ hkm x]

/-- The first moment `M_i^{(1)} = E_i[α_i]`. -/
noncomputable def stageMoment1 (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (i : Fin (stageCount I)) : ℝ :=
  distortExp a I θ i.castSucc fun z ↦ stageAlpha a I i (quotProj I i.1 z)

/-- Definitional expansion of `Papers.arxiv_2610_35139.stageMoment1`. -/
theorem stageMoment1_def (a : Λ → D) (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ)
    (i : Fin (stageCount I)) :
    stageMoment1 a I θ i =
      distortExp a I θ i.castSucc fun z ↦ stageAlpha a I i (quotProj I i.1 z) := rfl

/-- The second moment `M_i^{(2)} = E_i[α_i^2]`. -/
noncomputable def stageMoment2 (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (i : Fin (stageCount I)) : ℝ :=
  distortExp a I θ i.castSucc fun z ↦ (stageAlpha a I i (quotProj I i.1 z)) ^ 2

/-- Definitional expansion of `Papers.arxiv_2610_35139.stageMoment2`. -/
theorem stageMoment2_def (a : Λ → D) (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ)
    (i : Fin (stageCount I)) :
    stageMoment2 a I θ i =
      distortExp a I θ i.castSucc fun z ↦ (stageAlpha a I i (quotProj I i.1 z)) ^ 2 := rfl

/-- Stage error bound `β_i`, equal to `M_i^{(1)}` when `θ_i = 0` and
`min M_i^{(1)} (M_i^{(2)} / (4 θ_i (1 - θ_i)))` otherwise. -/
noncomputable def stageBeta (a : Λ → D) (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ)
    (i : Fin (stageCount I)) : ℝ := by
  classical exact if θ i = 0 then stageMoment1 a I θ i
    else min (stageMoment1 a I θ i) (stageMoment2 a I θ i / (4 * θ i * (1 - θ i)))

/-- Definitional expansion of `Papers.arxiv_2610_35139.stageBeta`. -/
theorem stageBeta_def (a : Λ → D) (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ)
    (i : Fin (stageCount I)) :
    stageBeta a I θ i = @ite ℝ (θ i = 0) (Classical.propDecidable _) (stageMoment1 a I θ i)
      (min (stageMoment1 a I θ i) (stageMoment2 a I θ i / (4 * θ i * (1 - θ i)))) := by
  classical rfl

/-- Total distortion error bound `η_* = ∑_i β_i`. -/
noncomputable def totalBeta (a : Λ → D) (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ) : ℝ :=
  ∑ i : Fin (stageCount I), stageBeta a I θ i

/-- Definitional expansion of `Papers.arxiv_2610_35139.totalBeta`. -/
theorem totalBeta_def (a : Λ → D) (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ) :
    totalBeta a I θ = ∑ i : Fin (stageCount I), stageBeta a I θ i := rfl

private lemma distortSetMeas_stageSet_eq_sum_fiber (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (i : Fin (stageCount I)) (k : Fin (stageCount I + 1))
    (hft1 : Fintype (D ⧸ (stageModulus I (i.1 + 1) : Ideal D)))
    (hftQ : Fintype (D ⧸ (coveringLcm I : Ideal D))) :
    distortSetMeas a I θ k (stageSet a I i) =
      ∑ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
        @ite ℝ (y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a I i)
          (Classical.propDecidable _)
          (∑ z : D ⧸ (coveringLcm I : Ideal D),
            @ite ℝ (quotProj I (i.1 + 1) z = y) (Classical.propDecidable _)
              (distortExtMeas a I θ k z) 0) 0 := by
  classical
  rw [distortSetMeas_eq_sum, sum_fiberwise_ite (quotProj I (i.1 + 1))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hper := mem_mk_image_iff_quotProj I (i.1 + 1) (isPeriodicMod_stageSet a I i)
  by_cases hy : y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a I i
  · simp only [hy, ↓reduceIte]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with h1 h2 <;> first | rfl | exact absurd ((hper z).mpr (h1.symm ▸ hy)) h2
  · simp only [hy, ↓reduceIte]; exact Finset.sum_eq_zero fun z _ ↦ by
      split_ifs with h1 h2
      · exact absurd ((hper z).mp h2) (h1.symm ▸ hy)
      · rfl
      · rfl

/-- Identity `M_i^{(1)} = P_i(B_i)`. -/
theorem stageMoment1_eq_distortSetMeas (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (i : Fin (stageCount I)) :
    stageMoment1 a I θ i = distortSetMeas a I θ i.castSucc (stageSet a I i) := by
  classical
  have hftQ : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  have hft1 : Fintype (D ⧸ (stageModulus I (i.1 + 1) : Ideal D)) :=
    @Fintype.ofFinite _ (quot_finite _)
  have hft0 : Fintype (D ⧸ (stageModulus I i.1 : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  have hlhs := @distortExp_comp_quotProj_eq_sum _ _ _ _ _ _ a I θ i.castSucc (stageAlpha a I i) hft0
  change stageMoment1 a I θ i = ∑ x : D ⧸ (stageModulus I i.1 : Ideal D),
    distortMeas a I θ i.castSucc x * stageAlpha a I i x at hlhs
  rw [hlhs, distortSetMeas_stageSet_eq_sum_fiber a I θ i i.castSucc hft1 hftQ]
  let B := Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a I i
  have hpos_fib := (stageFiber_norm_pos I i).ne'
  have hpos_tail : (Ideal.absNorm (tailModulus I (i.1 + 1) : Ideal D) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors _)).ne'
  have hrhs2 : ∀ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
      (∑ z : D ⧸ (coveringLcm I : Ideal D),
        if quotProj I (i.1 + 1) z = y then distortExtMeas a I θ i.castSucc z else 0) =
      distortMeas a I θ i.castSucc (stageProj I i y) /
        ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ) := fun y ↦ by
    have hcard : (Nat.card {z // quotProj I (i.1 + 1) z = y} : ℝ) =
        (Ideal.absNorm (tailModulus I (i.1 + 1) : Ideal D) : ℝ) := by
      exact_mod_cast card_quotFiber I (i.1 + 1) y
    have hcongr : ∑ z : D ⧸ (coveringLcm I : Ideal D),
        (if quotProj I (i.1 + 1) z = y then distortExtMeas a I θ i.castSucc z else 0) =
        ∑ z : D ⧸ (coveringLcm I : Ideal D),
          if quotProj I (i.1 + 1) z = y then
            distortMeas a I θ i.castSucc (stageProj I i y) /
              (Ideal.absNorm (tailModulus I i.1 : Ideal D) : ℝ) else 0 :=
      Finset.sum_congr rfl fun z _ ↦ by
        split_ifs with hz
        · rw [distortExtMeas_def]; dsimp only [Fin.val_castSucc]
          rw [← stageProj_quotProj I i z, hz]
        · rfl
    rw [hcongr, sum_ite_const, hcard, coe_tailModulus_eq_mul_succ I i, map_mul, map_pow,
      Nat.cast_mul, Nat.cast_pow]; field_simp [hpos_fib, hpos_tail]
  simp_rw [hrhs2]; rw [sum_fiberwise_ite (stageProj I i)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcongr_x : ∑ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
      (if stageProj I i y = x then if y ∈ B then distortMeas a I θ i.castSucc (stageProj I i y) /
        ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ) else 0 else 0) =
      (Nat.card {y // stageProj I i y = x ∧ y ∈ B} : ℝ) *
        (distortMeas a I θ i.castSucc x /
          ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ)) := by
    have hite : ∀ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
        (if stageProj I i y = x then if y ∈ B then distortMeas a I θ i.castSucc (stageProj I i y) /
          ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ) else 0 else 0) =
        if stageProj I i y = x ∧ y ∈ B then distortMeas a I θ i.castSucc x /
          ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ) else 0 := fun y ↦ by
      by_cases h1 : stageProj I i y = x <;> by_cases h2 : y ∈ B <;>
        simp only [h1, h2, and_self, and_true, and_false, ↓reduceIte]
    have hsc := sum_ite_const (fun y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D) ↦
      stageProj I i y = x ∧ y ∈ B) (distortMeas a I θ i.castSucc x /
        ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ))
    exact (Finset.sum_congr rfl fun y _ ↦ hite y).trans (by convert hsc)
  rw [hcongr_x, (card_stageFiber_inter_and_compl a I i x).1]; field_simp [hpos_fib]

/-- First-moment stage-set bound: `P_{i+1}(B_i) ≤ M_i^{(1)}`. -/
theorem distortSetMeas_stageSet_le_stageMoment1 (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2))
    (i : Fin (stageCount I)) :
    distortSetMeas a I θ i.succ (stageSet a I i) ≤ stageMoment1 a I θ i := by
  rw [stageMoment1_eq_distortSetMeas]
  exact distortSetMeas_succ_le_of_subset a I hθ i Set.Subset.rfl

/-- Second-moment stage-set bound: when `0 < θ_i`,
`P_{i+1}(B_i) ≤ M_i^{(2)} / (4 θ_i (1 - θ_i))`. -/
theorem distortSetMeas_stageSet_le_stageMoment2 (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2))
    {i : Fin (stageCount I)} (hθi : 0 < θ i) :
    distortSetMeas a I θ i.succ (stageSet a I i) ≤
      stageMoment2 a I θ i / (4 * θ i * (1 - θ i)) := by
  classical
  have hft1 : Fintype (D ⧸ (stageModulus I (i.1 + 1) : Ideal D)) :=
    @Fintype.ofFinite _ (quot_finite _)
  have hft0 : Fintype (D ⧸ (stageModulus I i.1 : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  have hftQ : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  have h1θ : 0 < 1 - θ i := by linarith [(hθ i).2]
  let B := Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a I i
  rw [distortSetMeas_stageSet_eq_sum_fiber a I θ i i.succ hft1 hftQ]
  have hfib_m : ∀ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
      (∑ z : D ⧸ (coveringLcm I : Ideal D),
        if quotProj I (i.1 + 1) z = y then distortExtMeas a I θ i.succ z else 0) =
      distortMeas a I θ i.succ y := fun y ↦ by
    simpa only [Fin.val_succ] using sum_distortExtMeas_quotFiber_eq a I θ i.succ y
  simp_rw [hfib_m]; rw [sum_fiberwise_ite (stageProj I i)]
  have hfib_eq : ∀ x : D ⧸ (stageModulus I i.1 : Ideal D),
      (∑ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
        if stageProj I i y = x then if y ∈ B then distortMeas a I θ i.succ y else 0 else 0) =
      distortMeas a I θ i.castSucc x * max 0 (stageAlpha a I i x - θ i) / (1 - θ i) := fun x ↦ by
    by_cases hle : stageAlpha a I i x ≤ θ i
    · have hzero : ∀ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
          (if stageProj I i y = x then if y ∈ B then distortMeas a I θ i.succ y else 0 else 0) =
          0 := fun y ↦ by
        by_cases h1 : stageProj I i y = x <;> by_cases h2 : y ∈ B <;>
          simp only [h1, h2, ↓reduceIte]
        rw [distortMeas_succ, stageFactor_def]
        have h1' : stageAlpha a I i (stageProj I i y) ≤ θ i := h1 ▸ hle
        have h2' : y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) ''
            stageSet a I i := h2
        simp only [h1', h2', ↓reduceIte, zero_mul]
      rw [Finset.sum_eq_zero (fun y _ ↦ hzero y), max_eq_left (by linarith), mul_zero, zero_div]
    · have hαpos : 0 < stageAlpha a I i x := lt_of_le_of_lt (hθ i).1 (not_le.mp hle)
      have hite : ∀ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
          (if stageProj I i y = x then if y ∈ B then distortMeas a I θ i.succ y else 0 else 0) =
          if stageProj I i y = x ∧ y ∈ B then
            ((stageAlpha a I i x - θ i) / (stageAlpha a I i x * (1 - θ i))) *
              (distortMeas a I θ i.castSucc x /
                ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ)) else 0 := fun y ↦ by
        by_cases h1 : stageProj I i y = x <;> by_cases h2 : y ∈ B <;>
          simp only [h1, h2, and_self, and_true, and_false, ↓reduceIte]
        rw [distortMeas_succ, stageFactor_def, h1]
        have h2' : y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) ''
            stageSet a I i := h2
        simp only [hle, h2', ↓reduceIte]
      have hsc := sum_ite_const (fun y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D) ↦
        stageProj I i y = x ∧ y ∈ B) (((stageAlpha a I i x - θ i) /
          (stageAlpha a I i x * (1 - θ i))) * (distortMeas a I θ i.castSucc x /
          ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ)))
      have hsum_x : (∑ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
          if stageProj I i y = x then if y ∈ B then distortMeas a I θ i.succ y else 0 else 0) =
          (Nat.card {y // stageProj I i y = x ∧ y ∈ B} : ℝ) *
            (((stageAlpha a I i x - θ i) / (stageAlpha a I i x * (1 - θ i))) *
              (distortMeas a I θ i.castSucc x /
                ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ))) :=
        (Finset.sum_congr rfl fun y _ ↦ hite y).trans (by convert hsc)
      rw [hsum_x, (card_stageFiber_inter_and_compl a I i x).1, max_eq_right (by linarith)]
      field_simp [hαpos.ne', h1θ.ne', (stageFiber_norm_pos I i).ne']
  rw [Finset.sum_congr rfl fun x _ ↦ hfib_eq x]
  have hm2 := @distortExp_comp_quotProj_eq_sum _ _ _ _ _ _ a I θ i.castSucc
    (fun x ↦ (stageAlpha a I i x) ^ 2) hft0
  change stageMoment2 a I θ i = ∑ x : D ⧸ (stageModulus I i.1 : Ideal D),
    distortMeas a I θ i.castSucc x * (stageAlpha a I i x) ^ 2 at hm2
  rw [hm2, div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hp := distortMeas_nonneg a I hθ i.castSucc x
  have hquad : 4 * θ i * max 0 (stageAlpha a I i x - θ i) ≤ (stageAlpha a I i x) ^ 2 := by
    by_cases h : stageAlpha a I i x ≤ θ i
    · rw [max_eq_left (by linarith), mul_zero]; exact sq_nonneg _
    · rw [max_eq_right (by linarith)]; nlinarith [sq_nonneg (stageAlpha a I i x - 2 * θ i)]
  rw [div_le_div_iff₀ h1θ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hquad (mul_nonneg hp h1θ.le)]

/-- Combined stage-set bound: `P_{i+1}(B_i) ≤ β_i`. -/
theorem distortSetMeas_stageSet_le_stageBeta (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2))
    (i : Fin (stageCount I)) :
    distortSetMeas a I θ i.succ (stageSet a I i) ≤ stageBeta a I θ i := by
  classical rw [stageBeta_def]; split_ifs with h0
  · exact distortSetMeas_stageSet_le_stageMoment1 a I hθ i
  · exact le_min (distortSetMeas_stageSet_le_stageMoment1 a I hθ i)
      (distortSetMeas_stageSet_le_stageMoment2 a I hθ (lt_of_le_of_ne (hθ i).1 (Ne.symm h0)))

private lemma distortSetMeas_coset_eq_div (a : Λ → D) (I : Λ → (Ideal D)⁰)
    (θ : Fin (stageCount I) → ℝ) (k : Fin (stageCount I + 1)) {J : (Ideal D)⁰}
    (hJ : (J : Ideal D) ∣ (coveringLcm I : Ideal D)) (b : D) :
    distortSetMeas a I θ k (coset b (J : Ideal D)) =
      distortSetMeas a I θ k (coset b (idealPrefix I (J : Ideal D) k.1 : Ideal D)) /
        (Ideal.absNorm (idealSuffix I (J : Ideal D) k.1 : Ideal D) : ℝ) := by
  classical
  have hftQ : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  have hftK : Fintype (D ⧸ (stageModulus I k.1 : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  have hftT : Fintype (D ⧸ (tailModulus I k.1 : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  let J₁ := idealPrefix I (J : Ideal D) k.1; let J₂ := idealSuffix I (J : Ideal D) k.1
  have hJ1_le : (stageModulus I k.1 : Ideal D) ≤ (J₁ : Ideal D) :=
    Ideal.dvd_iff_le.mp (idealPrefix_dvd_stageModulus I hJ k.1)
  have hJ2_le : (tailModulus I k.1 : Ideal D) ≤ (J₂ : Ideal D) := Ideal.dvd_iff_le.mp (by
    rw [coe_tailModulus]; exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ pow_dvd_pow _
      (Ideal.count_le_of_ideal_ge (Ideal.le_of_dvd hJ) (ideal_ne_bot (coveringLcm I)) _))
  let f2 := Ideal.Quotient.factor hJ2_le
  have hmk_iff : ∀ {Q₀ J₀ : (Ideal D)⁰} (hQJ : (Q₀ : Ideal D) ≤ (J₀ : Ideal D)) (w : D),
      Ideal.Quotient.mk (Q₀ : Ideal D) w ∈
        Ideal.Quotient.mk (Q₀ : Ideal D) '' coset b (J₀ : Ideal D) ↔ w - b ∈ (J₀ : Ideal D) :=
    fun {Q₀ J₀} hQJ w ↦ ⟨fun ⟨_, hu, huw⟩ ↦ ((isPeriodicMod_mono hQJ
      (isPeriodicMod_coset b J₀)).mem_iff_of_mk_eq huw).mp hu, fun hw ↦ ⟨w, hw, rfl⟩⟩
  have hmul := idealPrefix_mul_idealSuffix I hJ k.1
  have hcop := isCoprime_idealPrefix_idealSuffix I (J : Ideal D) k.1
  have hequiv : ∀ z : D ⧸ (coveringLcm I : Ideal D),
      z ∈ Ideal.Quotient.mk (coveringLcm I : Ideal D) '' coset b (J : Ideal D) ↔
        (quotCrtEquiv I k.1 z).1 ∈
          Ideal.Quotient.mk (stageModulus I k.1 : Ideal D) '' coset b (J₁ : Ideal D) ∧
        f2 (quotCrtEquiv I k.1 z).2 = Ideal.Quotient.mk (J₂ : Ideal D) b := fun z ↦ by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hmk_iff (Ideal.dvd_iff_le.mp hJ), quotCrtEquiv_mk, hmk_iff hJ1_le]
    simp only [f2, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    rw [← hmul, Ideal.mul_eq_inf_of_isCoprime hcop, Submodule.mem_inf]
  have hsum_J : distortSetMeas a I θ k (coset b (J : Ideal D)) =
      (∑ x : D ⧸ (stageModulus I k.1 : Ideal D),
        if x ∈ Ideal.Quotient.mk (stageModulus I k.1 : Ideal D) '' coset b (J₁ : Ideal D) then
          distortMeas a I θ k x else 0) *
        ((Nat.card {y : D ⧸ (tailModulus I k.1 : Ideal D) //
          f2 y = Ideal.Quotient.mk (J₂ : Ideal D) b} : ℝ) /
          (Ideal.absNorm (tailModulus I k.1 : Ideal D) : ℝ)) := by
    rw [distortSetMeas_eq_sum]
    have hcomp := Fintype.sum_equiv (quotCrtEquiv I k.1).toEquiv
      (fun z ↦ if z ∈ Ideal.Quotient.mk (coveringLcm I : Ideal D) '' coset b (J : Ideal D) then
        distortExtMeas a I θ k z else 0)
      (fun p ↦ if p.1 ∈ Ideal.Quotient.mk (stageModulus I k.1 : Ideal D) '' coset b (J₁ : Ideal D) ∧
        f2 p.2 = Ideal.Quotient.mk (J₂ : Ideal D) b then
        distortMeas a I θ k p.1 / (Ideal.absNorm (tailModulus I k.1 : Ideal D) : ℝ) else 0)
      (fun z ↦ by
        have hfst : ((quotCrtEquiv I k.1).toEquiv z).1 = quotProj I k.1 z :=
          quotCrtEquiv_fst I k.1 z
        change (if z ∈ Ideal.Quotient.mk (coveringLcm I : Ideal D) '' coset b (J : Ideal D) then
            distortExtMeas a I θ k z else 0) =
          if ((quotCrtEquiv I k.1).toEquiv z).1 ∈
              Ideal.Quotient.mk (stageModulus I k.1 : Ideal D) '' coset b (J₁ : Ideal D) ∧
            f2 ((quotCrtEquiv I k.1).toEquiv z).2 = Ideal.Quotient.mk (J₂ : Ideal D) b then
            distortMeas a I θ k ((quotCrtEquiv I k.1).toEquiv z).1 /
              (Ideal.absNorm (tailModulus I k.1 : Ideal D) : ℝ) else 0
        rw [hequiv z, distortExtMeas_def, ← hfst]; convert rfl)
    rw [hcomp, Fintype.sum_prod_type, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ Ideal.Quotient.mk (stageModulus I k.1 : Ideal D) '' coset b (J₁ : Ideal D)
    · simp only [hx, ↓reduceIte, true_and]
      rw [sum_ite_const (fun y ↦ f2 y = Ideal.Quotient.mk (J₂ : Ideal D) b)]; ring
    · simp only [hx, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero]
  have hsum_J1 : distortSetMeas a I θ k (coset b (J₁ : Ideal D)) =
      ∑ x : D ⧸ (stageModulus I k.1 : Ideal D),
        if x ∈ Ideal.Quotient.mk (stageModulus I k.1 : Ideal D) '' coset b (J₁ : Ideal D) then
          distortMeas a I θ k x else 0 := by
    rw [distortSetMeas_eq_sum, sum_fiberwise_ite (quotProj I k.1)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hper := mem_mk_image_iff_quotProj I k.1
      (isPeriodicMod_mono hJ1_le (isPeriodicMod_coset b J₁))
    by_cases hx : x ∈ Ideal.Quotient.mk (stageModulus I k.1 : Ideal D) '' coset b (J₁ : Ideal D)
    · simp only [hx, ↓reduceIte, ← sum_distortExtMeas_quotFiber_eq a I θ k x]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs with h1 h2 <;> first | rfl | exact absurd ((hper z).mpr (h1.symm ▸ hx)) h2
    · simp only [hx, ↓reduceIte]; exact Finset.sum_eq_zero fun z _ ↦ by
        split_ifs with h1 h2
        · exact absurd ((hper z).mp h2) (h1.symm ▸ hx)
        · rfl
        · rfl
  have hfib2 : (Nat.card {y : D ⧸ (tailModulus I k.1 : Ideal D) //
      f2 y = Ideal.Quotient.mk (J₂ : Ideal D) b} : ℝ) * (Ideal.absNorm (J₂ : Ideal D) : ℝ) =
      (Ideal.absNorm (tailModulus I k.1 : Ideal D) : ℝ) := by
    exact_mod_cast natCard_factor_fiber hJ2_le (Ideal.Quotient.mk (J₂ : Ideal D) b)
  have hJ2_pos : (Ideal.absNorm (J₂ : Ideal D) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J₂)).ne'
  have htail_pos : (Ideal.absNorm (tailModulus I k.1 : Ideal D) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors (tailModulus I k.1))).ne'
  have hcard_eq : (Nat.card {y : D ⧸ (tailModulus I k.1 : Ideal D) //
      f2 y = Ideal.Quotient.mk (J₂ : Ideal D) b} : ℝ) =
      (Ideal.absNorm (tailModulus I k.1 : Ideal D) : ℝ) / (Ideal.absNorm (J₂ : Ideal D) : ℝ) :=
    eq_div_of_mul_eq hJ2_pos hfib2
  rw [hsum_J, ← hsum_J1, hcard_eq]; dsimp only [J₁, J₂]; field_simp [hJ2_pos, htail_pos]

private lemma distortSetMeas_coset_le_of_dvd_stageModulus (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2))
    (k : Fin (stageCount I + 1)) {J : (Ideal D)⁰}
    (hJ : (J : Ideal D) ∣ (stageModulus I k.1 : Ideal D)) (b : D) :
    distortSetMeas a I θ k (coset b (J : Ideal D)) ≤
      distortNu I θ (J : Ideal D) / (Ideal.absNorm (J : Ideal D) : ℝ) := by
  induction k using Fin.induction generalizing J with
  | zero =>
    rw [Fin.val_zero, stageModulus_zero, Submonoid.coe_one, Ideal.one_eq_top,
      Ideal.dvd_iff_le, top_le_iff] at hJ
    rw [hJ, coset_top, distortSetMeas_univ a I hθ 0, distortNu_top, Ideal.absNorm_top,
      Nat.cast_one, div_one]
  | succ i ih =>
    have hJ_Q := dvd_trans hJ (stageModulus_dvd_coveringLcm I i.succ.1)
    let e := Multiset.count (stagePrime I i).asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (J : Ideal D))
    let J₀ := idealPrefix I (J : Ideal D) i.1
    have hJ0_dvd := idealPrefix_dvd_stageModulus I hJ_Q i.1
    have hsuf := idealSuffix_eq_stagePrime_pow I hJ
    have hJ0_mul : (J₀ : Ideal D) * (stagePrime I i).asIdeal ^ e = (J : Ideal D) := by
      rw [← hsuf]; exact idealPrefix_mul_idealSuffix I hJ_Q i.1
    by_cases he0 : e = 0
    · have hJ_Qi : (J : Ideal D) ∣ (stageModulus I i.1 : Ideal D) := by
        rwa [← hJ0_mul, he0, pow_zero, Ideal.one_eq_top, Ideal.mul_top]
      rw [distortSetMeas_succ_eq_of_isPeriodicMod a I hθ i
        (isPeriodicMod_mono (Ideal.dvd_iff_le.mp hJ_Qi) (isPeriodicMod_coset b J))]
      exact ih hJ_Qi
    · have he1 : 1 ≤ e := Nat.pos_of_ne_zero he0
      have hcop : IsCoprime (J₀ : Ideal D) ((stagePrime I i).asIdeal ^ e) := by
        rw [← hsuf]; exact isCoprime_idealPrefix_idealSuffix I (J : Ideal D) i.1
      have hfut := distortSetMeas_coset_eq_div a I θ i.castSucc hJ_Q b
      change distortSetMeas a I θ i.castSucc (coset b (J : Ideal D)) =
          distortSetMeas a I θ i.castSucc (coset b (J₀ : Ideal D)) /
            (Ideal.absNorm (idealSuffix I (J : Ideal D) i.1 : Ideal D) : ℝ) at hfut
      rw [hsuf] at hfut
      have h1θ : 0 < 1 - θ i := by linarith [(hθ i).2]
      have hp_pos : (0 : ℝ) < Ideal.absNorm ((stagePrime I i).asIdeal ^ e) := by
        have h1 := one_lt_absNorm_stagePrime I i; rw [map_pow]; positivity
      have hih := ih hJ0_dvd
      have hnu : distortNu I θ (J : Ideal D) = distortNu I θ (J₀ : Ideal D) * (1 - θ i)⁻¹ := by
        rw [← hJ0_mul, distortNu_mul_of_isCoprime I θ hcop, distortNu_stagePrime_pow I θ i he1]
      have hnorm : (Ideal.absNorm (J : Ideal D) : ℝ) =
          (Ideal.absNorm (J₀ : Ideal D) : ℝ) *
            (Ideal.absNorm ((stagePrime I i).asIdeal ^ e) : ℝ) := by
        rw [← hJ0_mul, map_mul, Nat.cast_mul]
      calc distortSetMeas a I θ i.succ (coset b (J : Ideal D))
          ≤ (1 - θ i)⁻¹ * distortSetMeas a I θ i.castSucc (coset b (J : Ideal D)) :=
            distortSetMeas_succ_le a I hθ i _
        _ = (1 - θ i)⁻¹ * (distortSetMeas a I θ i.castSucc (coset b (J₀ : Ideal D)) /
              (Ideal.absNorm ((stagePrime I i).asIdeal ^ e) : ℝ)) := by rw [hfut]
        _ ≤ (1 - θ i)⁻¹ * ((distortNu I θ (J₀ : Ideal D) / (Ideal.absNorm (J₀ : Ideal D) : ℝ)) /
              (Ideal.absNorm ((stagePrime I i).asIdeal ^ e) : ℝ)) := by gcongr
        _ = distortNu I θ (J : Ideal D) / (Ideal.absNorm (J : Ideal D) : ℝ) := by
            rw [hnu, hnorm]; ring

/-- Residue-class measure bound: for every stage `k`, every `J ∣ coveringLcm I`,
and every `b : D`, `P_k(b + J) ≤ ν((J, Q_k)) / N(J)`. -/
theorem distortSetMeas_coset_le (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2))
    (k : Fin (stageCount I + 1)) {J : (Ideal D)⁰}
    (hJ : (J : Ideal D) ∣ (coveringLcm I : Ideal D)) (b : D) :
    distortSetMeas a I θ k (coset b (J : Ideal D)) ≤
      distortNu I θ ((J : Ideal D) ⊔ (stageModulus I k.1 : Ideal D)) /
        (Ideal.absNorm (J : Ideal D) : ℝ) := by
  have hfut := distortSetMeas_coset_eq_div a I θ k hJ b
  have hbound := distortSetMeas_coset_le_of_dvd_stageModulus a I hθ k
    (idealPrefix_dvd_stageModulus I hJ k.1) b
  have hcop : IsCoprime (idealSuffix I (J : Ideal D) k.1 : Ideal D)
      (stageModulus I k.1 : Ideal D) := by
    rw [coe_stageModulus]
    exact IsCoprime.prod_left fun i hi ↦ IsCoprime.prod_right fun j hj ↦
      HeightOneSpectrum.isCoprime_pow_of_ne _ _ (fun h ↦
        (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2).ne'
          (congrArg Fin.val (stagePrime_injective I h))) _ _
  have hmul := idealPrefix_mul_idealSuffix I hJ k.1
  have hsup : (idealPrefix I (J : Ideal D) k.1 : Ideal D) =
      (J : Ideal D) ⊔ (stageModulus I k.1 : Ideal D) := by
    have hle := Ideal.dvd_iff_le.mp (idealPrefix_dvd_stageModulus I hJ k.1)
    calc (idealPrefix I (J : Ideal D) k.1 : Ideal D)
        = (idealPrefix I (J : Ideal D) k.1 : Ideal D) ⊔ (stageModulus I k.1 : Ideal D) :=
          (sup_eq_left.mpr hle).symm
      _ = ((idealPrefix I (J : Ideal D) k.1 : Ideal D) *
            (idealSuffix I (J : Ideal D) k.1 : Ideal D)) ⊔ (stageModulus I k.1 : Ideal D) :=
          (Ideal.mul_sup_eq_of_coprime_right hcop.sup_eq).symm
      _ = (J : Ideal D) ⊔ (stageModulus I k.1 : Ideal D) := by rw [hmul]
  have hnorm_pos : (0 : ℝ) < Ideal.absNorm (idealSuffix I (J : Ideal D) k.1 : Ideal D) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors _)
  have hnorm_mul : (Ideal.absNorm (J : Ideal D) : ℝ) =
      (Ideal.absNorm (idealPrefix I (J : Ideal D) k.1 : Ideal D) : ℝ) *
        (Ideal.absNorm (idealSuffix I (J : Ideal D) k.1 : Ideal D) : ℝ) := by
    have h := congrArg Ideal.absNorm hmul; rw [map_mul] at h; exact_mod_cast h.symm
  rw [hsup] at hbound hnorm_mul
  calc distortSetMeas a I θ k (coset b (J : Ideal D))
      = distortSetMeas a I θ k (coset b (idealPrefix I (J : Ideal D) k.1 : Ideal D)) /
          (Ideal.absNorm (idealSuffix I (J : Ideal D) k.1 : Ideal D) : ℝ) := hfut
    _ ≤ (distortNu I θ ((J : Ideal D) ⊔ (stageModulus I k.1 : Ideal D)) /
            (Ideal.absNorm ((J : Ideal D) ⊔ (stageModulus I k.1 : Ideal D)) : ℝ)) /
          (Ideal.absNorm (idealSuffix I (J : Ideal D) k.1 : Ideal D) : ℝ) := by
          rw [← hsup]; gcongr; rw [hsup]; exact hbound
    _ = distortNu I θ ((J : Ideal D) ⊔ (stageModulus I k.1 : Ideal D)) /
          (Ideal.absNorm (J : Ideal D) : ℝ) := by rw [hnorm_mul]; ring

private lemma log_stageFactor_le_two_mul_alpha (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} {i : Fin (stageCount I)} (hθi : θ i ∈ Set.Icc 0 (1 / 2))
    (y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D)) :
    max 0 (Real.log (stageFactor a I θ i y)) ≤ 2 * stageAlpha a I i (stageProj I i y) := by
  classical
  let α := stageAlpha a I i (stageProj I i y)
  have hα0 : 0 ≤ α := stageAlpha_nonneg a I i _
  have h1θ : 0 < 1 - θ i := by linarith [hθi.2]
  have hlog_inv : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → Real.log ((1 - u)⁻¹) ≤ 2 * u := fun u hu0 hu12 ↦ by
    have h1u : 0 < 1 - u := by linarith
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
    have h2 : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1u.ne']; ring
    have h3 : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ h1u]; nlinarith
    linarith
  refine max_le (by positivity) ?_
  by_cases hy : y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a I i
  · have hle1 := stageFactor_le_one_of_mem a I hθi hy
    by_cases h0 : stageFactor a I θ i y = 0
    · rw [h0, Real.log_zero]; positivity
    · exact (Real.log_nonpos (lt_of_le_of_ne (stageFactor_bounds a I hθi y).1 (Ne.symm h0)).le
        hle1).trans (by positivity)
  · rw [stageFactor_def]; simp only [hy, ↓reduceIte]
    split_ifs with hle
    · exact hlog_inv α hα0 (hle.trans hθi.2)
    · by_cases hα12 : α ≤ 1 / 2
      · exact (Real.log_le_log (inv_pos.mpr h1θ) (inv_anti₀ (by linarith) (by linarith))).trans
          (hlog_inv α hα0 hα12)
      · have hle2 : (1 - θ i)⁻¹ ≤ 2 :=
          (inv_le_comm₀ h1θ (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num; linarith [hθi.2])
        have hlog2 : Real.log 2 ≤ 1 := by
          have hl : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (zero_lt_two' ℝ); linarith
        have hlog_le := Real.log_le_log (inv_pos.mpr h1θ) hle2; linarith [not_le.mp hα12]

private lemma pointwiseDistortion_le_sum_alpha (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc 0 (1 / 2))
    (k : Fin (stageCount I + 1)) (z : D ⧸ (coveringLcm I : Ideal D)) :
    pointwiseDistortion a I θ k z ≤
      2 * ∑ j : Fin (stageCount I) with j.1 < k.1, stageAlpha a I j (quotProj I j.1 z) := by
  classical rw [pointwiseDistortion_def]
  have h0_pos := distortExtMeas_zero_pos a I θ z
  by_cases hz : distortExtMeas a I θ k z = 0
  · rw [hz, zero_div, Real.log_zero, max_self]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ stageAlpha_nonneg a I j _)
  · have hdiv : distortExtMeas a I θ k z / distortExtMeas a I θ 0 z =
        ∏ j : Fin (stageCount I) with j.1 < k.1, stageFactor a I θ j (quotProj I (j.1 + 1) z) := by
      rw [distortExtMeas_eq_prod_stageFactor, mul_div_cancel_right₀ _ h0_pos.ne']
    have hfac_ne : ∀ j ∈ Finset.univ.filter (fun j : Fin (stageCount I) ↦ j.1 < k.1),
        stageFactor a I θ j (quotProj I (j.1 + 1) z) ≠ 0 := fun j hj hzero ↦ by
      have hp0 := Finset.prod_eq_zero (f := fun j ↦ stageFactor a I θ j (quotProj I (j.1 + 1) z))
        hj hzero
      rw [← hdiv] at hp0; exact hz ((div_eq_zero_iff.mp hp0).resolve_right h0_pos.ne')
    rw [hdiv, Real.log_prod (s := Finset.univ.filter (fun j : Fin (stageCount I) ↦ j.1 < k.1))
      (f := fun j ↦ stageFactor a I θ j (quotProj I (j.1 + 1) z)) hfac_ne]
    refine max_le (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun j _ ↦ stageAlpha_nonneg a I j _)) ?_
    calc ∑ j : Fin (stageCount I) with j.1 < k.1,
          Real.log (stageFactor a I θ j (quotProj I (j.1 + 1) z))
        ≤ ∑ j : Fin (stageCount I) with j.1 < k.1,
            max 0 (Real.log (stageFactor a I θ j (quotProj I (j.1 + 1) z))) :=
          Finset.sum_le_sum fun _ _ ↦ le_max_right _ _
      _ ≤ ∑ j : Fin (stageCount I) with j.1 < k.1,
            2 * stageAlpha a I j (quotProj I j.1 z) := Finset.sum_le_sum fun j _ ↦ by
            simpa only [stageProj_quotProj] using
              log_stageFactor_le_two_mul_alpha a I (hθ j) (quotProj I (j.1 + 1) z)
      _ = 2 * ∑ j : Fin (stageCount I) with j.1 < k.1,
            stageAlpha a I j (quotProj I j.1 z) := (Finset.mul_sum _ _ _).symm

/-- Average distortion bound: `E_k[Δ_k] ≤ 2 * ∑_{λ : I_λ ∣ Q_k} ν(I_λ) / N(I_λ)`. -/
theorem distortExp_pointwiseDistortion_le (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc 0 (1 / 2))
    (k : Fin (stageCount I + 1)) :
    distortExp a I θ k (pointwiseDistortion a I θ k) ≤
      2 * ∑ l ∈ @Finset.filter Λ (fun l ↦ (I l : Ideal D) ∣ (stageModulus I k.1 : Ideal D))
        (Classical.decPred _) Finset.univ,
        distortNu I θ (I l : Ideal D) / (Ideal.absNorm (I l : Ideal D) : ℝ) := by
  classical
  have h1 := distortExp_mono a I hθ k (pointwiseDistortion_le_sum_alpha a I hθ k)
  rw [distortExp_const_mul, distortExp_sum] at h1
  have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin (stageCount I) ↦ j.1 < k.1),
      distortExp a I θ k (fun z ↦ stageAlpha a I j (quotProj I j.1 z)) ≤
        ∑ l ∈ stageIndices I j,
          distortNu I θ (I l : Ideal D) / (Ideal.absNorm (I l : Ideal D) : ℝ) := fun j hj ↦ by
    have heq := distortExp_comp_quotProj_eq a I hθ (k := j.castSucc) (m := k)
      (Finset.mem_filter.mp hj).2.le (stageAlpha a I j)
    dsimp only [Fin.val_castSucc] at heq
    rw [heq, ← stageMoment1_def, stageMoment1_eq_distortSetMeas, stageSet_def]
    have hiU : (⋃ l ∈ stageIndices I j, coset (a l) (I l : Ideal D)) =
        ⋃ l : stageIndices I j, coset (a l.1) (I l.1 : Ideal D) := by ext x; simp
    have hset_le := distortSetMeas_iUnion_le a I hθ j.castSucc
      (fun l : stageIndices I j ↦ coset (a l.1) (I l.1 : Ideal D))
    rw [← hiU] at hset_le
    change _ ≤ ∑ l ∈ (stageIndices I j).attach,
      distortSetMeas a I θ j.castSucc (coset (a l.1) (I l.1 : Ideal D)) at hset_le
    rw [Finset.sum_attach (stageIndices I j)
      (fun l ↦ distortSetMeas a I θ j.castSucc (coset (a l) (I l : Ideal D)))] at hset_le
    refine hset_le.trans (Finset.sum_le_sum fun l _ ↦ ?_)
    have hcb := distortSetMeas_coset_le a I hθ j.castSucc (coveringLcm_dvd I l) (a l)
    have hnu := distortNu_mono_dvd I hθ (Ideal.dvd_iff_le.mpr (le_sup_left :
      (I l : Ideal D) ≤ (I l : Ideal D) ⊔ (stageModulus I j.castSucc.1 : Ideal D)))
    exact hcb.trans (div_le_div_of_nonneg_right hnu (Nat.cast_nonneg _))
  have hdisj : ((Finset.univ.filter (fun j : Fin (stageCount I) ↦ j.1 < k.1) :
      Finset (Fin (stageCount I))) : Set _).PairwiseDisjoint (stageIndices I) :=
    fun _ _ _ _ hne ↦ stageIndices_disjoint I hne
  have hsub : (Finset.univ.filter (fun j : Fin (stageCount I) ↦ j.1 < k.1)).biUnion
      (stageIndices I) ⊆
      @Finset.filter Λ (fun l ↦ (I l : Ideal D) ∣ (stageModulus I k.1 : Ideal D))
        (Classical.decPred _) Finset.univ := fun l hl ↦ by
    obtain ⟨j, hj, hlj⟩ := Finset.mem_biUnion.mp hl; rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, dvd_trans ((mem_stageIndices_iff I j l).mp hlj).1
      (stageModulus_dvd_of_le I hj.2)⟩
  have hbu := Finset.sum_biUnion hdisj
    (f := fun l ↦ distortNu I θ (I l : Ideal D) / (Ideal.absNorm (I l : Ideal D) : ℝ))
  have hle_filt : ∑ l ∈ (Finset.univ.filter (fun j : Fin (stageCount I) ↦ j.1 < k.1)).biUnion
      (stageIndices I), distortNu I θ (I l : Ideal D) / (Ideal.absNorm (I l : Ideal D) : ℝ) ≤
      ∑ l ∈ @Finset.filter Λ (fun l ↦ (I l : Ideal D) ∣ (stageModulus I k.1 : Ideal D))
        (Classical.decPred _) Finset.univ,
        distortNu I θ (I l : Ideal D) / (Ideal.absNorm (I l : Ideal D) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      div_nonneg ((one_le_distortNu I hθ _).trans' zero_le_one) (Nat.cast_nonneg _)
  rw [hbu] at hle_filt
  exact h1.trans (mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum hterm).trans hle_filt) (by norm_num))

end ExpectationsAndBounds

section AbstractDistortion

variable {D Λ : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D] [Fintype Λ]

private lemma exp_sum_le_sum_exp {ι : Type*} (s : Finset ι) {w p : ι → ℝ}
    (hw0 : ∀ z ∈ s, 0 ≤ w z) (hw1 : ∑ z ∈ s, w z = 1) :
    Real.exp (∑ z ∈ s, w z * p z) ≤ ∑ z ∈ s, w z * Real.exp (p z) := by
  let m := ∑ z ∈ s, w z * p z
  have hsum : ∑ z ∈ s, w z * (p z - m + 1) ≤ ∑ z ∈ s, w z * (Real.exp (p z) / Real.exp m) :=
    Finset.sum_le_sum fun z hz ↦ by
      rw [← Real.exp_sub]
      exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp (p z - m)) (hw0 z hz)
  have hlhs : ∑ z ∈ s, w z * (p z - m + 1) = 1 := by
    have h1 : ∀ z : ι, w z * (p z - m + 1) = (w z * p z - w z * m) + w z := fun z ↦ by ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]; ring
  have hrhs : ∑ z ∈ s, w z * (Real.exp (p z) / Real.exp m) =
      (∑ z ∈ s, w z * Real.exp (p z)) * (Real.exp m)⁻¹ := by
    simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  rw [hlhs, hrhs, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos m), one_mul] at hsum; exact hsum

private lemma distortSetMeas_uncoveredSet_ge (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc 0 (1 / 2))
    (hI : ∀ l : Λ, (I l : Ideal D) ≠ ⊤) :
    1 - totalBeta a I θ ≤
      distortSetMeas a I θ (Fin.last (stageCount I)) (uncoveredSet a I) := by
  let nLast : Fin (stageCount I + 1) := Fin.last (stageCount I)
  have hcompl := distortSetMeas_compl a I hθ nLast (isPeriodicMod_uncoveredSet a I)
  rw [uncoveredSet_eq_compl_iUnion_stageSet a I hI] at hcompl ⊢; rw [compl_compl] at hcompl
  have htot : distortSetMeas a I θ nLast (⋃ i : Fin (stageCount I), stageSet a I i) ≤
      totalBeta a I θ := by
    rw [totalBeta_def]
    refine (distortSetMeas_iUnion_le a I hθ nLast (stageSet a I)).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
    have hle : i.succ.1 ≤ nLast.1 := i.2
    rw [distortSetMeas_eq_of_isPeriodicMod_of_le a I hθ (k := i.succ) (m := nLast) hle
      (isPeriodicMod_stageSet a I i)]
    exact distortSetMeas_stageSet_le_stageBeta a I hθ i
  linarith

/-- Nonemptiness of the uncovered set: if `η_* < 1` and every modulus is proper, then
`uncoveredSet a I` is nonempty. -/
theorem uncoveredSet_nonempty_of_totalBeta_lt_one (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc 0 (1 / 2))
    (hI : ∀ l : Λ, (I l : Ideal D) ≠ ⊤) (hbeta : totalBeta a I θ < 1) :
    (uncoveredSet a I).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hle := distortSetMeas_uncoveredSet_ge a I hθ hI
  rw [hemp, distortSetMeas_empty] at hle; linarith

/-- Abstract distortion criterion: if `η_* < 1` and every modulus is proper,
then `d(R) ≥ (1 - η_*) * exp(-(2 / (1 - η_*)) * ∑ λ, ν(I_λ) / N(I_λ))`. -/
theorem periodicDensity_uncoveredSet_ge_of_totalBeta_lt_one (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc 0 (1 / 2))
    (hI : ∀ l : Λ, (I l : Ideal D) ≠ ⊤) (hbeta : totalBeta a I θ < 1) :
    (1 - totalBeta a I θ) * Real.exp (-(2 / (1 - totalBeta a I θ)) *
      ∑ l : Λ, distortNu I θ (I l : Ideal D) / (Ideal.absNorm (I l : Ideal D) : ℝ)) ≤
      periodicDensity D (uncoveredSet a I) := by
  classical
  have hftQ : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite _)
  let nLast : Fin (stageCount I + 1) := Fin.last (stageCount I)
  let R := uncoveredSet a I
  let s : Finset (D ⧸ (coveringLcm I : Ideal D)) :=
    Finset.univ.filter fun z ↦ z ∈ Ideal.Quotient.mk (coveringLcm I : Ideal D) '' R
  let PR : ℝ := distortSetMeas a I θ nLast R
  have hm_pos : 0 < 1 - totalBeta a I θ := by linarith
  have hPR_ge : 1 - totalBeta a I θ ≤ PR := distortSetMeas_uncoveredSet_ge a I hθ hI
  have hPR_pos : 0 < PR := hm_pos.trans_le hPR_ge
  have hPR_sum : ∑ z ∈ s, distortExtMeas a I θ nLast z = PR := by
    change ∑ z ∈ Finset.univ.filter (fun z ↦ z ∈ Ideal.Quotient.mk (coveringLcm I : Ideal D) '' R),
      distortExtMeas a I θ nLast z = distortSetMeas a I θ nLast R
    rw [distortSetMeas_eq_sum, Finset.sum_filter]
  have hw1 : ∑ z ∈ s, distortExtMeas a I θ nLast z / PR = 1 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hPR_sum, mul_inv_cancel₀ hPR_pos.ne']
  have hjensen := mul_le_mul_of_nonneg_left (exp_sum_le_sum_exp s
    (w := fun z ↦ distortExtMeas a I θ nLast z / PR)
    (p := fun z ↦ -pointwiseDistortion a I θ nLast z)
    (fun z _ ↦ div_nonneg (distortExtMeas_nonneg a I hθ nLast z) hPR_pos.le) hw1) hPR_pos.le
  rw [show ∑ z ∈ s, (distortExtMeas a I θ nLast z / PR) * (-pointwiseDistortion a I θ nLast z) =
      -(∑ z ∈ s, distortExtMeas a I θ nLast z * pointwiseDistortion a I θ nLast z) / PR from by
      rw [div_eq_mul_inv, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ by ring,
    show PR * ∑ z ∈ s, (distortExtMeas a I θ nLast z / PR) *
        Real.exp (-pointwiseDistortion a I θ nLast z) =
      ∑ z ∈ s, distortExtMeas a I θ nLast z * Real.exp (-pointwiseDistortion a I θ nLast z) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hPR_pos.ne']]
    at hjensen
  have hpt : ∀ z : D ⧸ (coveringLcm I : Ideal D),
      distortExtMeas a I θ nLast z * Real.exp (-pointwiseDistortion a I θ nLast z) ≤
        distortExtMeas a I θ 0 z := fun z ↦ by
    by_cases hz : distortExtMeas a I θ nLast z = 0
    · rw [hz, zero_mul]; exact distortExtMeas_nonneg a I hθ 0 z
    · have hk_pos : 0 < distortExtMeas a I θ nLast z :=
        lt_of_le_of_ne (distortExtMeas_nonneg a I hθ nLast z) (Ne.symm hz)
      have hexp : Real.exp (-pointwiseDistortion a I θ nLast z) ≤
          distortExtMeas a I θ 0 z / distortExtMeas a I θ nLast z := by
        calc Real.exp (-pointwiseDistortion a I θ nLast z)
            ≤ Real.exp (-Real.log (distortExtMeas a I θ nLast z / distortExtMeas a I θ 0 z)) :=
              Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))
          _ = distortExtMeas a I θ 0 z / distortExtMeas a I θ nLast z := by
              rw [Real.exp_neg, Real.exp_log (div_pos hk_pos (distortExtMeas_zero_pos a I θ z)),
                inv_div]
      exact (mul_le_mul_of_nonneg_left hexp hk_pos.le).trans_eq (mul_div_cancel₀ _ hk_pos.ne')
  have hsum_le_P0 : ∑ z ∈ s, distortExtMeas a I θ nLast z *
      Real.exp (-pointwiseDistortion a I θ nLast z) ≤ periodicDensity D R := by
    rw [periodicDensity_eq_periodicDensityMod (isPeriodicMod_uncoveredSet a I),
      ← distortSetMeas_zero a I θ R, distortSetMeas_eq_sum, ← Finset.sum_filter]
    exact Finset.sum_le_sum fun z _ ↦ hpt z
  have hΔ_s_le : ∑ z ∈ s, distortExtMeas a I θ nLast z * pointwiseDistortion a I θ nLast z ≤
      distortExp a I θ nLast (pointwiseDistortion a I θ nLast) := by
    rw [distortExp_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ ↦
      mul_nonneg (distortExtMeas_nonneg a I hθ nLast z) (le_max_left _ _)
  have havg := distortExp_pointwiseDistortion_le a I hθ nLast
  rw [show @Finset.filter Λ (fun l ↦ (I l : Ideal D) ∣ (stageModulus I nLast.1 : Ideal D))
      (Classical.decPred _) Finset.univ = Finset.univ from by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, nLast, Fin.val_last,
      stageModulus_stageCount]; exact coveringLcm_dvd I l] at havg
  let S_sum := ∑ l : Λ, distortNu I θ (I l : Ideal D) / (Ideal.absNorm (I l : Ideal D) : ℝ)
  have hS_nonneg : 0 ≤ S_sum := Finset.sum_nonneg fun l _ ↦
    div_nonneg ((one_le_distortNu I hθ _).trans' zero_le_one) (Nat.cast_nonneg _)
  have h2 := div_le_div₀ (by positivity) (hΔ_s_le.trans havg) hm_pos hPR_ge
  change (∑ z ∈ s, distortExtMeas a I θ nLast z * pointwiseDistortion a I θ nLast z) / PR ≤
    (2 * S_sum) / (1 - totalBeta a I θ) at h2
  have hexp_mono : -(2 / (1 - totalBeta a I θ)) * S_sum ≤
      -(∑ z ∈ s, distortExtMeas a I θ nLast z * pointwiseDistortion a I θ nLast z) / PR := by
    rw [neg_div]
    linarith [show -(2 / (1 - totalBeta a I θ)) * S_sum = -((2 * S_sum) / (1 - totalBeta a I θ))
      by ring]
  calc (1 - totalBeta a I θ) * Real.exp (-(2 / (1 - totalBeta a I θ)) * S_sum)
      ≤ PR * Real.exp (-(∑ z ∈ s, distortExtMeas a I θ nLast z *
          pointwiseDistortion a I θ nLast z) / PR) :=
        mul_le_mul hPR_ge (Real.exp_le_exp.mpr hexp_mono) (Real.exp_pos _).le hPR_pos.le
    _ ≤ ∑ z ∈ s, distortExtMeas a I θ nLast z * Real.exp (-pointwiseDistortion a I θ nLast z) :=
        hjensen
    _ ≤ periodicDensity D R := hsum_le_P0

/-- Half-error abstract distortion bound: if `η_* ≤ 1/2` and every modulus is proper, then
`d(R) ≥ (1 / 2) * exp(-4 * ∑ λ, ν(I_λ) / N(I_λ))`. -/
theorem periodicDensity_uncoveredSet_ge_of_totalBeta_le_half (a : Λ → D) (I : Λ → (Ideal D)⁰)
    {θ : Fin (stageCount I) → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc 0 (1 / 2))
    (hI : ∀ l : Λ, (I l : Ideal D) ≠ ⊤) (hbeta : totalBeta a I θ ≤ 1 / 2) :
    (1 / 2 : ℝ) * Real.exp (-4 *
      ∑ l : Λ, distortNu I θ (I l : Ideal D) / (Ideal.absNorm (I l : Ideal D) : ℝ)) ≤
      periodicDensity D (uncoveredSet a I) := by
  have hlt1 : totalBeta a I θ < 1 := lt_of_le_of_lt hbeta (by norm_num)
  have hm : (1 / 2 : ℝ) ≤ 1 - totalBeta a I θ := by linarith
  have hS_nonneg : 0 ≤ ∑ l : Λ,
      distortNu I θ (I l : Ideal D) / (Ideal.absNorm (I l : Ideal D) : ℝ) :=
    Finset.sum_nonneg fun l _ ↦
      div_nonneg ((one_le_distortNu I hθ _).trans' zero_le_one) (Nat.cast_nonneg _)
  have hcoef : 2 / (1 - totalBeta a I θ) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hexp_le : -4 * (∑ l : Λ,
      distortNu I θ (I l : Ideal D) / (Ideal.absNorm (I l : Ideal D) : ℝ)) ≤
      -(2 / (1 - totalBeta a I θ)) * (∑ l : Λ,
        distortNu I θ (I l : Ideal D) / (Ideal.absNorm (I l : Ideal D) : ℝ)) := by nlinarith
  calc (1 / 2 : ℝ) * Real.exp (-4 *
        ∑ l : Λ, distortNu I θ (I l : Ideal D) / (Ideal.absNorm (I l : Ideal D) : ℝ))
      ≤ (1 - totalBeta a I θ) * Real.exp (-(2 / (1 - totalBeta a I θ)) *
          ∑ l : Λ, distortNu I θ (I l : Ideal D) / (Ideal.absNorm (I l : Ideal D) : ℝ)) :=
        mul_le_mul hm (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by linarith)
    _ ≤ periodicDensity D (uncoveredSet a I) :=
        periodicDensity_uncoveredSet_ge_of_totalBeta_lt_one a I hθ hI hlt1

end AbstractDistortion

end Papers.arxiv_2610_35139
