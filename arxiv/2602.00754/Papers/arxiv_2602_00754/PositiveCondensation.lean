module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandrima Kayal, Rajat Mittal, Sai Soumya
   Nalli, Manaswi Paraashar, Karthikeya Polisetty, Jayalal Sarma, Nitin Saurabh, "Bounds for
   Hardness Condensation in the Query Model", arXiv:2602.00754,
   https://arxiv.org/abs/2602.00754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Midrijanis
public import CslibFrontier.Computability.QueryComplexity.Randomized.Nisan
public import CslibFrontier.Computability.QueryComplexity.SensitivityBounds
public import Papers.arxiv_2602_00754.Measures
public import Papers.arxiv_2602_00754.UnambiguousCert
public import Papers.arxiv_2602_00754.SpectralBounds
public import Papers.arxiv_2602_00754.QuantumQuery
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive Results for Hardness Condensation

This module formalizes Section 5 (`sec:positive-results`) of arXiv:2602.00754 ("Bounds for
Hardness Condensation in the Query Model"), establishing stronger lossless hardness condensation
for sensitivity and degree and deducing polynomial hardness condensation lower bounds for all 13
complexity measures considered in Theorem `thm:exponent-lb`.

## Main results

* `Papers.arxiv_2602_00754.midrijanis_recall`, `Papers.arxiv_2602_00754.nisan_bs_r_recall`,
  and `Papers.arxiv_2602_00754.nisan_szegedy_bs_adeg_recall`: upstream recalls of
  `lem:midrijanis`, `lem:nisan-bs-r`, and `lem:bs-adeg`.
* `Papers.arxiv_2602_00754.exists_restriction_sensitivity_eq` and
  `Papers.arxiv_2602_00754.exists_restriction_degree_eq`: Lemma `lem:s-deg-stronger` (for
  `M ∈ {s, deg}` and any `k ≤ M(f)`, there exists a restriction `ρ` with `#ρ.free = k` and
  `M(f|_ρ) = k`).
* `Papers.arxiv_2602_00754.exists_unassign_card_free_eq`: padding any restriction to achieve
  `Θ(M(f))` free variables without reducing restriction-monotone measures.
* `Papers.arxiv_2602_00754.bs_cert_exponent_lb`: Proposition `prop:bs-cert-exponent-lb`
  (`bs`, `fbs`, `C` condense with exponent `1/2`).
* `Papers.arxiv_2602_00754.query_exponent_lb`: Proposition `prop:query-exponent-lb`
  (`UC_min`, `UC_1`, `UC`, `D` condense with exponent `1/2`).
* `Papers.arxiv_2602_00754.rquery_exponent_lb`: Proposition `prop:rquery-exponent-lb`
  (`R`, `R₀` condense with exponent `1/3`).
* `Papers.arxiv_2602_00754.adeg_exponent_lb`: Proposition `prop:adeg-exponent-lb`
  (`adeg`, `λ` condense with exponent `1/2`).
* `Papers.arxiv_2602_00754.exact_qq_exponent_lb`: Proposition `prop:exact-qq-exponent-lb`
  (`Q_E` condenses with exponent `1/3`).
* `Papers.arxiv_2602_00754.qq_exponent_lb`: Proposition `prop:qq-exponent-lb`
  (`Q` condenses with exponent `1/4`).
* `Papers.arxiv_2602_00754.exponent_lb`: Theorem `thm:exponent-lb` (unified `Θ(M(f))` statement
  for all 13 complexity measures with explicit universal constants).
-/

public section

open scoped NNReal
open Finset Cslib Cslib.BitString Cslib.QueryComplexity

namespace Papers.arxiv_2602_00754

/-! ### Stronger hardness condensation for sensitivity and degree (`lem:s-deg-stronger`) -/

section StrongerCondensation

variable {n : ℕ}

/-- **Lemma `lem:midrijanis`** (Midrijanis 2004, recalled from `CslibFrontier`):
`D(f) ≤ deg(f) · bs(f)` and `D(f) ≤ 2 · deg(f)³`. -/
theorem midrijanis_recall (f : BooleanFunction n) :
    DecisionTree.complexity f ≤ degree f * blockSensitivity f ∧
      DecisionTree.complexity f ≤ 2 * degree f ^ 3 :=
  ⟨DecisionTree.complexity_le_degree_mul_blockSensitivity f,
    DecisionTree.complexity_le_two_mul_degree_pow_three f⟩

/-- **Lemma `lem:nisan-bs-r`** (Nisan 1989, recalled from `CslibFrontier`):
`bs(f) ≤ 3 · R(f)` and `bs(f) ≤ 3 · R₀(f)`. -/
theorem nisan_bs_r_recall (f : BooleanFunction n) :
    blockSensitivity f ≤ 3 * randomizedComplexity (1 / 3 : ℝ≥0) f ∧
      blockSensitivity f ≤ 3 * zeroErrorRandComplexity f :=
  ⟨blockSensitivity_le_three_mul_randomizedComplexity f,
    (blockSensitivity_le_three_mul_randomizedComplexity f).trans
      (Nat.mul_le_mul_left 3 (randomizedComplexity_le_zeroErrorRandComplexity f))⟩

/-- **Lemma `lem:bs-adeg`** (Nisan–Szegedy 1994, recalled from `CslibFrontier`):
`bs(f) ≤ 6 · adeg(f)²`. -/
theorem nisan_szegedy_bs_adeg_recall (f : BooleanFunction n) :
    blockSensitivity f ≤ 6 * approxDegree (1 / 3 : ℝ≥0) f ^ 2 :=
  blockSensitivity_le_six_mul_approxDegree_sq f

/-- Restricting a Boolean function leaves sensitivity bounded by the number of free variables. -/
theorem sensitivity_comp_fill_le_card_free (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    sensitivity (f ∘ ρ.fill) ≤ #ρ.free := by
  classical
  refine Finset.sup_le fun z _ ↦ ?_
  refine card_le_card fun i hi ↦ ?_
  exact ((isSensitiveCoord_comp_fill_iff f ρ z i).mp (mem_sensitiveCoords.mp hi)).1

/-- **Lemma `lem:s-deg-stronger` (sensitivity part)**: for every Boolean function `f` and every
`k ≤ s(f)`, there exists a partial assignment `ρ` with `#ρ.free = k` and `s(f|_ρ) = k`. -/
theorem exists_restriction_sensitivity_eq (f : BooleanFunction n) {k : ℕ}
    (hk : k ≤ sensitivity f) :
    ∃ ρ : BitString.PartialAssignment (Fin n),
      #ρ.free = k ∧ sensitivity (f ∘ ρ.fill) = k := by
  classical
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup univ univ_nonempty (sensitivityAt f)
  have hk' : k ≤ #(sensitiveCoords f a) := by
    have hEq : sensitivity f = #(sensitiveCoords f a) := ha
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hk'
  let ρ : BitString.PartialAssignment (Fin n) := PartialAssignment.outside S a
  have hfree : #ρ.free = k := by simp [ρ, hScard]
  have hfill_a : ρ.fill a = a := by
    funext i
    by_cases hi : i ∈ S <;> simp [ρ, PartialAssignment.outside, PartialAssignment.fill, hi]
  have hle : sensitivity (f ∘ ρ.fill) ≤ k :=
    (sensitivity_comp_fill_le_card_free f ρ).trans hfree.le
  have hge : k ≤ sensitivity (f ∘ ρ.fill) := by
    have hsub : S ⊆ sensitiveCoords (f ∘ ρ.fill) a := fun i hi ↦ by
      rw [mem_sensitiveCoords, isSensitiveCoord_comp_fill_iff, hfill_a]
      exact ⟨by simp [ρ, hi], mem_sensitiveCoords.mp (hSsub hi)⟩
    calc k = #S := hScard.symm
      _ ≤ sensitivityAt (f ∘ ρ.fill) a := card_le_card hsub
      _ ≤ sensitivity (f ∘ ρ.fill) := sensitivityAt_le_sensitivity (f ∘ ρ.fill) a
  exact ⟨ρ, hfree, le_antisymm hle hge⟩

/-- Restricting a Boolean function leaves its real degree bounded by the number of free
variables. -/
theorem degree_comp_fill_le_card_free (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    degree (f ∘ ρ.fill) ≤ #ρ.free := by
  classical
  rw [degree_le_iff_mem_lowDegree]
  have hdep : ∀ x y : BitString n, (∀ v ∈ ρ.free, x v = y v) →
      bitVal ℝ (f (ρ.fill x)) = bitVal ℝ (f (ρ.fill y)) := fun x y h ↦
    congrArg (bitVal ℝ) (PartialAssignment.dependsOn_comp_fill_free f ρ h)
  have heq : (fun x : BitString n ↦ bitVal ℝ (f (ρ.fill x))) =
      ∑ S ∈ ρ.free.powerset,
        subsetMobius (fun T ↦ bitVal ℝ (f (ρ.fill fun v ↦ decide (v ∈ T)))) S •
          monomial ℝ S := by
    funext x
    rw [eq_sum_subsetMobius_of_local hdep x]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomial_apply]
    refine sum_congr rfl fun S _ ↦ ?_
    split_ifs <;> rfl
  change (fun x : BitString n ↦ bitVal ℝ (f (ρ.fill x))) ∈ lowDegree ℝ (Fin n) #ρ.free
  rw [heq]
  refine Submodule.sum_mem _ fun S hS ↦ Submodule.smul_mem _ _ ?_
  exact monomial_mem_lowDegree (card_le_card (mem_powerset.mp hS))

/-- **Lemma `lem:s-deg-stronger` (degree part)**: for every Boolean function `f` and every
`k ≤ deg(f)`, there exists a partial assignment `ρ` with `#ρ.free = k` and `deg(f|_ρ) = k`. -/
theorem exists_restriction_degree_eq (f : BooleanFunction n) {k : ℕ}
    (hk : k ≤ degree f) :
    ∃ ρ : BitString.PartialAssignment (Fin n),
      #ρ.free = k ∧ degree (f ∘ ρ.fill) = k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · let ρ : BitString.PartialAssignment (Fin n) := PartialAssignment.outside ∅ (fun _ ↦ false)
    have hfree : #ρ.free = 0 := by simp [ρ]
    have hdeg0 : degree (f ∘ ρ.fill) = 0 :=
      Nat.eq_zero_of_le_zero ((degree_comp_fill_le_card_free f ρ).trans hfree.le)
    exact ⟨ρ, hfree, hdeg0⟩
  let μ : Finset (Fin n) → ℝ := fun S ↦
    subsetMobius (fun T ↦ bitVal ℝ (f fun i ↦ decide (i ∈ T))) S
  -- There exists a monomial of degree `≥ k` with nonzero Möbius coefficient.
  let cand : Finset (Finset (Fin n)) := univ.filter fun S ↦ k ≤ #S ∧ μ S ≠ 0
  have hcand_ne : cand.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hzero : ∀ S : Finset (Fin n), k - 1 < #S → μ S = 0 := fun S hS ↦ by
      by_contra hne
      have hmem : S ∈ cand := mem_filter.mpr ⟨mem_univ S, by omega, hne⟩
      rw [hempty] at hmem
      exact notMem_empty S hmem
    have hlow : (fun x ↦ bitVal ℝ (f x)) ∈ lowDegree ℝ (Fin n) (k - 1) :=
      mem_lowDegree_iff_subsetMobius_eq_zero.mpr hzero
    have hle : degree f ≤ k - 1 := degree_le_iff_mem_lowDegree.mpr hlow
    omega
  obtain ⟨M, hM, hMmin⟩ := Finset.exists_min_image cand card hcand_ne
  obtain ⟨-, hMk, hMne⟩ := mem_filter.mp hM
  obtain ⟨K, hKM, hKcard⟩ := Finset.exists_subset_card_eq hMk
  -- Leave `K` free, fix `M \ K` to `true`, and fix `Mᶜ` to `false`.
  let ρ : BitString.PartialAssignment (Fin n) := fun i ↦
    if i ∈ K then none else if i ∈ M then some true else some false
  have hρ_free : ρ.free = K := by
    ext i
    by_cases hiK : i ∈ K
    · simp [ρ, hiK]
    · by_cases hiM : i ∈ M <;> simp [ρ, hiK, hiM]
  have hfree : #ρ.free = k := by rw [hρ_free, hKcard]
  have hle : degree (f ∘ ρ.fill) ≤ k := (degree_comp_fill_le_card_free f ρ).trans hfree.le
  -- Compute the subset Möbius coefficient of `f ∘ ρ.fill` at `K`: only `S = M` survives!
  have hcoeff :
      subsetMobius (fun T ↦ bitVal ℝ (f (ρ.fill fun i ↦ decide (i ∈ T)))) K = μ M := by
    have hexp : ∀ T : Finset (Fin n),
        bitVal ℝ (f (ρ.fill fun i ↦ decide (i ∈ T))) =
          ∑ S : Finset (Fin n), μ S * monomial ℝ S (ρ.fill fun i ↦ decide (i ∈ T)) := fun T ↦ by
      have h := congrFun (eq_sum_subsetMobius_smul_monomial (R := ℝ) (fun x ↦ bitVal ℝ (f x)))
        (ρ.fill fun i ↦ decide (i ∈ T))
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, μ] using h
    simp_rw [hexp]
    rw [subsetMobius_sum]
    refine Finset.sum_eq_single M ?_ (fun h ↦ absurd (mem_univ M) h) |>.trans ?_
    · intro S _ hSM
      rw [subsetMobius_const_mul]
      by_cases hSsub : S ⊆ M
      · by_cases hKS : K ⊆ S
        · -- Here `K ⊆ S ⊂ M`, so `k ≤ #S < #M`; by minimality of `#M`, `μ S = 0`!
          have hSlt : #S < #M := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSsub, hSM⟩)
          have hSk : k ≤ #S := hKcard ▸ card_le_card hKS
          have hμ0 : μ S = 0 := by
            by_contra hne
            have hmem : S ∈ cand := mem_filter.mpr ⟨mem_univ S, hSk, hne⟩
            have := hMmin S hmem
            omega
          rw [hμ0, zero_mul]
        · -- `S ⊆ M` but `¬ (K ⊆ S)`, so `S ∩ K ≠ K` and the monomial's Möbius coeff at `K` is `0`.
          have hmon : ∀ T : Finset (Fin n),
              monomial ℝ S (ρ.fill fun i ↦ decide (i ∈ T)) =
                monomial ℝ (S ∩ K) (fun i ↦ decide (i ∈ T)) := fun T ↦ by
            simp only [monomial_apply]
            have hiff : (∀ i ∈ S, ρ.fill (fun j ↦ decide (j ∈ T)) i = true) ↔
                (∀ i ∈ S ∩ K, decide (i ∈ T) = true) := by
              constructor
              · intro h i hi
                obtain ⟨hiS, hiK⟩ := mem_inter.mp hi
                have h1 := h i hiS
                simpa [ρ, PartialAssignment.fill, hiK] using h1
              · intro h i hiS
                by_cases hiK : i ∈ K
                · simpa [ρ, PartialAssignment.fill, hiK] using h i (mem_inter.mpr ⟨hiS, hiK⟩)
                · simp [ρ, PartialAssignment.fill, hiK, hSsub hiS]
            split_ifs with hL hR1 hR2
            · rfl
            · exact absurd (hiff.mp hL) hR1
            · exact absurd (hiff.mpr hR2) hL
            · rfl
          simp_rw [hmon]
          rw [subsetMobius_monomial]
          have hne : S ∩ K ≠ K := fun heq ↦ hKS (heq ▸ inter_subset_left)
          simp [hne]
      · -- Some `i₀ ∈ S \ M` is fixed to `false` by `ρ`, so the monomial vanishes identically!
        obtain ⟨i₀, hi₀S, hi₀M⟩ := Finset.not_subset.mp hSsub
        have hi₀K : i₀ ∉ K := fun h ↦ hi₀M (hKM h)
        have hzero : ∀ T : Finset (Fin n),
            monomial ℝ S (ρ.fill fun i ↦ decide (i ∈ T)) = 0 := fun T ↦ by
          have hnot : ¬ ∀ i ∈ S, ρ.fill (fun j ↦ decide (j ∈ T)) i = true := by
            intro hall
            have h1 := hall i₀ hi₀S
            simp [ρ, PartialAssignment.fill, hi₀K, hi₀M] at h1
          simp only [monomial_apply, hnot, ↓reduceIte]
        simp_rw [hzero]
        simp [subsetMobius]
    · rw [subsetMobius_const_mul]
      have hmon : ∀ T : Finset (Fin n),
          monomial ℝ M (ρ.fill fun i ↦ decide (i ∈ T)) =
            monomial ℝ K (fun i ↦ decide (i ∈ T)) := fun T ↦ by
        simp only [monomial_apply]
        have hiff : (∀ i ∈ M, ρ.fill (fun j ↦ decide (j ∈ T)) i = true) ↔
            (∀ i ∈ K, decide (i ∈ T) = true) := by
          constructor
          · intro h i hiK
            have h1 := h i (hKM hiK)
            simpa [ρ, PartialAssignment.fill, hiK] using h1
          · intro h i hiM
            by_cases hiK : i ∈ K
            · simpa [ρ, PartialAssignment.fill, hiK] using h i hiK
            · simp [ρ, PartialAssignment.fill, hiK, hiM]
        split_ifs with hL hR1 hR2
        · rfl
        · exact absurd (hiff.mp hL) hR1
        · exact absurd (hiff.mpr hR2) hL
        · rfl
      simp_rw [hmon]
      rw [subsetMobius_monomial]
      simp only [↓reduceIte, mul_one]
  have hge : k ≤ degree (f ∘ ρ.fill) := by
    by_contra hlt
    push Not at hlt
    have hmem : (fun x ↦ bitVal ℝ (f (ρ.fill x))) ∈ lowDegree ℝ (Fin n) (degree (f ∘ ρ.fill)) :=
      degree_le_iff_mem_lowDegree.mp le_rfl
    have h0 := subsetMobius_eq_zero_of_mem_lowDegree hmem (hKcard.symm ▸ hlt)
    exact hMne (hcoeff.symm.trans h0)
  exact ⟨ρ, hfree, le_antisymm hle hge⟩

end StrongerCondensation

/-! ### Minimal sensitive blocks and restriction padding helpers -/

section CondensationHelpers

variable {n : ℕ}

/-- Choosing `t ≤ bs(f)` pairwise disjoint minimal sensitive blocks at an input attaining `bs(f)`
and fixing all coordinates outside their union yields a restriction `ρ` with
`#ρ.free ≤ t * s(f)` and `t ≤ bs(f|_ρ)`. -/
theorem exists_restriction_blockSensitivity_ge (f : BooleanFunction n) {t : ℕ}
    (ht : t ≤ blockSensitivity f) :
    ∃ ρ : BitString.PartialAssignment (Fin n),
      #ρ.free ≤ t * sensitivity f ∧ t ≤ blockSensitivity (f ∘ ρ.fill) := by
  classical
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup univ univ_nonempty (blockSensitivityAt f)
  obtain ⟨F, hFmem, hFcard⟩ := Finset.exists_mem_eq_sup (sensitiveFamilies f x)
    ⟨∅, mem_sensitiveFamilies.mpr ⟨by simp, by simp⟩⟩ card
  have hF : IsSensitiveFamily f x F := mem_sensitiveFamilies.mp hFmem
  -- Shrink each block in `F` to a minimal sensitive block inside it.
  have hmin_ex : ∀ B : Block n, ∃ C : Block n,
      B ∈ F → C ⊆ B ∧ IsMinimalSensitiveBlock f x C := fun B ↦ by
    by_cases hB : B ∈ F
    · obtain ⟨C, hCB, hCm⟩ := (hF.1 B hB).exists_isMinimalSensitiveBlock_subset
      exact ⟨C, fun _ ↦ ⟨hCB, hCm⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hB⟩
  choose minB hminB using hmin_ex
  have hinj : Set.InjOn minB (F : Set (Block n)) := fun B₁ hB₁ B₂ hB₂ heq ↦ by
    by_contra hne
    have h1 := hminB B₁ hB₁
    have h2 := hminB B₂ hB₂
    obtain ⟨i, hi⟩ := h1.2.1.nonempty
    exact disjoint_left.mp (hF.2 hB₁ hB₂ hne) (h1.1 hi) (h2.1 (heq ▸ hi))
  let Fmin : Finset (Block n) := F.image minB
  have hFmin_card : #Fmin = blockSensitivity f := by
    rw [card_image_of_injOn hinj, ← hFcard]
    exact hx.symm
  obtain ⟨G, hGFmin, hGcard⟩ := Finset.exists_subset_card_eq (hFmin_card.symm ▸ ht)
  let Y : Finset (Fin n) := G.biUnion id
  let ρ : BitString.PartialAssignment (Fin n) := PartialAssignment.outside Y x
  have hfree_eq : ρ.free = Y := PartialAssignment.free_outside Y x
  have hfill_x : ρ.fill x = x := by
    funext i
    by_cases hi : i ∈ Y <;> simp [ρ, PartialAssignment.outside, PartialAssignment.fill, hi]
  have hG_min : ∀ C ∈ G, IsMinimalSensitiveBlock f x C := fun C hC ↦ by
    obtain ⟨B, hBF, rfl⟩ := mem_image.mp (hGFmin hC)
    exact (hminB B hBF).2
  have hG_disj : (G : Set (Block n)).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp (hGFmin hC₁)
    obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp (hGFmin hC₂)
    have hBne : B₁ ≠ B₂ := fun h ↦ hne (congrArg minB h)
    exact (hF.2 hB₁ hB₂ hBne).mono (hminB B₁ hB₁).1 (hminB B₂ hB₂).1
  have hfree_le : #ρ.free ≤ t * sensitivity f := by
    rw [hfree_eq]
    calc
      #(G.biUnion id) ≤ ∑ C ∈ G, #C := card_biUnion_le
      _ ≤ ∑ _C ∈ G, sensitivity f :=
          sum_le_sum fun C hC ↦ minimalSensitiveBlock_card_le_sensitivity (hG_min C hC)
      _ = t * sensitivity f := by simp [hGcard]
  have hbs_ge : t ≤ blockSensitivity (f ∘ ρ.fill) := by
    have hG_sens : IsSensitiveFamily (f ∘ ρ.fill) x G := by
      refine ⟨fun C hC ↦ ?_, hG_disj⟩
      rw [isSensitiveBlock_comp_fill_iff, hfill_x]
      have hCsub : C ⊆ ρ.free := by
        rw [hfree_eq]
        exact fun i hi ↦ mem_biUnion.mpr ⟨C, hC, hi⟩
      rw [inter_eq_left.mpr hCsub]
      exact (hG_min C hC).1
    calc
      t = #G := hGcard.symm
      _ ≤ blockSensitivityAt (f ∘ ρ.fill) x := card_le_blockSensitivityAt hG_sens
      _ ≤ blockSensitivity (f ∘ ρ.fill) := blockSensitivityAt_le_blockSensitivity _ x
  exact ⟨ρ, hfree_le, hbs_ge⟩

/-- Padding a partial assignment: if `#ρ₀.free ≤ t ≤ n`, unassigning `t - #ρ₀.free` fixed
coordinates produces `ρ` with `#ρ.free = t` such that `ρ.fill (ρ₀.fill x) = ρ₀.fill x`, hence
`f ∘ ρ₀.fill = (f ∘ ρ.fill) ∘ ρ₀.fill` and every restriction-monotone complexity measure satisfies
`M(f ∘ ρ₀.fill) ≤ M(f ∘ ρ.fill)`. -/
theorem exists_unassign_card_free_eq (ρ₀ : BitString.PartialAssignment (Fin n))
    {t : ℕ} (hlo : #ρ₀.free ≤ t) (hhi : t ≤ n) :
    ∃ ρ : BitString.PartialAssignment (Fin n),
      #ρ.free = t ∧ ∀ x : BitString n, ρ.fill (ρ₀.fill x) = ρ₀.fill x := by
  classical
  have hcompl : #ρ₀.free + #ρ₀.support = n := by
    rw [← PartialAssignment.compl_free, card_add_card_compl, Fintype.card_fin]
  have hsub_card : t - #ρ₀.free ≤ #ρ₀.support := by omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hsub_card
  let ρ : BitString.PartialAssignment (Fin n) := ρ₀.unassign E
  have hdisj : Disjoint ρ₀.free E := by
    rw [disjoint_left]
    intro i hiF hiE
    have h1 := PartialAssignment.mem_free.mp hiF
    have h2 := PartialAssignment.mem_support.mp (hEsub hiE)
    simp [h1] at h2
  have hfree_eq : ρ.free = ρ₀.free ∪ E := by
    ext i
    by_cases hiE : i ∈ E
    · simp [ρ, hiE]
    · simp [ρ, hiE]
  have hcard : #ρ.free = t := by
    rw [hfree_eq, card_union_of_disjoint hdisj, hEcard]
    omega
  refine ⟨ρ, hcard, fun x ↦ funext fun i ↦ ?_⟩
  by_cases hiE : i ∈ E
  · rw [PartialAssignment.fill_of_eq_none (PartialAssignment.unassign_of_mem hiE)]
  · cases hρi : ρ₀ i with
    | none =>
      rw [PartialAssignment.fill_of_eq_none ((PartialAssignment.unassign_of_notMem hiE).trans hρi)]
    | some b =>
      rw [PartialAssignment.fill_of_eq_some ((PartialAssignment.unassign_of_notMem hiE).trans hρi),
        PartialAssignment.fill_of_eq_some hρi]

/-- Auxiliary real-number inequality: for `x ≥ 1`, `⌈√x⌉ ≤ 2 * √x`. -/
private theorem natCeil_sqrt_le_two_mul_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Nat.ceil (Real.sqrt x) : ℝ) ≤ 2 * Real.sqrt x := by
  have h1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hlt := Nat.ceil_lt_add_one (Real.sqrt_nonneg x)
  linarith

/-- Auxiliary real-number inequality: for `x ≥ 1`, `x / 2 ≤ ⌊x⌋`. -/
private theorem half_le_natFloor_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    x / 2 ≤ (Nat.floor x : ℝ) := by
  by_cases h2 : x < 2
  · have hfl : 1 ≤ Nat.floor x := Nat.le_floor (by simpa using hx)
    have hfl' : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hfl
    linarith
  · push Not at h2
    have hlt := Nat.lt_floor_add_one x
    linarith

/-- Auxiliary real-number inequality: `√(√x) = x ^ (1 / 4)` for `x ≥ 0`. -/
private theorem sqrt_sqrt_eq_rpow_quarter {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

end CondensationHelpers

/-! ### Propositions `prop:bs-cert-exponent-lb` through `prop:qq-exponent-lb` -/

section PositivePropositions

variable {n : ℕ}

/-- **Proposition `prop:bs-cert-exponent-lb`**: for every Boolean function `f` and each measure
`M ∈ {bs, fbs, C}`, there exists a restriction `ρ` with `#ρ.free ≤ 2 * M(f)` and
`M(f|_ρ) ≥ √(M(f))`. -/
theorem bs_cert_exponent_lb (f : BooleanFunction n) :
    (∃ ρ : BitString.PartialAssignment (Fin n),
        #ρ.free ≤ 2 * blockSensitivity f ∧
          Real.sqrt (blockSensitivity f : ℝ) ≤ (blockSensitivity (f ∘ ρ.fill) : ℝ)) ∧
    (∃ ρ : BitString.PartialAssignment (Fin n),
        (#ρ.free : ℝ) ≤ 2 * fractionalBlockSensitivity f ∧
          Real.sqrt (fractionalBlockSensitivity f) ≤ fractionalBlockSensitivity (f ∘ ρ.fill)) ∧
    (∃ ρ : BitString.PartialAssignment (Fin n),
        #ρ.free ≤ 2 * certificateComplexity f ∧
          Real.sqrt (certificateComplexity f : ℝ) ≤ (certificateComplexity (f ∘ ρ.fill) : ℝ)) := by
  -- Helper proving the two-case argument for any `m : ℝ` sandwiched between `bs` and `bs * s`.
  have hcore : ∀ (m : ℝ), (sensitivity f : ℝ) ≤ m → (blockSensitivity f : ℝ) ≤ m →
      m ≤ (blockSensitivity f : ℝ) * (sensitivity f : ℝ) →
      ∃ ρ : BitString.PartialAssignment (Fin n),
        (#ρ.free : ℝ) ≤ 2 * m ∧
          (Real.sqrt m ≤ (sensitivity (f ∘ ρ.fill) : ℝ) ∨
            Real.sqrt m ≤ (blockSensitivity (f ∘ ρ.fill) : ℝ)) := by
    intro m hs_le hbs_le hm_le
    by_cases hm0 : m ≤ 0
    · refine ⟨PartialAssignment.outside ∅ (fun _ ↦ false), ?_, Or.inl ?_⟩
      · have h0 : 0 ≤ m := le_trans (Nat.cast_nonneg _) hs_le
        simp [le_antisymm hm0 h0]
      · rw [Real.sqrt_eq_zero_of_nonpos hm0]; exact Nat.cast_nonneg _
    push Not at hm0
    have hs_pos : 1 ≤ sensitivity f := by
      by_contra h0
      have hs0 : sensitivity f = 0 := by omega
      rw [hs0, Nat.cast_zero, mul_zero] at hm_le
      linarith
    have hm1 : 1 ≤ m := le_trans (by exact_mod_cast hs_pos) hs_le
    set k : ℕ := Nat.ceil (Real.sqrt m)
    have hk_ge : Real.sqrt m ≤ (k : ℝ) := Nat.le_ceil _
    have hk_le2 : (k : ℝ) ≤ 2 * Real.sqrt m := natCeil_sqrt_le_two_mul_sqrt hm1
    have hsqrt_le : Real.sqrt m ≤ m := by
      nlinarith [Real.sq_sqrt hm0.le, Real.sqrt_nonneg m]
    by_cases hcase : Real.sqrt m ≤ (sensitivity f : ℝ)
    · have hk_s : k ≤ sensitivity f := Nat.ceil_le.mpr hcase
      obtain ⟨ρ, hfree, hsρ⟩ := exists_restriction_sensitivity_eq f hk_s
      refine ⟨ρ, ?_, Or.inl ?_⟩
      · rw [hfree]; linarith
      · rw [hsρ]; exact hk_ge
    · push Not at hcase
      have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
      have hbs_gt : Real.sqrt m < (blockSensitivity f : ℝ) := by
        nlinarith [Real.mul_self_sqrt hm0.le]
      have hk_bs : k ≤ blockSensitivity f := Nat.ceil_le.mpr hbs_gt.le
      obtain ⟨ρ, hfree, hbsρ⟩ := exists_restriction_blockSensitivity_ge f hk_bs
      refine ⟨ρ, ?_, Or.inr ?_⟩
      · calc
          (#ρ.free : ℝ) ≤ (k : ℝ) * (sensitivity f : ℝ) := by exact_mod_cast hfree
          _ ≤ (2 * Real.sqrt m) * Real.sqrt m :=
              mul_le_mul hk_le2 hcase.le (Nat.cast_nonneg _) (by positivity)
          _ = 2 * m := by rw [mul_assoc, Real.mul_self_sqrt hm0.le]
      · exact hk_ge.trans (by exact_mod_cast hbsρ)
  have hrel := s_bs_fbs_cert_relations f
  refine ⟨?_, ?_, ?_⟩
  · -- `bs`
    have hle : (blockSensitivity f : ℝ) ≤ (blockSensitivity f : ℝ) * (sensitivity f : ℝ) := by
      rcases Nat.eq_zero_or_pos (blockSensitivity f) with h0 | hpos
      · simp [h0]
      · have hs1 : 1 ≤ sensitivity f := by
          by_contra hs0
          have heq : sensitivity f = 0 := by omega
          have hC0R : (certificateComplexity f : ℝ) ≤ 0 := by
            have := hrel.2.2.2
            rw [heq, Nat.cast_zero, mul_zero] at this
            exact this
          have hC0 : certificateComplexity f = 0 := by
            exact_mod_cast le_antisymm hC0R (Nat.cast_nonneg _)
          have hCge : blockSensitivity f ≤ certificateComplexity f := by
            have h1 : (blockSensitivity f : ℝ) ≤ (certificateComplexity f : ℝ) :=
              hrel.2.1.trans hrel.2.2.1
            exact_mod_cast h1
          omega
        exact_mod_cast Nat.le_mul_of_pos_right (blockSensitivity f) hs1
    obtain ⟨ρ, hfree, hcond⟩ := hcore (blockSensitivity f : ℝ)
      hrel.1 le_rfl hle
    refine ⟨ρ, by exact_mod_cast hfree, ?_⟩
    rcases hcond with hs | hbs
    · exact hs.trans (by exact_mod_cast sensitivity_le_blockSensitivity (f ∘ ρ.fill))
    · exact hbs
  · -- `fbs`
    have hle : fractionalBlockSensitivity f ≤ (blockSensitivity f : ℝ) * (sensitivity f : ℝ) :=
      hrel.2.2.1.trans hrel.2.2.2
    obtain ⟨ρ, hfree, hcond⟩ := hcore (fractionalBlockSensitivity f)
      (hrel.1.trans hrel.2.1) hrel.2.1 hle
    refine ⟨ρ, hfree, ?_⟩
    rcases hcond with hs | hbs
    · exact hs.trans (((by exact_mod_cast sensitivity_le_blockSensitivity (f ∘ ρ.fill) :
        (sensitivity (f ∘ ρ.fill) : ℝ) ≤ blockSensitivity (f ∘ ρ.fill))).trans
        (blockSensitivity_le_fractionalBlockSensitivity (f ∘ ρ.fill)))
    · exact hbs.trans (blockSensitivity_le_fractionalBlockSensitivity (f ∘ ρ.fill))
  · -- `C`
    have hbsC : blockSensitivity f ≤ certificateComplexity f := by
      have : (blockSensitivity f : ℝ) ≤ (certificateComplexity f : ℝ) :=
        hrel.2.1.trans hrel.2.2.1
      exact_mod_cast this
    obtain ⟨ρ, hfree, hcond⟩ := hcore (certificateComplexity f : ℝ)
      (hrel.1.trans (by exact_mod_cast hbsC)) (by exact_mod_cast hbsC) hrel.2.2.2
    refine ⟨ρ, by exact_mod_cast hfree, ?_⟩
    have hbsCρ : blockSensitivity (f ∘ ρ.fill) ≤ certificateComplexity (f ∘ ρ.fill) := by
      have hr := s_bs_fbs_cert_relations (f ∘ ρ.fill)
      exact_mod_cast hr.2.1.trans hr.2.2.1
    rcases hcond with hs | hbs
    · exact hs.trans (by exact_mod_cast (sensitivity_le_blockSensitivity (f ∘ ρ.fill)).trans hbsCρ)
    · exact hbs.trans (by exact_mod_cast hbsCρ)

/-- **Proposition `prop:query-exponent-lb`**: for every Boolean function `f` and each measure
`M ∈ {UC_min, UC_1, UC, D}`, there exists a restriction `ρ` with `#ρ.free ≤ 2 * M(f)` and
`M(f|_ρ) ≥ (1 / 2) * √(M(f))`. -/
theorem query_exponent_lb (f : BooleanFunction n) :
    (∃ ρ : BitString.PartialAssignment (Fin n),
        #ρ.free ≤ 2 * unambiguousCertComplexityMin f ∧
          (1 / 2 : ℝ) * Real.sqrt (unambiguousCertComplexityMin f : ℝ) ≤
            (unambiguousCertComplexityMin (f ∘ ρ.fill) : ℝ)) ∧
    (∃ ρ : BitString.PartialAssignment (Fin n),
        #ρ.free ≤ 2 * unambiguousCertComplexityFor f true ∧
          (1 / 2 : ℝ) * Real.sqrt (unambiguousCertComplexityFor f true : ℝ) ≤
            (unambiguousCertComplexityFor (f ∘ ρ.fill) true : ℝ)) ∧
    (∃ ρ : BitString.PartialAssignment (Fin n),
        #ρ.free ≤ 2 * unambiguousCertComplexity f ∧
          (1 / 2 : ℝ) * Real.sqrt (unambiguousCertComplexity f : ℝ) ≤
            (unambiguousCertComplexity (f ∘ ρ.fill) : ℝ)) ∧
    (∃ ρ : BitString.PartialAssignment (Fin n),
        #ρ.free ≤ 2 * DecisionTree.complexity f ∧
          (1 / 2 : ℝ) * Real.sqrt (DecisionTree.complexity f : ℝ) ≤
            (DecisionTree.complexity (f ∘ ρ.fill) : ℝ)) := by
  have hcore : ∀ (M : ℕ), M ≤ DecisionTree.complexity f →
      ∃ ρ : BitString.PartialAssignment (Fin n),
        #ρ.free ≤ 2 * M ∧
          (Real.sqrt (M : ℝ) ≤ (sensitivity (f ∘ ρ.fill) : ℝ) ∨
            Real.sqrt (M : ℝ) ≤ (degree (f ∘ ρ.fill) : ℝ) ∨
            Real.sqrt (M : ℝ) ≤ (blockSensitivity (f ∘ ρ.fill) : ℝ)) := by
    intro M hMD
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · exact ⟨PartialAssignment.outside ∅ (fun _ ↦ false), by simp, Or.inl (by simp)⟩
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := by positivity
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
    set k : ℕ := Nat.ceil (Real.sqrt (M : ℝ))
    have hk_ge : Real.sqrt (M : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
    have hk_leM : k ≤ M :=
      Nat.ceil_le.mpr (by nlinarith [Real.sq_sqrt hM0, Real.sqrt_nonneg (M : ℝ)])
    have hk_le2 : (k : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := natCeil_sqrt_le_two_mul_sqrt hM1
    by_cases h1 : Real.sqrt (M : ℝ) ≤ (sensitivity f : ℝ)
    · obtain ⟨ρ, hfree, hsρ⟩ := exists_restriction_sensitivity_eq f (Nat.ceil_le.mpr h1)
      exact ⟨ρ, by omega, Or.inl (by rw [hsρ]; exact hk_ge)⟩
    · by_cases h2 : Real.sqrt (M : ℝ) ≤ (degree f : ℝ)
      · obtain ⟨ρ, hfree, hdρ⟩ := exists_restriction_degree_eq f (Nat.ceil_le.mpr h2)
        exact ⟨ρ, by omega, Or.inr (Or.inl (by rw [hdρ]; exact hk_ge))⟩
      · push Not at h1 h2
        have hmid : (M : ℝ) ≤ (degree f : ℝ) * (blockSensitivity f : ℝ) := by
          exact_mod_cast hMD.trans (DecisionTree.complexity_le_degree_mul_blockSensitivity f)
        have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hbs_gt : Real.sqrt (M : ℝ) < (blockSensitivity f : ℝ) := by
          nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ M)]
        obtain ⟨ρ, hfree, hbsρ⟩ := exists_restriction_blockSensitivity_ge f
          (Nat.ceil_le.mpr hbs_gt.le)
        refine ⟨ρ, ?_, Or.inr (Or.inr (hk_ge.trans (by exact_mod_cast hbsρ)))⟩
        have hfreeR : (#ρ.free : ℝ) ≤ 2 * (M : ℝ) := calc
          (#ρ.free : ℝ) ≤ (k : ℝ) * (sensitivity f : ℝ) := by exact_mod_cast hfree
          _ ≤ (2 * Real.sqrt (M : ℝ)) * Real.sqrt (M : ℝ) :=
              mul_le_mul hk_le2 h1.le (Nat.cast_nonneg _) (by positivity)
          _ = 2 * (M : ℝ) := by
              rw [mul_assoc, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ M)]
        exact_mod_cast hfreeR
  have huc_lower : ∀ (g : BooleanFunction n),
      (sensitivity g : ℝ) ≤ 2 * (unambiguousCertComplexityMin g : ℝ) ∧
        (degree g : ℝ) ≤ 2 * (unambiguousCertComplexityMin g : ℝ) ∧
        (blockSensitivity g : ℝ) ≤ 2 * (unambiguousCertComplexityMin g : ℝ) := fun g ↦ by
    have h1 := fractionalBlockSensitivity_le_two_mul_ucMin g
    have h2 := blockSensitivity_le_fractionalBlockSensitivity g
    have h3 : (sensitivity g : ℝ) ≤ (blockSensitivity g : ℝ) := by
      exact_mod_cast sensitivity_le_blockSensitivity g
    have h4 : (degree g : ℝ) ≤ (unambiguousCertComplexityMin g : ℝ) := by
      exact_mod_cast degree_le_unambiguousCertComplexityMin g
    exact ⟨h3.trans (h2.trans h1), by linarith, h2.trans h1⟩
  have hrel := uc_degree_decisionTree_relations f
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `UC_min`
    obtain ⟨ρ, hfree, hcond⟩ := hcore _ (hrel.1.2.1.trans (hrel.1.2.2.1.trans hrel.1.2.2.2))
    refine ⟨ρ, hfree, ?_⟩
    have hl := huc_lower (f ∘ ρ.fill)
    rcases hcond with hs | hd | hbs <;> linarith
  · -- `UC_1`
    obtain ⟨ρ, hfree, hcond⟩ := hcore _ (hrel.1.2.2.1.trans hrel.1.2.2.2)
    refine ⟨ρ, hfree, ?_⟩
    have hl := huc_lower (f ∘ ρ.fill)
    have hle : (unambiguousCertComplexityMin (f ∘ ρ.fill) : ℝ) ≤
        (unambiguousCertComplexityFor (f ∘ ρ.fill) true : ℝ) := by
      exact_mod_cast (uc_degree_decisionTree_relations (f ∘ ρ.fill)).1.2.1
    rcases hcond with hs | hd | hbs <;> linarith
  · -- `UC`
    obtain ⟨ρ, hfree, hcond⟩ := hcore _ hrel.1.2.2.2
    refine ⟨ρ, hfree, ?_⟩
    have hl := huc_lower (f ∘ ρ.fill)
    have hr := uc_degree_decisionTree_relations (f ∘ ρ.fill)
    have hle : (unambiguousCertComplexityMin (f ∘ ρ.fill) : ℝ) ≤
        (unambiguousCertComplexity (f ∘ ρ.fill) : ℝ) := by
      exact_mod_cast hr.1.2.1.trans hr.1.2.2.1
    rcases hcond with hs | hd | hbs <;> linarith
  · -- `D`
    obtain ⟨ρ, hfree, hcond⟩ := hcore _ le_rfl
    refine ⟨ρ, hfree, ?_⟩
    have hl := huc_lower (f ∘ ρ.fill)
    have hr := uc_degree_decisionTree_relations (f ∘ ρ.fill)
    have hle : (unambiguousCertComplexityMin (f ∘ ρ.fill) : ℝ) ≤
        (DecisionTree.complexity (f ∘ ρ.fill) : ℝ) := by
      exact_mod_cast hr.1.2.1.trans (hr.1.2.2.1.trans hr.1.2.2.2)
    rcases hcond with hs | hd | hbs <;> linarith

/-- **Proposition `prop:rquery-exponent-lb`**: for every Boolean function `f` and each measure
`M ∈ {R, R₀}`, there exists a restriction `ρ` with `#ρ.free ≤ 2 * M(f)` and
`M(f|_ρ) ≥ (1 / 3) * M(f) ^ (1 / 3)`. -/
theorem rquery_exponent_lb (f : BooleanFunction n) :
    (∃ ρ : BitString.PartialAssignment (Fin n),
        #ρ.free ≤ 2 * randomizedComplexity (1 / 3 : ℝ≥0) f ∧
          (1 / 3 : ℝ) * (randomizedComplexity (1 / 3 : ℝ≥0) f : ℝ) ^ ((1 : ℝ) / 3) ≤
            (randomizedComplexity (1 / 3 : ℝ≥0) (f ∘ ρ.fill) : ℝ)) ∧
    (∃ ρ : BitString.PartialAssignment (Fin n),
        #ρ.free ≤ 2 * zeroErrorRandComplexity f ∧
          (1 / 3 : ℝ) * (zeroErrorRandComplexity f : ℝ) ^ ((1 : ℝ) / 3) ≤
            (zeroErrorRandComplexity (f ∘ ρ.fill) : ℝ)) := by
  have hcore : ∀ (M : ℕ), M ≤ DecisionTree.complexity f →
      ∃ ρ : BitString.PartialAssignment (Fin n),
        #ρ.free ≤ 2 * M ∧
          (M : ℝ) ^ ((1 : ℝ) / 3) ≤ (blockSensitivity (f ∘ ρ.fill) : ℝ) := by
    intro M hMD
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · refine ⟨PartialAssignment.outside ∅ (fun _ ↦ false), by simp, ?_⟩
      simp
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
    set t : ℝ := (M : ℝ) ^ ((1 : ℝ) / 3)
    have ht1 : 1 ≤ t := Real.one_le_rpow hM1 (by norm_num)
    have ht_leM : t ≤ (M : ℝ) := by
      calc t = (M : ℝ) ^ ((1 : ℝ) / 3) := rfl
        _ ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
        _ = (M : ℝ) := Real.rpow_one _
    set k : ℕ := Nat.ceil t
    have hk_ge : t ≤ (k : ℝ) := Nat.le_ceil t
    have hk_leM : k ≤ M := Nat.ceil_le.mpr ht_leM
    have hk_le2 : (k : ℝ) ≤ 2 * t := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ t)
      linarith
    by_cases h1 : t ≤ (sensitivity f : ℝ)
    · obtain ⟨ρ, hfree, hsρ⟩ := exists_restriction_sensitivity_eq f (Nat.ceil_le.mpr h1)
      refine ⟨ρ, by omega, ?_⟩
      have hle := sensitivity_le_blockSensitivity (f ∘ ρ.fill)
      rw [hsρ] at hle
      exact hk_ge.trans (by exact_mod_cast hle)
    · push Not at h1
      have hM_le_bs3 : (M : ℝ) ≤ (blockSensitivity f : ℝ) ^ 3 := by
        exact_mod_cast hMD.trans (DecisionTree.complexity_le_blockSensitivity_pow_three f)
      have ht_le_bs : t ≤ (blockSensitivity f : ℝ) := by
        have hpow : t ^ 3 = (M : ℝ) := by
          rw [show (3 : ℕ) = (3 : ℕ) from rfl, ← Real.rpow_natCast t 3,
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ M)]
          norm_num
        have hlt3 : t ^ 3 ≤ (blockSensitivity f : ℝ) ^ 3 := hpow.symm ▸ hM_le_bs3
        by_contra hlt
        push Not at hlt
        have := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by norm_num : 3 ≠ 0)
        linarith
      obtain ⟨ρ, hfree, hbsρ⟩ := exists_restriction_blockSensitivity_ge f (Nat.ceil_le.mpr ht_le_bs)
      refine ⟨ρ, ?_, hk_ge.trans (by exact_mod_cast hbsρ)⟩
      have ht2_leM : t * t ≤ (M : ℝ) := by
        have : t * t = (M : ℝ) ^ ((2 : ℝ) / 3) := by
          dsimp only [t]
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < M)]
          norm_num
        rw [this]
        calc (M : ℝ) ^ ((2 : ℝ) / 3) ≤ (M : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
          _ = (M : ℝ) := Real.rpow_one _
      have hfreeR : (#ρ.free : ℝ) ≤ 2 * (M : ℝ) := calc
        (#ρ.free : ℝ) ≤ (k : ℝ) * (sensitivity f : ℝ) := by exact_mod_cast hfree
        _ ≤ (2 * t) * t := mul_le_mul hk_le2 h1.le (Nat.cast_nonneg _) (by positivity)
        _ = 2 * (t * t) := by ring
        _ ≤ 2 * (M : ℝ) := by linarith
      exact_mod_cast hfreeR
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ, hfree, hbs⟩ := hcore _
      ((randomizedComplexity_le_zeroErrorRandComplexity f).trans
        (zeroErrorRandComplexity_le_complexity f))
    refine ⟨ρ, hfree, ?_⟩
    have hnis : (blockSensitivity (f ∘ ρ.fill) : ℝ) ≤
        3 * (randomizedComplexity (1 / 3 : ℝ≥0) (f ∘ ρ.fill) : ℝ) := by
      exact_mod_cast blockSensitivity_le_three_mul_randomizedComplexity (f ∘ ρ.fill)
    linarith
  · obtain ⟨ρ, hfree, hbs⟩ := hcore _ (zeroErrorRandComplexity_le_complexity f)
    refine ⟨ρ, hfree, ?_⟩
    have hnis : (blockSensitivity (f ∘ ρ.fill) : ℝ) ≤
        3 * (zeroErrorRandComplexity (f ∘ ρ.fill) : ℝ) := by
      have h1 := blockSensitivity_le_three_mul_randomizedComplexity (f ∘ ρ.fill)
      have h2 := randomizedComplexity_le_zeroErrorRandComplexity (f ∘ ρ.fill)
      exact_mod_cast h1.trans (Nat.mul_le_mul_left 3 h2)
    linarith

/-- **Proposition `prop:adeg-exponent-lb`**: for every Boolean function `f`, approximate degree
`adeg` and spectral sensitivity `λ` both condense with exponent `1/2`:
* there exists `ρ` with `#ρ.free ≤ adeg(f)` and `adeg(f|_ρ) ≥ (1 / 5) * √(adeg(f))`;
* there exists `ρ` with `#ρ.free ≤ 2 * λ(f)` and `λ(f|_ρ) ≥ √(λ(f))`. -/
theorem adeg_exponent_lb (f : BooleanFunction n) :
    (∃ ρ : BitString.PartialAssignment (Fin n),
        #ρ.free ≤ approxDegree (1 / 3 : ℝ≥0) f ∧
          (1 / 5 : ℝ) * Real.sqrt (approxDegree (1 / 3 : ℝ≥0) f : ℝ) ≤
            (approxDegree (1 / 3 : ℝ≥0) (f ∘ ρ.fill) : ℝ)) ∧
    (∃ ρ : BitString.PartialAssignment (Fin n),
        (#ρ.free : ℝ) ≤ 2 * spectralSensitivity f ∧
          Real.sqrt (spectralSensitivity f) ≤ spectralSensitivity (f ∘ ρ.fill)) := by
  refine ⟨?_, ?_⟩
  · -- `adeg`
    obtain ⟨ρ, hfree, hdeg⟩ := exists_restriction_degree_eq f (approxDegree_le_degree)
    refine ⟨ρ, hfree.le, ?_⟩
    have h25 := degree_le_twenty_five_mul_approxDegree_sq (f ∘ ρ.fill)
    rw [hdeg] at h25
    have h25R : (approxDegree (1 / 3 : ℝ≥0) f : ℝ) ≤
        (5 * (approxDegree (1 / 3 : ℝ≥0) (f ∘ ρ.fill) : ℝ)) ^ 2 := by
      have : (approxDegree (1 / 3 : ℝ≥0) f : ℝ) ≤
          25 * (approxDegree (1 / 3 : ℝ≥0) (f ∘ ρ.fill) : ℝ) ^ 2 := by exact_mod_cast h25
      linarith
    have hsq := Real.sqrt_le_sqrt h25R
    rw [Real.sqrt_sq (by positivity)] at hsq
    linarith
  · -- `λ`
    by_cases hlam0 : spectralSensitivity f ≤ 0
    · have h0 : spectralSensitivity f = 0 :=
        le_antisymm hlam0 (spectralSensitivity_nonneg f)
      refine ⟨PartialAssignment.outside ∅ (fun _ ↦ false), by simp [h0], ?_⟩
      rw [h0, Real.sqrt_zero]
      exact spectralSensitivity_nonneg _
    push Not at hlam0
    have hs_ge : spectralSensitivity f ≤ (sensitivity f : ℝ) :=
      spectralSensitivity_le_sensitivity_recall f
    have hs1 : 1 ≤ sensitivity f := by
      by_contra h0
      have hs0 : sensitivity f = 0 := by omega
      rw [hs0, Nat.cast_zero] at hs_ge
      linarith
    have hlam1 : 1 ≤ spectralSensitivity f := by
      have hsq := sensitivity_le_spectralSensitivity_sq f
      have h1 : (1 : ℝ) ≤ (spectralSensitivity f) ^ 2 :=
        (by exact_mod_cast hs1 : (1 : ℝ) ≤ sensitivity f).trans hsq
      nlinarith [spectralSensitivity_nonneg f]
    set k : ℕ := Nat.ceil (spectralSensitivity f)
    have hk_s : k ≤ sensitivity f := Nat.ceil_le.mpr hs_ge
    obtain ⟨ρ, hfree, hsρ⟩ := exists_restriction_sensitivity_eq f hk_s
    refine ⟨ρ, ?_, ?_⟩
    · rw [hfree]
      have hlt := Nat.ceil_lt_add_one (spectralSensitivity_nonneg f)
      linarith
    · have hsq : spectralSensitivity f ≤ (spectralSensitivity (f ∘ ρ.fill)) ^ 2 := by
        calc
          spectralSensitivity f ≤ (k : ℝ) := Nat.le_ceil _
          _ = (sensitivity (f ∘ ρ.fill) : ℝ) := by exact_mod_cast hsρ.symm
          _ ≤ (spectralSensitivity (f ∘ ρ.fill)) ^ 2 :=
              sensitivity_le_spectralSensitivity_sq (f ∘ ρ.fill)
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (spectralSensitivity_nonneg _)] at this

/-- **Proposition `prop:exact-qq-exponent-lb`**: for every Boolean function `f`, there exists a
restriction `ρ` with `#ρ.free ≤ Q_E(f)` and `Q_E(f|_ρ) ≥ (1 / 4) * Q_E(f) ^ (1 / 3)`. -/
theorem exact_qq_exponent_lb (f : BooleanFunction n) :
    ∃ ρ : BitString.PartialAssignment (Fin n),
      #ρ.free ≤ exactQuantumComplexity f ∧
        (1 / 4 : ℝ) * (exactQuantumComplexity f : ℝ) ^ ((1 : ℝ) / 3) ≤
          (exactQuantumComplexity (f ∘ ρ.fill) : ℝ) := by
  rcases Nat.eq_zero_or_pos (exactQuantumComplexity f) with h0 | hpos
  · refine ⟨PartialAssignment.outside ∅ (fun _ ↦ false), by simp [h0], ?_⟩
    simp [h0]
  have hQ1 : (1 : ℝ) ≤ (exactQuantumComplexity f : ℝ) := by exact_mod_cast hpos
  have hmid : (exactQuantumComplexity f : ℝ) ≤ 2 * (degree f : ℝ) ^ 3 := by
    exact_mod_cast (exactQuantumComplexity_le_complexity f).trans
      (DecisionTree.complexity_le_two_mul_degree_pow_three f)
  set t : ℝ := ((exactQuantumComplexity f : ℝ) / 2) ^ ((1 : ℝ) / 3)
  have ht_nonneg : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have ht_le_deg : t ≤ (degree f : ℝ) := by
    have hpow : t ^ 3 = (exactQuantumComplexity f : ℝ) / 2 := by
      rw [← Real.rpow_natCast t 3, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ _)]
      norm_num
    have hle3 : t ^ 3 ≤ (degree f : ℝ) ^ 3 := by linarith
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by norm_num : 3 ≠ 0)
    linarith
  have ht_le_Q : t ≤ (exactQuantumComplexity f : ℝ) := by
    have h1 : t ≤ (exactQuantumComplexity f : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h2 : (exactQuantumComplexity f : ℝ) ^ ((1 : ℝ) / 3) ≤ (exactQuantumComplexity f : ℝ) := by
      calc _ ≤ (exactQuantumComplexity f : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        _ = _ := Real.rpow_one _
    exact h1.trans h2
  set k : ℕ := Nat.ceil t
  obtain ⟨ρ, hfree, hdeg⟩ := exists_restriction_degree_eq f (Nat.ceil_le.mpr ht_le_deg)
  refine ⟨ρ, hfree ▸ Nat.ceil_le.mpr ht_le_Q, ?_⟩
  have hpoly : (degree (f ∘ ρ.fill) : ℝ) ≤ 2 * (exactQuantumComplexity (f ∘ ρ.fill) : ℝ) := by
    exact_mod_cast (adeg_and_deg_le_two_mul_quantum (f ∘ ρ.fill)).2
  have hhalf_le : (1 / 2 : ℝ) * (exactQuantumComplexity f : ℝ) ^ ((1 : ℝ) / 3) ≤ t := by
    have h2 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) := by
      have hpow : ((1 / 2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / 2)]
        norm_num
      have : (1 / 2 : ℝ) ^ 3 ≤ ((1 / 2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by rw [hpow]; norm_num
      by_contra hlt
      push Not at hlt
      have hpos' : 0 ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
      have : ((1 / 2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < (1 / 2 : ℝ) ^ 3 := by
        nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ ((1 : ℝ) / 3))]
      linarith
    have hmul :
        t = (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) * (exactQuantumComplexity f : ℝ) ^ ((1 : ℝ) / 3) := by
      dsimp only [t]
      rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by positivity) (by positivity)]
      norm_num
    rw [hmul]
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by positivity) _)
  have hk_ge : t ≤ (degree (f ∘ ρ.fill) : ℝ) := by
    rw [hdeg]; exact Nat.le_ceil t
  linarith

/-- **Proposition `prop:qq-exponent-lb`**: for every Boolean function `f`, there exists a
restriction `ρ` with `#ρ.free ≤ 2 * Q(f)` and `Q(f|_ρ) ≥ (1 / 10) * Q(f) ^ (1 / 4)`. -/
theorem qq_exponent_lb (f : BooleanFunction n) :
    ∃ ρ : BitString.PartialAssignment (Fin n),
      #ρ.free ≤ 2 * boundedErrorQuantumComplexity f ∧
        (1 / 10 : ℝ) * (boundedErrorQuantumComplexity f : ℝ) ^ ((1 : ℝ) / 4) ≤
          (boundedErrorQuantumComplexity (f ∘ ρ.fill) : ℝ) := by
  rcases Nat.eq_zero_or_pos (boundedErrorQuantumComplexity f) with h0 | hpos
  · refine ⟨PartialAssignment.outside ∅ (fun _ ↦ false), by simp [h0], ?_⟩
    simp [h0]
  have hQ0 : (0 : ℝ) ≤ (boundedErrorQuantumComplexity f : ℝ) := by positivity
  have hQ1 : (1 : ℝ) ≤ (boundedErrorQuantumComplexity f : ℝ) := by exact_mod_cast hpos
  set Q : ℕ := boundedErrorQuantumComplexity f
  set k : ℕ := Nat.ceil (Real.sqrt (Q : ℝ))
  have hk_ge : Real.sqrt (Q : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_leQ : k ≤ Q := Nat.ceil_le.mpr (by
    nlinarith [Real.sq_sqrt hQ0, Real.sqrt_nonneg (Q : ℝ)])
  have hk_le2 : (k : ℝ) ≤ 2 * Real.sqrt (Q : ℝ) := natCeil_sqrt_le_two_mul_sqrt hQ1
  -- Auxiliary lower bounds on `Q(g)` in terms of `√(bs g)` and `√(deg g)`.
  have hQ_bs : ∀ g : BooleanFunction n,
      (1 / 10 : ℝ) * Real.sqrt (blockSensitivity g : ℝ) ≤
        (boundedErrorQuantumComplexity g : ℝ) := fun g ↦ by
    have h1 : (blockSensitivity g : ℝ) ≤ 6 * (approxDegree (1 / 3 : ℝ≥0) g : ℝ) ^ 2 := by
      exact_mod_cast blockSensitivity_le_six_mul_approxDegree_sq g
    have h2 : (approxDegree (1 / 3 : ℝ≥0) g : ℝ) ≤
        2 * (boundedErrorQuantumComplexity g : ℝ) := by
      exact_mod_cast (adeg_and_deg_le_two_mul_quantum g).1
    have h3 : (blockSensitivity g : ℝ) ≤ (10 * (boundedErrorQuantumComplexity g : ℝ)) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (approxDegree (1 / 3 : ℝ≥0) g),
        Nat.cast_nonneg (α := ℝ) (boundedErrorQuantumComplexity g)]
    have hsq := Real.sqrt_le_sqrt h3
    rw [Real.sqrt_sq (by positivity)] at hsq
    linarith
  have hQ_deg : ∀ g : BooleanFunction n,
      (1 / 10 : ℝ) * Real.sqrt (degree g : ℝ) ≤
        (boundedErrorQuantumComplexity g : ℝ) := fun g ↦ by
    have h1 : (degree g : ℝ) ≤ 25 * (approxDegree (1 / 3 : ℝ≥0) g : ℝ) ^ 2 := by
      exact_mod_cast degree_le_twenty_five_mul_approxDegree_sq g
    have h2 : (approxDegree (1 / 3 : ℝ≥0) g : ℝ) ≤
        2 * (boundedErrorQuantumComplexity g : ℝ) := by
      exact_mod_cast (adeg_and_deg_le_two_mul_quantum g).1
    have h3 : (degree g : ℝ) ≤ (10 * (boundedErrorQuantumComplexity g : ℝ)) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (approxDegree (1 / 3 : ℝ≥0) g),
        Nat.cast_nonneg (α := ℝ) (boundedErrorQuantumComplexity g)]
    have hsq := Real.sqrt_le_sqrt h3
    rw [Real.sqrt_sq (by positivity)] at hsq
    linarith
  by_cases h1 : Real.sqrt (Q : ℝ) ≤ (sensitivity f : ℝ)
  · obtain ⟨ρ, hfree, hsρ⟩ := exists_restriction_sensitivity_eq f (Nat.ceil_le.mpr h1)
    refine ⟨ρ, by omega, ?_⟩
    have hbs : (Q : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (blockSensitivity (f ∘ ρ.fill) : ℝ) := by
      rw [← sqrt_sqrt_eq_rpow_quarter (by positivity)]
      refine Real.sqrt_le_sqrt (hk_ge.trans ?_)
      have hle := sensitivity_le_blockSensitivity (f ∘ ρ.fill)
      rw [hsρ] at hle
      exact_mod_cast hle
    linarith [hQ_bs (f ∘ ρ.fill)]
  · by_cases h2 : Real.sqrt (Q : ℝ) ≤ (degree f : ℝ)
    · obtain ⟨ρ, hfree, hdρ⟩ := exists_restriction_degree_eq f (Nat.ceil_le.mpr h2)
      refine ⟨ρ, by omega, ?_⟩
      have hdg : (Q : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (degree (f ∘ ρ.fill) : ℝ) := by
        rw [← sqrt_sqrt_eq_rpow_quarter (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        rw [hdρ]
        exact hk_ge
      linarith [hQ_deg (f ∘ ρ.fill)]
    · push Not at h1 h2
      have hQD : Q ≤ DecisionTree.complexity f :=
        (q_r_d_relations f).2.1.trans (q_r_d_relations f).2.2
      have hmid : (Q : ℝ) ≤ (degree f : ℝ) * (blockSensitivity f : ℝ) := by
        exact_mod_cast hQD.trans (DecisionTree.complexity_le_degree_mul_blockSensitivity f)
      have hsqrt_pos : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hbs_gt : Real.sqrt (Q : ℝ) < (blockSensitivity f : ℝ) := by
        nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ Q)]
      obtain ⟨ρ, hfree, hbsρ⟩ :=
        exists_restriction_blockSensitivity_ge f (Nat.ceil_le.mpr hbs_gt.le)
      refine ⟨ρ, ?_, ?_⟩
      · have hfreeR : (#ρ.free : ℝ) ≤ 2 * (Q : ℝ) := calc
          (#ρ.free : ℝ) ≤ (k : ℝ) * (sensitivity f : ℝ) := by exact_mod_cast hfree
          _ ≤ (2 * Real.sqrt (Q : ℝ)) * Real.sqrt (Q : ℝ) :=
              mul_le_mul hk_le2 h1.le (Nat.cast_nonneg _) (by positivity)
          _ = 2 * (Q : ℝ) := by
              rw [mul_assoc, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ Q)]
        exact_mod_cast hfreeR
      · have hbs : (Q : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (blockSensitivity (f ∘ ρ.fill) : ℝ) := by
          rw [← sqrt_sqrt_eq_rpow_quarter (by positivity)]
          exact Real.sqrt_le_sqrt (hk_ge.trans (by exact_mod_cast hbsρ))
        linarith [hQ_bs (f ∘ ρ.fill)]

end PositivePropositions

/-! ### Unified positive condensation theorem (`thm:exponent-lb`) -/

section MainPositiveTheorem

variable {n : ℕ}

/-- Helper upgrading `#ρ₀.free ≤ 2 * M(f)` to `M(f) ≤ #ρ.free ≤ 2 * M(f)` for any `ℕ`-valued
restriction-monotone complexity measure bounded by `n`. -/
private theorem pad_nat_measure (M : BooleanFunction n → ℕ) (f : BooleanFunction n)
    (hcard : M f ≤ n)
    (hmono : ∀ (g : BooleanFunction n) (σ : BitString.PartialAssignment (Fin n)),
      M (g ∘ σ.fill) ≤ M g)
    {ρ₀ : BitString.PartialAssignment (Fin n)} (hfree : #ρ₀.free ≤ 2 * M f) :
    ∃ ρ : BitString.PartialAssignment (Fin n),
      M f ≤ #ρ.free ∧ #ρ.free ≤ 2 * M f ∧ M (f ∘ ρ₀.fill) ≤ M (f ∘ ρ.fill) := by
  let t : ℕ := max #ρ₀.free (M f)
  have hlo : #ρ₀.free ≤ t := le_max_left _ _
  have hhi : t ≤ n := max_le ((card_le_univ _).trans_eq (Fintype.card_fin n)) hcard
  obtain ⟨ρ, hρfree, hcomp⟩ := exists_unassign_card_free_eq ρ₀ hlo hhi
  refine ⟨ρ, hρfree ▸ le_max_right _ _, hρfree ▸ max_le hfree (by omega), ?_⟩
  have heq : f ∘ ρ₀.fill = (f ∘ ρ.fill) ∘ ρ₀.fill := funext fun x ↦ by
    simp only [Function.comp_apply, hcomp x]
  rw [heq]
  exact hmono (f ∘ ρ.fill) ρ₀

/-- Helper upgrading `(#ρ₀.free : ℝ) ≤ 2 * M(f)` to `M(f) / 2 ≤ #ρ.free ≤ 2 * M(f)` for a
nonnegative `ℝ`-valued restriction-monotone measure bounded by `n` with `M(f) = 0 ∨ 1 ≤ M(f)`. -/
private theorem pad_real_measure (M : BooleanFunction n → ℝ) (f : BooleanFunction n)
    (hcard : M f ≤ n)
    (hgap : M f = 0 ∨ 1 ≤ M f)
    (hmono : ∀ (g : BooleanFunction n) (σ : BitString.PartialAssignment (Fin n)),
      M (g ∘ σ.fill) ≤ M g)
    {ρ₀ : BitString.PartialAssignment (Fin n)} (hfree : (#ρ₀.free : ℝ) ≤ 2 * M f) :
    ∃ ρ : BitString.PartialAssignment (Fin n),
      M f / 2 ≤ (#ρ.free : ℝ) ∧ (#ρ.free : ℝ) ≤ 2 * M f ∧ M (f ∘ ρ₀.fill) ≤ M (f ∘ ρ.fill) := by
  rcases hgap with h0 | h1
  · refine ⟨ρ₀, by linarith [Nat.cast_nonneg (α := ℝ) #ρ₀.free], hfree, le_rfl⟩
  · let t : ℕ := max #ρ₀.free (Nat.floor (M f))
    have hlo : #ρ₀.free ≤ t := le_max_left _ _
    have hfl_le : Nat.floor (M f) ≤ n := Nat.floor_le_of_le hcard
    have hhi : t ≤ n := max_le ((card_le_univ _).trans_eq (Fintype.card_fin n)) hfl_le
    obtain ⟨ρ, hρfree, hcomp⟩ := exists_unassign_card_free_eq ρ₀ hlo hhi
    have ht_lo : M f / 2 ≤ (t : ℝ) :=
      (half_le_natFloor_of_one_le h1).trans (by exact_mod_cast le_max_right #ρ₀.free _)
    have ht_hi : (t : ℝ) ≤ 2 * M f := by
      have hflR : (Nat.floor (M f) : ℝ) ≤ M f := Nat.floor_le (by linarith)
      rcases le_total #ρ₀.free (Nat.floor (M f)) with hle | hle
      · rw [show t = Nat.floor (M f) from max_eq_right hle]; linarith
      · rw [show t = #ρ₀.free from max_eq_left hle]; exact hfree
    refine ⟨ρ, hρfree ▸ ht_lo, hρfree ▸ ht_hi, ?_⟩
    have heq : f ∘ ρ₀.fill = (f ∘ ρ.fill) ∘ ρ₀.fill := funext fun x ↦ by
      simp only [Function.comp_apply, hcomp x]
    rw [heq]
    exact hmono (f ∘ ρ.fill) ρ₀

/-- **Theorem `thm:exponent-lb`** (unified form with explicit `Θ(M(f))` free-variable bounds for all
13 complexity measures):
* **(i)** For `M ∈ {bs, fbs, C, UC_min, UC_1, UC, D, adeg, λ}`, there exists `ρ` with
  `#ρ.free = Θ(M(f))` and `M(f|_ρ) = Ω(√(M(f)))`.
* **(ii)** For `M ∈ {R, R₀, Q_E}`, there exists `ρ` with `#ρ.free = Θ(M(f))` and
  `M(f|_ρ) = Ω(M(f)^{1/3})`.
* **(iii)** For `M = Q`, there exists `ρ` with `#ρ.free = Θ(Q(f))` and `Q(f|_ρ) = Ω(Q(f)^{1/4})`. -/
theorem exponent_lb (f : BooleanFunction n) :
    -- (i) Exponent 1/2 measures: `bs`, `fbs`, `C`, `UC_min`, `UC_1`, `UC`, `D`, `adeg`, `λ`
    ((∃ ρ : BitString.PartialAssignment (Fin n),
        blockSensitivity f ≤ #ρ.free ∧ #ρ.free ≤ 2 * blockSensitivity f ∧
          Real.sqrt (blockSensitivity f : ℝ) ≤ (blockSensitivity (f ∘ ρ.fill) : ℝ)) ∧
     (∃ ρ : BitString.PartialAssignment (Fin n),
        fractionalBlockSensitivity f / 2 ≤ (#ρ.free : ℝ) ∧
          (#ρ.free : ℝ) ≤ 2 * fractionalBlockSensitivity f ∧
          Real.sqrt (fractionalBlockSensitivity f) ≤ fractionalBlockSensitivity (f ∘ ρ.fill)) ∧
     (∃ ρ : BitString.PartialAssignment (Fin n),
        certificateComplexity f ≤ #ρ.free ∧ #ρ.free ≤ 2 * certificateComplexity f ∧
          Real.sqrt (certificateComplexity f : ℝ) ≤ (certificateComplexity (f ∘ ρ.fill) : ℝ)) ∧
     (∃ ρ : BitString.PartialAssignment (Fin n),
        unambiguousCertComplexityMin f ≤ #ρ.free ∧ #ρ.free ≤ 2 * unambiguousCertComplexityMin f ∧
          (1 / 2 : ℝ) * Real.sqrt (unambiguousCertComplexityMin f : ℝ) ≤
            (unambiguousCertComplexityMin (f ∘ ρ.fill) : ℝ)) ∧
     (∃ ρ : BitString.PartialAssignment (Fin n),
        unambiguousCertComplexityFor f true ≤ #ρ.free ∧
          #ρ.free ≤ 2 * unambiguousCertComplexityFor f true ∧
          (1 / 2 : ℝ) * Real.sqrt (unambiguousCertComplexityFor f true : ℝ) ≤
            (unambiguousCertComplexityFor (f ∘ ρ.fill) true : ℝ)) ∧
     (∃ ρ : BitString.PartialAssignment (Fin n),
        unambiguousCertComplexity f ≤ #ρ.free ∧ #ρ.free ≤ 2 * unambiguousCertComplexity f ∧
          (1 / 2 : ℝ) * Real.sqrt (unambiguousCertComplexity f : ℝ) ≤
            (unambiguousCertComplexity (f ∘ ρ.fill) : ℝ)) ∧
     (∃ ρ : BitString.PartialAssignment (Fin n),
        DecisionTree.complexity f ≤ #ρ.free ∧ #ρ.free ≤ 2 * DecisionTree.complexity f ∧
          (1 / 2 : ℝ) * Real.sqrt (DecisionTree.complexity f : ℝ) ≤
            (DecisionTree.complexity (f ∘ ρ.fill) : ℝ)) ∧
     (∃ ρ : BitString.PartialAssignment (Fin n),
        approxDegree (1 / 3 : ℝ≥0) f ≤ #ρ.free ∧ #ρ.free ≤ 2 * approxDegree (1 / 3 : ℝ≥0) f ∧
          (1 / 5 : ℝ) * Real.sqrt (approxDegree (1 / 3 : ℝ≥0) f : ℝ) ≤
            (approxDegree (1 / 3 : ℝ≥0) (f ∘ ρ.fill) : ℝ)) ∧
     (∃ ρ : BitString.PartialAssignment (Fin n),
        spectralSensitivity f / 2 ≤ (#ρ.free : ℝ) ∧ (#ρ.free : ℝ) ≤ 2 * spectralSensitivity f ∧
          Real.sqrt (spectralSensitivity f) ≤ spectralSensitivity (f ∘ ρ.fill))) ∧
    -- (ii) Exponent 1/3 measures: `R`, `R₀`, `Q_E`
    ((∃ ρ : BitString.PartialAssignment (Fin n),
        randomizedComplexity (1 / 3 : ℝ≥0) f ≤ #ρ.free ∧
          #ρ.free ≤ 2 * randomizedComplexity (1 / 3 : ℝ≥0) f ∧
          (1 / 3 : ℝ) * (randomizedComplexity (1 / 3 : ℝ≥0) f : ℝ) ^ ((1 : ℝ) / 3) ≤
            (randomizedComplexity (1 / 3 : ℝ≥0) (f ∘ ρ.fill) : ℝ)) ∧
     (∃ ρ : BitString.PartialAssignment (Fin n),
        zeroErrorRandComplexity f ≤ #ρ.free ∧ #ρ.free ≤ 2 * zeroErrorRandComplexity f ∧
          (1 / 3 : ℝ) * (zeroErrorRandComplexity f : ℝ) ^ ((1 : ℝ) / 3) ≤
            (zeroErrorRandComplexity (f ∘ ρ.fill) : ℝ)) ∧
     (∃ ρ : BitString.PartialAssignment (Fin n),
        exactQuantumComplexity f ≤ #ρ.free ∧ #ρ.free ≤ 2 * exactQuantumComplexity f ∧
          (1 / 4 : ℝ) * (exactQuantumComplexity f : ℝ) ^ ((1 : ℝ) / 3) ≤
            (exactQuantumComplexity (f ∘ ρ.fill) : ℝ))) ∧
    -- (iii) Exponent 1/4 measure: `Q`
    (∃ ρ : BitString.PartialAssignment (Fin n),
        boundedErrorQuantumComplexity f ≤ #ρ.free ∧ #ρ.free ≤ 2 * boundedErrorQuantumComplexity f ∧
          (1 / 10 : ℝ) * (boundedErrorQuantumComplexity f : ℝ) ^ ((1 : ℝ) / 4) ≤
            (boundedErrorQuantumComplexity (f ∘ ρ.fill) : ℝ)) := by
  have h1 := bs_cert_exponent_lb f
  have h2 := query_exponent_lb f
  have h3 := rquery_exponent_lb f
  have h4 := adeg_exponent_lb f
  have h5 := exact_qq_exponent_lb f
  have h6 := qq_exponent_lb f
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- `bs`
    obtain ⟨ρ₀, hfree, hlb⟩ := h1.1
    obtain ⟨ρ, hlo, hhi, hmono⟩ := pad_nat_measure blockSensitivity f
      (blockSensitivity_le_card f) blockSensitivity_comp_fill_le hfree
    exact ⟨ρ, hlo, hhi, hlb.trans (by exact_mod_cast hmono)⟩
  · -- `fbs`
    obtain ⟨ρ₀, hfree, hlb⟩ := h1.2.1
    have hgap : fractionalBlockSensitivity f = 0 ∨ 1 ≤ fractionalBlockSensitivity f := by
      rcases Nat.eq_zero_or_pos (blockSensitivity f) with h0 | hpos
      · left
        have hC0 : certificateComplexity f = 0 :=
          Nat.eq_zero_of_le_zero
            ((certificateComplexity_le_blockSensitivity_sq f).trans (by simp [h0]))
        have hle := fractionalBlockSensitivity_le_certificateComplexity f
        rw [hC0, Nat.cast_zero] at hle
        exact le_antisymm hle (fractionalBlockSensitivity_nonneg f)
      · right
        exact (by exact_mod_cast hpos : (1 : ℝ) ≤ blockSensitivity f).trans
          (blockSensitivity_le_fractionalBlockSensitivity f)
    obtain ⟨ρ, hlo, hhi, hmono⟩ := pad_real_measure fractionalBlockSensitivity f
      (fractionalBlockSensitivity_le_card f) hgap fractionalBlockSensitivity_comp_fill_le hfree
    exact ⟨ρ, hlo, hhi, hlb.trans hmono⟩
  · -- `C`
    obtain ⟨ρ₀, hfree, hlb⟩ := h1.2.2
    obtain ⟨ρ, hlo, hhi, hmono⟩ := pad_nat_measure certificateComplexity f
      (certificateComplexity_le_card f) certificateComplexity_comp_fill_le hfree
    exact ⟨ρ, hlo, hhi, hlb.trans (by exact_mod_cast hmono)⟩
  · -- `UC_min`
    obtain ⟨ρ₀, hfree, hlb⟩ := h2.1
    obtain ⟨ρ, hlo, hhi, hmono⟩ := pad_nat_measure unambiguousCertComplexityMin f
      (unambiguousCertComplexityMin_le_card f) unambiguousCertComplexityMin_comp_fill_le hfree
    exact ⟨ρ, hlo, hhi, hlb.trans (by exact_mod_cast hmono)⟩
  · -- `UC_1`
    obtain ⟨ρ₀, hfree, hlb⟩ := h2.2.1
    obtain ⟨ρ, hlo, hhi, hmono⟩ := pad_nat_measure (fun g ↦ unambiguousCertComplexityFor g true) f
      (unambiguousCertComplexityFor_le_card f true)
      (fun g σ ↦ unambiguousCertComplexityFor_comp_fill_le g σ true) hfree
    exact ⟨ρ, hlo, hhi, hlb.trans (by exact_mod_cast hmono)⟩
  · -- `UC`
    obtain ⟨ρ₀, hfree, hlb⟩ := h2.2.2.1
    obtain ⟨ρ, hlo, hhi, hmono⟩ := pad_nat_measure unambiguousCertComplexity f
      (unambiguousCertComplexity_le_card f) unambiguousCertComplexity_comp_fill_le hfree
    exact ⟨ρ, hlo, hhi, hlb.trans (by exact_mod_cast hmono)⟩
  · -- `D`
    obtain ⟨ρ₀, hfree, hlb⟩ := h2.2.2.2
    obtain ⟨ρ, hlo, hhi, hmono⟩ := pad_nat_measure DecisionTree.complexity f
      ((DecisionTree.complexity_le_card f).trans_eq (Fintype.card_fin n))
      (fun g σ ↦ DecisionTree.complexity_comp_fill_le σ g) hfree
    exact ⟨ρ, hlo, hhi, hlb.trans (by exact_mod_cast hmono)⟩
  · -- `adeg`
    obtain ⟨ρ₀, hfree, hlb⟩ := h4.1
    obtain ⟨ρ, hlo, hhi, hmono⟩ := pad_nat_measure (approxDegree (1 / 3 : ℝ≥0)) f
      approxDegree_le_card (approxDegree_comp_fill_le (1 / 3 : ℝ≥0)) (hfree.trans (by omega))
    exact ⟨ρ, hlo, hhi, hlb.trans (by exact_mod_cast hmono)⟩
  · -- `λ`
    obtain ⟨ρ₀, hfree, hlb⟩ := h4.2
    have hcard : spectralSensitivity f ≤ n :=
      (spectralSensitivity_le_sensitivity_recall f).trans
        (by exact_mod_cast sensitivity_le_card f)
    have hgap : spectralSensitivity f = 0 ∨ 1 ≤ spectralSensitivity f := by
      rcases Nat.eq_zero_or_pos (sensitivity f) with h0 | hpos
      · left
        have hle := spectralSensitivity_le_sensitivity_recall f
        rw [h0, Nat.cast_zero] at hle
        exact le_antisymm hle (spectralSensitivity_nonneg f)
      · right
        have hsq := sensitivity_le_spectralSensitivity_sq f
        have h1 : (1 : ℝ) ≤ (spectralSensitivity f) ^ 2 :=
          (by exact_mod_cast hpos : (1 : ℝ) ≤ sensitivity f).trans hsq
        nlinarith [spectralSensitivity_nonneg f]
    obtain ⟨ρ, hlo, hhi, hmono⟩ := pad_real_measure spectralSensitivity f
      hcard hgap spectralSensitivity_comp_fill_le hfree
    exact ⟨ρ, hlo, hhi, hlb.trans hmono⟩
  · -- `R`
    obtain ⟨ρ₀, hfree, hlb⟩ := h3.1
    obtain ⟨ρ, hlo, hhi, hmono⟩ := pad_nat_measure (randomizedComplexity (1 / 3 : ℝ≥0)) f
      ((randomizedComplexity_le_zeroErrorRandComplexity f).trans
        (zeroErrorRandComplexity_le_card f))
      (randomizedComplexity_comp_fill_le (1 / 3 : ℝ≥0)) hfree
    exact ⟨ρ, hlo, hhi, hlb.trans (by exact_mod_cast hmono)⟩
  · -- `R₀`
    obtain ⟨ρ₀, hfree, hlb⟩ := h3.2
    obtain ⟨ρ, hlo, hhi, hmono⟩ := pad_nat_measure zeroErrorRandComplexity f
      (zeroErrorRandComplexity_le_card f) zeroErrorRandComplexity_comp_fill_le hfree
    exact ⟨ρ, hlo, hhi, hlb.trans (by exact_mod_cast hmono)⟩
  · -- `Q_E`
    obtain ⟨ρ₀, hfree, hlb⟩ := h5
    obtain ⟨ρ, hlo, hhi, hmono⟩ := pad_nat_measure exactQuantumComplexity f
      ((exactQuantumComplexity_le_complexity f).trans
        ((DecisionTree.complexity_le_card f).trans_eq (Fintype.card_fin n)))
      exactQuantumComplexity_comp_fill_le (hfree.trans (by omega))
    exact ⟨ρ, hlo, hhi, hlb.trans (by exact_mod_cast hmono)⟩
  · -- `Q`
    obtain ⟨ρ₀, hfree, hlb⟩ := h6
    obtain ⟨ρ, hlo, hhi, hmono⟩ := pad_nat_measure boundedErrorQuantumComplexity f
      (((q_r_d_relations f).2.1.trans (q_r_d_relations f).2.2).trans
        ((DecisionTree.complexity_le_card f).trans_eq (Fintype.card_fin n)))
      boundedErrorQuantumComplexity_comp_fill_le hfree
    exact ⟨ρ, hlo, hhi, hlb.trans (by exact_mod_cast hmono)⟩

end MainPositiveTheorem

/-! ### Non-vacuity witnesses on concrete non-degenerate Boolean functions -/

section NonVacuityWitnesses

/-- Concrete non-vacuity witness: `parity 4` is nonconstant with `D(parity 4) = 4`,
`deg(parity 4) = 4`, and `s(parity 4) = 4`, instantiating `exists_restriction_sensitivity_eq`,
`exists_restriction_degree_eq`, and `exponent_lb` nontrivially. -/
theorem nonvacuity_parity_four :
    (∃ ρ : BitString.PartialAssignment (Fin 4),
        #ρ.free = 2 ∧ sensitivity (parity 4 ∘ ρ.fill) = 2) ∧
    (∃ ρ : BitString.PartialAssignment (Fin 4),
        #ρ.free = 2 ∧ degree (parity 4 ∘ ρ.fill) = 2) ∧
    (∃ ρ : BitString.PartialAssignment (Fin 4),
        4 ≤ #ρ.free ∧ #ρ.free ≤ 8 ∧
          (1 / 2 : ℝ) * Real.sqrt 4 ≤ (DecisionTree.complexity (parity 4 ∘ ρ.fill) : ℝ)) := by
  have hdeg : degree (parity 4) = 4 := degree_parity (n := 4)
  have hD : DecisionTree.complexity (parity 4) = 4 := by
    refine le_antisymm ((DecisionTree.complexity_le_card _).trans_eq (Fintype.card_fin 4)) ?_
    calc 4 = degree (parity 4) := hdeg.symm
      _ ≤ DecisionTree.complexity (parity 4) := DecisionTree.degree_le_complexity (parity 4)
  have hs : sensitivity (parity 4) = 4 := by
    refine le_antisymm (sensitivity_le_card _) ?_
    have hsens : ∀ i : Fin 4, IsSensitiveCoord (parity 4) (fun _ ↦ false) i := fun i ↦ by
      change parity 4 (Function.update (fun _ ↦ false) i true) ≠ parity 4 (fun _ ↦ false)
      fin_cases i <;> decide
    calc 4 = #(univ : Finset (Fin 4)) := by simp
      _ ≤ sensitivity (parity 4) :=
          card_le_sensitivity_of_forall_isSensitiveCoord fun i _ ↦ hsens i
  refine ⟨exists_restriction_sensitivity_eq (parity 4) (by omega),
    exists_restriction_degree_eq (parity 4) (by omega), ?_⟩
  have h := (exponent_lb (parity 4)).1.2.2.2.2.2.2.1
  rwa [hD] at h

end NonVacuityWitnesses

end Papers.arxiv_2602_00754
