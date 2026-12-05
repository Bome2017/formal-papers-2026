module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Quan-Hui Yang, "On a
   problem of Erdős and Nathanson related to minimal asymptotic bases of order $h$",
   arXiv:2609.08706, https://arxiv.org/abs/2609.08706. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08706.LacunarySequence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lacunary Counting, $\Omega(w)$ Bounds, and Essentiality Helpers for Lemma 1

Supporting lemmas for the Erdős–Nathanson pruning lemma (`\label{lem1}`, Erdős–Nathanson 1988,
Theorem 1) in Shi-Qiang Chen and Quan-Hui Yang, *On a problem of Erdős and Nathanson related to
minimal asymptotic bases of order $h$* (`arXiv:2609.08706`), under standard Lean axioms:

1. **Lacunary counting bounds (`LacunaryHelpers`)**: normalizes a lacunary sequence `b` to a
   positive-initial lacunary sequence with identical `prefixCount`, yielding `B(x) → ∞`,
   `B(x / δ) ≤ B(x) + K_δ`, and `(B(x) + 1)^m / x → 0`.
2. **Disjoint-difference uniqueness and $\Omega(w)$ counting (`OmegaBounds`)**: shows at most one
   representation in a pairwise disjoint family `ℱ` of `n ≠ w` has its `C`-summand in `Ω(w)`
   (`atMostOne_omegaSet_of_ne`), and bounds `|Ω(w)| ≤ (B(w) + 1)^{h - 1}` (`omegaSet_finite`,
   `omegaSet_prefixCount_le`).
3. **Essentiality criteria (`Essentiality`)**: proves that an element `a ∈ B ∪ C'` cannot be
   removed from `B ∪ C'` without losing `w` from `h • (B ∪ C')` whenever `w ∈ W` satisfies the
   Erdős–Nathanson conditions (`not_mem_nsmul_diff_singleton_of_uniqueCSummand_c`,
   `not_mem_nsmul_diff_singleton_of_uniqueCSummand_b`,
   `not_mem_nsmul_diff_singleton_of_uniqueCSummand_b_pure`).

## Main declarations

* `Papers.arxiv_2609_08706.tendsto_prefixCount_B_atTop`,
  `Papers.arxiv_2609_08706.prefixCount_B_div_le_add_const`,
  `Papers.arxiv_2609_08706.tendsto_prefixCount_B_pow_div_zero`.
* `Papers.arxiv_2609_08706.atMostOne_omegaSet_of_ne`,
  `Papers.arxiv_2609_08706.omegaSet_finite`,
  `Papers.arxiv_2609_08706.omegaSet_prefixCount_le`.
* `Papers.arxiv_2609_08706.isBkSequence_sub_one_of_lacunary`,
  `Papers.arxiv_2609_08706.not_mem_nsmul_diff_singleton_of_uniqueCSummand_c`,
  `Papers.arxiv_2609_08706.not_mem_nsmul_diff_singleton_of_uniqueCSummand_b`,
  `Papers.arxiv_2609_08706.not_mem_nsmul_diff_singleton_of_uniqueCSummand_b_pure`.

## Source correspondence

Corresponds to the counting, $\Omega(w)$, and essentiality lemmas underlying Section 2, Lemma 1
(`\label{lem1}`, `lines 122–169`) of `Chenyang20260908.tex`
(`arXiv:2609.08706`).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2609_08706

/-! ### 1. Lacunary Counting and Growth Helpers -/

section LacunaryHelpers

private lemma two_mul_lt_of_lacunary {b : ℕ → ℕ} {h : ℕ} (hh : 2 ≤ h)
    (hlac : ∀ i : ℕ, (2 * h - 2) * b i < b (i + 1)) (i : ℕ) :
    2 * b i < b (i + 1) := by
  have hle : 2 * b i ≤ (2 * h - 2) * b i := Nat.mul_le_mul_right (b i) (by omega)
  exact lt_of_le_of_lt hle (hlac i)

private lemma exists_pos_lacunary_prefixCount_eq {b : ℕ → ℕ} {h : ℕ} (hh : 2 ≤ h)
    (hlac : ∀ i : ℕ, (2 * h - 2) * b i < b (i + 1)) :
    ∃ b₀ : ℕ → ℕ, 1 ≤ b₀ 0 ∧ (∀ i : ℕ, 2 * b₀ i < b₀ (i + 1)) ∧
      ∀ x : ℝ, prefixCount (Set.range b) x = prefixCount (Set.range b₀) x := by
  have hlac2 := two_mul_lt_of_lacunary hh hlac
  by_cases hb0 : b 0 = 0
  · refine ⟨fun i ↦ b (i + 1), ?_, fun i ↦ hlac2 (i + 1), fun x ↦ ?_⟩
    · have h01 := hlac2 0
      simp only [zero_add, hb0, mul_zero] at h01
      exact Nat.succ_le_of_lt h01
    · simp only [prefixCount_def, Dynamics.prefixCardIcc_def]
      congr 1
      ext y
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Icc]
      constructor
      · rintro ⟨⟨i, rfl⟩, h1, h2⟩
        rcases i with _ | i
        · omega
        · exact ⟨⟨i, rfl⟩, h1, h2⟩
      · rintro ⟨⟨i, rfl⟩, h1, h2⟩
        exact ⟨⟨i + 1, rfl⟩, h1, h2⟩
  · exact ⟨b, by omega, hlac2, fun _ ↦ rfl⟩

/-- Divergence `B(x) → ∞` as `x → ∞` for a lacunary range `Set.range b`. -/
theorem tendsto_prefixCount_B_atTop {b : ℕ → ℕ} {h : ℕ} (hh : 2 ≤ h)
    (hlac : ∀ i : ℕ, (2 * h - 2) * b i < b (i + 1)) :
    Filter.Tendsto (fun x : ℝ ↦ prefixCount (Set.range b) x) Filter.atTop Filter.atTop := by
  obtain ⟨b₀, hb₀0, hlac₀, hcnt⟩ := exists_pos_lacunary_prefixCount_eq hh hlac
  have hmono : StrictMono b₀ := strictMono_of_lacunary le_rfl hb₀0 hlac₀
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨(b₀ M : ℝ), fun x hx ↦ ?_⟩
  rw [hcnt x, prefixCount_def, Dynamics.prefixCardIcc_def]
  let F : Finset ℕ := (Finset.range M).image b₀
  have hsub : (F : Set ℕ) ⊆ Set.range b₀ ∩ Set.Icc 1 ⌊x⌋₊ := by
    rintro y hy
    rw [Finset.mem_coe, Finset.mem_image] at hy
    obtain ⟨i, hiM, rfl⟩ := hy
    rw [Finset.mem_range] at hiM
    refine ⟨⟨i, rfl⟩, hb₀0.trans (hmono.monotone (Nat.zero_le i)), ?_⟩
    have hleM : (b₀ i : ℝ) ≤ (b₀ M : ℝ) := by exact_mod_cast (hmono.monotone (le_of_lt hiM))
    exact Nat.le_floor (hleM.trans hx)
  calc M = (Finset.range M).card := (Finset.card_range M).symm
    _ = F.card := (Finset.card_image_of_injective _ hmono.injective).symm
    _ = (F : Set ℕ).ncard := (Set.ncard_coe_finset F).symm
    _ ≤ (Set.range b₀ ∩ Set.Icc 1 ⌊x⌋₊).ncard :=
        Set.ncard_le_ncard hsub ((Set.finite_Icc 1 ⌊x⌋₊).subset Set.inter_subset_right)

private lemma two_pow_mul_le_shift {b₀ : ℕ → ℕ} (hlac₀ : ∀ i : ℕ, 2 * b₀ i < b₀ (i + 1))
    (m j : ℕ) : 2 ^ m * b₀ j ≤ b₀ (j + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc 2 ^ (m + 1) * b₀ j = 2 * (2 ^ m * b₀ j) := by rw [pow_succ', mul_assoc]
      _ ≤ 2 * b₀ (j + m) := Nat.mul_le_mul_left 2 ih
      _ ≤ b₀ (j + m + 1) := le_of_lt (hlac₀ (j + m))
      _ = b₀ (j + (m + 1)) := by ring_nf

/-- Rescaling bound `B(x / δ) ≤ B(x) + K` for a lacunary range `Set.range b` and `0 < δ`. -/
theorem prefixCount_B_div_le_add_const {b : ℕ → ℕ} {h : ℕ} (hh : 2 ≤ h)
    (hlac : ∀ i : ℕ, (2 * h - 2) * b i < b (i + 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ x : ℝ, prefixCount (Set.range b) (x / δ) ≤ prefixCount (Set.range b) x + K := by
  obtain ⟨b₀, hb₀0, hlac₀, hcnt⟩ := exists_pos_lacunary_prefixCount_eq hh hlac
  have hmono : StrictMono b₀ := strictMono_of_lacunary le_rfl hb₀0 hlac₀
  let K : ℕ := ⌈1 / δ⌉₊ + 1
  have hK_pow : 1 / δ ≤ (2 : ℝ) ^ K := by
    have h1 : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil (1 / δ)
    have h2 : (⌈1 / δ⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_succ ⌈1 / δ⌉₊
    have h3 : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
    linarith
  refine ⟨K, fun x ↦ ?_⟩
  rw [hcnt (x / δ), hcnt x, prefixCount_def, prefixCount_def,
    Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def]
  let S₁ : Finset ℕ := (Finset.range K).image b₀
  have hmap : ((Set.range b₀ ∩ Set.Icc 1 ⌊x / δ⌋₊) \ (S₁ : Set ℕ)).ncard ≤
      (Set.range b₀ ∩ Set.Icc 1 ⌊x⌋₊).ncard := by
    have hfin_tgt : (Set.range b₀ ∩ Set.Icc 1 ⌊x⌋₊).Finite :=
      (Set.finite_Icc 1 ⌊x⌋₊).subset Set.inter_subset_right
    have hinj : ∀ y₁ (hy₁ : y₁ ∈ (Set.range b₀ ∩ Set.Icc 1 ⌊x / δ⌋₊) \ (S₁ : Set ℕ)),
        ∀ y₂ (hy₂ : y₂ ∈ (Set.range b₀ ∩ Set.Icc 1 ⌊x / δ⌋₊) \ (S₁ : Set ℕ)),
        b₀ (Nat.find hy₁.1.1 - K) = b₀ (Nat.find hy₂.1.1 - K) → y₁ = y₂ := by
      rintro y₁ ⟨⟨hy₁r, _⟩, hy₁S⟩ y₂ ⟨⟨hy₂r, _⟩, hy₂S⟩ heq
      have hi₁_ge : K ≤ Nat.find hy₁r := by
        by_contra hlt
        push Not at hlt
        apply hy₁S
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨Nat.find hy₁r, Finset.mem_range.mpr hlt, Nat.find_spec hy₁r⟩
      have hi₂_ge : K ≤ Nat.find hy₂r := by
        by_contra hlt
        push Not at hlt
        apply hy₂S
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨Nat.find hy₂r, Finset.mem_range.mpr hlt, Nat.find_spec hy₂r⟩
      have hidx := hmono.injective heq
      have hi_eq : Nat.find hy₁r = Nat.find hy₂r := by omega
      rw [← Nat.find_spec hy₁r, ← Nat.find_spec hy₂r, hi_eq]
    have hrange_sub :
        (fun y : ↥((Set.range b₀ ∩ Set.Icc 1 ⌊x / δ⌋₊) \ (S₁ : Set ℕ)) ↦
          b₀ (Nat.find y.2.1.1 - K)) '' Set.univ ⊆
          Set.range b₀ ∩ Set.Icc 1 ⌊x⌋₊ := by
      rintro _ ⟨⟨y, ⟨⟨hy_r, _, hy_le⟩, hyS⟩⟩, _, rfl⟩
      set i := Nat.find hy_r
      have hbi : b₀ i = y := Nat.find_spec hy_r
      have hiK : K ≤ i := by
        by_contra hlt
        push Not at hlt
        apply hyS
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨i, Finset.mem_range.mpr hlt, hbi⟩
      refine ⟨⟨i - K, rfl⟩, hb₀0.trans (hmono.monotone (Nat.zero_le _)), Nat.le_floor ?_⟩
      have hpow_nat : 2 ^ K * b₀ (i - K) ≤ y := by
        have h1 := two_pow_mul_le_shift hlac₀ K (i - K)
        have hidx : i - K + K = i := Nat.sub_add_cancel hiK
        rwa [hidx, hbi] at h1
      have hpow_real : (2 : ℝ) ^ K * (b₀ (i - K) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hpow_nat
      have hy_real : (y : ℝ) ≤ x / δ := (Nat.cast_le.mpr hy_le).trans (Nat.floor_le (by
        by_contra hneg
        push Not at hneg
        rw [Nat.floor_of_nonpos (le_of_lt hneg)] at hy_le
        omega))
      have hmul : (1 / δ) * (b₀ (i - K) : ℝ) ≤ x / δ := by
        calc (1 / δ) * (b₀ (i - K) : ℝ)
            ≤ (2 : ℝ) ^ K * (b₀ (i - K) : ℝ) :=
              mul_le_mul_of_nonneg_right hK_pow (Nat.cast_nonneg _)
          _ ≤ (y : ℝ) := hpow_real
          _ ≤ x / δ := hy_real
      have hmul2 : (1 / δ) * (b₀ (i - K) : ℝ) * δ ≤ (x / δ) * δ :=
        mul_le_mul_of_nonneg_right hmul (le_of_lt hδ)
      have hsimp1 : (1 / δ) * (b₀ (i - K) : ℝ) * δ = (b₀ (i - K) : ℝ) := by
        field_simp [ne_of_gt hδ]
      have hsimp2 : (x / δ) * δ = x := div_mul_cancel₀ x (ne_of_gt hδ)
      linarith
    have hcard_univ : ((Set.range b₀ ∩ Set.Icc 1 ⌊x / δ⌋₊) \ (S₁ : Set ℕ)).ncard =
        ((fun y : ↥((Set.range b₀ ∩ Set.Icc 1 ⌊x / δ⌋₊) \ (S₁ : Set ℕ)) ↦
          b₀ (Nat.find y.2.1.1 - K)) '' Set.univ).ncard := by
      have hinj2 : Set.InjOn
          (fun y : ↥((Set.range b₀ ∩ Set.Icc 1 ⌊x / δ⌋₊) \ (S₁ : Set ℕ)) ↦
            b₀ (Nat.find y.2.1.1 - K)) Set.univ := fun y₁ _ y₂ _ heq ↦
        Subtype.ext (hinj y₁.1 y₁.2 y₂.1 y₂.2 heq)
      rw [hinj2.ncard_image, Set.ncard_univ, Nat.card_coe_set_eq]
    rw [hcard_univ]
    exact Set.ncard_le_ncard hrange_sub hfin_tgt
  have hS₁_le : (S₁ : Set ℕ).ncard ≤ K := by
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (le_of_eq (Finset.card_range K))
  have hunion : Set.range b₀ ∩ Set.Icc 1 ⌊x / δ⌋₊ ⊆
      (S₁ : Set ℕ) ∪ ((Set.range b₀ ∩ Set.Icc 1 ⌊x / δ⌋₊) \ (S₁ : Set ℕ)) := by
    intro y hy
    by_cases hy₁ : y ∈ S₁
    · exact Or.inl hy₁
    · exact Or.inr ⟨hy, hy₁⟩
  calc (Set.range b₀ ∩ Set.Icc 1 ⌊x / δ⌋₊).ncard
      ≤ ((S₁ : Set ℕ) ∪ ((Set.range b₀ ∩ Set.Icc 1 ⌊x / δ⌋₊) \ (S₁ : Set ℕ))).ncard :=
        Set.ncard_le_ncard hunion (S₁.finite_toSet.union
          (((Set.finite_Icc 1 ⌊x / δ⌋₊).subset Set.inter_subset_right).sdiff))
    _ ≤ (S₁ : Set ℕ).ncard + ((Set.range b₀ ∩ Set.Icc 1 ⌊x / δ⌋₊) \ (S₁ : Set ℕ)).ncard :=
        Set.ncard_union_le _ _
    _ ≤ K + (Set.range b₀ ∩ Set.Icc 1 ⌊x⌋₊).ncard := Nat.add_le_add hS₁_le hmap
    _ = (Set.range b₀ ∩ Set.Icc 1 ⌊x⌋₊).ncard + K := Nat.add_comm _ _

/-- Polynomial-of-counting decay `(prefixCount (Set.range b) x + 1)^m / x → 0` as `x → ∞`. -/
theorem tendsto_prefixCount_B_pow_div_zero {b : ℕ → ℕ} {h : ℕ} (hh : 2 ≤ h)
    (hlac : ∀ i : ℕ, (2 * h - 2) * b i < b (i + 1)) (m : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ ((prefixCount (Set.range b) x + 1 : ℝ) ^ m) / x)
      Filter.atTop (𝓝 0) := by
  obtain ⟨b₀, hb₀0, hlac₀, hcnt⟩ := exists_pos_lacunary_prefixCount_eq hh hlac
  simpa only [hcnt] using tendsto_prefixCount_pow_div_zero_of_lacunary hb₀0 hlac₀ m

end LacunaryHelpers

/-! ### 2. Disjoint-Difference Uniqueness and Counting Bound on $\Omega(w)$ -/

section OmegaBounds

/-- In any pairwise disjoint representation family `ℱ` of `n ≠ w`, at most one representation
has its `C`-summand in `omegaSet h B C w`. -/
theorem atMostOne_omegaSet_of_ne {h : ℕ} {B C : Set ℕ} {b : ℕ → ℕ} {w n : ℕ}
    (hb : StrictMono b) (hlac : ∀ i : ℕ, (2 * h - 2) * b i < b (i + 1))
    (hB : Set.range b = B) (hnw : n ≠ w)
    {ℱ : Finset (Finset ℕ × ℕ)} (hℱ : IsDisjointRepFamily h B C n ℱ)
    [DecidablePred (· ∈ omegaSet h B C w)] :
    ({p ∈ ℱ | p.2 ∈ omegaSet h B C w} : Finset (Finset ℕ × ℕ)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
  rw [Finset.mem_filter] at hp₁ hp₂
  by_contra hpne
  obtain ⟨hp₁B, hp₁card, _, hp₁sum⟩ := hℱ.1 p₁ hp₁.1
  obtain ⟨hp₂B, hp₂card, _, hp₂sum⟩ := hℱ.1 p₂ hp₂.1
  obtain ⟨_, hp₁w_le, hp₁w_mem⟩ := hp₁.2
  obtain ⟨_, hp₂w_le, hp₂w_mem⟩ := hp₂.2
  obtain ⟨a₁', ha₁'B, ha₁'sum⟩ := Set.mem_nsmul_iff_fin.mp hp₁w_mem
  obtain ⟨a₂', ha₂'B, ha₂'sum⟩ := Set.mem_nsmul_iff_fin.mp hp₂w_mem
  let e₁ := p₁.1.orderEmbOfFin hp₁card
  let e₂ := p₂.1.orderEmbOfFin hp₂card
  have he₁_sum : ∑ i, e₁ i = ∑ x ∈ p₁.1, x := by
    refine Finset.sum_bij (fun (i : Fin (h - 1)) _ ↦ e₁ i)
      (fun i _ ↦ Finset.orderEmbOfFin_mem p₁.1 hp₁card i)
      (fun i _ j _ hij ↦ e₁.injective hij)
      (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
    have hmem : x ∈ Set.range e₁ := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨i, rfl⟩ := hmem
    exact ⟨i, Finset.mem_univ i, rfl⟩
  have he₂_sum : ∑ i, e₂ i = ∑ x ∈ p₂.1, x := by
    refine Finset.sum_bij (fun (i : Fin (h - 1)) _ ↦ e₂ i)
      (fun i _ ↦ Finset.orderEmbOfFin_mem p₂.1 hp₂card i)
      (fun i _ j _ hij ↦ e₂.injective hij)
      (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
    have hmem : x ∈ Set.range e₂ := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨i, rfl⟩ := hmem
    exact ⟨i, Finset.mem_univ i, rfl⟩
  have hdisj_S : Disjoint p₁.1 p₂.1 :=
    (hℱ.2 hp₁.1 hp₂.1 hpne).mono (Finset.subset_insert _ _) (Finset.subset_insert _ _)
  have hdiff : (∑ i, (e₂ i : ℤ)) - (∑ i, (e₁ i : ℤ)) =
      (∑ i, (a₂' i : ℤ)) - (∑ i, (a₁' i : ℤ)) := by
    have hz₁ : ((∑ i, e₁ i : ℕ) : ℤ) + (p₁.2 : ℤ) = (n : ℤ) := by
      exact_mod_cast (congrArg (· + p₁.2) he₁_sum).trans hp₁sum
    have hz₂ : ((∑ i, e₂ i : ℕ) : ℤ) + (p₂.2 : ℤ) = (n : ℤ) := by
      exact_mod_cast (congrArg (· + p₂.2) he₂_sum).trans hp₂sum
    have hw₁ : ((∑ i, a₁' i : ℕ) : ℤ) + (p₁.2 : ℤ) = (w : ℤ) := by
      exact_mod_cast (ha₁'sum.symm ▸ Nat.sub_add_cancel hp₁w_le)
    have hw₂ : ((∑ i, a₂' i : ℕ) : ℤ) + (p₂.2 : ℤ) = (w : ℤ) := by
      exact_mod_cast (ha₂'sum.symm ▸ Nat.sub_add_cancel hp₂w_le)
    push_cast at hz₁ hz₂ hw₁ hw₂ ⊢
    linarith
  have hsum_eq := (unique_diff_of_lacunary hb hlac
    (fun i ↦ hB ▸ hp₁B (Finset.orderEmbOfFin_mem p₁.1 hp₁card i))
    (fun i ↦ hB ▸ hp₂B (Finset.orderEmbOfFin_mem p₂.1 hp₂card i))
    (fun i ↦ hB ▸ ha₁'B i) (fun i ↦ hB ▸ ha₂'B i)
    (fun i j hij ↦ Finset.disjoint_left.mp hdisj_S
      (Finset.orderEmbOfFin_mem p₁.1 hp₁card i)
      (by
        rw [hij]
        exact Finset.orderEmbOfFin_mem p₂.1 hp₂card j))
    hdiff).1
  have hnw_eq : n = w := by
    have h1 : (∑ i, e₁ i) + p₁.2 = n := (congrArg (· + p₁.2) he₁_sum).trans hp₁sum
    have h2 : (∑ i, a₁' i) + p₁.2 = w := ha₁'sum.symm ▸ Nat.sub_add_cancel hp₁w_le
    omega
  exact hnw hnw_eq

/-- `omegaSet h B C w` is finite and has cardinality at most `(prefixCount B w + 1) ^ (h - 1)`. -/
theorem omegaSet_finite {h : ℕ} {B C : Set ℕ} (w : ℕ) :
    (omegaSet h B C w).Finite ∧
      (omegaSet h B C w).ncard ≤ (prefixCount B (w : ℝ) + 1) ^ (h - 1) := by
  classical
  have hBw_fin : (B ∩ Set.Iic w).Finite := (Set.finite_Iic w).subset Set.inter_subset_right
  let Bw : Finset ℕ := hBw_fin.toFinset
  have hBw_card : Bw.card ≤ prefixCount B (w : ℝ) + 1 := by
    have hsub : B ∩ Set.Iic w ⊆ insert 0 (B ∩ Set.Icc 1 w) := by
      intro y hy
      rcases Nat.eq_zero_or_pos y with rfl | hypos
      · exact Set.mem_insert 0 _
      · exact Set.mem_insert_of_mem 0 ⟨hy.1, hypos, hy.2⟩
    calc Bw.card = (Bw : Set ℕ).ncard := (Set.ncard_coe_finset Bw).symm
      _ = (B ∩ Set.Iic w).ncard := by rw [hBw_fin.coe_toFinset]
      _ ≤ (insert 0 (B ∩ Set.Icc 1 w)).ncard :=
          Set.ncard_le_ncard hsub (((Set.finite_Icc 1 w).subset Set.inter_subset_right).insert 0)
      _ ≤ (B ∩ Set.Icc 1 w).ncard + 1 := Set.ncard_insert_le _ _
      _ = prefixCount B (w : ℝ) + 1 := by
          rw [prefixCount_natCast, Dynamics.prefixCardIcc_def]
  let f : (Fin (h - 1) → Bw) → ℕ := fun t ↦ w - ∑ i, (t i : ℕ)
  have hsub_range : omegaSet h B C w ⊆ Set.range f := by
    rintro c' ⟨_, hc'w, hmem⟩
    obtain ⟨a, haB, hasum⟩ := Set.mem_nsmul_iff_fin.mp hmem
    have haBw : ∀ i, a i ∈ Bw := fun i ↦ by
      rw [hBw_fin.mem_toFinset]
      refine ⟨haB i, ?_⟩
      have hle : a i ≤ ∑ j, a j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [hasum] at hle
      exact hle.trans (Nat.sub_le w c')
    refine ⟨fun i ↦ ⟨a i, haBw i⟩, ?_⟩
    dsimp [f]
    rw [hasum]
    exact Nat.sub_sub_self hc'w
  refine ⟨(Set.finite_range f).subset hsub_range, ?_⟩
  have hrange_eq : Set.range f = ((Finset.univ : Finset (Fin (h - 1) → Bw)).image f : Set ℕ) := by
    ext x
    simp
  calc (omegaSet h B C w).ncard ≤ (Set.range f).ncard :=
        Set.ncard_le_ncard hsub_range (Set.finite_range f)
    _ = ((Finset.univ : Finset (Fin (h - 1) → Bw)).image f).card := by
        rw [hrange_eq, Set.ncard_coe_finset]
    _ ≤ Fintype.card (Fin (h - 1) → Bw) := Finset.card_image_le
    _ = Bw.card ^ (h - 1) := by simp
    _ ≤ (prefixCount B (w : ℝ) + 1) ^ (h - 1) := Nat.pow_le_pow_left hBw_card (h - 1)

/-- Counting upper bound `prefixCount (omegaSet h B C w) x ≤ (prefixCount B w + 1) ^ (h - 1)`. -/
theorem omegaSet_prefixCount_le {h : ℕ} {B C : Set ℕ} (w : ℕ) (x : ℝ) :
    prefixCount (omegaSet h B C w) x ≤ (prefixCount B (w : ℝ) + 1) ^ (h - 1) := by
  obtain ⟨hfin, hcard⟩ := omegaSet_finite (h := h) (B := B) (C := C) w
  rw [prefixCount_def, Dynamics.prefixCardIcc_def]
  exact (Set.ncard_le_ncard Set.inter_subset_left hfin).trans hcard

end OmegaBounds

/-! ### 3. Essentiality Criteria via $W$ and $\Omega(w)$ -/

section Essentiality

/-- Any `Set.range b` satisfying `(2 * h - 2) * b i < b (i + 1)` for `2 ≤ h` is a
`B_{h-1}`-sequence. -/
theorem isBkSequence_sub_one_of_lacunary {b : ℕ → ℕ} {h : ℕ} (hh : 2 ≤ h)
    (hb : StrictMono b) (hlac : ∀ i : ℕ, (2 * h - 2) * b i < b (i + 1)) :
    IsBkSequence (h - 1) (Set.range b) := by
  by_cases hh2 : h = 2
  · subst hh2
    intro p F hF
    refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
    obtain ⟨_, hsum₁⟩ := hF m₁ hm₁
    obtain ⟨_, hsum₂⟩ := hF m₂ hm₂
    obtain ⟨x₁, hx₁⟩ := Multiset.card_eq_one.mp m₁.2
    obtain ⟨x₂, hx₂⟩ := Multiset.card_eq_one.mp m₂.2
    have hs1 : (m₁ : Multiset ℕ).sum = x₁ :=
      (congrArg Multiset.sum hx₁).trans (Multiset.sum_singleton x₁)
    have hs2 : (m₂ : Multiset ℕ).sum = x₂ :=
      (congrArg Multiset.sum hx₂).trans (Multiset.sum_singleton x₂)
    have hx_eq : x₁ = x₂ := by omega
    exact Subtype.ext (hx₁.trans (hx_eq ▸ hx₂.symm))
  · exact isBkSequence_of_lacunary_of_le (by omega) hb hlac

private lemma sum_erase_mem_nsmul_sub_one {h : ℕ} {B : Set ℕ} {a : Fin h → ℕ}
    (i₀ : Fin h) (haB : ∀ j ≠ i₀, a j ∈ B) :
    (∑ j ∈ Finset.univ.erase i₀, a j) ∈ (h - 1) • B := by
  have hcard : (Finset.univ.erase i₀).card = h - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  let e := (Finset.univ.erase i₀).orderEmbOfFin hcard
  refine Set.mem_nsmul_iff_fin.mpr ⟨fun k ↦ a (e k), fun k ↦ ?_, ?_⟩
  · have hmem := Finset.orderEmbOfFin_mem (Finset.univ.erase i₀) hcard k
    exact haB (e k) (Finset.ne_of_mem_erase hmem)
  · refine Finset.sum_bij (fun (k : Fin (h - 1)) _ ↦ e k)
      (fun k _ ↦ Finset.orderEmbOfFin_mem (Finset.univ.erase i₀) hcard k)
      (fun k₁ _ k₂ _ hk ↦ e.injective hk)
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    have hmem : j ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hj
    obtain ⟨k, rfl⟩ := hmem
    exact ⟨k, Finset.mem_univ k, rfl⟩

private lemma mem_nsmul_cases_of_uniqueCSummand {h : ℕ} {B C C' : Set ℕ} {w : ℕ} {a : Fin h → ℕ}
    (hdisj : Disjoint B C) (hw : w ∈ uniqueCSummandSet h (B ∪ C) C)
    (hC'C : C' ⊆ C) (ha : ∀ i, a i ∈ B ∪ C') (hasum : (∑ i, a i) = w) :
    (∀ i, a i ∈ B) ∨
      ∃ i₀ : Fin h, a i₀ ∈ omegaSet h B C w ∩ C' ∧ (∀ j ≠ i₀, a j ∈ B) ∧
        a i₀ + ∑ j ∈ Finset.univ.erase i₀, a j = w := by
  have haBC : ∀ i, a i ∈ B ∪ C := fun i ↦ by
    rcases ha i with hB | hC'
    · exact Or.inl hB
    · exact Or.inr (hC'C hC')
  by_cases hexC : ∃ i₀ : Fin h, a i₀ ∈ C
  · obtain ⟨i₀, hi₀C⟩ := hexC
    have hj_notC : ∀ j ≠ i₀, a j ∉ C := fun j hj hjC ↦
      hw.2 a haBC hasum i₀ j (Ne.symm hj) hi₀C hjC
    have hjB : ∀ j ≠ i₀, a j ∈ B := fun j hj ↦ by
      rcases haBC j with hB | hC
      · exact hB
      · exact False.elim (hj_notC j hj hC)
    have hi₀_notB : a i₀ ∉ B := Set.disjoint_right.mp hdisj hi₀C
    have hi₀C' : a i₀ ∈ C' := by
      rcases ha i₀ with hB | hC'
      · exact False.elim (hi₀_notB hB)
      · exact hC'
    have hsplit : a i₀ + ∑ j ∈ Finset.univ.erase i₀, a j = w :=
      (Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)).trans hasum
    have hi₀Ω : a i₀ ∈ omegaSet h B C w := by
      refine ⟨hi₀C, by omega, ?_⟩
      have hsub_eq : w - a i₀ = ∑ j ∈ Finset.univ.erase i₀, a j := by omega
      rw [hsub_eq]
      exact sum_erase_mem_nsmul_sub_one i₀ hjB
    exact Or.inr ⟨i₀, ⟨hi₀Ω, hi₀C'⟩, hjB, hsplit⟩
  · push Not at hexC
    exact Or.inl fun i ↦ (haBC i).resolve_right (hexC i)

/-- Case (3) essentiality: if `w ∈ W \ hB`, `C' ⊆ C`, and `Ω(w) ∩ C' ⊆ {c}`, then
`w ∉ h • ((B ∪ C') \ {c})`. -/
theorem not_mem_nsmul_diff_singleton_of_uniqueCSummand_c {h : ℕ} {B C C' : Set ℕ} {w c : ℕ}
    (hdisj : Disjoint B C)
    (hw : w ∈ uniqueCSummandSet h (B ∪ C) C \ h • B)
    (hC'C : C' ⊆ C) (hΩ : omegaSet h B C w ∩ C' ⊆ {c}) :
    w ∉ h • ((B ∪ C') \ {c}) := by
  intro hmem
  obtain ⟨a, ha, hasum⟩ := Set.mem_nsmul_iff_fin.mp hmem
  rcases mem_nsmul_cases_of_uniqueCSummand hdisj hw.1 hC'C (fun i ↦ (ha i).1) hasum with
    haB | ⟨i₀, hi₀ΩC', _, _⟩
  · exact hw.2 (hasum ▸ Set.sum_fin_mem_nsmul haB)
  · exact (ha i₀).2 (hΩ hi₀ΩC')

/-- Case (4)(a) essentiality: if `w = b₁ + ∑ bTail + c ∈ W \ hB`, `c ∈ C' ⊆ C`, and
`Ω(w) ∩ C' ⊆ {c}`, then `w ∉ h • ((B ∪ C') \ {b₁})`. -/
theorem not_mem_nsmul_diff_singleton_of_uniqueCSummand_b {h : ℕ} {B C C' : Set ℕ}
    {w b₁ c : ℕ} {bTail : Fin (h - 2) → ℕ}
    (hh : 2 ≤ h) (hdisj : Disjoint B C) (hBk : IsBkSequence (h - 1) B)
    (hw : w ∈ uniqueCSummandSet h (B ∪ C) C \ h • B)
    (hb₁B : b₁ ∈ B) (hbTailB : ∀ i, bTail i ∈ B)
    (hw_eq : w = b₁ + (∑ i, bTail i) + c)
    (hC'C : C' ⊆ C) (hΩ : omegaSet h B C w ∩ C' ⊆ {c}) :
    w ∉ h • ((B ∪ C') \ {b₁}) := by
  intro hmem
  obtain ⟨a, ha, hasum⟩ := Set.mem_nsmul_iff_fin.mp hmem
  rcases mem_nsmul_cases_of_uniqueCSummand hdisj hw.1 hC'C (fun i ↦ (ha i).1) hasum with
    haB | ⟨i₀, hi₀ΩC', hjB, hsplit⟩
  · exact hw.2 (hasum ▸ Set.sum_fin_mem_nsmul haB)
  · have hi₀_eq_c : a i₀ = c := hΩ hi₀ΩC'
    have herase_sum : ∑ j ∈ Finset.univ.erase i₀, a j = b₁ + ∑ i, bTail i := by omega
    have hcard : (Finset.univ.erase i₀).card = h - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    let m₁_ms : Multiset ℕ := b₁ ::ₘ Multiset.ofList (List.ofFn bTail)
    let m₂_ms : Multiset ℕ := Multiset.ofList ((Finset.univ.erase i₀).toList.map a)
    have hm₁_card : m₁_ms.card = h - 1 := by
      simp only [m₁_ms, Multiset.card_cons, Multiset.coe_card, List.length_ofFn]
      omega
    have hm₂_card : m₂_ms.card = h - 1 := by
      simp only [m₂_ms, Multiset.coe_card, List.length_map, Finset.length_toList, hcard]
    let m₁ : Sym ℕ (h - 1) := ⟨m₁_ms, hm₁_card⟩
    let m₂ : Sym ℕ (h - 1) := ⟨m₂_ms, hm₂_card⟩
    have hm₁_mem : ∀ x ∈ m₁, x ∈ B := by
      intro x hx
      rw [Sym.mem_mk] at hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hb₁B
      · rw [Multiset.mem_coe, List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx
        exact hbTailB i
    have hm₂_mem : ∀ x ∈ m₂, x ∈ B := by
      intro x hx
      rw [Sym.mem_mk, Multiset.mem_coe, List.mem_map] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hj' := Finset.mem_toList.mp hj
      exact hjB j (Finset.ne_of_mem_erase hj')
    have hm₁_sum : (m₁ : Multiset ℕ).sum = b₁ + ∑ i, bTail i := by
      change m₁_ms.sum = _
      simp [m₁_ms, List.sum_ofFn]
    have hm₂_sum : (m₂ : Multiset ℕ).sum = b₁ + ∑ i, bTail i := by
      change m₂_ms.sum = _
      rw [Multiset.sum_coe, Finset.sum_map_toList, herase_sum]
    have hcard_le : ({m₁, m₂} : Finset (Sym ℕ (h - 1))).card ≤ 1 := by
      refine hBk (b₁ + ∑ i, bTail i) {m₁, m₂} fun m hm ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact ⟨hm₁_mem, hm₁_sum⟩
      · exact ⟨hm₂_mem, hm₂_sum⟩
    have hm_eq : m₁ = m₂ := by
      by_contra hne
      rw [Finset.card_pair hne] at hcard_le
      omega
    have hb₁_in_m₂ : b₁ ∈ m₂_ms := by
      have h1 : b₁ ∈ m₁_ms := Multiset.mem_cons_self b₁ _
      have hmeq : m₁_ms = m₂_ms := congrArg Subtype.val hm_eq
      exact hmeq ▸ h1
    rw [Multiset.mem_coe, List.mem_map] at hb₁_in_m₂
    obtain ⟨j, _, hj_eq⟩ := hb₁_in_m₂
    exact (ha j).2 hj_eq

/-- Case (4)(b) essentiality: if `w = b₁ + ∑ bTail ∈ W`, `C' ⊆ C`, and `Disjoint (Ω(w)) C'`,
then `w ∉ h • ((B ∪ C') \ {b₁})`. -/
theorem not_mem_nsmul_diff_singleton_of_uniqueCSummand_b_pure {h : ℕ} {B C C' : Set ℕ}
    {w b₁ : ℕ} {bTail : Fin (h - 1) → ℕ}
    (hh : 2 ≤ h) (hdisj : Disjoint B C) (hBk : IsBkSequence h B)
    (hw : w ∈ uniqueCSummandSet h (B ∪ C) C)
    (hb₁B : b₁ ∈ B) (hbTailB : ∀ i, bTail i ∈ B)
    (hw_eq : w = b₁ + ∑ i, bTail i)
    (hC'C : C' ⊆ C) (hΩ : Disjoint (omegaSet h B C w) C') :
    w ∉ h • ((B ∪ C') \ {b₁}) := by
  intro hmem
  obtain ⟨a, ha, hasum⟩ := Set.mem_nsmul_iff_fin.mp hmem
  rcases mem_nsmul_cases_of_uniqueCSummand hdisj hw hC'C (fun i ↦ (ha i).1) hasum with
    haB | ⟨_, hi₀ΩC', _, _⟩
  · let m₁_ms : Multiset ℕ := b₁ ::ₘ Multiset.ofList (List.ofFn bTail)
    let m₂_ms : Multiset ℕ := Multiset.ofList (List.ofFn a)
    have hm₁_card : m₁_ms.card = h := by
      simp only [m₁_ms, Multiset.card_cons, Multiset.coe_card, List.length_ofFn]
      omega
    have hm₂_card : m₂_ms.card = h := by
      simp only [m₂_ms, Multiset.coe_card, List.length_ofFn]
    let m₁ : Sym ℕ h := ⟨m₁_ms, hm₁_card⟩
    let m₂ : Sym ℕ h := ⟨m₂_ms, hm₂_card⟩
    have hm₁_mem : ∀ x ∈ m₁, x ∈ B := by
      intro x hx
      rw [Sym.mem_mk] at hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hb₁B
      · rw [Multiset.mem_coe, List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx
        exact hbTailB i
    have hm₂_mem : ∀ x ∈ m₂, x ∈ B := by
      intro x hx
      rw [Sym.mem_mk, Multiset.mem_coe, List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact haB i
    have hm₁_sum : (m₁ : Multiset ℕ).sum = w := by
      change m₁_ms.sum = _
      simp [m₁_ms, List.sum_ofFn, hw_eq]
    have hm₂_sum : (m₂ : Multiset ℕ).sum = w := by
      change m₂_ms.sum = _
      simp [m₂_ms, List.sum_ofFn, hasum]
    have hcard_le : ({m₁, m₂} : Finset (Sym ℕ h)).card ≤ 1 := by
      refine hBk w {m₁, m₂} fun m hm ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact ⟨hm₁_mem, hm₁_sum⟩
      · exact ⟨hm₂_mem, hm₂_sum⟩
    have hm_eq : m₁ = m₂ := by
      by_contra hne
      rw [Finset.card_pair hne] at hcard_le
      omega
    have hb₁_in_m₂ : b₁ ∈ m₂_ms := by
      have h1 : b₁ ∈ m₁_ms := Multiset.mem_cons_self b₁ _
      have hmeq : m₁_ms = m₂_ms := congrArg Subtype.val hm_eq
      exact hmeq ▸ h1
    rw [Multiset.mem_coe, List.mem_ofFn] at hb₁_in_m₂
    obtain ⟨j, hj_eq⟩ := hb₁_in_m₂
    exact (ha j).2 hj_eq
  · exact Set.disjoint_left.mp hΩ hi₀ΩC'.1 hi₀ΩC'.2

end Essentiality

end Papers.arxiv_2609_08706

end
