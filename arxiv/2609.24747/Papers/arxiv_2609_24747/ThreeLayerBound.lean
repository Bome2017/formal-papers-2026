module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kada Williams, "Three-Layer Intersecting
   Temperate Families", arXiv:2609.24747, https://arxiv.org/abs/2609.24747. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24747.HypercubeSpectrum
public import Papers.arxiv_2609_24747.TemperateChains

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Layer Double Counting, Spectral Upper Bound, and Maximum Cardinality

This module formalizes the double-counting reduction on three-layer temperate families, the
indicator moment identities on the middle hypercube layer, the antisymmetric projection bound on
the degree-1 harmonic component, the quadratic spectral upper bound, and the exact maximum
cardinality and equality conditions for intersecting temperate subfamilies of
$[2k]^{(k)} \cup [2k]^{(k+1)} \cup [2k]^{(k+2)}$ when $k \ge 3$. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_24747.subCountK`,
  `Papers.arxiv_2609_24747.subCountK_le_card_sdiff_filter`,
  `Papers.arxiv_2609_24747.sum_subCountK_le_sub_one_mul`,
  `Papers.arxiv_2609_24747.card_top_sub_missing_le_sum_sq`,
  `Papers.arxiv_2609_24747.eq_zero_of_card_top_sub_missing_eq_sum_sq`: $k$-subset multiplicity
  $m_A$, double-counting inequality against missing $(k+1)$-sets, quadratic lower-bound reduction,
  and equality-forcing characterization.
* `Papers.arxiv_2609_24747.layerIndicator`,
  `Papers.arxiv_2609_24747.upOp_sq_layerIndicator`,
  `Papers.arxiv_2609_24747.four_mul_sum_subCountK_sq`,
  `Papers.arxiv_2609_24747.sum_subCountK_powersetCard`: middle-layer indicator vector $\mathbf{v}$
  and first and second moment identities for $m_A$.
* `Papers.arxiv_2609_24747.middleDensity`, `Papers.arxiv_2609_24747.balancedVec`,
  `Papers.arxiv_2609_24747.antisymProj`, `Papers.arxiv_2609_24747.cubeInner_balancedVec_self`,
  `Papers.arxiv_2609_24747.cubeInner_antisymProj_balancedVec_self`,
  `Papers.arxiv_2609_24747.sum_sq_inner_complDiff_div`,
  `Papers.arxiv_2609_24747.cubeInner_harmonicComp_one_le`,
  `Papers.arxiv_2609_24747.spectral_upper_bound`: middle-layer density $\alpha$, balanced vector
  $\mathbf{w}$, antisymmetric projection $\mathbf{w}'$, and eigenvalue bound on
  $\langle \mathbf{v}, u^2 d^2 \mathbf{v} \rangle$.
* `Papers.arxiv_2609_24747.sum_one_sub_subCountK_sq_eq`,
  `Papers.arxiv_2609_24747.sum_one_sub_subCountK_sq_div_le_quadratic`,
  `Papers.arxiv_2609_24747.exists_threeLayer_intermediate_bound_counterexample_fin_six`,
  `Papers.arxiv_2609_24747.middle_slack_add_sum_sq_sub_choose_le`,
  `Papers.arxiv_2609_24747.card_le_maxThreeLayerCard_of_three_le`,
  `Papers.arxiv_2609_24747.eq_conditions_of_card_eq_maxThreeLayerCard_of_three_le`: normalized
  quadratic expansion, counterexample on `Fin 6` for the unadjusted intermediate inequality, exact
  excess factorization, maximum three-layer cardinality bound for $k \ge 3$, and structural
  conditions at equality.

## Source correspondence

* Section 3 (`arXiv:2609.24747v1`, lines 78–86): `subCountK`, `subCountK_le_card_sdiff_filter`,
  `sum_subCountK_le_sub_one_mul`, `card_top_sub_missing_le_sum_sq`, and
  `eq_zero_of_card_top_sub_missing_eq_sum_sq`.
* Section 4 (`arXiv:2609.24747v1`, lines 130–132): `layerIndicator`, `upOp_sq_layerIndicator`,
  `four_mul_sum_subCountK_sq`, and `sum_subCountK_powersetCard`.
* Section 5 (`arXiv:2609.24747v1`, lines 150–161): `middleDensity`, `balancedVec`, `antisymProj`,
  `cubeInner_balancedVec_self`, `cubeInner_antisymProj_balancedVec_self`,
  `sum_sq_inner_complDiff_div`, `cubeInner_harmonicComp_one_le`, `spectral_upper_bound`,
  `sum_one_sub_subCountK_sq_eq`, `sum_one_sub_subCountK_sq_div_le_quadratic`,
  `middle_slack_add_sum_sq_sub_choose_le`, `card_le_maxThreeLayerCard_of_three_le`, and
  `eq_conditions_of_card_eq_maxThreeLayerCard_of_three_le`.

## Formalization Notes

* In Section 3 (`arXiv:2609.24747v1`, lines 82–86) and Section 5 (`arXiv:2609.24747v1`,
  lines 156–158), omitting the middle-layer slack term $(\frac{1}{2} - \alpha) \binom{2k}{k}$ makes
  the stated intermediate inequality
  $|[2k]^{(k+1)} \setminus \mathcal{A}| \ge |\mathcal{A} \cap [2k]^{(k+2)}| - \binom{2k-1}{k+2}$
  and the normalized quadratic bound $\le 1$ fail when $\alpha < \frac{1}{2}$ (for example, at
  $\alpha = 0$ the normalized quadratic equals $\frac{2k}{k - 2} > 1$; see
  `exists_threeLayer_intermediate_bound_counterexample_fin_six` for an explicit witness at $k = 3$
  on `Fin 6`). Retaining the slack term $(\frac{1}{2} - \alpha) \binom{2k}{k}$ yields the exact
  factorized bound `middle_slack_add_sum_sq_sub_choose_le`, which establishes the three-layer
  cardinality bound `card_le_maxThreeLayerCard_of_three_le` and forces $\alpha = \frac{1}{2}$ at
  equality for all $k \ge 3$.
-/

public section

open scoped Finset

namespace Papers.arxiv_2609_24747

/-! ### 1. Subset Multiplicity `m_A` and Double Counting -/

section DoubleCounting

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number `m_A` of `k`-element members of `𝒜` contained in `A`. -/
def subCountK (k : ℕ) (𝒜 : Finset (Finset α)) (A : Finset α) : ℕ :=
  #((𝒜 ∩ Finset.univ.powersetCard k).filter (· ⊆ A))

/-- Unfolding characterization of `subCountK`. -/
theorem subCountK_def (k : ℕ) (𝒜 : Finset (Finset α)) (A : Finset α) :
    subCountK k 𝒜 A = #((𝒜 ∩ Finset.univ.powersetCard k).filter (· ⊆ A)) := by rfl

private lemma filter_ssubset_eq_of_subset_threeLayer {k : ℕ} {𝒜 : Finset (Finset α)}
    (hSub : 𝒜 ⊆ threeLayer α k) {A : Finset α} (hAcard : #A = k + 2) :
    𝒜.filter (· ⊂ A) = (𝒜 ∩ Finset.univ.powersetCard k).filter (· ⊆ A) ∪
        (𝒜 ∩ Finset.univ.powersetCard (k + 1)).filter (· ⊆ A) := by
  ext B
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  refine ⟨fun ⟨hB𝒜, hBA⟩ ↦ ?_, ?_⟩
  · have hlt : #B < k + 2 := hAcard ▸ Finset.card_lt_card hBA
    rcases mem_threeLayer.mp (hSub hB𝒜) with hBk | hBk1 | hBk2
    · exact Or.inl ⟨⟨hB𝒜, hBk⟩, hBA.subset⟩
    · exact Or.inr ⟨⟨hB𝒜, hBk1⟩, hBA.subset⟩
    · omega
  · rintro (⟨⟨hB𝒜, hBk⟩, hBA⟩ | ⟨⟨hB𝒜, hBk1⟩, hBA⟩)
    · exact ⟨hB𝒜, ssubset_of_subset_of_ne hBA (by intro heq; rw [heq, hAcard] at hBk; omega)⟩
    · exact ⟨hB𝒜, ssubset_of_subset_of_ne hBA (by intro heq; rw [heq, hAcard] at hBk1; omega)⟩

private lemma card_inter_add_sdiff_filter_powersetCard_succ {k : ℕ} (𝒜 : Finset (Finset α))
    {A : Finset α} (hAcard : #A = k + 2) :
    #((𝒜 ∩ Finset.univ.powersetCard (k + 1)).filter (· ⊆ A)) +
        #((Finset.univ.powersetCard (k + 1) \ 𝒜).filter (· ⊆ A)) = k + 2 := by
  let P : Finset (Finset α) := Finset.univ.powersetCard (k + 1)
  have hdisj : Disjoint ((𝒜 ∩ P).filter (· ⊆ A)) ((P \ 𝒜).filter (· ⊆ A)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2
        (Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).1
  have hunion : (𝒜 ∩ P).filter (· ⊆ A) ∪ (P \ 𝒜).filter (· ⊆ A) = A.powersetCard (k + 1) := by
    ext B
    simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨?_, fun ⟨hBA, hBk⟩ ↦ ?_⟩
    · rintro (⟨⟨_, hBk⟩, hBA⟩ | ⟨⟨hBk, _⟩, hBA⟩) <;> exact ⟨hBA, hBk⟩
    · exact if hB𝒜 : B ∈ 𝒜 then Or.inl ⟨⟨hB𝒜, hBk⟩, hBA⟩ else Or.inr ⟨⟨hBk, hB𝒜⟩, hBA⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_powersetCard, hAcard,
    Nat.choose_succ_self_right]

/-- Every `(k + 2)`-set `A ∈ 𝒜` in a temperate three-layer family has at most as many `k`-subsets
in `𝒜` as `(k + 1)`-subsets outside `𝒜`. -/
theorem subCountK_le_card_sdiff_filter {k : ℕ} {𝒜 : Finset (Finset α)}
    (hSub : 𝒜 ⊆ threeLayer α k) (hTemp : IsTemperate 𝒜) {A : Finset α}
    (hA : A ∈ 𝒜 ∩ Finset.univ.powersetCard (k + 2)) :
    subCountK k 𝒜 A ≤ #((Finset.univ.powersetCard (k + 1) \ 𝒜).filter (· ⊆ A)) := by
  obtain ⟨hA𝒜, hApow⟩ := Finset.mem_inter.mp hA
  have hAcard : #A = k + 2 := (Finset.mem_powersetCard.mp hApow).2
  have hdisj : Disjoint ((𝒜 ∩ Finset.univ.powersetCard k).filter (· ⊆ A))
      ((𝒜 ∩ Finset.univ.powersetCard (k + 1)).filter (· ⊆ A)) := by
    refine Finset.disjoint_left.mpr fun B h1 h2 ↦ ?_
    have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).2).2
    have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).2).2
    omega
  have hss :
      subCountK k 𝒜 A + #((𝒜 ∩ Finset.univ.powersetCard (k + 1)).filter (· ⊆ A)) ≤ k + 2 := by
    rw [subCountK, ← Finset.card_union_of_disjoint hdisj,
      ← filter_ssubset_eq_of_subset_threeLayer hSub hAcard, ← hAcard]
    exact hTemp.card_filter_ssubset_le hA𝒜
  have htot := card_inter_add_sdiff_filter_powersetCard_succ 𝒜 hAcard
  omega

private lemma card_powersetCard_add_two_filter_superset {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card α = 2 * k) {B : Finset α} (hBcard : #B = k + 1) :
    #((Finset.univ.powersetCard (k + 2)).filter (B ⊆ ·)) = k - 1 := by
  have himg : (Finset.univ.powersetCard (k + 2)).filter (B ⊆ ·) = Bᶜ.image (insert · B) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image, Finset.mem_compl]
    constructor
    · rintro ⟨hAcard, hBA⟩
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_sdiff_of_subset hBA, hAcard, hBcard]; omega : #(A \ B) = 1)
      have ha_mem : a ∈ A \ B := ha ▸ Finset.mem_singleton_self a
      refine ⟨a, (Finset.mem_sdiff.mp ha_mem).2, ?_⟩
      ext x; simp only [Finset.mem_insert]
      refine ⟨fun hx ↦ hx.elim (fun h ↦ h ▸ (Finset.mem_sdiff.mp ha_mem).1) (fun h ↦ hBA h),
        fun hxA ↦ if hxB : x ∈ B then Or.inr hxB else
          Or.inl (Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr ⟨hxA, hxB⟩))⟩
    · rintro ⟨a, haB, rfl⟩
      exact ⟨by rw [Finset.card_insert_of_notMem haB, hBcard], Finset.subset_insert a B⟩
  have hinj : Set.InjOn (fun a : α ↦ insert a B) (Bᶜ : Finset α) := by
    intro a ha b _ hab; dsimp only at hab
    rw [Finset.mem_coe, Finset.mem_compl] at ha
    exact (Finset.mem_insert.mp (hab ▸ Finset.mem_insert_self a B)).resolve_right ha
  have h2k : Fintype.card α = (k + 1) + (k - 1) := by omega
  rw [himg, Finset.card_image_of_injOn hinj, Finset.card_compl, h2k, hBcard,
    Nat.add_sub_cancel_left]

/-- Double-counting bound summing `subCountK k 𝒜 A` over `A ∈ 𝒜 ∩ [2k]^{(k+2)}` against missing
`(k + 1)`-sets when `|α| = 2k` (`1 ≤ k`). -/
theorem sum_subCountK_le_sub_one_mul {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k)
    {𝒜 : Finset (Finset α)} (hSub : 𝒜 ⊆ threeLayer α k) (hTemp : IsTemperate 𝒜) :
    ∑ A ∈ 𝒜 ∩ Finset.univ.powersetCard (k + 2), subCountK k 𝒜 A ≤
      (k - 1) * #(Finset.univ.powersetCard (k + 1) \ 𝒜) := by
  let U : Finset (Finset α) := Finset.univ.powersetCard (k + 1) \ 𝒜
  calc
    ∑ A ∈ 𝒜 ∩ Finset.univ.powersetCard (k + 2), subCountK k 𝒜 A ≤
        ∑ A ∈ 𝒜 ∩ Finset.univ.powersetCard (k + 2), #(U.filter (· ⊆ A)) :=
      Finset.sum_le_sum fun A hA ↦ subCountK_le_card_sdiff_filter hSub hTemp hA
    _ ≤ ∑ A ∈ Finset.univ.powersetCard (k + 2), #(U.filter (· ⊆ A)) :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_right
    _ = ∑ B ∈ U, #((Finset.univ.powersetCard (k + 2)).filter (B ⊆ ·)) := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    _ = ∑ _B ∈ U, (k - 1) := Finset.sum_congr rfl fun B hB ↦
      card_powersetCard_add_two_filter_superset hk hcard
        (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hB).1).2
    _ = (k - 1) * #U := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma choose_two_cast (n : ℕ) : (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  rcases n with _ | _ | m
  · simp
  · simp
  · have hdesc := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 2
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one] at hdesc
    have hcast : (((m + 1) * (m + 2) : ℕ) : ℚ) = 2 * ((m + 2).choose 2 : ℚ) := by
      exact_mod_cast hdesc
    push_cast at hcast ⊢; linarith

private lemma sq_div_choose_le_pointwise_diff {k : ℕ} (hk : 3 ≤ k) {m : ℚ} (hm : 0 ≤ m) :
    (m / ((k + 1).choose 2 : ℚ)) ^ 2 ≤
      (1 - m / ((k + 1).choose 2 : ℚ)) ^ 2 - (1 - m / ((k - 1 : ℕ) : ℚ)) := by
  have hk1_pos : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
  have hk_add_pos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  have hC_eq : ((k + 1).choose 2 : ℚ) = ((k : ℚ) + 1) * (k : ℚ) / 2 := by
    simpa [add_sub_cancel_right] using choose_two_cast (k + 1)
  have hk1_cast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub (by omega)
  have hcoef_nonneg : 0 ≤ (1 : ℚ) / ((k - 1 : ℕ) : ℚ) - 2 / ((k + 1).choose 2 : ℚ) := by
    rw [hC_eq, hk1_cast]
    have hden_pos : (0 : ℚ) < ((k : ℚ) - 1) * (k : ℚ) * ((k : ℚ) + 1) :=
      mul_pos (mul_pos (by rwa [← hk1_cast]) hk_pos) hk_add_pos
    have hnum_nonneg : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 3) + 4 := by
      have hk3 : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      nlinarith
    have hne1 : (k : ℚ) - 1 ≠ 0 := by rw [← hk1_cast]; exact ne_of_gt hk1_pos
    have hne2 : (k : ℚ) ≠ 0 := ne_of_gt hk_pos
    have hne3 : (k : ℚ) + 1 ≠ 0 := ne_of_gt hk_add_pos
    have hid : (1 : ℚ) / ((k : ℚ) - 1) - 2 / (((k : ℚ) + 1) * (k : ℚ) / 2) =
        ((k : ℚ) * ((k : ℚ) - 3) + 4) / (((k : ℚ) - 1) * (k : ℚ) * ((k : ℚ) + 1)) := by
      field_simp; ring
    rw [hid]; exact div_nonneg hnum_nonneg hden_pos.le
  have hprod_nonneg := mul_nonneg hm hcoef_nonneg
  have hexp : (1 - m / ((k + 1).choose 2 : ℚ)) ^ 2 - (1 - m / ((k - 1 : ℕ) : ℚ)) -
      (m / ((k + 1).choose 2 : ℚ)) ^ 2 =
      m * ((1 : ℚ) / ((k - 1 : ℕ) : ℚ) - 2 / ((k + 1).choose 2 : ℚ)) := by ring
  linarith

private lemma card_top_sub_missing_le_sum_linear {k : ℕ} (hk : 3 ≤ k)
    (hcard : Fintype.card α = 2 * k) {𝒜 : Finset (Finset α)}
    (hSub : 𝒜 ⊆ threeLayer α k) (hTemp : IsTemperate 𝒜) :
    (#(𝒜 ∩ Finset.univ.powersetCard (k + 2)) : ℚ) -
        (#(Finset.univ.powersetCard (k + 1) \ 𝒜) : ℚ) ≤
      ∑ A ∈ 𝒜 ∩ Finset.univ.powersetCard (k + 2),
        (1 - (subCountK k 𝒜 A : ℚ) / ((k - 1 : ℕ) : ℚ)) := by
  let T := 𝒜 ∩ Finset.univ.powersetCard (k + 2)
  let U := Finset.univ.powersetCard (k + 1) \ 𝒜
  have hk1_pos : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hsum_le : (∑ A ∈ T, (subCountK k 𝒜 A : ℚ)) / ((k - 1 : ℕ) : ℚ) ≤ (#U : ℚ) := by
    rw [div_le_iff₀ hk1_pos, mul_comm]
    exact_mod_cast sum_subCountK_le_sub_one_mul (by omega : 1 ≤ k) hcard hSub hTemp
  have hlin_eq : ∑ A ∈ T, (1 - (subCountK k 𝒜 A : ℚ) / ((k - 1 : ℕ) : ℚ)) =
      (#T : ℚ) - (∑ A ∈ T, (subCountK k 𝒜 A : ℚ)) / ((k - 1 : ℕ) : ℚ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  linarith

/-- Quadratic upper bound on `#(𝒜 ∩ [2k]^{(k+2)}) - #([2k]^{(k+1)} \ 𝒜)` in terms of the full
`(k + 2)`-layer sum of `(1 - m_A / C(k + 1, 2))^2` for `3 ≤ k`. -/
theorem card_top_sub_missing_le_sum_sq {k : ℕ} (hk : 3 ≤ k) (hcard : Fintype.card α = 2 * k)
    {𝒜 : Finset (Finset α)} (hSub : 𝒜 ⊆ threeLayer α k) (hTemp : IsTemperate 𝒜) :
    (#(𝒜 ∩ Finset.univ.powersetCard (k + 2)) : ℚ) -
        (#(Finset.univ.powersetCard (k + 1) \ 𝒜) : ℚ) ≤
      ∑ A ∈ Finset.univ.powersetCard (k + 2),
        (1 - (subCountK k 𝒜 A : ℚ) / ((k + 1).choose 2 : ℚ)) ^ 2 := by
  let T := 𝒜 ∩ Finset.univ.powersetCard (k + 2)
  have h1 := card_top_sub_missing_le_sum_linear hk hcard hSub hTemp
  have h2 : ∑ A ∈ T, (1 - (subCountK k 𝒜 A : ℚ) / ((k - 1 : ℕ) : ℚ)) ≤
      ∑ A ∈ T, (1 - (subCountK k 𝒜 A : ℚ) / ((k + 1).choose 2 : ℚ)) ^ 2 :=
    Finset.sum_le_sum fun A _ ↦ by
      have hpt := sq_div_choose_le_pointwise_diff hk (Nat.cast_nonneg (subCountK k 𝒜 A))
      linarith [sq_nonneg ((subCountK k 𝒜 A : ℚ) / ((k + 1).choose 2 : ℚ))]
  exact (h1.trans h2).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ sq_nonneg _)

/-- Sharpness characterization for `card_top_sub_missing_le_sum_sq`: when `3 ≤ k`, equality forces
`subCountK k 𝒜 A = 0` for all `A ∈ 𝒜 ∩ [2k]^{(k+2)}` and `[2k]^{(k+1)} ⊆ 𝒜`. -/
theorem eq_zero_of_card_top_sub_missing_eq_sum_sq {k : ℕ} (hk : 3 ≤ k)
    (hcard : Fintype.card α = 2 * k) {𝒜 : Finset (Finset α)}
    (hSub : 𝒜 ⊆ threeLayer α k) (hTemp : IsTemperate 𝒜)
    (hEq : (#(𝒜 ∩ Finset.univ.powersetCard (k + 2)) : ℚ) -
        (#(Finset.univ.powersetCard (k + 1) \ 𝒜) : ℚ) =
      ∑ A ∈ Finset.univ.powersetCard (k + 2),
        (1 - (subCountK k 𝒜 A : ℚ) / ((k + 1).choose 2 : ℚ)) ^ 2) :
    (∀ A ∈ 𝒜 ∩ Finset.univ.powersetCard (k + 2), subCountK k 𝒜 A = 0) ∧
      Finset.univ.powersetCard (k + 1) ⊆ 𝒜 := by
  let T := 𝒜 ∩ Finset.univ.powersetCard (k + 2)
  let U := Finset.univ.powersetCard (k + 1) \ 𝒜
  let C : ℚ := ((k + 1).choose 2 : ℚ)
  have hC_pos : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h1 := card_top_sub_missing_le_sum_linear hk hcard hSub hTemp
  have h2_diff : ∑ A ∈ T, ((subCountK k 𝒜 A : ℚ) / C) ^ 2 ≤
      (∑ A ∈ T, (1 - (subCountK k 𝒜 A : ℚ) / C) ^ 2) -
        ∑ A ∈ T, (1 - (subCountK k 𝒜 A : ℚ) / ((k - 1 : ℕ) : ℚ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun A _ ↦
      sq_div_choose_le_pointwise_diff hk (Nat.cast_nonneg (subCountK k 𝒜 A))
  have h3 : ∑ A ∈ T, (1 - (subCountK k 𝒜 A : ℚ) / C) ^ 2 ≤
      ∑ A ∈ Finset.univ.powersetCard (k + 2), (1 - (subCountK k 𝒜 A : ℚ) / C) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ sq_nonneg _
  have hsum_sq_nonneg : 0 ≤ ∑ A ∈ T, ((subCountK k 𝒜 A : ℚ) / C) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_sq_zero : ∑ A ∈ T, ((subCountK k 𝒜 A : ℚ) / C) ^ 2 = 0 := by linarith
  have hm_zero : ∀ A ∈ T, subCountK k 𝒜 A = 0 := fun A hA ↦ by
    have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_sq_zero A hA
    exact Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp ht0)).resolve_right
      (ne_of_gt hC_pos))
  refine ⟨hm_zero, ?_⟩
  have hlin_val : ∑ A ∈ T, (1 - (subCountK k 𝒜 A : ℚ) / ((k - 1 : ℕ) : ℚ)) = (#T : ℚ) := by
    have hcongr : ∀ A ∈ T, (1 : ℚ) - (subCountK k 𝒜 A : ℚ) / ((k - 1 : ℕ) : ℚ) = 1 := fun A hA ↦ by
      rw [hm_zero A hA, Nat.cast_zero, zero_div, sub_zero]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hU_cast : (#U : ℚ) = 0 := by linarith
  exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hU_cast))

end DoubleCounting

/-! ### 2. Middle-Layer Indicator Vector and Moment Identities -/

section MomentIdentities

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Indicator vector in `V_k` of the `k`-element sets belonging to `𝒜`. -/
def layerIndicator (k : ℕ) (𝒜 : Finset (Finset α)) : Finset α → ℚ :=
  ∑ A ∈ 𝒜 ∩ Finset.univ.powersetCard k, basisVec A

/-- Unfolding characterization of `layerIndicator`. -/
theorem layerIndicator_def (k : ℕ) (𝒜 : Finset (Finset α)) :
    layerIndicator k 𝒜 = ∑ A ∈ 𝒜 ∩ Finset.univ.powersetCard k, basisVec A := by rfl

/-- Coordinate evaluation of `layerIndicator k 𝒜`. -/
theorem layerIndicator_apply (k : ℕ) (𝒜 : Finset (Finset α)) (B : Finset α) :
    layerIndicator k 𝒜 B = if B ∈ 𝒜 ∧ #B = k then 1 else 0 := by
  rw [layerIndicator, Finset.sum_apply]
  simp only [basisVec_apply, Finset.sum_ite_eq, Finset.mem_inter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]

/-- The indicator vector `layerIndicator k 𝒜` belongs to `layerSubspace α k`. -/
theorem layerIndicator_mem_layerSubspace (k : ℕ) (𝒜 : Finset (Finset α)) :
    layerIndicator k 𝒜 ∈ layerSubspace α k := by
  rw [mem_layerSubspace_iff]; intro B hB; rw [layerIndicator_apply]
  split_ifs with h
  · exact absurd h.2 hB
  · rfl

private lemma upOp_sq_basisVec_apply_of_card_add_two {k : ℕ} {C A : Finset α}
    (hC : #C = k) (hA : #A = k + 2) :
    ((upOp ^ 2) (basisVec C)) A = if C ⊆ A then 2 else 0 := by
  rw [sq, mul_apply_eq_comp, upOp_basisVec, map_sum, Finset.sum_apply]
  let F := Finset.univ.filter (fun B : Finset α ↦ (C ⊆ B ∧ #C + 1 = #B) ∧ B ⊆ A ∧ #B + 1 = #A)
  have hsum : (∑ B ∈ Finset.univ.filter (fun B : Finset α ↦ C ⊆ B ∧ #C + 1 = #B),
      upOp (basisVec B) A) = (#F : ℚ) := by
    have hval : ∀ B ∈ Finset.univ.filter (fun B : Finset α ↦ C ⊆ B ∧ #C + 1 = #B),
        upOp (basisVec B) A = if B ⊆ A ∧ #B + 1 = #A then 1 else 0 := fun B _ ↦ by
      rw [upOp_apply]
      simp only [basisVec_apply, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.sum_congr rfl hval, ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  rw [hsum]
  split_ifs with hCA
  · have himg : F = (A \ C).image (insert · C) := by
      ext B
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hCB, hCBcard⟩, hBA, _⟩
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
          (by rw [Finset.card_sdiff_of_subset hCB]; omega : #(B \ C) = 1)
        have hx_mem : x ∈ B \ C := hx ▸ Finset.mem_singleton_self x
        refine ⟨x, ⟨hBA (Finset.mem_sdiff.mp hx_mem).1, (Finset.mem_sdiff.mp hx_mem).2⟩, ?_⟩
        ext y; simp only [Finset.mem_insert]
        refine ⟨fun hy ↦ hy.elim (fun h ↦ h ▸ (Finset.mem_sdiff.mp hx_mem).1) (fun h ↦ hCB h),
          fun hyB ↦ if hyC : y ∈ C then Or.inr hyC else
            Or.inl (Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨hyB, hyC⟩))⟩
      · rintro ⟨x, ⟨hxA, hxC⟩, rfl⟩
        exact ⟨⟨Finset.subset_insert x C, (Finset.card_insert_of_notMem hxC).symm⟩,
          Finset.insert_subset hxA hCA, by rw [Finset.card_insert_of_notMem hxC, hC, hA]⟩
    have hinj : Set.InjOn (fun x : α ↦ insert x C) (A \ C : Finset α) := by
      intro x hx y _ hxy; dsimp only at hxy
      rw [Finset.mem_coe] at hx
      exact (Finset.mem_insert.mp (hxy ▸ Finset.mem_insert_self x C)).resolve_right
        (Finset.mem_sdiff.mp hx).2
    have hcardF : #F = 2 := by
      rw [himg, Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset hCA, hA, hC]; omega
    rw [hcardF]; norm_num
  · have hempty : F = ∅ := by
      rw [Finset.filter_eq_empty_iff]; exact fun _ _ ⟨⟨hCB, _⟩, hBA, _⟩ ↦ hCA (hCB.trans hBA)
    rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- Action of `u^2` on the `k`-layer indicator vector `layerIndicator k 𝒜`: each `(k + 2)`-set `A`
receives coefficient `2 m_A` from the two `(k + 1)`-sets sandwiched between each `k`-subset
`C ∈ 𝒜` and `A`. -/
theorem upOp_sq_layerIndicator (k : ℕ) (𝒜 : Finset (Finset α)) :
    (upOp ^ 2) (layerIndicator k 𝒜) =
      ∑ A ∈ Finset.univ.powersetCard (k + 2), (2 * (subCountK k 𝒜 A : ℚ)) • basisVec A := by
  have hmem := upOp_pow_mem_layerSubspace 2 (layerIndicator_mem_layerSubspace k 𝒜)
  conv_lhs => rw [eq_sum_basisVec_of_mem_layerSubspace hmem]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  congr 1
  rw [layerIndicator, map_sum, Finset.sum_apply]
  have hterm : ∀ C ∈ 𝒜 ∩ Finset.univ.powersetCard k,
      ((upOp ^ 2) (basisVec C)) A = if C ⊆ A then 2 else 0 := fun C hC ↦
    upOp_sq_basisVec_apply_of_card_add_two
      (Finset.mem_powersetCard.mp (Finset.mem_inter.mp hC).2).2 (Finset.mem_powersetCard.mp hA).2
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_comm, subCountK]

/-- Second-moment identity `4 ∑_{|A| = k + 2} m_A^2 = ⟨v, u^2 (d^2 v)⟩` on the middle layer when
`|α| = 2k`. -/
theorem four_mul_sum_subCountK_sq {k : ℕ} (hcard : Fintype.card α = 2 * k)
    (𝒜 : Finset (Finset α)) :
    4 * ∑ A ∈ Finset.univ.powersetCard (k + 2), (subCountK k 𝒜 A : ℚ) ^ 2 =
      cubeInner (layerIndicator k 𝒜) ((upOp ^ 2) ((downOp ^ 2) (layerIndicator k 𝒜))) := by
  rw [← cubeInner_upOp_sq_self_eq hcard (layerIndicator_mem_layerSubspace k 𝒜),
    upOp_sq_layerIndicator, cubeInner_sum_left]
  have hterm : ∀ A ∈ (Finset.univ : Finset α).powersetCard (k + 2),
      cubeInner ((2 * (subCountK k 𝒜 A : ℚ)) • basisVec A)
        (∑ B ∈ Finset.univ.powersetCard (k + 2), (2 * (subCountK k 𝒜 B : ℚ)) • basisVec B) =
        4 * (subCountK k 𝒜 A : ℚ) ^ 2 := fun A hA ↦ by
    rw [cubeInner_sum_right, Finset.sum_eq_single A]
    · rw [cubeInner_smul_left, cubeInner_smul_right]; simp [basisVec_apply]; ring
    · intro B _ hBA
      rw [cubeInner_smul_left, cubeInner_smul_right]; simp [basisVec_apply, hBA]
    · exact fun hnot ↦ absurd hA hnot
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- First-moment identity `∑_{|A| = k + 2} m_A = C(k, 2) #(𝒜 ∩ [2k]^{(k)})` when `|α| = 2k`. -/
theorem sum_subCountK_powersetCard {k : ℕ} (hcard : Fintype.card α = 2 * k)
    (𝒜 : Finset (Finset α)) :
    ∑ A ∈ Finset.univ.powersetCard (k + 2), subCountK k 𝒜 A =
      k.choose 2 * #(𝒜 ∩ Finset.univ.powersetCard k) := by
  simp_rw [subCountK, Finset.card_filter]; rw [Finset.sum_comm]
  have hfib : ∀ C ∈ 𝒜 ∩ Finset.univ.powersetCard k,
      (∑ A ∈ Finset.univ.powersetCard (k + 2), if C ⊆ A then 1 else 0) = k.choose 2 := by
    intro C hC
    have hCcard : #C = k := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp hC).2).2
    rw [← Finset.card_filter]
    have hbij : #((Finset.univ.powersetCard (k + 2)).filter (C ⊆ ·)) = #(Cᶜ.powersetCard 2) := by
      refine Finset.card_bij (fun A _ ↦ A \ C) ?_ ?_ ?_
      · intro A hA
        obtain ⟨hApow, hCA⟩ := Finset.mem_filter.mp hA
        have hAcard : #A = k + 2 := (Finset.mem_powersetCard.mp hApow).2
        exact Finset.mem_powersetCard.mpr
          ⟨fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2,
            by rw [Finset.card_sdiff_of_subset hCA, hAcard, hCcard]; omega⟩
      · intro A₁ h₁ A₂ h₂ heq
        rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp h₁).2,
          ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp h₂).2, heq]
      · intro D hD
        obtain ⟨hDCc, hDcard⟩ := Finset.mem_powersetCard.mp hD
        have hdisj : Disjoint C D :=
          Finset.disjoint_left.mpr fun x hxC hxD ↦ Finset.mem_compl.mp (hDCc hxD) hxC
        refine ⟨C ∪ D, ?_, Finset.union_sdiff_cancel_left hdisj⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hCcard, hDcard]⟩,
          Finset.subset_union_left⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_compl, hcard, hCcard]
    congr 1; omega
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

end MomentIdentities

/-! ### 3. Balanced Vector, Antisymmetric Projection, and Spectral Bound -/

section SpectralBound

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Proportion `α = #(𝒜 ∩ [2k]^{(k)}) / C(2k, k)` of middle-layer sets present in `𝒜`. -/
def middleDensity (k : ℕ) (𝒜 : Finset (Finset α)) : ℚ :=
  (#(𝒜 ∩ Finset.univ.powersetCard k) : ℚ) / ((2 * k).choose k : ℚ)

/-- Unfolding characterization of `middleDensity`. -/
theorem middleDensity_def (k : ℕ) (𝒜 : Finset (Finset α)) :
    middleDensity k 𝒜 = (#(𝒜 ∩ Finset.univ.powersetCard k) : ℚ) / ((2 * k).choose k : ℚ) := by rfl

/-- `middleDensity k 𝒜` is always nonnegative. -/
theorem middleDensity_nonneg (k : ℕ) (𝒜 : Finset (Finset α)) : 0 ≤ middleDensity k 𝒜 :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- On a ground set of size `2k`, every intersecting family has `middleDensity k 𝒜 ≤ 1 / 2`. -/
theorem middleDensity_le_half {k : ℕ} (hcard : Fintype.card α = 2 * k)
    {𝒜 : Finset (Finset α)} (hInt : (𝒜 : Set (Finset α)).Intersecting) :
    middleDensity k 𝒜 ≤ 1 / 2 := by
  have hC0_pos : (0 : ℚ) < ((2 * k).choose k : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [middleDensity, div_le_iff₀ hC0_pos]
  have h2Q : (2 : ℚ) * (#(𝒜 ∩ Finset.univ.powersetCard k) : ℚ) ≤ ((2 * k).choose k : ℚ) := by
    exact_mod_cast two_mul_card_inter_middleLayer_le hcard hInt
  linarith

/-- Balanced middle-layer vector `w = v - α 1` orthogonal to the constant layer vector. -/
def balancedVec (k : ℕ) (𝒜 : Finset (Finset α)) : Finset α → ℚ :=
  layerIndicator k 𝒜 - middleDensity k 𝒜 • layerOnes α k

/-- Unfolding characterization of `balancedVec`. -/
theorem balancedVec_def (k : ℕ) (𝒜 : Finset (Finset α)) :
    balancedVec k 𝒜 = layerIndicator k 𝒜 - middleDensity k 𝒜 • layerOnes α k := by rfl

/-- Coordinate evaluation of `balancedVec k 𝒜`. -/
theorem balancedVec_apply (k : ℕ) (𝒜 : Finset (Finset α)) (B : Finset α) :
    balancedVec k 𝒜 B = layerIndicator k 𝒜 B - middleDensity k 𝒜 * layerOnes α k B := by rfl

/-- The balanced vector `balancedVec k 𝒜` lies in `layerSubspace α k`. -/
theorem balancedVec_mem_layerSubspace (k : ℕ) (𝒜 : Finset (Finset α)) :
    balancedVec k 𝒜 ∈ layerSubspace α k :=
  Submodule.sub_mem _ (layerIndicator_mem_layerSubspace k 𝒜)
    (Submodule.smul_mem _ _ (layerOnes_mem_layerSubspace α k))

/-- Orthogonal projection onto the subspace of `V_k` taking opposite values on complementary
`k`-sets. -/
def antisymProj (k : ℕ) (x : Finset α → ℚ) : Finset α → ℚ :=
  fun A ↦ if #A = k then (x A - x (Aᶜ)) / 2 else 0

/-- Unfolding characterization of `antisymProj`. -/
theorem antisymProj_def (k : ℕ) (x : Finset α → ℚ) :
    antisymProj k x = fun A ↦ if #A = k then (x A - x (Aᶜ)) / 2 else 0 := by rfl

/-- Coordinate evaluation of `antisymProj k x`. -/
theorem antisymProj_apply (k : ℕ) (x : Finset α → ℚ) (A : Finset α) :
    antisymProj k x A = if #A = k then (x A - x (Aᶜ)) / 2 else 0 := by rfl

/-- `antisymProj k x` belongs to `layerSubspace α k`. -/
theorem antisymProj_mem_layerSubspace (k : ℕ) (x : Finset α → ℚ) :
    antisymProj k x ∈ layerSubspace α k := by
  rw [mem_layerSubspace_iff]; intro A hA; simp [antisymProj, hA]

private lemma sum_layerIndicator_powersetCard (k : ℕ) (𝒜 : Finset (Finset α)) :
    ∑ A ∈ Finset.univ.powersetCard k, layerIndicator k 𝒜 A =
      (#(𝒜 ∩ Finset.univ.powersetCard k) : ℚ) := by
  have hval : ∀ A ∈ (Finset.univ : Finset α).powersetCard k,
      layerIndicator k 𝒜 A = if A ∈ 𝒜 then 1 else 0 := fun A hA ↦ by
    rw [layerIndicator_apply]; simp [(Finset.mem_powersetCard.mp hA).2]
  rw [Finset.sum_congr rfl hval, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2; ext A; simp [and_comm]

private lemma middleDensity_mul_choose (k : ℕ) (𝒜 : Finset (Finset α)) :
    middleDensity k 𝒜 * ((2 * k).choose k : ℚ) = (#(𝒜 ∩ Finset.univ.powersetCard k) : ℚ) :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')

private lemma cubeInner_layerIndicator_self (k : ℕ) (𝒜 : Finset (Finset α)) :
    cubeInner (layerIndicator k 𝒜) (layerIndicator k 𝒜) =
      (#(𝒜 ∩ Finset.univ.powersetCard k) : ℚ) := by
  rw [cubeInner_def]
  have hsub : (∑ A : Finset α, layerIndicator k 𝒜 A * layerIndicator k 𝒜 A) =
      ∑ A ∈ Finset.univ.powersetCard k, layerIndicator k 𝒜 A * layerIndicator k 𝒜 A := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun A _ hAnot ↦ ?_
    have hAk : #A ≠ k := fun hk ↦ hAnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hk⟩)
    rw [mem_layerSubspace_iff.mp (layerIndicator_mem_layerSubspace k 𝒜) A hAk, mul_zero]
  have hsq : ∀ A ∈ (Finset.univ : Finset α).powersetCard k,
      layerIndicator k 𝒜 A * layerIndicator k 𝒜 A = layerIndicator k 𝒜 A := fun A _ ↦ by
    rw [layerIndicator_apply]; split_ifs <;> ring
  rw [hsub, Finset.sum_congr rfl hsq, sum_layerIndicator_powersetCard]

/-- Squared norm of the balanced vector: `⟨w, w⟩ = (α - α^2) C(2k, k)` when `|α| = 2k`. -/
theorem cubeInner_balancedVec_self {k : ℕ} (hcard : Fintype.card α = 2 * k)
    (𝒜 : Finset (Finset α)) :
    cubeInner (balancedVec k 𝒜) (balancedVec k 𝒜) =
      (middleDensity k 𝒜 - (middleDensity k 𝒜) ^ 2) * ((2 * k).choose k : ℚ) := by
  rw [balancedVec, cubeInner_sub_left, cubeInner_sub_right, cubeInner_sub_right,
    cubeInner_smul_left, cubeInner_smul_right, cubeInner_smul_left, cubeInner_smul_right,
    cubeInner_comm (layerOnes α k) (layerIndicator k 𝒜), cubeInner_layerOnes_right,
    cubeInner_layerOnes_self, hcard, cubeInner_layerIndicator_self,
    sum_layerIndicator_powersetCard, ← middleDensity_mul_choose k 𝒜]
  ring

private lemma sum_powersetCard_compl {k : ℕ} (hcard : Fintype.card α = 2 * k)
    (f : Finset α → ℚ) :
    ∑ A ∈ Finset.univ.powersetCard k, f (Aᶜ) = ∑ A ∈ Finset.univ.powersetCard k, f A := by
  refine Finset.sum_bij (fun A _ ↦ Aᶜ) ?_ (fun _ _ _ _ h ↦ compl_injective h) ?_ (fun _ _ ↦ rfl)
  · intro A hA
    have hAk := (Finset.mem_powersetCard.mp hA).2
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_compl, hcard, hAk]; omega⟩
  · intro B hB
    have hBk := (Finset.mem_powersetCard.mp hB).2
    exact ⟨Bᶜ, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_compl, hcard, hBk]; omega⟩, compl_compl B⟩

private lemma balancedVec_sub_compl_eq {k : ℕ} (hcard : Fintype.card α = 2 * k)
    (𝒜 : Finset (Finset α)) {A : Finset α} (hAk : #A = k) :
    balancedVec k 𝒜 A - balancedVec k 𝒜 (Aᶜ) =
      layerIndicator k 𝒜 A - layerIndicator k 𝒜 (Aᶜ) := by
  have hAck : #(Aᶜ) = k := by rw [Finset.card_compl, hcard, hAk]; omega
  rw [balancedVec_apply, balancedVec_apply, layerOnes_apply, layerOnes_apply]
  simp only [hAk, hAck, ↓reduceIte]; ring

private lemma layerIndicator_sub_compl_sq {k : ℕ} {𝒜 : Finset (Finset α)}
    (hInt : (𝒜 : Set (Finset α)).Intersecting) (A : Finset α) :
    (layerIndicator k 𝒜 A - layerIndicator k 𝒜 (Aᶜ)) ^ 2 =
      layerIndicator k 𝒜 A + layerIndicator k 𝒜 (Aᶜ) := by
  rw [layerIndicator_apply, layerIndicator_apply]
  by_cases h1 : A ∈ 𝒜 ∧ #A = k <;> by_cases h2 : Aᶜ ∈ 𝒜 ∧ #(Aᶜ) = k
  · exact absurd disjoint_compl_right (hInt h1.1 h2.1)
  all_goals simp [h1, h2]

/-- Squared norm of the antisymmetric projection `w' = antisymProj k (balancedVec k 𝒜)` for an
intersecting family on `|α| = 2k`: `⟨w', w'⟩ = (1 / 2) α C(2k, k)`. -/
theorem cubeInner_antisymProj_balancedVec_self {k : ℕ} (hcard : Fintype.card α = 2 * k)
    {𝒜 : Finset (Finset α)} (hInt : (𝒜 : Set (Finset α)).Intersecting) :
    cubeInner (antisymProj k (balancedVec k 𝒜)) (antisymProj k (balancedVec k 𝒜)) =
      (1 / 2 : ℚ) * middleDensity k 𝒜 * ((2 * k).choose k : ℚ) := by
  let w := balancedVec k 𝒜
  rw [cubeInner_def]
  have hsub : (∑ A : Finset α, antisymProj k w A * antisymProj k w A) =
      ∑ A ∈ Finset.univ.powersetCard k, antisymProj k w A * antisymProj k w A := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun A _ hAnot ↦ ?_
    have hAk : #A ≠ k := fun hk ↦ hAnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hk⟩)
    rw [antisymProj_apply]; simp [hAk]
  have hterm : ∀ A ∈ (Finset.univ : Finset α).powersetCard k,
      antisymProj k w A * antisymProj k w A =
        (layerIndicator k 𝒜 A + layerIndicator k 𝒜 (Aᶜ)) / 4 := fun A hA ↦ by
    have hAk : #A = k := (Finset.mem_powersetCard.mp hA).2
    dsimp only [w]
    rw [antisymProj_apply]
    simp only [hAk, ↓reduceIte]
    rw [balancedVec_sub_compl_eq hcard 𝒜 hAk]
    linarith [layerIndicator_sub_compl_sq (k := k) hInt A]
  rw [hsub, Finset.sum_congr rfl hterm]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib,
    sum_powersetCard_compl hcard (layerIndicator k 𝒜), sum_layerIndicator_powersetCard,
    ← middleDensity_mul_choose k 𝒜]
  ring

/-- Half-layer orthogonal basis expansion of `⟨w', w'⟩` along the complementary difference vectors
`z_A = e_A - e_{Aᶜ}` indexed by `{A ∈ [2k]^{(k)} : a₀ ∈ A}`. -/
theorem sum_sq_inner_complDiff_div {k : ℕ} (hcard : Fintype.card α = 2 * k)
    {𝒜 : Finset (Finset α)} (hInt : (𝒜 : Set (Finset α)).Intersecting) (a₀ : α) :
    ∑ A ∈ (Finset.univ.powersetCard k).filter (a₀ ∈ ·),
        (cubeInner (balancedVec k 𝒜) (basisVec A - basisVec (Aᶜ))) ^ 2 /
          cubeInner (basisVec A - basisVec (Aᶜ)) (basisVec A - basisVec (Aᶜ)) =
      (1 / 2 : ℚ) * middleDensity k 𝒜 * ((2 * k).choose k : ℚ) := by
  let P1 := (Finset.univ.powersetCard k).filter (a₀ ∈ ·)
  let P2 := (Finset.univ.powersetCard k).filter (a₀ ∉ ·)
  have hterm : ∀ A ∈ P1,
      (cubeInner (balancedVec k 𝒜) (basisVec A - basisVec (Aᶜ))) ^ 2 /
          cubeInner (basisVec A - basisVec (Aᶜ)) (basisVec A - basisVec (Aᶜ)) =
        (layerIndicator k 𝒜 A + layerIndicator k 𝒜 (Aᶜ)) / 2 := fun A hA ↦ by
    obtain ⟨hApow, ha₀A⟩ := Finset.mem_filter.mp hA
    have hAk : #A = k := (Finset.mem_powersetCard.mp hApow).2
    have hne : A ≠ Aᶜ := fun heq ↦ Finset.mem_compl.mp (heq ▸ ha₀A) ha₀A
    have hnorm : cubeInner (basisVec A - basisVec (Aᶜ)) (basisVec A - basisVec (Aᶜ)) = 2 := by
      rw [cubeInner_sub_left, cubeInner_sub_right, cubeInner_sub_right]
      simp [basisVec_apply, hne, hne.symm]
      norm_num
    rw [hnorm, cubeInner_sub_right, cubeInner_basisVec_right, cubeInner_basisVec_right,
      balancedVec_sub_compl_eq hcard 𝒜 hAk, layerIndicator_sub_compl_sq hInt A]
  rw [Finset.sum_congr rfl hterm]; simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib]
  have hbij : ∑ A ∈ P1, layerIndicator k 𝒜 (Aᶜ) = ∑ B ∈ P2, layerIndicator k 𝒜 B := by
    refine Finset.sum_bij (fun A _ ↦ Aᶜ) ?_ (fun _ _ _ _ h ↦ compl_injective h) ?_ (fun _ _ ↦ rfl)
    · intro A hA
      obtain ⟨hApow, ha₀A⟩ := Finset.mem_filter.mp hA
      have hAk : #A = k := (Finset.mem_powersetCard.mp hApow).2
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_compl, hcard, hAk]; omega⟩, by simp [ha₀A]⟩
    · intro B hB
      obtain ⟨hBpow, ha₀B⟩ := Finset.mem_filter.mp hB
      have hBk : #B = k := (Finset.mem_powersetCard.mp hBpow).2
      refine ⟨Bᶜ, ?_, compl_compl B⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_compl, hcard, hBk]; omega⟩,
        Finset.mem_compl.mpr ha₀B⟩
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ.powersetCard k) (a₀ ∈ ·)
    (layerIndicator k 𝒜)
  rw [hbij, hpart, sum_layerIndicator_powersetCard, ← middleDensity_mul_choose k 𝒜]; ring

private lemma cubeInner_antisymProj_left {k : ℕ} (hcard : Fintype.card α = 2 * k)
    (x y : Finset α → ℚ) :
    cubeInner (antisymProj k x) y = cubeInner x (antisymProj k y) := by
  have hL : ∀ u v : Finset α → ℚ, cubeInner (antisymProj k u) v =
      ∑ A ∈ Finset.univ.powersetCard k, ((u A - u (Aᶜ)) / 2) * v A := fun u v ↦ by
    rw [cubeInner_def]
    have hsub : (∑ A : Finset α, antisymProj k u A * v A) =
        ∑ A ∈ Finset.univ.powersetCard k, antisymProj k u A * v A := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun A _ hAnot ↦ ?_
      have hAk : #A ≠ k := fun hk ↦ hAnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hk⟩)
      rw [antisymProj_apply]; simp [hAk]
    rw [hsub]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [antisymProj_apply]; simp [(Finset.mem_powersetCard.mp hA).2]
  have hR : cubeInner x (antisymProj k y) =
      ∑ A ∈ Finset.univ.powersetCard k, x A * ((y A - y (Aᶜ)) / 2) := by
    rw [cubeInner_comm, hL y x]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hL x y, hR]
  have hsplitL : (∑ A ∈ Finset.univ.powersetCard k, ((x A - x (Aᶜ)) / 2) * y A) =
      (1 / 2 : ℚ) * (∑ A ∈ Finset.univ.powersetCard k, x A * y A) -
        (1 / 2 : ℚ) * (∑ A ∈ Finset.univ.powersetCard k, x (Aᶜ) * y A) := by
    have hc : ∀ A ∈ (Finset.univ : Finset α).powersetCard k,
        ((x A - x (Aᶜ)) / 2) * y A = (1 / 2 : ℚ) * (x A * y A) - (1 / 2 : ℚ) * (x (Aᶜ) * y A) :=
      fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsplitR : (∑ A ∈ Finset.univ.powersetCard k, x A * ((y A - y (Aᶜ)) / 2)) =
      (1 / 2 : ℚ) * (∑ A ∈ Finset.univ.powersetCard k, x A * y A) -
        (1 / 2 : ℚ) * (∑ A ∈ Finset.univ.powersetCard k, x A * y (Aᶜ)) := by
    have hc : ∀ A ∈ (Finset.univ : Finset α).powersetCard k,
        x A * ((y A - y (Aᶜ)) / 2) = (1 / 2 : ℚ) * (x A * y A) - (1 / 2 : ℚ) * (x A * y (Aᶜ)) :=
      fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcompl : (∑ A ∈ Finset.univ.powersetCard k, x (Aᶜ) * y A) =
      ∑ A ∈ Finset.univ.powersetCard k, x A * y (Aᶜ) := by
    conv_rhs => rw [← sum_powersetCard_compl hcard (fun B ↦ x B * y (Bᶜ))]
    exact Finset.sum_congr rfl fun A _ ↦ by rw [compl_compl]
  rw [hsplitL, hsplitR, hcompl]

/-- Upper bound `⟨v_1, v_1⟩ ≤ (1 / 2) α C(2k, k)` on the degree-1 harmonic component of
`layerIndicator k 𝒜` for an intersecting family on `|α| = 2k` (`1 ≤ k`). -/
theorem cubeInner_harmonicComp_one_le {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k)
    {𝒜 : Finset (Finset α)} (hInt : (𝒜 : Set (Finset α)).Intersecting) :
    cubeInner (harmonicComp k 1 (layerIndicator k 𝒜))
        (harmonicComp k 1 (layerIndicator k 𝒜)) ≤
      (1 / 2 : ℚ) * middleDensity k 𝒜 * ((2 * k).choose k : ℚ) := by
  let v := layerIndicator k 𝒜
  let v₁ := harmonicComp k 1 v
  let w := balancedVec k 𝒜
  let w' := antisymProj k w
  have hv : v ∈ layerSubspace α k := layerIndicator_mem_layerSubspace k 𝒜
  have hv₁_piece : v₁ ∈ harmonicPiece α k 1 := harmonicComp_mem k 1 v
  have hv₁_layer : v₁ ∈ layerSubspace α k := harmonicComp_mem_layerSubspace hk v
  have hanti_v₁ : antisymProj k v₁ = v₁ := by
    funext A; rw [antisymProj_apply]
    by_cases hAk : #A = k
    · simp only [hAk, ↓reduceIte, harmonicPiece_one_apply_compl hk hcard hv₁_piece hAk]; ring
    · simp only [hAk, ↓reduceIte]; exact (mem_layerSubspace_iff.mp hv₁_layer A hAk).symm
  have hinner_v : cubeInner v₁ v = cubeInner v₁ v₁ := by
    conv_lhs => rw [← sum_harmonicComp_eq hcard.ge hv]
    rw [cubeInner_sum_right, Finset.sum_eq_single 1]
    · exact fun j hj hj1 ↦ cubeInner_harmonicComp_eq_zero hk
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hj1.symm v v
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega : 1 < k + 1)) hnot
  have hinner_ones : cubeInner v₁ (layerOnes α k) = 0 :=
    cubeInner_eq_zero_of_mem_harmonicPiece hk (Nat.zero_le k) one_ne_zero hv₁_piece
      layerOnes_mem_harmonicPiece_zero
  have hinner_w' : cubeInner v₁ w' = cubeInner v₁ v₁ := by
    calc
      cubeInner v₁ w' = cubeInner (antisymProj k v₁) w :=
        (cubeInner_antisymProj_left hcard v₁ w).symm
      _ = cubeInner v₁ w := by rw [hanti_v₁]
      _ = cubeInner v₁ v - middleDensity k 𝒜 * cubeInner v₁ (layerOnes α k) := by
        dsimp only [w]; rw [balancedVec_def, cubeInner_sub_right, cubeInner_smul_right]
      _ = cubeInner v₁ v₁ := by rw [hinner_v, hinner_ones, mul_zero, sub_zero]
  have hdiff_nonneg : 0 ≤ cubeInner (w' - v₁) (w' - v₁) := cubeInner_self_nonneg _
  have hdiff_eq : cubeInner (w' - v₁) (w' - v₁) = cubeInner w' w' - cubeInner v₁ v₁ := by
    rw [cubeInner_sub_left, cubeInner_sub_right, cubeInner_sub_right, cubeInner_comm w' v₁,
      hinner_w']
    ring
  exact (by linarith : cubeInner v₁ v₁ ≤ cubeInner w' w').trans_eq
    (cubeInner_antisymProj_balancedVec_self hcard hInt)

private lemma sum_range_succ_split_two {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℚ) :
    ∑ m ∈ Finset.range (k + 1), f m =
      f 0 + f 1 + ∑ m ∈ (Finset.range (k + 1)).filter (2 ≤ ·), f m := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (2 ≤ ·) f, add_comm]
  congr 1
  have hpair : (Finset.range (k + 1)).filter (fun m ↦ ¬2 ≤ m) = {0, 1} := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hpair]; simp

/-- Spectral upper bound on `⟨v, u^2 (d^2 v)⟩ / C(2k, k)` in terms of `α = middleDensity k 𝒜` for
any intersecting family on `|α| = 2k` (`1 ≤ k`). -/
theorem spectral_upper_bound {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k)
    {𝒜 : Finset (Finset α)} (hInt : (𝒜 : Set (Finset α)).Intersecting) :
    cubeInner (layerIndicator k 𝒜) ((upOp ^ 2) ((downOp ^ 2) (layerIndicator k 𝒜))) /
        ((2 * k).choose k : ℚ) ≤
      (middleDensity k 𝒜) ^ 2 * (24 * (k + 2).choose 4 : ℚ) +
        (1 / 2 : ℚ) * middleDensity k 𝒜 * (24 * (k + 1).choose 4 : ℚ) +
        ((1 / 2 : ℚ) * middleDensity k 𝒜 - (middleDensity k 𝒜) ^ 2) *
          (24 * k.choose 4 : ℚ) := by
  let v := layerIndicator k 𝒜
  let C0 : ℚ := ((2 * k).choose k : ℚ)
  let N (m : ℕ) : ℚ := cubeInner (harmonicComp k m v) (harmonicComp k m v)
  let R₂ := (Finset.range (k + 1)).filter (2 ≤ ·)
  have hv : v ∈ layerSubspace α k := layerIndicator_mem_layerSubspace k 𝒜
  have hC0_pos : 0 < C0 := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [div_le_iff₀ hC0_pos]
  have hexp := cubeInner_upOp_sq_downOp_sq_eq_sum hcard hv
  rw [sum_range_succ_split_two hk] at hexp
  have hN0 : N 0 = (middleDensity k 𝒜) ^ 2 * C0 := by
    dsimp [N, C0]
    rw [cubeInner_harmonicComp_zero_self hcard.ge hv, hcard, sum_layerIndicator_powersetCard,
      ← middleDensity_mul_choose k 𝒜]
    have hC0_ne : ((2 * k).choose k : ℚ) ≠ 0 := ne_of_gt hC0_pos
    field_simp
  have hpyth : middleDensity k 𝒜 * C0 = N 0 + N 1 + ∑ m ∈ R₂, N m := by
    have hp := cubeInner_self_eq_sum_harmonicComp hcard.ge hv
    rw [cubeInner_layerIndicator_self, ← middleDensity_mul_choose k 𝒜,
      sum_range_succ_split_two hk] at hp
    exact hp
  have htail_eq : ∑ m ∈ R₂, N m = (middleDensity k 𝒜 - (middleDensity k 𝒜) ^ 2) * C0 - N 1 := by
    linarith [hpyth, hN0]
  have htail_le : ∑ m ∈ R₂, (24 * (k - m + 2).choose 4 : ℚ) * N m ≤
      (24 * k.choose 4 : ℚ) * ∑ m ∈ R₂, N m := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
    obtain ⟨hm_range, hm2⟩ := Finset.mem_filter.mp hm
    have hmk : m < k + 1 := Finset.mem_range.mp hm_range
    have hchoose : (k - m + 2).choose 4 ≤ k.choose 4 := Nat.choose_le_choose 4 (by omega)
    have hcoef : (24 * (k - m + 2).choose 4 : ℚ) ≤ (24 * k.choose 4 : ℚ) := by
      exact_mod_cast Nat.mul_le_mul_left 24 hchoose
    exact mul_le_mul_of_nonneg_right hcoef (cubeInner_self_nonneg _)
  have hk1_sub : k - 1 + 2 = k + 1 := by omega
  have hN1_le : N 1 ≤ (1 / 2 : ℚ) * middleDensity k 𝒜 * C0 :=
    cubeInner_harmonicComp_one_le hk hcard hInt
  have hE_diff_nonneg : (0 : ℚ) ≤ (24 * (k + 1).choose 4 : ℚ) - (24 * k.choose 4 : ℚ) := by
    have hleQ : (24 * k.choose 4 : ℚ) ≤ (24 * (k + 1).choose 4 : ℚ) := by
      exact_mod_cast Nat.mul_le_mul_left 24 (Nat.choose_le_choose 4 (Nat.le_succ k))
    linarith
  have hN1_prod := mul_le_mul_of_nonneg_left hN1_le hE_diff_nonneg
  rw [Nat.sub_zero, hk1_sub] at hexp
  calc
    cubeInner v ((upOp ^ 2) ((downOp ^ 2) v)) ≤
        (24 * (k + 2).choose 4 : ℚ) * N 0 + (24 * (k + 1).choose 4 : ℚ) * N 1 +
          (24 * k.choose 4 : ℚ) * ∑ m ∈ R₂, N m := by linarith [hexp, htail_le]
    _ = (24 * (k + 2).choose 4 : ℚ) * ((middleDensity k 𝒜) ^ 2 * C0) +
          (24 * k.choose 4 : ℚ) * ((middleDensity k 𝒜 - (middleDensity k 𝒜) ^ 2) * C0) +
          ((24 * (k + 1).choose 4 : ℚ) - (24 * k.choose 4 : ℚ)) * N 1 := by
      rw [hN0, htail_eq]; ring
    _ ≤ (24 * (k + 2).choose 4 : ℚ) * ((middleDensity k 𝒜) ^ 2 * C0) +
          (24 * k.choose 4 : ℚ) * ((middleDensity k 𝒜 - (middleDensity k 𝒜) ^ 2) * C0) +
          ((24 * (k + 1).choose 4 : ℚ) - (24 * k.choose 4 : ℚ)) *
            ((1 / 2 : ℚ) * middleDensity k 𝒜 * C0) := by linarith [hN1_prod]
    _ = ((middleDensity k 𝒜) ^ 2 * (24 * (k + 2).choose 4 : ℚ) +
          (1 / 2 : ℚ) * middleDensity k 𝒜 * (24 * (k + 1).choose 4 : ℚ) +
          ((1 / 2 : ℚ) * middleDensity k 𝒜 - (middleDensity k 𝒜) ^ 2) *
            (24 * k.choose 4 : ℚ)) * C0 := by ring

end SpectralBound

/-! ### 4. Quadratic Expansion, Counterexample on `Fin 6`, and Three-Layer Bound -/

section QuadraticAndMainBound

private lemma twenty_four_mul_choose_four (n : ℕ) :
    (24 * n.choose 4 : ℚ) = (n : ℚ) * (n - 1) * (n - 2) * (n - 3) := by
  rcases n with _ | _ | _ | _ | m
  · simp
  · rw [show (1 : ℕ).choose 4 = 0 by decide]; norm_num
  · rw [show (2 : ℕ).choose 4 = 0 by decide]; norm_num
  · rw [show (3 : ℕ).choose 4 = 0 by decide]; norm_num
  · have hdesc := Nat.descFactorial_eq_factorial_mul_choose (m + 4) 4
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.reduceSubDiff, mul_one] at hdesc
    rw [show (4 : ℕ).factorial = 24 by decide] at hdesc
    have hcast : (((m + 1) * ((m + 2) * ((m + 3) * (m + 4))) : ℕ) : ℚ) =
        (24 * (m + 4).choose 4 : ℚ) := by exact_mod_cast hdesc
    push_cast at hcast ⊢; linarith

private lemma choose_two_mul_add_two_eq {k : ℕ} (hk : 1 ≤ k) :
    ((2 * k).choose (k + 2) : ℚ) * ((k + 1 : ℚ) * (k + 2)) =
      (k : ℚ) * (k - 1) * ((2 * k).choose k : ℚ) := by
  have h1 := Nat.choose_succ_right_eq (2 * k) k
  have h2 := Nat.choose_succ_right_eq (2 * k) (k + 1)
  rw [show 2 * k - k = k by omega] at h1
  rw [show 2 * k - (k + 1) = k - 1 by omega] at h2
  have hnat : (2 * k).choose (k + 2) * ((k + 1) * (k + 2)) =
      (2 * k).choose k * (k * (k - 1)) := by
    calc
      (2 * k).choose (k + 2) * ((k + 1) * (k + 2)) =
          ((2 * k).choose (k + 1 + 1) * (k + 2)) * (k + 1) := by ring
      _ = ((2 * k).choose (k + 1) * (k - 1)) * (k + 1) := by rw [← h2]
      _ = ((2 * k).choose (k + 1) * (k + 1)) * (k - 1) := by ring
      _ = ((2 * k).choose k * k) * (k - 1) := by rw [← h1]
      _ = (2 * k).choose k * (k * (k - 1)) := by ring
  have hcast : (((2 * k).choose (k + 2) * ((k + 1) * (k + 2)) : ℕ) : ℚ) =
      (((2 * k).choose k * (k * (k - 1)) : ℕ) : ℚ) := by exact_mod_cast hnat
  push_cast [Nat.cast_sub hk] at hcast; linarith

private lemma succ_mul_choose_succ_eq (m s : ℕ) :
    (s + 1) * (m + 1).choose (s + 1) = (m + 1) * m.choose s := by
  induction m generalizing s with
  | zero =>
    rcases s with _ | t
    · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
        mul_zero, mul_zero]
  | succ m ih =>
    rcases s with _ | t
    · simp
    · calc
        (t + 2) * (m + 2).choose (t + 2) =
            (t + 1) * (m + 1).choose (t + 1) + (m + 1).choose (t + 1) +
              (t + 2) * (m + 1).choose (t + 2) := by
          rw [show (m + 2).choose (t + 2) = (m + 1).choose (t + 1) + (m + 1).choose (t + 2) from
            Nat.choose_succ_succ (m + 1) (t + 1)]
          ring
        _ = (m + 1) * (m.choose t + m.choose (t + 1)) + (m + 1).choose (t + 1) := by
          rw [ih t, ih (t + 1)]; ring
        _ = (m + 2) * (m + 1).choose (t + 1) := by
          rw [← Nat.choose_succ_succ m t]; ring

private lemma mul_choose_pred_eq_sub_mul_choose (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    n * (n - 1).choose r = (n - r) * n.choose r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp only [Nat.add_sub_cancel]
  by_cases hle : s + 1 ≤ m + 1
  · have h1 : (m + 1) * (m + 1).choose (s + 1) =
        (m + 1) * m.choose (s + 1) + (s + 1) * (m + 1).choose (s + 1) := by
      rw [succ_mul_choose_succ_eq m s, Nat.choose_succ_succ m s]; ring
    have h2 : (m + 1 - (s + 1)) * (m + 1).choose (s + 1) + (s + 1) * (m + 1).choose (s + 1) =
        (m + 1) * (m + 1).choose (s + 1) := by rw [← Nat.add_mul, Nat.sub_add_cancel hle]
    omega
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < s + 1),
      Nat.choose_eq_zero_of_lt (by omega : m + 1 < s + 1), mul_zero, mul_zero]

private lemma two_mul_choose_pred_add_two_eq {k : ℕ} (hk : 2 ≤ k) :
    2 * (k + 1 : ℚ) * (k + 2) * ((2 * k - 1).choose (k + 2) : ℚ) =
      ((k : ℚ) - 1) * (k - 2) * ((2 * k).choose k : ℚ) := by
  have hm := mul_choose_pred_eq_sub_mul_choose (2 * k) (k + 2) (by omega) (by omega)
  rw [show 2 * k - (k + 2) = k - 2 by omega] at hm
  have hmQ : (2 * (k : ℚ)) * ((2 * k - 1).choose (k + 2) : ℚ) =
      ((k : ℚ) - 2) * ((2 * k).choose (k + 2) : ℚ) := by
    have hcast : (((2 * k) * (2 * k - 1).choose (k + 2) : ℕ) : ℚ) =
        (((k - 2) * (2 * k).choose (k + 2) : ℕ) : ℚ) := by exact_mod_cast hm
    push_cast [Nat.cast_sub hk] at hcast; exact hcast
  have hc2 := choose_two_mul_add_two_eq (by omega : 1 ≤ k)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (k : ℚ) ≠ 0)
  calc
    (k : ℚ) * (2 * (k + 1 : ℚ) * (k + 2) * ((2 * k - 1).choose (k + 2) : ℚ)) =
        ((2 * (k : ℚ)) * ((2 * k - 1).choose (k + 2) : ℚ)) * ((k + 1 : ℚ) * (k + 2)) := by ring
    _ = ((k : ℚ) - 2) * (((2 * k).choose (k + 2) : ℚ) * ((k + 1 : ℚ) * (k + 2))) := by
      rw [hmQ]; ring
    _ = (k : ℚ) * (((k : ℚ) - 1) * (k - 2) * ((2 * k).choose k : ℚ)) := by rw [hc2]; ring

section AlphaVars

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Moment expansion of `∑_{|A| = k + 2} (1 - m_A / C(k + 1, 2))^2` in terms of
`α = middleDensity k 𝒜` and `⟨v, u^2 (d^2 v)⟩` when `|α| = 2k` (`1 ≤ k`). -/
theorem sum_one_sub_subCountK_sq_eq {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k)
    (𝒜 : Finset (Finset α)) :
    ∑ A ∈ Finset.univ.powersetCard (k + 2),
        (1 - (subCountK k 𝒜 A : ℚ) / ((k + 1).choose 2 : ℚ)) ^ 2 =
      ((2 * k).choose (k + 2) : ℚ) -
        2 * (k.choose 2 : ℚ) * middleDensity k 𝒜 * ((2 * k).choose k : ℚ) /
          ((k + 1).choose 2 : ℚ) +
        (1 : ℚ) / (4 * ((k + 1).choose 2 : ℚ) ^ 2) *
          cubeInner (layerIndicator k 𝒜) ((upOp ^ 2) ((downOp ^ 2) (layerIndicator k 𝒜))) := by
  let C : ℚ := ((k + 1).choose 2 : ℚ)
  have hC_ne : C ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hexp : ∀ A ∈ (Finset.univ : Finset α).powersetCard (k + 2),
      (1 - (subCountK k 𝒜 A : ℚ) / C) ^ 2 = 1 - (2 / C) * (subCountK k 𝒜 A : ℚ) +
        (1 / (4 * C ^ 2)) * (4 * (subCountK k 𝒜 A : ℚ) ^ 2) := fun _ _ ↦ by field_simp; ring
  have hmom1 : (∑ A ∈ Finset.univ.powersetCard (k + 2), (subCountK k 𝒜 A : ℚ)) =
      (k.choose 2 : ℚ) * (middleDensity k 𝒜 * ((2 * k).choose k : ℚ)) := by
    rw [middleDensity_mul_choose, ← Nat.cast_sum, sum_subCountK_powersetCard hcard 𝒜, Nat.cast_mul]
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard, Finset.card_univ, hcard,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, four_mul_sum_subCountK_sq hcard 𝒜, hmom1]
  ring

/-- Normalized quadratic upper bound on
`∑_{|A| = k + 2} (1 - m_A / C(k + 1, 2))^2 / C(2k - 1, k + 2)` in terms of `middleDensity k 𝒜`
for an intersecting family on `|α| = 2k` (`3 ≤ k`). -/
theorem sum_one_sub_subCountK_sq_div_le_quadratic {k : ℕ} (hk : 3 ≤ k)
    (hcard : Fintype.card α = 2 * k) {𝒜 : Finset (Finset α)}
    (hInt : (𝒜 : Set (Finset α)).Intersecting) :
    (∑ A ∈ Finset.univ.powersetCard (k + 2),
        (1 - (subCountK k 𝒜 A : ℚ) / ((k + 1).choose 2 : ℚ)) ^ 2) /
      ((2 * k - 1).choose (k + 2) : ℚ) ≤
    (8 * (k + 2 : ℚ) * (2 * k - 1) * (middleDensity k 𝒜) ^ 2 -
        2 * (k + 2 : ℚ) * ((k : ℚ) ^ 2 + 5 * k - 2) * middleDensity k 𝒜 +
        2 * (k : ℚ) ^ 2 * (k + 1)) /
      ((k : ℚ) * (k + 1) * (k - 2)) := by
  let C0 : ℚ := ((2 * k).choose k : ℚ)
  let Ctop : ℚ := ((2 * k - 1).choose (k + 2) : ℚ)
  let d : ℚ := middleDensity k 𝒜
  have hC0_pos : 0 < C0 := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hCtop_pos : 0 < Ctop := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hspec := (div_le_iff₀ hC0_pos).mp (spectral_upper_bound (by omega : 1 ≤ k) hcard hInt)
  have hcoef_nonneg : (0 : ℚ) ≤ (1 : ℚ) / (4 * ((k + 1).choose 2 : ℚ) ^ 2) := by positivity
  have hsum_le : ∑ A ∈ Finset.univ.powersetCard (k + 2),
        (1 - (subCountK k 𝒜 A : ℚ) / ((k + 1).choose 2 : ℚ)) ^ 2 ≤
      ((2 * k).choose (k + 2) : ℚ) -
        2 * (k.choose 2 : ℚ) * d * C0 / ((k + 1).choose 2 : ℚ) +
        (1 : ℚ) / (4 * ((k + 1).choose 2 : ℚ) ^ 2) *
          ((d ^ 2 * (24 * (k + 2).choose 4 : ℚ) +
            (1 / 2 : ℚ) * d * (24 * (k + 1).choose 4 : ℚ) +
            ((1 / 2 : ℚ) * d - d ^ 2) * (24 * k.choose 4 : ℚ)) * C0) := by
    rw [sum_one_sub_subCountK_sq_eq (by omega) hcard 𝒜]
    linarith [mul_le_mul_of_nonneg_left hspec hcoef_nonneg]
  refine (div_le_div_of_nonneg_right hsum_le hCtop_pos.le).trans_eq ?_
  have hc4_2 := twenty_four_mul_choose_four (k + 2)
  have hc4_1 := twenty_four_mul_choose_four (k + 1)
  have hc4_0 := twenty_four_mul_choose_four k
  have hc2_k := choose_two_cast k
  have hc2_k1 : (((k + 1).choose 2 : ℚ)) = ((k : ℚ) + 1) * (k : ℚ) / 2 := by
    simpa [add_sub_cancel_right] using choose_two_cast (k + 1)
  push_cast at hc4_2 hc4_1
  dsimp [C0, Ctop, d]
  rw [hc4_2, hc4_1, hc4_0, hc2_k, hc2_k1]
  have hk_ge : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk_ne : (k : ℚ) ≠ 0 := by linarith
  have hk1_ne : (k : ℚ) + 1 ≠ 0 := by positivity
  have hk2_ne : (k : ℚ) + 2 ≠ 0 := by positivity
  have hkm1_ne : (k : ℚ) - 1 ≠ 0 := by linarith
  have hkm2_ne : (k : ℚ) - 2 ≠ 0 := by linarith
  have hC0_ne : ((2 * k).choose k : ℚ) ≠ 0 := ne_of_gt hC0_pos
  have hbin1' : ((2 * k).choose (k + 2) : ℚ) =
      (k : ℚ) * (k - 1) * ((2 * k).choose k : ℚ) / ((k + 1 : ℚ) * (k + 2)) :=
    (eq_div_iff (mul_ne_zero hk1_ne hk2_ne)).mpr (choose_two_mul_add_two_eq (by omega))
  have hbin2' : ((2 * k - 1).choose (k + 2) : ℚ) =
      ((k : ℚ) - 1) * (k - 2) * ((2 * k).choose k : ℚ) / (2 * (k + 1 : ℚ) * (k + 2)) := by
    rw [eq_div_iff (by positivity)]; linarith [two_mul_choose_pred_add_two_eq (by omega : 2 ≤ k)]
  rw [hbin1', hbin2']; field_simp; ring

/-- Counterexample on `Fin 6` (`k = 3`) showing that an intersecting temperate three-layer family
with `middleDensity 3 𝒜 = 0` (`𝒜 = [6]^{(4)} ∪ [6]^{(5)}`) violates both the unadjusted
missing-layer inequality `#(𝒜 ∩ [6]^{(5)}) - C(5, 5) ≤ #([6]^{(4)} \ 𝒜)` and the unadjusted
quadratic bound `∑_{|A| = 5} (1 - m_A / C(4, 2))^2 ≤ C(5, 5)`. -/
theorem exists_threeLayer_intermediate_bound_counterexample_fin_six :
    ∃ 𝒜 : Finset (Finset (Fin 6)),
      𝒜 ⊆ threeLayer (Fin 6) 3 ∧
        (𝒜 : Set (Finset (Fin 6))).Intersecting ∧
        IsTemperate 𝒜 ∧
        middleDensity 3 𝒜 = 0 ∧
        ¬((#(𝒜 ∩ Finset.univ.powersetCard 5) : ℤ) - ((2 * 3 - 1).choose 5 : ℤ) ≤
          (#(Finset.univ.powersetCard 4 \ 𝒜) : ℤ)) ∧
        ¬(∑ A ∈ Finset.univ.powersetCard 5,
            (1 - (subCountK 3 𝒜 A : ℚ) / ((3 + 1).choose 2 : ℚ)) ^ 2 ≤
          ((2 * 3 - 1).choose 5 : ℚ)) := by
  let 𝒜 : Finset (Finset (Fin 6)) := Finset.univ.powersetCard 4 ∪ Finset.univ.powersetCard 5
  have hmem : ∀ {A : Finset (Fin 6)}, A ∈ 𝒜 ↔ #A = 4 ∨ #A = 5 := fun {A} ↦ by simp [𝒜]
  have hEmpty3 : 𝒜 ∩ Finset.univ.powersetCard 3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro A hA
    obtain ⟨hA𝒜, hA3⟩ := Finset.mem_inter.mp hA
    have hc3 := (Finset.mem_powersetCard.mp hA3).2
    rcases hmem.mp hA𝒜 with hc4 | hc5 <;> omega
  have hc5 : #(Finset.univ.powersetCard 5 : Finset (Finset (Fin 6))) = 6 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hbin5 : (2 * 3 - 1).choose 5 = 1 := by decide
  refine ⟨𝒜, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA; rw [mem_threeLayer]
    exact (hmem.mp hA).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)
  · intro A hA B hB hdisj
    have hunion := Finset.card_union_of_disjoint hdisj
    have hle : #(A ∪ B) ≤ 6 := by simpa using (A ∪ B).card_le_univ
    rcases hmem.mp hA with hA4 | hA5 <;> rcases hmem.mp hB with hB4 | hB5 <;> omega
  · rw [isTemperate_def]; intro A hA
    rcases hmem.mp hA with hA4 | hA5
    · have hempty : 𝒜.filter (· ⊂ A) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro B hB hBA
        have hlt := Finset.card_lt_card hBA
        rcases hmem.mp hB with hB4 | hB5 <;> omega
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · have hsub : 𝒜.filter (· ⊂ A) ⊆ A.powersetCard 4 := fun B hB ↦ by
        obtain ⟨hB𝒜, hBA⟩ := Finset.mem_filter.mp hB
        have hlt := Finset.card_lt_card hBA
        refine Finset.mem_powersetCard.mpr ⟨hBA.subset, ?_⟩
        rcases hmem.mp hB𝒜 with hB4 | hB5 <;> omega
      calc
        #(𝒜.filter (· ⊂ A)) ≤ #(A.powersetCard 4) := Finset.card_le_card hsub
        _ = (#A).choose 4 := Finset.card_powersetCard 4 A
        _ = #A := by rw [hA5]; decide
  · rw [middleDensity, hEmpty3, Finset.card_empty, Nat.cast_zero, zero_div]
  · rw [Finset.inter_eq_right.mpr Finset.subset_union_right,
      Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left, hc5, hbin5, Finset.card_empty]
    norm_num
  · have hsub0 : ∀ A : Finset (Fin 6), subCountK 3 𝒜 A = 0 := fun A ↦ by
      rw [subCountK, hEmpty3, Finset.filter_empty, Finset.card_empty]
    simp_rw [hsub0, Nat.cast_zero, zero_div, sub_zero, one_pow]
    rw [Finset.sum_const, hc5, hbin5]; norm_num

/-- Exact factorized upper bound on the combined three-layer excess
`(α - 1/2) C(2k, k) + ∑_{|A| = k + 2} (1 - m_A / C(k + 1, 2))^2 - C(2k - 1, k + 2)` for an
intersecting family on `|α| = 2k` (`3 ≤ k`). -/
theorem middle_slack_add_sum_sq_sub_choose_le {k : ℕ} (hk : 3 ≤ k)
    (hcard : Fintype.card α = 2 * k) {𝒜 : Finset (Finset α)}
    (hInt : (𝒜 : Set (Finset α)).Intersecting) :
    ((middleDensity k 𝒜 - 1 / 2) * ((2 * k).choose k : ℚ)) +
        ∑ A ∈ Finset.univ.powersetCard (k + 2),
          (1 - (subCountK k 𝒜 A : ℚ) / ((k + 1).choose 2 : ℚ)) ^ 2 -
        ((2 * k - 1).choose (k + 2) : ℚ) ≤
      -((1 / 2 : ℚ) - middleDensity k 𝒜) *
        ((2 : ℚ) / (k + 1) +
          (4 * ((k : ℚ) - 1) * (2 * k - 1)) / ((k : ℚ) * (k + 1) ^ 2) *
            middleDensity k 𝒜) *
        ((2 * k).choose k : ℚ) := by
  have hCtop_pos : (0 : ℚ) < ((2 * k - 1).choose (k + 2) : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hquad := (div_le_iff₀ hCtop_pos).mp (sum_one_sub_subCountK_sq_div_le_quadratic hk hcard hInt)
  have hk_ge : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk_ne : (k : ℚ) ≠ 0 := by linarith
  have hk1_ne : (k : ℚ) + 1 ≠ 0 := by positivity
  have hk2_ne : (k : ℚ) + 2 ≠ 0 := by positivity
  have hkm2_ne : (k : ℚ) - 2 ≠ 0 := by linarith
  have hbin2' : ((2 * k - 1).choose (k + 2) : ℚ) =
      ((k : ℚ) - 1) * (k - 2) * ((2 * k).choose k : ℚ) / (2 * (k + 1 : ℚ) * (k + 2)) := by
    rw [eq_div_iff (by positivity)]; linarith [two_mul_choose_pred_add_two_eq (by omega : 2 ≤ k)]
  have hid : (middleDensity k 𝒜 - 1 / 2) * ((2 * k).choose k : ℚ) +
        (8 * (k + 2 : ℚ) * (2 * k - 1) * (middleDensity k 𝒜) ^ 2 -
            2 * (k + 2 : ℚ) * ((k : ℚ) ^ 2 + 5 * k - 2) * middleDensity k 𝒜 +
            2 * (k : ℚ) ^ 2 * (k + 1)) /
          ((k : ℚ) * (k + 1) * (k - 2)) * ((2 * k - 1).choose (k + 2) : ℚ) -
        ((2 * k - 1).choose (k + 2) : ℚ) =
      -((1 / 2 : ℚ) - middleDensity k 𝒜) *
        ((2 : ℚ) / (k + 1) +
          (4 * ((k : ℚ) - 1) * (2 * k - 1)) / ((k : ℚ) * (k + 1) ^ 2) *
            middleDensity k 𝒜) *
        ((2 * k).choose k : ℚ) := by
    rw [hbin2']; field_simp; ring
  linarith [hquad, hid]

private lemma card_sub_maxThreeLayerCard_eq {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card α = 2 * k) {𝒜 : Finset (Finset α)} (hSub : 𝒜 ⊆ threeLayer α k) :
    (#𝒜 : ℚ) - (maxThreeLayerCard k : ℚ) =
      (middleDensity k 𝒜 - 1 / 2) * ((2 * k).choose k : ℚ) +
        ((#(𝒜 ∩ Finset.univ.powersetCard (k + 2)) : ℚ) -
          (#(Finset.univ.powersetCard (k + 1) \ 𝒜) : ℚ)) -
        ((2 * k - 1).choose (k + 2) : ℚ) := by
  let L₀ := 𝒜 ∩ Finset.univ.powersetCard k
  let L₁ := 𝒜 ∩ Finset.univ.powersetCard (k + 1)
  let L₂ := 𝒜 ∩ Finset.univ.powersetCard (k + 2)
  have hdisj01 : Disjoint L₀ L₁ := Finset.disjoint_left.mpr fun _ h0 h1 ↦ by
    have hc0 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp h0).2).2
    have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp h1).2).2
    omega
  have hdisj012 : Disjoint (L₀ ∪ L₁) L₂ := Finset.disjoint_left.mpr fun _ h01 h2 ↦ by
    have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp h2).2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have hc0 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp h0).2).2; omega
    · have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp h1).2).2; omega
  have hunion : L₀ ∪ L₁ ∪ L₂ = 𝒜 := by
    ext A
    simp only [L₀, L₁, L₂, Finset.mem_union, Finset.mem_inter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    refine ⟨fun h ↦ ?_, fun hA ↦ ?_⟩
    · rcases h with (⟨hA, _⟩ | ⟨hA, _⟩) | ⟨hA, _⟩ <;> exact hA
    · rcases mem_threeLayer.mp (hSub hA) with hk0 | hk1 | hk2
      · exact Or.inl (Or.inl ⟨hA, hk0⟩)
      · exact Or.inl (Or.inr ⟨hA, hk1⟩)
      · exact Or.inr ⟨hA, hk2⟩
  have hcard𝒜 : #𝒜 = #L₀ + #L₁ + #L₂ := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01]
  have hL1_sdiff : #L₁ + #(Finset.univ.powersetCard (k + 1) \ 𝒜) = (2 * k).choose (k + 1) := by
    have hdisj : Disjoint L₁ (Finset.univ.powersetCard (k + 1) \ 𝒜) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hu : L₁ ∪ (Finset.univ.powersetCard (k + 1) \ 𝒜) = Finset.univ.powersetCard (k + 1) := by
      dsimp only [L₁]
      rw [Finset.union_comm, Finset.inter_comm, Finset.sdiff_union_inter]
    rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_powersetCard, Finset.card_univ,
      hcard]
  have hL1_Q : (#L₁ : ℚ) =
      ((2 * k).choose (k + 1) : ℚ) - (#(Finset.univ.powersetCard (k + 1) \ 𝒜) : ℚ) := by
    have hcast : ((#L₁ + #(Finset.univ.powersetCard (k + 1) \ 𝒜) : ℕ) : ℚ) =
        ((2 * k).choose (k + 1) : ℚ) := by exact_mod_cast hL1_sdiff
    push_cast at hcast; linarith
  rw [hcard𝒜, Nat.cast_add, Nat.cast_add, cast_maxThreeLayerCard hk,
    ← middleDensity_mul_choose k 𝒜, hL1_Q]
  ring

private lemma excess_factor_pos {k : ℕ} (hk : 3 ≤ k) (𝒜 : Finset (Finset α)) :
    0 < ((2 : ℚ) / (k + 1) +
        (4 * ((k : ℚ) - 1) * (2 * k - 1)) / ((k : ℚ) * (k + 1) ^ 2) *
          middleDensity k 𝒜) *
      ((2 * k).choose k : ℚ) := by
  have hC0_pos : (0 : ℚ) < ((2 * k).choose k : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hk_ge : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have h2_num : (0 : ℚ) ≤ 4 * ((k : ℚ) - 1) * (2 * k - 1) := by nlinarith
  have h2_den : (0 : ℚ) < (k : ℚ) * (k + 1) ^ 2 := by positivity
  exact mul_pos (add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (div_nonneg h2_num h2_den.le) (middleDensity_nonneg k 𝒜))) hC0_pos

/-- Every intersecting temperate family `𝒜 ⊆ [2k]^{(k)} ∪ [2k]^{(k+1)} ∪ [2k]^{(k+2)}` on a
ground set of size `2k` (`3 ≤ k`) has cardinality at most `maxThreeLayerCard k`. -/
theorem card_le_maxThreeLayerCard_of_three_le {k : ℕ} (hk : 3 ≤ k)
    (hcard : Fintype.card α = 2 * k) {𝒜 : Finset (Finset α)}
    (hSub : 𝒜 ⊆ threeLayer α k) (hInt : (𝒜 : Set (Finset α)).Intersecting)
    (hTemp : IsTemperate 𝒜) :
    #𝒜 ≤ maxThreeLayerCard k := by
  have hdiff := card_sub_maxThreeLayerCard_eq (by omega) hcard hSub
  have hsq := card_top_sub_missing_le_sum_sq hk hcard hSub hTemp
  have hexcess := middle_slack_add_sum_sq_sub_choose_le hk hcard hInt
  have hprod := mul_nonneg (sub_nonneg.mpr (middleDensity_le_half hcard hInt))
    (excess_factor_pos hk 𝒜).le
  have hleQ : (#𝒜 : ℚ) ≤ (maxThreeLayerCard k : ℚ) := by linarith
  exact_mod_cast hleQ

/-- Structural equality conditions at `#𝒜 = maxThreeLayerCard k` (`3 ≤ k`): `𝒜` contains half of
the `k`-sets, all `(k + 1)`-sets, `C(2k - 1, k + 2)` of the `(k + 2)`-sets, and no `(k + 2)`-set
in `𝒜` contains any `k`-set in `𝒜`. -/
theorem eq_conditions_of_card_eq_maxThreeLayerCard_of_three_le {k : ℕ} (hk : 3 ≤ k)
    (hcard : Fintype.card α = 2 * k) {𝒜 : Finset (Finset α)}
    (hSub : 𝒜 ⊆ threeLayer α k) (hInt : (𝒜 : Set (Finset α)).Intersecting)
    (hTemp : IsTemperate 𝒜) (hEq : #𝒜 = maxThreeLayerCard k) :
    2 * #(𝒜 ∩ Finset.univ.powersetCard k) = (2 * k).choose k ∧
      Finset.univ.powersetCard (k + 1) ⊆ 𝒜 ∧
      #(𝒜 ∩ Finset.univ.powersetCard (k + 2)) = (2 * k - 1).choose (k + 2) ∧
      ∀ A ∈ 𝒜 ∩ Finset.univ.powersetCard (k + 2),
        ∀ C ∈ 𝒜 ∩ Finset.univ.powersetCard k, ¬(C ⊆ A) := by
  have hdiff := card_sub_maxThreeLayerCard_eq (by omega) hcard hSub
  rw [hEq, sub_self] at hdiff
  have hsq := card_top_sub_missing_le_sum_sq hk hcard hSub hTemp
  have hexcess := middle_slack_add_sum_sq_sub_choose_le hk hcard hInt
  have hfac_pos := excess_factor_pos hk 𝒜
  have hprod_nonneg := mul_nonneg (sub_nonneg.mpr (middleDensity_le_half hcard hInt)) hfac_pos.le
  have hprod_zero : ((1 / 2 : ℚ) - middleDensity k 𝒜) *
      (((2 : ℚ) / (k + 1) +
        (4 * ((k : ℚ) - 1) * (2 * k - 1)) / ((k : ℚ) * (k + 1) ^ 2) *
          middleDensity k 𝒜) * ((2 * k).choose k : ℚ)) = 0 := by linarith
  have hslack_zero : (1 / 2 : ℚ) - middleDensity k 𝒜 = 0 :=
    (mul_eq_zero.mp hprod_zero).resolve_right (ne_of_gt hfac_pos)
  have hd_half : middleDensity k 𝒜 = 1 / 2 := by linarith
  have hL0_eq : 2 * #(𝒜 ∩ Finset.univ.powersetCard k) = (2 * k).choose k := by
    have hmul := middleDensity_mul_choose k 𝒜
    rw [hd_half] at hmul
    exact_mod_cast (by linarith :
      (2 : ℚ) * (#(𝒜 ∩ Finset.univ.powersetCard k) : ℚ) = ((2 * k).choose k : ℚ))
  have hsq_eq : (#(𝒜 ∩ Finset.univ.powersetCard (k + 2)) : ℚ) -
      (#(Finset.univ.powersetCard (k + 1) \ 𝒜) : ℚ) =
      ∑ A ∈ Finset.univ.powersetCard (k + 2),
        (1 - (subCountK k 𝒜 A : ℚ) / ((k + 1).choose 2 : ℚ)) ^ 2 := by
    linarith [hdiff, hsq, hexcess, hslack_zero]
  obtain ⟨hm_zero, hL1_sub⟩ :=
    eq_zero_of_card_top_sub_missing_eq_sum_sq hk hcard hSub hTemp hsq_eq
  have hL2_eq : #(𝒜 ∩ Finset.univ.powersetCard (k + 2)) = (2 * k - 1).choose (k + 2) := by
    rw [hd_half, sub_self, zero_mul, zero_add,
      Finset.sdiff_eq_empty_iff_subset.mpr hL1_sub, Finset.card_empty, Nat.cast_zero,
      sub_zero] at hdiff
    exact_mod_cast (by linarith :
      (#(𝒜 ∩ Finset.univ.powersetCard (k + 2)) : ℚ) = ((2 * k - 1).choose (k + 2) : ℚ))
  refine ⟨hL0_eq, hL1_sub, hL2_eq, fun A hA C hC hCA ↦ ?_⟩
  have hpos : 0 < subCountK k 𝒜 A := Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hCA⟩⟩
  have hz := hm_zero A hA
  omega

end AlphaVars

end QuadraticAndMainBound

end Papers.arxiv_2609_24747
