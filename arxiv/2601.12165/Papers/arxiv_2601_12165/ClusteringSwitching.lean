module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v1), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.ClusteringSubBlock

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Suffix-Swap Switching Lemma (`difference of products norms`, Lemma 4.5)

Formalization of Lemma 4.5 (`FQHS_as_MPS_Arxiv.tex`, lines 1896--1978) and its source-index audit:
- `abs_norm_sq_cylBlockWavefnAB_mul_sub_le`: repaired Lemma 4.5 (`difference of products norms`)
  for `‖Ψ_{[n, m)}^{(AB)}‖² ‖Ψ_{[0, N)}^{(AB)}‖² - ‖Ψ_{[n, N)}^{(AB)}‖² ‖Ψ_{[0, m)}^{(AB)}‖²`,
  together with `abs_norm_sq_cylBlockWavefnAB_mul_sub_paper_le` recovering the paper's
  subexponential factor `exp(2 π √(2 d_{AB} / 3))` a fortiori.
- `erratum_lemma45_literal_indices_fail`: disproof of the literal `(m+1, N)` / `(1, n-1)` (`L1899`)
  and `(m+1, N)` / `(1, n)` (`L2001`) indices when `n < m`.

## Formalization Notes

1. In `eq:difference of products norms` (`L1899`) and Proposition 4.6 (`L2001`), the display
   formulas write `b(m+1, N)` and `b(1, n-1)` (or `b(1, n)`), whereas the suffix swap in Figure 3
   (`Switching.pdf`, `L1932`--`L1934`) and single-observable renewal conditioning produce
   `b(n+1, N)` (`[n, N)`) and `b(1, m)` (`[0, m)`). Proved false for the literal indices in
   `erratum_lemma45_literal_indices_fail` and repaired in `abs_norm_sq_cylBlockWavefnAB_mul_sub_le`.
2. On `L1974`--`L1976`, the proof bounds the number of ordered compositions `T_1 + ⋯ + T_r = m-n+1`
   by the unordered partition bound `p(m - n + 1)`. Using `sum_disjoint_boundary_pairs_le` from
   `ClusteringSubBlock.lean` (`3 * exp(-6/5) ≤ 1`), we obtain contraction `≤ 1` with no
   subexponential loss at all.
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

/-! ### 1. Suffix-Swap Cancellation and Repaired Lemma 4.5 -/

section Lemma45Proof

private def hasCommon1 {M₁ M₂ : ℕ} (n : ℕ) (p : Segmentation M₁ × Segmentation M₂) (a : ℕ) :
    Prop :=
  p.1.hasBoundaryAt (a - n) ∧ p.2.hasBoundaryAt a

private instance instDecidableHasCommon1 {M₁ M₂ : ℕ} (n : ℕ)
    (p : Segmentation M₁ × Segmentation M₂) (a : ℕ) : Decidable (hasCommon1 n p a) := by
  unfold hasCommon1; infer_instance

/-- Common-boundary cancellation via suffix swap at the smallest common renewal `a ∈ [n, m]`. -/
private lemma common_boundary_sums_eq {q N n m l : ℕ} (hq : 1 ≤ q) (hl : 0 < l)
    (hnm : n ≤ m) (hmN : m < N) (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) (I : Finset ℕ) :
    let T (u v : ℕ) (hv : v ≤ N) :=
      Finset.univ.filter (isTruncSeg q (voidSegment b u v hv) (subMonomerSet I u v) l)
    ∑ p ∈ (T n m hmN.le ×ˢ T 0 N le_rfl).filter
        (fun p ↦ ∃ a ∈ Finset.Icc n m, hasCommon1 n p a),
        ‖cylSegWavefn q γ (voidSegment b n m hmN.le) p.1‖ ^ 2 *
          ‖cylSegWavefn q γ (voidSegment b 0 N le_rfl) p.2‖ ^ 2 =
      ∑ p ∈ (T n N le_rfl ×ˢ T 0 m hmN.le).filter
          (fun p ↦ ∃ a ∈ Finset.Icc n m, hasCommon1 n p a),
        ‖cylSegWavefn q γ (voidSegment b n N le_rfl) p.1‖ ^ 2 *
          ‖cylSegWavefn q γ (voidSegment b 0 m hmN.le) p.2‖ ^ 2 := by
  intro T
  let F₁ (a : ℕ) := (T n m hmN.le ×ˢ T 0 N le_rfl).filter
    (fun p ↦ a ∈ Finset.Icc n m ∧ hasCommon1 n p a ∧ ∀ a' ∈ Finset.Ico n a, ¬ hasCommon1 n p a')
  let F₂ (a : ℕ) := (T n N le_rfl ×ˢ T 0 m hmN.le).filter
    (fun p ↦ a ∈ Finset.Icc n m ∧ hasCommon1 n p a ∧ ∀ a' ∈ Finset.Ico n a, ¬ hasCommon1 n p a')
  have hpart : ∀ {M₁ M₂ : ℕ} (S₀ : Finset (Segmentation M₁ × Segmentation M₂)),
      S₀.filter (fun p ↦ ∃ a ∈ Finset.Icc n m, hasCommon1 n p a) =
        (Finset.Icc n m).biUnion (fun a ↦ S₀.filter
          (fun p ↦ a ∈ Finset.Icc n m ∧ hasCommon1 n p a ∧
            ∀ a' ∈ Finset.Ico n a, ¬ hasCommon1 n p a')) := by
    intro M₁ M₂ S₀; ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    refine ⟨fun ⟨hpS, hex⟩ ↦ ?_, fun ⟨a, ha, _, ha_in, hca, _⟩ ↦ ⟨by assumption, a, ha, hca⟩⟩
    let C := (Finset.Icc n m).filter (hasCommon1 n p)
    have hne : C.Nonempty := by obtain ⟨a, ha, hc⟩ := hex; exact ⟨a, Finset.mem_filter.mpr ⟨ha, hc⟩⟩
    let a₀ := C.min' hne
    obtain ⟨ha₀_icc, ha₀_c⟩ := Finset.mem_filter.mp (Finset.min'_mem C hne)
    refine ⟨a₀, ha₀_icc, hpS, ha₀_icc, ha₀_c, fun a' ha' hca' ↦ ?_⟩
    obtain ⟨hna', ha'lt⟩ := Finset.mem_Ico.mp ha'
    have ha'_mem : a' ∈ C := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hna', ha'lt.le.trans (Finset.mem_Icc.mp ha₀_icc).2⟩, hca'⟩
    exact not_le.mpr ha'lt (Finset.min'_le C a' ha'_mem)
  have hdisj : ∀ {M₁ M₂ : ℕ} (S₀ : Finset (Segmentation M₁ × Segmentation M₂)),
      Set.PairwiseDisjoint (Finset.Icc n m : Set ℕ) (fun a ↦ S₀.filter
        (fun p ↦ a ∈ Finset.Icc n m ∧ hasCommon1 n p a ∧
          ∀ a' ∈ Finset.Ico n a, ¬ hasCommon1 n p a')) := by
    intro M₁ M₂ S₀ a₁ _ a₂ _ hne s hs₁ hs₂ p hp
    obtain ⟨_, _, hc₁, hmin₁⟩ := Finset.mem_filter.mp (hs₁ hp)
    obtain ⟨_, _, hc₂, hmin₂⟩ := Finset.mem_filter.mp (hs₂ hp)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hc₁ (hmin₂ a₁ (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp
        (Finset.mem_filter.mp (hs₁ hp)).2.1).1, hlt⟩))
    · exact absurd hc₂ (hmin₁ a₂ (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp
        (Finset.mem_filter.mp (hs₂ hp)).2.1).1, hgt⟩))
  rw [hpart, Finset.sum_biUnion (hdisj _), hpart, Finset.sum_biUnion (hdisj _)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  obtain ⟨hna, ham⟩ := Finset.mem_Icc.mp ha
  let Q := ((T n a (ham.trans hmN.le) ×ˢ T a m hmN.le) ×ˢ
      (T 0 a (ham.trans hmN.le) ×ˢ T a N le_rfl)).filter
    (fun q4 ↦ ∀ a' ∈ Finset.Ico n a, ¬ (q4.1.1.hasBoundaryAt (a' - n) ∧ q4.2.1.hasBoundaryAt a'))
  have hQ₁ : ∑ p ∈ F₁ a,
        ‖cylSegWavefn q γ (voidSegment b n m hmN.le) p.1‖ ^ 2 *
          ‖cylSegWavefn q γ (voidSegment b 0 N le_rfl) p.2‖ ^ 2 =
      ∑ q4 ∈ Q,
        (‖cylSegWavefn q γ (voidSegment b n a (ham.trans hmN.le)) q4.1.1‖ ^ 2 *
          ‖cylSegWavefn q γ (voidSegment b a m hmN.le) q4.1.2‖ ^ 2) *
        (‖cylSegWavefn q γ (voidSegment b 0 a (ham.trans hmN.le)) q4.2.1‖ ^ 2 *
          ‖cylSegWavefn q γ (voidSegment b a N le_rfl) q4.2.2‖ ^ 2) := by
    symm
    refine Finset.sum_bij
      (fun q4 _ ↦ (((q4.1.1.append q4.1.2).cast (by omega)),
        ((q4.2.1.append q4.2.2).cast (by omega))))
      (fun q4 hq4 ↦ by
        obtain ⟨hq_prod, hmin⟩ := Finset.mem_filter.mp hq4
        obtain ⟨h12, h34⟩ := Finset.mem_product.mp hq_prod
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp h12
        obtain ⟨h3, h4⟩ := Finset.mem_product.mp h34
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (isTruncSeg_voidSegment_append_iff hl hna ham hmN.le b I q4.1.1 q4.1.2).mpr
              ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (isTruncSeg_voidSegment_append_iff hl (Nat.zero_le a) (ham.trans hmN.le) le_rfl
              b I q4.2.1 q4.2.2).mpr
              ⟨(Finset.mem_filter.mp h3).2, (Finset.mem_filter.mp h4).2⟩⟩⟩,
          ha, ⟨?_, ?_⟩, fun a' ha' hca' ↦ hmin a' ha' ?_⟩
        · rw [Segmentation.hasBoundaryAt_cast,
            Segmentation.hasBoundaryAt_append_le _ _ le_rfl]; exact q4.1.1.hasBoundaryAt_self
        · rw [Segmentation.hasBoundaryAt_cast,
            Segmentation.hasBoundaryAt_append_le _ _ (by omega)]
          simpa using q4.2.1.hasBoundaryAt_self
        · obtain ⟨hc1, hc2⟩ := hca'
          have ha'lt := (Finset.mem_Ico.mp ha').2
          rw [Segmentation.hasBoundaryAt_cast,
            Segmentation.hasBoundaryAt_append_le _ _ (by omega)] at hc1
          rw [Segmentation.hasBoundaryAt_cast,
            Segmentation.hasBoundaryAt_append_le _ _ (by omega)] at hc2
          exact ⟨hc1, hc2⟩)
      (fun x₁ _ x₂ _ heq ↦ by
        obtain ⟨e1, e2⟩ := Prod.mk.inj heq
        have p12 := Segmentation.append_injective
          (Segmentation.ext (by simpa using congrArg Segmentation.parts e1))
        have p34 := Segmentation.append_injective
          (Segmentation.ext (by simpa using congrArg Segmentation.parts e2))
        exact Prod.ext p12 p34)
      (fun p hp ↦ by
        obtain ⟨hpT, _, ⟨hc1, hc2⟩, hmin⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1T, hp2T⟩ := Finset.mem_product.mp hpT
        obtain ⟨_, n₁, n₂', hn_parts⟩ := hc1
        obtain ⟨_, m₁', m₂', hm_parts⟩ := hc2
        let n₂ : Segmentation (m - a) := n₂'.cast (by omega)
        let m₁ : Segmentation (a - 0) := m₁'.cast (by omega)
        let m₂ : Segmentation (N - a) := m₂'.cast (by omega)
        have hp1_eq : p.1 = (n₁.append n₂).cast (by omega) :=
          Segmentation.ext (by simpa [n₂] using hn_parts)
        have hp2_eq : p.2 = (m₁.append m₂).cast (by omega) :=
          Segmentation.ext (by simpa [m₁, m₂] using hm_parts)
        have ht1 := (Finset.mem_filter.mp hp1T).2; rw [hp1_eq] at ht1
        obtain ⟨ht_n1, ht_n2⟩ :=
          (isTruncSeg_voidSegment_append_iff hl hna ham hmN.le b I n₁ n₂).mp ht1
        have ht2 := (Finset.mem_filter.mp hp2T).2; rw [hp2_eq] at ht2
        obtain ⟨ht_m1, ht_m2⟩ := (isTruncSeg_voidSegment_append_iff hl (Nat.zero_le a)
          (ham.trans hmN.le) le_rfl b I m₁ m₂).mp ht2
        refine ⟨((n₁, n₂), (m₁, m₂)), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_n1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_n2⟩⟩,
             Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_m1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_m2⟩⟩⟩,
           fun a' ha' ⟨hb1, hb2⟩ ↦ hmin a' ha' ?_⟩,
          Prod.ext hp1_eq.symm hp2_eq.symm⟩
        have ha'lt := (Finset.mem_Ico.mp ha').2
        refine ⟨?_, ?_⟩
        · rw [hp1_eq, Segmentation.hasBoundaryAt_cast,
            Segmentation.hasBoundaryAt_append_le _ _ (by omega)]; exact hb1
        · rw [hp2_eq, Segmentation.hasBoundaryAt_cast,
            Segmentation.hasBoundaryAt_append_le _ _ (by omega)]; exact hb2)
      fun q4 _ ↦ by
        rw [norm_sq_cylSegWavefn_voidSegment_append hq hna ham hmN.le γ b q4.1.1 q4.1.2,
          norm_sq_cylSegWavefn_voidSegment_append hq (Nat.zero_le a) (ham.trans hmN.le) le_rfl
            γ b q4.2.1 q4.2.2]
  have hQ₂ : ∑ p ∈ F₂ a,
        ‖cylSegWavefn q γ (voidSegment b n N le_rfl) p.1‖ ^ 2 *
          ‖cylSegWavefn q γ (voidSegment b 0 m hmN.le) p.2‖ ^ 2 =
      ∑ q4 ∈ Q,
        (‖cylSegWavefn q γ (voidSegment b n a (ham.trans hmN.le)) q4.1.1‖ ^ 2 *
          ‖cylSegWavefn q γ (voidSegment b a N le_rfl) q4.2.2‖ ^ 2) *
        (‖cylSegWavefn q γ (voidSegment b 0 a (ham.trans hmN.le)) q4.2.1‖ ^ 2 *
          ‖cylSegWavefn q γ (voidSegment b a m hmN.le) q4.1.2‖ ^ 2) := by
    symm
    refine Finset.sum_bij
      (fun q4 _ ↦ (((q4.1.1.append q4.2.2).cast (by omega)),
        ((q4.2.1.append q4.1.2).cast (by omega))))
      (fun q4 hq4 ↦ by
        obtain ⟨hq_prod, hmin⟩ := Finset.mem_filter.mp hq4
        obtain ⟨h12, h34⟩ := Finset.mem_product.mp hq_prod
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp h12
        obtain ⟨h3, h4⟩ := Finset.mem_product.mp h34
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (isTruncSeg_voidSegment_append_iff hl hna (ham.trans hmN.le) le_rfl
              b I q4.1.1 q4.2.2).mpr
              ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h4).2⟩⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (isTruncSeg_voidSegment_append_iff hl (Nat.zero_le a) ham hmN.le
              b I q4.2.1 q4.1.2).mpr
              ⟨(Finset.mem_filter.mp h3).2, (Finset.mem_filter.mp h2).2⟩⟩⟩,
          ha, ⟨?_, ?_⟩, fun a' ha' hca' ↦ hmin a' ha' ?_⟩
        · rw [Segmentation.hasBoundaryAt_cast,
            Segmentation.hasBoundaryAt_append_le _ _ le_rfl]; exact q4.1.1.hasBoundaryAt_self
        · rw [Segmentation.hasBoundaryAt_cast,
            Segmentation.hasBoundaryAt_append_le _ _ (by omega)]
          simpa using q4.2.1.hasBoundaryAt_self
        · obtain ⟨hc1, hc2⟩ := hca'
          have ha'lt := (Finset.mem_Ico.mp ha').2
          rw [Segmentation.hasBoundaryAt_cast,
            Segmentation.hasBoundaryAt_append_le _ _ (by omega)] at hc1
          rw [Segmentation.hasBoundaryAt_cast,
            Segmentation.hasBoundaryAt_append_le _ _ (by omega)] at hc2
          exact ⟨hc1, hc2⟩)
      (fun x₁ _ x₂ _ heq ↦ by
        obtain ⟨e1, e2⟩ := Prod.mk.inj heq
        obtain ⟨e11, e22⟩ := Prod.mk.inj (Segmentation.append_injective
          (Segmentation.ext (by simpa using congrArg Segmentation.parts e1)))
        obtain ⟨e21, e12⟩ := Prod.mk.inj (Segmentation.append_injective
          (Segmentation.ext (by simpa using congrArg Segmentation.parts e2)))
        exact Prod.ext (Prod.ext e11 e12) (Prod.ext e21 e22))
      (fun p hp ↦ by
        obtain ⟨hpT, _, ⟨hc1, hc2⟩, hmin⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1T, hp2T⟩ := Finset.mem_product.mp hpT
        obtain ⟨_, n₁, m₂', hr_parts⟩ := hc1
        obtain ⟨_, m₁', n₂', hl_parts⟩ := hc2
        let m₂ : Segmentation (N - a) := m₂'.cast (by omega)
        let m₁ : Segmentation (a - 0) := m₁'.cast (by omega)
        let n₂ : Segmentation (m - a) := n₂'.cast (by omega)
        have hp1_eq : p.1 = (n₁.append m₂).cast (by omega) :=
          Segmentation.ext (by simpa [m₂] using hr_parts)
        have hp2_eq : p.2 = (m₁.append n₂).cast (by omega) :=
          Segmentation.ext (by simpa [m₁, n₂] using hl_parts)
        have ht1 := (Finset.mem_filter.mp hp1T).2; rw [hp1_eq] at ht1
        obtain ⟨ht_n1, ht_m2⟩ := (isTruncSeg_voidSegment_append_iff hl hna (ham.trans hmN.le)
          le_rfl b I n₁ m₂).mp ht1
        have ht2 := (Finset.mem_filter.mp hp2T).2; rw [hp2_eq] at ht2
        obtain ⟨ht_m1, ht_n2⟩ := (isTruncSeg_voidSegment_append_iff hl (Nat.zero_le a) ham
          hmN.le b I m₁ n₂).mp ht2
        refine ⟨((n₁, n₂), (m₁, m₂)), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_n1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_n2⟩⟩,
             Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_m1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_m2⟩⟩⟩,
           fun a' ha' ⟨hb1, hb2⟩ ↦ hmin a' ha' ?_⟩,
          Prod.ext hp1_eq.symm hp2_eq.symm⟩
        have ha'lt := (Finset.mem_Ico.mp ha').2
        refine ⟨?_, ?_⟩
        · rw [hp1_eq, Segmentation.hasBoundaryAt_cast,
            Segmentation.hasBoundaryAt_append_le _ _ (by omega)]; exact hb1
        · rw [hp2_eq, Segmentation.hasBoundaryAt_cast,
            Segmentation.hasBoundaryAt_append_le _ _ (by omega)]; exact hb2)
      fun q4 _ ↦ by
        rw [norm_sq_cylSegWavefn_voidSegment_append hq hna (ham.trans hmN.le) le_rfl
            γ b q4.1.1 q4.2.2,
          norm_sq_cylSegWavefn_voidSegment_append hq (Nat.zero_le a) ham hmN.le
            γ b q4.2.1 q4.1.2]
  rw [hQ₁, hQ₂]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Extracting the last boundary `u < k` (`k - u ≤ l`) and first boundary `v > k` (`v - k ≤ l`)
around a non-boundary monomer `k` of a truncated segmentation `s`. -/
private lemma locate_nonBoundary_bounds {q N α β l k : ℕ} (hq : 1 ≤ q) (hβ : β ≤ N)
    (b : OrdPartition N) {I : Finset ℕ}
    (hk_lo : α < k) (hk_hi : k < β)
    {s : Segmentation (β - α)}
    (htrunc : isTruncSeg q (voidSegment b α β hβ) (subMonomerSet I α β) l s)
    (hnb : ¬ s.hasBoundaryAt (k - α)) :
    let sp := (s.locateMonomer (show k - α < β - α by omega)).1
    sp.M₁ < k - α ∧ k - α < sp.M₁ + sp.M₂ ∧
      (k - 1 ∈ I → k - (α + sp.M₁) ≤ l) ∧
      (k ∈ I → α + sp.M₁ + sp.M₂ - k ≤ l) := by
  intro sp
  have hk_lt : k - α < β - α := by omega
  have hto : sp.toSeg = s := (s.locateMonomer hk_lt).2
  have hne : sp.M₁ ≠ k - α := fun heq ↦
    hnb (hto ▸ (sp.hasBoundaryAt_toSeg_iff hk_lt).mpr heq)
  have hM₁_lt : sp.M₁ < k - α := lt_of_le_of_ne sp.le_idx hne
  have hs_pos : 1 ≤ sp.M₂ := sp.M₂_pos
  have hs_idx : k - α < sp.M₁ + sp.M₂ := sp.idx_lt
  have hs_sum : sp.M₁ + sp.M₂ + sp.M₃ = β - α := sp.sum_eq
  refine ⟨hM₁_lt, hs_idx, fun hk1I ↦ ?_, fun hkI ↦ ?_⟩
  · have hm_mem : k - 1 - α ∈ subMonomerSet I α β :=
      mem_subMonomerSet_iff.mpr ⟨by omega, by rwa [Nat.add_sub_of_le (by omega)]⟩
    have hact := htrunc (k - 1 - α) hm_mem
    let sp' : MonomerSplit (β - α) (k - 1 - α) :=
      { M₁ := sp.M₁, M₂ := sp.M₂, M₃ := sp.M₃, sum_eq := hs_sum, M₂_pos := hs_pos,
        le_idx := by omega, idx_lt := by omega, leftSeg := sp.leftSeg, rightSeg := sp.rightSeg }
    have hsp'_to : sp'.toSeg = s := hto
    rw [← hsp'_to, monomerActiveLen_toSeg q (by omega) _ sp'] at hact
    dsimp only [sp'] at hact
    rw [irredSegLen_voidSegment q _ (by omega) (by omega)] at hact
    have hstep := elemBound_add_mul_le q (voidSegment b α β hβ)
      (show sp.M₁ + 1 ≤ sp.M₁ + sp.M₂ by omega) (by omega)
    have hmul : sp.M₂ - 1 ≤ q * (sp.M₁ + sp.M₂ - (sp.M₁ + 1)) := by
      have heq : sp.M₁ + sp.M₂ - (sp.M₁ + 1) = sp.M₂ - 1 := by omega
      rw [heq]; exact Nat.le_mul_of_pos_left _ hq
    omega
  · have hm_mem : k - α ∈ subMonomerSet I α β :=
      mem_subMonomerSet_iff.mpr ⟨by omega, by rwa [Nat.add_sub_of_le hk_lo.le]⟩
    have hact := htrunc (k - α) hm_mem
    rw [← hto, monomerActiveLen_toSeg q hk_lt _ sp,
      irredSegLen_voidSegment q _ (by omega) (by omega)] at hact
    have hstep := elemBound_add_mul_le q (voidSegment b α β hβ)
      (show sp.M₁ + 1 ≤ sp.M₁ + sp.M₂ by omega) (by omega)
    have hmul : sp.M₂ - 1 ≤ q * (sp.M₁ + sp.M₂ - (sp.M₁ + 1)) := by
      have heq : sp.M₁ + sp.M₂ - (sp.M₁ + 1) = sp.M₂ - 1 := by omega
      rw [heq]; exact Nat.le_mul_of_pos_left _ hq
    omega

/-- Side-1 remainder bound (`C(N, M) = ∅`) in Lemma 4.5 (`0 < n ≤ m < N`). -/
private lemma side1_no_common_sum_le {q N n m l : ℕ} (hq : 1 ≤ q) (hl : 1 ≤ l)
    (hn0 : 0 < n) (hnm : n ≤ m) (hmN : m < N)
    {γ : ℝ} [Fact (0 < γ)] (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N)
    {I : Finset ℕ} (hnI : n - 1 ∈ I) (hmI : m ∈ I) :
    let T (u v : ℕ) (hv : v ≤ N) :=
      Finset.univ.filter (isTruncSeg q (voidSegment b u v hv) (subMonomerSet I u v) l)
    ∑ p ∈ (T n m hmN.le ×ˢ T 0 N le_rfl).filter
        (fun p ↦ ¬ ∃ a ∈ Finset.Icc n m, hasCommon1 n p a),
        ‖cylSegWavefn q γ (voidSegment b n m hmN.le) p.1‖ ^ 2 *
          ‖cylSegWavefn q γ (voidSegment b 0 N le_rfl) p.2‖ ^ 2 ≤
      (l : ℝ) ^ 2 *
        Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) *
        ‖cylWavefn q γ b‖ ^ 2 := by
  intro T
  let R₁ := (T n m hmN.le ×ˢ T 0 N le_rfl).filter
    (fun p ↦ ¬ ∃ a ∈ Finset.Icc n m, hasCommon1 n p a)
  rcases eq_or_lt_of_le hnm with rfl | hnm_lt
  · -- Degenerate gap `n = m`: `p.1` is empty, `p.2` has `¬ p.2.hasBoundaryAt n`.
    let dom_uv := Finset.Ico (n - l) n ×ˢ Finset.Ioc n (min N (n + l))
    let fib (uv : ℕ × ℕ) := R₁.filter fun p ↦
      let sp := (p.2.locateMonomer (show n - 0 < N - 0 by omega)).1
      sp.M₁ = uv.1 ∧ sp.M₁ + sp.M₂ = uv.2
    have hpart : ∑ p ∈ R₁,
          ‖cylSegWavefn q γ (voidSegment b n n hmN.le) p.1‖ ^ 2 *
            ‖cylSegWavefn q γ (voidSegment b 0 N le_rfl) p.2‖ ^ 2 =
        ∑ uv ∈ dom_uv, ∑ p ∈ fib uv,
          ‖cylSegWavefn q γ (voidSegment b n n hmN.le) p.1‖ ^ 2 *
            ‖cylSegWavefn q γ (voidSegment b 0 N le_rfl) p.2‖ ^ 2 := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p; simp only [Finset.mem_biUnion, dom_uv, fib, Finset.mem_filter, Prod.exists,
          Finset.mem_product, Finset.mem_Ico, Finset.mem_Ioc]
        refine ⟨fun hp ↦ ?_, fun ⟨_, _, _, hp, _, _⟩ ↦ hp⟩
        obtain ⟨hpT, hnc⟩ := Finset.mem_filter.mp hp
        have hnb_n : ¬ p.2.hasBoundaryAt n := fun hb2 ↦
          hnc ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩,
            (congrArg p.1.hasBoundaryAt (Nat.sub_self n).symm).mp p.1.hasBoundaryAt_zero, hb2⟩
        have hloc := locate_nonBoundary_bounds hq le_rfl b hn0 hmN
          (Finset.mem_filter.mp (Finset.mem_product.mp hpT).2).2 (by simpa using hnb_n)
        dsimp only [Nat.sub_zero, zero_add] at hloc
        obtain ⟨hl_lt, hl_gt, hl_lo, hl_hi⟩ := hloc
        have hsum2 := (p.2.locateMonomer (show n - 0 < N - 0 by omega)).1.sum_eq
        have hlo_n := hl_lo hnI
        have hhi_n := hl_hi hmI
        exact ⟨_, _, ⟨⟨by omega, hl_lt⟩, ⟨hl_gt, le_min (by omega) (by omega)⟩⟩, hp, rfl, rfl⟩
      · intro uv₁ _ uv₂ _ hne s hs₁ hs₂ p hp
        obtain ⟨_, e1a, e1b⟩ := Finset.mem_filter.mp (hs₁ hp)
        obtain ⟨_, e2a, e2b⟩ := Finset.mem_filter.mp (hs₂ hp)
        exact False.elim (hne (Prod.ext (e1a.symm.trans e2a) (e1b.symm.trans e2b)))
    change ∑ p ∈ R₁, _ ≤ _
    rw [hpart]
    have hfib_le : ∀ uv ∈ dom_uv,
        ∑ p ∈ fib uv,
          ‖cylSegWavefn q γ (voidSegment b n n hmN.le) p.1‖ ^ 2 *
            ‖cylSegWavefn q γ (voidSegment b 0 N le_rfl) p.2‖ ^ 2 ≤
        Real.exp (-cylDecayRate q γ * ((elemBound q b (n + 1) - elemBound q b n : ℕ) : ℝ)) *
          ‖cylWavefn q γ b‖ ^ 2 := by
      intro ⟨u, v⟩ huv
      obtain ⟨hu_ico, hv_ioc⟩ := Finset.mem_product.mp huv
      obtain ⟨_, hu_lt⟩ := Finset.mem_Ico.mp hu_ico
      obtain ⟨hv_gt, hv_le⟩ := Finset.mem_Ioc.mp hv_ioc
      have hvN : v ≤ N := (le_min_iff.mp hv_le).1
      have huv_lt : u < v := hu_lt.trans hv_gt
      have hmid_irr : ‖cylIrredWavefn q γ (voidSegment b u v hvN)‖ ^ 2 ≤
          Real.exp (-cylDecayRate q γ * ((elemBound q b (n + 1) - elemBound q b n : ℕ) : ℝ)) := by
        refine (norm_sq_cylIrredWavefn_le_of_pos hq (by omega) hγ _).trans ?_
        rw [irredSegLen_voidSegment q b huv_lt hvN]
        refine Real.exp_le_exp.mpr ?_
        have h1 : elemBound q b (u + 1) ≤ elemBound q b n := elemBound_mono q b (by omega)
        have h2 : elemBound q b (n + 1) ≤ elemBound q b v := elemBound_mono q b (by omega)
        have hle : ((elemBound q b (n + 1) - elemBound q b n : ℕ) : ℝ) ≤
            ((elemBound q b v - elemBound q b (u + 1) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (by omega)
        nlinarith
      let map_out (lr : Segmentation (u - 0) × Segmentation (N - v)) :
          Segmentation (n - n) × Segmentation (N - 0) :=
        (Segmentation.empty.cast (Nat.sub_self n).symm,
          (((lr.1.append (Segmentation.single (v - u) (by omega))).append lr.2).cast (by omega)))
      have hsub_sum : ∑ p ∈ fib (u, v),
            ‖cylSegWavefn q γ (voidSegment b n n hmN.le) p.1‖ ^ 2 *
              ‖cylSegWavefn q γ (voidSegment b 0 N le_rfl) p.2‖ ^ 2 ≤
          ∑ lr : Segmentation (u - 0) × Segmentation (N - v),
            ‖cylSegWavefn q γ (voidSegment b 0 u (huv_lt.le.trans hvN)) lr.1‖ ^ 2 *
              ‖cylIrredWavefn q γ (voidSegment b u v hvN)‖ ^ 2 *
              ‖cylSegWavefn q γ (voidSegment b v N le_rfl) lr.2‖ ^ 2 := by
        have himg : fib (u, v) ⊆ Finset.univ.image map_out := fun p hp ↦ by
          obtain ⟨hpR, hu_eq, hv_eq⟩ := Finset.mem_filter.mp hp
          dsimp only at hu_eq hv_eq
          let sp := (p.2.locateMonomer (show n - 0 < N - 0 by omega)).1
          have hto : sp.toSeg = p.2 := (p.2.locateMonomer (show n - 0 < N - 0 by omega)).2
          change sp.M₁ = u at hu_eq
          change sp.M₁ + sp.M₂ = v at hv_eq
          have hsp_sum : sp.M₁ + sp.M₂ + sp.M₃ = N - 0 := sp.sum_eq
          have hp1 : p.1 = Segmentation.empty.cast (Nat.sub_self n).symm := by
            have he := (p.1.cast (Nat.sub_self n)).eq_empty
            exact Segmentation.ext (by simpa using congrArg Segmentation.parts he)
          refine Finset.mem_image.mpr ⟨(sp.leftSeg.cast (by omega), sp.rightSeg.cast (by omega)),
            Finset.mem_univ _, Prod.ext hp1.symm ?_⟩
          rw [← hto]; exact Segmentation.ext (by simp [map_out, show sp.M₂ = v - u by omega])
        refine (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity).trans ?_
        rw [Finset.sum_image (fun x _ y _ h ↦ by
          have h2 := congrArg Prod.snd h
          obtain ⟨e_lu, e_r⟩ := Prod.mk.inj (Segmentation.append_injective
            (Segmentation.ext (by
              simpa only [map_out, Segmentation.parts_cast] using
                (congrArg Segmentation.parts h2))))
          obtain ⟨e_l, _⟩ := Prod.mk.inj (Segmentation.append_injective e_lu)
          exact Prod.ext e_l e_r)]
        refine Finset.sum_le_sum fun lr _ ↦ le_of_eq ?_
        have h1_one : ‖cylSegWavefn q γ (voidSegment b n n hmN.le) (map_out lr).1‖ ^ 2 = 1 := by
          rw [norm_sq_cylSegWavefn hq]; rfl
        have h2_fac : ‖cylSegWavefn q γ (voidSegment b 0 N le_rfl) (map_out lr).2‖ ^ 2 =
            ‖cylSegWavefn q γ (voidSegment b 0 u (huv_lt.le.trans hvN)) lr.1‖ ^ 2 *
              ‖cylIrredWavefn q γ (voidSegment b u v hvN)‖ ^ 2 *
              ‖cylSegWavefn q γ (voidSegment b v N le_rfl) lr.2‖ ^ 2 := by
          have heq2 : (map_out lr).2 =
              (((lr.1.append (Segmentation.single (v - u) (by omega))).cast (by omega) :
                  Segmentation (v - 0)).append lr.2).cast (by omega) :=
            Segmentation.ext (by simp [map_out, List.append_assoc])
          rw [heq2, norm_sq_cylSegWavefn_voidSegment_append hq (Nat.zero_le v) hvN le_rfl,
            norm_sq_cylSegWavefn_voidSegment_append hq (Nat.zero_le u) huv_lt.le hvN,
            cylSegWavefn_single]
        rw [h1_one, one_mul, h2_fac]
      refine hsub_sum.trans ?_
      have hprod_eq : (∑ lr : Segmentation (u - 0) × Segmentation (N - v),
            ‖cylSegWavefn q γ (voidSegment b 0 u (huv_lt.le.trans hvN)) lr.1‖ ^ 2 *
              ‖cylIrredWavefn q γ (voidSegment b u v hvN)‖ ^ 2 *
              ‖cylSegWavefn q γ (voidSegment b v N le_rfl) lr.2‖ ^ 2) =
          ‖cylIrredWavefn q γ (voidSegment b u v hvN)‖ ^ 2 *
            (‖cylWavefn q γ (voidSegment b 0 u (huv_lt.le.trans hvN))‖ ^ 2 *
              ‖cylWavefn q γ (voidSegment b v N le_rfl)‖ ^ 2) := by
        rw [norm_sq_cylWavefn_eq_sum_segWavefn hq, norm_sq_cylWavefn_eq_sum_segWavefn hq,
          Finset.sum_mul, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product', ← Finset.univ_product_univ]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hprod_eq]
      exact mul_le_mul hmid_irr (norm_sq_cylWavefn_outer_voidSegment_le hq huv_lt.le hvN γ b)
        (by positivity) (Real.exp_pos _).le
    have hcard_dom : (dom_uv.card : ℝ) ≤ (l : ℝ) ^ 2 := by
      have hc : dom_uv.card ≤ l * l := by
        rw [Finset.card_product, Nat.card_Ico, Nat.card_Ioc]
        exact Nat.mul_le_mul (by omega) (by omega)
      rw [sq]; exact_mod_cast hc
    calc ∑ uv ∈ dom_uv, ∑ p ∈ fib uv, _
        ≤ ∑ _uv ∈ dom_uv,
            Real.exp (-cylDecayRate q γ * ((elemBound q b (n + 1) - elemBound q b n : ℕ) : ℝ)) *
              ‖cylWavefn q γ b‖ ^ 2 := Finset.sum_le_sum hfib_le
      _ = (dom_uv.card : ℝ) *
            (Real.exp (-cylDecayRate q γ * ((elemBound q b (n + 1) - elemBound q b n : ℕ) : ℝ)) *
              ‖cylWavefn q γ b‖ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (l : ℝ) ^ 2 *
            Real.exp (-cylDecayRate q γ * ((elemBound q b (n + 1) - elemBound q b n : ℕ) : ℝ)) *
            ‖cylWavefn q γ b‖ ^ 2 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcard_dom (by positivity)
  · -- Main case `0 < n < m < N`: pin last boundary `u < n` and first boundary `v > m` of `p.2`.
    let dom_uv := Finset.Ico (n - l) n ×ˢ Finset.Ioc m (min N (m + l))
    let P_uv (u v : ℕ) (hvN : v ≤ N)
        (tm : Segmentation (m - n) × Segmentation (v - u)) : Prop :=
      (∀ k ∈ Finset.Ico (u + 1) (n + 1), ¬ tm.2.hasBoundaryAt (k - u)) ∧
      (∀ k ∈ Finset.Ico m v, ¬ tm.2.hasBoundaryAt (k - u)) ∧
      (∀ k ∈ Finset.Ico (n + 1) m, ¬ (tm.1.hasBoundaryAt (k - n) ∧ tm.2.hasBoundaryAt (k - u)))
    have hmid_bound : ∀ u v (hu_lt : u < n) (hv_gt : m < v) (hvN : v ≤ N),
        ∑ tm ∈ Finset.univ.filter (P_uv u v hvN),
          ‖cylSegWavefn q γ (voidSegment b n m hmN.le) tm.1‖ ^ 2 *
            ‖cylSegWavefn q γ (voidSegment b u v hvN) tm.2‖ ^ 2 ≤
        Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) := by
      intro u v hu_lt hv_gt hvN
      refine sum_disjoint_boundary_pairs_le hq hγ b hnm_lt hmN le_rfl le_rfl hmN.le
        hu_lt.le hv_gt.le hvN (P_uv u v hvN)
        (fun _ _ k hk hkS ↦ absurd hk hkS)
        (fun _ hP k hk hkS ↦ by
          obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
          rw [Finset.mem_Ico] at hkS
          by_cases hkn : k < n + 1
          · exact hP.1 k (Finset.mem_Ico.mpr ⟨hk1, hkn⟩)
          · exact hP.2.1 k (Finset.mem_Ico.mpr ⟨by omega, hk2⟩))
        (fun _ hP ↦ hP.2.2)
        (fun tm hP ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hu_lt.le, hnm_lt.trans hv_gt⟩,
           hP.1 n (Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_self n⟩)⟩))
        (fun tm hP ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨(hu_lt.trans hnm_lt).le, hv_gt⟩,
           hP.2.1 m (Finset.mem_Ico.mpr ⟨le_rfl, hv_gt⟩)⟩))
    let u_of (p : Segmentation (m - n) × Segmentation (N - 0)) : ℕ :=
      (p.2.locateMonomer (show n - 0 < N - 0 by omega)).1.M₁
    let v_of (p : Segmentation (m - n) × Segmentation (N - 0)) : ℕ :=
      (p.2.locateMonomer (show m - 0 < N - 0 by omega)).1.M₁ +
        (p.2.locateMonomer (show m - 0 < N - 0 by omega)).1.M₂
    let fib (uv : ℕ × ℕ) := R₁.filter (fun p ↦ u_of p = uv.1 ∧ v_of p = uv.2)
    have hpart : ∑ p ∈ R₁,
          ‖cylSegWavefn q γ (voidSegment b n m hmN.le) p.1‖ ^ 2 *
            ‖cylSegWavefn q γ (voidSegment b 0 N le_rfl) p.2‖ ^ 2 =
        ∑ uv ∈ dom_uv, ∑ p ∈ fib uv,
          ‖cylSegWavefn q γ (voidSegment b n m hmN.le) p.1‖ ^ 2 *
            ‖cylSegWavefn q γ (voidSegment b 0 N le_rfl) p.2‖ ^ 2 := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p; simp only [Finset.mem_biUnion, dom_uv, fib, Finset.mem_filter, Prod.exists,
          Finset.mem_product, Finset.mem_Ico, Finset.mem_Ioc]
        refine ⟨fun hp ↦ ?_, fun ⟨_, _, _, hp, _, _⟩ ↦ hp⟩
        obtain ⟨hpT, hnc⟩ := Finset.mem_filter.mp hp
        have ht2 := (Finset.mem_filter.mp (Finset.mem_product.mp hpT).2).2
        have hnb_n : ¬ p.2.hasBoundaryAt n := fun hb2 ↦
          hnc ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, hnm_lt.le⟩,
            (Nat.sub_self n).symm ▸ p.1.hasBoundaryAt_zero, hb2⟩
        have hnb_m : ¬ p.2.hasBoundaryAt m := fun hb2 ↦
          hnc ⟨m, Finset.mem_Icc.mpr ⟨hnm_lt.le, le_rfl⟩, p.1.hasBoundaryAt_self, hb2⟩
        have hloc_n := locate_nonBoundary_bounds hq le_rfl b hn0 (hnm_lt.trans hmN) ht2
          (by simpa using hnb_n)
        have hloc_m := locate_nonBoundary_bounds hq le_rfl b (hn0.trans hnm_lt) hmN ht2
          (by simpa using hnb_m)
        dsimp only [Nat.sub_zero, zero_add] at hloc_n hloc_m
        obtain ⟨hln_lt, _, hln_lo, _⟩ := hloc_n
        obtain ⟨_, hlm_gt, _, hlm_hi⟩ := hloc_m
        have h1 : n - l ≤ u_of p := by have := hln_lo hnI; dsimp only [u_of]; omega
        have h2 : u_of p < n := hln_lt
        have h3 : m < v_of p := hlm_gt
        have h4 : v_of p ≤ min N (m + l) := le_min
          (by dsimp only [v_of]
              have := (p.2.locateMonomer (show m - 0 < N - 0 by omega)).1.sum_eq; omega)
          (by have := hlm_hi hmI; dsimp only [v_of]; omega)
        exact ⟨u_of p, v_of p, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hp, rfl, rfl⟩
      · intro uv₁ _ uv₂ _ hne s hs₁ hs₂ p hp
        obtain ⟨_, e1a, e1b⟩ := Finset.mem_filter.mp (hs₁ hp)
        obtain ⟨_, e2a, e2b⟩ := Finset.mem_filter.mp (hs₂ hp)
        exact False.elim (hne (Prod.ext (e1a.symm.trans e2a) (e1b.symm.trans e2b)))
    change ∑ p ∈ R₁, _ ≤ _
    rw [hpart]
    have hfib_le : ∀ uv ∈ dom_uv,
        ∑ p ∈ fib uv,
          ‖cylSegWavefn q γ (voidSegment b n m hmN.le) p.1‖ ^ 2 *
            ‖cylSegWavefn q γ (voidSegment b 0 N le_rfl) p.2‖ ^ 2 ≤
        Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) *
          ‖cylWavefn q γ b‖ ^ 2 := by
      intro ⟨u, v⟩ huv
      obtain ⟨hu_ico, hv_ioc⟩ := Finset.mem_product.mp huv
      obtain ⟨_, hu_lt⟩ := Finset.mem_Ico.mp hu_ico
      obtain ⟨hv_gt, hv_le⟩ := Finset.mem_Ioc.mp hv_ioc
      have hvN : v ≤ N := (le_min_iff.mp hv_le).1
      have huv_lt : u < v := (hu_lt.trans hnm_lt).trans hv_gt
      let assemble (q4 : (Segmentation (u - 0) × Segmentation (N - v)) ×
            (Segmentation (m - n) × Segmentation (v - u))) :
          Segmentation (m - n) × Segmentation (N - 0) :=
        (q4.2.1, (((q4.1.1.append q4.2.2).cast (by omega) : Segmentation (v - 0)).append
          q4.1.2).cast (by omega))
      have himg : fib (u, v) ⊆
          (Finset.univ ×ˢ Finset.univ.filter (P_uv u v hvN)).image assemble := by
        intro p hp
        obtain ⟨hpR, hu_eq, hv_eq⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hnc⟩ := Finset.mem_filter.mp hpR
        dsimp only [u_of, v_of] at hu_eq hv_eq
        let sp_n := (p.2.locateMonomer (show n - 0 < N - 0 by omega)).1
        have hsp_n_to : sp_n.toSeg = p.2 := (p.2.locateMonomer (show n - 0 < N - 0 by omega)).2
        change sp_n.M₁ = u at hu_eq
        have hsp_n_sum : sp_n.M₁ + sp_n.M₂ + sp_n.M₃ = N - 0 := sp_n.sum_eq
        have hsp_n_pos : 1 ≤ sp_n.M₂ := sp_n.M₂_pos
        have hsp_n_idx : n - 0 < sp_n.M₁ + sp_n.M₂ := sp_n.idx_lt
        let s_left : Segmentation (u - 0) := sp_n.leftSeg.cast (by omega)
        let s_rest : Segmentation (N - u) :=
          ((Segmentation.single sp_n.M₂ sp_n.M₂_pos).append sp_n.rightSeg).cast (by omega)
        have hp2_u_split : p.2 = (s_left.append s_rest).cast (by omega) := by
          rw [← hsp_n_to]; exact Segmentation.ext (by simp [s_left, s_rest, List.append_assoc])
        let sp_m := (p.2.locateMonomer (show m - 0 < N - 0 by omega)).1
        have hsp_m_to : sp_m.toSeg = p.2 := (p.2.locateMonomer (show m - 0 < N - 0 by omega)).2
        change sp_m.M₁ + sp_m.M₂ = v at hv_eq
        have hsp_m_sum : sp_m.M₁ + sp_m.M₂ + sp_m.M₃ = N - 0 := sp_m.sum_eq
        have hsp_m_pos : 1 ≤ sp_m.M₂ := sp_m.M₂_pos
        have hsp_m_le : sp_m.M₁ ≤ m - 0 := sp_m.le_idx
        have hp2_b_v : p.2.hasBoundaryAt v := by
          rw [← hsp_m_to]
          refine ⟨hvN, (sp_m.leftSeg.append (Segmentation.single sp_m.M₂ sp_m.M₂_pos)).cast hv_eq,
            sp_m.rightSeg.cast (by omega), ?_⟩
          simp [List.append_assoc]
        have hrest_b_v : s_rest.hasBoundaryAt (v - u) := by
          rw [hp2_u_split, Segmentation.hasBoundaryAt_cast,
            Segmentation.hasBoundaryAt_append_ge _ _ (by omega : u - 0 ≤ v) (by omega)] at hp2_b_v
          simpa using hp2_b_v
        obtain ⟨_, t_mid', s_right', hrest_parts⟩ := hrest_b_v
        let t_mid : Segmentation (v - u) := t_mid'
        let s_right : Segmentation (N - v) := s_right'.cast (by omega)
        have hrest_eq : s_rest = (t_mid.append s_right).cast (by omega) :=
          Segmentation.ext (by simpa [t_mid, s_right] using hrest_parts)
        have hp2_full : p.2 =
            (((s_left.append t_mid).cast (by omega) : Segmentation (v - 0)).append
              s_right).cast (by omega) := by
          rw [hp2_u_split, hrest_eq]; exact Segmentation.ext (by simp [List.append_assoc])
        have hp2_mem_b : ∀ k, u ≤ k → k ≤ v →
            (p.2.hasBoundaryAt k ↔ t_mid.hasBoundaryAt (k - u)) :=
          fun k hku hkv ↦ by
            rw [hp2_full, Segmentation.hasBoundaryAt_cast,
              Segmentation.hasBoundaryAt_append_le _ _ (by omega : k ≤ v - 0),
              Segmentation.hasBoundaryAt_cast,
              Segmentation.hasBoundaryAt_append_ge _ _ (by omega : u - 0 ≤ k) (by omega)]
            simp
        refine Finset.mem_image.mpr ⟨((s_left, s_right), (p.1, t_mid)),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨?_, ?_, ?_⟩⟩⟩, Prod.ext rfl hp2_full.symm⟩
        · intro k hk
          obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
          rw [← hp2_mem_b k (by omega) (by omega), ← hsp_n_to]
          intro hbk
          have hn_lt_end : n < u + sp_n.M₂ := by omega
          have hrest_k : Segmentation.hasBoundaryAt
              ((Segmentation.single sp_n.M₂ sp_n.M₂_pos).append sp_n.rightSeg) (k - u) := by
            have h1 : sp_n.toSeg = (sp_n.leftSeg.append
                ((Segmentation.single sp_n.M₂ sp_n.M₂_pos).append sp_n.rightSeg)).cast
                (by omega) := Segmentation.ext (by simp [List.append_assoc])
            rw [h1, Segmentation.hasBoundaryAt_cast,
              Segmentation.hasBoundaryAt_append_ge _ _ (by omega : sp_n.M₁ ≤ k)
                (by omega)] at hbk
            simpa [hu_eq] using hbk
          rw [Segmentation.hasBoundaryAt_append_le _ _ (by omega : k - u ≤ sp_n.M₂)] at hrest_k
          rcases eq_or_lt_of_le (show k - u ≤ sp_n.M₂ by omega) with heq_m2 | hlt_m2
          · omega
          · exact Segmentation.not_hasBoundaryAt_single sp_n.M₂_pos (by omega) hlt_m2 hrest_k
        · intro k hk
          obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
          rw [← hp2_mem_b k (by omega) (by omega)]
          intro hbk
          by_cases hkm : k = m
          · rw [hkm] at hbk
            exact hnc ⟨m, Finset.mem_Icc.mpr ⟨hnm_lt.le, le_rfl⟩, p.1.hasBoundaryAt_self, hbk⟩
          · have hgt_m : m < k := by omega
            have hm_gt_m1 : sp_m.M₁ < m := by
              by_contra hge
              have heq_m : sp_m.M₁ = m := by omega
              have hbm : p.2.hasBoundaryAt m :=
                hsp_m_to ▸ (sp_m.hasBoundaryAt_toSeg_iff (by omega)).mpr heq_m
              exact hnc ⟨m, Finset.mem_Icc.mpr ⟨hnm_lt.le, le_rfl⟩, p.1.hasBoundaryAt_self, hbm⟩
            rw [← hsp_m_to] at hbk
            have h1 : sp_m.toSeg = (sp_m.leftSeg.append
                ((Segmentation.single sp_m.M₂ sp_m.M₂_pos).append sp_m.rightSeg)).cast
                (by omega) := Segmentation.ext (by simp [List.append_assoc])
            rw [h1, Segmentation.hasBoundaryAt_cast,
              Segmentation.hasBoundaryAt_append_ge _ _ (by omega : sp_m.M₁ ≤ k) (by omega),
              Segmentation.hasBoundaryAt_append_le _ _ (by omega : k - sp_m.M₁ ≤ sp_m.M₂)] at hbk
            exact Segmentation.not_hasBoundaryAt_single sp_m.M₂_pos (by omega) (by omega) hbk
        · intro k hk ⟨hb1, hb2⟩
          obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
          rw [← hp2_mem_b k (by omega) (by omega)] at hb2
          exact hnc ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hb1, hb2⟩
      have hinj_ass : ∀ x ∈ (Finset.univ ×ˢ Finset.univ.filter (P_uv u v hvN)),
          ∀ y ∈ (Finset.univ ×ˢ Finset.univ.filter (P_uv u v hvN)),
          assemble x = assemble y → x = y := by
        intro x _ y _ h
        obtain ⟨e_mid1, e_all⟩ := Prod.mk.inj h
        obtain ⟨e_um, e_r⟩ := Prod.mk.inj (Segmentation.append_injective
          (Segmentation.ext (by
            simpa only [assemble, Segmentation.parts_cast] using
              (congrArg Segmentation.parts e_all))))
        obtain ⟨e_l, e_mid2⟩ := Prod.mk.inj (Segmentation.append_injective
          (Segmentation.ext (by
            simpa only [Segmentation.parts_cast] using
              (congrArg Segmentation.parts e_um))))
        exact Prod.ext (Prod.ext e_l e_r) (Prod.ext e_mid1 e_mid2)
      refine (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity).trans ?_
      rw [Finset.sum_image hinj_ass]
      have hfac : ∀ q4 ∈ (Finset.univ ×ˢ Finset.univ.filter (P_uv u v hvN)),
          ‖cylSegWavefn q γ (voidSegment b n m hmN.le) (assemble q4).1‖ ^ 2 *
            ‖cylSegWavefn q γ (voidSegment b 0 N le_rfl) (assemble q4).2‖ ^ 2 =
          (‖cylSegWavefn q γ (voidSegment b 0 u (huv_lt.le.trans hvN)) q4.1.1‖ ^ 2 *
            ‖cylSegWavefn q γ (voidSegment b v N le_rfl) q4.1.2‖ ^ 2) *
          (‖cylSegWavefn q γ (voidSegment b n m hmN.le) q4.2.1‖ ^ 2 *
            ‖cylSegWavefn q γ (voidSegment b u v hvN) q4.2.2‖ ^ 2) := fun q4 _ ↦ by
        dsimp only [assemble]
        rw [norm_sq_cylSegWavefn_voidSegment_append hq (Nat.zero_le v) hvN le_rfl,
          norm_sq_cylSegWavefn_voidSegment_append hq (Nat.zero_le u) huv_lt.le hvN]
        ring
      rw [Finset.sum_congr rfl hfac, Finset.sum_product]
      dsimp only
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      have hout_eq : ∑ lr : Segmentation (u - 0) × Segmentation (N - v),
            ‖cylSegWavefn q γ (voidSegment b 0 u (huv_lt.le.trans hvN)) lr.1‖ ^ 2 *
              ‖cylSegWavefn q γ (voidSegment b v N le_rfl) lr.2‖ ^ 2 =
          ‖cylWavefn q γ (voidSegment b 0 u (huv_lt.le.trans hvN))‖ ^ 2 *
            ‖cylWavefn q γ (voidSegment b v N le_rfl)‖ ^ 2 := by
        rw [norm_sq_cylWavefn_eq_sum_segWavefn hq, norm_sq_cylWavefn_eq_sum_segWavefn hq,
          Finset.sum_mul]
        simp_rw [Finset.mul_sum]; rw [← Finset.sum_product', ← Finset.univ_product_univ]
      rw [hout_eq, mul_comm]
      exact mul_le_mul (hmid_bound u v hu_lt hv_gt hvN)
        (norm_sq_cylWavefn_outer_voidSegment_le hq huv_lt.le hvN γ b)
        (by positivity) (Real.exp_pos _).le
    have hcard_dom : (dom_uv.card : ℝ) ≤ (l : ℝ) ^ 2 := by
      have hc : dom_uv.card ≤ l * l := by
        rw [Finset.card_product, Nat.card_Ico, Nat.card_Ioc]
        exact Nat.mul_le_mul (by omega) (by omega)
      rw [sq]; exact_mod_cast hc
    calc ∑ uv ∈ dom_uv, ∑ p ∈ fib uv, _
        ≤ ∑ _uv ∈ dom_uv,
            Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) *
              ‖cylWavefn q γ b‖ ^ 2 := Finset.sum_le_sum hfib_le
      _ = (dom_uv.card : ℝ) *
            (Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) *
              ‖cylWavefn q γ b‖ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (l : ℝ) ^ 2 *
            Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) *
            ‖cylWavefn q γ b‖ ^ 2 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcard_dom (by positivity)

/-- Side-2 remainder bound (`C(Ñ, M̃) = ∅`) in Lemma 4.5 (`0 < n ≤ m < N`). -/
private lemma side2_no_common_sum_le {q N n m l : ℕ} (hq : 1 ≤ q) (hl : 1 ≤ l)
    (hn0 : 0 < n) (hnm : n ≤ m) (hmN : m < N)
    {γ : ℝ} [Fact (0 < γ)] (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N)
    {I : Finset ℕ} (hnI : n - 1 ∈ I) (hmI : m ∈ I) :
    let T (u v : ℕ) (hv : v ≤ N) :=
      Finset.univ.filter (isTruncSeg q (voidSegment b u v hv) (subMonomerSet I u v) l)
    ∑ p ∈ (T n N le_rfl ×ˢ T 0 m hmN.le).filter
        (fun p ↦ ¬ ∃ a ∈ Finset.Icc n m, hasCommon1 n p a),
        ‖cylSegWavefn q γ (voidSegment b n N le_rfl) p.1‖ ^ 2 *
          ‖cylSegWavefn q γ (voidSegment b 0 m hmN.le) p.2‖ ^ 2 ≤
      (l : ℝ) ^ 2 *
        Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) *
        ‖cylWavefn q γ b‖ ^ 2 := by
  intro T
  let R₂ := (T n N le_rfl ×ˢ T 0 m hmN.le).filter
    (fun p ↦ ¬ ∃ a ∈ Finset.Icc n m, hasCommon1 n p a)
  rcases eq_or_lt_of_le hnm with rfl | hnm_lt
  · have hemp : R₂ = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hnc
      exact hnc ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩,
        (Nat.sub_self n).symm ▸ p.1.hasBoundaryAt_zero,
        by simpa using p.2.hasBoundaryAt_self⟩
    change ∑ p ∈ R₂, _ ≤ _
    rw [hemp, Finset.sum_empty]; positivity
  · let dom_uv := Finset.Ico (n - l) n ×ˢ Finset.Ioc m (min N (m + l))
    let P_uv (u v : ℕ) (hvN : v ≤ N)
        (tm : Segmentation (v - n) × Segmentation (m - u)) : Prop :=
      (∀ k ∈ Finset.Ico m v, ¬ tm.1.hasBoundaryAt (k - n)) ∧
      (∀ k ∈ Finset.Ico (u + 1) (n + 1), ¬ tm.2.hasBoundaryAt (k - u)) ∧
      (∀ k ∈ Finset.Ico (n + 1) m, ¬ (tm.1.hasBoundaryAt (k - n) ∧ tm.2.hasBoundaryAt (k - u)))
    have hmid_bound : ∀ u v (hu_lt : u < n) (hv_gt : m < v) (hvN : v ≤ N),
        ∑ tm ∈ Finset.univ.filter (P_uv u v hvN),
          ‖cylSegWavefn q γ (voidSegment b n v hvN) tm.1‖ ^ 2 *
            ‖cylSegWavefn q γ (voidSegment b u m hmN.le) tm.2‖ ^ 2 ≤
        Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) := by
      intro u v hu_lt hv_gt hvN
      refine sum_disjoint_boundary_pairs_le hq hγ b hnm_lt hmN le_rfl hv_gt.le hvN
        hu_lt.le le_rfl hmN.le (P_uv u v hvN)
        (fun _ hP k hk hkS ↦ by
          obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
          rw [Finset.mem_Ico] at hkS
          exact hP.1 k (Finset.mem_Ico.mpr ⟨by omega, hk2⟩))
        (fun _ hP k hk hkS ↦ by
          obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
          rw [Finset.mem_Ico] at hkS
          exact hP.2.1 k (Finset.mem_Ico.mpr ⟨hk1, by omega⟩))
        (fun _ hP ↦ hP.2.2)
        (fun tm hP ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hu_lt.le, hnm_lt⟩,
           hP.2.1 n (Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_self n⟩)⟩))
        (fun tm hP ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hnm_lt.le, hv_gt⟩,
           hP.1 m (Finset.mem_Ico.mpr ⟨le_rfl, hv_gt⟩)⟩))
    let u_of (p : Segmentation (N - n) × Segmentation (m - 0)) : ℕ :=
      (p.2.locateMonomer (show n - 0 < m - 0 by omega)).1.M₁
    let v_of (p : Segmentation (N - n) × Segmentation (m - 0)) : ℕ :=
      n + (p.1.locateMonomer (show m - n < N - n by omega)).1.M₁ +
        (p.1.locateMonomer (show m - n < N - n by omega)).1.M₂
    let fib (uv : ℕ × ℕ) := R₂.filter (fun p ↦ u_of p = uv.1 ∧ v_of p = uv.2)
    have hpart : ∑ p ∈ R₂,
          ‖cylSegWavefn q γ (voidSegment b n N le_rfl) p.1‖ ^ 2 *
            ‖cylSegWavefn q γ (voidSegment b 0 m hmN.le) p.2‖ ^ 2 =
        ∑ uv ∈ dom_uv, ∑ p ∈ fib uv,
          ‖cylSegWavefn q γ (voidSegment b n N le_rfl) p.1‖ ^ 2 *
            ‖cylSegWavefn q γ (voidSegment b 0 m hmN.le) p.2‖ ^ 2 := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p; simp only [Finset.mem_biUnion, dom_uv, fib, Finset.mem_filter, Prod.exists,
          Finset.mem_product, Finset.mem_Ico, Finset.mem_Ioc]
        refine ⟨fun hp ↦ ?_, fun ⟨_, _, _, hp, _, _⟩ ↦ hp⟩
        obtain ⟨hpT, hnc⟩ := Finset.mem_filter.mp hp
        obtain ⟨ht1_m, ht2_m⟩ := Finset.mem_product.mp hpT
        have hnb_L : ¬ p.2.hasBoundaryAt n := fun hb2 ↦
          hnc ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, hnm_lt.le⟩,
            (Nat.sub_self n).symm ▸ p.1.hasBoundaryAt_zero, hb2⟩
        have hnb_R : ¬ p.1.hasBoundaryAt (m - n) := fun hb1 ↦
          hnc ⟨m, Finset.mem_Icc.mpr ⟨hnm_lt.le, le_rfl⟩, hb1,
            by simpa using p.2.hasBoundaryAt_self⟩
        have hloc_L := locate_nonBoundary_bounds hq hmN.le b hn0 hnm_lt
          (Finset.mem_filter.mp ht2_m).2 (by simpa using hnb_L)
        have hloc_R := locate_nonBoundary_bounds hq le_rfl b hnm_lt hmN
          (Finset.mem_filter.mp ht1_m).2 hnb_R
        dsimp only [Nat.sub_zero, zero_add] at hloc_L
        obtain ⟨hlL_lt, _, hlL_lo, _⟩ := hloc_L
        obtain ⟨_, hlR_gt, _, hlR_hi⟩ := hloc_R
        have h1 : n - l ≤ u_of p := by have := hlL_lo hnI; dsimp only [u_of]; omega
        have h2 : u_of p < n := hlL_lt
        have h3 : m < v_of p := by dsimp only [v_of]; omega
        have h4 : v_of p ≤ min N (m + l) := le_min
          (by dsimp only [v_of]
              have := (p.1.locateMonomer (show m - n < N - n by omega)).1.sum_eq; omega)
          (by have := hlR_hi hmI; dsimp only [v_of]; omega)
        exact ⟨u_of p, v_of p, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hp, rfl, rfl⟩
      · intro uv₁ _ uv₂ _ hne s hs₁ hs₂ p hp
        obtain ⟨_, e1a, e1b⟩ := Finset.mem_filter.mp (hs₁ hp)
        obtain ⟨_, e2a, e2b⟩ := Finset.mem_filter.mp (hs₂ hp)
        exact False.elim (hne (Prod.ext (e1a.symm.trans e2a) (e1b.symm.trans e2b)))
    change ∑ p ∈ R₂, _ ≤ _
    rw [hpart]
    have hfib_le : ∀ uv ∈ dom_uv,
        ∑ p ∈ fib uv,
          ‖cylSegWavefn q γ (voidSegment b n N le_rfl) p.1‖ ^ 2 *
            ‖cylSegWavefn q γ (voidSegment b 0 m hmN.le) p.2‖ ^ 2 ≤
        Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) *
          ‖cylWavefn q γ b‖ ^ 2 := by
      intro ⟨u, v⟩ huv
      obtain ⟨hu_ico, hv_ioc⟩ := Finset.mem_product.mp huv
      obtain ⟨_, hu_lt⟩ := Finset.mem_Ico.mp hu_ico
      obtain ⟨hv_gt, hv_le⟩ := Finset.mem_Ioc.mp hv_ioc
      have hvN : v ≤ N := (le_min_iff.mp hv_le).1
      have huv_lt : u < v := (hu_lt.trans hnm_lt).trans hv_gt
      let assemble (q4 : (Segmentation (u - 0) × Segmentation (N - v)) ×
            (Segmentation (v - n) × Segmentation (m - u))) :
          Segmentation (N - n) × Segmentation (m - 0) :=
        (((q4.2.1.append q4.1.2).cast (by omega)),
         ((q4.1.1.append q4.2.2).cast (by omega)))
      have himg : fib (u, v) ⊆
          (Finset.univ ×ˢ Finset.univ.filter (P_uv u v hvN)).image assemble := by
        intro p hp
        obtain ⟨hpR, hu_eq, hv_eq⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hnc⟩ := Finset.mem_filter.mp hpR
        dsimp only [u_of, v_of] at hu_eq hv_eq
        let sp_L := (p.2.locateMonomer (show n - 0 < m - 0 by omega)).1
        have hsp_L_to : sp_L.toSeg = p.2 := (p.2.locateMonomer (show n - 0 < m - 0 by omega)).2
        change sp_L.M₁ = u at hu_eq
        have hsp_L_sum : sp_L.M₁ + sp_L.M₂ + sp_L.M₃ = m - 0 := sp_L.sum_eq
        have hsp_L_idx : n - 0 < sp_L.M₁ + sp_L.M₂ := sp_L.idx_lt
        let s_left : Segmentation (u - 0) := sp_L.leftSeg.cast (by omega)
        let t_L : Segmentation (m - u) :=
          ((Segmentation.single sp_L.M₂ sp_L.M₂_pos).append sp_L.rightSeg).cast (by omega)
        have hp2_eq : p.2 = (s_left.append t_L).cast (by omega) := by
          rw [← hsp_L_to]; exact Segmentation.ext (by simp [s_left, t_L, List.append_assoc])
        let sp_R := (p.1.locateMonomer (show m - n < N - n by omega)).1
        have hsp_R_to : sp_R.toSeg = p.1 := (p.1.locateMonomer (show m - n < N - n by omega)).2
        have hv_sp : n + sp_R.M₁ + sp_R.M₂ = v := hv_eq
        have hsp_R_sum : sp_R.M₁ + sp_R.M₂ + sp_R.M₃ = N - n := sp_R.sum_eq
        have hsp_R_idx : m - n < sp_R.M₁ + sp_R.M₂ := sp_R.idx_lt
        have hsp_R_le : sp_R.M₁ ≤ m - n := sp_R.le_idx
        let t_R : Segmentation (v - n) :=
          (sp_R.leftSeg.append (Segmentation.single sp_R.M₂ sp_R.M₂_pos)).cast (by omega)
        let s_right : Segmentation (N - v) := sp_R.rightSeg.cast (by omega)
        have hp1_eq : p.1 = (t_R.append s_right).cast (by omega) := by
          rw [← hsp_R_to]; exact Segmentation.ext (by simp [t_R, s_right, List.append_assoc])
        refine Finset.mem_image.mpr ⟨((s_left, s_right), (t_R, t_L)),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨?_, ?_, ?_⟩⟩⟩, Prod.ext hp1_eq.symm hp2_eq.symm⟩
        · intro k hk
          obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
          intro hbk
          by_cases hkm : k = m
          · rw [hkm] at hbk
            have hb1 : p.1.hasBoundaryAt (m - n) := by
              rw [hp1_eq, Segmentation.hasBoundaryAt_cast,
                Segmentation.hasBoundaryAt_append_le _ _ (by omega)]; exact hbk
            exact hnc ⟨m, Finset.mem_Icc.mpr ⟨hnm_lt.le, le_rfl⟩, hb1,
              by simpa using p.2.hasBoundaryAt_self⟩
          · have hgt_m : m < k := by omega
            have hm_gt_m1 : sp_R.M₁ < m - n := by
              by_contra hge
              have heq_m : sp_R.M₁ = m - n := by omega
              have hbm : p.1.hasBoundaryAt (m - n) :=
                hsp_R_to ▸ (sp_R.hasBoundaryAt_toSeg_iff (by omega)).mpr heq_m
              exact hnc ⟨m, Finset.mem_Icc.mpr ⟨hnm_lt.le, le_rfl⟩, hbm,
                by simpa using p.2.hasBoundaryAt_self⟩
            dsimp only [t_R] at hbk
            rw [Segmentation.hasBoundaryAt_cast,
              Segmentation.hasBoundaryAt_append_ge _ _ (by omega : sp_R.M₁ ≤ k - n)
                (by omega)] at hbk
            exact Segmentation.not_hasBoundaryAt_single sp_R.M₂_pos (by omega) (by omega) hbk
        · intro k hk
          obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
          intro hbk
          dsimp only [t_L] at hbk
          rw [Segmentation.hasBoundaryAt_cast,
            Segmentation.hasBoundaryAt_append_le _ _ (by omega : k - u ≤ sp_L.M₂)] at hbk
          have hlt_m2 : k - u < sp_L.M₂ := by omega
          exact Segmentation.not_hasBoundaryAt_single sp_L.M₂_pos (by omega) hlt_m2 hbk
        · intro k hk ⟨hb1, hb2⟩
          obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
          refine hnc ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
          · rw [hp1_eq, Segmentation.hasBoundaryAt_cast,
              Segmentation.hasBoundaryAt_append_le _ _ (by omega)]; exact hb1
          · rw [hp2_eq, Segmentation.hasBoundaryAt_cast,
              Segmentation.hasBoundaryAt_append_ge _ _ (by omega : u - 0 ≤ k) (by omega)]
            simpa using hb2
      have hinj_ass : ∀ x ∈ (Finset.univ ×ˢ Finset.univ.filter (P_uv u v hvN)),
          ∀ y ∈ (Finset.univ ×ˢ Finset.univ.filter (P_uv u v hvN)),
          assemble x = assemble y → x = y := by
        intro x _ y _ h
        obtain ⟨e1, e2⟩ := Prod.mk.inj h
        obtain ⟨e_tR, e_r⟩ := Prod.mk.inj (Segmentation.append_injective
          (Segmentation.ext (by
            simpa only [assemble, Segmentation.parts_cast] using
              (congrArg Segmentation.parts e1))))
        obtain ⟨e_l, e_tL⟩ := Prod.mk.inj (Segmentation.append_injective
          (Segmentation.ext (by
            simpa only [assemble, Segmentation.parts_cast] using
              (congrArg Segmentation.parts e2))))
        exact Prod.ext (Prod.ext e_l e_r) (Prod.ext e_tR e_tL)
      refine (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity).trans ?_
      rw [Finset.sum_image hinj_ass]
      have hfac : ∀ q4 ∈ (Finset.univ ×ˢ Finset.univ.filter (P_uv u v hvN)),
          ‖cylSegWavefn q γ (voidSegment b n N le_rfl) (assemble q4).1‖ ^ 2 *
            ‖cylSegWavefn q γ (voidSegment b 0 m hmN.le) (assemble q4).2‖ ^ 2 =
          (‖cylSegWavefn q γ (voidSegment b 0 u (huv_lt.le.trans hvN)) q4.1.1‖ ^ 2 *
            ‖cylSegWavefn q γ (voidSegment b v N le_rfl) q4.1.2‖ ^ 2) *
          (‖cylSegWavefn q γ (voidSegment b n v hvN) q4.2.1‖ ^ 2 *
            ‖cylSegWavefn q γ (voidSegment b u m hmN.le) q4.2.2‖ ^ 2) := fun q4 _ ↦ by
        dsimp only [assemble]
        rw [norm_sq_cylSegWavefn_voidSegment_append hq (hnm_lt.le.trans hv_gt.le) hvN le_rfl,
          norm_sq_cylSegWavefn_voidSegment_append hq (Nat.zero_le u) (hu_lt.le.trans hnm_lt.le)
            hmN.le]
        ring
      rw [Finset.sum_congr rfl hfac, Finset.sum_product]
      dsimp only
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      have hout_eq : ∑ lr : Segmentation (u - 0) × Segmentation (N - v),
            ‖cylSegWavefn q γ (voidSegment b 0 u (huv_lt.le.trans hvN)) lr.1‖ ^ 2 *
              ‖cylSegWavefn q γ (voidSegment b v N le_rfl) lr.2‖ ^ 2 =
          ‖cylWavefn q γ (voidSegment b 0 u (huv_lt.le.trans hvN))‖ ^ 2 *
            ‖cylWavefn q γ (voidSegment b v N le_rfl)‖ ^ 2 := by
        rw [norm_sq_cylWavefn_eq_sum_segWavefn hq, norm_sq_cylWavefn_eq_sum_segWavefn hq,
          Finset.sum_mul]
        simp_rw [Finset.mul_sum]; rw [← Finset.sum_product', ← Finset.univ_product_univ]
      rw [hout_eq, mul_comm]
      exact mul_le_mul (hmid_bound u v hu_lt hv_gt hvN)
        (norm_sq_cylWavefn_outer_voidSegment_le hq huv_lt.le hvN γ b)
        (by positivity) (Real.exp_pos _).le
    have hcard_dom : (dom_uv.card : ℝ) ≤ (l : ℝ) ^ 2 := by
      have hc : dom_uv.card ≤ l * l := by
        rw [Finset.card_product, Nat.card_Ico, Nat.card_Ioc]
        exact Nat.mul_le_mul (by omega) (by omega)
      rw [sq]; exact_mod_cast hc
    calc ∑ uv ∈ dom_uv, ∑ p ∈ fib uv, _
        ≤ ∑ _uv ∈ dom_uv,
            Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) *
              ‖cylWavefn q γ b‖ ^ 2 := Finset.sum_le_sum hfib_le
      _ = (dom_uv.card : ℝ) *
            (Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) *
              ‖cylWavefn q γ b‖ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (l : ℝ) ^ 2 *
            Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) *
            ‖cylWavefn q γ b‖ ^ 2 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcard_dom (by positivity)

/-- Repaired Lemma 4.5 (`difference of products norms`, `FQHS_as_MPS_Arxiv.tex`, lines 1896--1902):
for `1 ≤ q`, `0 < C_q(γ)`, `3 ≤ d_{AB}`, and renewal boundaries `0 < n ≤ m < N` with `k_A < n` and
`m ≤ k_B`,
`|‖Ψ_{b[n,m)}^{(AB)}‖² ‖Ψ_{b,N}^{(AB)}‖² - ‖Ψ_{b[n,N)}^{(AB)}‖² ‖Ψ_{b[0,m)}^{(AB)}‖²| ≤
  2 d_{AB}² exp(-C_q(γ) (P_{m+1} - P_n)) ‖Ψ_{b,N}‖²`
(sharper than the paper's bound since `3 * exp(-6/5) ≤ 1` eliminates the subexponential partition
factor `exp(2 π √(2 d_{AB} / 3))`). -/
theorem abs_norm_sq_cylBlockWavefnAB_mul_sub_le {q N n m : ℕ} (hq : 1 ≤ q)
    {γ : ℝ} [Fact (0 < γ)] (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N)
    {A B : LocalObs} (_hsep : A.maxSupp < B.minSupp) (hd3 : 3 ≤ obsDist A B)
    (hn : elemBlockIdx q b A.maxSupp < n) (hnm : n ≤ m)
    (hm : m ≤ elemBlockIdx q b B.minSupp) (hmN : m < N) :
    |‖cylBlockWavefnAB q γ b A B n m hmN.le‖ ^ 2 * ‖cylWavefnAB q γ b A B‖ ^ 2 -
        ‖cylBlockWavefnAB q γ b A B n N le_rfl‖ ^ 2 *
          ‖cylBlockWavefnAB q γ b A B 0 m hmN.le‖ ^ 2| ≤
      2 * (obsDist A B : ℝ) ^ 2 *
        Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) *
        ‖cylWavefn q γ b‖ ^ 2 := by
  set d := obsDist A B
  set l := d / 3
  set I := truncIntervalAB q b A B
  have hl1 : 1 ≤ l := by omega
  have hn0 : 0 < n := by omega
  have hnI : n - 1 ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hmI : m ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmN⟩
  rw [← norm_sq_cylBlockWavefnAB_zero_self hq γ b A B]
  simp only [cylBlockWavefnAB_def, norm_sq_cylTruncWavefn hq]
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_product']
  let T (u v : ℕ) (hv : v ≤ N) :=
    Finset.univ.filter (isTruncSeg q (voidSegment b u v hv) (subMonomerSet I u v) l)
  let P_com (M₁ M₂ : ℕ) (p : Segmentation M₁ × Segmentation M₂) : Prop :=
    ∃ a ∈ Finset.Icc n m, hasCommon1 n p a
  rw [← Finset.sum_filter_add_sum_filter_not (T n m hmN.le ×ˢ T 0 N le_rfl) (P_com _ _),
    ← Finset.sum_filter_add_sum_filter_not (T n N le_rfl ×ˢ T 0 m hmN.le) (P_com _ _),
    common_boundary_sums_eq hq (by omega) hnm hmN γ b I]
  set R₁ := ∑ p ∈ (T n m hmN.le ×ˢ T 0 N le_rfl).filter (fun p ↦ ¬ P_com _ _ p),
    ‖cylSegWavefn q γ (voidSegment b n m hmN.le) p.1‖ ^ 2 *
      ‖cylSegWavefn q γ (voidSegment b 0 N le_rfl) p.2‖ ^ 2
  set R₂ := ∑ p ∈ (T n N le_rfl ×ˢ T 0 m hmN.le).filter (fun p ↦ ¬ P_com _ _ p),
    ‖cylSegWavefn q γ (voidSegment b n N le_rfl) p.1‖ ^ 2 *
      ‖cylSegWavefn q γ (voidSegment b 0 m hmN.le) p.2‖ ^ 2
  have hsub_eq : (∑ p ∈ (T n N le_rfl ×ˢ T 0 m hmN.le).filter (P_com _ _),
        ‖cylSegWavefn q γ (voidSegment b n N le_rfl) p.1‖ ^ 2 *
          ‖cylSegWavefn q γ (voidSegment b 0 m hmN.le) p.2‖ ^ 2 + R₁) -
      (∑ p ∈ (T n N le_rfl ×ˢ T 0 m hmN.le).filter (P_com _ _),
        ‖cylSegWavefn q γ (voidSegment b n N le_rfl) p.1‖ ^ 2 *
          ‖cylSegWavefn q γ (voidSegment b 0 m hmN.le) p.2‖ ^ 2 + R₂) = R₁ - R₂ := by ring
  rw [hsub_eq]
  have hR₁_nn : 0 ≤ R₁ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hR₂_nn : 0 ≤ R₂ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hR₁_le := side1_no_common_sum_le hq hl1 hn0 hnm hmN hγ b hnI hmI
  have hR₂_le := side2_no_common_sum_le hq hl1 hn0 hnm hmN hγ b hnI hmI
  have hl_le_d : (l : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg l) (by exact_mod_cast Nat.div_le_self d 3) 2
  have hB_le : (l : ℝ) ^ 2 *
        Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) *
        ‖cylWavefn q γ b‖ ^ 2 ≤
      (d : ℝ) ^ 2 *
        Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) *
        ‖cylWavefn q γ b‖ ^ 2 := by gcongr
  rw [abs_le]
  have hnn_rhs : 0 ≤ (d : ℝ) ^ 2 *
      Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) *
      ‖cylWavefn q γ b‖ ^ 2 := by positivity
  constructor <;> linarith [hR₁_le.trans hB_le, hR₂_le.trans hB_le]

/-- Corollary matching the paper's subexponential display bound (`FQHS_as_MPS_Arxiv.tex`, line 1900)
whenever `P_{m+1} - P_n ≥ d_{AB} / 3`. -/
theorem abs_norm_sq_cylBlockWavefnAB_mul_sub_paper_le {q N n m : ℕ} (hq : 1 ≤ q)
    {γ : ℝ} [Fact (0 < γ)] (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N)
    {A B : LocalObs} (hsep : A.maxSupp < B.minSupp) (hd3 : 3 ≤ obsDist A B)
    (hn : elemBlockIdx q b A.maxSupp < n) (hnm : n ≤ m)
    (hm : m ≤ elemBlockIdx q b B.minSupp) (hmN : m < N)
    (hgap : (obsDist A B : ℝ) / 3 ≤ ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) :
    |‖cylBlockWavefnAB q γ b A B n m hmN.le‖ ^ 2 * ‖cylWavefnAB q γ b A B‖ ^ 2 -
        ‖cylBlockWavefnAB q γ b A B n N le_rfl‖ ^ 2 *
          ‖cylBlockWavefnAB q γ b A B 0 m hmN.le‖ ^ 2| ≤
      2 * (obsDist A B : ℝ) ^ 2 *
        Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3 +
          2 * Real.pi * Real.sqrt (2 * (obsDist A B : ℝ) / 3)) *
        ‖cylWavefn q γ b‖ ^ 2 := by
  refine (abs_norm_sq_cylBlockWavefnAB_mul_sub_le hq hγ b hsep hd3 hn hnm hm hmN).trans ?_
  gcongr
  have hsub_nn : 0 ≤ 2 * Real.pi * Real.sqrt (2 * (obsDist A B : ℝ) / 3) := by positivity
  nlinarith

end Lemma45Proof

/-! ### 2. Erratum Proof on the Literal Display Indices in Lemma 4.5 & Proposition 4.6 -/

section Lemma45Erratum

/-- Erratum verification for Lemma 4.5 (`L1899`) and Proposition 4.6 (`L2001`):
1. In `eq:difference of products norms` (`L1899`), the literal particle counts `(m - n + 1) + N` and
   `(N - m) + (n - 1)` differ by `2 * (m - n + 1) ≥ 2` for all `1 ≤ n ≤ m ≤ N`.
2. In Proposition 4.6 (`L2001`), the literal display blocks `[m, N)` and `[0, n)` (`b(m+1, N)` and
   `b(1, n)`) fail the exponential decay bound: at `q = 2, N = 4, n = 1, m = 3` and
   `b_D = (0, 0, 0, D)` (`A = c_0^* c_0`, `B = c_{6 + D}^* c_{6 + D}`), for sufficiently large `D`,
   the literal `[m, N)` / `[0, n)` difference stays bounded away from `0` while the claimed RHS
   tends to `0` (whereas the true `[n, N)` / `[0, m)` difference vanishes identically). -/
theorem erratum_lemma45_literal_indices_fail {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate 2 γ) :
    (∀ N n m : ℕ, 1 ≤ n → n ≤ m → m ≤ N →
      (m - n + 1) + N = (N - m) + (n - 1) + 2 * (m - n + 1)) ∧
    ∃ (D : ℕ),
      let b : OrdPartition 4 :=
        ⟨fun i ↦ if i.1 < 3 then 0 else D, fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all⟩
      let A := LocalObs.ofOrbital 0
      let B := LocalObs.ofOrbital (6 + D)
      3 ≤ obsDist A B ∧
        elemBlockIdx 2 b A.maxSupp < 1 ∧ 3 ≤ elemBlockIdx 2 b B.minSupp ∧
        2 * (obsDist A B : ℝ) ^ 2 *
            Real.exp (-cylDecayRate 2 γ * (obsDist A B : ℝ) / 3 +
              2 * Real.pi * Real.sqrt (2 * (obsDist A B : ℝ) / 3)) *
            ‖cylWavefn 2 γ b‖ ^ 2 <
          |‖cylBlockWavefnAB 2 γ b A B 1 3 (by decide)‖ ^ 2 * ‖cylWavefnAB 2 γ b A B‖ ^ 2 -
            ‖cylBlockWavefnAB 2 γ b A B 3 4 (by decide)‖ ^ 2 *
              ‖cylBlockWavefnAB 2 γ b A B 0 1 (by decide)‖ ^ 2| := by
  refine ⟨fun N n m hn hnm hmN ↦ by omega, ?_⟩
  have hc2_pos : 0 < ‖cylIrredWavefn 2 γ (0 : OrdPartition 2)‖ ^ 2 := by
    rw [norm_sq_cylIrredWavefn_eq_irredCoeffSqSum, irredCoeffSqSum_def]
    let lam11 : OrdPartition 2 := ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩
    have hdom11 : lam11 ⪯ rootPart 2 2 0 := by
      refine ⟨by simp [OrdPartition.weight_def, Fin.sum_univ_two, rootPart_apply, lam11],
        fun k ↦ ?_⟩
      fin_cases k <;> decide
    have hirr11 : isIrreducible 2 0 lam11 := by
      intro s hren
      obtain rfl : s = 1 := by have := hren.1; have := hren.2.1; omega
      have hpre := (hasRenewalAt_iff_prefixSum_eq hdom11 le_rfl (by decide)).mp hren
      have hf : (Finset.univ.filter fun j : Fin 2 ↦ j.1 < 1) = {0} := by
        ext j; fin_cases j <;> simp
      rw [hf, Finset.sum_singleton, Finset.sum_singleton] at hpre
      simp [lam11, rootPart_apply] at hpre
    have hw_ne : wCoeff 2 0 lam11 ≠ 0 := by
      let rPart : { lam : OrdPartition 2 // lam ⪯ rootPart 2 2 0 } :=
        ⟨rootPart 2 2 0, domLE_refl _⟩
      let lPart : { lam : OrdPartition 2 // lam ⪯ rootPart 2 2 0 } := ⟨lam11, hdom11⟩
      have huniv : (Finset.univ : Finset { lam : OrdPartition 2 // lam ⪯ rootPart 2 2 0 }) =
          {rPart, lPart} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hwt : x.1 0 + x.1 1 = 2 := by
          simpa [OrdPartition.weight_def, Fin.sum_univ_two, rootPart_apply] using x.2.1
        have hm : x.1 0 ≤ x.1 1 := x.1.monotone (by decide : (0 : Fin 2) ≤ 1)
        rcases (by omega : x.1 0 = 0 ∨ x.1 0 = 1) with h0 | h1
        · left; refine Subtype.ext (OrdPartition.ext (funext fun i ↦ ?_))
          fin_cases i <;> [exact h0; (change x.1 1 = 2 * 1 + 0; omega)]
        · right; refine Subtype.ext (OrdPartition.ext (funext fun i ↦ ?_))
          fin_cases i <;> [exact h1; (change x.1 1 = 1; omega)]
      intro hw0
      have hv := congrArg (MvPolynomial.aeval (![1, 1] : Fin 2 → ℂ))
        (monomialSymm_mul_vandermonde_eq_mps_partitions 2 2 0)
      have hlhs0 : MvPolynomial.aeval (![1, 1] : Fin 2 → ℂ)
          (monomialSymm 2 ℂ (0 : OrdPartition 2) *
            ∏ i : Fin 2, ∏ j ∈ Finset.Ioi i,
              ((MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) - MvPolynomial.X j) ^ 2) = 0 := by
        rw [map_mul, Fin.prod_univ_two]
        have h0 : Finset.Ioi (0 : Fin 2) = {1} := by ext j; fin_cases j <;> decide
        rw [h0, Finset.prod_singleton]; simp
      have hne_rl : rPart ≠ lPart := fun h ↦ by
        have := congrArg (fun x : { lam : OrdPartition 2 // _ } ↦ x.1 0) h
        simp [rPart, lPart, rootPart_apply, lam11] at this
      have hp2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
        ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases (by omega : (σ 0).1 = 0 ∨ (σ 0).1 = 1) with h0 | h0
        · left; refine Equiv.ext fun i ↦ Fin.ext ?_
          fin_cases i
          · exact h0
          · have hne : (σ 1).1 ≠ (σ 0).1 := fun h ↦ σ.injective.ne (by decide) (Fin.ext h)
            change (σ 1).1 = 1; omega
        · right; refine Equiv.ext fun i ↦ Fin.ext ?_
          fin_cases i
          · exact h0
          · have hne : (σ 1).1 ≠ (σ 0).1 := fun h ↦ σ.injective.ne (by decide) (Fin.ext h)
            change (σ 1).1 = 0; omega
      rw [hlhs0, map_smul, map_sum, huniv, Finset.sum_pair hne_rl] at hv
      have hocc_r : (rootPart 2 2 0).occFact = 1 :=
        (rootPart 2 2 0).occFact_eq_one_of_strictMono (rootPart_strictMono (by decide) 0)
      dsimp only [rPart, lPart] at hv
      rw [hp2, Finset.sum_pair (by decide)] at hv
      simp [hw0, hocc_r, wCoeff_rootPart, Fin.prod_univ_two,
        Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at hv
      norm_num at hv
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_univ (⟨lam11, hdom11, hirr11⟩ : { lam // _ })))
    have hocc_pos : (0 : ℝ) < (lam11.occFact : ℝ) := Nat.cast_pos.mpr lam11.occFact_pos
    have hsq_pos : 0 < ‖wCoeff 2 0 lam11‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    positivity
  set c2 := ‖cylIrredWavefn 2 γ (0 : OrdPartition 2)‖ ^ 2
  -- Uniform upper bound on `‖cylWavefn 2 γ b_D‖²` for all `D`.
  have hnorm_b_le : ∀ D : ℕ,
      let b : OrdPartition 4 :=
        ⟨fun i ↦ if i.1 < 3 then 0 else D, fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all⟩
      ‖cylWavefn 2 γ b‖ ^ 2 ≤ (Fintype.card (Segmentation 4) : ℝ) := by
    intro D b
    rw [norm_sq_cylWavefn_eq_sum_segWavefn (by decide) γ b]
    calc ∑ seg : Segmentation 4, ‖cylSegWavefn 2 γ b seg‖ ^ 2
        ≤ ∑ _seg : Segmentation 4, (1 : ℝ) := Finset.sum_le_sum fun seg _ ↦ by
          have hb0 : b = voidSegment b 0 4 le_rfl := by ext i; simp [voidSegment_apply]
          rw [hb0]
          refine (norm_sq_cylSegWavefn_le_exp_nonBoundary (by decide) hγ b
            (Nat.zero_le 4) le_rfl (seg.cast (Nat.sub_zero 4).symm)).trans ?_
          rw [Real.exp_le_one_iff]
          have h1 : 0 ≤ cylDecayRate 2 γ *
              ((∑ k ∈ nonBoundSet 0 4 (seg.cast (Nat.sub_zero 4).symm),
                (elemBound 2 b (k + 1) - elemBound 2 b k) : ℕ) : ℝ) :=
            mul_nonneg hγ.le (Nat.cast_nonneg _)
          have h2 : 0 ≤ (6 / 5 : ℝ) *
              ((nonBoundSet 0 4 (seg.cast (Nat.sub_zero 4).symm)).card : ℝ) :=
            mul_nonneg (by norm_num) (Nat.cast_nonneg _)
          linarith
      _ = (Fintype.card (Segmentation 4) : ℝ) := by simp
  -- Explicit algebraic choice of `D ≥ 12` via `(u / 3) ^ 3 < exp u` (`Real.add_one_le_exp`).
  let c := cylDecayRate 2 γ
  have hc_pos : 0 < c := hγ
  let C₀ : ℝ := 24 * Real.pi ^ 2 / c
  let K_num : ℝ := 2 * ((Fintype.card (Segmentation 4) : ℝ) + 1) * Real.exp C₀ * 5832 /
    (c ^ 3 * c2)
  let D : ℕ := max 12 (Nat.ceil K_num + 1)
  have hD_ge12 : 12 ≤ D := le_max_left 12 _
  have hD_gt_K : K_num < (6 + D : ℕ) := by
    have h1 : K_num ≤ (Nat.ceil K_num : ℝ) := Nat.le_ceil K_num
    have h2 : Nat.ceil K_num + 1 ≤ D := le_max_right 12 _
    have h3 : (Nat.ceil K_num : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast h2
    push_cast; linarith
  have hD_small :
      2 * ((6 + D : ℕ) : ℝ) ^ 2 *
        Real.exp (-c * ((6 + D : ℕ) : ℝ) / 3 +
          2 * Real.pi * Real.sqrt (2 * ((6 + D : ℕ) : ℝ) / 3)) *
        (Fintype.card (Segmentation 4) : ℝ) < c2 := by
    set x : ℝ := ((6 + D : ℕ) : ℝ)
    have hx_pos : 1 ≤ x := Nat.one_le_cast.mpr (by omega)
    have hamgm : 2 * Real.pi * Real.sqrt (2 * x / 3) ≤ (c / 6) * x + C₀ := by
      have hsq_nn : 0 ≤ (Real.sqrt (c / 6 * x) -
          2 * Real.pi * Real.sqrt (2 / 3) / Real.sqrt (c / 6) / 2) ^ 2 := sq_nonneg _
      have hs1 : Real.sqrt (c / 6 * x) ^ 2 = c / 6 * x := Real.sq_sqrt (by positivity)
      have hs2 : Real.sqrt (c / 6) ^ 2 = c / 6 := Real.sq_sqrt (by positivity)
      have hsx : Real.sqrt (2 * x / 3) = Real.sqrt (2 / 3) * Real.sqrt x := by
        rw [show 2 * x / 3 = (2 / 3) * x by ring, Real.sqrt_mul (by norm_num)]
      have hmul_s : Real.sqrt (c / 6 * x) * (1 / Real.sqrt (c / 6)) = Real.sqrt x := by
        rw [Real.sqrt_mul (by positivity), mul_comm (Real.sqrt (c / 6)), mul_assoc,
          mul_one_div, div_self (Real.sqrt_pos.mpr (by positivity)).ne', mul_one]
      have hexp_sq : (2 * Real.pi * Real.sqrt (2 / 3) / Real.sqrt (c / 6) / 2) ^ 2 =
          4 * Real.pi ^ 2 / c := by
        rw [div_pow, div_pow, hs2, mul_pow, Real.sq_sqrt (by norm_num)]; field_simp; ring
      have hcross : 2 * Real.sqrt (c / 6 * x) *
          (2 * Real.pi * Real.sqrt (2 / 3) / Real.sqrt (c / 6) / 2) =
          2 * Real.pi * Real.sqrt (2 * x / 3) := by
        calc _ = 2 * Real.pi * Real.sqrt (2 / 3) *
              (Real.sqrt (c / 6 * x) * (1 / Real.sqrt (c / 6))) := by ring
          _ = 2 * Real.pi * Real.sqrt (2 * x / 3) := by rw [hmul_s, hsx]; ring
      have hC0 : 4 * Real.pi ^ 2 / c ≤ C₀ := by dsimp [C₀]; gcongr; norm_num
      nlinarith
    have hexp_le : Real.exp (-c * x / 3 + 2 * Real.pi * Real.sqrt (2 * x / 3)) ≤
        Real.exp C₀ * Real.exp (-(c / 6 * x)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; linarith
    let u := c / 6 * x
    have hu_pos : 0 < u := by positivity
    have hcube_exp : u ^ 3 / 27 < Real.exp u := by
      have h1 : u / 3 < Real.exp (u / 3) :=
        lt_of_lt_of_le (by linarith) (Real.add_one_le_exp (u / 3))
      have h3 : (u / 3) ^ 3 < Real.exp (u / 3) ^ 3 :=
        pow_lt_pow_left₀ h1 (by positivity) (by decide)
      have he3 : Real.exp (u / 3) ^ 3 = Real.exp u := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [div_pow, show (3 : ℝ) ^ 3 = 27 by norm_num, he3] at h3
      exact h3
    have hx2_exp : x ^ 2 * Real.exp (-u) ≤ 5832 / (c ^ 3 * x) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) (by positivity)]
      have hle_c : x ^ 2 * (c ^ 3 * x) = 5832 * (u ^ 3 / 27) := by dsimp [u]; ring
      nlinarith
    calc 2 * x ^ 2 * Real.exp (-c * x / 3 + 2 * Real.pi * Real.sqrt (2 * x / 3)) *
            (Fintype.card (Segmentation 4) : ℝ)
        ≤ 2 * x ^ 2 * (Real.exp C₀ * Real.exp (-u)) *
            ((Fintype.card (Segmentation 4) : ℝ) + 1) := by
          gcongr; linarith
      _ = (2 * ((Fintype.card (Segmentation 4) : ℝ) + 1) * Real.exp C₀) *
            (x ^ 2 * Real.exp (-u)) := by ring
      _ ≤ (2 * ((Fintype.card (Segmentation 4) : ℝ) + 1) * Real.exp C₀) *
            (5832 / (c ^ 3 * x)) := by gcongr
      _ = K_num * c2 / x := by
          dsimp [K_num]; field_simp
      _ < c2 := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
  refine ⟨D, ?_⟩
  let b : OrdPartition 4 :=
    ⟨fun i ↦ if i.1 < 3 then 0 else D, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all⟩
  let A := LocalObs.ofOrbital 0
  let B := LocalObs.ofOrbital (6 + D)
  have hsep : A.maxSupp < B.minSupp := by simp [A, B]
  have hd_eq : obsDist A B = 6 + D := by
    rw [obsDist_eq_sub_of_maxSupp_lt_minSupp hsep]; simp [A, B]
  have hkA : elemBlockIdx 2 b A.maxSupp = 0 := by
    simp only [A, LocalObs.ofOrbital_maxSupp]
    refine le_antisymm (Finset.sup_le fun k hk ↦ ?_) (Nat.zero_le _)
    obtain ⟨hk4, hle0⟩ := Finset.mem_filter.mp hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact le_rfl
    · rw [elemBound_of_pos_le 2 b hk_pos (by have := Finset.mem_range.mp hk4; omega)] at hle0
      omega
  have hkB : elemBlockIdx 2 b B.minSupp = 3 := by
    simp only [B, LocalObs.ofOrbital_minSupp]
    refine le_antisymm (Finset.sup_le fun k hk ↦ ?_) ?_
    · have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; dsimp [id]; omega
    · refine Finset.le_sup (f := id)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), ?_⟩)
      rw [elemBound_of_pos_le 2 b (by decide) (by decide)]; simp [b]
  refine ⟨by rw [hd_eq]; omega, by rw [hkA]; decide, by rw [hkB], ?_⟩
  have hl_ge6 : 6 ≤ obsDist A B / 3 := by rw [hd_eq]; omega
  have h01 : ‖cylBlockWavefnAB 2 γ b A B 0 1 (by decide)‖ ^ 2 = 1 := by
    rw [cylBlockWavefnAB_def, norm_sq_cylTruncWavefn (by decide)]
    have huniv : (Finset.univ : Finset (Segmentation (1 - 0))) =
        {Segmentation.single 1 le_rfl} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      obtain ⟨a, ha1, haM, tail, rfl⟩ := head_part_of_segmentation le_rfl s
      obtain rfl : a = 1 := by omega
      have ht : tail = Segmentation.empty := tail.eq_empty
      exact Segmentation.ext (by simp [ht])
    have htr : isTruncSeg 2 (voidSegment b 0 1 (by decide))
        (subMonomerSet (truncIntervalAB 2 b A B) 0 1) (obsDist A B / 3)
        (Segmentation.single 1 le_rfl) := by
      intro x _; by_cases hx : x < 1
      · obtain rfl : x = 0 := by omega
        let sp : MonomerSplit 1 0 :=
          { M₁ := 0, M₂ := 1, M₃ := 0, sum_eq := rfl, M₂_pos := le_rfl, le_idx := le_rfl,
            idx_lt := one_pos, leftSeg := Segmentation.empty, rightSeg := Segmentation.empty }
        have hto : sp.toSeg = Segmentation.single 1 le_rfl := Segmentation.ext rfl
        rw [← hto, monomerActiveLen_toSeg 2 one_pos _ sp, irredSegLen_length_one]; omega
      · simp [monomerActiveLen_def, hx]; omega
    rw [huniv, Finset.filter_singleton, ite_eq_left_iff.mpr fun h' ↦ absurd htr h',
      Finset.sum_singleton, cylSegWavefn_single, norm_sq_cylIrredWavefn_length_one (by decide)]
  have h34 : ‖cylBlockWavefnAB 2 γ b A B 3 4 (by decide)‖ ^ 2 = 1 := by
    rw [cylBlockWavefnAB_def, norm_sq_cylTruncWavefn (by decide)]
    have huniv : (Finset.univ : Finset (Segmentation (4 - 3))) =
        {Segmentation.single 1 le_rfl} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      obtain ⟨a, ha1, haM, tail, rfl⟩ := head_part_of_segmentation le_rfl s
      obtain rfl : a = 1 := by omega
      have ht : tail = Segmentation.empty := tail.eq_empty
      exact Segmentation.ext (by simp [ht])
    have htr : isTruncSeg 2 (voidSegment b 3 4 (by decide))
        (subMonomerSet (truncIntervalAB 2 b A B) 3 4) (obsDist A B / 3)
        (Segmentation.single 1 le_rfl) := by
      intro x _; by_cases hx : x < 1
      · obtain rfl : x = 0 := by omega
        let sp : MonomerSplit 1 0 :=
          { M₁ := 0, M₂ := 1, M₃ := 0, sum_eq := rfl, M₂_pos := le_rfl, le_idx := le_rfl,
            idx_lt := one_pos, leftSeg := Segmentation.empty, rightSeg := Segmentation.empty }
        have hto : sp.toSeg = Segmentation.single 1 le_rfl := Segmentation.ext rfl
        rw [← hto, monomerActiveLen_toSeg 2 one_pos _ sp, irredSegLen_length_one]; omega
      · simp [monomerActiveLen_def, hx]; omega
    rw [huniv, Finset.filter_singleton, ite_eq_left_iff.mpr fun h' ↦ absurd htr h',
      Finset.sum_singleton, cylSegWavefn_single, norm_sq_cylIrredWavefn_length_one (by decide)]
  have h13 : ‖cylBlockWavefnAB 2 γ b A B 1 3 (by decide)‖ ^ 2 = 1 + c2 := by
    have hb13 : voidSegment b 1 3 (by decide) = (0 : OrdPartition 2) := by
      ext i; fin_cases i <;> simp [voidSegment_apply, b]
    have hall_tr : ∀ seg : Segmentation (3 - 1),
        isTruncSeg 2 (voidSegment b 1 3 (by decide))
          (subMonomerSet (truncIntervalAB 2 b A B) 1 3) (obsDist A B / 3) seg := by
      intro seg x _
      by_cases hx : x < 2
      · let sp := (seg.locateMonomer hx).1
        have hto : sp.toSeg = seg := (seg.locateMonomer hx).2
        have hs_pos := sp.M₂_pos
        have hs_sum := sp.sum_eq
        rw [← hto, monomerActiveLen_toSeg 2 hx _ sp, hb13,
          irredSegLen_voidSegment 2 (0 : OrdPartition 2) (by omega) (by omega)]
        have hle2 : elemBound 2 (0 : OrdPartition 2) (sp.M₁ + sp.M₂) ≤ 4 := by
          have := elemBound_mono 2 (0 : OrdPartition 2) (show sp.M₁ + sp.M₂ ≤ 2 by omega)
          rw [elemBound_self] at this; simpa using this
        omega
      · simp [monomerActiveLen_def, hx]; omega
    rw [cylBlockWavefnAB_def, norm_sq_cylTruncWavefn (by decide),
      Finset.filter_true_of_mem (fun s _ ↦ hall_tr s), hb13,
      ← norm_sq_cylWavefn_eq_sum_segWavefn (by decide) γ (0 : OrdPartition 2),
      norm_sq_cylWavefn_eq_irred_add_sum (by decide) (by decide) γ (0 : OrdPartition 2)]
    have hIoo2 : (Finset.Ioo 0 2).attach = {⟨1, by decide⟩} := by
      ext x; simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
      obtain ⟨hx0, hx2⟩ := Finset.mem_Ioo.mp x.2
      apply Subtype.ext; dsimp only; omega
    rw [hIoo2, Finset.sum_singleton]
    have h1_irr : ‖cylIrredWavefn 2 γ (voidSegment (0 : OrdPartition 2) 0 1 (by decide))‖ ^ 2 = 1 :=
      norm_sq_cylIrredWavefn_length_one (by decide) γ _
    have h1_wf : ‖cylWavefn 2 γ (voidSegment (0 : OrdPartition 2) 1 2 le_rfl)‖ ^ 2 = 1 := by
      rw [norm_sq_cylWavefn_eq_irred_add_sum (by decide) le_rfl,
        norm_sq_cylIrredWavefn_length_one (by decide)]
      have hemp : (Finset.Ioo 0 (2 - 1)).attach = ∅ := by
        ext x; have := Finset.mem_Ioo.mp x.2; omega
      rw [hemp, Finset.sum_empty, add_zero]
    rw [h1_irr, h1_wf, mul_one, add_comm]
  have h04_ge1 : 1 ≤ ‖cylWavefnAB 2 γ b A B‖ ^ 2 := by
    rw [cylWavefnAB_def, cylWavefnABWith_def, norm_sq_cylTruncWavefn (by decide)]
    let ones4 : Segmentation 4 :=
      ⟨[1, 1, 1, 1], fun m hm ↦ by simp at hm; omega, by decide⟩
    have htr1 : isTruncSeg 2 b (truncIntervalAB 2 b A B) (obsDist A B / 3) ones4 := by
      intro x _
      by_cases hx : x < 4
      · rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl
        · let sp : MonomerSplit 4 0 :=
            { M₁ := 0, M₂ := 1, M₃ := 3, sum_eq := rfl, M₂_pos := le_rfl, le_idx := le_rfl,
              idx_lt := one_pos, leftSeg := Segmentation.empty,
              rightSeg := ⟨[1, 1, 1], fun m hm ↦ by simp at hm; omega, by decide⟩ }
          have hto : sp.toSeg = ones4 := Segmentation.ext rfl
          rw [← hto, monomerActiveLen_toSeg 2 (by decide) b sp, irredSegLen_length_one]; omega
        · let sp : MonomerSplit 4 1 :=
            { M₁ := 1, M₂ := 1, M₃ := 2, sum_eq := rfl, M₂_pos := le_rfl, le_idx := le_rfl,
              idx_lt := by decide, leftSeg := Segmentation.single 1 le_rfl,
              rightSeg := ⟨[1, 1], fun m hm ↦ by simp at hm; omega, by decide⟩ }
          have hto : sp.toSeg = ones4 := Segmentation.ext rfl
          rw [← hto, monomerActiveLen_toSeg 2 (by decide) b sp, irredSegLen_length_one]; omega
        · let sp : MonomerSplit 4 2 :=
            { M₁ := 2, M₂ := 1, M₃ := 1, sum_eq := rfl, M₂_pos := le_rfl, le_idx := le_rfl,
              idx_lt := by decide,
              leftSeg := ⟨[1, 1], fun m hm ↦ by simp at hm; omega, by decide⟩,
              rightSeg := Segmentation.single 1 le_rfl }
          have hto : sp.toSeg = ones4 := Segmentation.ext rfl
          rw [← hto, monomerActiveLen_toSeg 2 (by decide) b sp, irredSegLen_length_one]; omega
        · let sp : MonomerSplit 4 3 :=
            { M₁ := 3, M₂ := 1, M₃ := 0, sum_eq := rfl, M₂_pos := le_rfl, le_idx := le_rfl,
              idx_lt := by decide,
              leftSeg := ⟨[1, 1, 1], fun m hm ↦ by simp at hm; omega, by decide⟩,
              rightSeg := Segmentation.empty }
          have hto : sp.toSeg = ones4 := Segmentation.ext rfl
          rw [← hto, monomerActiveLen_toSeg 2 (by decide) b sp, irredSegLen_length_one]; omega
      · simp [monomerActiveLen_def, hx]; omega
    have hnorm_ones : ‖cylSegWavefn 2 γ b ones4‖ ^ 2 = 1 := by
      rw [norm_sq_cylSegWavefn (by decide)]
      dsimp only [ones4]
      rw [segNormSqProd_cons, segNormSqProd_cons, segNormSqProd_cons, segNormSqProd_cons,
        segNormSqProd_nil, norm_sq_cylIrredWavefn_length_one (by decide),
        norm_sq_cylIrredWavefn_length_one (by decide),
        norm_sq_cylIrredWavefn_length_one (by decide),
        norm_sq_cylIrredWavefn_length_one (by decide)]
      norm_num
    refine le_trans (by rw [hnorm_ones]) (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr1⟩))
  have hlhs_ge : c2 ≤ |‖cylBlockWavefnAB 2 γ b A B 1 3 (by decide)‖ ^ 2 *
        ‖cylWavefnAB 2 γ b A B‖ ^ 2 -
      ‖cylBlockWavefnAB 2 γ b A B 3 4 (by decide)‖ ^ 2 *
        ‖cylBlockWavefnAB 2 γ b A B 0 1 (by decide)‖ ^ 2| := by
    rw [h13, h34, h01, mul_one]
    have hge : c2 ≤ (1 + c2) * ‖cylWavefnAB 2 γ b A B‖ ^ 2 - 1 := by nlinarith
    exact hge.trans (le_abs_self _)
  have hrhs_le : 2 * (obsDist A B : ℝ) ^ 2 *
      Real.exp (-cylDecayRate 2 γ * (obsDist A B : ℝ) / 3 +
        2 * Real.pi * Real.sqrt (2 * (obsDist A B : ℝ) / 3)) *
      ‖cylWavefn 2 γ b‖ ^ 2 < c2 := by
    calc 2 * (obsDist A B : ℝ) ^ 2 *
            Real.exp (-cylDecayRate 2 γ * (obsDist A B : ℝ) / 3 +
              2 * Real.pi * Real.sqrt (2 * (obsDist A B : ℝ) / 3)) *
            ‖cylWavefn 2 γ b‖ ^ 2
        ≤ 2 * (obsDist A B : ℝ) ^ 2 *
            Real.exp (-cylDecayRate 2 γ * (obsDist A B : ℝ) / 3 +
              2 * Real.pi * Real.sqrt (2 * (obsDist A B : ℝ) / 3)) *
            (Fintype.card (Segmentation 4) : ℝ) :=
          mul_le_mul_of_nonneg_left (hnorm_b_le D) (by positivity)
      _ < c2 := by rw [hd_eq]; exact hD_small
  exact hrhs_le.trans_le hlhs_ge

end Lemma45Erratum

end Papers.arxiv_2601_12165

end
