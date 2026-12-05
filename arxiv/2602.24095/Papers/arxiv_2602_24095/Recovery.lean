module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Lenzen, Lena Weis, "Tropical
   $k$-means clustering for phylogenetic trees", arXiv:2602.24095,
   https://arxiv.org/abs/2602.24095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24095.CoarseTypeClusters
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

/-!
# Coarse-Type Clustering Recovery by Tropical $k$-Means++

Formalizes Claim 2 (`claim:other-clustering`), the main coarse-type clustering recovery theorem
(`thm:tropicalk-means`, with normalized `(2 + log k)` factor in place of the spurious `(Ω - ω)`
denominator of `eq:tropicalk-means-assumption`), its equidistant-tree wrapper, and a concrete
joint non-vacuity witness on 4-taxon binary trees from Fabian Lenzen and Lena Weis,
"Tropical $k$-means clustering for phylogenetic trees" (`arXiv:2602.24095`, 2026).

## Main declarations

- `Papers.arxiv_2602_24095.fermatWeberScore_mixedCluster_gt`,
  `Papers.arxiv_2602_24095.other_clustering_tropPartitionLoss_gt`.
- `Papers.arxiv_2602_24095.tropicalKMeansPP_recovery`,
  `Papers.arxiv_2602_24095.tropicalKMeansPP_recovery_of_trees`.
- `Papers.arxiv_2602_24095.exists_thmTropicalKMeans_witness`.

## Source correspondence

- `notes.tex` (`arXiv:2602.24095`, L1293–1365): `thm:tropicalk-means`,
  `eq:tropicalk-means-assumption`, and `claim:other-clustering`.

## Formalization Notes

- `notes.tex` L1301 (`eq:tropicalk-means-assumption`) places `Ω - ω` in the denominator instead of
  `2 + log k` (a scale-broken condition disproved in `Errata.lean`); `tropicalKMeansPP_recovery`
  uses the normalized `(2 + Real.log k)` denominator matching `eq:exp-value-ineq` (L1360) and
  proves the Markov lower bound `1 - E / Lmin ≤ (ν (coarseTypeClusters S)).toReal` (`0 < ν ...`).
- `notes.tex` L1347, L1352, and L1361 contain sign/parenthesis typos (`n - N + 1` in place of
  `n + N - 1`, and missing `(2n - N + 1)` in L1347) repaired directly in
  `gap_inequality_of_assumption` and `other_clustering_tropPartitionLoss_gt`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_24095

open PhylogeneticTree Tropical ProbabilityTheory

/-! ### Claim 2: Lower Bound for Any Other Partition of at Most `k` Clusters -/

section ClaimTwo

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private lemma two_mul_card_taxonPair (hcard : 1 ≤ Fintype.card X) :
    2 * (Fintype.card (TaxonPair X) : ℝ) = (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) - 1) := by
  have hmul : 2 * (Fintype.card X).choose 2 = Fintype.card X * (Fintype.card X - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  have hcast := congrArg (Nat.cast : ℕ → ℝ) hmul
  push_cast at hcast; rw [Nat.cast_sub hcard, Nat.cast_one] at hcast
  rwa [TaxonPair.card_taxonPair]

private lemma sum_powersetCard_two_sum {α : Type*} (C : Finset α) (f : α → ℝ) :
    ∑ p ∈ C.powersetCard 2, ∑ x ∈ p, f x = ((C.card : ℝ) - 1) * ∑ x ∈ C, f x := by
  classical
  rcases Nat.eq_zero_or_pos C.card with h0 | hpos
  · rw [Finset.powersetCard_eq_empty.mpr (by omega), Finset.sum_empty,
      Finset.card_eq_zero.mp h0, Finset.sum_empty, mul_zero]
  have hcomm : ∑ p ∈ C.powersetCard 2, ∑ x ∈ p, f x =
      ∑ x ∈ C, ∑ _p ∈ (C.powersetCard 2).filter (fun p ↦ x ∈ p), f x :=
    Finset.sum_comm' (t := fun p ↦ p) (s' := fun x ↦ (C.powersetCard 2).filter (fun p ↦ x ∈ p))
      fun p x ↦
        ⟨fun ⟨hp, hx⟩ ↦
            ⟨Finset.mem_filter.mpr ⟨hp, hx⟩, (Finset.mem_powersetCard.mp hp).1 hx⟩,
          fun ⟨hp, _⟩ ↦ ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩⟩
  have hcard_x : ∀ x ∈ C, ((C.powersetCard 2).filter (fun p ↦ x ∈ p)).card = C.card - 1 := by
    intro x hx; symm; rw [← Finset.card_erase_of_mem hx]
    refine Finset.card_bij (fun y _ ↦ ({x, y} : Finset α)) (fun y hy ↦ ?_)
      (fun y₁ hy₁ y₂ _ heq ↦ ?_) (fun p hp ↦ ?_)
    · obtain ⟨hyx, hyC⟩ := Finset.mem_erase.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hyC⟩,
          Finset.card_pair hyx.symm⟩, Finset.mem_insert_self x {y}⟩
    · have hmem : y₁ ∈ ({x, y₂} : Finset α) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
      exact Finset.mem_singleton.mp
        ((Finset.mem_insert.mp hmem).resolve_left (Finset.mem_erase.mp hy₁).1)
    · obtain ⟨hp2, hxp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpC, hpcard⟩ := Finset.mem_powersetCard.mp hp2
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hxp, hpcard])
      obtain ⟨hyx, hyp⟩ := Finset.mem_erase.mp (hy ▸ Finset.mem_singleton_self y)
      exact ⟨y, Finset.mem_erase.mpr ⟨hyx, hpC hyp⟩, by rw [← Finset.insert_erase hxp, hy]⟩
  rw [hcomm]; simp_rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [hcard_x x hx, Nat.cast_sub hpos, Nat.cast_one],
    ← Finset.mul_sum]

private lemma fermatWeberScore_mixedCluster_gt_of_lt (hcard : 3 ≤ Fintype.card X)
    {ω Ω M : ℝ} (hω : 0 < ω) (hM_nn : 0 ≤ M) {C : Finset (TropicalTorus (TaxonPair X))}
    (hC_wb : isWellBoundedBinaryTreeSet ω Ω C)
    (hmix : ∃ q₁ ∈ C, ∃ q₂ ∈ C, torusCoarseType q₁ ≠ torusCoarseType q₂)
    (hgap : M < ω * ((3 - 2 * (Ω / ω)) * (Fintype.card (TaxonPair X) : ℝ) +
        (3 / 2 : ℝ) * (Fintype.card X : ℝ) - 2))
    (x : TropicalTorus (TaxonPair X)) :
    M / ((Fintype.card (TaxonPair X) : ℝ) - 1) < fermatWeberScore C x := by
  classical
  have hcard2 : 2 ≤ Fintype.card X := by omega
  have hpair3 : (3 : ℝ) ≤ Fintype.card (TaxonPair X) := by
    exact_mod_cast TaxonPair.three_le_card hcard
  have hn1_pos : (0 : ℝ) < (Fintype.card (TaxonPair X) : ℝ) - 1 := by linarith
  have hn1_ge_one : (1 : ℝ) ≤ (Fintype.card (TaxonPair X) : ℝ) - 1 := by linarith
  obtain ⟨q₁, hq₁C, q₂, hq₂C, hq_ne⟩ := hmix
  let P₀ := torusCoarseType q₁
  let A := C.filter fun q ↦ torusCoarseType q = P₀
  let B := C.filter fun q ↦ torusCoarseType q ≠ P₀
  have hA_ne : A.Nonempty := ⟨q₁, Finset.mem_filter.mpr ⟨hq₁C, rfl⟩⟩
  have hB_ne : B.Nonempty := ⟨q₂, Finset.mem_filter.mpr ⟨hq₂C, hq_ne.symm⟩⟩
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun q hqA hqB ↦
    (Finset.mem_filter.mp hqB).2 (Finset.mem_filter.mp hqA).2
  have hunion : A ∪ B = C := by
    ext q; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hqC ↦ (em _).imp (fun e ↦ ⟨hqC, e⟩) (fun ne ↦ ⟨hqC, ne⟩)⟩
  have hC_card_eq : C.card = A.card + B.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hC2 : 2 ≤ C.card := by have := hA_ne.card_pos; have := hB_ne.card_pos; omega
  have hCm1_pos : (0 : ℝ) < (C.card : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ C.card := by exact_mod_cast hC2
    linarith
  have hcross_card : C.card - 1 ≤ (A ×ˢ B).card := by
    rw [Finset.card_product]
    have hA_pos := hA_ne.card_pos; have hB_pos := hB_ne.card_pos
    have hba : B.card = C.card - A.card := by omega
    rw [hba]; zify [show 1 ≤ C.card by omega, hA_pos, show A.card ≤ C.card by omega]; nlinarith
  let mkUnord : TropicalTorus (TaxonPair X) × TropicalTorus (TaxonPair X) →
      Finset (TropicalTorus (TaxonPair X)) := fun ab ↦ {ab.1, ab.2}
  have hinj : Set.InjOn mkUnord ↑(A ×ˢ B) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
    obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
    have hm1 : a₁ ∈ ({a₂, b₂} : Finset _) := by
      change a₁ ∈ mkUnord (a₂, b₂); rw [← heq]; exact Finset.mem_insert_self _ _
    have hm2 : b₁ ∈ ({a₂, b₂} : Finset _) := by
      change b₁ ∈ mkUnord (a₂, b₂); rw [← heq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact Prod.ext
      ((Finset.mem_insert.mp hm1).elim id fun hm ↦
        absurd ((Finset.mem_singleton.mp hm) ▸ hb₂) (Finset.disjoint_left.mp hdisj ha₁))
      ((Finset.mem_insert.mp hm2).elim
        (fun hm ↦ absurd (hm ▸ hb₁) (Finset.disjoint_left.mp hdisj ha₂)) Finset.mem_singleton.mp)
  let M_pairs := (A ×ˢ B).image mkUnord
  have hM_sub : M_pairs ⊆ C.powersetCard 2 := fun p hp ↦ by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨haA, hbB⟩ := Finset.mem_product.mp hab
    have hab_ne : a ≠ b := fun heq ↦ Finset.disjoint_left.mp hdisj haA (heq ▸ hbB)
    exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
      ⟨(Finset.mem_filter.mp haA).1,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hbB).1⟩, Finset.card_pair hab_ne⟩
  have hM_card : C.card - 1 ≤ M_pairs.card := (Finset.card_image_of_injOn hinj).symm ▸ hcross_card
  have hM_ne : M_pairs.Nonempty := by rw [← Finset.card_pos]; omega
  have hpair_lb : ∀ p ∈ M_pairs, M / ((Fintype.card (TaxonPair X) : ℝ) - 1) <
      ∑ u ∈ p, tropicalAsymDist u x := fun p hp ↦ by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨haA, hbB⟩ := Finset.mem_product.mp hab
    have hab_ne : a ≠ b := fun heq ↦ Finset.disjoint_left.mp hdisj haA (heq ▸ hbB)
    obtain ⟨ta, hta_vec, hta_bin, hta_min, _⟩ :=
      isWellBoundedBinaryTreeSet_iff.mp hC_wb a (Finset.mem_filter.mp haA).1
    obtain ⟨tb, htb_vec, htb_bin, htb_min, htb_max⟩ :=
      isWellBoundedBinaryTreeSet_iff.mp hC_wb b (Finset.mem_filter.mp hbB).1
    have hct_ne : ta.coarseType ≠ tb.coarseType := by
      rw [← torusCoarseType_treeVec hcard2 ta, ← torusCoarseType_treeVec hcard2 tb,
        hta_vec, htb_vec]
      exact fun heq ↦ (Finset.mem_filter.mp hbB).2 (heq.symm.trans (Finset.mem_filter.mp haA).2)
    have hdist_ab : M < tropicalAsymDist a b := by
      rw [← hta_vec, ← htb_vec]
      exact hgap.trans_le (diffCoarseType_binary_tropicalAsymDist_ge hta_bin htb_bin hct_ne hω
        hta_min htb_min htb_max)
    have htri := tropicalAsymDist_pseudo_triangle a b x
    have hterm1 : (1 / ((Fintype.card (TaxonPair X) : ℝ) - 1)) * tropicalAsymDist a x ≤
        tropicalAsymDist a x := mul_le_of_le_one_left (tropicalAsymDist_nonneg a x)
      (div_le_one_of_le₀ hn1_ge_one (by linarith))
    have hdiv_lt : M / ((Fintype.card (TaxonPair X) : ℝ) - 1) <
        (1 / ((Fintype.card (TaxonPair X) : ℝ) - 1)) * tropicalAsymDist a b := by
      rw [one_div, div_eq_mul_inv, mul_comm M]
      exact mul_lt_mul_of_pos_left hdist_ab (inv_pos.mpr hn1_pos)
    rw [Finset.sum_pair hab_ne]; linarith
  have hsum_all : ((C.card : ℝ) - 1) * (M / ((Fintype.card (TaxonPair X) : ℝ) - 1)) <
      ((C.card : ℝ) - 1) * fermatWeberScore C x := calc
    ((C.card : ℝ) - 1) * (M / ((Fintype.card (TaxonPair X) : ℝ) - 1))
      = ((C.card - 1 : ℕ) : ℝ) * (M / ((Fintype.card (TaxonPair X) : ℝ) - 1)) := by
          rw [Nat.cast_sub (by omega : 1 ≤ C.card), Nat.cast_one]
    _ ≤ (M_pairs.card : ℝ) * (M / ((Fintype.card (TaxonPair X) : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hM_card) (div_nonneg hM_nn hn1_pos.le)
    _ = ∑ _p ∈ M_pairs, (M / ((Fintype.card (TaxonPair X) : ℝ) - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ < ∑ p ∈ M_pairs, ∑ u ∈ p, tropicalAsymDist u x :=
          Finset.sum_lt_sum (fun p hp ↦ (hpair_lb p hp).le)
            (let ⟨p, hp⟩ := hM_ne; ⟨p, hp, hpair_lb p hp⟩)
    _ ≤ ∑ p ∈ C.powersetCard 2, ∑ u ∈ p, tropicalAsymDist u x :=
          Finset.sum_le_sum_of_subset_of_nonneg hM_sub fun p _ _ ↦
            Finset.sum_nonneg fun u _ ↦ tropicalAsymDist_nonneg u x
    _ = ((C.card : ℝ) - 1) * fermatWeberScore C x := by
          rw [fermatWeberScore_apply]; exact sum_powersetCard_two_sum C _
  exact lt_of_mul_lt_mul_left hsum_all hCm1_pos.le

/-- Strict lower bound `ω * (n + N - 1) / (n - 1) < fermatWeberScore C x` on any cluster `C`
containing two points of distinct coarse types. -/
theorem fermatWeberScore_mixedCluster_gt (hcard : 3 ≤ Fintype.card X)
    {ω Ω : ℝ} (hω : 0 < ω) {C : Finset (TropicalTorus (TaxonPair X))}
    (hC_wb : isWellBoundedBinaryTreeSet ω Ω C)
    (hmix : ∃ q₁ ∈ C, ∃ q₂ ∈ C, torusCoarseType q₁ ≠ torusCoarseType q₂)
    (hgap : ω * ((Fintype.card (TaxonPair X) : ℝ) + (Fintype.card X : ℝ) - 1) <
      ω * ((3 - 2 * (Ω / ω)) * (Fintype.card (TaxonPair X) : ℝ) +
        (3 / 2 : ℝ) * (Fintype.card X : ℝ) - 2))
    (x : TropicalTorus (TaxonPair X)) :
    ω * ((Fintype.card (TaxonPair X) : ℝ) + (Fintype.card X : ℝ) - 1) /
        ((Fintype.card (TaxonPair X) : ℝ) - 1) <
      fermatWeberScore C x := by
  have hN : (3 : ℝ) ≤ Fintype.card X := by exact_mod_cast hcard
  have hn : (3 : ℝ) ≤ Fintype.card (TaxonPair X) := by
    exact_mod_cast TaxonPair.three_le_card hcard
  exact fermatWeberScore_mixedCluster_gt_of_lt hcard hω (mul_nonneg hω.le (by linarith)) hC_wb
    hmix hgap x

omit [DecidableEq X] in
private lemma gap_inequality_of_assumption (hcard : 3 ≤ Fintype.card X)
    {ω Ω : ℝ} (hω : 0 < ω) {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m)
    (hassump : Ω / ω < 1 + ((Fintype.card (TaxonPair X) : ℝ) + (Fintype.card X : ℝ) - 1) /
      (4 * (Fintype.card (TaxonPair X) : ℝ) *
        (2 * (Fintype.card (TaxonPair X) : ℝ) - (Fintype.card X : ℝ) + 1) *
        ((Fintype.card (TaxonPair X) : ℝ) - 1) * (2 + Real.log k) * (m : ℝ))) :
    ω * ((Fintype.card (TaxonPair X) : ℝ) + (Fintype.card X : ℝ) - 1) <
      ω * ((3 - 2 * (Ω / ω)) * (Fintype.card (TaxonPair X) : ℝ) +
        (3 / 2 : ℝ) * (Fintype.card X : ℝ) - 2) := by
  let N : ℝ := Fintype.card X; let n : ℝ := Fintype.card (TaxonPair X)
  have hN3 : (3 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hcard
  have h2n : 2 * n = N * (N - 1) := two_mul_card_taxonPair (by omega)
  have hn3 : (3 : ℝ) ≤ n := by nlinarith
  have hlog2 : (2 : ℝ) ≤ 2 + Real.log k := by
    linarith [Real.log_nonneg (by exact_mod_cast hk : (1 : ℝ) ≤ k)]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2n_pos : 0 < 2 * n - N + 1 := by
    have : 2 * n - N + 1 = (N - 1) ^ 2 := by linear_combination h2n
    nlinarith
  have hprod1 : (4 : ℝ) ≤ (N - 2) * (n - 1) * (2 + Real.log k) * m := by
    have : (2 : ℝ) ≤ (N - 2) * (n - 1) := by nlinarith
    have : (4 : ℝ) ≤ (N - 2) * (n - 1) * (2 + Real.log k) := by nlinarith
    nlinarith
  have hpoly : n + N - 1 < (N - 2) * (2 * n - N + 1) * (n - 1) * (2 + Real.log k) * m := by
    nlinarith [mul_le_mul_of_nonneg_right hprod1 h2n_pos.le]
  have h4n_pos : 0 < 4 * n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hlk : 0 < 2 + Real.log k := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hden_pos : 0 < 4 * n * (2 * n - N + 1) * (n - 1) * (2 + Real.log k) * m := by positivity
  have hfrac_lt : (n + N - 1) / (4 * n * (2 * n - N + 1) * (n - 1) * (2 + Real.log k) * m) <
      (N - 2) / (4 * n) := by rw [div_lt_div_iff₀ hden_pos h4n_pos]; nlinarith
  have hmul_lt : (Ω / ω - 1) * (4 * n) < N - 2 :=
    (lt_div_iff₀ h4n_pos).mp (by linarith [hassump, hfrac_lt])
  exact mul_lt_mul_of_pos_left (by linarith) hω

/-- **Alternative-clustering loss bound** (`claim:other-clustering`): under the normalized
assumption, any partition `P'` of `S` into at most `(coarseTypeClusters S).card` nonempty
clusters with `P' ≠ coarseTypeClusters S` has strictly greater partition loss than
`ω * (n + N - 1) / (n - 1)`. -/
theorem other_clustering_tropPartitionLoss_gt (hcard : 3 ≤ Fintype.card X)
    {ω Ω : ℝ} (hω : 0 < ω) {S : Finset (TropicalTorus (TaxonPair X))} (hS_ne : S.Nonempty)
    (hS : isWellBoundedBinaryTreeSet ω Ω S) {k : ℕ} (hk : 1 ≤ k)
    (hassump : Ω / ω < 1 + ((Fintype.card (TaxonPair X) : ℝ) + (Fintype.card X : ℝ) - 1) /
      (4 * (Fintype.card (TaxonPair X) : ℝ) *
        (2 * (Fintype.card (TaxonPair X) : ℝ) - (Fintype.card X : ℝ) + 1) *
        ((Fintype.card (TaxonPair X) : ℝ) - 1) * (2 + Real.log k) * (S.card : ℝ)))
    {P' : Finset (Finset (TropicalTorus (TaxonPair X)))}
    (hP'_ne : ∀ C ∈ P', C.Nonempty)
    (hP'_union : (by classical exact P'.biUnion id) = S)
    (hP'_card : P'.card ≤ (coarseTypeClusters S).card)
    (hdiff : P' ≠ coarseTypeClusters S) :
    ω * ((Fintype.card (TaxonPair X) : ℝ) + (Fintype.card X : ℝ) - 1) /
        ((Fintype.card (TaxonPair X) : ℝ) - 1) <
      tropPartitionLoss P' := by
  classical
  have hgap := gap_inequality_of_assumption hcard hω hk hS_ne.card_pos hassump
  have hmix : ∃ C ∈ P', ∃ q₁ ∈ C, ∃ q₂ ∈ C, torusCoarseType q₁ ≠ torusCoarseType q₂ := by
    by_contra hnomix; push Not at hnomix
    have hpure : ∀ C ∈ P', ∃ G ∈ coarseTypeClusters S, C ⊆ G := fun C hC ↦ by
      obtain ⟨q₀, hq₀C⟩ := hP'_ne C hC
      exact ⟨S.filter fun s ↦ torusCoarseType s = torusCoarseType q₀,
        mem_coarseTypeClusters_iff.mpr
          ⟨q₀, hP'_union ▸ Finset.mem_biUnion.mpr ⟨C, hC, hq₀C⟩, rfl⟩,
        fun q hqC ↦ Finset.mem_filter.mpr
          ⟨hP'_union ▸ Finset.mem_biUnion.mpr ⟨C, hC, hqC⟩, hnomix C hC q hqC q₀ hq₀C⟩⟩
    let g C := if hC : C ∈ P' then Classical.choose (hpure C hC) else ∅
    have hg_mem : ∀ C ∈ P', g C ∈ coarseTypeClusters S ∧ C ⊆ g C := fun C hC ↦ by
      rw [show g C = Classical.choose (hpure C hC) from dite_eq_left hC]
      exact Classical.choose_spec (hpure C hC)
    have hg_surj : Set.SurjOn g ↑P' ↑(coarseTypeClusters S) := fun G hG ↦ by
      obtain ⟨x, hxG⟩ := coarseTypeClusters_nonempty_of_mem hG
      obtain ⟨C, hC, hxC⟩ :=
        Finset.mem_biUnion.mp (hP'_union ▸ subset_of_mem_coarseTypeClusters hG hxG)
      refine ⟨C, Finset.mem_coe.mpr hC, ?_⟩; by_contra hne
      exact Finset.disjoint_left.mp
        (pairwiseDisjoint_coarseTypeClusters S (hg_mem C hC).1 hG hne) ((hg_mem C hC).2 hxC) hxG
    have hg_inj : Set.InjOn g ↑P' := Finset.injOn_of_surjOn_of_card_le g
      (fun C hC ↦ Finset.mem_coe.mpr (hg_mem C hC).1) hg_surj
      (le_antisymm hP'_card (Finset.card_le_card_of_surjOn g hg_surj)).le
    have hC_eq_g : ∀ C ∈ P', C = g C := fun C hC ↦
      Finset.Subset.antisymm (hg_mem C hC).2 fun x hxG ↦ by
        obtain ⟨C', hC', hxC'⟩ := Finset.mem_biUnion.mp
          (hP'_union ▸ subset_of_mem_coarseTypeClusters (hg_mem C hC).1 hxG)
        have hg_eq : g C' = g C := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (pairwiseDisjoint_coarseTypeClusters S (hg_mem C' hC').1 (hg_mem C hC).1 hne)
            ((hg_mem C' hC').2 hxC') hxG
        rwa [← hg_inj hC' hC hg_eq]
    apply hdiff; ext D
    exact ⟨fun hD ↦ hC_eq_g D hD ▸ (hg_mem D hD).1, fun hD ↦ by
      obtain ⟨C, hC, rfl⟩ := hg_surj hD; rwa [← hC_eq_g C (Finset.mem_coe.mp hC)]⟩
  obtain ⟨C, hC, q₁, hq₁, q₂, hq₂, hne⟩ := hmix
  have hC_wb : isWellBoundedBinaryTreeSet ω Ω C := isWellBoundedBinaryTreeSet_iff.mpr fun q hq ↦
    isWellBoundedBinaryTreeSet_iff.mp hS q (hP'_union ▸ Finset.mem_biUnion.mpr ⟨C, hC, hq⟩)
  rw [tropPartitionLoss_def]
  exact (fermatWeberScore_mixedCluster_gt hcard hω hC_wb ⟨q₁, hq₁, q₂, hq₂, hne⟩
    hgap (tropicalMedian C)).trans_le
    (Finset.single_le_sum (fun D _ ↦ fermatWeberScore_nonneg D (tropicalMedian D)) hC)

end ClaimTwo

/-! ### Main Theorem (`thm:tropicalk-means`): Coarse-Type Recovery by Tropical $k$-Means++ -/

section MainRecoveryTheorem

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Main Recovery Theorem** (`thm:tropicalk-means`): for a nonempty finite well-bounded binary
tree dataset `S` on `N ≥ 3` taxa with depth bounds `0 < ω` and `Ω` and
`k = (coarseTypeClusters S).card` coarse-type clusters satisfying the normalized condition:
(a) `coarseTypeClusters S` has loss at most `2 * (2 * n - N + 1) * (Ω - ω) * S.card`;
(b) any assignment `a` with `tropLloydClusters S a ≠ coarseTypeClusters S` has strictly greater
loss `Lmin = ω * (n + N - 1) / (n - 1) < tropLloydLoss S a`;
(c) the expected final loss `E` satisfies
`E ≤ 4 * n * (2 * n - N + 1) * (2 + log k) * (Ω - ω) * S.card < Lmin`;
(d) by Markov's inequality, tropical `k`-means++ recovers `coarseTypeClusters S` with
probability at least `1 - E / Lmin > 0`. -/
theorem tropicalKMeansPP_recovery (hcard : 3 ≤ Fintype.card X)
    {ω Ω : ℝ} (hω : 0 < ω) {S : Finset (TropicalTorus (TaxonPair X))} (hS_ne : S.Nonempty)
    (hS : isWellBoundedBinaryTreeSet ω Ω S)
    {k : ℕ} [NeZero k] (hk_eq : (coarseTypeClusters S).card = k)
    (hassump : Ω / ω < 1 + ((Fintype.card (TaxonPair X) : ℝ) + (Fintype.card X : ℝ) - 1) /
      (4 * (Fintype.card (TaxonPair X) : ℝ) *
        (2 * (Fintype.card (TaxonPair X) : ℝ) - (Fintype.card X : ℝ) + 1) *
        ((Fintype.card (TaxonPair X) : ℝ) - 1) * (2 + Real.log k) * (S.card : ℝ))) :
    let Lmin := ω * ((Fintype.card (TaxonPair X) : ℝ) + (Fintype.card X : ℝ) - 1) /
      ((Fintype.card (TaxonPair X) : ℝ) - 1)
    let μ := kmeansPPCentersPMF S hS_ne tropicalAsymDist (k - 1)
    let E := pmfExpectation μ fun c₀ ↦ tropLloydLoss S (tropKMeansPPFinalAssign S c₀)
    let ν := μ.map fun c₀ ↦ tropLloydClusters S (tropKMeansPPFinalAssign S c₀)
    tropPartitionLoss (coarseTypeClusters S) ≤
        2 * (2 * (Fintype.card (TaxonPair X) : ℝ) - (Fintype.card X : ℝ) + 1) *
          (Ω - ω) * (S.card : ℝ) ∧
      (∀ a : {s // s ∈ S} → Fin k,
        tropLloydClusters S a ≠ coarseTypeClusters S → Lmin < tropLloydLoss S a) ∧
      E ≤ 4 * (Fintype.card (TaxonPair X) : ℝ) *
          (2 * (Fintype.card (TaxonPair X) : ℝ) - (Fintype.card X : ℝ) + 1) *
          (2 + Real.log k) * (Ω - ω) * (S.card : ℝ) ∧
      E < Lmin ∧
      1 - E / Lmin ≤ (ν (coarseTypeClusters S)).toReal ∧
      0 < ν (coarseTypeClusters S) := by
  classical
  intro Lmin μ E ν
  have hk1 : 1 ≤ k := NeZero.pos k
  have hcard2 : 2 ≤ Fintype.card X := by omega
  have hN3 : (3 : ℝ) ≤ Fintype.card X := by exact_mod_cast hcard
  have hn3 : (3 : ℝ) ≤ Fintype.card (TaxonPair X) := by
    exact_mod_cast TaxonPair.three_le_card hcard
  have h2n := two_mul_card_taxonPair (by omega : 1 ≤ Fintype.card X)
  have hLmin_pos : 0 < Lmin := div_pos (mul_pos hω (by linarith)) (by linarith)
  have hclaim1 := (coarseTypeClusters_tropPartitionLoss_le hcard2 hω hS).2
  have hother : ∀ a : {s // s ∈ S} → Fin k,
      tropLloydClusters S a ≠ coarseTypeClusters S → Lmin < tropLloydLoss S a := fun a hne ↦ by
    have hbiU : (tropLloydClusters S a).biUnion id = S := by
      ext q; rw [Finset.mem_biUnion]
      exact ⟨fun ⟨_, hC, hqC⟩ ↦
          let ⟨_, _, hj⟩ := (mem_tropLloydClusters_iff S a _).mp hC
          lloydCluster_subset S a _ (hj ▸ hqC),
        fun hqS ↦ have hqm := (mem_lloydCluster_iff S a _ q).mpr ⟨hqS, rfl⟩
          ⟨_, (mem_tropLloydClusters_iff S a _).mpr ⟨⟨q, hqm⟩, _, rfl⟩, hqm⟩⟩
    have hcl : (tropLloydClusters S a).card ≤ k := by
      rw [tropLloydClusters_def]; refine (Finset.card_filter_le _ _).trans ?_
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_image_le
        (s := (Finset.univ : Finset (Fin k))) (f := lloydCluster S a)
    rw [tropLloydLoss_eq_tropPartitionLoss]
    exact other_clustering_tropPartitionLoss_gt hcard hω hS_ne hS hk1 hassump
      (fun C hC ↦ ((mem_tropLloydClusters_iff S a C).mp hC).1) hbiU (hcl.trans hk_eq.symm.le) hne
  have hopt_le : optTropMultiCenterLoss S k ≤
      2 * (2 * (Fintype.card (TaxonPair X) : ℝ) - (Fintype.card X : ℝ) + 1) *
        (Ω - ω) * (S.card : ℝ) := by
    let e : {C // C ∈ coarseTypeClusters S} ≃ Fin k :=
      (Finset.equivFin (coarseTypeClusters S)).trans (finCongr hk_eq)
    let opt : Fin k → TropicalTorus (TaxonPair X) := fun j ↦ tropicalMedian (e.symm j).1
    refine ((optTropMultiCenterLoss_le S opt).trans ?_).trans hclaim1
    rw [tropMultiCenterLoss_apply, tropPartitionLoss_def]
    conv_lhs => rw [← biUnion_coarseTypeClusters S]
    rw [Finset.sum_biUnion (pairwiseDisjoint_coarseTypeClusters S)]
    refine Finset.sum_le_sum fun C hC ↦ ?_; rw [fermatWeberScore_apply]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hopt_j : opt (e ⟨C, hC⟩) = tropicalMedian C := by
      dsimp [opt]; rw [Equiv.symm_apply_apply]
    rw [← hopt_j]; exact Finset.inf'_le (fun i ↦ tropicalAsymDist s (opt i)) (Finset.mem_univ _)
  have hlog_pos : 0 < 2 + Real.log k := by
    linarith [Real.log_nonneg (by exact_mod_cast hk1 : (1 : ℝ) ≤ k)]
  have hE_le : E ≤ 4 * (Fintype.card (TaxonPair X) : ℝ) *
      (2 * (Fintype.card (TaxonPair X) : ℝ) - (Fintype.card X : ℝ) + 1) *
      (2 + Real.log k) * (Ω - ω) * (S.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hopt_le
      (mul_nonneg (mul_nonneg zero_le_two (by linarith : (0 : ℝ) ≤ Fintype.card (TaxonPair X)))
        hlog_pos.le)
    exact (tropicalKMeansPP_expected_loss_le_opt S hS_ne k).trans (hmul.trans_eq (by ring))
  have hE_lt : E < Lmin := by
    let n : ℝ := Fintype.card (TaxonPair X); let N : ℝ := Fintype.card X
    have hn1_pos : 0 < n - 1 := by dsimp [n]; linarith
    have h2n_pos : 0 < 2 * n - N + 1 := by
      have : 2 * n - N + 1 = (N - 1) ^ 2 := by linear_combination h2n
      nlinarith
    have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
    have hden_pos : 0 < 4 * n * (2 * n - N + 1) * (n - 1) * (2 + Real.log k) * S.card := by
      positivity
    have hmul_sub := (lt_div_iff₀ hden_pos).mp (by linarith [hassump] :
      Ω / ω - 1 < (n + N - 1) / (4 * n * (2 * n - N + 1) * (n - 1) * (2 + Real.log k) * S.card))
    have hOm : (Ω / ω - 1) * ω = Ω - ω := by field_simp [hω.ne']
    have h1 := mul_lt_mul_of_pos_right hmul_sub hω
    have h2 : 4 * n * (2 * n - N + 1) * (2 + Real.log k) * (Ω - ω) * S.card * (n - 1) <
        ω * (n + N - 1) := by
      have hlhs : 4 * n * (2 * n - N + 1) * (2 + Real.log k) * (Ω - ω) * S.card * (n - 1) =
          (Ω - ω) * (4 * n * (2 * n - N + 1) * (n - 1) * (2 + Real.log k) * S.card) := by ring
      have hmid : (Ω - ω) * (4 * n * (2 * n - N + 1) * (n - 1) * (2 + Real.log k) * S.card) =
          (Ω / ω - 1) * (4 * n * (2 * n - N + 1) * (n - 1) * (2 + Real.log k) * S.card) * ω := by
        rw [← hOm]; ring
      have hrhs : (n + N - 1) * ω = ω * (n + N - 1) := mul_comm _ _
      linarith
    exact hE_le.trans_lt ((lt_div_iff₀ hn1_pos).mpr h2)
  let F := Fintype.piFinset fun _ : Fin ((k - 1) + 1) ↦ S
  let G := insert (coarseTypeClusters S)
    (F.image fun c₀ ↦ tropLloydClusters S (tropKMeansPPFinalAssign S c₀))
  have hsupp_F := support_kmeansPPCentersPMF_subset_piFinset S hS_ne tropicalAsymDist (k - 1)
  have hsupp_G : ν.support ⊆ (G : Set _) := fun P hP ↦ by
    rw [PMF.support_map] at hP; obtain ⟨c₀, _, rfl⟩ := hP
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hsupp_F ‹_›)))
  have hk_succ : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos hk1
  have hsep : ∀ P ∈ G, P ≠ coarseTypeClusters S → Lmin ≤ tropPartitionLoss P := fun P hP hne ↦ by
    rcases Finset.mem_insert.mp hP with rfl | hmem
    · exact absurd rfl hne
    · obtain ⟨c₀, _, rfl⟩ := Finset.mem_image.mp hmem
      have hcl_eq : tropLloydClusters S (Fin.cast hk_succ ∘ tropKMeansPPFinalAssign S c₀) =
          tropLloydClusters S (tropKMeansPPFinalAssign S c₀) := by
        ext D; simp only [mem_tropLloydClusters_iff]
        refine and_congr_right fun _ ↦ ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast hk_succ.symm j, ?_⟩,
          fun ⟨j, hj⟩ ↦ ⟨Fin.cast hk_succ j, ?_⟩⟩ <;>
        · rw [← hj]; ext s; simp only [mem_lloydCluster_iff, Function.comp_apply]
          exact exists_congr fun _ ↦ by simp [Fin.ext_iff]
      rw [← hcl_eq, ← tropLloydLoss_eq_tropPartitionLoss]; exact (hother _ (hcl_eq ▸ hne)).le
  have hE_eq : pmfFinsetExpectation ν G tropPartitionLoss = E := by
    dsimp only [E, ν]
    rw [pmfFinsetExpectation_map hsupp_F (fun c₀ hc₀ ↦
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc₀)),
      pmfExpectation_eq_pmfFinsetExpectation hsupp_F,
      pmfFinsetExpectation_apply, pmfFinsetExpectation_apply]
    exact Finset.sum_congr rfl fun c₀ _ ↦ by
      rw [Function.comp_apply, tropLloydLoss_eq_tropPartitionLoss]
  have hmarkov := markov_recovery_of_pmfFinsetExpectation_lt hsupp_G
    (fun P _ ↦ tropPartitionLoss_nonneg P) hLmin_pos hsep (hE_eq.symm ▸ hE_lt)
  rw [hE_eq] at hmarkov; exact ⟨hclaim1, hother, hE_le, hE_lt, hmarkov.1, hmarkov.2⟩

/-- Tree-dataset form of `tropicalKMeansPP_recovery` applied to `S := 𝓣.image treeVec` for a
nonempty finite set `𝓣` of well-bounded binary equidistant trees. -/
theorem tropicalKMeansPP_recovery_of_trees (hcard : 3 ≤ Fintype.card X)
    {ω Ω : ℝ} (hω : 0 < ω) {𝓣 : Finset (CladeEquidistantTree X)} (h𝓣_ne : 𝓣.Nonempty)
    (hbin : ∀ t ∈ 𝓣, t.IsBinary) (hmin : ∀ t ∈ 𝓣, ω ≤ t.minInnerDepth)
    (hmax : ∀ t ∈ 𝓣, t.maxInnerDepth ≤ Ω) {k : ℕ} [NeZero k]
    (hk_eq : (coarseTypeClusters (@Finset.image _ _ (Classical.decEq _) treeVec 𝓣)).card = k)
    (hassump : Ω / ω < 1 + ((Fintype.card (TaxonPair X) : ℝ) + (Fintype.card X : ℝ) - 1) /
      (4 * (Fintype.card (TaxonPair X) : ℝ) *
        (2 * (Fintype.card (TaxonPair X) : ℝ) - (Fintype.card X : ℝ) + 1) *
        ((Fintype.card (TaxonPair X) : ℝ) - 1) * (2 + Real.log k) *
        ((@Finset.image _ _ (Classical.decEq _) treeVec 𝓣).card : ℝ))) :
    let S := @Finset.image _ _ (Classical.decEq _) treeVec 𝓣
    let Lmin := ω * ((Fintype.card (TaxonPair X) : ℝ) + (Fintype.card X : ℝ) - 1) /
      ((Fintype.card (TaxonPair X) : ℝ) - 1)
    let μ := kmeansPPCentersPMF S (by classical exact h𝓣_ne.image treeVec)
      tropicalAsymDist (k - 1)
    let E := pmfExpectation μ fun c₀ ↦ tropLloydLoss S (tropKMeansPPFinalAssign S c₀)
    let ν := μ.map fun c₀ ↦ tropLloydClusters S (tropKMeansPPFinalAssign S c₀)
    tropPartitionLoss (coarseTypeClusters S) ≤
        2 * (2 * (Fintype.card (TaxonPair X) : ℝ) - (Fintype.card X : ℝ) + 1) *
          (Ω - ω) * (S.card : ℝ) ∧
      (∀ a : {s // s ∈ S} → Fin k,
        tropLloydClusters S a ≠ coarseTypeClusters S → Lmin < tropLloydLoss S a) ∧
      E ≤ 4 * (Fintype.card (TaxonPair X) : ℝ) *
          (2 * (Fintype.card (TaxonPair X) : ℝ) - (Fintype.card X : ℝ) + 1) *
          (2 + Real.log k) * (Ω - ω) * (S.card : ℝ) ∧
      E < Lmin ∧
      1 - E / Lmin ≤ (ν (coarseTypeClusters S)).toReal ∧
      0 < ν (coarseTypeClusters S) := by
  classical
  exact tropicalKMeansPP_recovery hcard hω (by convert h𝓣_ne.image treeVec)
    (isWellBoundedBinaryTreeSet_image_treeVec hbin hmin hmax) hk_eq hassump

end MainRecoveryTheorem

/-! ### Joint Non-Vacuity Witness for the Recovery Theorem -/

section NonVacuityWitness

private lemma exists_balTree (cl : Finset (Finset (Fin 4))) (A₀ B₀ : Finset (Fin 4))
    (hu : Finset.univ ∈ cl := by decide) (hs : ∀ x : Fin 4, {x} ∈ cl := by decide)
    (hne : ∀ C ∈ cl, C.Nonempty := by decide)
    (hlam : ∀ C₁ ∈ cl, ∀ C₂ ∈ cl, C₁ ⊆ C₂ ∨ C₂ ⊆ C₁ ∨ Disjoint C₁ C₂ := by decide)
    (hnun : ∀ C ∈ cl, 1 < C.card →
      ∃ C₁ ∈ cl, ∃ C₂ ∈ cl, C₁ ⊂ C ∧ C₂ ⊂ C ∧ C₁ ≠ C₂ := by decide)
    (hAu : Finset.univ ≠ A₀ := by decide) (hBu : Finset.univ ≠ B₀ := by decide)
    (hBA : B₀ ≠ A₀ := by decide)
    (hcases : ∀ C₁ ∈ cl, ∀ C₂ ∈ cl, 1 < C₁.card → C₁ ⊂ C₂ →
      (C₁ = A₀ ∧ C₂ = Finset.univ) ∨ (C₁ = B₀ ∧ C₂ = Finset.univ) := by decide)
    (hAcl : A₀ ∈ cl := by decide) (hBcl : B₀ ∈ cl := by decide)
    (hAc : 1 < A₀.card := by decide) (hBc : 1 < B₀.card := by decide)
    (hbin : ∀ C ∈ cl, 1 < C.card →
      (cl.filter fun D ↦ D ⊂ C ∧ ∀ E ∈ cl, E ⊂ C → D ⊆ E → E = D).card = 2 := by decide)
    (hct : (cl.filter fun D ↦ D ⊂ Finset.univ ∧
      ∀ E ∈ cl, E ⊂ Finset.univ → D ⊆ E → E = D) = {A₀, B₀} := by decide)
    (hnric : (cl.filter fun D ↦ 1 < D.card ∧ D ≠ Finset.univ) = {A₀, B₀} := by decide)
    (hic : (cl.filter fun D ↦ 1 < D.card) = {Finset.univ, A₀, B₀} := by decide)
    {dA dB : ℝ} (hdA : 0 < dA) (hdle : dA ≤ dB) :
    ∃ t : CladeEquidistantTree (Fin 4),
      t.IsBinary ∧ t.coarseType = {A₀, B₀} ∧ t.minInnerDepth = dA ∧ t.maxInnerDepth = dB := by
  have hdB : 0 < dB := hdA.trans_le hdle
  let t : CladeEquidistantTree (Fin 4) :=
    { height := dB, clades := cl
      innerDepth := fun C ↦ if C = A₀ then dA else if C = B₀ then dB else 0
      univ_mem := hu, singleton_mem := hs, nonempty_of_mem := hne, laminar := hlam
      non_unary := hnun
      depth_univ := by simp [hAu, hBu]
      depth_strict_mono := fun C₁ h₁ C₂ h₂ hc₁ hss ↦ by
        rcases hcases C₁ h₁ C₂ h₂ hc₁ hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hAu, hBu, hdA]
        · simp [hBA, hAu, hBu, hdB]
      depth_default := fun C hC ↦ by
        have hA : C ≠ A₀ := fun e ↦ by subst e; rcases hC with h | h <;> [exact h hAcl; omega]
        have hB : C ≠ B₀ := fun e ↦ by subst e; rcases hC with h | h <;> [exact h hBcl; omega]
        simp [hA, hB] }
  have hdA' : t.innerDepth A₀ = dA := by simp [t]
  have hdB' : t.innerDepth B₀ = dB := by simp [t, hBA]
  have hnric' : t.nonRootInnerClades = {A₀, B₀} := by rw [t.nonRootInnerClades_def]; exact hnric
  have hic' : t.innerClades = {Finset.univ, A₀, B₀} := by rw [t.innerClades_def]; exact hic
  refine ⟨t, fun C hC hc ↦ by rw [t.maxProperSubclades_def]; exact hbin C hC hc,
    by rw [t.coarseType_def, t.maxProperSubclades_def]; exact hct, ?_, ?_⟩
  · have hne' : t.nonRootInnerClades.Nonempty := ⟨A₀, by rw [hnric']; simp⟩
    rw [t.minInnerDepth_def]; simp only [hne', ↓reduceDIte]
    refine le_antisymm ((Finset.inf'_le t.innerDepth (by rw [hnric']; simp)).trans_eq hdA')
      (Finset.le_inf' hne' _ fun C hC ↦ ?_)
    rw [hnric', Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> [exact hdA'.ge; exact hdB'.symm ▸ hdle]
  · have hne' : t.innerClades.Nonempty := ⟨B₀, by rw [hic']; simp⟩
    rw [t.maxInnerDepth_def]; simp only [hne', ↓reduceDIte]
    refine le_antisymm (Finset.sup'_le hne' _ fun C hC ↦ ?_)
      (hdB'.symm.trans_le (Finset.le_sup' t.innerDepth (by rw [hic']; simp)))
    rw [hic', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · exact t.depth_univ.symm ▸ hdB.le
    · exact hdA'.symm ▸ hdle
    · exact hdB'.le

/-- Joint non-vacuity witness for `tropicalKMeansPP_recovery` on `Fin 4` (`N = 4`, `n = 6`,
`k = 2`, `S.card = 3`, `ω = 1`, `Ω = 1 + 1 / 2000`): all hypotheses hold simultaneously with
non-degenerate `0 < ω < Ω`, distinct points in `S`, two coarse types, and the full conclusion
of `tropicalKMeansPP_recovery` holds. -/
theorem exists_thmTropicalKMeans_witness :
    ∃ (ω Ω : ℝ) (S : Finset (TropicalTorus (TaxonPair (Fin 4)))) (hS_ne : S.Nonempty)
      (k : ℕ) (_ : NeZero k),
      0 < ω ∧ ω < Ω ∧ S.card = 3 ∧ (coarseTypeClusters S).card = k ∧ k = 2 ∧
      isWellBoundedBinaryTreeSet ω Ω S ∧
      Ω / ω < 1 + ((Fintype.card (TaxonPair (Fin 4)) : ℝ) + (Fintype.card (Fin 4) : ℝ) - 1) /
        (4 * (Fintype.card (TaxonPair (Fin 4)) : ℝ) *
          (2 * (Fintype.card (TaxonPair (Fin 4)) : ℝ) - (Fintype.card (Fin 4) : ℝ) + 1) *
          ((Fintype.card (TaxonPair (Fin 4)) : ℝ) - 1) * (2 + Real.log k) * (S.card : ℝ)) ∧
      let Lmin := ω * ((Fintype.card (TaxonPair (Fin 4)) : ℝ) + (Fintype.card (Fin 4) : ℝ) - 1) /
        ((Fintype.card (TaxonPair (Fin 4)) : ℝ) - 1)
      let μ := kmeansPPCentersPMF S hS_ne tropicalAsymDist (k - 1)
      let E := pmfExpectation μ fun c₀ ↦ tropLloydLoss S (tropKMeansPPFinalAssign S c₀)
      let ν := μ.map fun c₀ ↦ tropLloydClusters S (tropKMeansPPFinalAssign S c₀)
      1 - E / Lmin ≤ (ν (coarseTypeClusters S)).toReal ∧ 0 < ν (coarseTypeClusters S) := by
  let cl1 : Finset (Finset (Fin 4)) := {Finset.univ, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}}
  let cl2 : Finset (Finset (Fin 4)) := {Finset.univ, {0, 2}, {1, 3}, {0}, {1}, {2}, {3}}
  classical
  obtain ⟨t₁, hb₁, hct₁, hmin₁, hmax₁⟩ := exists_balTree cl1 {0, 1} {2, 3}
    (dA := (1 : ℝ)) (dB := (1 : ℝ)) (hdA := by norm_num) (hdle := by norm_num)
  obtain ⟨t₂, hb₂, hct₂, hmin₂, hmax₂⟩ := exists_balTree cl1 {0, 1} {2, 3}
    (dA := (1 + 1 / 4000 : ℝ)) (dB := (1 + 1 / 2000 : ℝ))
    (hdA := by norm_num) (hdle := by norm_num)
  obtain ⟨t₃, hb₃, hct₃, hmin₃, hmax₃⟩ := exists_balTree cl2 {0, 2} {1, 3}
    (dA := (1 : ℝ)) (dB := (1 : ℝ)) (hdA := by norm_num) (hdle := by norm_num)
  have h12 : treeVec t₁ ≠ treeVec t₂ := fun h ↦ by
    obtain ⟨_, hlam⟩ := (treeVec_eq_iff (by decide : 2 ≤ Fintype.card (Fin 4)) t₁ t₂).mp h
    have hm : t₁.minInnerDepth = t₂.minInnerDepth := by rw [← hlam, t₁.shiftHeight_minInnerDepth]
    rw [hmin₁, hmin₂] at hm; norm_num at hm
  have hct12 : torusCoarseType (treeVec t₁) = torusCoarseType (treeVec t₂) := by
    rw [torusCoarseType_treeVec (by decide), torusCoarseType_treeVec (by decide), hct₁, hct₂]
  have hct13 : torusCoarseType (treeVec t₁) ≠ torusCoarseType (treeVec t₃) := by
    rw [torusCoarseType_treeVec (by decide), torusCoarseType_treeVec (by decide), hct₁, hct₃]
    decide
  have h13 : treeVec t₁ ≠ treeVec t₃ := fun h ↦ hct13 (congrArg torusCoarseType h)
  have h23 : treeVec t₂ ≠ treeVec t₃ := fun h ↦ hct13 (hct12.trans (congrArg torusCoarseType h))
  let S : Finset (TropicalTorus (TaxonPair (Fin 4))) := {treeVec t₁, treeVec t₂, treeVec t₃}
  have hS_ne : S.Nonempty := ⟨treeVec t₁, by simp [S]⟩
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hwb : isWellBoundedBinaryTreeSet (1 : ℝ) (1 + 1 / 2000) S :=
    isWellBoundedBinaryTreeSet_iff.mpr fun q hq ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨t₁, rfl, hb₁, hmin₁.ge, by linarith⟩
      · exact ⟨t₂, rfl, hb₂, by linarith, hmax₂.le⟩
      · exact ⟨t₃, rfl, hb₃, hmin₃.ge, by linarith⟩
  let C₁ : Finset (TropicalTorus (TaxonPair (Fin 4))) := {treeVec t₁, treeVec t₂}
  let C₂ : Finset (TropicalTorus (TaxonPair (Fin 4))) := {treeVec t₃}
  have hC₁_eq : (S.filter fun s ↦ torusCoarseType s = torusCoarseType (treeVec t₁)) = C₁ := by
    ext q; simp only [S, C₁, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hq, hct⟩ ↦ hq.elim Or.inl (·.elim Or.inr fun e ↦ absurd (e ▸ hct.symm) hct13),
      fun hq ↦ hq.elim (fun e ↦ ⟨Or.inl e, e ▸ rfl⟩) fun e ↦ ⟨Or.inr (Or.inl e), e ▸ hct12.symm⟩⟩
  have hC₂_eq : (S.filter fun s ↦ torusCoarseType s = torusCoarseType (treeVec t₃)) = C₂ := by
    ext q; simp only [S, C₂, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hq, hct⟩ ↦ hq.elim (fun e ↦ absurd (e ▸ hct) hct13)
        (·.elim (fun e ↦ absurd (hct12.trans (e ▸ hct)) hct13) id),
      fun hq ↦ ⟨Or.inr (Or.inr hq), hq ▸ rfl⟩⟩
  have hclust_eq : coarseTypeClusters S = {C₁, C₂} := by
    ext C; rw [mem_coarseTypeClusters_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h.elim (fun e ↦ ⟨treeVec t₁, by simp [S], e ▸ hC₁_eq.symm⟩)
      (fun e ↦ ⟨treeVec t₃, by simp [S], e ▸ hC₂_eq.symm⟩)⟩
    rintro ⟨q, hq, rfl⟩; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact Or.inl hC₁_eq
    · left; rw [← hC₁_eq]; exact Finset.filter_congr fun _ _ ↦ by rw [hct12]
    · exact Or.inr hC₂_eq
  have hC₁₂ : C₁ ≠ C₂ := fun h ↦ by
    have hm : treeVec t₁ ∈ C₂ := h ▸ (by simp [C₁] : treeVec t₁ ∈ C₁)
    exact h13 (by simpa [C₂] using hm)
  have hclust_card : (coarseTypeClusters S).card = 2 := by rw [hclust_eq, Finset.card_pair hC₁₂]
  have hn6 : Fintype.card (TaxonPair (Fin 4)) = 6 := by
    rw [TaxonPair.card_taxonPair, Fintype.card_fin]; decide
  have hassump : (1 + 1 / 2000 : ℝ) / 1 < 1 + ((Fintype.card (TaxonPair (Fin 4)) : ℝ) +
      (Fintype.card (Fin 4) : ℝ) - 1) / (4 * (Fintype.card (TaxonPair (Fin 4)) : ℝ) *
        (2 * (Fintype.card (TaxonPair (Fin 4)) : ℝ) - (Fintype.card (Fin 4) : ℝ) + 1) *
        ((Fintype.card (TaxonPair (Fin 4)) : ℝ) - 1) *
        (2 + Real.log (2 : ℕ)) * (S.card : ℝ)) := by
    rw [hn6, Fintype.card_fin, hS_card]
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have hden_le : (4 * (6 : ℝ) * (2 * 6 - 4 + 1) * (6 - 1) * (2 + Real.log 2) * 3 : ℝ) ≤
        4 * 6 * (2 * 6 - 4 + 1) * (6 - 1) * 3 * 3 := by nlinarith
    have hden_pos : (0 : ℝ) < 4 * 6 * (2 * 6 - 4 + 1) * (6 - 1) * (2 + Real.log 2) * 3 := by
      positivity
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6 + 4 - 1) hden_pos hden_le
    norm_num at hdiv ⊢; linarith
  have hrec := tropicalKMeansPP_recovery (by decide : 3 ≤ Fintype.card (Fin 4))
    (by norm_num : (0 : ℝ) < 1) hS_ne hwb (k := 2) hclust_card hassump
  exact ⟨1, 1 + 1 / 2000, S, hS_ne, 2, inferInstance, by norm_num, by norm_num, hS_card,
    hclust_card, rfl, hwb, hassump, hrec.2.2.2.2.1, hrec.2.2.2.2.2⟩

end NonVacuityWitness

end Papers.arxiv_2602_24095

end
