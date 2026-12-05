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

public import Papers.arxiv_2602_24095.CoarseType
public import Papers.arxiv_2602_24095.TropicalKMeans
import Mathlib.Tactic.FinCases

/-!
# Discrepancy Witnesses and Counterexamples for Tropical Tree Clustering

Formalizes concrete witnesses and counterexamples on phylogenetic trees and tropical tori for
Fabian Lenzen and Lena Weis, "Tropical $k$-means clustering for phylogenetic trees"
(`arXiv:2602.24095`, 2026), accompanying the formulations in `BergmanTrees.lean`,
`TropicalKMeans.lean`, `CoarseType.lean`, and `Recovery.lean` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_24095.counterexample_skewness_arg_order`:
  for $t = 0$ and $t' = -e_{p_0}$ in `bergmanFanKN (Fin 4)`, $d_\Delta(t', t) = 1 \neq 5$ and
  $d_\Delta(t, t') = 5$.
- `Papers.arxiv_2602_24095.counterexample_localOptimum_table`:
  exact values of the pairwise distances on `localOptSites` and optimal centroids, confirming the
  within-cluster distances and total losses $6$ vs $4$.
- `Papers.arxiv_2602_24095.counterexample_modifiedComaneciJoswig_step2`:
  (a) for all $\alpha \ge 2$, $d_\Delta(v_4, (9,-6,-3)^\top) = 21 > 12 = d_\Delta(v_4, v_6)$, so
  $v_4$ switches clusters at the second assignment step; (b) for all $2 \le \alpha \le 40$, $v_5$
  remains in the first cluster under coordinatewise maxima, showing $\alpha > 40$ is sharp on
  $[2, \infty)$.
- `Papers.arxiv_2602_24095.counterexample_withinCoarsePairs_inline_bound`:
  binary 4-taxon trees sharing a coarse type with
  $\iota = 3 > 9 / 5 = (2n - N + 1)2(\Omega - \omega)$.
- `Papers.arxiv_2602_24095.counterexample_nonbinary_diffCoarseType_lb`:
  non-binary and binary 4-taxon equidistant trees of distinct coarse types satisfying
  $d_\Delta(t, t') < 2(\eta(t) - \nu(t'))$.
- `Papers.arxiv_2602_24095.counterexample_raw_thm_tropicalkmeans`:
  three-tree binary dataset on `Fin 4` satisfying the unnormalized inequality with
  $\Omega - \omega$ in the denominator for which the coarse-type partition has strictly larger
  loss than an alternative partition and tropical $2$-means++ outputs it with probability below
  $1 / 8$.

## Source correspondence

- `notes.tex` (`arXiv:2602.24095`): L549–555 (skewness remark), L993–999 (`fig:local-optimum`),
  L1024–1033 (modified Comăneci–Joswig example), L1148 (`lem:upper-bound` inline display),
  L1182 (cross-coarse-type prose bound), and L1300–1304 (`thm:tropicalk-means`,
  `eq:tropicalk-means-assumption`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_24095

open PhylogeneticTree Tropical ProbabilityTheory

/-! ### 1. Pairwise Distance Table and Second Assignment Step on `TropicalTorus (Fin 3)` -/

section FinThreeDiscrepancies

private theorem fin3_le_max (f : Fin 3 → ℝ) (i : Fin 3) :
    f i ≤ max (f 0) (max (f 1) (f 2)) := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

private theorem fin3_sup'_eq_max (f : Fin 3 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (max (f 1) (f 2)) :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ fin3_le_max f i)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0))
      (max_le (Finset.le_sup' f (Finset.mem_univ 1)) (Finset.le_sup' f (Finset.mem_univ 2))))

private theorem fin3_asymDist_mk (x y : Fin 3 → ℝ) :
    tropicalAsymDist (TropicalTorus.mk x) (TropicalTorus.mk y) =
      (y 0 - x 0) + (y 1 - x 1) + (y 2 - x 2) +
        3 * max (x 0 - y 0) (max (x 1 - y 1) (x 2 - y 2)) := by
  rw [tropicalAsymDist_mk, rawTropicalAsymDist_of_nonempty,
    Fin.sum_univ_three, Fintype.card_fin, fin3_sup'_eq_max]; ring

/-- Pairwise tropical asymmetric distances on the four-site local-optimum configuration
`localOptSites` and optimal centroids `localOptC1Star`, `localOptC2Star`, giving
`(v₂, v₁) = 3`, `(v₂, c₁*) = 1`, `(v₁, c₂*) = 7`, `(v₂, c₂*) = 7`, `(v₃, c₁*) = 4`,
`(v₃, c₂*) = 1`, `(v₄, c₁*) = 4`, together with the within-cluster distances confirming total
losses `6` and `4`. -/
theorem counterexample_localOptimum_table :
    tropicalAsymDist localOptV2 localOptV1 = 3 ∧
      tropicalAsymDist localOptV2 localOptV1 ≠ 6 ∧
      tropicalAsymDist localOptV2 localOptC1Star = 1 ∧
      tropicalAsymDist localOptV2 localOptC1Star ≠ 2 ∧
      tropicalAsymDist localOptV1 localOptC2Star = 7 ∧
      tropicalAsymDist localOptV1 localOptC2Star ≠ 4 ∧
      tropicalAsymDist localOptV2 localOptC2Star = 7 ∧
      tropicalAsymDist localOptV3 localOptC1Star = 4 ∧
      tropicalAsymDist localOptV3 localOptC2Star = 1 ∧
      tropicalAsymDist localOptV4 localOptC1Star = 4 ∧
      tropicalAsymDist localOptV1 localOptC1Star = 1 ∧
      tropicalAsymDist localOptV4 localOptC2Star = 1 ∧
      tropicalAsymDist localOptV4 localOptV1 = 3 ∧
      tropicalAsymDist localOptV3 localOptV2 = 3 := by
  simp only [localOptV1_def, localOptV2_def, localOptV3_def, localOptV4_def,
    localOptC1Star_def, localOptC2Star_def, fin3_asymDist_mk]
  norm_num

private theorem cjMod_v5_ne_v3 (α : ℝ) : cjModV5 ≠ cjModV3 α := by
  intro heq; rw [cjModV5_def, cjModV3_def, TropicalTorus.mk_eq_mk_iff] at heq
  obtain ⟨c, hc⟩ := heq; have h0 := hc 0; have h1 := hc 1; dsimp at h0 h1; linarith

private theorem cjMod_step2_distances {α : ℝ} (hα : 2 ≤ α) :
    tropicalAsymDist cjModV1 cjModTargetMedian = 15 ∧
      tropicalAsymDist cjModV1 cjModV6 = 24 ∧
      tropicalAsymDist cjModV2 cjModTargetMedian = 12 ∧
      tropicalAsymDist cjModV2 cjModV6 = 48 ∧
      tropicalAsymDist (cjModV3 α) cjModTargetMedian = 15 + 3 * α ∧
      tropicalAsymDist (cjModV3 α) cjModV6 = 51 + 3 * α ∧
      tropicalAsymDist cjModV4 cjModTargetMedian = 21 ∧
      tropicalAsymDist cjModV4 cjModV6 = 12 ∧
      tropicalAsymDist cjModV5 cjModTargetMedian = 9 ∧
      tropicalAsymDist cjModV5 cjModV6 = 45 ∧
      tropicalAsymDist cjModV6 cjModTargetMedian = 21 ∧
      tropicalAsymDist cjModV6 cjModV6 = 0 := by
  simp only [cjModV1_def, cjModV2_def, cjModV3_def, cjModV4_def, cjModV5_def, cjModV6_def,
    cjModTargetMedian_def, fin3_asymDist_mk]; dsimp
  have hm1 : max (11 - α / 2 - 9) (max (-13 - α / 2 - -6) (2 + α - -3)) = 5 + α :=
    le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith)))
      ((by linarith : 5 + α ≤ 2 + α - -3).trans (le_max_of_le_right (le_max_right _ _)))
  have hm2 : max (11 - α / 2 - 16) (max (-13 - α / 2 - -1) (2 + α - -15)) = 17 + α :=
    le_antisymm (max_le (by linarith) (max_le (by linarith) (by linarith)))
      ((by linarith : 17 + α ≤ 2 + α - -15).trans (le_max_of_le_right (le_max_right _ _)))
  rw [hm1, hm2]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by ring, by ring,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Second-iteration behavior in the modified Comăneci–Joswig configuration:
(1) under tropical medians, for every `α ≥ 2`, `cjModV4` has distance `21` to
`cjModTargetMedian` and distance `12` to `cjModV6`, so `cjModV4` switches to cluster `1` at the
second assignment step with strictly smaller loss;
(2) under coordinatewise maxima `![cjModPwMax1 α, cjModV6]`, for every `2 ≤ α ≤ 40`, `cjModV5`
has distance `5 + α ≤ 45` and stays in cluster `0`, so `{cjModV3 α}` is isolated only when
`40 < α`. -/
theorem counterexample_modifiedComaneciJoswig_step2 :
    (∀ α : ℝ, 2 ≤ α →
      let assign₁ := tropInitAssign (cjModSites α) ![cjModV4, cjModV6]
      let assign₂ := tropLloydStep (cjModSites α) assign₁
      tropicalAsymDist cjModV4 cjModTargetMedian = 21 ∧
        tropicalAsymDist cjModV4 cjModV6 = 12 ∧
        (lloydCluster (cjModSites α) assign₂ 0 : Set (TropicalTorus (Fin 3))) =
          {cjModV1, cjModV2, cjModV3 α, cjModV5} ∧
        (lloydCluster (cjModSites α) assign₂ 1 : Set (TropicalTorus (Fin 3))) =
          {cjModV4, cjModV6} ∧
        assign₂ ≠ assign₁ ∧
        tropLloydLoss (cjModSites α) assign₂ < tropLloydLoss (cjModSites α) assign₁) ∧
    (∀ α : ℝ, 2 ≤ α → α ≤ 40 →
      let assignPw := tropInitAssign (cjModSites α) ![cjModPwMax1 α, cjModV6]
      tropicalAsymDist cjModV5 (cjModPwMax1 α) = 5 + α ∧
        tropicalAsymDist cjModV5 cjModV6 = 45 ∧
        cjModV5 ∈ lloydCluster (cjModSites α) assignPw 0 ∧
        cjModV5 ≠ cjModV3 α ∧
        (lloydCluster (cjModSites α) assignPw 0 : Set (TropicalTorus (Fin 3))) ≠
          {cjModV3 α}) := by
  refine ⟨fun α hα ↦ ?_, fun α hα2 hα40 ↦ ?_⟩
  · intro assign₁ assign₂
    have hmod := exampleModifiedComaneciJoswig.1 α hα
    have hcent₁ : lloydCentroids (cjModSites α) tropicalMedian assign₁ =
        ![cjModTargetMedian, cjModV6] := hmod.2.2.2.2
    obtain ⟨hd1m, hd16, hd2m, hd26, hd3m, hd36, hd4m, hd46, hd5m, hd56, hd6m, hd66⟩ :=
      cjMod_step2_distances hα
    have hstep_val : ∀ (s : {s // s ∈ cjModSites α}),
        (s.1 = cjModV1 ∨ s.1 = cjModV2 ∨ s.1 = cjModV3 α ∨ s.1 = cjModV5 → assign₂ s = 0) ∧
        (s.1 = cjModV4 ∨ s.1 = cjModV6 → assign₂ s = 1) := fun s ↦ by
      have h0 : ∀ hlt : tropicalAsymDist s.1 cjModTargetMedian < tropicalAsymDist s.1 cjModV6,
          assign₂ s = 0 := fun hlt ↦ by
        change tropLloydStep (cjModSites α) assign₁ s = 0
        rw [tropLloydStep_def, lloydClusterStep_apply, hcent₁]
        split_ifs with htie
        · generalize assign₁ s = j at htie
          fin_cases j
          · rfl
          · exfalso; have hle := htie 0; dsimp at hle; linarith
        · exact genVoronoiAssign_eq_of_strict _ ![cjModTargetMedian, cjModV6] fun j hj ↦ by
            fin_cases j
            · exact absurd rfl hj
            · exact hlt
      have h1 : ∀ hlt : tropicalAsymDist s.1 cjModV6 < tropicalAsymDist s.1 cjModTargetMedian,
          assign₂ s = 1 := fun hlt ↦ by
        change tropLloydStep (cjModSites α) assign₁ s = 1
        rw [tropLloydStep_def, lloydClusterStep_apply, hcent₁]
        split_ifs with htie
        · generalize assign₁ s = j at htie
          fin_cases j
          · exfalso; have hle := htie 1; dsimp at hle; linarith
          · rfl
        · exact genVoronoiAssign_eq_of_strict _ ![cjModTargetMedian, cjModV6] fun j hj ↦ by
            fin_cases j
            · exact hlt
            · exact absurd rfl hj
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · rcases hs with hr | hr | hr | hr <;> rw [hr] at h0 <;> exact h0 (by linarith)
      · rcases hs with hr | hr <;> rw [hr] at h1 <;> exact h1 (by linarith)
    have hcl2_0 : (lloydCluster (cjModSites α) assign₂ 0 : Set _) =
        {cjModV1, cjModV2, cjModV3 α, cjModV5} := by
      ext x
      simp only [Finset.mem_coe, mem_lloydCluster_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hx, ha⟩ ↦ ?_, fun hx ↦ ?_⟩
      · rcases (mem_cjModSites_iff α x).mp hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact absurd (ha.symm.trans ((hstep_val ⟨cjModV4, hx⟩).2 (Or.inl rfl))) (by decide)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact absurd (ha.symm.trans ((hstep_val ⟨cjModV6, hx⟩).2 (Or.inr rfl))) (by decide)
      · have hxS : x ∈ cjModSites α := by
          rw [mem_cjModSites_iff]; rcases hx with rfl | rfl | rfl | rfl <;> tauto
        exact ⟨hxS, (hstep_val ⟨x, hxS⟩).1 hx⟩
    have hcl2_1 : (lloydCluster (cjModSites α) assign₂ 1 : Set _) = {cjModV4, cjModV6} := by
      ext x
      simp only [Finset.mem_coe, mem_lloydCluster_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hx, ha⟩ ↦ ?_, fun hx ↦ ?_⟩
      · rcases (mem_cjModSites_iff α x).mp hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (ha.symm.trans ((hstep_val ⟨cjModV1, hx⟩).1 (Or.inl rfl))) (by decide)
        · exact absurd (ha.symm.trans ((hstep_val ⟨cjModV2, hx⟩).1 (Or.inr (Or.inl rfl))))
            (by decide)
        · exact absurd (ha.symm.trans ((hstep_val ⟨cjModV3 α, hx⟩).1
            (Or.inr (Or.inr (Or.inl rfl))))) (by decide)
        · exact Or.inl rfl
        · exact absurd (ha.symm.trans ((hstep_val ⟨cjModV5, hx⟩).1
            (Or.inr (Or.inr (Or.inr rfl))))) (by decide)
        · exact Or.inr rfl
      · have hxS : x ∈ cjModSites α := by
          rw [mem_cjModSites_iff]; rcases hx with rfl | rfl <;> tauto
        exact ⟨hxS, (hstep_val ⟨x, hxS⟩).2 hx⟩
    have hne_assign : assign₂ ≠ assign₁ := fun heq ↦ by
      have hv4_in1 : cjModV4 ∈ (lloydCluster (cjModSites α) assign₂ 1 : Set _) := by
        rw [hcl2_1]; exact Or.inl rfl
      rw [heq, hmod.2.2.2.1, Finset.coe_singleton, Set.mem_singleton_iff] at hv4_in1
      have hv4_d : tropicalAsymDist cjModV4 cjModV6 = 0 := by
        rw [hv4_in1, tropicalAsymDist_self]
      linarith
    exact ⟨hd4m, hd46, hcl2_0, hcl2_1, hne_assign, tropLloydLoss_step_lt _ hne_assign⟩
  · intro assignPw
    have hd5_pw : tropicalAsymDist cjModV5 (cjModPwMax1 α) = 5 + α := by
      rw [cjModV5_def, cjModPwMax1_def, fin3_asymDist_mk]; dsimp
      have hm : max ((3 : ℝ) - 14) (max (-3 - 1) (0 - (2 + α))) = -4 :=
        le_antisymm (max_le (by norm_num) (max_le (by norm_num) (by linarith)))
          ((by norm_num : (-4 : ℝ) ≤ -3 - 1).trans (le_max_of_le_right (le_max_left _ _)))
      rw [hm]; ring
    have hd5_6 : tropicalAsymDist cjModV5 cjModV6 = 45 := by
      rw [cjModV5_def, cjModV6_def, fin3_asymDist_mk]; norm_num
    have hv5S : cjModV5 ∈ cjModSites α := by rw [mem_cjModSites_iff]; tauto
    have hv5_0 : cjModV5 ∈ lloydCluster (cjModSites α) assignPw 0 := by
      rw [mem_lloydCluster_iff]
      refine ⟨hv5S, ?_⟩
      change tropInitAssign (cjModSites α) ![cjModPwMax1 α, cjModV6] ⟨cjModV5, hv5S⟩ = 0
      rw [tropInitAssign_apply, genVoronoiAssign_eq_iff]
      refine ⟨(isInGenVoronoiCell_iff _ _ _ _).mpr fun j ↦ ?_,
        fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      fin_cases j <;> dsimp
      · exact le_rfl
      · linarith
    have hne53 := cjMod_v5_ne_v3 α
    have hcl_ne : (lloydCluster (cjModSites α) assignPw 0 : Set _) ≠ {cjModV3 α} := fun heq ↦ by
      have hm : cjModV5 ∈ ({cjModV3 α} : Set _) := heq ▸ Finset.mem_coe.mpr hv5_0
      exact hne53 (Set.mem_singleton_iff.mp hm)
    exact ⟨hd5_pw, hd5_6, hv5_0, hne53, hcl_ne⟩

end FinThreeDiscrepancies

/-! ### 2. Skewness Argument Order and Four-Taxon Tree Infrastructure on `Fin 4` -/

section FourTaxonInfrastructure

private def p01 : TaxonPair (Fin 4) := TaxonPair.mkPair (by decide : (0 : Fin 4) ≠ 1)
private def p02 : TaxonPair (Fin 4) := TaxonPair.mkPair (by decide : (0 : Fin 4) ≠ 2)
private def p03 : TaxonPair (Fin 4) := TaxonPair.mkPair (by decide : (0 : Fin 4) ≠ 3)
private def p12 : TaxonPair (Fin 4) := TaxonPair.mkPair (by decide : (1 : Fin 4) ≠ 2)
private def p13 : TaxonPair (Fin 4) := TaxonPair.mkPair (by decide : (1 : Fin 4) ≠ 3)
private def p23 : TaxonPair (Fin 4) := TaxonPair.mkPair (by decide : (2 : Fin 4) ≠ 3)

private lemma mkPair_fin4_ne {a b c d : Fin 4} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ({a, b} : Finset (Fin 4)) ≠ {c, d} := by decide) :
    TaxonPair.mkPair hab ≠ TaxonPair.mkPair hcd :=
  fun h ↦ hne (by simpa only [TaxonPair.mkPair_coe] using congrArg Subtype.val h)

private lemma pairs_fin4_ne :
    p01 ≠ p02 ∧ p01 ≠ p03 ∧ p01 ≠ p12 ∧ p01 ≠ p13 ∧ p01 ≠ p23 ∧
      p02 ≠ p03 ∧ p02 ≠ p12 ∧ p02 ≠ p13 ∧ p02 ≠ p23 ∧
      p03 ≠ p12 ∧ p03 ≠ p13 ∧ p03 ≠ p23 ∧
      p12 ≠ p13 ∧ p12 ≠ p23 ∧ p13 ≠ p23 :=
  ⟨mkPair_fin4_ne _ _, mkPair_fin4_ne _ _, mkPair_fin4_ne _ _, mkPair_fin4_ne _ _,
    mkPair_fin4_ne _ _, mkPair_fin4_ne _ _, mkPair_fin4_ne _ _, mkPair_fin4_ne _ _,
    mkPair_fin4_ne _ _, mkPair_fin4_ne _ _, mkPair_fin4_ne _ _, mkPair_fin4_ne _ _,
    mkPair_fin4_ne _ _, mkPair_fin4_ne _ _, mkPair_fin4_ne _ _⟩

private lemma card_taxonPair_fin4 : Fintype.card (TaxonPair (Fin 4)) = 6 := by
  rw [TaxonPair.card_taxonPair, Fintype.card_fin]; decide

private lemma univ_taxonPair_fin4 :
    (Finset.univ : Finset (TaxonPair (Fin 4))) = {p01, p02, p03, p12, p13, p23} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := pairs_fin4_ne
  symm
  refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
  rw [Finset.card_univ, card_taxonPair_fin4,
    Finset.card_insert_of_notMem (by simp [h1, h2, h3, h4, h5]),
    Finset.card_insert_of_notMem (by simp [h6, h7, h8, h9]),
    Finset.card_insert_of_notMem (by simp [h10, h11, h12]),
    Finset.card_insert_of_notMem (by simp [h13, h14]),
    Finset.card_pair h15]

private lemma sum_taxonPair_fin4 (f : TaxonPair (Fin 4) → ℝ) :
    ∑ p : TaxonPair (Fin 4), f p = f p01 + f p02 + f p03 + f p12 + f p13 + f p23 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := pairs_fin4_ne
  rw [univ_taxonPair_fin4, Finset.sum_insert (by simp [h1, h2, h3, h4, h5]),
    Finset.sum_insert (by simp [h6, h7, h8, h9]), Finset.sum_insert (by simp [h10, h11, h12]),
    Finset.sum_insert (by simp [h13, h14]), Finset.sum_pair h15]
  ring

private lemma le_max6_taxonPair_fin4 (f : TaxonPair (Fin 4) → ℝ) (p : TaxonPair (Fin 4)) :
    f p ≤ max (f p01) (max (f p02) (max (f p03) (max (f p12) (max (f p13) (f p23))))) := by
  have hp : p ∈ ({p01, p02, p03, p12, p13, p23} : Finset (TaxonPair (Fin 4))) := by
    rw [← univ_taxonPair_fin4]; exact Finset.mem_univ p
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_right _ _))))

private lemma sup'_taxonPair_fin4 {hne : (Finset.univ : Finset (TaxonPair (Fin 4))).Nonempty}
    (f : TaxonPair (Fin 4) → ℝ) :
    Finset.univ.sup' hne f =
      max (f p01) (max (f p02) (max (f p03) (max (f p12) (max (f p13) (f p23))))) :=
  le_antisymm (Finset.sup'_le _ _ fun p _ ↦ le_max6_taxonPair_fin4 f p)
    (max_le (Finset.le_sup' f (Finset.mem_univ p01))
      (max_le (Finset.le_sup' f (Finset.mem_univ p02))
        (max_le (Finset.le_sup' f (Finset.mem_univ p03))
          (max_le (Finset.le_sup' f (Finset.mem_univ p12))
            (max_le (Finset.le_sup' f (Finset.mem_univ p13))
              (Finset.le_sup' f (Finset.mem_univ p23)))))))

private lemma min6_le_taxonPair_fin4 (f : TaxonPair (Fin 4) → ℝ) (p : TaxonPair (Fin 4)) :
    min (f p01) (min (f p02) (min (f p03) (min (f p12) (min (f p13) (f p23))))) ≤ f p := by
  have hp : p ∈ ({p01, p02, p03, p12, p13, p23} : Finset (TaxonPair (Fin 4))) := by
    rw [← univ_taxonPair_fin4]; exact Finset.mem_univ p
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact min_le_left _ _
  · exact min_le_of_right_le (min_le_left _ _)
  · exact min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
  · exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
  · exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_of_right_le (min_le_left _ _))))
  · exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_of_right_le (min_le_right _ _))))

private lemma inf'_taxonPair_fin4 {hne : (Finset.univ : Finset (TaxonPair (Fin 4))).Nonempty}
    (f : TaxonPair (Fin 4) → ℝ) :
    Finset.univ.inf' hne f =
      min (f p01) (min (f p02) (min (f p03) (min (f p12) (min (f p13) (f p23))))) :=
  le_antisymm
    (le_min (Finset.inf'_le f (Finset.mem_univ p01))
      (le_min (Finset.inf'_le f (Finset.mem_univ p02))
        (le_min (Finset.inf'_le f (Finset.mem_univ p03))
          (le_min (Finset.inf'_le f (Finset.mem_univ p12))
            (le_min (Finset.inf'_le f (Finset.mem_univ p13))
              (Finset.inf'_le f (Finset.mem_univ p23)))))))
    (Finset.le_inf' _ _ fun p _ ↦ min6_le_taxonPair_fin4 f p)

private lemma asymDist_mk_fin4 (x y : TaxonPair (Fin 4) → ℝ) :
    tropicalAsymDist (TropicalTorus.mk x) (TropicalTorus.mk y) =
      (y p01 - x p01) + (y p02 - x p02) + (y p03 - x p03) +
        (y p12 - x p12) + (y p13 - x p13) + (y p23 - x p23) +
        6 * max (x p01 - y p01) (max (x p02 - y p02) (max (x p03 - y p03)
          (max (x p12 - y p12) (max (x p13 - y p13) (x p23 - y p23))))) := by
  have : Nonempty (TaxonPair (Fin 4)) := ⟨p01⟩
  rw [tropicalAsymDist_mk, rawTropicalAsymDist_of_nonempty,
    sum_taxonPair_fin4, card_taxonPair_fin4, sup'_taxonPair_fin4]
  push_cast; ring

private lemma symDist_mk_fin4 (x y : TaxonPair (Fin 4) → ℝ) :
    tropicalSymDist (TropicalTorus.mk x) (TropicalTorus.mk y) =
      max (x p01 - y p01) (max (x p02 - y p02) (max (x p03 - y p03)
        (max (x p12 - y p12) (max (x p13 - y p13) (x p23 - y p23))))) -
      min (x p01 - y p01) (min (x p02 - y p02) (min (x p03 - y p03)
        (min (x p12 - y p12) (min (x p13 - y p13) (x p23 - y p23))))) := by
  have : Nonempty (TaxonPair (Fin 4)) := ⟨p01⟩
  rw [tropicalSymDist_mk, rawTropicalSymDist_of_nonempty,
    sup'_taxonPair_fin4, inf'_taxonPair_fin4]

/-- On `Fin 4` (`6` taxon pairs), `t = 0` and `t' = -e_{p₀}` both belong to `bergmanFanKN (Fin 4)`
with `tropicalAsymDist t' t = 1 ≠ 5` and `tropicalAsymDist t t' = 5`. -/
theorem counterexample_skewness_arg_order :
    let p₀ : TaxonPair (Fin 4) := TaxonPair.mkPair (by decide : (0 : Fin 4) ≠ 1)
    let t : TropicalTorus (TaxonPair (Fin 4)) := 0
    let t' : TropicalTorus (TaxonPair (Fin 4)) :=
      TropicalTorus.mk (-(Pi.single p₀ (1 : ℝ) : TaxonPair (Fin 4) → ℝ))
    3 ≤ Fintype.card (Fin 4) ∧
      Fintype.card (TaxonPair (Fin 4)) = 6 ∧
      t ∈ bergmanFanKN (Fin 4) ∧
      t' ∈ bergmanFanKN (Fin 4) ∧
      tropicalAsymDist t' t = 1 ∧
      tropicalAsymDist t' t ≠ (Fintype.card (TaxonPair (Fin 4)) : ℝ) - 1 ∧
      tropicalAsymDist t t' = (Fintype.card (TaxonPair (Fin 4)) : ℝ) - 1 ∧
      tropicalAsymDist t t' = 5 := by
  intro p₀ t t'
  have hp₀ : p₀ = p01 := rfl
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := pairs_fin4_ne
  have ht_mem : t ∈ bergmanFanKN (Fin 4) := by
    change (0 : TropicalTorus (TaxonPair (Fin 4))) ∈ bergmanFanKN (Fin 4)
    rw [← map_zero TropicalTorus.mk, mem_bergmanFanKN_mk_iff]
    exact ⟨⟨0⟩, threePoint_of_pairVec_max_le 0 fun _ _ _ _ _ _ ↦ by simp⟩
  have ht'_mem : t' ∈ bergmanFanKN (Fin 4) := by
    rw [mem_bergmanFanKN_mk_iff]
    refine ⟨⟨0⟩, threePoint_of_pairVec_max_le _ fun a b c hab hac hbc ↦ ?_⟩
    by_cases h20 : TaxonPair.mkPair hac = p₀
    · have h10 : TaxonPair.mkPair hab ≠ p₀ := fun h ↦ by
        have heq : ({a, b} : Finset (Fin 4)) = {a, c} := by
          simpa only [TaxonPair.mkPair_coe] using congrArg Subtype.val (h.trans h20.symm)
        have hm : b ∈ ({a, c} : Finset (Fin 4)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> contradiction
      simp only [Pi.neg_apply, Pi.single_eq_of_ne h10, h20, Pi.single_eq_same, neg_zero]
      exact le_max_of_le_left (by norm_num)
    · simp only [Pi.neg_apply, Pi.single_eq_of_ne h20, neg_zero]
      by_cases h10 : TaxonPair.mkPair hab = p₀
      · have h30 : TaxonPair.mkPair hbc ≠ p₀ := fun h ↦ by
          have heq : ({a, b} : Finset (Fin 4)) = {b, c} := by
            simpa only [TaxonPair.mkPair_coe] using congrArg Subtype.val (h10.trans h.symm)
          have hm : a ∈ ({b, c} : Finset (Fin 4)) := heq ▸ Finset.mem_insert_self a {b}
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> contradiction
        simp only [Pi.single_eq_of_ne h30, neg_zero]; exact le_max_right _ _
      · simp only [Pi.single_eq_of_ne h10, neg_zero]; exact le_max_left _ _
  have h0 : t = TropicalTorus.mk (0 : TaxonPair (Fin 4) → ℝ) := (map_zero TropicalTorus.mk).symm
  have hd_t't : tropicalAsymDist t' t = 1 := by
    change tropicalAsymDist (TropicalTorus.mk (-(Pi.single p₀ (1 : ℝ)))) t = 1
    rw [h0, hp₀, asymDist_mk_fin4]
    simp [h1.symm, h2.symm, h3.symm, h4.symm, h5.symm]
  have hd_tt' : tropicalAsymDist t t' = 5 := by
    change tropicalAsymDist t (TropicalTorus.mk (-(Pi.single p₀ (1 : ℝ)))) = 5
    rw [h0, hp₀, asymDist_mk_fin4]
    simp only [Pi.zero_apply, Pi.neg_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne h1.symm, Pi.single_eq_of_ne h2.symm, Pi.single_eq_of_ne h3.symm,
      Pi.single_eq_of_ne h4.symm, Pi.single_eq_of_ne h5.symm]
    norm_num
  exact ⟨by decide, card_taxonPair_fin4, ht_mem, ht'_mem, hd_t't,
    by rw [hd_t't, card_taxonPair_fin4]; norm_num,
    by rw [hd_tt', card_taxonPair_fin4]; norm_num, hd_tt'⟩

/-! ### 3. Four-Taxon Equidistant Tree Builders and Counterexamples -/

private def pairVec6 (v01 v02 v03 v12 v13 v23 : ℝ) (p : TaxonPair (Fin 4)) : ℝ :=
  if p = p01 then v01 else if p = p02 then v02 else if p = p03 then v03 else
  if p = p12 then v12 else if p = p13 then v13 else v23

private lemma pairVec6_eval (v01 v02 v03 v12 v13 v23 : ℝ) :
    pairVec6 v01 v02 v03 v12 v13 v23 p01 = v01 ∧
      pairVec6 v01 v02 v03 v12 v13 v23 p02 = v02 ∧
      pairVec6 v01 v02 v03 v12 v13 v23 p03 = v03 ∧
      pairVec6 v01 v02 v03 v12 v13 v23 p12 = v12 ∧
      pairVec6 v01 v02 v03 v12 v13 v23 p13 = v13 ∧
      pairVec6 v01 v02 v03 v12 v13 v23 p23 = v23 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := pairs_fin4_ne
  dsimp [pairVec6]
  exact ⟨by simp, by simp [h1.symm], by simp [h2.symm, h6.symm],
    by simp [h3.symm, h7.symm, h10.symm], by simp [h4.symm, h8.symm, h11.symm, h13.symm],
    by simp [h5.symm, h9.symm, h12.symm, h14.symm, h15.symm]⟩

private lemma asymDist_pairVec6 (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ) :
    tropicalAsymDist (TropicalTorus.mk (pairVec6 a1 a2 a3 a4 a5 a6))
        (TropicalTorus.mk (pairVec6 b1 b2 b3 b4 b5 b6)) =
      (b1 - a1) + (b2 - a2) + (b3 - a3) + (b4 - a4) + (b5 - a5) + (b6 - a6) +
        6 * max (a1 - b1) (max (a2 - b2) (max (a3 - b3)
          (max (a4 - b4) (max (a5 - b5) (a6 - b6))))) := by
  have ha := pairVec6_eval a1 a2 a3 a4 a5 a6
  have hb := pairVec6_eval b1 b2 b3 b4 b5 b6
  rw [asymDist_mk_fin4, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2,
    hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]

private lemma symDist_pairVec6 (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ) :
    tropicalSymDist (TropicalTorus.mk (pairVec6 a1 a2 a3 a4 a5 a6))
        (TropicalTorus.mk (pairVec6 b1 b2 b3 b4 b5 b6)) =
      max (a1 - b1) (max (a2 - b2) (max (a3 - b3)
        (max (a4 - b4) (max (a5 - b5) (a6 - b6))))) -
      min (a1 - b1) (min (a2 - b2) (min (a3 - b3)
        (min (a4 - b4) (min (a5 - b5) (a6 - b6))))) := by
  have ha := pairVec6_eval a1 a2 a3 a4 a5 a6
  have hb := pairVec6_eval b1 b2 b3 b4 b5 b6
  rw [symDist_mk_fin4, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2,
    hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]

private lemma lca_of_clades_eq {t : CladeEquidistantTree (Fin 4)} {cl : Finset (Finset (Fin 4))}
    (hcl : t.clades = cl) (a b : Fin 4) (C : Finset (Fin 4))
    (hC : C ∈ cl := by decide) (ha : a ∈ C := by decide) (hb : b ∈ C := by decide)
    (hmin : ∀ D ∈ cl, a ∈ D → b ∈ D → C ⊆ D := by decide) :
    t.lca a b = C :=
  le_antisymm (t.lca_subset_of_mem (hcl ▸ hC) ha hb)
    (hmin (t.lca a b) (hcl ▸ t.lca_mem_clades a b) (t.left_mem_lca a b) (t.right_mem_lca a b))

private lemma isBinary_of_clades_eq {t : CladeEquidistantTree (Fin 4)}
    {cl : Finset (Finset (Fin 4))}
    (hcl : t.clades = cl)
    (hb : ∀ C ∈ cl, 1 < C.card →
      (cl.filter fun D ↦ D ⊂ C ∧ ∀ E ∈ cl, E ⊂ C → D ⊆ E → E = D).card = 2 := by decide) :
    t.IsBinary := by
  rw [t.isBinary_def]; intro C hC hc; rw [t.maxProperSubclades_def, hcl]
  exact hb C (hcl ▸ hC) hc

private lemma coarseType_of_clades_eq {t : CladeEquidistantTree (Fin 4)}
    {cl P : Finset (Finset (Fin 4))} (hcl : t.clades = cl)
    (hP : (cl.filter fun D ↦ D ⊂ Finset.univ ∧ ∀ E ∈ cl, E ⊂ Finset.univ → D ⊆ E → E = D) = P :=
      by decide) :
    t.coarseType = P := by
  rw [t.coarseType_def, t.maxProperSubclades_def, hcl, hP]

private lemma minInnerDepth_of_witness {t : CladeEquidistantTree (Fin 4)} {C₀ : Finset (Fin 4)}
    {v : ℝ}
    (hmem : C₀ ∈ t.nonRootInnerClades) (hval : t.innerDepth C₀ = v)
    (hlb : ∀ C ∈ t.nonRootInnerClades, v ≤ t.innerDepth C) :
    t.minInnerDepth = v := by
  have hne : t.nonRootInnerClades.Nonempty := ⟨C₀, hmem⟩
  rw [t.minInnerDepth_def]; simp only [hne, ↓reduceDIte]
  exact le_antisymm ((Finset.inf'_le t.innerDepth hmem).trans_eq hval) (Finset.le_inf' _ _ hlb)

private lemma maxInnerDepth_of_witness {t : CladeEquidistantTree (Fin 4)} {C₀ : Finset (Fin 4)}
    {v : ℝ}
    (hmem : C₀ ∈ t.innerClades) (hval : t.innerDepth C₀ = v)
    (hub : ∀ C ∈ t.innerClades, t.innerDepth C ≤ v) :
    t.maxInnerDepth = v := by
  have hne : t.innerClades.Nonempty := ⟨C₀, hmem⟩
  rw [t.maxInnerDepth_def]; simp only [hne, ↓reduceDIte]
  exact le_antisymm (Finset.sup'_le _ _ hub)
    (hval.symm.trans_le (Finset.le_sup' t.innerDepth hmem))

private lemma treeVec_eq_pairVec6 (t : CladeEquidistantTree (Fin 4))
    {C01 C02 C03 C12 C13 C23 : Finset (Fin 4)}
    (hl01 : t.lca 0 1 = C01) (hl02 : t.lca 0 2 = C02) (hl03 : t.lca 0 3 = C03)
    (hl12 : t.lca 1 2 = C12) (hl13 : t.lca 1 3 = C13) (hl23 : t.lca 2 3 = C23) :
    treeVec t = TropicalTorus.mk (pairVec6
      (2 * (t.height - t.innerDepth C01)) (2 * (t.height - t.innerDepth C02))
      (2 * (t.height - t.innerDepth C03)) (2 * (t.height - t.innerDepth C12))
      (2 * (t.height - t.innerDepth C13)) (2 * (t.height - t.innerDepth C23))) := by
  rw [treeVec_def]; congr 1; ext p
  have hp : p ∈ ({p01, p02, p03, p12, p13, p23} : Finset (TaxonPair (Fin 4))) := by
    rw [← univ_taxonPair_fin4]; exact Finset.mem_univ p
  have hev := pairVec6_eval (2 * (t.height - t.innerDepth C01))
    (2 * (t.height - t.innerDepth C02)) (2 * (t.height - t.innerDepth C03))
    (2 * (t.height - t.innerDepth C12)) (2 * (t.height - t.innerDepth C13))
    (2 * (t.height - t.innerDepth C23))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hev.1]; dsimp [p01]
    rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint,
      t.treeDist_of_ne (by decide), hl01]
  · rw [hev.2.1]; dsimp [p02]
    rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint,
      t.treeDist_of_ne (by decide), hl02]
  · rw [hev.2.2.1]; dsimp [p03]
    rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint,
      t.treeDist_of_ne (by decide), hl03]
  · rw [hev.2.2.2.1]; dsimp [p12]
    rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint,
      t.treeDist_of_ne (by decide), hl12]
  · rw [hev.2.2.2.2.1]; dsimp [p13]
    rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint,
      t.treeDist_of_ne (by decide), hl13]
  · rw [hev.2.2.2.2.2]; dsimp [p23]
    rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint,
      t.treeDist_of_ne (by decide), hl23]

private def catClades4 : Finset (Finset (Fin 4)) :=
  {Finset.univ, {0, 1, 2}, {0, 1}, {0}, {1}, {2}, {3}}

private def catFourTree {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) :
    CladeEquidistantTree (Fin 4) where
  height := d₂; clades := catClades4
  innerDepth C := if C = {0, 1, 2} then d₁ else if C = {0, 1} then d₂ else 0
  univ_mem := by decide
  singleton_mem := by decide
  nonempty_of_mem := by decide
  laminar := by decide
  non_unary := by decide
  depth_univ := by
    simp [show (Finset.univ : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show (Finset.univ : Finset (Fin 4)) ≠ {0, 1} by decide]
  depth_strict_mono C₁ _ C₂ _ _ _ := by
    have hcases : (C₁ = {0, 1, 2} ∧ C₂ = Finset.univ) ∨
        (C₁ = {0, 1} ∧ (C₂ = {0, 1, 2} ∨ C₂ = Finset.univ)) := by revert C₁ C₂; decide
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · simp [show (Finset.univ : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
        show (Finset.univ : Finset (Fin 4)) ≠ {0, 1} by decide, hd₁]
    · simp [show ({0, 1} : Finset (Fin 4)) ≠ {0, 1, 2} by decide, hd₁₂]
    · simp [show ({0, 1} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
        show (Finset.univ : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
        show (Finset.univ : Finset (Fin 4)) ≠ {0, 1} by decide, hd₁.trans hd₁₂]
  depth_default C hC := by
    have hne1 : C ≠ {0, 1, 2} := by rintro rfl; revert hC; decide
    have hne2 : C ≠ {0, 1} := by rintro rfl; revert hC; decide
    simp [hne1, hne2]

private lemma catFourTree_props {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) :
    let t := catFourTree hd₁ hd₁₂
    t.IsBinary ∧ t.coarseType = {{0, 1, 2}, {3}} ∧ withinCoarsePairs t.coarseType = 3 ∧
      t.minInnerDepth = d₁ ∧ t.maxInnerDepth = d₂ ∧
      treeVec t = TropicalTorus.mk (pairVec6 0 (2 * (d₂ - d₁)) (2 * d₂)
        (2 * (d₂ - d₁)) (2 * d₂) (2 * d₂)) := by
  intro t
  have hcl : t.clades = catClades4 := rfl
  have hct : t.coarseType = {{0, 1, 2}, {3}} := coarseType_of_clades_eq hcl
  have hnric : t.nonRootInnerClades = {{0, 1, 2}, {0, 1}} := by
    rw [t.nonRootInnerClades_def, hcl]; decide
  have hic : t.innerClades = {Finset.univ, {0, 1, 2}, {0, 1}} := by
    rw [t.innerClades_def, hcl]; decide
  have hmin : t.minInnerDepth = d₁ := minInnerDepth_of_witness (C₀ := {0, 1, 2})
    (by rw [hnric]; decide) (by simp [t, catFourTree]) fun C hC ↦ by
      rw [hnric, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · simp [t, catFourTree]
      · simp [t, catFourTree, show ({0, 1} : Finset (Fin 4)) ≠ {0, 1, 2} by decide, hd₁₂.le]
  have hmax : t.maxInnerDepth = d₂ := maxInnerDepth_of_witness (C₀ := {0, 1})
    (by rw [hic]; decide)
    (by simp [t, catFourTree, show ({0, 1} : Finset (Fin 4)) ≠ {0, 1, 2} by decide]) fun C hC ↦ by
      rw [hic, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl
      · rw [t.depth_univ]; linarith
      · simp [t, catFourTree, hd₁₂.le]
      · simp [t, catFourTree, show ({0, 1} : Finset (Fin 4)) ≠ {0, 1, 2} by decide]
  have hvec := treeVec_eq_pairVec6 t (lca_of_clades_eq hcl 0 1 {0, 1})
    (lca_of_clades_eq hcl 0 2 {0, 1, 2}) (lca_of_clades_eq hcl 0 3 Finset.univ)
    (lca_of_clades_eq hcl 1 2 {0, 1, 2}) (lca_of_clades_eq hcl 1 3 Finset.univ)
    (lca_of_clades_eq hcl 2 3 Finset.univ)
  rw [t.depth_univ] at hvec
  simp only [t, catFourTree, show ({0, 1} : Finset (Fin 4)) ≠ {0, 1, 2} by decide, ↓reduceIte,
    sub_self, mul_zero, sub_zero] at hvec
  exact ⟨isBinary_of_clades_eq hcl, hct, by rw [hct, withinCoarsePairs_def]; decide,
    hmin, hmax, hvec⟩

private def balClades4 : Finset (Finset (Fin 4)) :=
  {Finset.univ, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}}

private def balFourTree {d_lo d_hi : ℝ} (hlo : 0 < d_lo) (hle : d_lo ≤ d_hi) :
    CladeEquidistantTree (Fin 4) where
  height := d_hi; clades := balClades4
  innerDepth C := if C = {0, 1} then d_hi else if C = {2, 3} then d_lo else 0
  univ_mem := by decide
  singleton_mem := by decide
  nonempty_of_mem := by decide
  laminar := by decide
  non_unary := by decide
  depth_univ := by
    simp [show (Finset.univ : Finset (Fin 4)) ≠ {0, 1} by decide,
      show (Finset.univ : Finset (Fin 4)) ≠ {2, 3} by decide]
  depth_strict_mono C₁ _ C₂ _ _ _ := by
    have hcases : (C₁ = {0, 1} ∧ C₂ = Finset.univ) ∨ (C₁ = {2, 3} ∧ C₂ = Finset.univ) := by
      revert C₁ C₂; decide
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [show (Finset.univ : Finset (Fin 4)) ≠ {0, 1} by decide,
        show (Finset.univ : Finset (Fin 4)) ≠ {2, 3} by decide, hlo.trans_le hle]
    · simp [show ({2, 3} : Finset (Fin 4)) ≠ {0, 1} by decide,
        show (Finset.univ : Finset (Fin 4)) ≠ {0, 1} by decide,
        show (Finset.univ : Finset (Fin 4)) ≠ {2, 3} by decide, hlo]
  depth_default C hC := by
    have hne1 : C ≠ {0, 1} := by rintro rfl; revert hC; decide
    have hne2 : C ≠ {2, 3} := by rintro rfl; revert hC; decide
    simp [hne1, hne2]

private lemma balFourTree_props {d_lo d_hi : ℝ} (hlo : 0 < d_lo) (hle : d_lo ≤ d_hi) :
    let t := balFourTree hlo hle
    t.IsBinary ∧ t.coarseType = {{0, 1}, {2, 3}} ∧ t.minInnerDepth = d_lo ∧
      t.maxInnerDepth = d_hi ∧
      treeVec t = TropicalTorus.mk (pairVec6 0 (2 * d_hi) (2 * d_hi)
        (2 * d_hi) (2 * d_hi) (2 * (d_hi - d_lo))) := by
  intro t
  have hcl : t.clades = balClades4 := rfl
  have hnric : t.nonRootInnerClades = {{0, 1}, {2, 3}} := by
    rw [t.nonRootInnerClades_def, hcl]; decide
  have hic : t.innerClades = {Finset.univ, {0, 1}, {2, 3}} := by
    rw [t.innerClades_def, hcl]; decide
  have hmin : t.minInnerDepth = d_lo := minInnerDepth_of_witness (C₀ := {2, 3})
    (by rw [hnric]; decide)
    (by simp [t, balFourTree, show ({2, 3} : Finset (Fin 4)) ≠ {0, 1} by decide]) fun C hC ↦ by
      rw [hnric, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · simp [t, balFourTree, hle]
      · simp [t, balFourTree, show ({2, 3} : Finset (Fin 4)) ≠ {0, 1} by decide]
  have hmax : t.maxInnerDepth = d_hi := maxInnerDepth_of_witness (C₀ := {0, 1})
    (by rw [hic]; decide) (by simp [t, balFourTree]) fun C hC ↦ by
      rw [hic, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl
      · rw [t.depth_univ]; linarith
      · simp [t, balFourTree]
      · simp [t, balFourTree, show ({2, 3} : Finset (Fin 4)) ≠ {0, 1} by decide, hle]
  have hvec := treeVec_eq_pairVec6 t (lca_of_clades_eq hcl 0 1 {0, 1})
    (lca_of_clades_eq hcl 0 2 Finset.univ) (lca_of_clades_eq hcl 0 3 Finset.univ)
    (lca_of_clades_eq hcl 1 2 Finset.univ) (lca_of_clades_eq hcl 1 3 Finset.univ)
    (lca_of_clades_eq hcl 2 3 {2, 3})
  rw [t.depth_univ] at hvec
  simp only [t, balFourTree, show ({2, 3} : Finset (Fin 4)) ≠ {0, 1} by decide, ↓reduceIte,
    sub_self, mul_zero, sub_zero] at hvec
  exact ⟨isBinary_of_clades_eq hcl, coarseType_of_clades_eq hcl, hmin, hmax, hvec⟩

private def triStarClades4 : Finset (Finset (Fin 4)) :=
  {Finset.univ, {0, 1}, {0}, {1}, {2}, {3}}

private def triStarFourTree {d : ℝ} (hd : 0 < d) : CladeEquidistantTree (Fin 4) where
  height := d; clades := triStarClades4
  innerDepth C := if C = {0, 1} then d else 0
  univ_mem := by decide
  singleton_mem := by decide
  nonempty_of_mem := by decide
  laminar := by decide
  non_unary := by decide
  depth_univ := by simp [show (Finset.univ : Finset (Fin 4)) ≠ {0, 1} by decide]
  depth_strict_mono C₁ _ C₂ _ _ _ := by
    have hcases : C₁ = {0, 1} ∧ C₂ = Finset.univ := by revert C₁ C₂; decide
    rcases hcases with ⟨rfl, rfl⟩
    simp [show (Finset.univ : Finset (Fin 4)) ≠ {0, 1} by decide, hd]
  depth_default C hC := by
    have hne : C ≠ {0, 1} := by rintro rfl; revert hC; decide
    simp [hne]

private lemma triStarFourTree_props {d : ℝ} (hd : 0 < d) :
    let t := triStarFourTree hd
    ¬ t.IsBinary ∧ t.coarseType = {{0, 1}, {2}, {3}} ∧ t.minInnerDepth = d ∧
      t.maxInnerDepth = d ∧
      treeVec t = TropicalTorus.mk (pairVec6 0 (2 * d) (2 * d) (2 * d) (2 * d) (2 * d)) := by
  intro t
  have hcl : t.clades = triStarClades4 := rfl
  have hct : t.coarseType = {{0, 1}, {2}, {3}} := coarseType_of_clades_eq hcl
  have hnbin : ¬ t.IsBinary := fun hb ↦ by
    have hc := t.card_coarseType_of_isBinary hb (by decide)
    rw [hct] at hc; revert hc; decide
  have hnric : t.nonRootInnerClades = {{0, 1}} := by rw [t.nonRootInnerClades_def, hcl]; decide
  have hic : t.innerClades = {Finset.univ, {0, 1}} := by rw [t.innerClades_def, hcl]; decide
  have hmin : t.minInnerDepth = d := minInnerDepth_of_witness (C₀ := {0, 1})
    (by rw [hnric]; decide) (by simp [t, triStarFourTree]) fun C hC ↦ by
      rw [hnric, Finset.mem_singleton] at hC; subst hC; simp [t, triStarFourTree]
  have hmax : t.maxInnerDepth = d := maxInnerDepth_of_witness (C₀ := {0, 1})
    (by rw [hic]; decide) (by simp [t, triStarFourTree]) fun C hC ↦ by
      rw [hic, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · rw [t.depth_univ]; exact hd.le
      · simp [t, triStarFourTree]
  have hvec := treeVec_eq_pairVec6 t (lca_of_clades_eq hcl 0 1 {0, 1})
    (lca_of_clades_eq hcl 0 2 Finset.univ) (lca_of_clades_eq hcl 0 3 Finset.univ)
    (lca_of_clades_eq hcl 1 2 Finset.univ) (lca_of_clades_eq hcl 1 3 Finset.univ)
    (lca_of_clades_eq hcl 2 3 Finset.univ)
  rw [t.depth_univ] at hvec
  simp only [t, triStarFourTree, ↓reduceIte, sub_self, mul_zero, sub_zero] at hvec
  exact ⟨hnbin, hct, hmin, hmax, hvec⟩

/-- Counterexample to the inline inequality `withinCoarsePairs ≤ (2n - N + 1) * 2 * (Ω - ω)` on
binary 4-taxon equidistant trees sharing a coarse type: for `ω = 1` and `Ω = 11 / 10`,
`withinCoarsePairs t.coarseType = 3` whereas `(2n - N + 1) * 2 * (Ω - ω) = 9 / 5 < 3`. -/
theorem counterexample_withinCoarsePairs_inline_bound :
    ∃ (t t' : CladeEquidistantTree (Fin 4)) (ω Ω : ℝ),
      0 < ω ∧ ω < Ω ∧ t.IsBinary ∧ t'.IsBinary ∧ t.coarseType = t'.coarseType ∧
      ω ≤ t.minInnerDepth ∧ ω ≤ t'.minInnerDepth ∧
      t.maxInnerDepth ≤ Ω ∧ t'.maxInnerDepth ≤ Ω ∧ withinCoarsePairs t.coarseType = 3 ∧
      (2 * (Fintype.card (TaxonPair (Fin 4)) : ℝ) - (Fintype.card (Fin 4) : ℝ) + 1) *
          (2 * (Ω - ω)) <
        (withinCoarsePairs t.coarseType : ℝ) := by
  let t := catFourTree (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 11 / 10)
  obtain ⟨hbin, _, hwp, hmin, hmax, _⟩ :=
    catFourTree_props (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 11 / 10)
  refine ⟨t, t, 1, 11 / 10, by norm_num, by norm_num, hbin, hbin, rfl,
    hmin.symm.le, hmin.symm.le, hmax.le, hmax.le, hwp, ?_⟩
  rw [hwp, card_taxonPair_fin4, Fintype.card_fin]; norm_num

/-- Counterexample to the cross-coarse-type lower bound `d_Δ(t, t') ≥ 2 * (η(t) - ν(t'))` on
`Fin 4`, witnessed both on a non-binary tree (`d_Δ(t, t') = 10 < 18`) and on two binary trees
(`d_Δ(t, t') = 14 < 18`) of distinct coarse types with positive inner depths. -/
theorem counterexample_nonbinary_diffCoarseType_lb :
    (∃ t t' : CladeEquidistantTree (Fin 4),
      ¬ t.IsBinary ∧ t.coarseType ≠ t'.coarseType ∧
      0 < t.minInnerDepth ∧ 0 < t'.minInnerDepth ∧
      tropicalAsymDist (treeVec t) (treeVec t') = 10 ∧
      2 * (t.maxInnerDepth - t'.minInnerDepth) = 18 ∧
      tropicalAsymDist (treeVec t) (treeVec t') < 2 * (t.maxInnerDepth - t'.minInnerDepth)) ∧
    (∃ t t' : CladeEquidistantTree (Fin 4),
      t.IsBinary ∧ t'.IsBinary ∧ t.coarseType ≠ t'.coarseType ∧
      0 < t.minInnerDepth ∧ 0 < t'.minInnerDepth ∧
      tropicalAsymDist (treeVec t) (treeVec t') = 14 ∧
      2 * (t.maxInnerDepth - t'.minInnerDepth) = 18 ∧
      tropicalAsymDist (treeVec t) (treeVec t') < 2 * (t.maxInnerDepth - t'.minInnerDepth)) := by
  let t_nb := triStarFourTree (by norm_num : (0 : ℝ) < 10)
  let t_cat := catFourTree (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 10)
  let t_bal := balFourTree (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 10)
  obtain ⟨hnb, hct_nb, hmin_nb, hmax_nb, hvec_nb⟩ :=
    triStarFourTree_props (by norm_num : (0 : ℝ) < 10)
  obtain ⟨hbin_c, hct_c, _, hmin_c, hmax_c, hvec_c⟩ :=
    catFourTree_props (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 10)
  obtain ⟨hbin_b, hct_b, hmin_b, _, hvec_b⟩ :=
    balFourTree_props (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 10)
  have hd_nb : tropicalAsymDist (treeVec t_nb) (treeVec t_bal) = 10 := by
    rw [hvec_nb, hvec_b, asymDist_pairVec6]; norm_num
  have hd_cb : tropicalAsymDist (treeVec t_cat) (treeVec t_bal) = 14 := by
    rw [hvec_c, hvec_b, asymDist_pairVec6]; norm_num
  exact ⟨⟨t_nb, t_bal, hnb, by rw [hct_nb, hct_b]; decide, by linarith, by linarith, hd_nb,
      by linarith, by linarith⟩,
    ⟨t_cat, t_bal, hbin_c, hbin_b, by rw [hct_c, hct_b]; decide, by linarith, by linarith, hd_cb,
      by linarith, by linarith⟩⟩

/-! ### 4. Scale-Sensitivity Counterexample for the Unnormalized Recovery Assumption -/

private noncomputable def rawScale : ℝ := (1 : ℝ) / 1000000000

private noncomputable def rawTree1 : CladeEquidistantTree (Fin 4) :=
  catFourTree (by norm_num [rawScale] : 0 < rawScale)
    (by norm_num [rawScale] : rawScale < 1000 * rawScale)

private noncomputable def rawTree2 : CladeEquidistantTree (Fin 4) :=
  catFourTree (by norm_num [rawScale] : 0 < 999 * rawScale)
    (by norm_num [rawScale] : 999 * rawScale < 1000 * rawScale)

private noncomputable def rawTree3 : CladeEquidistantTree (Fin 4) :=
  balFourTree (by norm_num [rawScale] : 0 < rawScale)
    (by norm_num [rawScale] : rawScale ≤ 1000 * rawScale)

private noncomputable def rawSites : Finset (TropicalTorus (TaxonPair (Fin 4))) := by
  classical exact {treeVec rawTree1, treeVec rawTree2, treeVec rawTree3}

private noncomputable def rawC12 : Finset (TropicalTorus (TaxonPair (Fin 4))) := by
  classical exact {treeVec rawTree1, treeVec rawTree2}

private noncomputable def rawC3 : Finset (TropicalTorus (TaxonPair (Fin 4))) := {treeVec rawTree3}

private noncomputable def rawC13 : Finset (TropicalTorus (TaxonPair (Fin 4))) := by
  classical exact {treeVec rawTree1, treeVec rawTree3}

private noncomputable def rawC2 : Finset (TropicalTorus (TaxonPair (Fin 4))) := {treeVec rawTree2}

private noncomputable def rawTruePart : Finset (Finset (TropicalTorus (TaxonPair (Fin 4)))) := by
  classical exact {rawC12, rawC3}

private noncomputable def rawAltPart : Finset (Finset (TropicalTorus (TaxonPair (Fin 4)))) := by
  classical exact {rawC13, rawC2}

private noncomputable def rawMed13 : TropicalTorus (TaxonPair (Fin 4)) :=
  TropicalTorus.mk (pairVec6 0 (2000 * rawScale) (2000 * rawScale)
    (2000 * rawScale) (2000 * rawScale) (2000 * rawScale))

private lemma rawTrees_symDist :
    tropicalSymDist (treeVec rawTree1) (treeVec rawTree2) = 1996 * rawScale ∧
      tropicalSymDist (treeVec rawTree1) (treeVec rawTree3) = 4 * rawScale ∧
      tropicalSymDist (treeVec rawTree2) (treeVec rawTree3) = 2000 * rawScale ∧
      tropicalAsymDist (treeVec rawTree1) rawMed13 = 4 * rawScale ∧
      tropicalAsymDist (treeVec rawTree3) rawMed13 = 2 * rawScale := by
  obtain ⟨_, _, _, _, _, hv1⟩ := catFourTree_props (by norm_num [rawScale] : 0 < rawScale)
    (by norm_num [rawScale] : rawScale < 1000 * rawScale)
  obtain ⟨_, _, _, _, _, hv2⟩ := catFourTree_props (by norm_num [rawScale] : 0 < 999 * rawScale)
    (by norm_num [rawScale] : 999 * rawScale < 1000 * rawScale)
  obtain ⟨_, _, _, _, hv3⟩ := balFourTree_props (by norm_num [rawScale] : 0 < rawScale)
    (by norm_num [rawScale] : rawScale ≤ 1000 * rawScale)
  dsimp only [rawTree1, rawTree2, rawTree3, rawMed13]
  rw [hv1, hv2, hv3]
  exact ⟨by rw [symDist_pairVec6]; norm_num [rawScale],
    by rw [symDist_pairVec6]; norm_num [rawScale],
    by rw [symDist_pairVec6]; norm_num [rawScale],
    by rw [asymDist_pairVec6]; norm_num [rawScale],
    by rw [asymDist_pairVec6]; norm_num [rawScale]⟩

private lemma rawTrees_ne :
    treeVec rawTree1 ≠ treeVec rawTree2 ∧
      treeVec rawTree1 ≠ treeVec rawTree3 ∧
      treeVec rawTree2 ≠ treeVec rawTree3 := by
  obtain ⟨hs12, hs13, hs23, _, _⟩ := rawTrees_symDist
  have hc : 0 < rawScale := by norm_num [rawScale]
  exact ⟨fun h ↦ by rw [h, tropicalSymDist_self] at hs12; linarith,
    fun h ↦ by rw [h, tropicalSymDist_self] at hs13; linarith,
    fun h ↦ by rw [h, tropicalSymDist_self] at hs23; linarith⟩

private lemma rawSites_nonempty_and_card : rawSites.Nonempty ∧ rawSites.card = 3 := by
  classical
  obtain ⟨h12, h13, h23⟩ := rawTrees_ne
  have hdef : rawSites = {treeVec rawTree1, treeVec rawTree2, treeVec rawTree3} := rfl
  refine ⟨⟨treeVec rawTree1, by rw [hdef]; simp⟩, ?_⟩
  rw [hdef, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

private lemma rawParts_loss_bounds :
    rawAltPart ≠ rawTruePart ∧
      tropPartitionLoss rawAltPart ≤ 6 * rawScale ∧
      1996 * rawScale ≤ tropPartitionLoss rawTruePart ∧
      tropMultiCenterLoss rawSites ![rawMed13, treeVec rawTree2] ≤ 6 * rawScale := by
  classical
  obtain ⟨hs12, _, _, hd1m, hd3m⟩ := rawTrees_symDist
  obtain ⟨h12, h13, h23⟩ := rawTrees_ne
  have hc12 : rawC12 = {treeVec rawTree1, treeVec rawTree2} := rfl
  have hc3 : rawC3 = {treeVec rawTree3} := rfl
  have hc13 : rawC13 = {treeVec rawTree1, treeVec rawTree3} := rfl
  have hc2 : rawC2 = {treeVec rawTree2} := rfl
  have htp : rawTruePart = {rawC12, rawC3} := rfl
  have hap : rawAltPart = {rawC13, rawC2} := rfl
  have hne_alt_true : rawAltPart ≠ rawTruePart := fun heq ↦ by
    have hm : rawC2 ∈ rawTruePart := by rw [← heq, hap]; simp
    rw [htp, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · have hq1 : treeVec rawTree1 ∈ rawC2 := h.symm ▸ (by rw [hc12]; simp)
      rw [hc2, Finset.mem_singleton] at hq1; exact h12 hq1
    · have hq2 : treeVec rawTree2 ∈ rawC3 := h ▸ (by rw [hc2]; simp)
      rw [hc3, Finset.mem_singleton] at hq2; exact h23 hq2
  have hne_13_2 : rawC13 ≠ rawC2 := fun h ↦ by
    have hq1 : treeVec rawTree1 ∈ rawC2 := h ▸ (by rw [hc13]; simp)
    rw [hc2, Finset.mem_singleton] at hq1; exact h12 hq1
  have hne_12_3 : rawC12 ≠ rawC3 := fun h ↦ by
    have hq1 : treeVec rawTree1 ∈ rawC3 := h ▸ (by rw [hc12]; simp)
    rw [hc3, Finset.mem_singleton] at hq1; exact h13 hq1
  have hfw2 : fermatWeberValue rawC2 = 0 :=
    le_antisymm ((fermatWeberValue_le_score rawC2 (treeVec rawTree2)).trans_eq
      (by rw [fermatWeberScore_apply, hc2, Finset.sum_singleton, tropicalAsymDist_self]))
      (fermatWeberValue_nonneg rawC2)
  have hfw13 : fermatWeberValue rawC13 ≤ 6 * rawScale := by
    refine (fermatWeberValue_le_score rawC13 rawMed13).trans ?_
    rw [fermatWeberScore_apply, hc13, Finset.sum_pair h13, hd1m, hd3m]; linarith
  have hl_alt : tropPartitionLoss rawAltPart ≤ 6 * rawScale := by
    rw [tropPartitionLoss_eq_sum_fermatWeberValue, hap, Finset.sum_pair hne_13_2, hfw2]; linarith
  have hl_true : 1996 * rawScale ≤ tropPartitionLoss rawTruePart := by
    rw [tropPartitionLoss_def, htp, Finset.sum_pair hne_12_3]
    have hnn3 : 0 ≤ fermatWeberScore rawC3 (tropicalMedian rawC3) := fermatWeberScore_nonneg _ _
    let m := tropicalMedian rawC12
    have hsc12 : 1996 * rawScale ≤ fermatWeberScore rawC12 m := by
      rw [fermatWeberScore_apply, hc12, Finset.sum_pair h12]
      calc 1996 * rawScale = tropicalSymDist (treeVec rawTree1) (treeVec rawTree2) := hs12.symm
        _ ≤ tropicalSymDist (treeVec rawTree1) m + tropicalSymDist m (treeVec rawTree2) :=
          tropicalSymDist_triangle _ m _
        _ = tropicalSymDist (treeVec rawTree1) m + tropicalSymDist (treeVec rawTree2) m := by
          rw [tropicalSymDist_comm m (treeVec rawTree2)]
        _ ≤ tropicalAsymDist (treeVec rawTree1) m + tropicalAsymDist (treeVec rawTree2) m :=
          add_le_add (tropicalSymDist_le_tropicalAsymDist _ m)
            (tropicalSymDist_le_tropicalAsymDist _ m)
    linarith
  have hmc : tropMultiCenterLoss rawSites ![rawMed13, treeVec rawTree2] ≤ 6 * rawScale := by
    have hsdef : rawSites = {treeVec rawTree1, treeVec rawTree2, treeVec rawTree3} := rfl
    rw [tropMultiCenterLoss_apply, hsdef, Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_pair h23]
    have hi1 := Finset.inf'_le
      (fun i : Fin 2 ↦ tropicalAsymDist (treeVec rawTree1) (![rawMed13, treeVec rawTree2] i))
      (Finset.mem_univ 0)
    have hi2 := Finset.inf'_le
      (fun i : Fin 2 ↦ tropicalAsymDist (treeVec rawTree2) (![rawMed13, treeVec rawTree2] i))
      (Finset.mem_univ 1)
    have hi3 := Finset.inf'_le
      (fun i : Fin 2 ↦ tropicalAsymDist (treeVec rawTree3) (![rawMed13, treeVec rawTree2] i))
      (Finset.mem_univ 0)
    dsimp at hi1 hi2 hi3
    rw [hd1m] at hi1; rw [tropicalAsymDist_self] at hi2; rw [hd3m] at hi3
    linarith
  exact ⟨hne_alt_true, hl_alt, hl_true, hmc⟩

private lemma rawKMeansPP_bounds (hS : rawSites.Nonempty) :
    pmfExpectation (kmeansPPCentersPMF rawSites hS tropicalAsymDist 1)
        (fun c₀ ↦ tropLloydLoss rawSites (tropKMeansPPFinalAssign rawSites c₀)) ≤ 216 * rawScale ∧
      pmfExpectation (kmeansPPCentersPMF rawSites hS tropicalAsymDist 1)
        (Set.indicator
          {c₀ | tropLloydClusters rawSites (tropKMeansPPFinalAssign rawSites c₀) = rawTruePart}
          (fun _ ↦ (1 : ℝ))) < 1 / 8 := by
  obtain ⟨_, _, hl_true, hmc⟩ := rawParts_loss_bounds
  let cOpt : Fin 2 → TropicalTorus (TaxonPair (Fin 4)) := ![rawMed13, treeVec rawTree2]
  have hbound := tropicalKMeansPP_expected_loss_le rawSites hS cOpt
  rw [card_taxonPair_fin4] at hbound
  change pmfExpectation (kmeansPPCentersPMF rawSites hS tropicalAsymDist 1)
      (fun c₀ ↦ tropLloydLoss rawSites (tropKMeansPPFinalAssign rawSites c₀)) ≤
    2 * (6 : ℝ) * (2 + Real.log (2 : ℝ)) * tropMultiCenterLoss rawSites cOpt at hbound
  have hlog2 : Real.log (2 : ℝ) < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  have hnn_mc : 0 ≤ tropMultiCenterLoss rawSites cOpt := tropMultiCenterLoss_nonneg rawSites cOpt
  have hexp : pmfExpectation (kmeansPPCentersPMF rawSites hS tropicalAsymDist 1)
      (fun c₀ ↦ tropLloydLoss rawSites (tropKMeansPPFinalAssign rawSites c₀)) ≤
      216 * rawScale := by
    have h1 : 2 * (6 : ℝ) * (2 + Real.log (2 : ℝ)) ≤ 36 := by linarith
    have h2 : 2 * (6 : ℝ) * (2 + Real.log (2 : ℝ)) * tropMultiCenterLoss rawSites cOpt ≤
        36 * (6 * rawScale) :=
      mul_le_mul h1 hmc hnn_mc (by norm_num)
    linarith
  let μ := kmeansPPCentersPMF rawSites hS tropicalAsymDist 1
  have hsupp := support_kmeansPPCentersPMF_subset_piFinset rawSites hS tropicalAsymDist 1
  let ind : (Fin 2 → TropicalTorus (TaxonPair (Fin 4))) → ℝ := Set.indicator
    {c₀ | tropLloydClusters rawSites (tropKMeansPPFinalAssign rawSites c₀) = rawTruePart}
    (fun _ ↦ (1 : ℝ))
  have hsum_le : (1996 * rawScale) * pmfExpectation μ ind ≤
      pmfExpectation μ
        (fun c₀ ↦ tropLloydLoss rawSites (tropKMeansPPFinalAssign rawSites c₀)) := by
    rw [pmfExpectation_eq_pmfFinsetExpectation hsupp,
      pmfExpectation_eq_pmfFinsetExpectation hsupp,
      pmfFinsetExpectation_apply, pmfFinsetExpectation_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun c₀ _ ↦ ?_
    rw [show (1996 * rawScale) * ((μ c₀).toReal * ind c₀) =
      (μ c₀).toReal * ((1996 * rawScale) * ind c₀) by ring]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hmem : tropLloydClusters rawSites (tropKMeansPPFinalAssign rawSites c₀) = rawTruePart
    · have hi : ind c₀ = 1 := Set.indicator_of_mem hmem _
      rw [hi, mul_one, tropLloydLoss_eq_tropPartitionLoss, hmem]; exact hl_true
    · have hi : ind c₀ = 0 := Set.indicator_of_notMem hmem _
      rw [hi, mul_zero]; exact tropLloydLoss_nonneg rawSites (tropKMeansPPFinalAssign rawSites c₀)
  have hc_pos : 0 < rawScale := by norm_num [rawScale]
  exact ⟨hexp, by nlinarith⟩

/-- Counterexample to the unnormalized recovery condition with `Ω - ω` in the denominator:
on `Fin 4` (`3 ≤ Fintype.card (Fin 4)`, `n = 6`, `k = 2`), scaling inner depths by `10⁻⁹` yields
three binary equidistant trees `t₁, t₂, t₃` (`t₁, t₂` sharing coarse type `P₁`, `t₃` of coarse
type `P₂ ≠ P₁`) satisfying that inequality for which:
(1) the intermediate lower-bound expression `ω * ((3 - 2 * (Ω / ω)) * n + (3 / 2) * N - 2)` is
strictly negative;
(2) the coarse-type clustering `C_true = {{treeVec t₁, treeVec t₂}, {treeVec t₃}}` has strictly
larger partition loss than `C_alt = {{treeVec t₁, treeVec t₃}, {treeVec t₂}}` and is not globally
optimal;
(3) the expected final loss of tropical `2`-means++ is strictly smaller than
`tropPartitionLoss C_true`; and
(4) tropical `2`-means++ outputs `C_true` with probability strictly less than `1 / 8`. -/
theorem counterexample_raw_thm_tropicalkmeans :
    ∃ (t₁ t₂ t₃ : CladeEquidistantTree (Fin 4))
      (S : Finset (TropicalTorus (TaxonPair (Fin 4)))) (hS : S.Nonempty)
      (C_true C_alt : Finset (Finset (TropicalTorus (TaxonPair (Fin 4)))))
      (C₁₂ C₁₃ C₃ C₂ : Finset (TropicalTorus (TaxonPair (Fin 4))))
      (ω Ω : ℝ),
      let n : ℝ := (Fintype.card (TaxonPair (Fin 4)) : ℝ)
      let N : ℝ := (Fintype.card (Fin 4) : ℝ)
      3 ≤ Fintype.card (Fin 4) ∧ 0 < ω ∧ ω < Ω ∧
      t₁.IsBinary ∧ t₂.IsBinary ∧ t₃.IsBinary ∧
      t₁.coarseType = t₂.coarseType ∧ t₁.coarseType ≠ t₃.coarseType ∧
      ω ≤ t₁.minInnerDepth ∧ ω ≤ t₂.minInnerDepth ∧ ω ≤ t₃.minInnerDepth ∧
      t₁.maxInnerDepth ≤ Ω ∧ t₂.maxInnerDepth ≤ Ω ∧ t₃.maxInnerDepth ≤ Ω ∧
      (S : Set _) = {treeVec t₁, treeVec t₂, treeVec t₃} ∧ S.card = 3 ∧
      (C₁₂ : Set _) = {treeVec t₁, treeVec t₂} ∧ (C₃ : Set _) = {treeVec t₃} ∧
      (C₁₃ : Set _) = {treeVec t₁, treeVec t₃} ∧ (C₂ : Set _) = {treeVec t₂} ∧
      (C_true : Set _) = {C₁₂, C₃} ∧ (C_alt : Set _) = {C₁₃, C₂} ∧ C_alt ≠ C_true ∧
      Ω / ω < 1 + (n + N - 1) / (4 * n * (2 * n - N + 1) * (n - 1) * (Ω - ω) * (S.card : ℝ)) ∧
      ω * ((3 - 2 * (Ω / ω)) * n + (3 / 2 : ℝ) * N - 2) < 0 ∧
      tropPartitionLoss C_alt < tropPartitionLoss C_true ∧
      optTropMultiCenterLoss S 2 < tropPartitionLoss C_true ∧
      pmfExpectation (kmeansPPCentersPMF S hS tropicalAsymDist 1)
          (fun c₀ ↦ tropLloydLoss S (tropKMeansPPFinalAssign S c₀)) <
        tropPartitionLoss C_true ∧
      pmfExpectation (kmeansPPCentersPMF S hS tropicalAsymDist 1)
          (Set.indicator {c₀ | tropLloydClusters S (tropKMeansPPFinalAssign S c₀) = C_true}
            (fun _ ↦ (1 : ℝ))) < 1 / 8 := by
  obtain ⟨hS, hScard⟩ := rawSites_nonempty_and_card
  obtain ⟨hb₁, hct₁, _, hmin₁, hmax₁, _⟩ := catFourTree_props
    (by norm_num [rawScale] : 0 < rawScale) (by norm_num [rawScale] : rawScale < 1000 * rawScale)
  obtain ⟨hb₂, hct₂, _, hmin₂, hmax₂, _⟩ := catFourTree_props
    (by norm_num [rawScale] : 0 < 999 * rawScale)
    (by norm_num [rawScale] : 999 * rawScale < 1000 * rawScale)
  obtain ⟨hb₃, hct₃, hmin₃, hmax₃, _⟩ := balFourTree_props
    (by norm_num [rawScale] : 0 < rawScale) (by norm_num [rawScale] : rawScale ≤ 1000 * rawScale)
  obtain ⟨hne_alt, hl_alt, hl_true, hmc⟩ := rawParts_loss_bounds
  obtain ⟨hexp, hprob⟩ := rawKMeansPP_bounds hS
  have hopt : optTropMultiCenterLoss rawSites 2 ≤ 6 * rawScale :=
    (optTropMultiCenterLoss_le rawSites ![rawMed13, treeVec rawTree2]).trans hmc
  have hc_pos : 0 < rawScale := by norm_num [rawScale]
  refine ⟨rawTree1, rawTree2, rawTree3, rawSites, hS, rawTruePart, rawAltPart,
    rawC12, rawC13, rawC3, rawC2, rawScale, 1000 * rawScale, ?_⟩
  refine ⟨by decide, hc_pos, by linarith, hb₁, hb₂, hb₃,
    by change (catFourTree _ _).coarseType = (catFourTree _ _).coarseType; rw [hct₁, hct₂],
    by
      change (catFourTree _ _).coarseType ≠ (balFourTree _ _).coarseType
      rw [hct₁, hct₃]; decide,
    by change rawScale ≤ (catFourTree _ _).minInnerDepth; linarith,
    by change rawScale ≤ (catFourTree _ _).minInnerDepth; linarith,
    by change rawScale ≤ (balFourTree _ _).minInnerDepth; linarith,
    by change (catFourTree _ _).maxInnerDepth ≤ 1000 * rawScale; linarith,
    by change (catFourTree _ _).maxInnerDepth ≤ 1000 * rawScale; linarith,
    by change (balFourTree _ _).maxInnerDepth ≤ 1000 * rawScale; linarith,
    by classical simp [rawSites], hScard,
    by classical simp [rawC12], by simp [rawC3],
    by classical simp [rawC13], by simp [rawC2],
    by classical simp [rawTruePart], by classical simp [rawAltPart], hne_alt,
    ?_, ?_, by linarith, by linarith, by linarith, hprob⟩
  · rw [card_taxonPair_fin4, Fintype.card_fin, hScard]; norm_num [rawScale]
  · rw [card_taxonPair_fin4, Fintype.card_fin]; norm_num [rawScale]

end FourTaxonInfrastructure

end Papers.arxiv_2602_24095

end
