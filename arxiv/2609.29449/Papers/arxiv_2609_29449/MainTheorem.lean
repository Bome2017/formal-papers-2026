module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Gehrunger, "Linear crossing families
   via dual levels", arXiv:2609.29449, https://arxiv.org/abs/2609.29449. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeometricGraph.AvoidanceDefect
public import PaperLib.Combinatorics.SimpleGraph.GeometricGraph.AvoidanceExtraction
public import PaperLib.Combinatorics.SimpleGraph.GeometricGraph.CrossingFamily
public import PaperLib.Combinatorics.SimpleGraph.GeometricGraph.SpokeSet
public import PaperLib.Geometry.Euclidean.OrderType.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2609_29449.CrossingExtraction
public import Papers.arxiv_2609_29449.Defs

/-!
# Linear Crossing Families via Dual Levels — Main Results and Applications

This module completes the formalization of Tim Gehrunger's paper
*"Linear crossing families via dual levels"* (`arXiv:2609.29449`), connecting the dual-level
deletion bound (`Papers.arxiv_2609_29449.CrossingExtraction`) with the Pach--Rubin--Tardos
near-avoidance extraction lemma (`PaperLib.Combinatorics.GeometricGraph.AvoidanceExtraction`)
and Schnider's spoke-set construction (`PaperLib.Combinatorics.GeometricGraph.SpokeSet`).

## Main declarations

- `Papers.arxiv_2609_29449.eq_defect`: definitional formula for the avoidance defect `t(A, B)`.
- `Papers.arxiv_2609_29449.prt_extraction`: Pach--Rubin--Tardos near-avoidance extraction
  lemma.
- `Papers.arxiv_2609_29449.extraction_corollary`: near-avoidance extraction for complete
  general-position point sets.
- `Papers.arxiv_2609_29449.main_theorem`: every general-position set of `n ≥ 2` points in the
  plane contains a crossing family of size at least `c * n`.
- `Papers.arxiv_2609_29449.plane_tree_partition_corollary`: edge partition of `K(P)` into at
  most `(1 - ε) * n` plane trees.
- `Papers.arxiv_2609_29449.spanning_double_stars_corollary`: packing of at least `c * n`
  edge-disjoint plane spanning double stars of diameter at most `3`.
- `Papers.arxiv_2609_29449.spoke_set_remark`: existence of a spoke set of size at least `c * n`
  for every general-position set of `n ≥ 2` points (Section 2 Remark).
-/

public section

open scoped EuclideanGeometry
open PaperLib

namespace Papers.arxiv_2609_29449

universe u

private lemma inGeneralPosition_coe_of_isInGeneralPositionSet
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (hP : EuclideanSpace.IsInGeneralPositionSet P) :
    EuclideanSpace.InGeneralPosition (Subtype.val : P → EuclideanSpace ℝ (Fin 2)) :=
  EuclideanSpace.isInGeneralPositionSet_def P ▸ hP

private lemma crossingFamily_pullback_subtype
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    {F : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hF : EuclideanGeometry.IsCrossingFamilyOn P F) :
    ∃ F_P : Finset (Sym2 P),
      F_P.card = F.card ∧
      EuclideanGeometry.IsCrossingFamily (F_P.image (Sym2.map Subtype.val)) := by
  classical
  rw [EuclideanGeometry.isCrossingFamilyOn_iff] at hF
  let mkSub : {e : Sym2 (EuclideanSpace ℝ (Fin 2)) // e ∈ F} → Sym2 P := fun ⟨e, he⟩ ↦
    s(⟨e.out.1, hF.2 e he _ (Sym2.out_fst_mem e)⟩,
      ⟨e.out.2, hF.2 e he _ (Sym2.out_snd_mem e)⟩)
  let F_P : Finset (Sym2 P) := F.attach.image mkSub
  have hout (e₀ : Sym2 (EuclideanSpace ℝ (Fin 2))) : s(e₀.out.1, e₀.out.2) = e₀ :=
    @Quotient.out_eq _ (Sym2.Rel.setoid _) e₀
  have himg : F_P.image (Sym2.map Subtype.val) = F := by
    ext e
    simp only [F_P, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨e', ⟨e₀, he₀, rfl⟩, rfl⟩
      have hmap : Sym2.map (Subtype.val : P → EuclideanSpace ℝ (Fin 2)) (mkSub ⟨e₀, he₀⟩) =
          e₀ := by
        dsimp [mkSub]
        exact hout e₀
      rwa [hmap]
    · intro he
      refine ⟨mkSub ⟨e, he⟩, ⟨e, he, rfl⟩, ?_⟩
      dsimp [mkSub]
      exact hout e
  have hcard : F_P.card = F.card := by
    have hinj : Function.Injective (Sym2.map (Subtype.val : P → EuclideanSpace ℝ (Fin 2))) :=
      Sym2.map.injective Subtype.coe_injective
    rw [← Finset.card_image_of_injective F_P hinj, himg]
  exact ⟨F_P, hcard, himg ▸ hF.1⟩

/-- **Equation**: the avoidance defect `t(A, B)` counts the unordered
pairs in `A` whose supporting line meets `convexHull ℝ B` plus the unordered pairs in `B` whose
supporting line meets `convexHull ℝ A`. -/
theorem eq_defect (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    EuclideanGeometry.avoidanceDefect A B =
      (@Finset.filter _ (fun s ↦ ∃ a b, s = {a, b} ∧ EuclideanGeometry.lineMeetsConvexHull a b B)
        (Classical.decPred _) (A.powersetCard 2)).card +
      (@Finset.filter _ (fun s ↦ ∃ a b, s = {a, b} ∧ EuclideanGeometry.lineMeetsConvexHull a b A)
        (Classical.decPred _) (B.powersetCard 2)).card :=
  EuclideanGeometry.avoidanceDefect_def A B

/-- **Lemma 2.1 (, Pach--Rubin--Tardos Lemma 3.3)**:
there exists an absolute constant `K₀ > 0` such that, for every positive integer `m` and every
`0 < ε < 1` and `δ > 0`, a geometric graph `G = (V, E)` whose vertices are in general position
and which satisfies `|V| ≥ K₀ * m / (ε ^ 4 * δ ^ 5)` and `|E| ≥ δ * |V| ^ 2` contains
separated subsets `A, B ⊆ V` with `|A| = |B| = m`, `t(A, B) ≤ ε * m ^ 2`, and at least
`δ * m ^ 2` edges joining `A` to `B`. -/
theorem prt_extraction :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
        (p : V → EuclideanSpace ℝ (Fin 2)), EuclideanSpace.InGeneralPosition p →
        ∀ {m : ℕ}, 1 ≤ m → ∀ {ε δ : ℝ}, 0 < ε → ε < 1 → 0 < δ →
        K₀ * (m : ℝ) / (ε ^ 4 * δ ^ 5) ≤ (Fintype.card V : ℝ) →
        δ * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
        ∃ A B : Finset V, Disjoint A B ∧ A.card = m ∧ B.card = m ∧
          EuclideanGeometry.AreSeparatedSets (A.image p) (B.image p) ∧
          (EuclideanGeometry.avoidanceDefect (A.image p) (B.image p) : ℝ) ≤ ε * (m : ℝ) ^ 2 ∧
          δ * (m : ℝ) ^ 2 ≤ (((A ×ˢ B).filter (fun e ↦ G.Adj e.1 e.2)).card : ℝ) := by
  refine ⟨(SimpleGraph.prtExtractionConst : ℝ), ?_, ?_⟩
  · simp only [SimpleGraph.prtExtractionConst_def, EuclideanGeometry.lowCrossingConst_def,
      Convex.cuttingConst_def]
    norm_num
  · intro V _ G _ _ p hp m hm ε δ hε0 hε1 hδ hcard hG
    exact SimpleGraph.exists_separated_avoidanceDefect_le_of_card_ge G p hp hm hε0 hε1 hδ hcard hG

/-- **Corollary 2.2**: there is an absolute constant `K ≥ 2` such
that, for every `0 < ε < 1`, every positive integer `m`, and every general-position point set
`P` of cardinality `n ≥ K * ε⁻¹ ^ 4 * m` in the real plane, there are separated subsets
`A, B ⊆ P` satisfying `|A| = |B| = m` and `t(A, B) ≤ ε * m ^ 2`. -/
theorem extraction_corollary :
    ∃ K : ℝ, 2 ≤ K ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ {m : ℕ}, 1 ≤ m →
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
        EuclideanSpace.IsInGeneralPositionSet P →
        K * ε⁻¹ ^ 4 * (m : ℝ) ≤ (P.card : ℝ) →
        ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
          A ⊆ P ∧ B ⊆ P ∧ A.card = m ∧ B.card = m ∧
          EuclideanGeometry.AreSeparatedSets A B ∧
          (EuclideanGeometry.avoidanceDefect A B : ℝ) ≤ ε * (m : ℝ) ^ 2 := by
  classical
  obtain ⟨K₀, hK₀, hPRT⟩ := prt_extraction.{0}
  refine ⟨max 2 (4 ^ 5 * K₀), le_max_left _ _, fun {ε} hε0 hε1 {m} hm P hP hcard ↦ ?_⟩
  have hK_ge : 4 ^ 5 * K₀ ≤ max 2 (4 ^ 5 * K₀) := le_max_right _ _
  have hK2 : (2 : ℝ) ≤ max 2 (4 ^ 5 * K₀) := le_max_left _ _
  have hinv_gt : (1 : ℝ) < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
  have hinv4 : (1 : ℝ) ≤ ε⁻¹ ^ 4 := one_le_pow₀ hinv_gt.le
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hP_ge2_real : (2 : ℝ) ≤ (P.card : ℝ) := by
    calc (2 : ℝ) = 2 * 1 * 1 := by ring
      _ ≤ max 2 (4 ^ 5 * K₀) * ε⁻¹ ^ 4 * (m : ℝ) := by gcongr
      _ ≤ (P.card : ℝ) := hcard
  have hP_ge2 : 2 ≤ P.card := by exact_mod_cast hP_ge2_real
  let G : SimpleGraph P := ⊤
  have hp : EuclideanSpace.InGeneralPosition (Subtype.val : P → EuclideanSpace ℝ (Fin 2)) :=
    inGeneralPosition_coe_of_isInGeneralPositionSet P hP
  have hcard_prt : K₀ * (m : ℝ) / (ε ^ 4 * (1 / 4 : ℝ) ^ 5) ≤ (Fintype.card P : ℝ) := by
    rw [Fintype.card_coe]
    have h1 : K₀ * (m : ℝ) / (ε ^ 4 * (1 / 4 : ℝ) ^ 5) = (4 ^ 5 * K₀) * ε⁻¹ ^ 4 * (m : ℝ) := by
      field_simp
    rw [h1]
    calc (4 ^ 5 * K₀) * ε⁻¹ ^ 4 * (m : ℝ)
        ≤ max 2 (4 ^ 5 * K₀) * ε⁻¹ ^ 4 * (m : ℝ) := by gcongr
      _ ≤ (P.card : ℝ) := hcard
  have hG_dense : (1 / 4 : ℝ) * (Fintype.card P : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) := by
    rw [Fintype.card_coe, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe,
      Nat.choose_two_right]
    have hnat : P.card ^ 2 ≤ 4 * (P.card * (P.card - 1) / 2) := by
      have hev : 2 ∣ P.card * (P.card - 1) := (Nat.even_mul_pred_self P.card).two_dvd
      rw [show 4 * (P.card * (P.card - 1) / 2) = 2 * (2 * (P.card * (P.card - 1) / 2)) by ring,
        Nat.mul_div_cancel' hev]
      zify [show 1 ≤ P.card by omega]
      nlinarith
    have hreal : (P.card : ℝ) ^ 2 ≤ 4 * ((P.card * (P.card - 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  obtain ⟨A₀, B₀, _, hA₀, hB₀, hsep, hdef, _⟩ :=
    hPRT G Subtype.val hp hm hε0 hε1 (by norm_num) hcard_prt hG_dense
  refine ⟨A₀.image Subtype.val, B₀.image Subtype.val,
    Finset.image_subset_iff.mpr fun x _ ↦ x.2,
    Finset.image_subset_iff.mpr fun x _ ↦ x.2,
    (Finset.card_image_of_injective A₀ Subtype.coe_injective).trans hA₀,
    (Finset.card_image_of_injective B₀ Subtype.coe_injective).trans hB₀,
    hsep, hdef⟩

/-- **Theorem 1.1**: there is an absolute constant `c > 0` such that every
set of `n ≥ 2` points in the plane in general position contains a crossing family of size at
least `c * n`. -/
theorem main_theorem :
    ∃ c : ℝ, 0 < c ∧
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
        EuclideanSpace.IsInGeneralPositionSet P → 2 ≤ P.card →
        ∃ F : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))),
          EuclideanGeometry.IsCrossingFamilyOn P F ∧ c * (P.card : ℝ) ≤ (F.card : ℝ) := by
  classical
  obtain ⟨K, hK2, hExt⟩ := extraction_corollary
  let H : ℕ := Nat.ceil (K * 4 ^ 4)
  have hKH : K * 4 ^ 4 ≤ (H : ℝ) := Nat.le_ceil _
  have hH_real : (512 : ℝ) ≤ (H : ℝ) := by
    have : (512 : ℝ) ≤ K * 4 ^ 4 := by linarith
    exact this.trans hKH
  have hH2 : 2 ≤ H := by
    have : (2 : ℝ) ≤ (H : ℝ) := by linarith
    exact_mod_cast this
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  refine ⟨1 / (8 * (H : ℝ)), by positivity, fun P hP hn ↦ ?_⟩
  by_cases hlarge : 2 * H ≤ P.card
  · let m : ℕ := P.card / H
    have hm2 : 2 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    have hm1 : 1 ≤ m := by omega
    have hcard_m : K * (1 / 4 : ℝ)⁻¹ ^ 4 * (m : ℝ) ≤ (P.card : ℝ) := by
      have hHm : (H : ℝ) * (m : ℝ) ≤ (P.card : ℝ) := by
        exact_mod_cast Nat.mul_div_le P.card H
      calc K * (1 / 4 : ℝ)⁻¹ ^ 4 * (m : ℝ)
          = (K * 4 ^ 4) * (m : ℝ) := by ring
        _ ≤ (H : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hKH (Nat.cast_nonneg _)
        _ ≤ (P.card : ℝ) := hHm
    obtain ⟨A, B, hAP, hBP, hA, hB, hsep, hdef_real⟩ :=
      hExt (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) hm1 P hP hcard_m
    have hdef : 4 * EuclideanGeometry.avoidanceDefect A B ≤ m ^ 2 := by
      have : 4 * (EuclideanGeometry.avoidanceDefect A B : ℝ) ≤ (m : ℝ) ^ 2 := by linarith
      exact_mod_cast this
    have hgpAB : EuclideanSpace.IsInGeneralPositionSet (A ∪ B) :=
      hP.subset (Finset.union_subset hAP hBP)
    obtain ⟨F, hF_sub, hF_cross, hF_real, _⟩ :=
      exists_crossingFamily_div_four_of_defect_le hm1 hA hB hsep hgpAB hdef
    have hF_on : EuclideanGeometry.IsCrossingFamilyOn P F :=
      EuclideanGeometry.isCrossingFamilyOn_iff.mpr ⟨hF_cross, fun e he x hx ↦
        Finset.union_subset hAP hBP (mem_union_of_mem_joiningSegments (hF_sub he) hx)⟩
    have hP_le : (P.card : ℝ) ≤ 2 * (H : ℝ) * (m : ℝ) := by
      have hlt : P.card < H * (m + 1) := Nat.lt_mul_div_succ P.card (by omega)
      have hle_nat : P.card ≤ 2 * H * m := by nlinarith
      exact_mod_cast hle_nat
    have hF_bound : (1 / (8 * (H : ℝ))) * (P.card : ℝ) ≤ (F.card : ℝ) := by
      calc (1 / (8 * (H : ℝ))) * (P.card : ℝ)
          ≤ (1 / (8 * (H : ℝ))) * (2 * (H : ℝ) * (m : ℝ)) := by gcongr
        _ = (m : ℝ) / 4 := by field_simp; ring
        _ ≤ (F.card : ℝ) := hF_real
    exact ⟨F, hF_on, hF_bound⟩
  · push Not at hlarge
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    let F : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := {s(a, b)}
    have hF_cross : EuclideanGeometry.IsCrossingFamily F := by
      rw [EuclideanGeometry.isCrossingFamily_iff]
      refine ⟨fun e he ↦ ?_, fun e he f hf hef ↦ ?_⟩
      · rw [Finset.mem_singleton] at he
        subst he
        simpa using hab
      · rw [Finset.mem_singleton] at he hf
        exact absurd (he.trans hf.symm) hef
    have hF_on : EuclideanGeometry.IsCrossingFamilyOn P F := by
      rw [EuclideanGeometry.isCrossingFamilyOn_iff]
      refine ⟨hF_cross, fun e he x hx ↦ ?_⟩
      rw [Finset.mem_singleton] at he
      subst he
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    have hP_lt : (P.card : ℝ) ≤ 2 * (H : ℝ) := by
      exact_mod_cast (by omega : P.card ≤ 2 * H)
    have hF_bound : (1 / (8 * (H : ℝ))) * (P.card : ℝ) ≤ (F.card : ℝ) := by
      have hcard1 : (F.card : ℝ) = 1 := by simp [F]
      rw [hcard1]
      calc (1 / (8 * (H : ℝ))) * (P.card : ℝ)
          ≤ (1 / (8 * (H : ℝ))) * (2 * (H : ℝ)) := by gcongr
        _ = 1 / 4 := by field_simp; ring
        _ ≤ 1 := by norm_num
    exact ⟨F, hF_on, hF_bound⟩

/-- **Corollary 2.3**: there exists an absolute constant
`ε > 0` such that, for every set `P` of `n ≥ 2` points in the plane in general position, the
edges of the complete geometric graph `K(P)` can be partitioned into at most `(1 - ε) * n`
plane trees. -/
theorem plane_tree_partition_corollary :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
        EuclideanSpace.IsInGeneralPositionSet P → 2 ≤ P.card →
        ∃ m : ℕ, (m : ℝ) ≤ (1 - ε) * (P.card : ℝ) ∧
          ∃ T : Fin m → (⊤ : SimpleGraph P).Subgraph,
            (∀ i, (T i).coe.IsTree) ∧
            (∀ i, PaperLib.SimpleGraph.IsPlaneGeometricGraph (T i).coe
              ((Subtype.val : P → EuclideanSpace ℝ (Fin 2)) ∘ Subtype.val)) ∧
            Pairwise (fun i j ↦ Disjoint (T i).edgeSet (T j).edgeSet) ∧
            (∀ e ∈ (⊤ : SimpleGraph P).edgeSet, ∃ i, e ∈ (T i).edgeSet) ∧
            (∀ i, (T i).edgeSet ⊆ (⊤ : SimpleGraph P).edgeSet) := by
  obtain ⟨c, hc, hMain⟩ := main_theorem
  refine ⟨c, hc, fun P hP hn ↦ ?_⟩
  obtain ⟨F, hF_on, hF_card⟩ := hMain P hP hn
  obtain ⟨F_P, hFP_card, hFP_cross⟩ := crossingFamily_pullback_subtype P hF_on
  have hp : EuclideanSpace.InGeneralPosition (Subtype.val : P → EuclideanSpace ℝ (Fin 2)) :=
    inGeneralPosition_coe_of_isInGeneralPositionSet P hP
  have h2F : 2 * F.card ≤ P.card := hF_on.two_mul_card_le
  have hFP_le : F_P.card ≤ Fintype.card P := by
    rw [Fintype.card_coe, hFP_card]
    omega
  refine ⟨Fintype.card P - F_P.card, ?_,
    SimpleGraph.exists_plane_tree_partition_of_crossingFamily hp hFP_cross⟩
  rw [Nat.cast_sub hFP_le, Fintype.card_coe, hFP_card]
  linarith

/-- **Corollary 2.4**: there exists an absolute constant
`c > 0` such that, for every set `P` of `n ≥ 2` points in the plane in general position, the
complete geometric graph `K(P)` contains at least `c * n` edge-disjoint plane spanning trees,
each a double star of diameter at most `3`. -/
theorem spanning_double_stars_corollary :
    ∃ c : ℝ, 0 < c ∧
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
        EuclideanSpace.IsInGeneralPositionSet P → 2 ≤ P.card →
        ∃ k : ℕ, c * (P.card : ℝ) ≤ (k : ℝ) ∧
          ∃ T : Fin k → SimpleGraph P,
            (∀ i, (T i).IsTree) ∧
            (∀ i, PaperLib.SimpleGraph.IsPlaneGeometricGraph (T i)
              (Subtype.val : P → EuclideanSpace ℝ (Fin 2))) ∧
            (∀ i, (T i).diam ≤ 3 ∧ (T i).ediam ≤ 3) ∧
            (∀ i, ∃ a b : ℕ, Nonempty ((T i) ≃g SimpleGraph.doubleStar a b)) ∧
            Pairwise fun i j ↦ Disjoint (T i).edgeSet (T j).edgeSet := by
  obtain ⟨c, hc, hMain⟩ := main_theorem
  refine ⟨c, hc, fun P hP hn ↦ ?_⟩
  obtain ⟨F, hF_on, hF_card⟩ := hMain P hP hn
  obtain ⟨F_P, hFP_card, hFP_cross⟩ := crossingFamily_pullback_subtype P hF_on
  have hp : EuclideanSpace.InGeneralPosition (Subtype.val : P → EuclideanSpace ℝ (Fin 2)) :=
    inGeneralPosition_coe_of_isInGeneralPositionSet P hP
  refine ⟨F_P.card, hFP_card ▸ hF_card,
    SimpleGraph.exists_edgeDisjoint_plane_spanning_double_star_of_crossingFamily hp hFP_cross⟩

/-- **Remark (Section 2, Spoke sets, Bose--Hurtado--Rivera-Campo--Wood Problem 17)**:
there exists an absolute constant `c > 0` such that every set `P` of `n ≥ 2` points in the
plane in general position admits a spoke set of at least `c * n` lines. -/
theorem spoke_set_remark :
    ∃ c : ℝ, 0 < c ∧
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
        EuclideanSpace.IsInGeneralPositionSet P → 2 ≤ P.card →
        ∃ S : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
          EuclideanGeometry.IsSpokeSet P S ∧ c * (P.card : ℝ) ≤ (S.card : ℝ) := by
  obtain ⟨c, hc, hMain⟩ := main_theorem
  refine ⟨c, hc, fun P hP hn ↦ ?_⟩
  obtain ⟨F, hF_on, hF_card⟩ := hMain P hP hn
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨S, hS_card, hS_spoke⟩ := EuclideanGeometry.exists_spokeSet_of_crossingFamily hPne hF_on
  exact ⟨S, hS_spoke, hS_card ▸ hF_card⟩

end Papers.arxiv_2609_29449

end
