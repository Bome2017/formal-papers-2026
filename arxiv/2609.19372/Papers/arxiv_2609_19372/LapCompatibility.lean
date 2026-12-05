module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franklin Ashworth, Oliver Clarke, Jeffrey
   Giansiracusa, Jackson Jones, Julio Quijas-Aceves, Yue Ren, "The phylogenetic rank of a
   graph", arXiv:2609.19372v1, https://arxiv.org/abs/2609.19372. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.GrassmannianTwo
public import PaperLib.Analysis.MetricGraph.BunemanTree
public import Papers.arxiv_2609_19372.LapsAndClaps

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tropical Grassmannian Clap Criterion and Pairwise Lap Compatibility

Formalization of Subsection 5.2 ("Checks for Compatibility") of `arXiv:2609.19372v1` under standard
Lean axioms (`exactAlgorithm.tex`, L520–650):
- **Proposition 5.13**: `LieOnPairGeodesic`, `lapPolytope`, `mem_lapPolytope_iff_endpoints`,
  `isClap_iff_lapPolytope_inter_tropicalGrassmannianTwo_nonempty` (and `_of_field`),
  `lapPolytopeSeparateLiesOnPair`, and `prismGraph_lapPolytopeSeparateLiesOnPair_inter_empty`.
- **Lemma 5.14**: `fourPointContract{X,Y,Dist}`, four-point contractions on `Fin 4` and `X`.
- **Theorem 5.15 & Cor. 5.17 & Ex. 5.18**: `isClap_pair_of_mem_inter`, `isClap_pair_iff`,
  `IsTShaped`, `IsVShaped`, `not_isClap_of_isTShaped`, `isClap_of_isVShaped`, and examples.
-/
public section
namespace Papers.arxiv_2609_19372
open MvPolynomial

/-! ### 1. Lap Compatibility Polytope and Tropical Grassmannian Criterion (Proposition 5.13) -/
section TropicalCompatibility
variable {V : Type*}
/-- Vertices `i` and `j` lie on a common geodesic between the endpoints of `p : Sym2 V` in `G`. -/
def LieOnPairGeodesic (G : SimpleGraph V) (p : Sym2 V) (i j : V) : Prop :=
  ∃ a b, p = s(a, b) ∧ ∃ (k : ℕ) (γ : Fin (k + 1) → V),
    IsGraphGeodesic G γ ∧ γ 0 = a ∧ γ (Fin.last k) = b ∧ LiesOnGeodesic γ i ∧ LiesOnGeodesic γ j
theorem lieOnPairGeodesic_def (G : SimpleGraph V) (p : Sym2 V) (i j : V) : LieOnPairGeodesic G p i j
    = (∃ a b, p = s(a, b) ∧ ∃ (k : ℕ) (γ : Fin (k + 1) → V), IsGraphGeodesic G γ ∧ γ 0 = a ∧
      γ (Fin.last k) = b ∧ LiesOnGeodesic γ i ∧ LiesOnGeodesic γ j) := by rfl
@[simp, grind =] theorem lieOnPairGeodesic_iff {G : SimpleGraph V} {p : Sym2 V} {i j : V} :
    LieOnPairGeodesic G p i j ↔ ∃ a b, p = s(a, b) ∧ ∃ (k : ℕ) (γ : Fin (k + 1) → V),
      IsGraphGeodesic G γ ∧ γ 0 = a ∧ γ (Fin.last k) = b ∧ LiesOnGeodesic γ i ∧
        LiesOnGeodesic γ j := by rfl
/-- On the diagonal `i = j`, `LieOnPairGeodesic G p i i` coincides with `LiesOnPair G p i`. -/
@[grind =] theorem lieOnPairGeodesic_self_iff {G : SimpleGraph V} {p : Sym2 V} {i : V} :
    LieOnPairGeodesic G p i i ↔ LiesOnPair G p i := by
  simp only [lieOnPairGeodesic_iff, liesOnPair_iff, and_self]
/-- Every common-geodesic pair on `p` has both vertices satisfying `LiesOnPair G p`. -/
theorem LieOnPairGeodesic.liesOnPair {G : SimpleGraph V} {p : Sym2 V} {i j : V}
    (h : LieOnPairGeodesic G p i j) : LiesOnPair G p i ∧ LiesOnPair G p j :=
  let ⟨a, b, hp, k, γ, hγ, h0, hk, hi, hj⟩ := h
  ⟨liesOnPair_iff.mpr ⟨a, b, hp, k, γ, hγ, h0, hk, hi⟩,
    liesOnPair_iff.mpr ⟨a, b, hp, k, γ, hγ, h0, hk, hj⟩⟩
/-- In a connected graph `G`, the endpoints `a, b` of `s(a, b)` satisfy `LieOnPairGeodesic`. -/
theorem lieOnPairGeodesic_endpoints {G : SimpleGraph V} (hG : G.Connected) (a b : V) :
    LieOnPairGeodesic G s(a, b) a b :=
  let w := hG.geodesicWalk a b
  ⟨a, b, rfl, w.length, fun l ↦ w.getVert l.1, isGraphGeodesic_iff.mpr
    ⟨fun l ↦ w.adj_getVert_succ l.2,
      by dsimp; rw [w.getVert_zero, w.getVert_length, hG.geodesicWalk_length]⟩, w.getVert_zero,
    w.getVert_length, liesOnGeodesic_iff.mpr ⟨0, w.getVert_zero⟩,
    liesOnGeodesic_iff.mpr ⟨Fin.last w.length, w.getVert_length⟩⟩
/-- Contraction polytope $P_C \subseteq \mathbb{R}^{\binom{V}{2}}$ of Proposition 5.13. -/
def lapPolytope (G : SimpleGraph V) (C : Set (Sym2 V)) : Set (Sym2OffDiag V → ℝ) :=
  {d | (∀ e, 0 ≤ d e) ∧ (∀ i j, sym2OffDiagExtend d i j ≤ (G.dist i j : ℝ)) ∧
    (∀ i j l, sym2OffDiagExtend d i j ≤ sym2OffDiagExtend d i l + sym2OffDiagExtend d l j) ∧
    (∀ p ∈ C, ∀ i j, LieOnPairGeodesic G p i j → sym2OffDiagExtend d i j = (G.dist i j : ℝ))}
theorem lapPolytope_def (G : SimpleGraph V) (C : Set (Sym2 V)) : lapPolytope G C =
    {d | (∀ e, 0 ≤ d e) ∧ (∀ i j, sym2OffDiagExtend d i j ≤ (G.dist i j : ℝ)) ∧
      (∀ i j l, sym2OffDiagExtend d i j ≤ sym2OffDiagExtend d i l + sym2OffDiagExtend d l j) ∧
      (∀ p ∈ C, ∀ i j, LieOnPairGeodesic G p i j → sym2OffDiagExtend d i j = G.dist i j)} := by rfl
@[simp, grind =] theorem mem_lapPolytope_iff {G : SimpleGraph V} {C : Set (Sym2 V)}
    {d : Sym2OffDiag V → ℝ} : d ∈ lapPolytope G C ↔ (∀ e, 0 ≤ d e) ∧
      (∀ i j, sym2OffDiagExtend d i j ≤ (G.dist i j : ℝ)) ∧
      (∀ i j l, sym2OffDiagExtend d i j ≤ sym2OffDiagExtend d i l + sym2OffDiagExtend d l j) ∧
      (∀ p ∈ C, ∀ i j, LieOnPairGeodesic G p i j → sym2OffDiagExtend d i j = G.dist i j) := by rfl
/-- Geodesic $C$-consistency in `lapPolytope G C` is equivalent to endpoint equality (Lemma 5.3). -/
theorem mem_lapPolytope_iff_endpoints {G : SimpleGraph V} (hG : G.Connected) {C : Set (Sym2 V)}
    {d : Sym2OffDiag V → ℝ} : d ∈ lapPolytope G C ↔ (∀ e, 0 ≤ d e) ∧
      (∀ i j, sym2OffDiagExtend d i j ≤ (G.dist i j : ℝ)) ∧
      (∀ i j l, sym2OffDiagExtend d i j ≤ sym2OffDiagExtend d i l + sym2OffDiagExtend d l j) ∧
      (∀ ⦃a b⦄, s(a, b) ∈ C → sym2OffDiagExtend d a b = (G.dist a b : ℝ)) := by
  rw [mem_lapPolytope_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hlip ↦ and_congr_right fun htri ↦
    ⟨fun hcons a b hab ↦ hcons s(a, b) hab a b (lieOnPairGeodesic_endpoints hG a b), ?_⟩
  rintro hend p hp i j ⟨a, b, rfl, k, γ, hγ, rfl, rfl, hi, hj⟩
  obtain ⟨li, rfl⟩ := liesOnGeodesic_iff.mp hi; obtain ⟨lj, rfl⟩ := liesOnGeodesic_iff.mp hj
  let _ : PseudoMetricSpace V :=
    { dist := sym2OffDiagExtend d, dist_self := sym2OffDiagExtend_self d,
      dist_comm := sym2OffDiagExtend_comm d, dist_triangle u l w := htri u w l }
  exact (geodesic_isometry_iff_dist_endpoints_eq (T := V) hγ (ι := id) hlip).mpr (hend hp) li lj
/-- **Proposition 5.13** over any `[Field k] [CharZero k]`. -/
theorem isClap_iff_lapPolytope_inter_tropicalGrassmannianTwo_nonempty_of_field (k : Type*)
    [Field k] [CharZero k] [Finite V] [LinearOrder V] {G : SimpleGraph V} (hG : G.Connected)
    {C : Set (Sym2 V)} (hC : C ⊆ lapSet G) :
    IsClap G C ↔ (lapPolytope G C ∩ tropicalGrassmannianTwo k V).Nonempty := by
  refine ⟨fun hclap ↦ ?_, fun ⟨d, hdP, hdT⟩ ↦ ?_⟩
  · rcases isClap_iff.mp hclap with ⟨-, T, ι, hreal⟩
    rcases realizesLapSet_iff.mp hreal with ⟨hlip, hend⟩
    let d := sym2OffDiagRestrict (fun i j ↦ dist (ι i) (ι j)) (fun _ _ ↦ dist_comm _ _)
    have hext : ∀ i j, sym2OffDiagExtend d i j = dist (ι i) (ι j) :=
      sym2OffDiagExtend_sym2OffDiagRestrict _ _ (fun _ ↦ dist_self _)
    refine ⟨d, (mem_lapPolytope_iff_endpoints hG).mpr ⟨fun e ↦ ?_,
      fun i j ↦ (hext i j).trans_le (hlip i j),
      fun i j l ↦ by rw [hext, hext, hext]; exact dist_triangle (ι i) (ι l) (ι j),
      fun a b hab ↦ (hext a b).trans (hend hab)⟩, ?_⟩
    · obtain ⟨i, j, hij, rfl⟩ := exists_lt_eq_sym2OffDiagMk e
      rw [← sym2OffDiagExtend_of_ne d hij.ne, hext]; exact dist_nonneg
    · rw [sym2OffDiagRestrict_mem_tropicalGrassmannianTwo_iff k]; intro i j l m _ _ _ _ _ _
      simpa only [dist_comm (ι l) (ι j)] using Metric.satisfiesFourPointCondition_iff.mp
        (Metric.IsRealTree.satisfiesFourPointCondition T.Point) (ι i) (ι j) (ι l) (ι m)
  · rcases (mem_lapPolytope_iff_endpoints hG).mp hdP with ⟨_, hlip, htri, hend⟩
    let instPM : PseudoMetricSpace V :=
      { dist := sym2OffDiagExtend d, dist_self := sym2OffDiagExtend_self d,
        dist_comm := sym2OffDiagExtend_comm d, dist_triangle u l w := htri u w l }
    have hse_d : ∀ x y, @Dist.dist V instPM.toDist x y = sym2OffDiagExtend d x y := fun _ _ ↦ rfl
    have h4 : @Metric.SatisfiesFourPointCondition V instPM := by
      rw [@Metric.satisfiesFourPointCondition_iff_distinct V instPM]
      intro s t u v hst hsu hsv htu htv huv
      have hp := (mem_tropicalGrassmannianTwo_iff_forall_pairwise_ne k).mp hdT
      have h1 := hp s t u v hst hsu hsv htu htv huv
      have h2 := hp s u t v hsu hst hsv htu.symm huv htv
      have h3 := hp s v u t hsv hsu hst huv.symm htv.symm htu.symm
      rw [sym2OffDiagExtend_comm d t u] at h1
      rw [sym2OffDiagExtend_comm d v u, sym2OffDiagExtend_comm d v t, max_comm] at h3
      simp only [hse_d]; exact ⟨h1, h2, h3⟩
    obtain ⟨T, instMT, _, instRT, f, hf⟩ :=
      (@Metric.satisfiesFourPointCondition_iff_exists_isRealTree_isometry V instPM ‹_›).mp h4
    exact @isClap_of_isRealTree V T ‹_› instMT instRT G C hC f
      (realizesLapSet_iff.mpr ⟨fun u w ↦ ((hf.dist_eq u w).trans (hse_d u w)).trans_le (hlip u w),
        fun a b hab ↦ ((hf.dist_eq a b).trans (hse_d a b)).trans (hend hab)⟩)
/-- **Proposition 5.13** over `ℚ`. -/
theorem isClap_iff_lapPolytope_inter_tropicalGrassmannianTwo_nonempty [Finite V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) {C : Set (Sym2 V)} (hC : C ⊆ lapSet G) :
    IsClap G C ↔ (lapPolytope G C ∩ tropicalGrassmannianTwo ℚ V).Nonempty :=
  isClap_iff_lapPolytope_inter_tropicalGrassmannianTwo_nonempty_of_field ℚ hG hC
/-- Variant of $P_C$ imposing separate single-vertex `LiesOnPair` hypotheses across geodesics. -/
def lapPolytopeSeparateLiesOnPair (G : SimpleGraph V) (C : Set (Sym2 V)) :
    Set (Sym2OffDiag V → ℝ) :=
  {d | (∀ e, 0 ≤ d e) ∧ (∀ i j, sym2OffDiagExtend d i j ≤ (G.dist i j : ℝ)) ∧
    (∀ i j l, sym2OffDiagExtend d i j ≤ sym2OffDiagExtend d i l + sym2OffDiagExtend d l j) ∧
    (∀ p ∈ C, ∀ i j, LiesOnPair G p i → LiesOnPair G p j →
      sym2OffDiagExtend d i j = (G.dist i j : ℝ))}
theorem lapPolytopeSeparateLiesOnPair_def (G : SimpleGraph V) (C : Set (Sym2 V)) :
    lapPolytopeSeparateLiesOnPair G C =
      {d | (∀ e, 0 ≤ d e) ∧ (∀ i j, sym2OffDiagExtend d i j ≤ (G.dist i j : ℝ)) ∧
        (∀ i j l, sym2OffDiagExtend d i j ≤ sym2OffDiagExtend d i l + sym2OffDiagExtend d l j) ∧
        (∀ p ∈ C, ∀ i j, LiesOnPair G p i → LiesOnPair G p j →
          sym2OffDiagExtend d i j = (G.dist i j : ℝ))} := by rfl
@[simp, grind =] theorem mem_lapPolytopeSeparateLiesOnPair_iff {G : SimpleGraph V}
    {C : Set (Sym2 V)} {d : Sym2OffDiag V → ℝ} : d ∈ lapPolytopeSeparateLiesOnPair G C ↔
      (∀ e, 0 ≤ d e) ∧ (∀ i j, sym2OffDiagExtend d i j ≤ (G.dist i j : ℝ)) ∧
      (∀ i j l, sym2OffDiagExtend d i j ≤ sym2OffDiagExtend d i l + sym2OffDiagExtend d l j) ∧
      (∀ p ∈ C, ∀ i j, LiesOnPair G p i → LiesOnPair G p j →
        sym2OffDiagExtend d i j = (G.dist i j : ℝ)) := by rfl
/-- `lapPolytopeSeparateLiesOnPair G C` is contained in `lapPolytope G C`. -/
theorem lapPolytopeSeparateLiesOnPair_subset_lapPolytope (G : SimpleGraph V) (C : Set (Sym2 V)) :
    lapPolytopeSeparateLiesOnPair G C ⊆ lapPolytope G C := fun _ ⟨h1, h2, h3, h4⟩ ↦
  ⟨h1, h2, h3, fun p hp i j hij ↦ h4 p hp i j hij.liesOnPair.1 hij.liesOnPair.2⟩
/-- Counterexample on `prismGraph`: `C = {s(0, 4)}` is a clap, yet `lapPolytopeSeparateLiesOnPair`
has empty intersection with `tropicalGrassmannianTwo ℚ (Fin 6)`. -/
theorem prismGraph_lapPolytopeSeparateLiesOnPair_inter_empty : IsClap prismGraph {s(0, 4)} ∧
    lapPolytopeSeparateLiesOnPair prismGraph {s(0, 4)} ∩ tropicalGrassmannianTwo ℚ (Fin 6) = ∅ := by
  have hp : s((0 : Fin 6), 4) ∈ lapSet prismGraph := by
    rw [mem_lapSet_iff, isLap_prismGraph_iff]; decide
  refine ⟨isClap_singleton_of_isLap prismGraph_connected hp,
    Set.eq_empty_iff_forall_notMem.mpr fun d ⟨hdP, hdT⟩ ↦ ?_⟩
  rcases mem_lapPolytopeSeparateLiesOnPair_iff.mp hdP with ⟨_, hlip, _, hsep⟩
  have hd : ∀ u v : Fin 6, prismGraph.dist u v =
      if u = v then 0 else if prismAdjBool u v then 1 else 2 := fun u v ↦ by
    rw [prismGraph_dist_eq]; simp only [prismGraph_adj_iff]
  have hl : ∀ v ∈ ({0, 1, 3, 4} : Finset (Fin 6)), LiesOnPair prismGraph s(0, 4) v := fun v hv ↦
    (liesOnPair_mk_iff_dist_add_eq prismGraph_connected 0 4 v).mpr (by
      rw [hd, hd, hd]; simp only [prismAdjBool_def]; revert v hv; decide)
  have he04 : sym2OffDiagExtend d 0 4 = 2 := by
    rw [hsep s(0, 4) rfl 0 4 (hl 0 (by decide)) (hl 4 (by decide)), hd]; norm_num [prismAdjBool_def]
  have he13 : sym2OffDiagExtend d 1 3 = 2 := by
    rw [hsep s(0, 4) rfl 1 3 (hl 1 (by decide)) (hl 3 (by decide)), hd]; norm_num [prismAdjBool_def]
  have := (hlip 0 1).trans_eq (by rw [hd]; norm_num [prismAdjBool_def] : _ = (1 : ℝ))
  have := (hlip 3 4).trans_eq (by rw [hd]; norm_num [prismAdjBool_def] : _ = (1 : ℝ))
  have := (hlip 0 3).trans_eq (by rw [hd]; norm_num [prismAdjBool_def] : _ = (1 : ℝ))
  have := (hlip 1 4).trans_eq (by rw [hd]; norm_num [prismAdjBool_def] : _ = (1 : ℝ))
  have h4 := (mem_tropicalGrassmannianTwo_iff_forall_pairwise_ne ℚ).mp hdT
    0 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [sym2OffDiagExtend_comm d 4 1, sym2OffDiagExtend_comm d 4 3] at h4
  rcases le_max_iff.mp h4 with h | h <;> linarith
end TropicalCompatibility

/-! ### 2. Closed-Form Four-Point Metric Contraction (Lemma 5.14) -/

section FourPointContraction
/-- Closed-form contracted `(0, 1)`-distance $x$ in Lemma 5.14. -/
noncomputable def fourPointContractX (d : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (max (max |d 0 2 - d 1 2| |d 0 3 - d 1 3|) (d 0 2 + d 1 3 - d 2 3) +
    min (d 0 1) (d 0 2 + d 1 3 - max |d 0 2 - d 0 3| |d 1 2 - d 1 3|)) / 2
theorem fourPointContractX_def (d : Fin 4 → Fin 4 → ℝ) : fourPointContractX d =
    (max (max |d 0 2 - d 1 2| |d 0 3 - d 1 3|) (d 0 2 + d 1 3 - d 2 3) +
      min (d 0 1) (d 0 2 + d 1 3 - max |d 0 2 - d 0 3| |d 1 2 - d 1 3|)) / 2 := by rfl
/-- Closed-form contracted `(2, 3)`-distance $y = d(0, 2) + d(1, 3) - x$ in Lemma 5.14. -/
noncomputable def fourPointContractY (d : Fin 4 → Fin 4 → ℝ) : ℝ :=
  d 0 2 + d 1 3 - fourPointContractX d
theorem fourPointContractY_def (d : Fin 4 → Fin 4 → ℝ) :
    fourPointContractY d = d 0 2 + d 1 3 - fourPointContractX d := by rfl
/-- Altered four-point distance $d'$ replacing `d 0 1` and `d 2 3` and keeping other pairs fixed. -/
noncomputable def fourPointContractDist (d : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then fourPointContractX d
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then fourPointContractY d else d i j
theorem fourPointContractDist_def (d : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    fourPointContractDist d i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then fourPointContractX d
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then fourPointContractY d else d i j := by rfl
private lemma abs_add_abs_le_of_pm {a b S : ℝ}
    (h1 : a + b ≤ S) (h2 : a - b ≤ S) (h3 : -a + b ≤ S) (h4 : -a - b ≤ S) : |a| + |b| ≤ S := by
  rcases abs_choice a with ha | ha <;> rcases abs_choice b with hb | hb <;> rw [ha, hb] <;> linarith
private lemma tri6 (x a b : ℝ) (h1 : |a - b| ≤ x) (h2 : x ≤ a + b) :
    (x ≤ a + b ∧ x ≤ b + a) ∧ (a ≤ x + b ∧ a ≤ b + x) ∧ (b ≤ x + a ∧ b ≤ a + x) := by
  rcases abs_le.mp h1 with ⟨_, _⟩
  exact ⟨⟨h2, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
private lemma fourPointContract_bounds {d : Fin 4 → Fin 4 → ℝ}
    (hsym : ∀ i j, d i j = d j i) (hnn : ∀ i j, 0 ≤ d i j) (htri : ∀ i j k, d i k ≤ d i j + d j k)
    (h1 : d 0 3 + d 1 2 ≤ d 0 2 + d 1 3) (h2 : d 0 2 + d 1 3 ≤ d 0 1 + d 2 3) :
    let x := fourPointContractX d; let y := fourPointContractY d
    0 ≤ x ∧ 0 ≤ y ∧ x ≤ d 0 1 ∧ y ≤ d 2 3 ∧
      |d 0 2 - d 1 2| ≤ x ∧ x ≤ d 0 2 + d 1 2 ∧ |d 0 3 - d 1 3| ≤ x ∧ x ≤ d 0 3 + d 1 3 ∧
      |d 0 2 - d 0 3| ≤ y ∧ y ≤ d 0 2 + d 0 3 ∧ |d 1 2 - d 1 3| ≤ y ∧ y ≤ d 1 2 + d 1 3 ∧
      x + y = d 0 2 + d 1 3 := by
  set S := d 0 2 + d 1 3 with hS; set Lx := max |d 0 2 - d 1 2| |d 0 3 - d 1 3| with hLx
  set Ly := max |d 0 2 - d 0 3| |d 1 2 - d 1 3| with hLy
  have hLx0 : 0 ≤ Lx := le_max_of_le_left (abs_nonneg _)
  have hLy0 : 0 ≤ Ly := le_max_of_le_left (abs_nonneg _)
  have hLx_d01 : Lx ≤ d 0 1 := max_le
    (abs_le.mpr ⟨by linarith [htri 1 0 2, hsym 1 0], by linarith [htri 0 1 2]⟩)
    (abs_le.mpr ⟨by linarith [htri 1 0 3, hsym 1 0], by linarith [htri 0 1 3]⟩)
  have hLy_d23 : Ly ≤ d 2 3 := max_le (abs_le.mpr ⟨by linarith [htri 0 2 3, hsym 0 2, hsym 0 3],
    by linarith [htri 0 3 2, hsym 3 2]⟩)
    (abs_le.mpr ⟨by linarith [htri 1 2 3], by linarith [htri 1 3 2, hsym 3 2]⟩)
  have ha1 := abs_add_abs_le_of_pm (a := d 0 2 - d 1 2) (b := d 0 2 - d 0 3) (S := S)
    (by linarith [htri 0 3 1, htri 0 1 2, hsym 3 1]) (by linarith [hnn 1 2, hnn 1 3])
    (by linarith [hnn 0 3]) (by linarith [hnn 0 2])
  have ha2 := abs_add_abs_le_of_pm (a := d 0 2 - d 1 2) (b := d 1 2 - d 1 3) (S := S)
    (by linarith [hnn 1 3]) (by linarith [hnn 1 2]) (by linarith [hnn 0 3, hnn 1 3])
    (by linarith [hnn 0 2])
  have ha3 := abs_add_abs_le_of_pm (a := d 0 3 - d 1 3) (b := d 0 2 - d 0 3) (S := S)
    (by linarith [hnn 1 3]) (by linarith [hnn 1 2, hnn 1 3]) (by linarith [hnn 0 3])
    (by linarith [hnn 0 2])
  have ha4 := abs_add_abs_le_of_pm (a := d 0 3 - d 1 3) (b := d 1 2 - d 1 3) (S := S)
    (by linarith [hnn 1 3]) (by linarith [hnn 1 2]) (by linarith [hnn 0 3, hnn 0 2])
    (by linarith [htri 1 2 0, htri 1 0 3, hsym 2 0])
  have hLx_SLy : Lx ≤ S - Ly := max_le
    (le_sub_iff_add_le.mpr ((add_max |d 0 2 - d 1 2| _ _).trans_le (max_le ha1 ha2)))
    (le_sub_iff_add_le.mpr ((add_max |d 0 3 - d 1 3| _ _).trans_le (max_le ha3 ha4)))
  have hlo_hi : max Lx (S - d 2 3) ≤ min (d 0 1) (S - Ly) :=
    max_le (le_min hLx_d01 hLx_SLy) (le_min (by linarith) (by linarith))
  have hx_eq : fourPointContractX d = (max Lx (S - d 2 3) + min (d 0 1) (S - Ly)) / 2 := by
    rw [fourPointContractX_def, ← hS, ← hLx, ← hLy]
  have hLx_x : Lx ≤ fourPointContractX d := (le_max_left _ _).trans (by linarith)
  have hS_x : S - d 2 3 ≤ fourPointContractX d := (le_max_right _ _).trans (by linarith)
  have hx_d01 : fourPointContractX d ≤ d 0 1 := (by linarith : _ ≤ min _ _).trans (min_le_left _ _)
  have hx_SLy : fourPointContractX d ≤ S - Ly :=
    (by linarith : _ ≤ min _ _).trans (min_le_right _ _)
  have hy_d23 : fourPointContractY d ≤ d 2 3 := by rw [fourPointContractY_def, ← hS]; linarith
  have hLy_y : Ly ≤ fourPointContractY d := by rw [fourPointContractY_def, ← hS]; linarith
  exact ⟨by linarith, by linarith, hx_d01, hy_d23,
    (le_max_left _ _).trans hLx_x, hx_d01.trans (by linarith [htri 0 2 1, hsym 2 1]),
    (le_max_right _ _).trans hLx_x, hx_d01.trans (by linarith [htri 0 3 1, hsym 3 1]),
    (le_max_left _ _).trans hLy_y, hy_d23.trans (by linarith [htri 2 0 3, hsym 2 0]),
    (le_max_right _ _).trans hLy_y, hy_d23.trans (by linarith [htri 2 1 3, hsym 2 1]),
    by rw [fourPointContractY_def]; ring⟩
private lemma fourPointContract_pos {d : Fin 4 → Fin 4 → ℝ}
    (hpos : ∀ i j, i ≠ j → 0 < d i j) (h1 : d 0 3 + d 1 2 ≤ d 0 2 + d 1 3) :
    0 < fourPointContractX d ∧ 0 < fourPointContractY d := by
  have hp01 := hpos 0 1 (by decide); have hp23 := hpos 2 3 (by decide)
  have hp02 := hpos 0 2 (by decide); have hp13 := hpos 1 3 (by decide)
  have hp03 := hpos 0 3 (by decide); have hp12 := hpos 1 2 (by decide)
  set S := d 0 2 + d 1 3 with hS; set Lx := max |d 0 2 - d 1 2| |d 0 3 - d 1 3| with hLx
  set Ly := max |d 0 2 - d 0 3| |d 1 2 - d 1 3| with hLy
  have hLy_lt : Ly < S := max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
    (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hLx_lt : Lx < S := max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
    (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hx_eq : fourPointContractX d = (max Lx (S - d 2 3) + min (d 0 1) (S - Ly)) / 2 := by
    rw [fourPointContractX_def, ← hS, ← hLx, ← hLy]
  have := lt_min hp01 (by linarith : 0 < S - Ly)
  have := max_lt hLx_lt (by linarith : S - d 2 3 < S)
  have : 0 ≤ max Lx (S - d 2 3) := le_max_of_le_left (le_max_of_le_left (abs_nonneg _))
  have := (min_le_right (d 0 1) (S - Ly)).trans (sub_le_self S (le_max_of_le_left (abs_nonneg _)))
  exact ⟨by linarith, by rw [fourPointContractY_def, ← hS]; linarith⟩
/-- **Lemma 5.14** on `PseudoMetricSpace (Fin 4)`. -/
theorem exists_pseudoMetricSpace_fourPointContract_fin4 (inst : PseudoMetricSpace (Fin 4))
    (h1 : inst.dist 0 3 + inst.dist 1 2 ≤ inst.dist 0 2 + inst.dist 1 3)
    (h2 : inst.dist 0 2 + inst.dist 1 3 ≤ inst.dist 0 1 + inst.dist 2 3) :
    ∃ inst' : PseudoMetricSpace (Fin 4),
      (∀ i j, inst'.dist i j = fourPointContractDist inst.dist i j) ∧
      (∀ i j, s(i, j) ≠ s(0, 1) → s(i, j) ≠ s(2, 3) → inst'.dist i j = inst.dist i j) ∧
      (∀ i j, inst'.dist i j ≤ inst.dist i j) ∧
      inst'.dist 0 3 + inst'.dist 1 2 ≤ inst'.dist 0 2 + inst'.dist 1 3 ∧
      inst'.dist 0 2 + inst'.dist 1 3 = inst'.dist 0 1 + inst'.dist 2 3 ∧
      @Metric.SatisfiesFourPointCondition (Fin 4) inst' := by
  let d : Fin 4 → Fin 4 → ℝ := inst.dist; let d' := fourPointContractDist d
  have d_self : ∀ i, d i i = 0 := @dist_self (Fin 4) inst
  have d_comm : ∀ i j, d i j = d j i := @dist_comm (Fin 4) inst
  have d_nn : ∀ i j, 0 ≤ d i j := fun i j ↦ @dist_nonneg (Fin 4) inst i j
  obtain ⟨hx0, hy0, hx_le, hy_le, h012a, h012b, h013a, h013b, h023a, h023b, h123a, h123b, hsum⟩ :=
    fourPointContract_bounds d_comm d_nn (@dist_triangle (Fin 4) inst) h1 h2
  have hself : ∀ i, d' i i = 0 := fun i ↦ by
    fin_cases i <;> simp [d', fourPointContractDist_def, d_self]
  have hcomm : ∀ i j, d' i j = d' j i := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [d', fourPointContractDist_def, d_comm]
  have hnn' : ∀ i j, 0 ≤ d' i j := fun i j ↦ by
    dsimp only [d']; rw [fourPointContractDist_def]; split_ifs; exacts [hx0, hy0, d_nn i j]
  have hpres : ∀ i j, s(i, j) ≠ s(0, 1) → s(i, j) ≠ s(2, 3) → d' i j = d i j := fun i j h01 h23 ↦ by
    dsimp only [d']; rw [fourPointContractDist_def]; split_ifs with c1 c2
    · rcases c1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [absurd rfl h01, absurd Sym2.eq_swap h01]
    · rcases c2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [absurd rfl h23, absurd Sym2.eq_swap h23]
    · rfl
  have hle_all : ∀ i j, d' i j ≤ d i j := fun i j ↦ by
    dsimp only [d']; rw [fourPointContractDist_def]; split_ifs with c1 c2
    · rcases c1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hx_le, hx_le.trans_eq (d_comm 0 1)]
    · rcases c2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hy_le, hy_le.trans_eq (d_comm 2 3)]
    · exact le_rfl
  have hd01 : d' 0 1 = fourPointContractX d := by simp [d', fourPointContractDist_def]
  have hd23 : d' 2 3 = fourPointContractY d := by simp [d', fourPointContractDist_def]
  have hd02 := hpres 0 2 (by decide) (by decide); have hd13 := hpres 1 3 (by decide) (by decide)
  have hd03 := hpres 0 3 (by decide) (by decide); have hd12 := hpres 1 2 (by decide) (by decide)
  obtain ⟨⟨t1, t1'⟩, ⟨t2, t2'⟩, ⟨t3, t3'⟩⟩ := tri6 (d' 0 1) (d' 0 2) (d' 1 2)
    (by rw [hd02, hd12, hd01]; exact h012a) (by rw [hd02, hd12, hd01]; exact h012b)
  obtain ⟨⟨t4, t4'⟩, ⟨t5, t5'⟩, ⟨t6, t6'⟩⟩ := tri6 (d' 0 1) (d' 0 3) (d' 1 3)
    (by rw [hd03, hd13, hd01]; exact h013a) (by rw [hd03, hd13, hd01]; exact h013b)
  obtain ⟨⟨t7, t7'⟩, ⟨t8, t8'⟩, ⟨t9, t9'⟩⟩ := tri6 (d' 2 3) (d' 0 2) (d' 0 3)
    (by rw [hd02, hd03, hd23]; exact h023a) (by rw [hd02, hd03, hd23]; exact h023b)
  obtain ⟨⟨t10, t10'⟩, ⟨t11, t11'⟩, ⟨t12, t12'⟩⟩ := tri6 (d' 2 3) (d' 1 2) (d' 1 3)
    (by rw [hd12, hd13, hd23]; exact h123a) (by rw [hd12, hd13, hd23]; exact h123b)
  have hf2 : ∀ h, (⟨2, h⟩ : Fin 4) = 2 := fun _ ↦ rfl
  have hf3 : ∀ h, (⟨3, h⟩ : Fin 4) = 3 := fun _ ↦ rfl
  have htri' : ∀ i j k, d' i k ≤ d' i j + d' j k := fun i j k ↦ by
    by_cases hik : i = k; · subst hik; rw [hself]; exact add_nonneg (hnn' i j) (hnn' j i)
    by_cases hij : i = j; · subst hij; rw [hself, zero_add]
    by_cases hjk : j = k; · subst hjk; rw [hself, add_zero]
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      fin_cases k <;> (try exact absurd rfl hik) <;> (try exact absurd rfl hjk) <;>
      dsimp only <;> (try rw [Fin.zero_eta]) <;> (try rw [Fin.mk_one]) <;>
      (try rw [hf2]) <;> (try rw [hf3]) <;>
      (try rw [hcomm 1 0]) <;> (try rw [hcomm 2 0]) <;> (try rw [hcomm 3 0]) <;>
      (try rw [hcomm 2 1]) <;> (try rw [hcomm 3 1]) <;> (try rw [hcomm 3 2]) <;>
      first | exact t1 | exact t1' | exact t2 | exact t2' | exact t3 | exact t3' |
        exact t4 | exact t4' | exact t5 | exact t5' | exact t6 | exact t6' |
        exact t7 | exact t7' | exact t8 | exact t8' | exact t9 | exact t9' |
        exact t10 | exact t10' | exact t11 | exact t11' | exact t12 | exact t12'
  let inst' : PseudoMetricSpace (Fin 4) :=
    { dist := d', dist_self := hself, dist_comm := hcomm, dist_triangle := htri' }
  have hd'_eq : ∀ x y : Fin 4, @Dist.dist (Fin 4) inst'.toDist x y = d' x y := fun _ _ ↦ rfl
  have h4 : @Metric.SatisfiesFourPointCondition (Fin 4) inst' := by
    let w : Sym2OffDiag (Fin 4) → ℝ := sym2OffDiagRestrict d' hcomm
    have hw_ext : ∀ x y, sym2OffDiagExtend w x y = d' x y :=
      sym2OffDiagExtend_sym2OffDiagRestrict d' hcomm hself
    have hw_mem : w ∈ tropicalGrassmannianTwo ℚ (Fin 4) := by
      rw [mem_tropicalGrassmannianTwo_iff_fourPoint ℚ]; intro i j l m hij hjl hlm
      obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 3 :=
        ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
      dsimp only; simp only [w, sym2OffDiagRestrict_mk, hd01, hd23, hd02, hd13, hd03, hd12]
      exact ⟨le_max_of_le_left (by linarith), le_max_of_le_left (by linarith),
        le_max_of_le_right (by linarith)⟩
    rw [@Metric.satisfiesFourPointCondition_iff_distinct (Fin 4) inst']
    intro s t u v hst hsu hsv htu htv huv
    have hp := (mem_tropicalGrassmannianTwo_iff_forall_pairwise_ne ℚ).mp hw_mem
    have h4a := hp s t u v hst hsu hsv htu htv huv
    have h4b := hp s u t v hsu hst hsv htu.symm huv htv
    have h4c := hp s v u t hsv hsu hst huv.symm htv.symm htu.symm
    simp only [hw_ext] at h4a h4b h4c; rw [hcomm t u] at h4a
    rw [hcomm v u, hcomm v t, max_comm] at h4c; simp only [hd'_eq]; exact ⟨h4a, h4b, h4c⟩
  exact ⟨inst', fun _ _ ↦ rfl, hpres, hle_all,
    by simp only [hd'_eq]; linarith, by simp only [hd'_eq]; linarith, h4⟩
/-- **Lemma 5.14** on strict `MetricSpace (Fin 4)`. -/
theorem exists_metricSpace_fourPointContract_fin4 (inst : MetricSpace (Fin 4))
    (h1 : inst.dist 0 3 + inst.dist 1 2 ≤ inst.dist 0 2 + inst.dist 1 3)
    (h2 : inst.dist 0 2 + inst.dist 1 3 ≤ inst.dist 0 1 + inst.dist 2 3) :
    ∃ inst' : MetricSpace (Fin 4), (∀ i j, inst'.dist i j = fourPointContractDist inst.dist i j) ∧
      (∀ i j, s(i, j) ≠ s(0, 1) → s(i, j) ≠ s(2, 3) → inst'.dist i j = inst.dist i j) ∧
      (∀ i j, inst'.dist i j ≤ inst.dist i j) ∧
      inst'.dist 0 3 + inst'.dist 1 2 ≤ inst'.dist 0 2 + inst'.dist 1 3 ∧
      inst'.dist 0 2 + inst'.dist 1 3 = inst'.dist 0 1 + inst'.dist 2 3 ∧
      @Metric.SatisfiesFourPointCondition (Fin 4) inst'.toPseudoMetricSpace := by
  obtain ⟨instPM, hdef, hpres, hle, hc1, hc2, h4⟩ :=
    exists_pseudoMetricSpace_fourPointContract_fin4 inst.toPseudoMetricSpace h1 h2
  have hpos_d : ∀ i j : Fin 4, i ≠ j → 0 < inst.dist i j :=
    fun _ _ hij ↦ @dist_pos (Fin 4) inst _ _ |>.mpr hij
  obtain ⟨hx_pos, hy_pos⟩ := fourPointContract_pos hpos_d h1
  refine ⟨{ toPseudoMetricSpace := instPM, eq_of_dist_eq_zero := fun {i j} h0 ↦ ?_ },
    hdef, hpres, hle, hc1, hc2, h4⟩
  by_contra hij; have hd_pos := hpos_d i j hij; change instPM.dist i j = 0 at h0
  rw [hdef i j, fourPointContractDist_def] at h0; split_ifs at h0 <;> linarith
/-- Polymorphic four-element `PseudoMetricSpace` formulation of **Lemma 5.14** along `e`. -/
theorem exists_pseudoMetricSpace_fourPointContract {X : Type*} [inst : PseudoMetricSpace X]
    (e : Fin 4 ≃ X) (h1 : dist (e 0) (e 3) + dist (e 1) (e 2) ≤ dist (e 0) (e 2) + dist (e 1) (e 3))
    (h2 : dist (e 0) (e 2) + dist (e 1) (e 3) ≤ dist (e 0) (e 1) + dist (e 2) (e 3)) :
    ∃ inst' : PseudoMetricSpace X, (∀ i j, s(i, j) ≠ s(0, 1) → s(i, j) ≠ s(2, 3) →
        inst'.dist (e i) (e j) = inst.dist (e i) (e j)) ∧
      (∀ x y, inst'.dist x y ≤ inst.dist x y) ∧ inst'.dist (e 0) (e 3) + inst'.dist (e 1) (e 2) ≤
        inst'.dist (e 0) (e 2) + inst'.dist (e 1) (e 3) ∧
      inst'.dist (e 0) (e 2) + inst'.dist (e 1) (e 3) =
        inst'.dist (e 0) (e 1) + inst'.dist (e 2) (e 3) ∧
      @Metric.SatisfiesFourPointCondition X inst' := by
  let instFin := PseudoMetricSpace.induced e inst
  have hfin_d : ∀ i j, instFin.dist i j = inst.dist (e i) (e j) := fun _ _ ↦ rfl
  obtain ⟨instPM, _, hpres, hle, hc1, hc2, h4⟩ := exists_pseudoMetricSpace_fourPointContract_fin4
    instFin (by simp only [hfin_d]; exact h1) (by simp only [hfin_d]; exact h2)
  let instX := PseudoMetricSpace.induced e.symm instPM
  have hx_d : ∀ x y, instX.dist x y = instPM.dist (e.symm x) (e.symm y) := fun _ _ ↦ rfl
  refine ⟨instX, fun i j h01 h23 ↦ (hx_d _ _).trans
      (by rw [e.symm_apply_apply, e.symm_apply_apply, hpres i j h01 h23, hfin_d]),
    fun x y ↦ (hx_d x y).trans_le ((hle (e.symm x) (e.symm y)).trans_eq
      (by rw [hfin_d, e.apply_symm_apply, e.apply_symm_apply])),
    by simp only [hx_d, Equiv.symm_apply_apply]; exact hc1,
    by simp only [hx_d, Equiv.symm_apply_apply]; exact hc2,
    @Metric.Isometry.satisfiesFourPointCondition X (Fin 4) instX instPM h4 e.symm
      (@Isometry.of_dist_eq X (Fin 4) instX instPM e.symm fun _ _ ↦ rfl)⟩
/-- Polymorphic four-element strict `MetricSpace` formulation of **Lemma 5.14** along `e`. -/
theorem exists_metricSpace_fourPointContract {X : Type*} [inst : MetricSpace X] (e : Fin 4 ≃ X)
    (h1 : dist (e 0) (e 3) + dist (e 1) (e 2) ≤ dist (e 0) (e 2) + dist (e 1) (e 3))
    (h2 : dist (e 0) (e 2) + dist (e 1) (e 3) ≤ dist (e 0) (e 1) + dist (e 2) (e 3)) :
    ∃ inst' : MetricSpace X, (∀ i j, s(i, j) ≠ s(0, 1) → s(i, j) ≠ s(2, 3) →
        inst'.dist (e i) (e j) = inst.dist (e i) (e j)) ∧
      (∀ x y, inst'.dist x y ≤ inst.dist x y) ∧ inst'.dist (e 0) (e 3) + inst'.dist (e 1) (e 2) ≤
        inst'.dist (e 0) (e 2) + inst'.dist (e 1) (e 3) ∧
      inst'.dist (e 0) (e 2) + inst'.dist (e 1) (e 3) =
        inst'.dist (e 0) (e 1) + inst'.dist (e 2) (e 3) ∧
      @Metric.SatisfiesFourPointCondition X inst'.toPseudoMetricSpace := by
  let instFin := MetricSpace.induced e e.injective inst
  have hfin_d : ∀ i j, instFin.dist i j = inst.dist (e i) (e j) := fun _ _ ↦ rfl
  obtain ⟨instM, _, hpres, hle, hc1, hc2, h4⟩ := exists_metricSpace_fourPointContract_fin4
    instFin (by simp only [hfin_d]; exact h1) (by simp only [hfin_d]; exact h2)
  let instX := MetricSpace.induced e.symm e.symm.injective instM
  have hx_d : ∀ x y, instX.dist x y = instM.dist (e.symm x) (e.symm y) := fun _ _ ↦ rfl
  refine ⟨instX, fun i j h01 h23 ↦ (hx_d _ _).trans
      (by rw [e.symm_apply_apply, e.symm_apply_apply, hpres i j h01 h23, hfin_d]),
    fun x y ↦ (hx_d x y).trans_le ((hle (e.symm x) (e.symm y)).trans_eq
      (by rw [hfin_d, e.apply_symm_apply, e.apply_symm_apply])),
    by simp only [hx_d, Equiv.symm_apply_apply]; exact hc1,
    by simp only [hx_d, Equiv.symm_apply_apply]; exact hc2,
    @Metric.Isometry.satisfiesFourPointCondition X (Fin 4) instX.toPseudoMetricSpace
      instM.toPseudoMetricSpace h4 e.symm (@Isometry.of_dist_eq X (Fin 4) instX.toPseudoMetricSpace
        instM.toPseudoMetricSpace e.symm fun _ _ ↦ rfl)⟩
end FourPointContraction

/-! ### 3. Relaxed Four-Point Classification of Compatible Lap Pairs (Theorem 5.15) -/

section PairCompatibility
variable {V : Type*}
/-- Two laps sharing a vertex `v` in a finite connected graph form a clap via `pathMap G hG v`. -/
theorem isClap_pair_of_mem_inter [Finite V] {G : SimpleGraph V} (hG : G.Connected) {p q : Sym2 V}
    (hp : p ∈ lapSet G) (hq : q ∈ lapSet G) {v : V} (hvp : v ∈ p) (hvq : v ∈ q) : IsClap G {p, q} :=
  let ⟨_a, ha⟩ := Sym2.mem_iff_exists.mp hvp; let ⟨_b, hb⟩ := Sym2.mem_iff_exists.mp hvq
  isClap_iff.mpr ⟨fun _ hr ↦ hr.elim (· ▸ hp) (· ▸ hq), pathMapTree G hG v, pathMap G hG v,
    realizesLapSet_iff.mpr ⟨dist_pathMap_le G hG v, fun u w huw ↦ by
      subst ha; subst hb
      rcases huw with heq | heq <;> rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [dist_pathMap_self_left G hG u w, dist_pathMap_self_right G hG w u,
        dist_pathMap_self_left G hG u w, dist_pathMap_self_right G hG w u]⟩⟩
private def fin4Vec (x₀ x₁ x₂ x₃ : V) : Fin 4 → V | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃
private lemma fin4Vec_injective {x₀ x₁ x₂ x₃ : V} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) : Function.Injective (fin4Vec x₀ x₁ x₂ x₃) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [fin4Vec]
private lemma isClap_pair_of_distinct_contraction [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {a₁ a₂ b₁ b₂ : V} (ha : s(a₁, a₂) ∈ lapSet G) (hb : s(b₁, b₂) ∈ lapSet G)
    (p : Fin 4 → V) (hp_inj : Function.Injective p)
    (h1 : G.dist (p 0) (p 3) + G.dist (p 1) (p 2) ≤ G.dist (p 0) (p 2) + G.dist (p 1) (p 3))
    (h2 : G.dist (p 0) (p 2) + G.dist (p 1) (p 3) ≤ G.dist (p 0) (p 1) + G.dist (p 2) (p 3))
    {ia₁ ia₂ ib₁ ib₂ : Fin 4} (ha₁ : p ia₁ = a₁) (ha₂ : p ia₂ = a₂)
    (hb₁ : p ib₁ = b₁) (hb₂ : p ib₂ = b₂)
    (hna1 : s(ia₁, ia₂) ≠ s(0, 1)) (hna2 : s(ia₁, ia₂) ≠ s(2, 3))
    (hnb1 : s(ib₁, ib₂) ≠ s(0, 1)) (hnb2 : s(ib₁, ib₂) ≠ s(2, 3)) :
    IsClap G {s(a₁, a₂), s(b₁, b₂)} := by
  let _ : MetricSpace V := hG.metricSpace
  have hG_d : ∀ u w : V, @Dist.dist V hG.metricSpace.toDist u w = (G.dist u w : ℝ) := fun _ _ ↦ rfl
  let inst0 := PseudoMetricSpace.induced p hG.metricSpace.toPseudoMetricSpace
  have hd0 : ∀ i j, inst0.dist i j = (G.dist (p i) (p j) : ℝ) := fun _ _ ↦ rfl
  obtain ⟨inst', _, hpres, hle, _, _, h4⟩ := exists_pseudoMetricSpace_fourPointContract_fin4 inst0
    (by simp only [hd0]; exact_mod_cast h1) (by simp only [hd0]; exact_mod_cast h2)
  obtain ⟨T, instMT, instNeT, instRT, f₄, hf₄⟩ :=
    (@Metric.satisfiesFourPointCondition_iff_exists_isRealTree_isometry
      (Fin 4) inst' inferInstance).mp h4
  let _ : MetricSpace T := instMT; let _ : Nonempty T := instNeT
  let _ : Metric.IsRealTree T := instRT
  let A : Set V := Set.range p; let eA : Fin 4 ≃ A := Equiv.ofInjective p hp_inj
  have hf₀_lip : LipschitzWith 1 (fun x : A ↦ f₄ (eA.symm x)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, hG_d]
      have hd := (hf₄.dist_eq (eA.symm x) (eA.symm y)).trans_le (hle (eA.symm x) (eA.symm y))
      have hx : p (eA.symm x) = x.1 := congrArg Subtype.val (eA.apply_symm_apply x)
      have hy : p (eA.symm y) = y.1 := congrArg Subtype.val (eA.apply_symm_apply y)
      rw [hd0, hx, hy] at hd; exact hd
  obtain ⟨ι, hι_lip, hι_ext⟩ := Metric.IsRealTree.exists_lipschitzWith_one_extension A hf₀_lip
  have hι : ∀ i, ι (p i) = f₄ i := fun i ↦
    (hι_ext (eA i)).trans (congrArg f₄ (eA.symm_apply_apply i))
  have hda : dist (ι a₁) (ι a₂) = (G.dist a₁ a₂ : ℝ) := by
    rw [← ha₁, ← ha₂, hι, hι, hf₄.dist_eq, hpres ia₁ ia₂ hna1 hna2, hd0]
  have hdb : dist (ι b₁) (ι b₂) = (G.dist b₁ b₂ : ℝ) := by
    rw [← hb₁, ← hb₂, hι, hι, hf₄.dist_eq, hpres ib₁ ib₂ hnb1 hnb2, hd0]
  refine isClap_of_isRealTree (ι := ι) (fun q hq ↦ hq.elim (fun h ↦ h ▸ ha) (fun h ↦ h ▸ hb))
    (realizesLapSet_iff.mpr ⟨fun u w ↦ ?_, fun u w huw ↦ ?_⟩)
  · simpa only [NNReal.coe_one, one_mul, hG_d] using hι_lip.dist_le_mul u w
  · rcases huw with heq | heq <;> rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hda, by rw [dist_comm, @SimpleGraph.dist_comm _ G]; exact hda,
      hdb, by rw [dist_comm, @SimpleGraph.dist_comm _ G]; exact hdb]
/-- **Theorem 5.15**: two laps `{a₁, a₂}, {b₁, b₂} ∈ lapSet G` form
a clap iff `G.dist a₁ a₂ + G.dist b₁ b₂ ≤ max (G.dist a₁ b₁ + G.dist a₂ b₂) (G.dist a₁ b₂ + ...)`.
-/
theorem isClap_pair_iff [Finite V] {G : SimpleGraph V} (hG : G.Connected) {a₁ a₂ b₁ b₂ : V}
    (ha : s(a₁, a₂) ∈ lapSet G) (hb : s(b₁, b₂) ∈ lapSet G) :
    IsClap G {s(a₁, a₂), s(b₁, b₂)} ↔ G.dist a₁ a₂ + G.dist b₁ b₂ ≤
      max (G.dist a₁ b₁ + G.dist a₂ b₂) (G.dist a₁ b₂ + G.dist a₂ b₁) := by
  refine ⟨fun hC ↦ hC.dist_add_dist_le_max (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)), fun hineq ↦ ?_⟩
  wlog hBC : G.dist a₁ b₁ + G.dist a₂ b₂ ≤ G.dist a₁ b₂ + G.dist a₂ b₁ generalizing b₁ b₂
  · rw [Sym2.eq_swap (a := b₁) (b := b₂)]; exact this (Sym2.eq_swap ▸ hb)
      (by rwa [@SimpleGraph.dist_comm _ G b₂ b₁, max_comm]) (le_of_not_ge hBC)
  have hAC : G.dist a₁ a₂ + G.dist b₁ b₂ ≤ G.dist a₁ b₂ + G.dist a₂ b₁ := by
    rwa [max_eq_right hBC] at hineq
  have ha_ne := (isLap_mk_iff.mp (mem_lapSet_iff.mp ha)).1
  have hb_ne := (isLap_mk_iff.mp (mem_lapSet_iff.mp hb)).1
  by_cases ha1b1 : a₁ = b₁
  · exact isClap_pair_of_mem_inter hG ha hb (Sym2.mem_mk_left _ _) (ha1b1 ▸ Sym2.mem_mk_left _ _)
  by_cases ha1b2 : a₁ = b₂
  · exact isClap_pair_of_mem_inter hG ha hb (Sym2.mem_mk_left _ _) (ha1b2 ▸ Sym2.mem_mk_right _ _)
  by_cases ha2b1 : a₂ = b₁
  · exact isClap_pair_of_mem_inter hG ha hb (Sym2.mem_mk_right _ _) (ha2b1 ▸ Sym2.mem_mk_left _ _)
  by_cases ha2b2 : a₂ = b₂
  · exact isClap_pair_of_mem_inter hG ha hb (Sym2.mem_mk_right _ _) (ha2b2 ▸ Sym2.mem_mk_right _ _)
  rcases le_total (G.dist a₁ a₂ + G.dist b₁ b₂) (G.dist a₁ b₁ + G.dist a₂ b₂) with hAB | hBA
  · exact isClap_pair_of_distinct_contraction hG ha hb (fin4Vec a₁ b₂ b₁ a₂)
      (fin4Vec_injective ha1b2 ha1b1 ha_ne hb_ne.symm (Ne.symm ha2b2) (Ne.symm ha2b1))
      (by dsimp [fin4Vec]; rw [@SimpleGraph.dist_comm _ G b₂ b₁, @SimpleGraph.dist_comm _ G b₂ a₂]
          exact hAB)
      (by dsimp [fin4Vec]; rw [@SimpleGraph.dist_comm _ G b₂ a₂, @SimpleGraph.dist_comm _ G b₁ a₂]
          exact hBC) (ia₁ := 0) (ia₂ := 3) (ib₁ := 2) (ib₂ := 1) rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide)
  · exact isClap_pair_of_distinct_contraction hG ha hb (fin4Vec a₁ b₂ a₂ b₁)
      (fin4Vec_injective ha1b2 ha_ne ha1b1 (Ne.symm ha2b2) hb_ne.symm ha2b1)
      (by dsimp [fin4Vec]; rw [@SimpleGraph.dist_comm _ G b₂ a₂, @SimpleGraph.dist_comm _ G b₂ b₁]
          exact hBA) (by dsimp [fin4Vec]; rw [@SimpleGraph.dist_comm _ G b₂ b₁]; exact hAC)
      (ia₁ := 0) (ia₂ := 2) (ib₁ := 3) (ib₂ := 1) rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide)
end PairCompatibility

/-! ### 4. T-Shaped and V-Shaped Lap Pairs and Examples (Def. 5.16, Cor. 5.17, Ex. 5.18) -/

section VTShaped
variable {V : Type*}
/-- **Definition 5.16(1)**: distinct pairs `p, q : Sym2 V` are *T-shaped* in `G` if an endpoint of
one is not an endpoint of the other yet lies on a geodesic between the endpoints of the other. -/
def IsTShaped (G : SimpleGraph V) (p q : Sym2 V) : Prop :=
  p ≠ q ∧ ((∃ v ∈ p, v ∉ q ∧ LiesOnPair G q v) ∨ (∃ v ∈ q, v ∉ p ∧ LiesOnPair G p v))
theorem isTShaped_def (G : SimpleGraph V) (p q : Sym2 V) : IsTShaped G p q =
    (p ≠ q ∧ ((∃ v ∈ p, v ∉ q ∧ LiesOnPair G q v) ∨ (∃ v ∈ q, v ∉ p ∧ LiesOnPair G p v))) := by rfl
@[simp, grind =] theorem isTShaped_iff {G : SimpleGraph V} {p q : Sym2 V} : IsTShaped G p q ↔
    p ≠ q ∧ ((∃ v ∈ p, v ∉ q ∧ LiesOnPair G q v) ∨ (∃ v ∈ q, v ∉ p ∧ LiesOnPair G p v)) := by rfl
/-- Symmetry of `IsTShaped G p q` in `p` and `q`. -/
theorem IsTShaped.symm {G : SimpleGraph V} {p q : Sym2 V} (h : IsTShaped G p q) :
    IsTShaped G q p := ⟨h.1.symm, h.2.symm⟩
/-- **Definition 5.16(2)**: distinct pairs `p, q : Sym2 V` are *V-shaped* if they share a vertex. -/
def IsVShaped (p q : Sym2 V) : Prop := p ≠ q ∧ ∃ v : V, v ∈ p ∧ v ∈ q
theorem isVShaped_def (p q : Sym2 V) : IsVShaped p q = (p ≠ q ∧ ∃ v : V, v ∈ p ∧ v ∈ q) := by rfl
@[simp, grind =] theorem isVShaped_iff {p q : Sym2 V} :
    IsVShaped p q ↔ p ≠ q ∧ ∃ v : V, v ∈ p ∧ v ∈ q := by rfl
/-- Symmetry of `IsVShaped p q` in `p` and `q`. -/
theorem IsVShaped.symm {p q : Sym2 V} (h : IsVShaped p q) : IsVShaped q p :=
  ⟨h.1.symm, let ⟨v, hp, hq⟩ := h.2; ⟨v, hq, hp⟩⟩
private lemma walk_between_of_isGraphGeodesic {G : SimpleGraph V} {k : ℕ} {γ : Fin (k + 1) → V}
    (hγ : IsGraphGeodesic G γ) (l₁ l₂ : Fin (k + 1)) (hl : l₁ ≤ l₂) :
    G.Reachable (γ l₁) (γ l₂) := by
  have hadj := (isGraphGeodesic_iff.mp hγ).1
  suffices ∀ d (a b : Fin (k + 1)), a.1 + d = b.1 → G.Reachable (γ a) (γ b) from
    this (l₂.1 - l₁.1) l₁ l₂ (Nat.add_sub_of_le hl)
  intro d; induction d with
  | zero => intro a b _; cases Fin.ext (by omega : a.1 = b.1); exact SimpleGraph.Reachable.refl _
  | succ d ih =>
    intro a b _; have := b.2
    exact (hadj ⟨a.1, by omega⟩).reachable.trans (ih ⟨a.1 + 1, by omega⟩ b (by simp only; omega))
private lemma false_of_geodesic_lap_step {G : SimpleGraph V} {k : ℕ} {γ : Fin (k + 1) → V}
    (hγ : IsGraphGeodesic G γ) {idx : Fin (k + 1)} {a₂ : V} (hik : idx.1 < k)
    (hp : IsLap G s(γ idx, a₂)) (hr_a : G.Reachable (γ idx) a₂)
    (hleft : G.dist (γ idx) a₂ + k ≤ idx.1 + G.dist a₂ (γ (Fin.last k))) : False := by
  let jPos : Fin (k + 1) := ⟨idx.1 + 1, by omega⟩
  have hadj : G.Adj (γ idx) (γ jPos) := (isGraphGeodesic_iff.mp hγ).1 ⟨idx.1, hik⟩
  have hd_jk : G.dist (γ jPos) (γ (Fin.last k)) = k - idx.1 - 1 := by
    have h := dist_eq_sub_of_isGraphGeodesic hγ jPos.le_last
    simp only [Fin.val_last, jPos] at h; omega
  have htri := SimpleGraph.Reachable.dist_triangle_left (hr_a.symm.trans hadj.reachable)
    (γ (Fin.last k))
  rw [@SimpleGraph.dist_comm _ G a₂ (γ jPos), hd_jk] at htri
  have := (isLap_mk_iff.mp hp).2.1 (γ jPos) hadj; omega
private lemma false_of_tShaped_one_sided {G : SimpleGraph V} {p q : Sym2 V}
    (hv : ∃ v ∈ p, v ∉ q ∧ LiesOnPair G q v) (hclap : IsClap G {p, q}) : False := by
  obtain ⟨a₁, ha₁p, ha₁_not_q, h_lies⟩ := hv
  obtain ⟨b₁, b₂, rfl, k, γ, hγ, h0, hk, h_on⟩ := liesOnPair_iff.mp h_lies
  obtain ⟨idx, hidx⟩ := liesOnGeodesic_iff.mp h_on; obtain ⟨a₂, rfl⟩ := Sym2.mem_iff_exists.mp ha₁p
  subst h0; subst hk; subst hidx; rcases isClap_iff.mp hclap with ⟨hsub, T, ι, hreal⟩
  have hp : IsLap G s(γ idx, a₂) := mem_lapSet_iff.mp (hsub (Set.mem_insert _ _))
  have hi0 : 0 < idx.1 := Nat.pos_of_ne_zero fun h ↦
    ha₁_not_q ((congrArg γ (Fin.ext h : idx = 0)) ▸ Sym2.mem_mk_left _ _)
  have hik : idx.1 < k := lt_of_le_of_ne (Fin.is_le idx) fun h ↦
    ha₁_not_q ((congrArg γ (Fin.ext (by simp only [Fin.val_last]; exact h) : idx = Fin.last k)) ▸
      Sym2.mem_mk_right _ _)
  by_cases hr_a : G.Reachable (γ idx) a₂
  · have hd_0i : G.dist (γ idx) (γ 0) = idx.1 := by
      rw [@SimpleGraph.dist_comm _ G, dist_eq_sub_of_isGraphGeodesic hγ (Fin.zero_le idx)]
      simp only [Fin.val_zero, Nat.sub_zero]
    have h4 := hclap.dist_add_dist_le_max (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [(isGraphGeodesic_iff.mp hγ).2, hd_0i, dist_eq_sub_of_isGraphGeodesic hγ idx.le_last,
      Fin.val_last] at h4; rcases le_max_iff.mp h4 with hleft | hright
    · exact false_of_geodesic_lap_step hγ hik hp hr_a hleft
    · exact false_of_geodesic_lap_step hγ.rev (idx := idx.rev)
        (by simp only [Fin.val_rev]; omega) (by simpa only [Fin.rev_rev] using hp)
        (by simpa only [Fin.rev_rev] using hr_a)
        (by simp only [Fin.rev_rev, Fin.val_rev, Fin.rev_last]; omega)
  · rcases realizesLapSet_iff.mp hreal with ⟨hlip, hend⟩
    have h0 : ∀ w : V, ¬ G.Reachable a₂ w → dist (ι a₂) (ι w) = 0 := fun w hnr ↦ le_antisymm
      ((hlip a₂ w).trans_eq (by rw [SimpleGraph.dist_eq_zero_of_not_reachable hnr]; simp))
      dist_nonneg
    have hd0 := h0 (γ 0) fun h ↦ hr_a ((walk_between_of_isGraphGeodesic hγ 0 idx
      (Fin.zero_le _)).symm.trans h.symm)
    have hdk := h0 (γ (Fin.last k)) fun h ↦ hr_a ((walk_between_of_isGraphGeodesic hγ idx
      (Fin.last k) idx.le_last).trans h.symm)
    have heq0k : dist (ι (γ 0)) (ι (γ (Fin.last k))) = 0 := by
      linarith [dist_triangle (ι (γ 0)) (ι a₂) (ι (γ (Fin.last k))),
        dist_comm (ι (γ 0)) (ι a₂), (dist_nonneg : 0 ≤ dist (ι (γ 0)) (ι (γ (Fin.last k))))]
    have hreal_q := hend (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [heq0k, (isGraphGeodesic_iff.mp hγ).2] at hreal_q
    have := Nat.cast_eq_zero.mp hreal_q.symm; omega
/-- **Corollary 5.17(1)**: any two T-shaped laps are incompatible.
-/
theorem not_isClap_of_isTShaped {G : SimpleGraph V} {p q : Sym2 V} (h : IsTShaped G p q) :
    ¬ IsClap G {p, q} := fun hclap ↦
  h.2.elim (fun hv ↦ false_of_tShaped_one_sided hv hclap)
    (fun hv ↦ false_of_tShaped_one_sided hv (Set.pair_comm p q ▸ hclap))
/-- **Corollary 5.17(2)**: V-shaped laps in `G` form a clap. -/
theorem isClap_of_isVShaped [Finite V] {G : SimpleGraph V} (hG : G.Connected) {p q : Sym2 V}
    (hp : p ∈ lapSet G) (hq : q ∈ lapSet G) (hV : IsVShaped p q) : IsClap G {p, q} :=
  let ⟨_, _v, hvp, hvq⟩ := hV; isClap_pair_of_mem_inter hG hp hq hvp hvq
end VTShaped

section ConcreteVTExamples
/-- **Example 5.18(1)** V-shaped pairs on `prismGraph`. -/
theorem prismGraph_vShaped_and_isClap :
    (IsVShaped (s((0 : Fin 6), 4)) s(0, 5) ∧ IsClap prismGraph {s(0, 4), s(0, 5)}) ∧
    (IsVShaped (s((1 : Fin 6), 3)) s(1, 5) ∧ IsClap prismGraph {s(1, 3), s(1, 5)}) ∧
    (IsVShaped (s((2 : Fin 6), 3)) s(2, 4) ∧ IsClap prismGraph {s(2, 3), s(2, 4)}) := by
  have hl : ∀ a b : Fin 6, s(a, b) ∈ ({s(0, 4), s(1, 3), s(0, 5), s(1, 5), s(2, 3), s(2, 4)} :
      Finset _) → s(a, b) ∈ lapSet prismGraph :=
    fun a b h ↦ mem_lapSet_iff.mpr ((isLap_prismGraph_iff a b).mpr h)
  refine ⟨⟨?_, isClap_of_isVShaped prismGraph_connected (hl 0 4 (by decide)) (hl 0 5 (by decide))
      ?_⟩, ⟨?_, isClap_of_isVShaped prismGraph_connected (hl 1 3 (by decide)) (hl 1 5 (by decide))
      ?_⟩, ⟨?_, isClap_of_isVShaped prismGraph_connected (hl 2 3 (by decide)) (hl 2 4 (by decide))
      ?_⟩⟩
  exacts [⟨by decide, 0, by decide, by decide⟩, ⟨by decide, 0, by decide, by decide⟩,
    ⟨by decide, 1, by decide, by decide⟩, ⟨by decide, 1, by decide, by decide⟩,
    ⟨by decide, 2, by decide, by decide⟩, ⟨by decide, 2, by decide, by decide⟩]
/-- **Example 5.18(1)** T-shaped pair `{s(0, 4), s(1, 3)}` on `prismGraph`.
-/
theorem prismGraph_isTShaped_04_13 :
    IsTShaped prismGraph s(0, 4) s(1, 3) ∧ ¬ IsClap prismGraph {s(0, 4), s(1, 3)} := by
  have hd : ∀ u v : Fin 6, prismGraph.dist u v =
      if u = v then 0 else if prismAdjBool u v then 1 else 2 := fun u v ↦ by
    rw [prismGraph_dist_eq]; simp only [prismGraph_adj_iff]
  have hT : IsTShaped prismGraph s(0, 4) s(1, 3) := ⟨by decide, Or.inr ⟨1, by decide, by decide,
    (liesOnPair_mk_iff_dist_add_eq prismGraph_connected 0 4 1).mpr (by
      rw [hd, hd, hd]; simp only [prismAdjBool_def]; decide)⟩⟩
  exact ⟨hT, not_isClap_of_isTShaped hT⟩
/-- **Example 5.18(2)** V-shaped pairs on `houseWithGardenGraph`. -/
theorem houseWithGardenGraph_vShaped_and_isClap :
    (IsVShaped (s((0 : Fin 6), 3)) s(0, 4) ∧ IsClap houseWithGardenGraph {s(0, 3), s(0, 4)}) ∧
    (IsVShaped (s((2 : Fin 6), 5)) s(3, 5) ∧ IsClap houseWithGardenGraph {s(2, 5), s(3, 5)}) := by
  have hl : ∀ a b : Fin 6, s(a, b) ∈ ({s(0, 3), s(0, 4), s(2, 5), s(3, 5)} : Finset _) →
      s(a, b) ∈ lapSet houseWithGardenGraph :=
    fun a b h ↦ mem_lapSet_iff.mpr ((isLap_houseWithGardenGraph_iff a b).mpr h)
  refine ⟨⟨?_, isClap_of_isVShaped houseWithGardenGraph_connected (hl 0 3 (by decide))
      (hl 0 4 (by decide)) ?_⟩, ⟨?_, isClap_of_isVShaped houseWithGardenGraph_connected
      (hl 2 5 (by decide)) (hl 3 5 (by decide)) ?_⟩⟩
  exacts [⟨by decide, 0, by decide, by decide⟩, ⟨by decide, 0, by decide, by decide⟩,
    ⟨by decide, 5, by decide, by decide⟩, ⟨by decide, 5, by decide, by decide⟩]
/-- **Example 5.18(2)** T-shaped pair `{s(0, 3), s(2, 5)}` on
`houseWithGardenGraph`. -/
theorem houseWithGardenGraph_isTShaped_03_25 : IsTShaped houseWithGardenGraph s(0, 3) s(2, 5) ∧
    ¬ IsClap houseWithGardenGraph {s(0, 3), s(2, 5)} := by
  have hd := houseWithGardenGraph_dist_eq
  have hT : IsTShaped houseWithGardenGraph s(0, 3) s(2, 5) := ⟨by decide, Or.inr ⟨2, by decide,
    by decide, (liesOnPair_mk_iff_dist_add_eq houseWithGardenGraph_connected 0 3 2).mpr (by
      rw [hd, hd, hd]; simp only [houseWithGardenGraph_adj_iff, houseWithGardenAdjBool_def]
      decide)⟩⟩
  exact ⟨hT, not_isClap_of_isTShaped hT⟩
end ConcreteVTExamples
end Papers.arxiv_2609_19372
