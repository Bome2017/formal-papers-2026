module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqiang Yang, Nada Wu, "Axioms of
   Continuous Separation", arXiv:2608.13086, https://arxiv.org/abs/2608.13086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13086.Defs
public import Mathlib.Topology.MetricSpace.Basic

import Papers.arxiv_2608_13086.Basic
import Papers.arxiv_2608_13086.CT4Spaces
import Papers.arxiv_2608_13086.CT3NotCT4
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.UnitInterval

/-!
# Metric $CT_3$-Spaces: Real Intervals, Unique Non-Isolated Point Spaces, and Hedgehogs

Formalizes Section 4b (`§4b`, L734–846) of Yang and Wu, *"Axioms of Continuous Separation"*
(`arXiv:2608.13086`), under standard Lean axioms:

- Example `real-numbers`: `[0, ∞)` and every nonempty interval in $\mathbb{R}$ are $CT_3$
  (`ct3Space_nonnegReal`, `ct3Space_of_real_interval`), and a nonempty interval in $\mathbb{R}$
  is $CT_4$ iff compact (`ct4Space_real_interval_iff`).
- Theorem `metric+one-noniso-be-CT3`: every metric space with a unique non-isolated point is $CT_3$
  (`ct3Space_of_metric_unique_nonIsolated`), and $CT_4$ iff compact
  (`ct4Space_iff_compactSpace_of_metric_unique_nonIsolated`).

Example `hedgehog` is formalized in `HedgehogCT3.lean`.
-/

public section

namespace Papers.arxiv_2608_13086

open Filter Function Set TopologicalSpace Topology

/-! ### Real Intervals (`real-numbers`) -/

section RealIntervals

open NonemptyCloseds.VietorisSubspace in
private lemma continuous_vietoris_of_upper_lower {Z X : Type*} [TopologicalSpace Z]
    [TopologicalSpace X] {f : Z → VietorisCloseds X}
    (hup : ∀ U : Set X, IsOpen U → IsOpen (f ⁻¹' upperOpen U))
    (hlo : ∀ V : Set X, IsOpen V → IsOpen (f ⁻¹' lowerOpen V)) : Continuous f := by
  rw [isTopologicalBasis_splitOpen.continuous_iff]
  rintro _ ⟨k, U₀, U, hU₀, hU, rfl⟩
  rw [splitOpen_def, Set.preimage_inter, Set.preimage_iInter]
  exact (hup U₀ hU₀).inter (isOpen_iInter_of_finite fun i ↦ hlo (U i) (hU i))

private noncomputable def nnIci (t : Set.Ici (0 : ℝ)) : VietorisCloseds (Set.Ici (0 : ℝ)) :=
  VietorisCloseds.ofNonemptyCloseds ⟨⟨Set.Ici t, isClosed_Ici⟩, ⟨t, Set.mem_Ici.mpr le_rfl⟩⟩

private noncomputable def nnIic (t : Set.Ici (0 : ℝ)) : VietorisCloseds (Set.Ici (0 : ℝ)) :=
  VietorisCloseds.ofNonemptyCloseds ⟨⟨Set.Iic t, isClosed_Iic⟩, ⟨⟨0, le_rfl⟩, t.2⟩⟩

private noncomputable def nnIcc
    (p : {p : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ) // p.1 ≤ p.2}) :
    VietorisCloseds (Set.Ici (0 : ℝ)) :=
  VietorisCloseds.ofNonemptyCloseds
    ⟨⟨Set.Icc p.1.1 p.1.2, isClosed_Icc⟩, ⟨p.1.1, Set.left_mem_Icc.mpr p.2⟩⟩

open NonemptyCloseds.VietorisSubspace in
private lemma continuous_nnIci : Continuous nnIci := by
  refine continuous_vietoris_of_upper_lower (fun U hU ↦ ?_) (fun V hV ↦ ?_)
  · rw [isOpen_iff_forall_mem_open]; intro t₀ ht₀
    simp only [Set.mem_preimage, mem_upperOpen_iff, nnIci,
      VietorisCloseds.coe_ofNonemptyCloseds] at ht₀
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hU t₀ (ht₀ (Set.mem_Ici.mpr le_rfl))
    refine ⟨Metric.ball t₀ δ, fun t ht y hy ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
    by_cases hty : t₀ ≤ y
    · exact ht₀ hty
    · refine hb ?_; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at ht
      have h1 : (y : ℝ) < (t₀ : ℝ) := not_le.mp hty
      have h2 : (t : ℝ) ≤ (y : ℝ) := hy
      constructor <;> linarith
  · rw [isOpen_iff_forall_mem_open]; intro t₀ ht₀
    simp only [Set.mem_preimage, mem_lowerOpen_iff, nnIci,
      VietorisCloseds.coe_ofNonemptyCloseds] at ht₀
    obtain ⟨y, hyIci, hyV⟩ := ht₀
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hV y hyV
    let y' : Set.Ici (0 : ℝ) :=
      ⟨(y : ℝ) + δ / 2, Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp y.2])⟩
    have hy'V : y' ∈ V := hb <| by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |((y : ℝ) + δ / 2) - (y : ℝ)| < δ
      rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith
    exact ⟨Set.Iio y', fun t ht ↦ ⟨y', le_of_lt ht, hy'V⟩, isOpen_Iio,
      lt_of_le_of_lt hyIci (by change (y : ℝ) < (y : ℝ) + δ / 2; linarith)⟩

open NonemptyCloseds.VietorisSubspace in
private lemma continuous_nnIcc : Continuous nnIcc := by
  refine continuous_vietoris_of_upper_lower (fun U hU ↦ ?_) (fun V hV ↦ ?_)
  · rw [isOpen_iff_forall_mem_open]; rintro ⟨⟨a₀, b₀⟩, hab₀⟩ hp₀
    simp only [Set.mem_preimage, mem_upperOpen_iff, nnIcc,
      VietorisCloseds.coe_ofNonemptyCloseds] at hp₀
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hU a₀ (hp₀ (Set.left_mem_Icc.mpr hab₀))
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.mp hU b₀ (hp₀ (Set.right_mem_Icc.mpr hab₀))
    refine ⟨{p | dist p.1.1 a₀ < δ₁ ∧ dist p.1.2 b₀ < δ₂},
      fun ⟨⟨a, b⟩, _⟩ ⟨ha, hb⟩ y ⟨hya, hyb⟩ ↦ ?_,
      (Metric.isOpen_ball.preimage (continuous_fst.comp continuous_subtype_val)).inter
        (Metric.isOpen_ball.preimage (continuous_snd.comp continuous_subtype_val)),
      ⟨Metric.mem_ball_self hδ₁, Metric.mem_ball_self hδ₂⟩⟩
    by_cases hya₀ : y < a₀
    · refine hb₁ ?_; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at ha
      have h1 : (a : ℝ) ≤ (y : ℝ) := hya; have h2 : (y : ℝ) < (a₀ : ℝ) := hya₀
      constructor <;> linarith
    · by_cases hb₀y : b₀ < y
      · refine hb₂ ?_; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hb
        have h1 : (y : ℝ) ≤ (b : ℝ) := hyb; have h2 : (b₀ : ℝ) < (y : ℝ) := hb₀y
        constructor <;> linarith
      · exact hp₀ ⟨not_lt.mp hya₀, not_lt.mp hb₀y⟩
  · rw [isOpen_iff_forall_mem_open]; rintro ⟨⟨a₀, b₀⟩, hab₀⟩ hp₀
    simp only [Set.mem_preimage, mem_lowerOpen_iff, nnIcc,
      VietorisCloseds.coe_ofNonemptyCloseds] at hp₀
    obtain ⟨y, ⟨hya₀, hyb₀⟩, hyV⟩ := hp₀
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hV y hyV
    by_cases heq : a₀ = b₀
    · have ha₀_eq : y = a₀ := le_antisymm (heq ▸ hyb₀) hya₀
      refine ⟨{p | dist p.1.1 a₀ < δ},
        fun ⟨⟨a, b⟩, hab⟩ ha ↦ ⟨a, Set.left_mem_Icc.mpr hab, hb (ha₀_eq ▸ ha)⟩,
        Metric.isOpen_ball.preimage (continuous_fst.comp continuous_subtype_val),
        Metric.mem_ball_self hδ⟩
    · have hlt : (a₀ : ℝ) < (b₀ : ℝ) := lt_of_le_of_ne hab₀ (Subtype.coe_ne_coe.mpr heq)
      let η : ℝ := min (δ / 2) (((b₀ : ℝ) - (a₀ : ℝ)) / 2)
      have hη : 0 < η := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hlt))
      have hη1 : η ≤ δ / 2 := min_le_left _ _
      have hη2 : η ≤ ((b₀ : ℝ) - (a₀ : ℝ)) / 2 := min_le_right _ _
      have hex : ∃ y' ∈ V, a₀ < y' ∧ y' < b₀ := by
        by_cases hya : y = a₀
        · refine ⟨⟨(a₀ : ℝ) + η, Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp a₀.2])⟩, hb ?_,
            by change (a₀ : ℝ) < (a₀ : ℝ) + η; linarith,
            by change (a₀ : ℝ) + η < (b₀ : ℝ); linarith⟩
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hya]
          change |((a₀ : ℝ) + η) - (a₀ : ℝ)| < δ
          rw [add_sub_cancel_left, abs_of_pos hη]; linarith
        · by_cases hyb : y = b₀
          · refine ⟨⟨(b₀ : ℝ) - η, Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp a₀.2])⟩, hb ?_,
              by change (a₀ : ℝ) < (b₀ : ℝ) - η; linarith,
              by change (b₀ : ℝ) - η < (b₀ : ℝ); linarith⟩
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hyb]
            change |((b₀ : ℝ) - η) - (b₀ : ℝ)| < δ
            rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη]; linarith
          · exact ⟨y, hyV, lt_of_le_of_ne hya₀ (Ne.symm hya), lt_of_le_of_ne hyb₀ hyb⟩
      obtain ⟨y', hy'V, hya', hy'b⟩ := hex
      exact ⟨{p | p.1.1 < y' ∧ y' < p.1.2},
        fun ⟨⟨a, b⟩, _⟩ ⟨ha, hb'⟩ ↦ ⟨y', ⟨ha.le, hb'.le⟩, hy'V⟩,
        (isOpen_Iio.preimage (continuous_fst.comp continuous_subtype_val)).inter
          (isOpen_Ioi.preimage (continuous_snd.comp continuous_subtype_val)), ⟨hya', hy'b⟩⟩

private lemma continuous_nnIic : Continuous nnIic := by
  have heq : nnIic = fun t ↦ nnIcc ⟨(⟨0, le_rfl⟩, t), t.2⟩ := by
    ext t y; simp only [nnIic, nnIcc]; exact ⟨fun hy ↦ ⟨y.2, hy⟩, fun hy ↦ hy.2⟩
  rw [heq]
  exact continuous_nnIcc.comp
    (Continuous.subtype_mk (continuous_const.prodMk continuous_id) _)

/-- Example `real-numbers` (half-line case): $[0, +\infty)$ is a $CT_3$-space. -/
theorem ct3Space_nonnegReal : CT3Space (Set.Ici (0 : ℝ)) := by
  classical
  rw [ct3Space_iff_pointClosed]; simp only [isCT3MapPoint_iff]
  let R0 := Set.Ici (0 : ℝ)
  let d (p : pointClosed R0) : ℝ := (1 / 2 : ℝ) * Metric.infDist p.1.1 (p.1.2 : Set R0)
  have hd_cont : Continuous d :=
    continuous_const.mul (continuous_infDist_vietoris.comp continuous_subtype_val)
  have hd_pos : ∀ p : pointClosed R0, 0 < d p := fun p ↦ mul_pos (by norm_num)
    (lt_of_le_of_ne Metric.infDist_nonneg fun heq ↦ (mem_pointClosed_iff.mp p.2)
      ((p.1.2.isClosed.mem_iff_infDist_zero p.1.2.nonempty).mpr heq.symm))
  let L : Set (pointClosed R0) := {p | ∀ b ∈ (p.1.2 : Set R0), p.1.1 < b}
  let RM : Set (pointClosed R0) := {p | ∃ b ∈ (p.1.2 : Set R0), b < p.1.1}
  have hdisj : ∀ p, ¬ (p ∈ L ∧ p ∈ RM) := fun p ⟨hpL, ⟨b, hb, hbp⟩⟩ ↦
    absurd (lt_trans (hpL b hb) hbp) (lt_irrefl _)
  have hcov : ∀ p : pointClosed R0, p ∈ L ∨ p ∈ RM := fun p ↦ by
    by_cases hpL : p ∈ L
    · exact Or.inl hpL
    · right; simp only [L, RM, Set.mem_ofPred_eq, not_forall, not_lt] at hpL ⊢
      obtain ⟨b, hb, hble⟩ := hpL
      exact ⟨b, hb, lt_of_le_of_ne hble fun h ↦ (mem_pointClosed_iff.mp p.2) (h ▸ hb)⟩
  let t₁ (p : pointClosed R0) : R0 :=
    ⟨max 0 ((p.1.1 : ℝ) - d p), Set.mem_Ici.mpr (le_max_left _ _)⟩
  let t₂ (p : pointClosed R0) : R0 :=
    ⟨(p.1.1 : ℝ) + d p, Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp p.1.1.2, hd_pos p])⟩
  have ht₁_le_t₂ : ∀ p : pointClosed R0, t₁ p ≤ t₂ p := fun p ↦ Subtype.coe_le_coe.mp <|
    max_le (by linarith [Set.mem_Ici.mp p.1.1.2, hd_pos p]) (by linarith [hd_pos p])
  let φL (p : pointClosed R0) := (nnIci (t₂ p), nnIic (t₂ p))
  let φRM (p : pointClosed R0) :=
    (nnIic (t₁ p) ⊔ nnIci (t₂ p), nnIcc ⟨(t₁ p, t₂ p), ht₁_le_t₂ p⟩)
  let φ (p : pointClosed R0) := if p ∈ L then φL p else φRM p
  have hx_cont : Continuous (fun q : pointClosed R0 ↦ (q.1.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have ht₁_cont : Continuous t₁ :=
    Continuous.subtype_mk (continuous_const.max (hx_cont.sub hd_cont)) _
  have ht₂_cont : Continuous t₂ := Continuous.subtype_mk (hx_cont.add hd_cont) _
  have hφL_cont : Continuous φL :=
    (continuous_nnIci.comp ht₂_cont).prodMk (continuous_nnIic.comp ht₂_cont)
  have hφRM_cont : Continuous φRM :=
    (continuous_vietorisUnion.comp ((continuous_nnIic.comp ht₁_cont).prodMk
      (continuous_nnIci.comp ht₂_cont))).prodMk
    (continuous_nnIcc.comp (Continuous.subtype_mk (ht₁_cont.prodMk ht₂_cont) _))
  refine ⟨φ, continuous_iff_continuousAt.mpr fun p ↦ ?_, fun p ↦ ?_⟩
  · open NonemptyCloseds.VietorisSubspace in
    rcases hcov p with hpL | ⟨b₀, hb₀, hb₀_lt⟩
    · let a : ℝ := (p.1.1 : ℝ) + d p
      have hpW : p ∈ Subtype.val ⁻¹' ({y : R0 | (y : ℝ) < a} ×ˢ upperOpen {y : R0 | a < (y : ℝ)}) :=
        ⟨by change (p.1.1 : ℝ) < (p.1.1 : ℝ) + d p; linarith [hd_pos p], fun b hb ↦ by
          have hinf : 2 * d p ≤ dist p.1.1 b := by
            simpa [d] using Metric.infDist_le_dist_of_mem (x := p.1.1) hb
          have hpb : (p.1.1 : ℝ) < (b : ℝ) := hpL b hb
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hpb)] at hinf
          change a < (b : ℝ); dsimp only [a]; linarith [hd_pos p]⟩
      refine hφL_cont.continuousAt.congr ?_
      filter_upwards [(IsOpen.preimage continuous_subtype_val
        ((isOpen_Iio.preimage continuous_subtype_val).prod
          (isOpen_upperOpen (isOpen_Ioi.preimage continuous_subtype_val)))).mem_nhds hpW]
        with q ⟨hqx, hqu⟩
      have hqL : q ∈ L := fun b hb ↦ Subtype.coe_lt_coe.mp (lt_trans hqx (hqu hb))
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hqL h).symm
    · let a : ℝ := ((b₀ : ℝ) + (p.1.1 : ℝ)) / 2
      have hb₀' : (b₀ : ℝ) < (p.1.1 : ℝ) := hb₀_lt
      have hpW : p ∈ Subtype.val ⁻¹' ({y : R0 | a < (y : ℝ)} ×ˢ lowerOpen {y : R0 | (y : ℝ) < a}) :=
        ⟨by change a < (p.1.1 : ℝ); dsimp only [a]; linarith,
          ⟨b₀, hb₀, by change (b₀ : ℝ) < a; dsimp only [a]; linarith⟩⟩
      refine hφRM_cont.continuousAt.congr ?_
      filter_upwards [(IsOpen.preimage continuous_subtype_val
        ((isOpen_Ioi.preimage continuous_subtype_val).prod
          (isOpen_lowerOpen (isOpen_Iio.preimage continuous_subtype_val)))).mem_nhds hpW]
        with q ⟨hqx, ⟨b, hb, hba⟩⟩
      have hqRM : q ∈ RM := ⟨b, hb, Subtype.coe_lt_coe.mp (lt_trans hba hqx)⟩
      exact (ite_eq_right_iff.mpr fun h ↦ absurd ⟨h, hqRM⟩ (hdisj q)).symm
  · rcases hcov p with hpL | ⟨b₀, hb₀, hb₀_lt⟩
    · dsimp only [φ]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hpL h]
      refine ⟨?_, not_le.mpr (by change (p.1.1 : ℝ) < (p.1.1 : ℝ) + d p; linarith [hd_pos p]),
        Set.disjoint_left.mpr fun b hb hble ↦ ?_⟩
      · ext y; simp only [φL, Set.mem_union, Set.mem_univ, iff_true]
        change t₂ p ≤ y ∨ y ≤ t₂ p
        exact le_total (t₂ p) y
      · have hinf : 2 * d p ≤ dist p.1.1 b := by
          simpa [d] using Metric.infDist_le_dist_of_mem (x := p.1.1) hb
        have hpb : (p.1.1 : ℝ) < (b : ℝ) := hpL b hb
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hpb)] at hinf
        change (b : ℝ) ≤ (p.1.1 : ℝ) + d p at hble; linarith [hd_pos p]
    · have hb₀' : (b₀ : ℝ) < (p.1.1 : ℝ) := hb₀_lt
      have hd_le_x : d p ≤ (p.1.1 : ℝ) := by
        have hinf : 2 * d p ≤ dist p.1.1 b₀ := by
          simpa [d] using Metric.infDist_le_dist_of_mem (x := p.1.1) hb₀
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hb₀')] at hinf
        linarith [Set.mem_Ici.mp b₀.2, hd_pos p]
      have ht1_val : (t₁ p : ℝ) = (p.1.1 : ℝ) - d p := max_eq_right (sub_nonneg.mpr hd_le_x)
      dsimp only [φ]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h, ⟨b₀, hb₀, hb₀_lt⟩⟩ (hdisj p)]
      refine ⟨?_, ?_, Set.disjoint_left.mpr fun b hb ⟨hb1, hb2⟩ ↦ ?_⟩
      · ext y; simp only [φRM, VietorisCloseds.coe_sup, Set.mem_union, Set.mem_univ, iff_true]
        change (y ≤ t₁ p ∨ t₂ p ≤ y) ∨ (t₁ p ≤ y ∧ y ≤ t₂ p)
        rcases le_or_gt y (t₁ p) with h1 | h1
        · exact Or.inl (Or.inl h1)
        · rcases le_or_gt y (t₂ p) with h2 | h2
          · exact Or.inr ⟨h1.le, h2⟩
          · exact Or.inl (Or.inr h2.le)
      · dsimp only [φRM]
        rw [← SetLike.mem_coe, VietorisCloseds.coe_sup, Set.mem_union]
        change ¬ (p.1.1 ≤ t₁ p ∨ t₂ p ≤ p.1.1)
        rw [not_or, not_le, not_le]
        exact ⟨by change (t₁ p : ℝ) < (p.1.1 : ℝ); rw [ht1_val]; linarith [hd_pos p],
          by change (p.1.1 : ℝ) < (p.1.1 : ℝ) + d p; linarith [hd_pos p]⟩
      · have hinf : 2 * d p ≤ dist p.1.1 b := by
          simpa [d] using Metric.infDist_le_dist_of_mem (x := p.1.1) hb
        rw [Subtype.dist_eq, Real.dist_eq] at hinf
        change (t₁ p : ℝ) ≤ (b : ℝ) at hb1; change (b : ℝ) ≤ (t₂ p : ℝ) at hb2
        rw [ht1_val] at hb1
        have hle : |(p.1.1 : ℝ) - (b : ℝ)| ≤ d p := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith [hd_pos p]

private lemma linFrac_left {a b x : ℝ} (hab : a ≠ b) (hbx : b - x ≠ 0) :
    (a + b * ((x - a) / (b - x))) / (1 + (x - a) / (b - x)) = x := by
  have h2 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [show 1 + (x - a) / (b - x) = (b - a) / (b - x) by field_simp; ring,
    show a + b * ((x - a) / (b - x)) = x * ((b - a) / (b - x)) by field_simp; ring,
    mul_div_cancel_right₀ _ (div_ne_zero h2 hbx)]

private lemma linFrac_right {a b t : ℝ} (hab : a ≠ b) (ht : 1 + t ≠ 0) :
    ((a + b * t) / (1 + t) - a) / (b - (a + b * t) / (1 + t)) = t := by
  have h2 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [show b - (a + b * t) / (1 + t) = (b - a) / (1 + t) by field_simp; ring,
    show (a + b * t) / (1 + t) - a = t * ((b - a) / (1 + t)) by field_simp; ring,
    mul_div_cancel_right₀ _ (div_ne_zero h2 ht)]

private noncomputable def icoHomeoIci (a b : ℝ) (hab : a < b) :
    Set.Ico a b ≃ₜ Set.Ici (0 : ℝ) where
  toFun x := ⟨(x.1 - a) / (b - x.1), div_nonneg (sub_nonneg.mpr x.2.1) (sub_pos.mpr x.2.2).le⟩
  invFun t := ⟨(a + b * t.1) / (1 + t.1), by
    have ht0 : 0 ≤ t.1 := t.2; have ht1 : 0 < 1 + t.1 := by linarith
    exact ⟨(le_div_iff₀ ht1).mpr (by nlinarith), (div_lt_iff₀ ht1).mpr (by linarith)⟩⟩
  left_inv x := Subtype.ext (linFrac_left hab.ne (sub_pos.mpr x.2.2).ne')
  right_inv t := Subtype.ext (linFrac_right hab.ne (by have : 0 ≤ t.1 := t.2; linarith))
  continuous_toFun := Continuous.subtype_mk ((continuous_subtype_val.sub continuous_const).div
    (continuous_const.sub continuous_subtype_val) fun x ↦ (sub_pos.mpr x.2.2).ne') _
  continuous_invFun := Continuous.subtype_mk ((continuous_const.add
    (continuous_const.mul continuous_subtype_val)).div
    (continuous_const.add continuous_subtype_val) fun t ↦ by
      have : 0 ≤ t.1 := t.2; change (1 : ℝ) + t.1 ≠ 0; linarith) _

private noncomputable def iooHomeoReal (a b : ℝ) (hab : a < b) : Set.Ioo a b ≃ₜ ℝ :=
  ({ toFun := fun x ↦ ⟨(x.1 - a) / (b - x.1), div_pos (sub_pos.mpr x.2.1) (sub_pos.mpr x.2.2)⟩
     invFun := fun t ↦ ⟨(a + b * t.1) / (1 + t.1), by
       have ht0 : 0 < t.1 := t.2; have ht1 : 0 < 1 + t.1 := by linarith
       exact ⟨(lt_div_iff₀ ht1).mpr (by nlinarith), (div_lt_iff₀ ht1).mpr (by linarith)⟩⟩
     left_inv := fun x ↦ Subtype.ext (linFrac_left hab.ne (sub_pos.mpr x.2.2).ne')
     right_inv := fun t ↦ Subtype.ext (linFrac_right hab.ne (by have : 0 < t.1 := t.2; linarith))
     continuous_toFun := Continuous.subtype_mk ((continuous_subtype_val.sub continuous_const).div
       (continuous_const.sub continuous_subtype_val) fun x ↦ (sub_pos.mpr x.2.2).ne') _
     continuous_invFun := Continuous.subtype_mk ((continuous_const.add
       (continuous_const.mul continuous_subtype_val)).div
       (continuous_const.add continuous_subtype_val) fun t ↦ by
         have : 0 < t.1 := t.2; change (1 : ℝ) + t.1 ≠ 0; linarith) _ } :
    Set.Ioo a b ≃ₜ Set.Ioi (0 : ℝ)).trans Real.expOrderIso.toHomeomorph.symm

private noncomputable def iciHomeoNonneg (a : ℝ) : Set.Ici a ≃ₜ Set.Ici (0 : ℝ) where
  toFun x := ⟨x.1 - a, Set.mem_Ici.mpr (sub_nonneg.mpr x.2)⟩
  invFun t := ⟨t.1 + a, Set.mem_Ici.mpr (by have : 0 ≤ t.1 := t.2; linarith)⟩
  left_inv _ := by apply Subtype.ext; ring
  right_inv _ := by apply Subtype.ext; ring
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _
  continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.add continuous_const) _

private noncomputable def ioiHomeoReal (a : ℝ) : Set.Ioi a ≃ₜ ℝ :=
  ({ toFun := fun x ↦ ⟨x.1 - a, Set.mem_Ioi.mpr (sub_pos.mpr x.2)⟩
     invFun := fun t ↦ ⟨t.1 + a, Set.mem_Ioi.mpr (by have : 0 < t.1 := t.2; linarith)⟩
     left_inv := fun _ ↦ by apply Subtype.ext; ring
     right_inv := fun _ ↦ by apply Subtype.ext; ring
     continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _
     continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.add continuous_const) _ } :
    Set.Ioi a ≃ₜ Set.Ioi (0 : ℝ)).trans Real.expOrderIso.toHomeomorph.symm

private def negSubHomeo (s : Set ℝ) : s ≃ₜ (Neg.neg ⁻¹' s) where
  toFun x := ⟨-x.1, by simp [x.2]⟩; invFun y := ⟨-y.1, y.2⟩
  left_inv _ := by apply Subtype.ext; ring
  right_inv _ := by apply Subtype.ext; ring
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val.neg _
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val.neg _

private lemma real_interval_bddBelow_class {s : Set ℝ} (hne : s.Nonempty) (hord : s.OrdConnected)
    (hnt : Nontrivial s) (hbb : BddBelow s) :
    Nonempty (s ≃ₜ Set.Icc (0 : ℝ) 1) ∨ Nonempty (s ≃ₜ Set.Ici (0 : ℝ)) ∨
      Nonempty (s ≃ₜ ℝ) := by
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne s
  obtain ⟨x₁, hx₁, y₁, hy₁, hx₁y₁⟩ : ∃ x ∈ s, ∃ y ∈ s, x < y :=
    (lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hxy₀)).elim
      (fun h ↦ ⟨x₀.1, x₀.2, y₀.1, y₀.2, h⟩) (fun h ↦ ⟨y₀.1, y₀.2, x₀.1, x₀.2, h⟩)
  let a := sInf s
  by_cases hba : BddAbove s
  · let b := sSup s
    have hab : a < b :=
      lt_of_le_of_lt (csInf_le hbb hx₁) (lt_of_lt_of_le hx₁y₁ (le_csSup hba hy₁))
    have hIoo : Set.Ioo a b ⊆ s := fun z ⟨haz, hzb⟩ ↦
      hord.out (csInf_lt_iff hbb hne |>.mp haz).choose_spec.1
        (lt_csSup_iff hba hne |>.mp hzb).choose_spec.1
        ⟨(csInf_lt_iff hbb hne |>.mp haz).choose_spec.2.le,
         (lt_csSup_iff hba hne |>.mp hzb).choose_spec.2.le⟩
    have hsub : s ⊆ Set.Icc a b := fun z hz ↦ ⟨csInf_le hbb hz, le_csSup hba hz⟩
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
    · refine Or.inl ⟨(Homeomorph.setCongr ?_).trans (iccHomeoI a b hab)⟩
      exact Set.Subset.antisymm hsub fun z ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (· ▸ ha) fun h1' ↦
        (eq_or_lt_of_le h2).elim (· ▸ hb) fun h2' ↦ hIoo ⟨h1', h2'⟩
    · refine Or.inr (Or.inl ⟨(Homeomorph.setCongr ?_).trans (icoHomeoIci a b hab)⟩)
      exact Set.Subset.antisymm
        (fun z hz ↦ ⟨(hsub hz).1, lt_of_le_of_ne (hsub hz).2 fun h ↦ hb (h ▸ hz)⟩)
        fun z ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (· ▸ ha) fun h ↦ hIoo ⟨h, h2⟩
    · have hs : s = Set.Ioc a b := Set.Subset.antisymm
        (fun z hz ↦ ⟨lt_of_le_of_ne (hsub hz).1 fun h ↦ ha (h.symm ▸ hz), (hsub hz).2⟩)
        fun z ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h2).elim (· ▸ hb) fun h ↦ hIoo ⟨h1, h⟩
      have hneg : Neg.neg ⁻¹' Set.Ioc a b = Set.Ico (-b) (-a) := by
        ext z; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      exact Or.inr (Or.inl ⟨((Homeomorph.setCongr hs).trans (negSubHomeo _)).trans
        ((Homeomorph.setCongr hneg).trans (icoHomeoIci (-b) (-a) (neg_lt_neg hab)))⟩)
    · refine Or.inr (Or.inr ⟨(Homeomorph.setCongr ?_).trans (iooHomeoReal a b hab)⟩)
      exact Set.Subset.antisymm (fun z hz ↦ ⟨lt_of_le_of_ne (hsub hz).1 fun h ↦ ha (h.symm ▸ hz),
        lt_of_le_of_ne (hsub hz).2 fun h ↦ hb (h ▸ hz)⟩) hIoo
  · have hIoi : Set.Ioi a ⊆ s := fun z haz ↦
      hord.out (csInf_lt_iff hbb hne |>.mp haz).choose_spec.1
        (not_bddAbove_iff.mp hba z).choose_spec.1
        ⟨(csInf_lt_iff hbb hne |>.mp haz).choose_spec.2.le,
         (not_bddAbove_iff.mp hba z).choose_spec.2.le⟩
    have hsub : s ⊆ Set.Ici a := fun z hz ↦ csInf_le hbb hz
    by_cases ha : a ∈ s
    · refine Or.inr (Or.inl ⟨(Homeomorph.setCongr ?_).trans (iciHomeoNonneg a)⟩)
      exact Set.Subset.antisymm hsub fun z hz ↦ (eq_or_lt_of_le hz).elim (· ▸ ha) fun h ↦ hIoi h
    · refine Or.inr (Or.inr ⟨(Homeomorph.setCongr ?_).trans (ioiHomeoReal a)⟩)
      exact Set.Subset.antisymm (fun z hz ↦ lt_of_le_of_ne (hsub hz) fun h ↦ ha (h.symm ▸ hz)) hIoi

private lemma real_interval_classification {s : Set ℝ} (hne : s.Nonempty) (hord : s.OrdConnected) :
    Finite s ∨ Nonempty (s ≃ₜ Set.Icc (0 : ℝ) 1) ∨ Nonempty (s ≃ₜ Set.Ici (0 : ℝ)) ∨
      Nonempty (s ≃ₜ ℝ) := by
  by_cases hsub : Subsingleton s
  · exact Or.inl Finite.of_subsingleton
  · rw [not_subsingleton_iff_nontrivial] at hsub
    by_cases hbb : BddBelow s
    · exact Or.inr (real_interval_bddBelow_class hne hord hsub hbb)
    · by_cases hba : BddAbove s
      · let s' : Set ℝ := Neg.neg ⁻¹' s
        have hne' : s'.Nonempty := ⟨-hne.some, by simp [s', hne.some_mem]⟩
        have hord' : s'.OrdConnected :=
          ⟨fun x hx y hy z hz ↦ hord.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
        have hnt' : Nontrivial s' :=
          let ⟨a, b, hab⟩ := hsub
          ⟨⟨negSubHomeo s a, negSubHomeo s b, (negSubHomeo s).injective.ne hab⟩⟩
        have hbb' : BddBelow s' := ⟨-hba.some, fun z hz ↦ neg_le.mp (hba.some_mem hz)⟩
        rcases real_interval_bddBelow_class hne' hord' hnt' hbb' with h | h | h
        · exact h.elim fun e ↦ Or.inr (Or.inl ⟨(negSubHomeo s).trans e⟩)
        · exact h.elim fun e ↦ Or.inr (Or.inr (Or.inl ⟨(negSubHomeo s).trans e⟩))
        · exact h.elim fun e ↦ Or.inr (Or.inr (Or.inr ⟨(negSubHomeo s).trans e⟩))
      · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun z ↦
          hord.out (not_bddBelow_iff.mp hbb z).choose_spec.1
            (not_bddAbove_iff.mp hba z).choose_spec.1
            ⟨(not_bddBelow_iff.mp hbb z).choose_spec.2.le,
             (not_bddAbove_iff.mp hba z).choose_spec.2.le⟩
        exact Or.inr (Or.inr (Or.inr ⟨(Homeomorph.setCongr hs).trans (Homeomorph.Set.univ ℝ)⟩))

private noncomputable def euclidOneHomeoReal : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)

private lemma ct4Space_unitInterval : CT4Space (Set.Icc (0 : ℝ) 1) := by
  have _ : CT4Space (Fin 1 → Set.Icc (0 : ℝ) 1) := ct4Space_unitInterval_fin 1
  exact ct4Space_of_homeomorph (Homeomorph.funUnique (Fin 1) (Set.Icc (0 : ℝ) 1))

private lemma not_compactSpace_nonnegReal : ¬ CompactSpace (Set.Ici (0 : ℝ)) := by
  intro _
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) |>.mp
    isCompact_univ.isBounded
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hmem : dist (⟨(k : ℝ), Nat.cast_nonneg k⟩ : Set.Ici (0 : ℝ)) ⟨0, le_rfl⟩ ≤ C :=
    hC (Set.mem_univ _)
  rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] at hmem
  linarith

/-- Example `real-numbers` (first part): Every nonempty interval (order-connected subset) in
$\mathbb{R}$ is $CT_3$. -/
theorem ct3Space_of_real_interval {s : Set ℝ} (hne : s.Nonempty) (hord : s.OrdConnected) :
    CT3Space s := by
  rcases real_interval_classification hne hord with hfin | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have _ := hfin; have _ : CT4Space s := ct4Space_of_finite; exact ct4Space_to_ct3Space s
  · have _ : CT4Space (Set.Icc (0 : ℝ) 1) := ct4Space_unitInterval
    have _ : CT4Space s := ct4Space_of_homeomorph e.symm; exact ct4Space_to_ct3Space s
  · have _ : CT3Space (Set.Ici (0 : ℝ)) := ct3Space_nonnegReal; exact ct3Space_of_homeomorph e.symm
  · have _ : CT3Space (EuclideanSpace ℝ (Fin 1)) := ct3Space_euclideanSpace 1
    have _ : CT3Space ℝ := ct3Space_of_homeomorph euclidOneHomeoReal
    exact ct3Space_of_homeomorph e.symm

/-- Example `real-numbers` (second part): A nonempty interval (order-connected subset) in
$\mathbb{R}$ is $CT_4$ if and only if it is compact. -/
theorem ct4Space_real_interval_iff {s : Set ℝ} (hne : s.Nonempty) (hord : s.OrdConnected) :
    CT4Space s ↔ IsCompact s := by
  rcases real_interval_classification hne hord with hfin | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have _ := hfin; exact ⟨fun _ ↦ (Set.toFinite s).isCompact, fun _ ↦ ct4Space_of_finite⟩
  · have _ : CT4Space (Set.Icc (0 : ℝ) 1) := ct4Space_unitInterval
    have _ : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    have _ : CompactSpace s := e.symm.compactSpace
    exact ⟨fun _ ↦ isCompact_iff_compactSpace.mpr inferInstance,
      fun _ ↦ ct4Space_of_homeomorph e.symm⟩
  · exact ⟨fun _ ↦ absurd (have _ : CompactSpace s := compactSpace_of_metric_ct4Space s
        e.compactSpace) not_compactSpace_nonnegReal,
      fun hs ↦ absurd (have _ : CompactSpace s := isCompact_iff_compactSpace.mp hs
        e.compactSpace) not_compactSpace_nonnegReal⟩
  · refine ⟨fun _ ↦ ?_, fun hs ↦ ?_⟩
    · have _ : CT4Space (EuclideanSpace ℝ (Fin 1)) :=
        ct4Space_of_homeomorph (e.trans euclidOneHomeoReal.symm)
      exact absurd ‹CT4Space (EuclideanSpace ℝ (Fin 1))› (not_ct4Space_euclideanSpace zero_lt_one)
    · have _ : CompactSpace s := isCompact_iff_compactSpace.mp hs
      have _ : CompactSpace ℝ := e.compactSpace
      exact absurd (isCompact_iff_compactSpace.mp isClosed_Ici.isCompact)
        not_compactSpace_nonnegReal

end RealIntervals

/-! ### Metric Spaces with a Unique Non-Isolated Point (`metric+one-noniso-be-CT3`) -/

section UniqueNonIsolated

/-- Theorem `metric+one-noniso-be-CT3` (first part): Every metric space with a unique
non-isolated point $x_0$ is $CT_3$. -/
theorem ct3Space_of_metric_unique_nonIsolated {X : Type*} [MetricSpace X] (x₀ : X)
    (hx₀_noniso : ¬ IsOpen ({x₀} : Set X))
    (hiso : ∀ y : X, y ≠ x₀ → IsOpen ({y} : Set X)) : CT3Space X := by
  classical
  rw [ct3Space_iff_pointClosed]; simp only [isCT3MapPoint_iff]
  let ρ : X → ℝ := fun x ↦ min (dist x x₀) (1 / 2)
  have hρ_cont : Continuous ρ := (continuous_id.dist continuous_const).min continuous_const
  have hρ_nonneg : ∀ x, 0 ≤ ρ x := fun x ↦ le_min dist_nonneg (by norm_num)
  have hρ_le_half : ∀ x, ρ x ≤ 1 / 2 := fun x ↦ min_le_right _ _
  have hρ_eq_zero : ∀ x, ρ x = 0 ↔ x = x₀ := fun x ↦
    ⟨fun h ↦ by_contra fun hne ↦ by
      have : 0 < ρ x := lt_min (dist_pos.mpr hne) (by norm_num); linarith,
     fun h ↦ by simp [ρ, h]⟩
  have hex_near : ∀ δ : ℝ, 0 < δ → ∃ y : X, y ≠ x₀ ∧ dist y x₀ < δ := fun δ hδ ↦ by
    by_contra h; push Not at h
    have hball : Metric.ball x₀ δ = {x₀} := by
      ext y; simp only [Metric.mem_ball, Set.mem_singleton_iff]
      exact ⟨fun hy ↦ by_contra fun hne ↦ not_lt_of_ge (h y hne) hy,
        fun hy ↦ hy ▸ by simpa using hδ⟩
    exact hx₀_noniso (hball ▸ Metric.isOpen_ball)
  let next : {r : ℝ // 0 < r} → {r : ℝ // 0 < r} := fun cur ↦
    let δ := min (cur.1 / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos cur.2) (by norm_num)
    ⟨dist (hex_near δ hδ).choose x₀ / 2, half_pos (dist_pos.mpr (hex_near δ hδ).choose_spec.1)⟩
  let rSeq : ℕ → {r : ℝ // 0 < r} := Nat.rec ⟨1, one_pos⟩ (fun _ cur ↦ next cur)
  let r : ℕ → ℝ := fun n ↦ (rSeq n).1
  have hr0 : r 0 = 1 := rfl
  have hr_pos : ∀ n, 0 < r n := fun n ↦ (rSeq n).2
  have hr_half : ∀ n, r (n + 1) ≤ r n / 2 := fun n ↦ by
    let δ := min ((rSeq n).1 / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos (rSeq n).2) (by norm_num)
    have hle1 : dist (hex_near δ hδ).choose x₀ < (rSeq n).1 / 2 :=
      lt_of_lt_of_le (hex_near δ hδ).choose_spec.2 (min_le_left _ _)
    change dist (hex_near δ hδ).choose x₀ / 2 ≤ (rSeq n).1 / 2; linarith [(rSeq n).2]
  have hr_strictAnti : StrictAnti r := strictAnti_nat_of_succ_lt fun n ↦
    lt_of_le_of_lt (hr_half n) (half_lt_self (hr_pos n))
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    have hbd : ∀ n, r n ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
      induction n with
      | zero => simp [hr0]
      | succ k ih => rw [pow_succ']; exact (hr_half k).trans (by linarith)
    exact squeeze_zero (fun n ↦ (hr_pos n).le) hbd
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
  obtain ⟨y₀, hy₀_gt⟩ : ∃ y₀ : X, r 1 < ρ y₀ := by
    let δ := min ((rSeq 0).1 / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos (rSeq 0).2) (by norm_num)
    let y₀ := (hex_near δ hδ).choose
    have hy₀_lt : dist y₀ x₀ < 1 / 2 :=
      lt_of_lt_of_le (hex_near δ hδ).choose_spec.2 (min_le_right _ _)
    refine ⟨y₀, ?_⟩; change dist y₀ x₀ / 2 < ρ y₀
    rw [show ρ y₀ = dist y₀ x₀ from min_eq_left hy₀_lt.le]
    exact half_lt_self (dist_pos.mpr (hex_near δ hδ).choose_spec.1)
  let Bball (k : ℕ) : Set X := {z : X | ρ z < r k}
  have hB_clopen : ∀ k, IsClopen (Bball k) := fun k ↦ by
    have hcompl_open : IsOpen (Bball k)ᶜ := by
      rw [isOpen_iff_forall_mem_open]; intro y hy
      have hne : y ≠ x₀ := fun heq ↦ hy (by
        change ρ y < r k; rw [(hρ_eq_zero y).mpr heq]; exact hr_pos k)
      exact ⟨{y}, fun z hz ↦ by rwa [Set.mem_singleton_iff.mp hz], hiso y hne, Set.mem_singleton y⟩
    exact ⟨isOpen_compl_iff.mp hcompl_open, isOpen_lt hρ_cont continuous_const⟩
  let clBall (n : ℕ) : VietorisCloseds X :=
    VietorisCloseds.ofNonemptyCloseds ⟨⟨Bball (n + 1), (hB_clopen (n + 1)).isClosed⟩,
      ⟨x₀, by change ρ x₀ < r (n + 1); rw [(hρ_eq_zero x₀).mpr rfl]; exact hr_pos (n + 1)⟩⟩
  let clBallCompl (n : ℕ) : VietorisCloseds X :=
    VietorisCloseds.ofNonemptyCloseds
      ⟨⟨(Bball (n + 1))ᶜ, (hB_clopen (n + 1)).isOpen.isClosed_compl⟩,
        ⟨y₀, not_lt_of_gt (lt_of_le_of_lt
          (hr_strictAnti.antitone (Nat.succ_le_succ (Nat.zero_le n))) hy₀_gt)⟩⟩
  let T3d : Set (pointClosed X) :=
    {p | ∃ n : ℕ, (∃ b₀ ∈ (p.1.2 : Set X), ρ b₀ < r n) ∧ r n ≤ ρ p.1.1}
  let T3u (n : ℕ) : Set (pointClosed X) :=
    {p | r (n + 1) ≤ ρ p.1.1 ∧ ρ p.1.1 < r n ∧
      (∀ b ∈ (p.1.2 : Set X), r (n + 1) ≤ ρ b) ∧ (∃ b₀ ∈ (p.1.2 : Set X), ρ b₀ < r n)}
  let T3uInf (n : ℕ) : Set (pointClosed X) :=
    {p | ρ p.1.1 < r (n + 1) ∧
      (∀ b ∈ (p.1.2 : Set X), r (n + 1) ≤ ρ b) ∧ (∃ b₀ ∈ (p.1.2 : Set X), ρ b₀ < r n)}
  have huniq : ∀ p ∈ pointClosed X, ∀ m n,
      (∀ b ∈ (p.2 : Set X), r (m + 1) ≤ ρ b) → (∃ b₀ ∈ (p.2 : Set X), ρ b₀ < r m) →
      (∀ b ∈ (p.2 : Set X), r (n + 1) ≤ ρ b) → (∃ b₀ ∈ (p.2 : Set X), ρ b₀ < r n) → m = n := by
    intro ⟨x, B⟩ _ m n hm1 ⟨b₁, hb₁, hm2⟩ hn1 ⟨b₂, hb₂, hn2⟩
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hr_strictAnti.antitone hlt, hm1 b₂ hb₂]
    · linarith [hr_strictAnti.antitone hgt, hn1 b₁ hb₁]
  open NonemptyCloseds.VietorisSubspace in
  have hT3d_open : IsOpen T3d := by
    rw [isOpen_iff_forall_mem_open]; intro p ⟨n, ⟨b₀, hb₀, hbn⟩, hxn⟩
    have hxne : p.1.1 ≠ x₀ := fun h ↦ by rw [(hρ_eq_zero _).mpr h] at hxn; linarith [hr_pos n]
    exact ⟨Subtype.val ⁻¹' ({p.1.1} ×ˢ lowerOpen (Bball n)),
      fun q ⟨hq1, ⟨b, hb, hbn'⟩⟩ ↦ ⟨n, ⟨b, hb, hbn'⟩, (Set.mem_singleton_iff.mp hq1) ▸ hxn⟩,
      IsOpen.preimage continuous_subtype_val
        ((hiso p.1.1 hxne).prod (isOpen_lowerOpen (hB_clopen n).isOpen)),
      ⟨Set.mem_singleton _, ⟨b₀, hb₀, hbn⟩⟩⟩
  open NonemptyCloseds.VietorisSubspace in
  have hT3u_open : ∀ n, IsOpen (T3u n) := fun n ↦ by
    rw [isOpen_iff_forall_mem_open]; intro p ⟨hxlo, hxhi, hBall, ⟨b₀, hb₀, hbn⟩⟩
    have hxne : p.1.1 ≠ x₀ := fun h ↦ by
      rw [(hρ_eq_zero _).mpr h] at hxlo; linarith [hr_pos (n + 1)]
    exact ⟨Subtype.val ⁻¹' ({p.1.1} ×ˢ (lowerOpen (Bball n) ∩ upperOpen (Bball (n + 1))ᶜ)),
      fun q ⟨hq1, ⟨b, hb, hbn'⟩, hqu⟩ ↦ ⟨(Set.mem_singleton_iff.mp hq1) ▸ hxlo,
        (Set.mem_singleton_iff.mp hq1) ▸ hxhi, fun b hb ↦ not_lt.mp (hqu hb), ⟨b, hb, hbn'⟩⟩,
      IsOpen.preimage continuous_subtype_val ((hiso p.1.1 hxne).prod
        ((isOpen_lowerOpen (hB_clopen n).isOpen).inter
          (isOpen_upperOpen (hB_clopen (n + 1)).isClosed.isOpen_compl))),
      ⟨Set.mem_singleton _, ⟨b₀, hb₀, hbn⟩, fun b hb ↦ not_lt.mpr (hBall b hb)⟩⟩
  open NonemptyCloseds.VietorisSubspace in
  have hT3uInf_open : ∀ n, IsOpen (T3uInf n) := fun n ↦ by
    have heq : T3uInf n = Subtype.val ⁻¹'
        (Bball (n + 1) ×ˢ (lowerOpen (Bball n) ∩ upperOpen (Bball (n + 1))ᶜ)) := by
      ext q; simp only [T3uInf, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod_eq,
        Set.mem_inter_iff, mem_lowerOpen_iff, mem_upperOpen_iff, Set.subset_def, Set.mem_compl_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, fun b hb ↦ not_lt.mpr (h2 b hb)⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun b hb ↦ not_lt.mp (h3 b hb), h2⟩⟩
    rw [heq]; exact IsOpen.preimage continuous_subtype_val <| (hB_clopen (n + 1)).isOpen.prod
      ((isOpen_lowerOpen (hB_clopen n).isOpen).inter
        (isOpen_upperOpen (hB_clopen (n + 1)).isClosed.isOpen_compl))
  have hcov : ∀ p : pointClosed X, p ∈ T3d ∨ (∃ n, p ∈ T3u n) ∨ (∃ n, p ∈ T3uInf n) := fun p ↦ by
    by_cases hex : ∃ k : ℕ, ∀ b ∈ (p.1.2 : Set X), r k ≤ ρ b
    · let k₀ := Nat.find hex
      have hk₀_ne0 : k₀ ≠ 0 := fun h0 ↦ by
        obtain ⟨b, hb⟩ := p.1.2.nonempty
        have hle : r k₀ ≤ ρ b := Nat.find_spec hex b hb
        rw [h0, hr0] at hle; linarith [hρ_le_half b]
      let n : ℕ := k₀ - 1
      have hn_succ : n + 1 = k₀ := Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk₀_ne0)
      have hmin : ∃ b₀ ∈ (p.1.2 : Set X), ρ b₀ < r n := by
        have hnot := Nat.find_min hex (show n < k₀ by omega); push Not at hnot; exact hnot
      have hBall : ∀ b ∈ (p.1.2 : Set X), r (n + 1) ≤ ρ b := hn_succ ▸ Nat.find_spec hex
      rcases le_or_gt (r n) (ρ p.1.1) with h1 | h1
      · exact Or.inl ⟨n, hmin, h1⟩
      · rcases le_or_gt (r (n + 1)) (ρ p.1.1) with h2 | h2
        · exact Or.inr (Or.inl ⟨n, h2, h1, hBall, hmin⟩)
        · exact Or.inr (Or.inr ⟨n, h2, hBall, hmin⟩)
    · push Not at hex
      have hxne : p.1.1 ≠ x₀ := fun h ↦ by
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp p.1.2.isClosed.isOpen_compl x₀
          (h ▸ mem_pointClosed_iff.mp p.2)
        obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hr_tendsto (min δ (1 / 2))
          (lt_min hδ (by norm_num))).exists
        rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos k)] at hk
        obtain ⟨b, hb, hbk⟩ := hex k
        have hdb : dist b x₀ < r k := (min_lt_iff.mp hbk).resolve_right
          (not_lt.mpr (lt_of_lt_of_le hk (min_le_right _ _)).le)
        exact hball (Metric.mem_ball.mpr (lt_of_lt_of_le hdb (le_trans hk.le (min_le_left _ _)))) hb
      obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hr_tendsto (ρ p.1.1)
        (lt_of_le_of_ne (hρ_nonneg _) fun h ↦ hxne ((hρ_eq_zero _).mp h.symm))).exists
      rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos n)] at hn
      exact Or.inl ⟨n, hex n, hn.le⟩
  have hdisj_uInf : ∀ p m n, p ∈ T3uInf m → p ∈ T3uInf n → m = n := fun p m n hm hn ↦
    huniq p.1 p.2 m n hm.2.1 hm.2.2 hn.2.1 hn.2.2
  have hdisj_d_uInf : ∀ p n, ¬ (p ∈ T3d ∧ p ∈ T3uInf n) := fun p n ⟨⟨m, hm1, hm2⟩, hn⟩ ↦ by
    have hmn : m ≤ n := by
      by_contra hgt; push Not at hgt; obtain ⟨b₀, hb₀, _⟩ := hm1
      linarith [hr_strictAnti.antitone hgt, hn.2.1 b₀ hb₀]
    linarith [hr_strictAnti.antitone hmn, hr_strictAnti (Nat.lt_succ_self n), hn.1]
  have hdisj_u_uInf : ∀ p m n, ¬ (p ∈ T3u m ∧ p ∈ T3uInf n) := fun p m n ⟨hm, hn⟩ ↦ by
    have heq := huniq p.1 p.2 m n hm.2.2.1 hm.2.2.2 hn.2.1 hn.2.2; subst heq; linarith [hm.1, hn.1]
  have hxne_of_not_uInf : ∀ p : pointClosed X, ¬ (∃ n, p ∈ T3uInf n) → p.1.1 ≠ x₀ :=
    fun p h hx ↦ by
      rcases hcov p with ⟨n, -, hxn⟩ | ⟨m, hm⟩ | hm
      · rw [(hρ_eq_zero _).mpr hx] at hxn; linarith [hr_pos n]
      · have hle : r (m + 1) ≤ ρ p.1.1 := hm.1
        rw [(hρ_eq_zero _).mpr hx] at hle; linarith [hr_pos (m + 1)]
      · exact h hm
  let φ : pointClosed X → VietorisCloseds X × VietorisCloseds X := fun p ↦
    if h : ∃ n : ℕ, p ∈ T3uInf n then (clBallCompl h.choose, clBall h.choose)
    else (VietorisCloseds.ofNonemptyCloseds
      ⟨⟨{p.1.1}ᶜ, (hiso p.1.1 (hxne_of_not_uInf p h)).isClosed_compl⟩,
        ⟨p.1.2.nonempty.choose, fun heq ↦
          (mem_pointClosed_iff.mp p.2) (heq ▸ p.1.2.nonempty.choose_spec)⟩⟩,
      VietorisCloseds.singleton p.1.1)
  have hconst_iso : ∀ U : Set (pointClosed X), IsOpen U → (∀ q ∈ U, ¬ ∃ m, q ∈ T3uInf m) →
      ∀ p ∈ U, ContinuousAt φ p := fun U hUo hnot p hp ↦ by
    have hxne : p.1.1 ≠ x₀ := hxne_of_not_uInf p (hnot p hp)
    refine (continuousAt_const (y := φ p)).congr_of_eventuallyEq ?_
    filter_upwards [(hUo.inter ((hiso p.1.1 hxne).preimage
      (continuous_fst.comp continuous_subtype_val))).mem_nhds ⟨hp, rfl⟩] with q ⟨hqU, hqx⟩
    change q.1.1 = p.1.1 at hqx
    simp only [φ, hnot q hqU, hnot p hp, ↓reduceDIte]
    ext1 <;> apply SetLike.coe_injective
    · simp only [VietorisCloseds.coe_ofNonemptyCloseds, hqx]
    · simp only [VietorisCloseds.coe_singleton, hqx]
  refine ⟨φ, continuous_iff_continuousAt.mpr fun p ↦ ?_, fun p ↦ ?_⟩
  · rcases hcov p with hp | ⟨n, hp⟩ | ⟨n, hp⟩
    · exact hconst_iso T3d hT3d_open (fun q hq ⟨m, hm⟩ ↦ hdisj_d_uInf q m ⟨hq, hm⟩) p hp
    · exact hconst_iso (T3u n) (hT3u_open n)
        (fun q hq ⟨m, hm⟩ ↦ hdisj_u_uInf q n m ⟨hq, hm⟩) p hp
    · refine (continuousAt_const (y := (clBallCompl n, clBall n))).congr_of_eventuallyEq ?_
      filter_upwards [(hT3uInf_open n).mem_nhds hp] with q hq
      have hexq : ∃ m, q ∈ T3uInf m := ⟨n, hq⟩
      have hch : hexq.choose = n := hdisj_uInf q hexq.choose n hexq.choose_spec hq
      simp [φ, hexq, hch]
  · by_cases h : ∃ n, p ∈ T3uInf n
    · have hspec := h.choose_spec; simp only [φ, h, ↓reduceDIte]
      refine ⟨?_, ?_, Set.disjoint_left.mpr fun b hb hb2 ↦ ?_⟩
      · ext y; simp only [clBallCompl, clBall, VietorisCloseds.coe_ofNonemptyCloseds, Set.mem_union,
          Set.mem_univ, iff_true]; exact (Classical.em (y ∈ Bball (h.choose + 1))).symm
      · change p.1.1 ∉ ((Bball (h.choose + 1))ᶜ : Set X)
        simp only [Set.mem_compl_iff, not_not, Bball]; exact hspec.1
      · simp only [clBall, VietorisCloseds.coe_ofNonemptyCloseds] at hb2
        exact not_lt.mpr (hspec.2.1 b hb) hb2
    · simp only [φ, h, ↓reduceDIte]
      refine ⟨?_, ?_, ?_⟩
      · ext y; simp only [VietorisCloseds.coe_ofNonemptyCloseds, VietorisCloseds.coe_singleton,
          Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        exact (Classical.em (y = p.1.1)).symm
      · change p.1.1 ∉ ({p.1.1}ᶜ : Set X); simp
      · simp only [VietorisCloseds.coe_singleton]
        exact Set.disjoint_singleton_right.mpr (mem_pointClosed_iff.mp p.2)

/-- Theorem `metric+one-noniso-be-CT3` (second part): A metric space with a unique non-isolated
point is $CT_4$ if and only if it is compact. -/
theorem ct4Space_iff_compactSpace_of_metric_unique_nonIsolated {X : Type*} [MetricSpace X] (x₀ : X)
    (_ : ¬ IsOpen ({x₀} : Set X))
    (hiso : ∀ y : X, y ≠ x₀ → IsOpen ({y} : Set X)) : CT4Space X ↔ CompactSpace X := by
  refine ⟨fun _ ↦ compactSpace_of_metric_ct4Space X, fun _ ↦ ?_⟩
  have hzd : ZeroDimensionalSpace X := by
    rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]; intro x
    by_cases hx : x = x₀
    · subst hx
      refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨s, ⟨hs, hxs⟩, hsU⟩ ↦
          mem_of_superset (hs.isOpen.mem_nhds hxs) hsU⟩⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      have hclosed : IsClosed (Metric.ball x ε) := by
        rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro y hy
        exact ⟨{y}, fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hy,
          hiso y (fun heq ↦ hy (heq ▸ Metric.mem_ball_self hε)), Set.mem_singleton y⟩
      exact ⟨Metric.ball x ε, ⟨⟨hclosed, Metric.isOpen_ball⟩, Metric.mem_ball_self hε⟩, hball⟩
    · exact ⟨fun U ↦ ⟨fun hU ↦ ⟨{x}, ⟨⟨isClosed_singleton, hiso x hx⟩, Set.mem_singleton x⟩,
          Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)⟩,
        fun ⟨s, ⟨hs, hxs⟩, hsU⟩ ↦ mem_of_superset (hs.isOpen.mem_nhds hxs) hsU⟩⟩
  exact ct4Space_of_compact_zeroDimensional_metric

end UniqueNonIsolated

end Papers.arxiv_2608_13086
