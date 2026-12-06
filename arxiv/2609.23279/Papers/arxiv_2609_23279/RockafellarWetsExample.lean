module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Jasper, Xianfu Wang, "On a
   Non-Prox-Regularity Example by Rockafellar and Wets", arXiv:2609.23279,
   https://arxiv.org/abs/2609.23279. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23279.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Analysis of the Proximal Mapping of the Rockafellar–Wets Example

General necessary condition for inner semicontinuity of outer semicontinuous, locally bounded
set-valued mappings with convex domains, and application showing that the proximal mapping
`P_λ f` of `f(x) = |x| (1 + sin(1 / x))` (`f(0) = 0`) fails to be inner semicontinuous (hence fails
to be continuous or locally Lipschitz) and is multivalued in every neighborhood of `0`.

## Main declarations

- `Papers.arxiv_2609_23279.setValuedGraph`, `Papers.arxiv_2609_23279.setValuedDom`.
- `Papers.arxiv_2609_23279.exists_mem_segment_not_isContinuousSetValuedAt`,
  `Papers.arxiv_2609_23279.exists_not_isContinuousSetValuedAt_of_graph_partition`.
- `Papers.arxiv_2609_23279.rockafellarWetsFun`, `Papers.arxiv_2609_23279.ellSeq`,
  `Papers.arxiv_2609_23279.mSeq`.
- `Papers.arxiv_2609_23279.rockafellarWetsFun_ellSeq`,
  `Papers.arxiv_2609_23279.rockafellarWetsFun_mSeq`,
  `Papers.arxiv_2609_23279.moreauYosidaResolvent_rockafellarWetsFun_ellSeq`.
- `Papers.arxiv_2609_23279.strictAnti_ellSeq`,
  `Papers.arxiv_2609_23279.ellSeq_lt_mSeq_lt_ellSeq_sub_one`,
  `Papers.arxiv_2609_23279.floor_sub_three_mul_pi_div_eq_of_mem_Ioo`,
  `Papers.arxiv_2609_23279.exists_notMem_range_moreauYosidaResolvent_mSeq`,
  `Papers.arxiv_2609_23279.
    exists_not_isContinuousSetValuedAt_moreauYosidaResolvent_rockafellarWetsFun`,
  `Papers.arxiv_2609_23279.not_isLipschitzSetValuedOn_moreauYosidaResolvent_rockafellarWetsFun`.

## Source correspondence

Anchored to Equation `(1)` and Section 3 of
`main.tex` (`arXiv:2609.23279`):

- Theorem 3.1:
  `exists_not_isContinuousSetValuedAt_of_graph_partition`.
- Corollary 3.2:
  `exists_mem_segment_not_isContinuousSetValuedAt`.
- Equation `(1)`: `rockafellarWetsFun`.
- Sequences `\ell_n`, `m_n` and Lemma 3.3: `ellSeq`, `mSeq`, `tendsto_ellSeq_atTop`,
  `tendsto_mSeq_atTop`, `rockafellarWetsFun_ellSeq`, `rockafellarWetsFun_mSeq`,
  `moreauYosidaResolvent_rockafellarWetsFun_ellSeq`.
- Lemma 3.4: `strictAnti_ellSeq`, `tendsto_ellSeq_atTop`.
- Lemma 3.5: `ellSeq_lt_mSeq_lt_ellSeq_sub_one`.
- Lemma 3.6: `eq_sub_three_mul_pi_div_of_eq_ellSeq`,
  `floor_sub_three_mul_pi_div_eq_of_mem_Ioo`.
- Lemma 3.7: `exists_notMem_range_moreauYosidaResolvent_mSeq`.
- Theorem 3.8:
  `exists_not_isContinuousSetValuedAt_moreauYosidaResolvent_rockafellarWetsFun`,
  `not_isLipschitzSetValuedOn_moreauYosidaResolvent_rockafellarWetsFun`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2609_23279

/-! ### Graph, Domain, and Continuity Criterion for Set-Valued Mappings -/

section SetValuedContinuity

/-- The graph `{(x, u) | u ∈ S x}` of a set-valued mapping `S : E → Set F`. -/
def setValuedGraph {E F : Type*} (S : E → Set F) : Set (E × F) :=
  {p | p.2 ∈ S p.1}

/-- Membership characterization for `setValuedGraph`. -/
@[simp, grind =] theorem mem_setValuedGraph_iff {E F : Type*} {S : E → Set F} {p : E × F} :
    p ∈ setValuedGraph S ↔ p.2 ∈ S p.1 := Iff.rfl

/-- The effective domain `{x | (S x).Nonempty}` of a set-valued mapping `S : E → Set F`. -/
def setValuedDom {E F : Type*} (S : E → Set F) : Set E :=
  {x | (S x).Nonempty}

/-- Membership characterization for `setValuedDom`. -/
@[simp, grind =] theorem mem_setValuedDom_iff {E F : Type*} {S : E → Set F} {x : E} :
    x ∈ setValuedDom S ↔ (S x).Nonempty := Iff.rfl

private lemma isBounded_range_of_tendsto {α : Type*} [PseudoMetricSpace α] {u : ℕ → α} {L : α}
    (hu : Tendsto u atTop (𝓝 L)) : Bornology.IsBounded (Set.range u) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hu 1 zero_lt_one
  have hfin : Bornology.IsBounded (u '' ↑(Finset.range (N + 1))) :=
    (Finset.finite_toSet _).image u |>.isBounded
  have htail : Bornology.IsBounded (Metric.ball L 1) := Metric.isBounded_ball
  refine (hfin.union htail).subset ?_
  rintro _ ⟨n, rfl⟩
  by_cases hn : n ≤ N
  · exact Or.inl ⟨n, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hn)), rfl⟩
  · exact Or.inr (Metric.mem_ball.2 (hN n (le_of_not_ge hn)))

private lemma exists_subseq_tendsto_of_isClosed_isBounded {F : Type*} [NormedAddCommGroup F]
    [ProperSpace F] {C : Set F} (hC : IsClosed C) {y : ℕ → F} (hyC : ∀ n, y n ∈ C)
    (hy_bdd : Bornology.IsBounded (Set.range y)) :
    ∃ yBar ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 yBar) := by
  have hcomp : IsCompact (closure (Set.range y)) := hy_bdd.isCompact_closure
  obtain ⟨yBar, hyBar_cl, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq fun n ↦ subset_closure (Set.mem_range_self n)
  have hyBar_C : yBar ∈ C :=
    hC.mem_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ hyC (φ k))
  exact ⟨yBar, hyBar_C, φ, hφ_mono, hφ_lim⟩

/-- **Segment-point discontinuity and multivaluedness from separated graph partition**
(Corollary 3.2): if `S : E → Set F` is everywhere outer semicontinuous, locally bounded, has
convex domain, and `setValuedGraph S = A ∪ B` with `A ∩ closure B = ∅` and `closure A ∩ B = ∅`,
where `x₀, x₁ ∈ setValuedDom S`, `{x₀} ×ˢ S x₀ ⊆ A`, and `({x₁} ×ˢ S x₁ ∩ B).Nonempty`, then there
exists `xBar ∈ segment ℝ x₀ x₁` at which `S` is not inner semicontinuous (hence not continuous) and
is multivalued. -/
theorem exists_mem_segment_not_isContinuousSetValuedAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [ProperSpace F]
    {S : E → Set F}
    (hosc : ∀ x : E, Dynamics.IsOuterSemicontinuousAt S x)
    (hlb : IsLocallyBoundedSetValued S)
    (hdom : Convex ℝ (setValuedDom S))
    {A B : Set (E × F)}
    (hAB_union : setValuedGraph S = A ∪ B)
    (hA_clB : Disjoint A (closure B))
    (hclA_B : Disjoint (closure A) B)
    {x₀ x₁ : E} (hx₀ : x₀ ∈ setValuedDom S) (hx₁ : x₁ ∈ setValuedDom S)
    (hx₀A : ∀ v ∈ S x₀, (x₀, v) ∈ A)
    (hx₁B : ∃ v ∈ S x₁, (x₁, v) ∈ B) :
    ∃ xBar ∈ segment ℝ x₀ x₁,
      ¬ IsInnerSemicontinuousAt S xBar ∧ ¬ IsContinuousSetValuedAt S xBar ∧
        ∃ y₁ ∈ S xBar, ∃ y₂ ∈ S xBar, y₁ ≠ y₂ := by
  have hgr_closed : IsClosed (setValuedGraph S) :=
    forall_isOuterSemicontinuousAt_iff_isClosed_graph.1 hosc
  have hA_closed : IsClosed A := by
    rw [← closure_subset_iff_isClosed]
    intro p hp
    have hp_gr : p ∈ setValuedGraph S := by
      rw [← hgr_closed.closure_eq, hAB_union]
      exact closure_mono Set.subset_union_left hp
    rw [hAB_union] at hp_gr
    rcases hp_gr with hpA | hpB
    · exact hpA
    · exact absurd hpB (Set.disjoint_left.1 hclA_B hp)
  have hB_closed : IsClosed B := by
    rw [← closure_subset_iff_isClosed]
    intro p hp
    have hp_gr : p ∈ setValuedGraph S := by
      rw [← hgr_closed.closure_eq, hAB_union]
      exact closure_mono Set.subset_union_right hp
    rw [hAB_union] at hp_gr
    rcases hp_gr with hpA | hpB
    · exact absurd hpA (Set.disjoint_right.1 hA_clB hp)
    · exact hpB
  have hAB_disj : Disjoint A B := hA_clB.mono_right subset_closure
  let segPt : ℝ → E := fun γ ↦ (1 - γ) • x₀ + γ • x₁
  have hsegPt_cont : Continuous segPt :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hsegPt_dom : ∀ γ ∈ Set.Icc (0 : ℝ) 1, segPt γ ∈ setValuedDom S := by
    intro γ hγ
    exact hdom hx₀ hx₁ (sub_nonneg.2 hγ.2) hγ.1 (sub_add_cancel 1 γ)
  let Λ : Set ℝ :=
    {lam ∈ Set.Icc (0 : ℝ) 1 | ∀ γ ∈ Set.Icc (0 : ℝ) lam, ∀ v ∈ S (segPt γ), (segPt γ, v) ∈ A}
  have h0Λ : (0 : ℝ) ∈ Λ := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun γ hγ v hv ↦ ?_⟩
    have hγ0 : γ = 0 := le_antisymm hγ.2 hγ.1
    subst hγ0
    have hs0 : segPt 0 = x₀ := by simp [segPt]
    rw [hs0] at hv ⊢
    exact hx₀A v hv
  have hΛ_bdd : BddAbove Λ := ⟨1, fun _ h ↦ h.1.2⟩
  let lamBar : ℝ := sSup Λ
  have hlamBar_ge : 0 ≤ lamBar := le_csSup hΛ_bdd h0Λ
  have hlamBar_le : lamBar ≤ 1 := csSup_le ⟨0, h0Λ⟩ fun _ h ↦ h.1.2
  have hex_left : ∃ lamMinus : ℕ → ℝ,
      (∀ ν, lamMinus ν ∈ Λ) ∧ Tendsto lamMinus atTop (𝓝 lamBar) := by
    by_cases hmem : lamBar ∈ Λ
    · exact ⟨fun _ ↦ lamBar, fun _ ↦ hmem, tendsto_const_nhds⟩
    · have hlamBar_pos : 0 < lamBar := lt_of_le_of_ne hlamBar_ge (fun h ↦ hmem (h ▸ h0Λ))
      have hex_ν : ∀ ν : ℕ, ∃ t ∈ Λ, lamBar - 1 / ((ν : ℝ) + 1) ≤ t ∧ t ≤ lamBar := by
        intro ν
        let δ : ℝ := min (lamBar / 2) (1 / ((ν : ℝ) + 1))
        have hδ : 0 < δ := lt_min (half_pos hlamBar_pos) (by positivity)
        have hnot_ub : ¬ ∀ t ∈ Λ, t ≤ lamBar - δ := by
          intro hub
          have hle : lamBar ≤ lamBar - δ := csSup_le ⟨0, h0Λ⟩ hub
          linarith
        push Not at hnot_ub
        obtain ⟨t, htΛ, hgt⟩ := hnot_ub
        have hle_δ : δ ≤ 1 / ((ν : ℝ) + 1) := min_le_right _ _
        exact ⟨t, htΛ, by linarith, le_csSup hΛ_bdd htΛ⟩
      choose lamMinus hlamMinus_mem hlamMinus_lo hlamMinus_hi using hex_ν
      refine ⟨lamMinus, hlamMinus_mem, ?_⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        tendsto_const_nhds hlamMinus_lo hlamMinus_hi
  obtain ⟨lamMinus, hlamMinus_mem, hlamMinus_lim⟩ := hex_left
  choose y hy_mem using fun ν : ℕ ↦ hsegPt_dom (lamMinus ν) (hlamMinus_mem ν).1
  have hyA : ∀ ν : ℕ, (segPt (lamMinus ν), y ν) ∈ A := fun ν ↦
    (hlamMinus_mem ν).2 (lamMinus ν) ⟨(hlamMinus_mem ν).1.1, le_rfl⟩ (y ν) (hy_mem ν)
  have hxMinus_lim : Tendsto (fun ν ↦ segPt (lamMinus ν)) atTop (𝓝 (segPt lamBar)) :=
    (hsegPt_cont.tendsto lamBar).comp hlamMinus_lim
  have hy_bdd : Bornology.IsBounded (Set.range y) :=
    (isLocallyBoundedSetValued_iff.1 hlb) (isBounded_range_of_tendsto hxMinus_lim) hy_mem
  obtain ⟨yBar, hyBar_cl, φ, hφ_mono, hφ_lim⟩ :=
    exists_subseq_tendsto_of_isClosed_isBounded (isClosed_univ (X := F)) (fun _ ↦ trivial) hy_bdd
  have hyBarA : (segPt lamBar, yBar) ∈ A :=
    hA_closed.mem_of_tendsto
      ((hxMinus_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_lim)
      (Eventually.of_forall fun k ↦ hyA (φ k))
  have h1_not_mem : (1 : ℝ) ∉ Λ := by
    intro h1
    obtain ⟨v₁, hv₁S, hv₁B⟩ := hx₁B
    have hs1 : segPt 1 = x₁ := by simp [segPt]
    have hv₁A : (x₁, v₁) ∈ A := by
      have h := h1.2 1 ⟨zero_le_one, le_rfl⟩ v₁ (hs1.symm ▸ hv₁S)
      rwa [hs1] at h
    exact Set.disjoint_left.1 hAB_disj hv₁A hv₁B
  have hex_right : ∀ ν : ℕ, ∃ γ ∈ Set.Icc (0 : ℝ) 1,
      lamBar ≤ γ ∧ γ ≤ lamBar + 1 / ((ν : ℝ) + 1) ∧ ∃ u, (segPt γ, u) ∈ B := by
    intro ν
    let t : ℝ := min 1 (lamBar + 1 / ((ν : ℝ) + 1))
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min zero_le_one (by linarith [show (0 : ℝ) < 1 / ((ν : ℝ) + 1) by positivity]),
        min_le_left _ _⟩
    have ht_ge : lamBar ≤ t :=
      le_min hlamBar_le (by linarith [show (0 : ℝ) < 1 / ((ν : ℝ) + 1) by positivity])
    have ht_not_mem : t ∉ Λ := by
      intro htΛ
      have ht_le : t ≤ lamBar := le_csSup hΛ_bdd htΛ
      have ht_eq : t = lamBar := le_antisymm ht_le ht_ge
      have hlt : lamBar < lamBar + 1 / ((ν : ℝ) + 1) := by
        linarith [show (0 : ℝ) < 1 / ((ν : ℝ) + 1) by positivity]
      have h1_eq : (1 : ℝ) = lamBar := by
        have hmin : min 1 (lamBar + 1 / ((ν : ℝ) + 1)) = lamBar := ht_eq
        rcases min_cases 1 (lamBar + 1 / ((ν : ℝ) + 1)) with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact h1.symm.trans hmin
        · linarith
      exact h1_not_mem (h1_eq ▸ ht_eq ▸ htΛ)
    have hex_γ : ∃ γ ∈ Set.Icc (0 : ℝ) t, ∃ u ∈ S (segPt γ), (segPt γ, u) ∉ A := by
      by_contra hall
      push Not at hall
      exact ht_not_mem ⟨ht_Icc, hall⟩
    obtain ⟨γ, hγt, u, huS, hu_notA⟩ := hex_γ
    have hγ_ge : lamBar ≤ γ := by
      by_contra hlt
      push Not at hlt
      have hnot_ub : ¬ ∀ μ ∈ Λ, μ ≤ γ := by
        intro hub
        have hle : lamBar ≤ γ := csSup_le ⟨0, h0Λ⟩ hub
        linarith
      push Not at hnot_ub
      obtain ⟨μ, hμΛ, hγμ⟩ := hnot_ub
      exact hu_notA (hμΛ.2 γ ⟨hγt.1, hγμ.le⟩ u huS)
    have hu_gr : (segPt γ, u) ∈ setValuedGraph S := huS
    rw [hAB_union] at hu_gr
    have huB : (segPt γ, u) ∈ B := hu_gr.elim (fun h ↦ False.elim (hu_notA h)) id
    exact ⟨γ, ⟨hγt.1, hγt.2.trans ht_Icc.2⟩, hγ_ge, hγt.2.trans (min_le_right _ _), u, huB⟩
  choose lamPlus hlamPlus_Icc hlamPlus_lo hlamPlus_hi u huB using hex_right
  have hlamPlus_lim : Tendsto lamPlus atTop (𝓝 lamBar) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      hlamPlus_lo hlamPlus_hi
  have hxPlus_lim : Tendsto (fun ν ↦ segPt (lamPlus ν)) atTop (𝓝 (segPt lamBar)) :=
    (hsegPt_cont.tendsto lamBar).comp hlamPlus_lim
  have huS : ∀ ν : ℕ, u ν ∈ S (segPt (lamPlus ν)) := fun ν ↦ by
    have h := huB ν
    have hgr : (segPt (lamPlus ν), u ν) ∈ setValuedGraph S := by
      rw [hAB_union]
      exact Or.inr h
    exact hgr
  have hu_bdd : Bornology.IsBounded (Set.range u) :=
    (isLocallyBoundedSetValued_iff.1 hlb) (isBounded_range_of_tendsto hxPlus_lim) huS
  obtain ⟨uBar, _, ψ, hψ_mono, hψ_lim⟩ :=
    exists_subseq_tendsto_of_isClosed_isBounded (isClosed_univ (X := F)) (fun _ ↦ trivial) hu_bdd
  have huBarB : (segPt lamBar, uBar) ∈ B :=
    hB_closed.mem_of_tendsto
      ((hxPlus_lim.comp hψ_mono.tendsto_atTop).prodMk_nhds hψ_lim)
      (Eventually.of_forall fun k ↦ huB (ψ k))
  let xBar : E := segPt lamBar
  have hxBar_seg : xBar ∈ segment ℝ x₀ x₁ := by
    rw [segment_eq_image']
    refine ⟨lamBar, ⟨hlamBar_ge, hlamBar_le⟩, ?_⟩
    simp only [xBar, segPt, sub_smul, one_smul, smul_sub]
    abel
  have hyBarS : yBar ∈ S xBar := by
    have hgr : (xBar, yBar) ∈ setValuedGraph S := by
      rw [hAB_union]
      exact Or.inl hyBarA
    exact hgr
  have huBarS : uBar ∈ S xBar := by
    have hgr : (xBar, uBar) ∈ setValuedGraph S := by
      rw [hAB_union]
      exact Or.inr huBarB
    exact hgr
  have hne_yu : yBar ≠ uBar := fun h ↦
    Set.disjoint_left.1 hAB_disj hyBarA (h ▸ huBarB)
  have hnot_isc : ¬ IsInnerSemicontinuousAt S xBar := by
    intro hisc
    have hu_liminf := hisc huBarS
    rw [mem_setValuedLiminf_iff] at hu_liminf
    obtain ⟨N, w, hN_ev, hw_mem, hw_lim⟩ :=
      hu_liminf (fun ν ↦ segPt (lamMinus ν)) hxMinus_lim
    rw [eventually_atTop] at hN_ev
    obtain ⟨K, hK⟩ := hN_ev
    have hwA : ∀ k : ℕ, (segPt (lamMinus (k + K)), w (k + K)) ∈ A := fun k ↦
      (hlamMinus_mem (k + K)).2 (lamMinus (k + K))
        ⟨(hlamMinus_mem (k + K)).1.1, le_rfl⟩ (w (k + K))
        (hw_mem (k + K) (hK (k + K) (Nat.le_add_left K k)))
    have huBarA : (xBar, uBar) ∈ A :=
      hA_closed.mem_of_tendsto
        ((hxMinus_lim.comp (tendsto_add_atTop_nat K)).prodMk_nhds
          (hw_lim.comp (tendsto_add_atTop_nat K)))
        (Eventually.of_forall hwA)
    exact Set.disjoint_left.1 hAB_disj huBarA huBarB
  have hnot_cont : ¬ IsContinuousSetValuedAt S xBar := fun hc ↦ hnot_isc hc.2
  exact ⟨xBar, hxBar_seg, hnot_isc, hnot_cont, yBar, hyBarS, uBar, huBarS, hne_yu⟩

/-- **Discontinuity and multivaluedness from separated graph partition** (Theorem 3.1): if
`S : E → Set F` is everywhere outer semicontinuous, locally bounded, has convex domain, and
`setValuedGraph S = A ∪ B` for nonempty sets `A, B` with `A ∩ closure B = ∅`, `closure A ∩ B = ∅`,
and `∃ x₀ ∈ setValuedDom S, ∀ v ∈ S x₀, (x₀, v) ∈ A`, then there exists `xBar : E` where `S` is
not inner semicontinuous (hence not continuous) and is multivalued. -/
theorem exists_not_isContinuousSetValuedAt_of_graph_partition {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [ProperSpace F]
    {S : E → Set F}
    (hosc : ∀ x : E, Dynamics.IsOuterSemicontinuousAt S x)
    (hlb : IsLocallyBoundedSetValued S)
    (hdom : Convex ℝ (setValuedDom S))
    {A B : Set (E × F)} (hB_ne : B.Nonempty)
    (hAB_union : setValuedGraph S = A ∪ B)
    (hA_clB : Disjoint A (closure B))
    (hclA_B : Disjoint (closure A) B)
    {x₀ : E} (hx₀ : x₀ ∈ setValuedDom S)
    (hx₀A : ∀ v ∈ S x₀, (x₀, v) ∈ A) :
    ∃ xBar : E,
      ¬ IsInnerSemicontinuousAt S xBar ∧ ¬ IsContinuousSetValuedAt S xBar ∧
        ∃ y₁ ∈ S xBar, ∃ y₂ ∈ S xBar, y₁ ≠ y₂ := by
  obtain ⟨⟨x₁, v₁⟩, hv₁B⟩ := hB_ne
  have hv₁_gr : (x₁, v₁) ∈ setValuedGraph S := by
    rw [hAB_union]
    exact Or.inr hv₁B
  obtain ⟨xBar, _, hnot_isc, hnot_cont, y₁, hy₁, y₂, hy₂, hne⟩ :=
    exists_mem_segment_not_isContinuousSetValuedAt hosc hlb hdom hAB_union hA_clB hclA_B
      hx₀ ⟨v₁, hv₁_gr⟩ hx₀A ⟨v₁, hv₁_gr, hv₁B⟩
  exact ⟨xBar, hnot_isc, hnot_cont, y₁, hy₁, y₂, hy₂, hne⟩

end SetValuedContinuity

/-! ### The Rockafellar–Wets Function and Critical Sequences -/

section RockafellarWetsFunction

/-- The Rockafellar–Wets function `f(x) = |x| (1 + sin(1 / x))` for `x ≠ 0` and `f(0) = 0`
(Equation `(1)`). -/
noncomputable def rockafellarWetsFun (x : ℝ) : ℝ :=
  if x = 0 then 0 else |x| * (1 + Real.sin (1 / x))

/-- Value of `rockafellarWetsFun` at `0`. -/
@[simp] theorem rockafellarWetsFun_zero : rockafellarWetsFun 0 = 0 := by
  simp [rockafellarWetsFun]

/-- Evaluation of `rockafellarWetsFun` away from `0`. -/
theorem rockafellarWetsFun_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    rockafellarWetsFun x = |x| * (1 + Real.sin (1 / x)) := by
  simp [rockafellarWetsFun, hx]

/-- `rockafellarWetsFun` is everywhere nonnegative. -/
theorem rockafellarWetsFun_nonneg (x : ℝ) : 0 ≤ rockafellarWetsFun x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [rockafellarWetsFun_of_ne_zero hx]
    have hsin : -1 ≤ Real.sin (1 / x) := Real.neg_one_le_sin (1 / x)
    exact mul_nonneg (abs_nonneg x) (by linarith)

/-- `rockafellarWetsFun` is continuous on `ℝ`. -/
theorem continuous_rockafellarWetsFun : Continuous rockafellarWetsFun := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun y hy ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hy
    rw [rockafellarWetsFun_zero, Real.dist_eq, sub_zero]
    by_cases hy0 : y = 0
    · subst hy0; simpa using hε
    · rw [rockafellarWetsFun_of_ne_zero hy0, abs_mul, abs_abs]
      have hsin_le : |1 + Real.sin (1 / y)| ≤ 2 := by
        have h1 := Real.neg_one_le_sin (1 / y)
        have h2 := Real.sin_le_one (1 / y)
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      calc |y| * |1 + Real.sin (1 / y)| ≤ |y| * 2 :=
            mul_le_mul_of_nonneg_left hsin_le (abs_nonneg y)
        _ < (ε / 2) * 2 := mul_lt_mul_of_pos_right hy two_pos
        _ = ε := div_mul_cancel₀ ε two_ne_zero
  · have hev : rockafellarWetsFun =ᶠ[𝓝 x] fun y ↦ |y| * (1 + Real.sin (1 / y)) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact rockafellarWetsFun_of_ne_zero hy
    refine ContinuousAt.congr ?_ hev.symm
    exact continuous_abs.continuousAt.mul
      (continuousAt_const.add (Real.continuous_sin.continuousAt.comp
        (continuousAt_const.div continuousAt_id hx)))

/-- The sequence `ℓ_n = 2 / (π (4n + 3))` where `rockafellarWetsFun` vanishes (Lemma 3.3). -/
@[expose] noncomputable def ellSeq (n : ℕ) : ℝ :=
  2 / (Real.pi * (4 * (n : ℝ) + 3))

/-- Definitional unfolding of `ellSeq`. -/
theorem ellSeq_def (n : ℕ) : ellSeq n = 2 / (Real.pi * (4 * (n : ℝ) + 3)) := rfl

/-- The sequence `m_n = 2 / (π (4n + 1))` of local maxima of `rockafellarWetsFun` (Lemma 3.3). -/
@[expose] noncomputable def mSeq (n : ℕ) : ℝ :=
  2 / (Real.pi * (4 * (n : ℝ) + 1))

/-- Definitional unfolding of `mSeq`. -/
theorem mSeq_def (n : ℕ) : mSeq n = 2 / (Real.pi * (4 * (n : ℝ) + 1)) := rfl

/-- Positivity of `ellSeq n`. -/
theorem ellSeq_pos (n : ℕ) : 0 < ellSeq n := by
  dsimp [ellSeq]
  positivity

/-- Positivity of `mSeq n`. -/
theorem mSeq_pos (n : ℕ) : 0 < mSeq n := by
  dsimp [mSeq]
  positivity

/-- `ellSeq` converges to `0` as `n → ∞` (Lemma 3.3(i)). -/
theorem tendsto_ellSeq_atTop : Tendsto ellSeq atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ (ellSeq_pos n).le) (fun n ↦ ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  dsimp [ellSeq]
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hden : 2 * ((n : ℝ) + 1) ≤ Real.pi * (4 * (n : ℝ) + 3) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- `mSeq` converges to `0` as `n → ∞` (Lemma 3.3(i)). -/
theorem tendsto_mSeq_atTop : Tendsto mSeq atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ (mSeq_pos n).le) (fun n ↦ ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  dsimp [mSeq]
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hden : 2 * ((n : ℝ) + 1) ≤ Real.pi * (4 * (n : ℝ) + 1) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma sin_one_div_ellSeq (n : ℕ) : Real.sin (1 / ellSeq n) = -1 := by
  have harg : 1 / ellSeq n = 3 * Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by
    dsimp [ellSeq]
    field_simp [Real.pi_ne_zero]
    ring
  have h3 : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
  rw [harg, Real.sin_add_nat_mul_two_pi, h3, add_comm Real.pi, Real.sin_add_pi,
    Real.sin_pi_div_two]

private lemma sin_one_div_mSeq (n : ℕ) : Real.sin (1 / mSeq n) = 1 := by
  have harg : 1 / mSeq n = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by
    dsimp [mSeq]
    field_simp [Real.pi_ne_zero]
    ring
  rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

/-- `rockafellarWetsFun` vanishes at every `ellSeq n` (Lemma 3.3(ii)). -/
@[simp] theorem rockafellarWetsFun_ellSeq (n : ℕ) : rockafellarWetsFun (ellSeq n) = 0 := by
  rw [rockafellarWetsFun_of_ne_zero (ellSeq_pos n).ne', sin_one_div_ellSeq]
  ring

/-- `rockafellarWetsFun` takes value `2 * mSeq n` at every `mSeq n` (Lemma 3.3(iii)). -/
@[simp] theorem rockafellarWetsFun_mSeq (n : ℕ) :
    rockafellarWetsFun (mSeq n) = 2 * mSeq n := by
  rw [rockafellarWetsFun_of_ne_zero (mSeq_pos n).ne', abs_of_pos (mSeq_pos n), sin_one_div_mSeq]
  ring

/-- At every `ellSeq n`, the proximal mapping of `rockafellarWetsFun` is the singleton
`{ellSeq n}` (Lemma 3.3(iv)). -/
@[simp] theorem moreauYosidaResolvent_rockafellarWetsFun_ellSeq {τ : ℝ≥0} (hτ : 0 < τ) (n : ℕ) :
    TauCeti.moreauYosidaResolvent (fun z ↦ (rockafellarWetsFun z : EReal)) τ (ellSeq n) =
      {ellSeq n} := by
  rw [Set.eq_singleton_iff_unique_mem]
  have hτ_pos : (0 : ℝ) < 2 * (τ : ℝ) := by have := NNReal.coe_pos.2 hτ; positivity
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [mem_moreauYosidaResolvent_coe_real_iff hτ]
    intro z
    rw [rockafellarWetsFun_ellSeq, sub_self]
    norm_num
    exact add_nonneg (rockafellarWetsFun_nonneg z) (div_nonneg (sq_nonneg _) hτ_pos.le)
  · have hopt := (mem_moreauYosidaResolvent_coe_real_iff hτ).1 hy (ellSeq n)
    rw [rockafellarWetsFun_ellSeq, sub_self] at hopt
    norm_num at hopt
    have hsq_nonpos : (ellSeq n - y) ^ 2 / (2 * (τ : ℝ)) ≤ 0 := by
      linarith [rockafellarWetsFun_nonneg y]
    have hsq0 : (ellSeq n - y) ^ 2 = 0 :=
      le_antisymm ((div_nonpos_iff.1 hsq_nonpos).resolve_left (fun h ↦ by linarith)).1
        (sq_nonneg _)
    exact (sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0)).symm

/-- `ellSeq` is strictly decreasing (Lemma 3.4). -/
theorem strictAnti_ellSeq : StrictAnti ellSeq := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  dsimp [ellSeq]
  refine div_lt_div_of_pos_left two_pos (by positivity) ?_
  push_cast
  nlinarith [Real.pi_pos]

/-- Strict interlacing `ℓ_n < m_n < ℓ_{n - 1}` for all `n ≠ 0` (Lemma 3.5). -/
theorem ellSeq_lt_mSeq_lt_ellSeq_sub_one {n : ℕ} (hn : n ≠ 0) :
    ellSeq n < mSeq n ∧ mSeq n < ellSeq (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  change ellSeq (k + 1) < mSeq (k + 1) ∧ mSeq (k + 1) < ellSeq k
  dsimp [ellSeq, mSeq]
  refine ⟨div_lt_div_of_pos_left two_pos (by positivity) ?_,
    div_lt_div_of_pos_left two_pos (by positivity) ?_⟩
  · push_cast
    nlinarith [Real.pi_pos]
  · push_cast
    nlinarith [Real.pi_pos]

/-- Index recovery at a node `x = ℓ_n` (Lemma 3.6, first part). -/
theorem eq_sub_three_mul_pi_div_of_eq_ellSeq {n : ℕ} {x : ℝ} (hx : x = ellSeq n) :
    (n : ℝ) = (2 - 3 * Real.pi * x) / (4 * Real.pi * x) := by
  subst hx
  dsimp [ellSeq]
  field_simp [Real.pi_ne_zero]
  ring

/-- Floor index recovery on an open interval `(ℓ_{n + 1}, ℓ_n)` (Lemma 3.6, second part). -/
theorem floor_sub_three_mul_pi_div_eq_of_mem_Ioo {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (ellSeq (n + 1)) (ellSeq n)) :
    ⌊(2 - 3 * Real.pi * x) / (4 * Real.pi * x)⌋ = (n : ℤ) := by
  have hx_pos : 0 < x := (ellSeq_pos (n + 1)).trans hx.1
  have hden_pos : 0 < 4 * Real.pi * x := by positivity
  have hlo : (n : ℝ) ≤ (2 - 3 * Real.pi * x) / (4 * Real.pi * x) := by
    rw [le_div_iff₀ hden_pos]
    have hlt := hx.2
    dsimp [ellSeq] at hlt
    rw [lt_div_iff₀ (by positivity)] at hlt
    nlinarith
  have hhi : (2 - 3 * Real.pi * x) / (4 * Real.pi * x) < (n : ℝ) + 1 := by
    rw [div_lt_iff₀ hden_pos]
    have hlt := hx.1
    dsimp [ellSeq] at hlt
    rw [div_lt_iff₀ (by positivity)] at hlt
    push_cast at hlt
    nlinarith
  exact Int.floor_eq_iff.2 ⟨hlo, hhi⟩

/-- **Existence of range gaps in the proximal mapping** (Lemma 3.7): for every `τ > 0`, there
exists `N : ℕ` such that `mSeq n` does not belong to the range of `P_τ f` for any `n > N`. -/
theorem exists_notMem_range_moreauYosidaResolvent_mSeq {τ : ℝ≥0} (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ n > N, ∀ x : ℝ,
      mSeq n ∉ TauCeti.moreauYosidaResolvent (fun z ↦ (rockafellarWetsFun z : EReal)) τ x := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  obtain ⟨N, hN_ell, hN_five⟩ :=
    ((tendsto_ellSeq_atTop.eventually
        (Iio_mem_nhds (by positivity : (0 : ℝ) < 8 * (τ : ℝ) / 5))).and
      (eventually_ge_atTop 5)).exists
  have hN5 : 5 ≤ N := hN_five
  refine ⟨N, fun k hk x hm_mem ↦ ?_⟩
  have hk_ne : k ≠ 0 := by omega
  have hmono := isMonotoneSetValued_moreauYosidaResolvent
    (φ := fun z ↦ (rockafellarWetsFun z : EReal))
    ⟨fun z ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩ hτ
  rcases le_or_gt x (ellSeq k) with hx_le | hx_gt
  · have h_ell_mem : ellSeq k ∈
        TauCeti.moreauYosidaResolvent (fun z ↦ (rockafellarWetsFun z : EReal)) τ (ellSeq k) := by
      rw [moreauYosidaResolvent_rockafellarWetsFun_ellSeq hτ k]
      exact Set.mem_singleton _
    have h1 : 0 ≤ (ellSeq k - mSeq k) * (ellSeq k - x) := by
      simpa [inner, mul_comm] using hmono (x₀ := x) (x₁ := ellSeq k) hm_mem h_ell_mem
    have hlt_m : ellSeq k < mSeq k := (ellSeq_lt_mSeq_lt_ellSeq_sub_one hk_ne).1
    rcases eq_or_lt_of_le hx_le with rfl | hx_lt
    · rw [moreauYosidaResolvent_rockafellarWetsFun_ellSeq hτ k, Set.mem_singleton_iff] at hm_mem
      linarith
    · nlinarith
  · rcases le_or_gt (ellSeq (k - 1)) x with hx_ge | hx_lt
    · have h_ell_mem : ellSeq (k - 1) ∈
          TauCeti.moreauYosidaResolvent (fun z ↦ (rockafellarWetsFun z : EReal)) τ
            (ellSeq (k - 1)) := by
        rw [moreauYosidaResolvent_rockafellarWetsFun_ellSeq hτ (k - 1)]
        exact Set.mem_singleton _
      have h1 : 0 ≤ (mSeq k - ellSeq (k - 1)) * (x - ellSeq (k - 1)) := by
        simpa [inner, mul_comm] using hmono (x₀ := ellSeq (k - 1)) (x₁ := x) h_ell_mem hm_mem
      have hlt_m : mSeq k < ellSeq (k - 1) := (ellSeq_lt_mSeq_lt_ellSeq_sub_one hk_ne).2
      rcases eq_or_lt_of_le hx_ge with rfl | hx_gt'
      · rw [moreauYosidaResolvent_rockafellarWetsFun_ellSeq hτ (k - 1),
          Set.mem_singleton_iff] at hm_mem
        linarith
      · nlinarith
    · have hx_pos : 0 < x := (ellSeq_pos k).trans hx_gt
      have hNk : N < k := hk
      have hx_lt_N : x < ellSeq N :=
        hx_lt.trans_le (strictAnti_ellSeq.antitone (by omega : N ≤ k - 1))
      have hx_lt_0 : x < ellSeq 0 := hx_lt_N.trans_le (strictAnti_ellSeq.antitone (Nat.zero_le N))
      have hpi_x : 0 < 2 - 3 * Real.pi * x := by
        dsimp [ellSeq] at hx_lt_0
        rw [lt_div_iff₀ (by positivity)] at hx_lt_0
        norm_num at hx_lt_0
        linarith
      have hsucc : (k - 1) + 1 = k := Nat.sub_add_cancel (by omega)
      have hfloor : ⌊(2 - 3 * Real.pi * x) / (4 * Real.pi * x)⌋ = ((k - 1 : ℕ) : ℤ) :=
        floor_sub_three_mul_pi_div_eq_of_mem_Ioo ⟨hsucc.symm ▸ hx_gt, hx_lt⟩
      have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (2 - 3 * Real.pi * x) / (4 * Real.pi * x) := by
        have hfl := Int.floor_le ((2 - 3 * Real.pi * x) / (4 * Real.pi * x))
        rw [hfloor] at hfl
        exact_mod_cast hfl
      have hk1_ge5 : (5 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ k - 1)
      have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hsucc.symm
      have hm_ge1 : 2 / (5 * Real.pi * ((k - 1 : ℕ) : ℝ)) ≤ mSeq k := by
        dsimp [mSeq]
        refine div_le_div_of_nonneg_left two_pos.le (by positivity) ?_
        rw [hk_eq]
        nlinarith [Real.pi_pos]
      have hm_ge2 :
          2 / (5 * Real.pi * ((2 - 3 * Real.pi * x) / (4 * Real.pi * x))) ≤ mSeq k := by
        refine le_trans ?_ hm_ge1
        exact div_le_div_of_nonneg_left two_pos.le (by positivity)
          (mul_le_mul_of_nonneg_left hk1_le (by positivity))
      have hm_eq_frac :
          2 / (5 * Real.pi * ((2 - 3 * Real.pi * x) / (4 * Real.pi * x))) =
            8 * x / (5 * (2 - 3 * Real.pi * x)) := by
        field_simp [Real.pi_ne_zero, hpi_x.ne']
        ring
      have hm_gt_four_fifths : 4 / 5 * x < mSeq k := by
        have h1 : (4 * x) / 5 < 8 * x / (5 * (2 - 3 * Real.pi * x)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_pos, sq_pos_of_pos hx_pos]
        linarith [hm_eq_frac ▸ hm_ge2]
      have hx_sq_lt : x ^ 2 / (2 * (τ : ℝ)) < 4 / 5 * x := by
        rw [div_lt_iff₀ (by positivity)]
        have hx_bd : x < 8 * (τ : ℝ) / 5 := hx_lt_N.trans hN_ell
        nlinarith
      have hopt := (mem_moreauYosidaResolvent_coe_real_iff hτ).1 hm_mem 0
      rw [rockafellarWetsFun_zero, rockafellarWetsFun_mSeq] at hopt
      simp only [sub_zero, zero_add] at hopt
      have hsq_nn : 0 ≤ (x - mSeq k) ^ 2 / (2 * (τ : ℝ)) := div_nonneg (sq_nonneg _) (by positivity)
      linarith [mSeq_pos k]

/-- **Discontinuity and multivaluedness of the proximal mapping of the Rockafellar–Wets
function** (Theorem 3.8): for any `τ > 0` and any neighborhood `O ∈ 𝓝 (0 : ℝ)`, there exists
`xBar ∈ O` at which `P_τ f` is not continuous (failing inner semicontinuity) and is
multivalued. -/
theorem exists_not_isContinuousSetValuedAt_moreauYosidaResolvent_rockafellarWetsFun
    {τ : ℝ≥0} (hτ : 0 < τ) {O : Set ℝ} (hO : O ∈ 𝓝 (0 : ℝ)) :
    ∃ xBar ∈ O,
      ¬ IsContinuousSetValuedAt
          (TauCeti.moreauYosidaResolvent (fun z ↦ (rockafellarWetsFun z : EReal)) τ) xBar ∧
        ∃ y₁ ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (rockafellarWetsFun z : EReal)) τ xBar,
          ∃ y₂ ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (rockafellarWetsFun z : EReal)) τ xBar,
            y₁ ≠ y₂ := by
  obtain ⟨δ, hδ, hball_O⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨N, hN_gap⟩ := exists_notMem_range_moreauYosidaResolvent_mSeq hτ
  obtain ⟨n, hn_gt, hn_ell⟩ :=
    ((eventually_gt_atTop N).and
      ((tendsto_ellSeq_atTop.comp (tendsto_sub_atTop_nat 1)).eventually
        (Iio_mem_nhds hδ))).exists
  let P : ℝ → Set ℝ :=
    TauCeti.moreauYosidaResolvent (fun z ↦ (rockafellarWetsFun z : EReal)) τ
  let A : Set (ℝ × ℝ) := {p | p.2 ∈ P p.1 ∧ mSeq n < p.2}
  let B : Set (ℝ × ℝ) := {p | p.2 ∈ P p.1 ∧ p.2 < mSeq n}
  have hAB_union : setValuedGraph P = A ∪ B := by
    ext ⟨x, v⟩
    simp only [mem_setValuedGraph_iff, Set.mem_union, Set.mem_ofPred_eq, A, B]
    refine ⟨fun hv ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases lt_trichotomy v (mSeq n) with hlt | rfl | hgt
    · exact Or.inr ⟨hv, hlt⟩
    · exact False.elim (hN_gap n hn_gt x hv)
    · exact Or.inl ⟨hv, hgt⟩
  have hclA_sub : closure A ⊆ {p : ℝ × ℝ | mSeq n ≤ p.2} :=
    (isClosed_le continuous_const continuous_snd).closure_subset_iff.2 fun _ h ↦ h.2.le
  have hclB_sub : closure B ⊆ {p : ℝ × ℝ | p.2 ≤ mSeq n} :=
    (isClosed_le continuous_snd continuous_const).closure_subset_iff.2 fun _ h ↦ h.2.le
  have hA_clB : Disjoint A (closure B) :=
    Set.disjoint_left.2 fun _ hA hclB ↦ not_lt_of_ge (hclB_sub hclB) hA.2
  have hclA_B : Disjoint (closure A) B :=
    Set.disjoint_left.2 fun _ hclA hB ↦ not_lt_of_ge (hclA_sub hclA) hB.2
  have hdom : Convex ℝ (setValuedDom P) := by
    have huniv : setValuedDom P = Set.univ := by
      ext x
      simp only [mem_setValuedDom_iff, Set.mem_univ, iff_true]
      exact moreauYosidaResolvent_nonempty_of_bddBelow continuous_rockafellarWetsFun
        rockafellarWetsFun_nonneg τ x
    rw [huniv]
    exact convex_univ
  have hn_ne : n ≠ 0 := by omega
  have h_interlace := ellSeq_lt_mSeq_lt_ellSeq_sub_one hn_ne
  have hP_prev : P (ellSeq (n - 1)) = {ellSeq (n - 1)} :=
    moreauYosidaResolvent_rockafellarWetsFun_ellSeq hτ (n - 1)
  have hP_curr : P (ellSeq n) = {ellSeq n} :=
    moreauYosidaResolvent_rockafellarWetsFun_ellSeq hτ n
  obtain ⟨xBar, hxBar_seg, _, hnot_cont, y₁, hy₁, y₂, hy₂, hne⟩ :=
    exists_mem_segment_not_isContinuousSetValuedAt
      (x₀ := ellSeq (n - 1)) (x₁ := ellSeq n)
      (isOuterSemicontinuousAt_moreauYosidaResolvent continuous_rockafellarWetsFun hτ)
      (isLocallyBoundedSetValued_moreauYosidaResolvent rockafellarWetsFun_nonneg hτ)
      hdom hAB_union hA_clB hclA_B
      ⟨ellSeq (n - 1), by
        change ellSeq (n - 1) ∈ P (ellSeq (n - 1))
        rw [hP_prev]; exact Set.mem_singleton _⟩
      ⟨ellSeq n, by
        change ellSeq n ∈ P (ellSeq n)
        rw [hP_curr]; exact Set.mem_singleton _⟩
      (fun v hv ↦ by
        change v ∈ P (ellSeq (n - 1)) at hv
        rw [hP_prev, Set.mem_singleton_iff] at hv
        subst hv
        exact ⟨by
          change ellSeq (n - 1) ∈ P (ellSeq (n - 1))
          rw [hP_prev]; exact Set.mem_singleton _, h_interlace.2⟩)
      ⟨ellSeq n, by
        change ellSeq n ∈ P (ellSeq n)
        rw [hP_curr]; exact Set.mem_singleton _,
        by
          change ellSeq n ∈ P (ellSeq n)
          rw [hP_curr]; exact Set.mem_singleton _, h_interlace.1⟩
  have hxBar_ball : xBar ∈ Metric.ball (0 : ℝ) δ := by
    rw [segment_eq_image'] at hxBar_seg
    obtain ⟨γ, hγ, rfl⟩ := hxBar_seg
    have h0_lt : 0 < ellSeq n := ellSeq_pos n
    have h_lt : ellSeq n < ellSeq (n - 1) := h_interlace.1.trans h_interlace.2
    have hn_ell' : ellSeq (n - 1) < δ := hn_ell
    simp only [smul_eq_mul]
    have hnonneg : 0 ≤ ellSeq (n - 1) + γ * (ellSeq n - ellSeq (n - 1)) := by
      nlinarith [hγ.1, hγ.2]
    have hlt_δ : ellSeq (n - 1) + γ * (ellSeq n - ellSeq (n - 1)) < δ := by
      nlinarith [hγ.1, hγ.2, hn_ell']
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact hlt_δ
  exact ⟨xBar, hball_O hxBar_ball, hnot_cont, y₁, hy₁, y₂, hy₂, hne⟩

/-- **Failure of local Lipschitz continuity of the proximal mapping of the Rockafellar–Wets
function** (Theorem 3.8, consequence): for every `τ > 0` and every `ε > 0`, `P_τ f` is not
Lipschitz continuous on `Metric.ball 0 ε`. -/
theorem not_isLipschitzSetValuedOn_moreauYosidaResolvent_rockafellarWetsFun
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ} (hε : 0 < ε) :
    ¬ IsLipschitzSetValuedOn
        (TauCeti.moreauYosidaResolvent (fun z ↦ (rockafellarWetsFun z : EReal)) τ)
        (Metric.ball (0 : ℝ) ε) := by
  intro hlip
  obtain ⟨xBar, hxBar_ball, _, y₁, hy₁, y₂, hy₂, hne⟩ :=
    exists_not_isContinuousSetValuedAt_moreauYosidaResolvent_rockafellarWetsFun hτ
      (Metric.ball_mem_nhds (0 : ℝ) hε)
  let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  have hemb_dist : ∀ a b : ℝ, dist (emb a) (emb b) = |a - b| := fun a b ↦ by
    rw [PiLp.dist_eq_of_L2]
    simp [emb, Real.dist_eq, Real.sqrt_sq_eq_abs]
  have hemb_norm : ∀ a b : ℝ, ‖emb a - emb b‖ = |a - b| := fun a b ↦ by
    rw [← dist_eq_norm, hemb_dist]
  let S₁ : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := fun x ↦
    emb '' TauCeti.moreauYosidaResolvent (fun z ↦ (rockafellarWetsFun z : EReal)) τ (x.ofLp 0)
  have hlip_eucl : IsLipschitzSetValuedOn S₁ (Metric.ball (emb 0) ε) := by
    rcases hlip with ⟨hne_bd, κ, hκ, hlip_bd⟩
    refine ⟨fun x hx ↦ ?_, κ, hκ, fun x hx x' hx' y hy ↦ ?_⟩
    · have hx0 : x.ofLp 0 ∈ Metric.ball (0 : ℝ) ε := by
        have h1 : dist x (emb 0) < ε := Metric.mem_ball.1 hx
        have hx_eq : x = emb (x.ofLp 0) := by ext i; fin_cases i; rfl
        rw [hx_eq, hemb_dist] at h1
        simpa [Metric.mem_ball, Real.dist_eq] using h1
      obtain ⟨y₀, hy₀⟩ := (hne_bd (x.ofLp 0) hx0).1
      refine ⟨⟨emb y₀, y₀, hy₀, rfl⟩, ?_⟩
      let e : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
        { toFun := emb
          invFun := fun z ↦ z.ofLp 0
          left_inv := fun _ ↦ rfl
          right_inv := fun z ↦ by ext i; fin_cases i; rfl
          continuous_toFun := continuous_iff_continuousAt.2 fun a ↦
            Metric.continuousAt_iff.2 fun r hr ↦ ⟨r, hr, fun b hb ↦ by
              rw [hemb_dist]
              simpa [Real.dist_eq] using hb⟩
          continuous_invFun := continuous_iff_continuousAt.2 fun a ↦
            Metric.continuousAt_iff.2 fun r hr ↦ ⟨r, hr, fun b hb ↦ by
              have ha : a = emb (a.ofLp 0) := by ext i; fin_cases i; rfl
              have hb' : b = emb (b.ofLp 0) := by ext i; fin_cases i; rfl
              rw [ha, hb', hemb_dist] at hb
              simpa [Real.dist_eq] using hb⟩ }
      exact e.isClosedEmbedding.isClosedMap _ (hne_bd (x.ofLp 0) hx0).2
    · have hx0 : x.ofLp 0 ∈ Metric.ball (0 : ℝ) ε := by
        have h1 : dist x (emb 0) < ε := Metric.mem_ball.1 hx
        have hx_eq : x = emb (x.ofLp 0) := by ext i; fin_cases i; rfl
        rw [hx_eq, hemb_dist] at h1
        simpa [Metric.mem_ball, Real.dist_eq] using h1
      have hx'0 : x'.ofLp 0 ∈ Metric.ball (0 : ℝ) ε := by
        have h1 : dist x' (emb 0) < ε := Metric.mem_ball.1 hx'
        have hx'_eq : x' = emb (x'.ofLp 0) := by ext i; fin_cases i; rfl
        rw [hx'_eq, hemb_dist] at h1
        simpa [Metric.mem_ball, Real.dist_eq] using h1
      rcases hy with ⟨v', hv', rfl⟩
      obtain ⟨v, hv, d, hd, hvd⟩ := hlip_bd (x.ofLp 0) hx0 (x'.ofLp 0) hx'0 hv'
      refine Set.mem_add.2 ⟨emb v, ⟨v, hv, rfl⟩, emb d, ?_, ?_⟩
      · rcases Set.mem_smul_set.1 hd with ⟨u, hu, rfl⟩
        have hx_eq : x = emb (x.ofLp 0) := by ext i; fin_cases i; rfl
        have hx'_eq : x' = emb (x'.ofLp 0) := by ext i; fin_cases i; rfl
        have hnorm_eq : ‖x' - x‖ = |x'.ofLp 0 - x.ofLp 0| := by
          conv_lhs => rw [hx'_eq, hx_eq]
          exact hemb_norm _ _
        have hemb0 : (0 : EuclideanSpace ℝ (Fin 1)) = emb 0 := by ext i; rfl
        rw [hnorm_eq]
        refine ⟨emb u, ?_, ?_⟩
        · rw [Metric.mem_ball, hemb0, hemb_dist, sub_zero]
          simpa [Metric.mem_ball, Real.dist_eq] using hu
        · ext i; rfl
      · ext i
        change v + d = v'
        exact hvd
  have hmono_eucl : IsMonotoneSetValued S₁ := by
    have hmono := isMonotoneSetValued_moreauYosidaResolvent
      (φ := fun z ↦ (rockafellarWetsFun z : EReal))
      ⟨fun z ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩ hτ
    rintro x₀ x₁ _ _ ⟨v₀, hv₀, rfl⟩ ⟨v₁, hv₁, rfl⟩
    have h1 : 0 ≤ (v₁ - v₀) * (x₁.ofLp 0 - x₀.ofLp 0) := by
      simpa [inner, mul_comm] using hmono (x₀ := x₀.ofLp 0) (x₁ := x₁.ofLp 0) hv₀ hv₁
    simp only [emb, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one,
      WithLp.ofLp_sub, Pi.sub_apply, star_trivial]
    linarith
  have hxBar_eucl : emb xBar ∈ Metric.ball (emb 0) ε := by
    rw [Metric.mem_ball, hemb_dist, sub_zero]
    simpa [Metric.mem_ball, Real.dist_eq] using hxBar_ball
  obtain ⟨_, _, huniq⟩ :=
    exists_unique_mem_of_isMonotone_of_isLipschitzOn hmono_eucl hlip_eucl hxBar_eucl
  have heq1 : emb y₁ = emb y₂ :=
    (huniq (emb y₁) ⟨y₁, hy₁, rfl⟩).trans (huniq (emb y₂) ⟨y₂, hy₂, rfl⟩).symm
  exact hne (congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) heq1)

end RockafellarWetsFunction

end Papers.arxiv_2609_23279
