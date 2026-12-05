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
public import Papers.arxiv_2608_13086.OptVietoris
public import Papers.arxiv_2608_13086.Basic
public import PaperLib.Topology.Hyperspace.Hausdorff
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.OrderClosed

/-!
# Examples of $CT_4$-Spaces and the Closure Property

This module formalizes Section 3a of Yang and Wu ("Axioms of Continuous Separation", §3):
finite $T_1$-spaces are $CT_4$, the metric closure property (`HasClosureProperty`, CP), the
homeomorphism `VietorisCloseds X ≃ₜ Metric.BoundedCloseds X` on compact metric spaces, the theorem
that every compact metric space with CP is $CT_4$ (`compact metric cp`), the theorem that every
compact convex subset of a Hilbert space has CP and is $CT_4$ (`compact convex cp`), and the
contrasting unit interval and broken-segment examples.

## Main declarations

- `Papers.arxiv_2608_13086.ct4Space_of_finite`: every finite $T_1$-space is $CT_4$.
- `Papers.arxiv_2608_13086.HasClosureProperty`: the metric closure property (CP).
- `Papers.arxiv_2608_13086.vietorisClosedsHomeomorphBoundedCloseds`: homeomorphism
  $\mathrm{Cld}(X) \simeqₜ \mathrm{BC}(X)$ for compact metric spaces $X$.
- `Papers.arxiv_2608_13086.ct4Space_of_compact_metric_hasClosureProperty`: `compact metric cp`.
- `Papers.arxiv_2608_13086.hasClosureProperty_of_compact_convex_hilbert`,
  `Papers.arxiv_2608_13086.ct4Space_of_compact_convex_hilbert`: `compact convex cp`.
- `Papers.arxiv_2608_13086.unitInterval_hasClosureProperty`,
  `Papers.arxiv_2608_13086.triangleBrokenSegment`,
  `Papers.arxiv_2608_13086.nonempty_homeomorph_triangleBrokenSegment_unitInterval`,
  `Papers.arxiv_2608_13086.not_hasClosureProperty_triangleBrokenSegment`: $[0, 1]$ vs. broken arc.

## Source correspondence

- `Axioms-of-contiuous-separation_2.tex` (`arXiv:2608.13086`):
  - §3 (L332): `ct4Space_of_finite`.
  - §3 Definition & Example (L336–348): `HasClosureProperty`, `unitInterval_hasClosureProperty`,
    `triangleBrokenSegment`, `nonempty_homeomorph_triangleBrokenSegment_unitInterval`,
    `not_hasClosureProperty_triangleBrokenSegment`.
  - Theorem `compact metric cp` (L351–466): `ct4Space_of_compact_metric_hasClosureProperty`.
  - Theorem `compact convex cp` (L468–510): `hasClosureProperty_of_compact_convex_hilbert`,
    `ct4Space_of_compact_convex_hilbert`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13086

open Filter Function Set TopologicalSpace Topology

/-! ### Finite $CT_4$-Spaces -/

section FiniteCT4

/-- Every finite $T_1$-space is $CT_4$. -/
theorem ct4Space_of_finite {X : Type*} [TopologicalSpace X] [Finite X] [T1Space X] :
    CT4Space X := by
  have hdiscX : DiscreteTopology X :=
    discreteTopology_iff_isOpen_singleton.mpr fun x ↦
      compl_compl ({x} : Set X) ▸ (Set.toFinite ({x} : Set X)ᶜ).isClosed.isOpen_compl
  let _ := hdiscX
  have hdiscV : DiscreteTopology (VietorisCloseds X) :=
    discreteTopology_iff_isOpen_singleton.mpr fun A ↦ by
      have hAfin : (A : Set X).Finite := Set.toFinite (A : Set X)
      have hAne : hAfin.toFinset.Nonempty := by
        obtain ⟨x, hx⟩ := A.nonempty
        exact ⟨x, hAfin.mem_toFinset.mpr hx⟩
      have hAeq : A = VietorisCloseds.finset hAfin.toFinset hAne := by ext x; simp
      rw [hAeq]
      exact VietorisCloseds.isOpen_singleton_finset_of_forall_isOpen_singleton hAne fun x _ ↦
        isOpen_discrete {x}
  let _ := hdiscV
  have _ : DiscreteTopology (T4Pairs X) := inferInstance
  simp only [ct4Space_iff, isCT4Map_iff]
  let φ : T4Pairs X → VietorisCloseds X × VietorisCloseds X := fun p ↦
    (VietorisCloseds.ofNonemptyCloseds
      ⟨⟨(p.1.1 : Set X)ᶜ, isClosed_discrete _⟩,
        p.1.2.nonempty.mono (Set.disjoint_right.mp (mem_t4Pairs_iff.mp p.2))⟩,
      p.1.1)
  refine ⟨φ, continuous_of_discreteTopology, fun p ↦
    ⟨?_, disjoint_compl_right, (mem_t4Pairs_iff.mp p.2).symm⟩⟩
  ext x
  simp only [φ, VietorisCloseds.coe_ofNonemptyCloseds, NonemptyCloseds.coe_mk, Closeds.coe_mk,
    Set.mem_union, Set.mem_compl_iff, SetLike.mem_coe, Set.mem_univ, iff_true]
  exact (Classical.em (x ∈ (p.1.1 : Set X))).symm

end FiniteCT4

/-! ### Closure Property (CP) -/

section ClosurePropertyDef

/-- The metric **closure property** (CP): for every disjoint pair of nonempty closed sets
$(A, B) \in \mathcal{T}_4(X)$, $\mathrm{cl}\{x \mid d(x, A) > d(x, B)\} =
\{x \mid d(x, A) \ge d(x, B)\}$. -/
def HasClosureProperty (X : Type*) [MetricSpace X] : Prop :=
  ∀ p : T4Pairs X,
    closure {x : X | Metric.infDist x (p.1.2 : Set X) < Metric.infDist x (p.1.1 : Set X)} =
      {x : X | Metric.infDist x (p.1.2 : Set X) ≤ Metric.infDist x (p.1.1 : Set X)}

/-- Definitional unfolding of `HasClosureProperty`. -/
theorem hasClosureProperty_def (X : Type*) [MetricSpace X] :
    HasClosureProperty X =
      ∀ p : T4Pairs X,
        closure {x : X | Metric.infDist x (p.1.2 : Set X) < Metric.infDist x (p.1.1 : Set X)} =
          {x : X | Metric.infDist x (p.1.2 : Set X) ≤ Metric.infDist x (p.1.1 : Set X)} := by
  rfl

/-- Equivalence characterization of `HasClosureProperty`. -/
@[simp]
theorem hasClosureProperty_iff (X : Type*) [MetricSpace X] :
    HasClosureProperty X ↔
      ∀ p : T4Pairs X,
        closure {x : X | Metric.infDist x (p.1.2 : Set X) < Metric.infDist x (p.1.1 : Set X)} =
          {x : X | Metric.infDist x (p.1.2 : Set X) ≤ Metric.infDist x (p.1.1 : Set X)} :=
  Iff.rfl

end ClosurePropertyDef

/-! ### Compact Metric Spaces with the Closure Property (`compact metric cp`) -/

section CompactMetricCP

private lemma continuous_of_top_eq {α β : Type*} {t₁ t₁' : TopologicalSpace α}
    {t₂ t₂' : TopologicalSpace β} {f : α → β} (ht₁ : t₁' = t₁) (ht₂ : t₂' = t₂)
    (hf : @Continuous α β t₁ t₂ f) : @Continuous α β t₁' t₂' f := by
  subst ht₁ ht₂; exact hf

private lemma continuous_ofNonemptyCompacts {X : Type*} [MetricSpace X] :
    Continuous (Metric.BoundedCloseds.ofNonemptyCompacts (X := X)) :=
  continuous_of_top_eq
    (NonemptyCompacts.hausdorff_eq_vietoris.symm.trans
      NonemptyCompacts.hausdorff_eq_induced_toNonemptyCloseds)
    Metric.BoundedCloseds.topologicalSpace_eq_hausdorff
    (by rw [continuous_induced_rng]; exact continuous_induced_dom)

private lemma continuous_toNonemptyCompacts {X : Type*} [MetricSpace X] [CompactSpace X] :
    Continuous (fun B : Metric.BoundedCloseds X ↦
      (⟨⟨(B : Set X), B.isClosed.isCompact⟩, B.nonempty⟩ : NonemptyCompacts X)) :=
  continuous_of_top_eq Metric.BoundedCloseds.topologicalSpace_eq_hausdorff
    (NonemptyCompacts.hausdorff_eq_vietoris.symm.trans
      NonemptyCompacts.hausdorff_eq_induced_toNonemptyCloseds)
    (by rw [continuous_induced_rng]; exact continuous_induced_dom)

/-- On a compact metric space $X$, the Vietoris hyperspace $\mathrm{Cld}(X)$ is homeomorphic to
the Hausdorff metric hyperspace $\mathrm{BC}(X)$. -/
def vietorisClosedsHomeomorphBoundedCloseds (X : Type*) [MetricSpace X] [CompactSpace X] :
    VietorisCloseds X ≃ₜ Metric.BoundedCloseds X where
  toFun A := ⟨A.val, A.isClosed.isCompact.isBounded⟩
  invFun B := VietorisCloseds.ofNonemptyCloseds B.toNonemptyCloseds
  left_inv _ := NonemptyCloseds.VietorisSubspace.ext rfl
  right_inv _ := Metric.BoundedCloseds.ext rfl
  continuous_toFun := by
    let toSub : VietorisCloseds X →
        NonemptyCloseds.VietorisSubspace (NonemptyCloseds.compacts X) :=
      fun A ↦ ⟨A.val, A.isClosed.isCompact⟩
    have htoSub : Continuous toSub :=
      (NonemptyCloseds.VietorisSubspace.isEmbedding_inclusion
        (Set.subset_univ _)).continuous_iff.mpr continuous_id
    exact continuous_ofNonemptyCompacts.comp
      (NonemptyCloseds.VietorisSubspace.compactsHomeomorphNonemptyCompacts.continuous.comp htoSub)
  continuous_invFun :=
    (NonemptyCloseds.VietorisSubspace.isEmbedding_inclusion (Set.subset_univ _)).continuous.comp
      (NonemptyCloseds.VietorisSubspace.compactsHomeomorphNonemptyCompacts.symm.continuous.comp
        continuous_toNonemptyCompacts)

@[simp]
theorem coe_vietorisClosedsHomeomorphBoundedCloseds (X : Type*) [MetricSpace X] [CompactSpace X]
    (A : VietorisCloseds X) :
    (vietorisClosedsHomeomorphBoundedCloseds X A : Set X) = A := by
  rfl

@[simp]
theorem coe_vietorisClosedsHomeomorphBoundedCloseds_symm (X : Type*) [MetricSpace X]
    [CompactSpace X] (B : Metric.BoundedCloseds X) :
    ((vietorisClosedsHomeomorphBoundedCloseds X).symm B : Set X) = B := by
  rfl

/-- Distance under `vietorisClosedsHomeomorphBoundedCloseds` is the Hausdorff distance. -/
theorem dist_vietorisClosedsHomeomorphBoundedCloseds (X : Type*) [MetricSpace X] [CompactSpace X]
    (A B : VietorisCloseds X) :
    dist (vietorisClosedsHomeomorphBoundedCloseds X A)
        (vietorisClosedsHomeomorphBoundedCloseds X B) =
      Metric.hausdorffDist (A : Set X) B :=
  Metric.BoundedCloseds.dist_eq _ _

private def sepHalfSet {X : Type*} [PseudoMetricSpace X] (A B : Set X) : Set X :=
  {x : X | Metric.infDist x B ≤ Metric.infDist x A}

private def sepHalfMarginSet {X : Type*} [PseudoMetricSpace X] (A B : Set X) (m : ℕ) : Set X :=
  {x : X | Metric.infDist x B + 1 / ((m : ℝ) + 1) ≤ Metric.infDist x A}

private lemma isClosed_sepHalfSet {X : Type*} [PseudoMetricSpace X] (A B : Set X) :
    IsClosed (sepHalfSet A B) :=
  isClosed_le (Metric.continuous_infDist_pt B) (Metric.continuous_infDist_pt A)

private lemma nonempty_sepHalfSet {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hB : B.Nonempty) : (sepHalfSet A B).Nonempty := by
  obtain ⟨b, hb⟩ := hB
  exact ⟨b, show Metric.infDist b B ≤ Metric.infDist b A by
    rw [Metric.infDist_zero_of_mem hb]; exact Metric.infDist_nonneg⟩

private noncomputable def sepHalf {X : Type*} [PseudoMetricSpace X]
    (A B : VietorisCloseds X) : VietorisCloseds X :=
  VietorisCloseds.ofNonemptyCloseds
    ⟨⟨sepHalfSet (A : Set X) B, isClosed_sepHalfSet _ _⟩, nonempty_sepHalfSet B.nonempty⟩

private lemma coe_sepHalf {X : Type*} [PseudoMetricSpace X] (A B : VietorisCloseds X) :
    (sepHalf A B : Set X) = sepHalfSet (A : Set X) B := by
  rfl

private lemma exists_mem_dist_lt_of_hausdorffDist_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    {A B : VietorisCloseds X} {r : ℝ} (hAB : Metric.hausdorffDist (A : Set X) B < r)
    {a : X} (ha : a ∈ (A : Set X)) : ∃ b ∈ (B : Set X), dist a b < r := by
  have hfin : Metric.hausdorffEDist (A : Set X) B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
      A.isClosed.isCompact.isBounded B.isClosed.isCompact.isBounded
  exact (Metric.infDist_lt_iff B.nonempty).mp
    ((Metric.infDist_le_hausdorffDist_of_mem ha hfin).trans_lt hAB)

private lemma sepHalfMargin_subset_sepHalf_claim1 {X : Type*} [MetricSpace X] [CompactSpace X]
    {A B A' B' : VietorisCloseds X} {m : ℕ}
    (hA : Metric.hausdorffDist (A' : Set X) A < 1 / (2 * ((m : ℝ) + 1)))
    (hB : Metric.hausdorffDist (B' : Set X) B < 1 / (2 * ((m : ℝ) + 1))) :
    sepHalfMarginSet (A' : Set X) B' m ⊆ sepHalfSet (A : Set X) B := by
  intro x hx
  obtain ⟨a, haA, hxa⟩ := A.isClosed.isCompact.exists_infDist_eq_dist A.nonempty x
  obtain ⟨a', ha'A', haa'⟩ := exists_mem_dist_lt_of_hausdorffDist_lt
    (by rwa [Metric.hausdorffDist_comm]) haA
  obtain ⟨b', hb'B', hxb'⟩ := B'.isClosed.isCompact.exists_infDist_eq_dist B'.nonempty x
  obtain ⟨b, hbB, hbb'⟩ := exists_mem_dist_lt_of_hausdorffDist_lt hB hb'B'
  have h1 : Metric.infDist x (A' : Set X) - 1 / (2 * ((m : ℝ) + 1)) <
      Metric.infDist x (A : Set X) := by
    have := dist_triangle x a a'; have := Metric.infDist_le_dist_of_mem ha'A' (x := x); linarith
  have h2 : Metric.infDist x (B : Set X) - 1 / (2 * ((m : ℝ) + 1)) <
      Metric.infDist x (B' : Set X) := by
    have := dist_triangle x b' b; have := Metric.infDist_le_dist_of_mem hbB (x := x); linarith
  have hmargin : Metric.infDist x (B' : Set X) + 1 / ((m : ℝ) + 1) ≤
      Metric.infDist x (A' : Set X) := hx
  have hhalf : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
    field_simp; ring
  change Metric.infDist x (B : Set X) ≤ Metric.infDist x (A : Set X)
  linarith

private lemma tendsto_infDist_sepHalf_claim2 {X : Type*} [MetricSpace X] [CompactSpace X]
    (hcp : HasClosureProperty X) {p : ℕ → T4Pairs X} {q : T4Pairs X}
    (hA : Tendsto (fun n ↦ Metric.hausdorffDist ((p n).1.1 : Set X) q.1.1) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ Metric.hausdorffDist ((p n).1.2 : Set X) q.1.2) atTop (𝓝 0))
    {x : X} (hx : x ∈ sepHalfSet (q.1.1 : Set X) q.1.2) :
    Tendsto (fun n ↦ Metric.infDist x (sepHalf (p n).1.1 (p n).1.2 : Set X)) atTop (𝓝 0) := by
  have hev : ∀ z, Metric.infDist z (q.1.2 : Set X) < Metric.infDist z (q.1.1 : Set X) →
      ∀ᶠ n in atTop, z ∈ sepHalfSet ((p n).1.1 : Set X) (p n).1.2 := by
    intro z hz
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
    have hzm : z ∈ sepHalfMarginSet (q.1.1 : Set X) q.1.2 m := by
      change Metric.infDist z (q.1.2 : Set X) + 1 / ((m : ℝ) + 1) ≤ Metric.infDist z (q.1.1 : Set X)
      linarith
    have hhalf : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
    filter_upwards
      [show ∀ᶠ n in atTop, Metric.hausdorffDist (q.1.1 : Set X) (p n).1.1 <
          1 / (2 * ((m : ℝ) + 1)) by
        simpa only [Metric.hausdorffDist_comm] using hA.eventually (gt_mem_nhds hhalf),
       show ∀ᶠ n in atTop, Metric.hausdorffDist (q.1.2 : Set X) (p n).1.2 <
          1 / (2 * ((m : ℝ) + 1)) by
        simpa only [Metric.hausdorffDist_comm] using hB.eventually (gt_mem_nhds hhalf)] with
      n hnA hnB
    exact sepHalfMargin_subset_sepHalf_claim1 hnA hnB hzm
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcl : x ∈ closure {z : X |
      Metric.infDist z (q.1.2 : Set X) < Metric.infDist z (q.1.1 : Set X)} := by
    rw [hcp q]; exact hx
  obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.mp hcl ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev z hz)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg, coe_sepHalf]
  exact (Metric.infDist_le_dist_of_mem (hN n hn)).trans_lt hxz

private lemma extract_strictMono_subseq {P : ℕ → Prop} (h : ∀ N, ∃ n ≥ N, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  classical
  choose next hge hP using h
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hge _), fun k ↦ ?_⟩
  cases k with | zero => exact hP 0 | succ k => exact hP (φ k + 1)

private lemma eventually_forall_infDist_lt_claim3 {X : Type*} [MetricSpace X] [CompactSpace X]
    (hcp : HasClosureProperty X) {p : ℕ → T4Pairs X} {q : T4Pairs X}
    (hA : Tendsto (fun n ↦ Metric.hausdorffDist ((p n).1.1 : Set X) q.1.1) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ Metric.hausdorffDist ((p n).1.2 : Set X) q.1.2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ (sepHalf q.1.1 q.1.2 : Set X),
      Metric.infDist x (sepHalf (p n).1.1 (p n).1.2 : Set X) < ε := by
  by_contra hnot
  rw [Filter.not_eventually, Filter.frequently_atTop] at hnot
  obtain ⟨φ, hφ_mono, hφ_P⟩ := extract_strictMono_subseq fun N ↦ by
    obtain ⟨n, hn, hx⟩ := hnot N; push Not at hx; exact ⟨n, hn, hx⟩
  choose x hx_mem hx_ge using hφ_P
  obtain ⟨x₀, hx₀_mem, ψ, hψ_mono, hψ_lim⟩ :=
    (sepHalf q.1.1 q.1.2).isClosed.isCompact.tendsto_subseq hx_mem
  rw [coe_sepHalf] at hx₀_mem
  have h1 := ((tendsto_infDist_sepHalf_claim2 hcp hA hB hx₀_mem).comp
    (hφ_mono.comp hψ_mono).tendsto_atTop).eventually (gt_mem_nhds (half_pos hε))
  have h2 := Metric.tendsto_nhds.mp hψ_lim (ε / 2) (half_pos hε)
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  have htri : Metric.infDist (x (ψ k)) (sepHalf (p (φ (ψ k))).1.1 (p (φ (ψ k))).1.2 : Set X) ≤
      Metric.infDist x₀ (sepHalf (p (φ (ψ k))).1.1 (p (φ (ψ k))).1.2 : Set X) +
        dist (x (ψ k)) x₀ := Metric.infDist_le_infDist_add_dist
  dsimp only [Function.comp_apply] at hk1 hk2
  linarith [hx_ge (ψ k)]

private lemma abs_infDist_sub_le_hausdorffDist {X : Type*} [MetricSpace X] [CompactSpace X]
    (x : X) (A B : VietorisCloseds X) :
    |Metric.infDist x (A : Set X) - Metric.infDist x (B : Set X)| ≤
      Metric.hausdorffDist (A : Set X) B := by
  have hle : ∀ S T : VietorisCloseds X,
      Metric.infDist x (S : Set X) - Metric.infDist x (T : Set X) ≤
        Metric.hausdorffDist (S : Set X) T := fun S T ↦ by
    obtain ⟨t, htT, hxt⟩ := T.isClosed.isCompact.exists_infDist_eq_dist T.nonempty x
    have hfin : Metric.hausdorffEDist (T : Set X) S ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded T.nonempty S.nonempty
        T.isClosed.isCompact.isBounded S.isClosed.isCompact.isBounded
    have hinf : Metric.infDist t (S : Set X) ≤ Metric.hausdorffDist (S : Set X) T := by
      rw [Metric.hausdorffDist_comm]; exact Metric.infDist_le_hausdorffDist_of_mem htT hfin
    have htri : Metric.infDist x (S : Set X) ≤ Metric.infDist t (S : Set X) + dist x t :=
      Metric.infDist_le_infDist_add_dist
    linarith [hxt]
  exact abs_sub_le_iff.mpr ⟨hle A B, by rw [Metric.hausdorffDist_comm]; exact hle B A⟩

private lemma tendsto_infDist_of_hausdorffDist {X : Type*} [MetricSpace X] [CompactSpace X]
    {S : ℕ → VietorisCloseds X} {S₀ : VietorisCloseds X}
    (hS : Tendsto (fun n ↦ Metric.hausdorffDist (S n : Set X) S₀) atTop (𝓝 0))
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {x : ℕ → X} {x₀ : X}
    (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun j ↦ Metric.infDist (x j) (S (k j) : Set X)) atTop
      (𝓝 (Metric.infDist x₀ (S₀ : Set X))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(hS.comp hk).eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp hx (ε / 2) (half_pos hε)] with j hj1 hj2
  dsimp only [Function.comp_apply] at hj1
  have hd1 := abs_infDist_sub_le_hausdorffDist (x j) (S (k j)) S₀
  have hd2 : |Metric.infDist (x j) (S₀ : Set X) - Metric.infDist x₀ (S₀ : Set X)| ≤
      dist (x j) x₀ :=
    abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add'.mpr Metric.infDist_le_infDist_add_dist,
        sub_le_iff_le_add'.mpr (by rw [dist_comm]; exact Metric.infDist_le_infDist_add_dist)⟩
  rw [Real.dist_eq]
  exact (abs_sub_le (Metric.infDist (x j) (S (k j) : Set X))
    (Metric.infDist (x j) (S₀ : Set X)) (Metric.infDist x₀ (S₀ : Set X))).trans_lt
    (by linarith)

private lemma eventually_forall_infDist_reverse_claim4 {X : Type*} [MetricSpace X] [CompactSpace X]
    {p : ℕ → T4Pairs X} {q : T4Pairs X}
    (hA : Tendsto (fun n ↦ Metric.hausdorffDist ((p n).1.1 : Set X) q.1.1) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ Metric.hausdorffDist ((p n).1.2 : Set X) q.1.2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ (sepHalf (p n).1.1 (p n).1.2 : Set X),
      Metric.infDist x (sepHalf q.1.1 q.1.2 : Set X) < ε := by
  by_contra hnot
  rw [Filter.not_eventually, Filter.frequently_atTop] at hnot
  obtain ⟨φ, hφ_mono, hφ_P⟩ := extract_strictMono_subseq fun N ↦ by
    obtain ⟨n, hn, hx⟩ := hnot N; push Not at hx; exact ⟨n, hn, hx⟩
  choose x hx_mem hx_ge using hφ_P
  obtain ⟨x₀, -, ψ, hψ_mono, hψ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := x) fun _ ↦ Set.mem_univ _
  have hx₀ : x₀ ∈ (sepHalf q.1.1 q.1.2 : Set X) :=
    le_of_tendsto_of_tendsto'
      (tendsto_infDist_of_hausdorffDist hB (hφ_mono.comp hψ_mono).tendsto_atTop hψ_lim)
      (tendsto_infDist_of_hausdorffDist hA (hφ_mono.comp hψ_mono).tendsto_atTop hψ_lim)
      fun j ↦ by simpa [coe_sepHalf, sepHalfSet] using hx_mem (ψ j)
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hψ_lim ε hε).exists
  dsimp only [Function.comp_apply] at hj
  have hle : Metric.infDist (x (ψ j)) (sepHalf q.1.1 q.1.2 : Set X) ≤ dist (x (ψ j)) x₀ :=
    Metric.infDist_le_dist_of_mem hx₀
  linarith [hx_ge (ψ j)]

private lemma continuous_sepHalf_pairs {X : Type*} [MetricSpace X] [CompactSpace X]
    (hcp : HasClosureProperty X) :
    Continuous (fun p : T4Pairs X ↦ sepHalf p.1.1 p.1.2) := by
  let e := vietorisClosedsHomeomorphBoundedCloseds X
  let f : T4Pairs X → Metric.BoundedCloseds X := fun p ↦ e (sepHalf p.1.1 p.1.2)
  suffices hf : Continuous f by
    have hcomp : (fun p : T4Pairs X ↦ sepHalf p.1.1 p.1.2) = e.symm ∘ f := by
      ext1 p; exact (e.symm_apply_apply _).symm
    rw [hcomp]; exact e.symm.continuous.comp hf
  have emb : Topology.IsEmbedding
      (fun p : T4Pairs X ↦ (e p.1.1, e p.1.2) : T4Pairs X →
        Metric.BoundedCloseds X × Metric.BoundedCloseds X) :=
    (e.prodCongr e).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have _ : FirstCountableTopology (T4Pairs X) := emb.firstCountableTopology
  rw [continuous_iff_seqContinuous]
  intro p q hpq
  have h1 : Tendsto (fun n ↦ e (p n).1.1) atTop (𝓝 (e q.1.1)) :=
    (e.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousAt.tendsto.comp hpq
  have h2 : Tendsto (fun n ↦ e (p n).1.2) atTop (𝓝 (e q.1.2)) :=
    (e.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousAt.tendsto.comp hpq
  rw [tendsto_iff_dist_tendsto_zero] at h1 h2 ⊢
  simp only [f, e, dist_vietorisClosedsHomeomorphBoundedCloseds] at h1 h2 ⊢
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_forall_infDist_lt_claim3 hcp h1 h2 (half_pos hε)).and
      (eventually_forall_infDist_reverse_claim4 h1 h2 (half_pos hε)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Function.comp_apply, dist_vietorisClosedsHomeomorphBoundedCloseds, Real.dist_eq, sub_zero,
    abs_of_nonneg Metric.hausdorffDist_nonneg]
  have hhd := Metric.hausdorffDist_le_of_infDist (half_pos hε).le
    (fun x hx ↦ ((hN n hn).2 x hx).le) (fun x hx ↦ ((hN n hn).1 x hx).le)
  linarith

/-- Theorem `compact metric cp`: every compact metric space with the closure property is $CT_4$.
-/
theorem ct4Space_of_compact_metric_hasClosureProperty {X : Type*} [MetricSpace X] [CompactSpace X]
    (hcp : HasClosureProperty X) : CT4Space X := by
  simp only [ct4Space_iff, isCT4Map_iff]
  let swapT4 : T4Pairs X → T4Pairs X :=
    fun p ↦ ⟨(p.1.2, p.1.1), mem_t4Pairs_iff.mpr (mem_t4Pairs_iff.mp p.2).symm⟩
  have hswap : Continuous swapT4 := Continuous.subtype_mk
    ((continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_fst.comp continuous_subtype_val)) _
  have hcont1 := continuous_sepHalf_pairs hcp
  have hswap_eq : (fun p : T4Pairs X ↦ sepHalf p.1.2 p.1.1) =
      (fun p : T4Pairs X ↦ sepHalf p.1.1 p.1.2) ∘ swapT4 :=
    funext fun p ↦ congrArg₂ sepHalf rfl rfl
  refine ⟨fun p ↦ (sepHalf p.1.1 p.1.2, sepHalf p.1.2 p.1.1),
    hcont1.prodMk (hswap_eq ▸ hcont1.comp hswap), fun p ↦ ⟨?_, ?_, ?_⟩⟩
  · ext x
    simp only [coe_sepHalf, sepHalfSet, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_total _ _
  · refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    simp only [coe_sepHalf, sepHalfSet, Set.mem_ofPred_eq] at hx2
    rw [Metric.infDist_zero_of_mem hx1] at hx2
    exact Set.disjoint_left.mp (mem_t4Pairs_iff.mp p.2) hx1
      ((p.1.2.isClosed.mem_iff_infDist_zero p.1.2.nonempty).mpr
        (le_antisymm hx2 Metric.infDist_nonneg))
  · refine Set.disjoint_left.mpr fun x hx2 hx1 ↦ ?_
    simp only [coe_sepHalf, sepHalfSet, Set.mem_ofPred_eq] at hx1
    rw [Metric.infDist_zero_of_mem hx2] at hx1
    exact Set.disjoint_left.mp (mem_t4Pairs_iff.mp p.2)
      ((p.1.1.isClosed.mem_iff_infDist_zero p.1.1.nonempty).mpr
        (le_antisymm hx1 Metric.infDist_nonneg))
      hx2

end CompactMetricCP

/-! ### Compact Convex Subsets of Hilbert Spaces (`compact convex cp`) -/

section CompactConvexCP

/-- Theorem `compact convex cp`: every compact convex subset of a real inner product space
(in particular, any Hilbert space) has the closure property. -/
theorem hasClosureProperty_of_compact_convex_hilbert {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℝ L] {s : Set L} (hs_comp : IsCompact s)
    (hs_conv : Convex ℝ s) : HasClosureProperty s := by
  have _ : CompactSpace s := isCompact_iff_compactSpace.mp hs_comp
  rw [hasClosureProperty_iff]
  intro p
  let A : Set s := p.1.1
  let B : Set s := p.1.2
  refine Set.Subset.antisymm
    (closure_minimal (fun x (hx : Metric.infDist x B < Metric.infDist x A) ↦ le_of_lt hx)
      (isClosed_le (Metric.continuous_infDist_pt B) (Metric.continuous_infDist_pt A))) ?_
  intro x hx
  rcases lt_or_eq_of_le (show Metric.infDist x B ≤ Metric.infDist x A from hx) with hlt | heq
  · exact subset_closure hlt
  · have hr_pos : 0 < Metric.infDist x B := by
      by_contra hle; push Not at hle
      have hzB : Metric.infDist x B = 0 := le_antisymm hle Metric.infDist_nonneg
      exact Set.disjoint_left.mp (mem_t4Pairs_iff.mp p.2)
        ((p.1.1.isClosed.mem_iff_infDist_zero p.1.1.nonempty).mpr (heq.symm.trans hzB))
        ((p.1.2.isClosed.mem_iff_infDist_zero p.1.2.nonempty).mpr hzB)
    set r : ℝ := Metric.infDist x B
    obtain ⟨b, hbB, hxb⟩ := p.1.2.isClosed.isCompact.exists_infDist_eq_dist p.1.2.nonempty x
    rw [Metric.mem_closure_iff]
    intro δ hδ
    set ε : ℝ := min (δ / 2) (r / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ) (half_pos hr_pos)
    have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hε_lt_r : ε < r := (min_le_right _ _).trans_lt (half_lt_self hr_pos)
    have hsum1 : (r - ε) / r + ε / r = 1 := by field_simp; ring
    let x'L : L := ((r - ε) / r) • (x : L) + (ε / r) • (b : L)
    have hx'L_mem : x'L ∈ s :=
      hs_conv x.2 b.2 (div_nonneg (sub_pos.mpr hε_lt_r).le hr_pos.le)
        (div_nonneg hε_pos.le hr_pos.le) hsum1
    let x' : s := ⟨x'L, hx'L_mem⟩
    have hnorm_xb : ‖(x : L) - (b : L)‖ = r := by
      simpa only [Subtype.dist_eq, dist_eq_norm] using hxb.symm
    have hx_sub_x' : (x : L) - x'L = (ε / r) • ((x : L) - (b : L)) := by
      have h : (x : L) = ((r - ε) / r) • (x : L) + (ε / r) • (x : L) := by
        rw [← add_smul, hsum1, one_smul]
      nth_rw 1 [h]; dsimp only [x'L]; rw [smul_sub]; abel
    have hx'_sub_b : x'L - (b : L) = ((r - ε) / r) • ((x : L) - (b : L)) := by
      have h : (b : L) = ((r - ε) / r) • (b : L) + (ε / r) • (b : L) := by
        rw [← add_smul, hsum1, one_smul]
      nth_rw 1 [h]; dsimp only [x'L]; rw [smul_sub]; abel
    have hdist_xx' : dist x x' = ε := by
      rw [Subtype.dist_eq, dist_eq_norm, hx_sub_x', norm_smul, Real.norm_of_nonneg (by positivity),
        hnorm_xb, div_mul_cancel₀ _ hr_pos.ne']
    have hdist_x'b : dist x' b = r - ε := by
      rw [Subtype.dist_eq, dist_eq_norm, hx'_sub_b, norm_smul,
        Real.norm_of_nonneg (div_nonneg (sub_pos.mpr hε_lt_r).le hr_pos.le),
        hnorm_xb, div_mul_cancel₀ _ hr_pos.ne']
    have hinfB : Metric.infDist x' B ≤ r - ε :=
      (Metric.infDist_le_dist_of_mem hbB).trans hdist_x'b.le
    have hgtA : ∀ a ∈ A, r - ε < dist x' a := by
      intro a haA
      have hxa : r ≤ dist x a := heq.symm ▸ Metric.infDist_le_dist_of_mem haA
      have hge : r - ε ≤ dist x' a := by have := dist_triangle x x' a; linarith
      refine lt_of_le_of_ne hge fun heq_a ↦ ?_
      let u : L := (x : L) - x'L
      let v : L := x'L - (a : L)
      have hu : ‖u‖ = ε := by simpa only [Subtype.dist_eq, dist_eq_norm] using hdist_xx'
      have hv : ‖v‖ = r - ε := by simpa only [Subtype.dist_eq, dist_eq_norm] using heq_a.symm
      have huv_eq : ‖u + v‖ = ‖u‖ + ‖v‖ := by
        have huv : u + v = (x : L) - (a : L) := by simp [u, v]
        refine le_antisymm (norm_add_le u v) ?_
        rw [huv, hu, hv, add_sub_cancel]; simpa only [Subtype.dist_eq, dist_eq_norm] using hxa
      have hinner : inner ℝ u v = ‖u‖ * ‖v‖ := by
        have hsq : ‖u + v‖ ^ 2 = (‖u‖ + ‖v‖) ^ 2 := by rw [huv_eq]
        rw [norm_add_sq_real] at hsq; linarith
      have hcol : ‖‖v‖ • u - ‖u‖ • v‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
          Real.norm_of_nonneg (norm_nonneg _), real_inner_smul_left, real_inner_smul_right, hinner]
        ring
      have hcol0 : ‖v‖ • u = ‖u‖ • v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hcol))
      have heq_smul : (r - ε) • ((x : L) - x'L) = ε • (x'L - (a : L)) := by
        simpa only [hu, hv] using hcol0
      have heq_b : (r - ε) • ((x : L) - x'L) = ε • (x'L - (b : L)) := by
        rw [hx_sub_x', hx'_sub_b, smul_smul, smul_smul]; congr 1; ring
      have habL : (a : L) = (b : L) :=
        sub_right_inj.mp (smul_right_injective L hε_pos.ne' (heq_smul.symm.trans heq_b))
      exact Set.disjoint_left.mp (mem_t4Pairs_iff.mp p.2) haA ((Subtype.ext habL) ▸ hbB)
    obtain ⟨a₀, ha₀A, hx'a₀⟩ := p.1.1.isClosed.isCompact.exists_infDist_eq_dist p.1.1.nonempty x'
    exact ⟨x', hinfB.trans_lt (hx'a₀ ▸ hgtA a₀ ha₀A), lt_of_eq_of_lt hdist_xx' hε_lt_δ⟩

/-- Corollary of `compact metric cp` and `compact convex cp`: every compact convex subset of a
real inner product space (in particular, any Hilbert space) is $CT_4$. -/
theorem ct4Space_of_compact_convex_hilbert {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℝ L] {s : Set L} (hs_comp : IsCompact s)
    (hs_conv : Convex ℝ s) : CT4Space s :=
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs_comp
  ct4Space_of_compact_metric_hasClosureProperty
    (hasClosureProperty_of_compact_convex_hilbert hs_comp hs_conv)

end CompactConvexCP

/-! ### Unit Interval and Broken-Segment Counterexample -/

section Examples

/-- The closed unit interval $[0, 1] \subseteq \mathbb{R}$ with the Euclidean metric has the
closure property. -/
theorem unitInterval_hasClosureProperty : HasClosureProperty (Set.Icc (0 : ℝ) 1) :=
  hasClosureProperty_of_compact_convex_hilbert isCompact_Icc (convex_Icc 0 1)

private noncomputable def triP1 : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
private noncomputable def triP2 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
private noncomputable def triP3 : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
private noncomputable def triP4 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

/-- The three-segment polygonal arc in $\mathbb{R}^2$ from $(-1, 0)$ via $(0, 1)$ and $(0, -1)$
to $(1, 0)$. -/
noncomputable def triangleBrokenSegment : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ !₂[-1, 0] !₂[0, 1] ∪
    segment ℝ !₂[0, 1] !₂[0, -1] ∪
    segment ℝ !₂[0, -1] !₂[1, 0]

/-- Definitional unfolding of `triangleBrokenSegment`. -/
theorem triangleBrokenSegment_def :
    triangleBrokenSegment =
      segment ℝ !₂[-1, 0] !₂[0, 1] ∪
        segment ℝ !₂[0, 1] !₂[0, -1] ∪
        segment ℝ !₂[0, -1] !₂[1, 0] := by
  rfl

private lemma mem_triangleBrokenSegment_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ triangleBrokenSegment ↔
      v ∈ segment ℝ triP1 triP2 ∪ segment ℝ triP2 triP3 ∪ segment ℝ triP3 triP4 :=
  Iff.rfl

private noncomputable def brokenSegMap (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 / 3 then AffineMap.lineMap triP1 triP2 (3 * t)
  else if t ≤ 2 / 3 then AffineMap.lineMap triP2 triP3 (3 * t - 1)
  else AffineMap.lineMap triP3 triP4 (3 * t - 2)

private lemma continuous_lineMap_eval (a b : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun s : ℝ ↦ AffineMap.lineMap a b s) := by
  have h : (fun s : ℝ ↦ AffineMap.lineMap a b s) = fun s ↦ (1 - s) • a + s • b := by
    ext1 s; simp [AffineMap.lineMap_apply_module]
  rw [h]
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

private lemma brokenSegMap_apply_0 (t : ℝ) :
    (brokenSegMap t) 0 =
      if t ≤ 1 / 3 then 3 * t - 1 else if t ≤ 2 / 3 then 0 else 3 * t - 2 := by
  dsimp only [brokenSegMap]
  split_ifs <;> simp [triP1, triP2, triP3, triP4, AffineMap.lineMap_apply_module]

private lemma brokenSegMap_apply_1 (t : ℝ) :
    (brokenSegMap t) 1 =
      if t ≤ 1 / 3 then 3 * t else if t ≤ 2 / 3 then 3 - 6 * t else 3 * t - 3 := by
  dsimp only [brokenSegMap]
  split_ifs <;> simp [triP1, triP2, triP3, triP4, AffineMap.lineMap_apply_module] <;> ring

private lemma continuous_brokenSegMap : Continuous brokenSegMap := by
  have hc1 : Continuous (fun t : ℝ ↦ AffineMap.lineMap triP1 triP2 (3 * t)) :=
    (continuous_lineMap_eval triP1 triP2).comp (continuous_const.mul continuous_id)
  have hc2 : Continuous (fun t : ℝ ↦ AffineMap.lineMap triP2 triP3 (3 * t - 1)) :=
    (continuous_lineMap_eval triP2 triP3).comp
      ((continuous_const.mul continuous_id).sub continuous_const)
  have hc3 : Continuous (fun t : ℝ ↦ AffineMap.lineMap triP3 triP4 (3 * t - 2)) :=
    (continuous_lineMap_eval triP3 triP4).comp
      ((continuous_const.mul continuous_id).sub continuous_const)
  have hc23 := Continuous.if_le hc2 hc3 continuous_id continuous_const fun t (ht : t = 2 / 3) ↦ by
    subst ht; norm_num [AffineMap.lineMap_apply_module]
  refine Continuous.if_le hc1 hc23 continuous_id continuous_const fun t (ht : t = 1 / 3) ↦ ?_
  subst ht
  simp only [show (1 / 3 : ℝ) ≤ 2 / 3 by norm_num, ↓reduceIte]
  norm_num [AffineMap.lineMap_apply_module]

private lemma brokenSegMap_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    brokenSegMap t ∈ triangleBrokenSegment := by
  rw [mem_triangleBrokenSegment_iff]
  by_cases h1 : t ≤ 1 / 3
  · exact Or.inl (Or.inl ((segment_eq_image_lineMap ℝ triP1 triP2).symm.subset
      ⟨3 * t, ⟨by linarith [ht.1], by linarith⟩, by simp only [brokenSegMap, h1, ↓reduceIte]⟩))
  · by_cases h2 : t ≤ 2 / 3
    · exact Or.inl (Or.inr ((segment_eq_image_lineMap ℝ triP2 triP3).symm.subset
        ⟨3 * t - 1, ⟨by linarith, by linarith⟩,
          by simp only [brokenSegMap, h1, h2, ↓reduceIte]⟩))
    · exact Or.inr ((segment_eq_image_lineMap ℝ triP3 triP4).symm.subset
        ⟨3 * t - 2, ⟨by linarith, by linarith [ht.2]⟩,
          by simp only [brokenSegMap, h1, h2, ↓reduceIte]⟩)

private lemma brokenSegMap_injOn : Set.InjOn brokenSegMap (Set.Icc (0 : ℝ) 1) := by
  intro s _ t _ heq
  have h0 := congrArg (fun v ↦ v 0) heq
  have h1 := congrArg (fun v ↦ v 1) heq
  rw [brokenSegMap_apply_0, brokenSegMap_apply_0] at h0
  rw [brokenSegMap_apply_1, brokenSegMap_apply_1] at h1
  by_cases hs1 : s ≤ 1 / 3 <;> by_cases ht1 : t ≤ 1 / 3
  · simp only [hs1, ht1, ↓reduceIte] at h1; linarith
  · simp only [hs1, ht1, ↓reduceIte] at h0 h1
    by_cases ht2 : t ≤ 2 / 3 <;> [simp only [ht2, ↓reduceIte] at h0 h1;
      simp only [ht2, ↓reduceIte] at h0] <;> linarith
  · simp only [hs1, ht1, ↓reduceIte] at h0 h1
    by_cases hs2 : s ≤ 2 / 3 <;> [simp only [hs2, ↓reduceIte] at h0 h1;
      simp only [hs2, ↓reduceIte] at h0] <;> linarith
  · simp only [hs1, ht1, ↓reduceIte] at h0 h1
    by_cases hs2 : s ≤ 2 / 3 <;> by_cases ht2 : t ≤ 2 / 3
    · simp only [hs2, ht2, ↓reduceIte] at h1; linarith
    · simp only [hs2, ht2, ↓reduceIte] at h0; linarith
    · simp only [hs2, ht2, ↓reduceIte] at h0; linarith
    · simp only [hs2, ht2, ↓reduceIte] at h0; linarith

private lemma brokenSegMap_surjOn :
    Set.SurjOn brokenSegMap (Set.Icc (0 : ℝ) 1) triangleBrokenSegment := by
  intro x hx
  rw [mem_triangleBrokenSegment_iff] at hx
  rcases hx with (hx | hx) | hx
  · obtain ⟨s, hs, rfl⟩ := (segment_eq_image_lineMap ℝ triP1 triP2).subset hx
    refine ⟨s / 3, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    dsimp only [brokenSegMap]; split_ifs with h1 h2
    · rw [show 3 * (s / 3) = s by ring]
    · linarith [hs.2]
    · linarith [hs.2]
  · obtain ⟨s, hs, rfl⟩ := (segment_eq_image_lineMap ℝ triP2 triP3).subset hx
    refine ⟨(s + 1) / 3, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    dsimp only [brokenSegMap]; split_ifs with h1 h2
    · have hs0 : s = 0 := by linarith [hs.1]
      subst hs0; norm_num [triP1, triP2, AffineMap.lineMap_apply_module]
    · rw [show 3 * ((s + 1) / 3) - 1 = s by ring]
    · linarith [hs.2]
  · obtain ⟨s, hs, rfl⟩ := (segment_eq_image_lineMap ℝ triP3 triP4).subset hx
    refine ⟨(s + 2) / 3, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    dsimp only [brokenSegMap]; split_ifs with h1 h2
    · linarith [hs.1]
    · have hs0 : s = 0 := by linarith [hs.1]
      subst hs0; norm_num [triP2, triP3, AffineMap.lineMap_apply_module]
    · rw [show 3 * ((s + 2) / 3) - 2 = s by ring]

/-- The broken-segment space `triangleBrokenSegment` is homeomorphic to $[0, 1]$. -/
theorem nonempty_homeomorph_triangleBrokenSegment_unitInterval :
    Nonempty (triangleBrokenSegment ≃ₜ Set.Icc (0 : ℝ) 1) := by
  let f : Set.Icc (0 : ℝ) 1 → triangleBrokenSegment :=
    fun t ↦ ⟨brokenSegMap t.1, brokenSegMap_mem t.2⟩
  have hbij : Function.Bijective f :=
    ⟨fun s t hst ↦ Subtype.ext (brokenSegMap_injOn s.2 t.2 (congrArg Subtype.val hst)),
     fun y ↦ let ⟨t, ht, hyt⟩ := brokenSegMap_surjOn y.2; ⟨⟨t, ht⟩, Subtype.ext hyt⟩⟩
  have hcont : Continuous f :=
    Continuous.subtype_mk (continuous_brokenSegMap.comp continuous_subtype_val) _
  have _ : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hcont).symm⟩

/-- With the Euclidean metric of $\mathbb{R}^2$, `triangleBrokenSegment` fails the closure
property. -/
theorem not_hasClosureProperty_triangleBrokenSegment :
    ¬ HasClosureProperty triangleBrokenSegment := by
  intro hcp
  have hp1_mem : triP1 ∈ triangleBrokenSegment :=
    mem_triangleBrokenSegment_iff.mpr (Or.inl (Or.inl (left_mem_segment ℝ _ _)))
  have hp4_mem : triP4 ∈ triangleBrokenSegment :=
    mem_triangleBrokenSegment_iff.mpr (Or.inr (right_mem_segment ℝ _ _))
  have hm_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ triangleBrokenSegment := by
    refine mem_triangleBrokenSegment_iff.mpr (Or.inl (Or.inr ?_))
    refine (segment_eq_image_lineMap ℝ triP2 triP3).symm.subset
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    ext i; fin_cases i <;> simp [triP2, triP3, AffineMap.lineMap_apply_module]; norm_num
  let p₁ : triangleBrokenSegment := ⟨triP1, hp1_mem⟩
  let p₄ : triangleBrokenSegment := ⟨triP4, hp4_mem⟩
  let m : triangleBrokenSegment := ⟨0, hm_mem⟩
  have hne : p₁ ≠ p₄ := fun heq ↦ by
    have h0 := congrArg (fun x : triangleBrokenSegment ↦ (x : EuclideanSpace ℝ (Fin 2)) 0) heq
    simp [p₁, p₄, triP1, triP4] at h0; norm_num at h0
  let q : T4Pairs triangleBrokenSegment :=
    ⟨(VietorisCloseds.singleton p₁, VietorisCloseds.singleton p₄), mem_t4Pairs_iff.mpr (by
      rw [VietorisCloseds.coe_singleton, VietorisCloseds.coe_singleton]
      exact Set.disjoint_singleton.mpr hne)⟩
  have hdist_m : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hm_eq : Metric.infDist m (q.1.2 : Set triangleBrokenSegment) ≤
      Metric.infDist m (q.1.1 : Set triangleBrokenSegment) := by
    simp only [q, m, p₁, p₄, VietorisCloseds.coe_singleton, Metric.infDist_singleton,
      Subtype.dist_eq, dist_zero_left]
    have h1 : ‖triP1‖ ^ 2 = 1 := by rw [hdist_m]; simp [triP1]
    have h4 : ‖triP4‖ ^ 2 = 1 := by rw [hdist_m]; simp [triP4]
    have hn1 : ‖triP1‖ = 1 := by nlinarith [norm_nonneg triP1]
    have hn4 : ‖triP4‖ = 1 := by nlinarith [norm_nonneg triP4]
    rw [hn1, hn4]
  have hm_cl : m ∈ closure {x : triangleBrokenSegment |
      Metric.infDist x (q.1.2 : Set triangleBrokenSegment) <
        Metric.infDist x (q.1.1 : Set triangleBrokenSegment)} := by
    rw [(hasClosureProperty_iff triangleBrokenSegment).mp hcp q]; exact hm_eq
  obtain ⟨x, hx_lt, hxm⟩ := Metric.mem_closure_iff.mp hm_cl (1 / 2) (by norm_num)
  simp only [Set.mem_ofPred_eq, q, VietorisCloseds.coe_singleton, Metric.infDist_singleton,
    Subtype.dist_eq, dist_eq_norm] at hx_lt
  have hx_lt_sq : ‖(x : EuclideanSpace ℝ (Fin 2)) - triP4‖ ^ 2 <
      ‖(x : EuclideanSpace ℝ (Fin 2)) - triP1‖ ^ 2 :=
    by nlinarith [norm_nonneg ((x : EuclideanSpace ℝ (Fin 2)) - triP4),
      norm_nonneg ((x : EuclideanSpace ℝ (Fin 2)) - triP1)]
  have hsq_diff : ‖(x : EuclideanSpace ℝ (Fin 2)) - triP1‖ ^ 2 -
      ‖(x : EuclideanSpace ℝ (Fin 2)) - triP4‖ ^ 2 =
      4 * ((x : EuclideanSpace ℝ (Fin 2)) 0) := by
    rw [hdist_m, hdist_m]; simp [triP1, triP4]; ring
  have hx0_pos : 0 < (x : EuclideanSpace ℝ (Fin 2)) 0 := by linarith
  have hxm_sq : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 < 1 / 4 := by
    have hxm' : ‖(x : EuclideanSpace ℝ (Fin 2))‖ < 1 / 2 := by
      simpa [m, Subtype.dist_eq, dist_comm, dist_zero_left] using hxm
    nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin 2))]
  rcases mem_triangleBrokenSegment_iff.mp x.2 with (hx12 | hx23) | hx34
  · obtain ⟨t, ht, hxt⟩ := (segment_eq_image_lineMap ℝ triP1 triP2).subset hx12
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxt
    simp [triP1, triP2, AffineMap.lineMap_apply_module] at h0; linarith [ht.2]
  · obtain ⟨t, _, hxt⟩ := (segment_eq_image_lineMap ℝ triP2 triP3).subset hx23
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxt
    simp [triP2, triP3, AffineMap.lineMap_apply_module] at h0; linarith
  · obtain ⟨t, _, hxt⟩ := (segment_eq_image_lineMap ℝ triP3 triP4).subset hx34
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxt
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxt
    have h0' : t = (x : EuclideanSpace ℝ (Fin 2)) 0 := by
      simpa [triP3, triP4, AffineMap.lineMap_apply_module] using h0
    have h1' : t - 1 = (x : EuclideanSpace ℝ (Fin 2)) 1 := by
      simpa [triP3, triP4, AffineMap.lineMap_apply_module] using h1
    rw [hdist_m, ← h0', ← h1'] at hxm_sq
    nlinarith [sq_nonneg (t - 1 / 2)]

end Examples

end Papers.arxiv_2608_13086
