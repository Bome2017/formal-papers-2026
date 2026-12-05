module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamer Oraby, András Telcs, "Random walk in
   a non-homogeneous random environment on some random trees and the non-negative integers",
   arXiv:2609.30648, https://arxiv.org/abs/2609.30648. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Infinite
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.NashWilliams
public import TauCeti.MeasureTheory.MeasurableSpace.List
public import TauCeti.Probability.MarkovChain.Recurrence
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Returns

/-!
# Rooted Tree Conductance Networks, Nash–Williams Shorting, and Quenched/Annealed Laws

Graph-electrical and measure-theoretic random-walk foundations for `arXiv:2609.30648v1`, proved
entirely under standard Lean axioms: Rayleigh monotonicity on locally finite networks, the
Nash–Williams level-shorting recurrence criterion on locally finite rooted trees, ambient `List ℕ`
path-law lifting, measurability of the quenched Markov law, joint ($\mathbb{S}_0$) and annealed
($\mathbb{S}$) walk measures, level hitting times, and tree-walk speed.

## Main declarations

* `Papers.«arxiv-2609.30648».isLocallyFiniteConductance_of_le`,
  `Papers.«arxiv-2609.30648».infNetworkEnergy_le_of_le`,
  `Papers.«arxiv-2609.30648».effectiveConductanceInf_mono`,
  `Papers.«arxiv-2609.30648».isRecurrent_infConductanceKernel_of_le`,
  `Papers.«arxiv-2609.30648».isTransient_infConductanceKernel_of_le`: Rayleigh monotonicity.
* `Papers.«arxiv-2609.30648».levelCutConductance`,
  `Papers.«arxiv-2609.30648».levelCutConductance_nonneg`,
  `Papers.«arxiv-2609.30648».levelCutConductance_pos`,
  `Papers.«arxiv-2609.30648».effectiveConductanceInf_le_inv_sum_levelCutConductance`,
  `Papers.«arxiv-2609.30648».effectiveConductanceInf_zero_of_not_summable_levelCut`,
  `Papers.«arxiv-2609.30648».isRecurrent_of_not_summable_inv_levelCutConductance`,
  `Papers.«arxiv-2609.30648».isRecurrent_iff_ae_infinite_visits`,
  `Papers.«arxiv-2609.30648».isTransient_iff_ae_finite_visits`: level-shorting recurrence
  criterion and visit-frequency characterizations.
* `Papers.«arxiv-2609.30648».restrictConductance`,
  `Papers.«arxiv-2609.30648».markovChainLaw_map_subtype_val`,
  `Papers.«arxiv-2609.30648».measurable_markovChainLaw_infConductanceKernel`,
  `Papers.«arxiv-2609.30648».rwQuenchedKernel`, `Papers.«arxiv-2609.30648».jointWalkMeasure`,
  `Papers.«arxiv-2609.30648».annealedWalkMeasure`,
  `Papers.«arxiv-2609.30648».treeLevelHittingTime`,
  `Papers.«arxiv-2609.30648».HasTreeWalkSpeed`,
  `Papers.«arxiv-2609.30648».ae_annealed_iff_ae_quenched`: ambient lifting, quenched/annealed
  laws, hitting times, and speed predicate.

## Source correspondence

Corresponds to `main__1_.tex` (`arXiv:2609.30648v1`):
* Section 1 (lines 121–129): quenched law, $\mathbb{S}_0$, $\mathbb{S}$, root visits, speed,
  and level hitting times $T_n$.
* Section 3 (lines 277–281, 300): level-shorting resistance bound and Rayleigh monotonicity.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30648

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Rayleigh monotonicity on locally finite conductance networks -/

section RayleighMonotonicity

/-- A symmetric conductance network dominated pointwise by a locally finite network is itself
locally finite. -/
theorem isLocallyFiniteConductance_of_le {V : Type*} {c c' : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) (hc' : IsLocallyFiniteConductance c')
    (hle : ∀ x y, c x y ≤ c' x y) : IsLocallyFiniteConductance c := by
  refine isLocallyFiniteConductance_iff.mpr ⟨hc, fun x ↦ (hc'.finite_support x).subset ?_⟩
  intro y hy
  simp only [Function.mem_support, ne_eq] at hy ⊢
  exact fun hc0 ↦ hy (le_antisymm ((hle x y).trans hc0.le) bot_le)

/-- Dirichlet energy monotonicity: for `c ≤ c'` with `c'` locally finite and `f` finitely
supported, `infNetworkEnergy c f ≤ infNetworkEnergy c' f`. -/
theorem infNetworkEnergy_le_of_le {V : Type*} {c c' : V → V → ℝ≥0}
    (hc' : IsLocallyFiniteConductance c') (hle : ∀ x y, c x y ≤ c' x y)
    {f : V → ℝ} (hfin : (Function.support f).Finite) :
    infNetworkEnergy c f ≤ infNetworkEnergy c' f := by
  classical
  let S : Finset V :=
    hfin.toFinset ∪ hfin.toFinset.biUnion fun y ↦ (hc'.finite_support y).toFinset
  have heq : ∀ d : V → V → ℝ≥0, (∀ x y, d x y ≤ c' x y) → infNetworkEnergy d f =
      (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ (hc'.finite_support x).toFinset,
        (d x y : ℝ) * (f x - f y) ^ 2 := fun d hle_d ↦ by
    have hzero : ∀ x y : V, x ∉ S → (d x y : ℝ) * (f x - f y) ^ 2 = 0 := fun x y hxS ↦ by
      by_cases hfy : f y = 0
      · have hfx : f x = 0 := by_contra fun hfx0 ↦ hxS (Finset.mem_union_left _
          (hfin.mem_toFinset.mpr (by simpa [Function.mem_support] using hfx0)))
        simp [hfx, hfy]
      · have hc'yx : c' y x = 0 := by_contra fun hne ↦ hxS (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨y, hfin.mem_toFinset.mpr (by simpa using hfy),
            (hc'.finite_support y).mem_toFinset.mpr (by simpa using hne)⟩))
        have hc'xy : c' x y = 0 := by rwa [hc'.symm x y]
        simp [le_antisymm ((hle_d x y).trans hc'xy.le) bot_le]
    have hinner : ∀ x : V, (∑ᶠ y : V, (d x y : ℝ) * (f x - f y) ^ 2) =
        ∑ y ∈ (hc'.finite_support x).toFinset, (d x y : ℝ) * (f x - f y) ^ 2 := fun x ↦
      finsum_eq_sum_of_support_subset _ fun y hy ↦ by
        rw [Set.Finite.coe_toFinset]; by_contra hc0
        have hc'xy : c' x y = 0 := by simpa [Function.mem_support] using hc0
        exact hy (by simp [le_antisymm ((hle_d x y).trans hc'xy.le) bot_le])
    rw [infNetworkEnergy_def, finsum_eq_sum_of_support_subset _ (s := S) fun x hx ↦ by
      by_contra hxS
      exact hx (finsum_eq_zero_of_forall_eq_zero fun y ↦
        hzero x y fun h ↦ hxS (Finset.mem_coe.mpr h))]
    exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun x _ ↦ hinner x)
  rw [heq c hle, heq c' fun _ _ ↦ le_rfl]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hle x y)) (sq_nonneg _)) (by positivity)

/-- **Rayleigh monotonicity for effective conductance to infinity**: increasing edge conductances
cannot decrease `effectiveConductanceInf`. -/
theorem effectiveConductanceInf_mono {V : Type*} {c c' : V → V → ℝ≥0}
    (hc' : IsLocallyFiniteConductance c') (hle : ∀ x y, c x y ≤ c' x y) (a : V) :
    effectiveConductanceInf c a ≤ effectiveConductanceInf c' a := by
  classical
  have hne : {e : ℝ | ∃ f : V → ℝ, f a = 1 ∧ (Function.support f).Finite ∧
      e = infNetworkEnergy c' f}.Nonempty :=
    ⟨_, fun x ↦ if x = a then 1 else 0, by simp, (Set.finite_singleton a).subset fun x hx ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_not] at hx
      exact Set.mem_singleton_iff.mpr hx, rfl⟩
  rw [effectiveConductanceInf_def c' a]
  refine le_csInf hne ?_
  rintro _ ⟨f, hfa, hfin, rfl⟩
  exact (effectiveConductanceInf_le_infNetworkEnergy c hfa hfin).trans
    (infNetworkEnergy_le_of_le hc' hle hfin)

/-- **Rayleigh monotonicity (recurrence)**: if `c ≤ c'` on connected locally finite networks, then
recurrence of `c'` implies recurrence of `c`. -/
theorem isRecurrent_infConductanceKernel_of_le {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V]
    {c c' : V → V → ℝ≥0} (hc : IsLocallyFiniteConductance c) (hc' : IsLocallyFiniteConductance c')
    (hconn : (conductanceSupportGraph c).Connected)
    (hconn' : (conductanceSupportGraph c').Connected)
    (hle : ∀ x y, c x y ≤ c' x y) {a : V}
    (hrec : (infConductanceKernel c').IsRecurrent a) :
    (infConductanceKernel c).IsRecurrent a := by
  rw [isRecurrent_infConductanceKernel_iff_effectiveConductanceInf_eq_zero hc hconn a]
  have hzero' :=
    (isRecurrent_infConductanceKernel_iff_effectiveConductanceInf_eq_zero hc' hconn' a).mp hrec
  exact le_antisymm ((effectiveConductanceInf_mono hc' hle a).trans hzero'.le)
    (effectiveConductanceInf_nonneg c a)

/-- **Rayleigh monotonicity (transience)**: if `c ≤ c'` on connected locally finite networks, then
transience of `c` implies transience of `c'`. -/
theorem isTransient_infConductanceKernel_of_le {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V]
    {c c' : V → V → ℝ≥0} (hc : IsLocallyFiniteConductance c) (hc' : IsLocallyFiniteConductance c')
    (hconn : (conductanceSupportGraph c).Connected)
    (hconn' : (conductanceSupportGraph c').Connected)
    (hle : ∀ x y, c x y ≤ c' x y) {a : V}
    (htr : (infConductanceKernel c).IsTransient a) :
    (infConductanceKernel c').IsTransient a := by
  rw [Kernel.isTransient_iff] at htr ⊢
  exact fun hrec ↦ htr (isRecurrent_infConductanceKernel_of_le hc hc' hconn hconn' hle hrec)

end RayleighMonotonicity

/-! ### 2. Nash–Williams level-shorting recurrence criterion on locally finite rooted trees -/

section LevelShorting

/-- Total conductance across the `k`-th canonical cutset `S_k → S_{k+1}` of a locally finite
rooted tree `(G, o)`. -/
noncomputable def levelCutConductance {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] (o : V) (c : V → V → ℝ≥0) (k : ℕ) : ℝ := by
  classical
  exact ∑ u ∈ hG.levelFinset o k, ∑ v ∈ hG.childrenFinset o u, (c u v : ℝ)

/-- Function-level unfolding of `levelCutConductance`. -/
theorem levelCutConductance_def {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] (o : V) (c : V → V → ℝ≥0) :
    levelCutConductance hG o c = fun k ↦
      ∑ u ∈ hG.levelFinset o k, ∑ v ∈ hG.childrenFinset o u, (c u v : ℝ) := by
  rfl

/-- Pointwise evaluation of `levelCutConductance`. -/
@[simp, grind =]
theorem levelCutConductance_apply {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] (o : V) (c : V → V → ℝ≥0) (k : ℕ) :
    levelCutConductance hG o c k =
      ∑ u ∈ hG.levelFinset o k, ∑ v ∈ hG.childrenFinset o u, (c u v : ℝ) := by
  rfl

/-- Total level-cut conductance is always nonnegative. -/
theorem levelCutConductance_nonneg {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] (o : V) (c : V → V → ℝ≥0) (k : ℕ) :
    0 ≤ levelCutConductance hG o c k := by
  rw [levelCutConductance_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _

private lemma walk_adj_of_length_eq_one {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.length = 1) : G.Adj u v := by
  cases p with
  | nil => simp at hp
  | cons hadj q => cases q with | nil => exact hadj | cons _ _ => simp at hp

/-- On an infinite locally finite tree, every level cutset has strictly positive total conductance
whenever `c` is symmetric with connected support graph contained in `G`. -/
theorem levelCutConductance_pos {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] [Infinite V] (o : V) {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) (hconn : (conductanceSupportGraph c).Connected)
    (hc_supp : ∀ x y, 0 < c x y → G.Adj x y) (k : ℕ) :
    0 < levelCutConductance hG o c k := by
  obtain ⟨r, hr⟩ := hG.exists_isDownray_of_infinite o
  have hchild : hG.IsChild o (r k) (r (k + 1)) := hr.2 k
  have hu : r k ∈ hG.levelFinset o k :=
    hG.mem_levelFinset_iff.mpr (by simpa [hr.1] using hr.dist_root k)
  have hv : r (k + 1) ∈ hG.childrenFinset o (r k) := hG.mem_childrenFinset_iff.mpr hchild
  obtain ⟨p, hp_path⟩ := hconn.exists_isPath (r k) (r (k + 1))
  have hle : conductanceSupportGraph c ≤ G := fun x y hxy ↦ by
    rcases ((conductanceSupportGraph_adj c x y).mp hxy).2 with h1 | h2
    · exact hc_supp x y h1
    · exact (hc_supp y x h2).symm
  have hpG_eq : p.mapLe hle = SimpleGraph.Walk.cons hchild.adj .nil := by
    rw [hG.uniquePath_eq_of_isPath (hp_path.mapLe hle),
      hG.uniquePath_eq_of_isPath (.cons .nil (by simp [hchild.adj.ne]))]
  have hlen : p.length = 1 := by simpa using congrArg SimpleGraph.Walk.length hpG_eq
  have hpos_edge : 0 < c (r k) (r (k + 1)) := by
    rcases ((conductanceSupportGraph_adj c (r k) (r (k + 1))).mp
      (walk_adj_of_length_eq_one hlen)).2 with h1 | h2
    · exact h1
    · rwa [hc.symm (r (k + 1)) (r k)] at h2
  rw [levelCutConductance_apply]
  have hterm : 0 < ∑ v ∈ hG.childrenFinset o (r k), (c (r k) v : ℝ) :=
    lt_of_lt_of_le (NNReal.coe_pos.mpr hpos_edge)
      (Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) hv)
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _) hu)

private noncomputable def levelShortingPotential {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (o : V) (c : V → V → ℝ≥0) (N : ℕ) (x : V) : ℝ :=
  if N ≤ G.dist o x then 0
  else (∑ k ∈ Finset.Ico (G.dist o x) N, (levelCutConductance hG o c k)⁻¹) /
    (∑ k ∈ Finset.range N, (levelCutConductance hG o c k)⁻¹)

private lemma infNetworkEnergy_levelShortingPotential {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (o : V) {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (hc_supp : ∀ x y, 0 < c x y → G.Adj x y)
    {N : ℕ} (hN : 1 ≤ N) (hpos : ∀ k < N, 0 < levelCutConductance hG o c k) :
    infNetworkEnergy c (levelShortingPotential hG o c N) =
      (∑ k ∈ Finset.range N, (levelCutConductance hG o c k)⁻¹)⁻¹ := by
  classical
  let C : ℕ → ℝ := levelCutConductance hG o c
  let R : ℝ := ∑ k ∈ Finset.range N, (C k)⁻¹
  have hR_pos : 0 < R := Finset.sum_pos
    (fun k hk ↦ inv_pos.mpr (hpos k (Finset.mem_range.mp hk))) ⟨0, Finset.mem_range.mpr hN⟩
  let f : V → ℝ := levelShortingPotential hG o c N
  let S : Finset V := hG.ballFinset o N
  have hdist_lt : ∀ x ∈ Function.support f, G.dist o x < N := fun x hx ↦ by
    by_contra hle; exact hx (ite_eq_left_iff.mpr fun h ↦ absurd (Nat.not_lt.mp hle) h)
  have hsupp_S : Function.support f ⊆ (S : Set V) := fun x hx ↦ Finset.mem_coe.mpr
    (hG.mem_ballFinset_iff.mpr (by rw [SimpleGraph.vertexLength_def]; exact (hdist_lt x hx).le))
  have hnb_S : ∀ x ∈ Function.support f, Function.support (c x) ⊆ (S : Set V) := fun x hx y hy ↦ by
    have hcpos : 0 < c x y := lt_of_le_of_ne bot_le (Ne.symm (by simpa using hy))
    have hlt := hdist_lt x hx
    have hy_le : G.dist o y ≤ N := by
      rcases hG.adj_iff_isChild_or_isChild (o := o).mp (hc_supp x y hcpos) with hxy | hyx
      · rw [(hG.isChild_iff_adj_and_dist_eq.mp hxy).2]; omega
      · have hd := (hG.isChild_iff_adj_and_dist_eq.mp hyx).2; omega
    exact Finset.mem_coe.mpr (hG.mem_ballFinset_iff.mpr (by rwa [SimpleGraph.vertexLength_def]))
  rw [infNetworkEnergy_eq_half_sum_of_support_subset hc hsupp_S hnb_S]
  let term : V → V → ℝ := fun u v ↦
    if hG.IsChild o u v ∧ G.dist o u < N then (c u v : ℝ) * ((C (G.dist o u))⁻¹ / R) ^ 2 else 0
  have hchild_val : ∀ u v : V, hG.IsChild o u v →
      (c u v : ℝ) * (f u - f v) ^ 2 = term u v := fun u v huv ↦ by
    have hdv : G.dist o v = G.dist o u + 1 := (hG.isChild_iff_adj_and_dist_eq.mp huv).2
    by_cases hdu : G.dist o u < N
    · have hfu : f u = (∑ k ∈ Finset.Ico (G.dist o u) N, (C k)⁻¹) / R := by
        dsimp only [f, levelShortingPotential]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le.mpr hdu)
      have hfv : f v = (∑ k ∈ Finset.Ico (G.dist o u + 1) N, (C k)⁻¹) / R := by
        dsimp only [f, levelShortingPotential]; rw [hdv]
        by_cases hNle : N ≤ G.dist o u + 1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hNle h, Finset.Ico_eq_empty_of_le hNle,
            Finset.sum_empty, zero_div]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd h hNle
      have hdiff : f u - f v = (C (G.dist o u))⁻¹ / R := by
        rw [hfu, hfv, ← sub_div, Finset.sum_eq_sum_Ico_succ_bot hdu _, add_sub_cancel_right]
      dsimp only [term]
      rw [hdiff, ite_eq_left_iff.mpr fun h ↦ absurd ⟨huv, hdu⟩ h]
    · have hNle_u : N ≤ G.dist o u := Nat.not_lt.mp hdu
      simp [f, levelShortingPotential, hNle_u, show N ≤ G.dist o v by omega, term, hdu]
  have hpair : ∀ x y : V, (c x y : ℝ) * (f x - f y) ^ 2 = term x y + term y x := fun x y ↦ by
    by_cases hc0 : c x y = 0
    · have hc0' : c y x = 0 := by rwa [hc.symm y x]
      simp [hc0, hc0', term]
    · rcases hG.adj_iff_isChild_or_isChild (o := o).mp
          (hc_supp x y (lt_of_le_of_ne bot_le (Ne.symm hc0))) with hxy | hyx
      · have hnot : ¬ hG.IsChild o y x := fun h ↦ by
          have h1 := (hG.isChild_iff_adj_and_dist_eq.mp hxy).2
          have h2 := (hG.isChild_iff_adj_and_dist_eq.mp h).2; omega
        have htyx : term y x = 0 := by
          dsimp only [term]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hnot
        rw [htyx, add_zero]
        exact hchild_val x y hxy
      · have hnot : ¬ hG.IsChild o x y := fun h ↦ by
          have h1 := (hG.isChild_iff_adj_and_dist_eq.mp h).2
          have h2 := (hG.isChild_iff_adj_and_dist_eq.mp hyx).2; omega
        have htxy : term x y = 0 := by
          dsimp only [term]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hnot
        rw [htxy, zero_add, hc.symm x y, show (f x - f y) ^ 2 = (f y - f x) ^ 2 by ring]
        exact hchild_val y x hyx
  have hdouble :
      (∑ x ∈ S, ∑ y ∈ S, (c x y : ℝ) * (f x - f y) ^ 2) = 2 * ∑ x ∈ S, ∑ y ∈ S, term x y := by
    simp_rw [hpair, Finset.sum_add_distrib]
    have hcomm : (∑ x ∈ S, ∑ y ∈ S, term y x) = ∑ x ∈ S, ∑ y ∈ S, term x y := Finset.sum_comm
    linarith
  rw [hdouble, ← mul_assoc, one_div_mul_cancel (by norm_num), one_mul]
  have hinner : ∀ x ∈ S, (∑ y ∈ S, term x y) = if G.dist o x < N then
      (∑ y ∈ hG.childrenFinset o x, (c x y : ℝ)) * ((C (G.dist o x))⁻¹ / R) ^ 2 else 0 := by
    intro x _
    by_cases hdx : G.dist o x < N
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdx h]
      have hfilt : S.filter (fun y ↦ hG.IsChild o x y) = hG.childrenFinset o x := by
        ext y; simp only [Finset.mem_filter, hG.mem_childrenFinset_iff, and_iff_right_iff_imp]
        intro hy; refine hG.mem_ballFinset_iff.mpr ?_
        rw [SimpleGraph.vertexLength_def, (hG.isChild_iff_adj_and_dist_eq.mp hy).2]; omega
      have hrew : (∑ y ∈ S, term x y) =
          ∑ y ∈ S with hG.IsChild o x y, (c x y : ℝ) * ((C (G.dist o x))⁻¹ / R) ^ 2 := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun y _ ↦ by
          by_cases hch : hG.IsChild o x y <;> simp [term, hch, hdx]
      rw [hrew, hfilt, ← Finset.sum_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdx]
      exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 hdx
  have hfilt_S :
      S.filter (fun x ↦ G.dist o x < N) = (Finset.range N).biUnion (hG.levelFinset o) := by
    ext x; dsimp only [S]
    simp only [Finset.mem_filter, hG.mem_ballFinset_iff, SimpleGraph.vertexLength_def,
      Finset.mem_biUnion, Finset.mem_range, hG.mem_levelFinset_iff]
    exact ⟨fun ⟨_, hlt⟩ ↦ ⟨G.dist o x, hlt, rfl⟩,
      fun ⟨k, hk, hdk⟩ ↦ ⟨hdk.symm ▸ hk.le, hdk.symm ▸ hk⟩⟩
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter (p := fun x ↦ G.dist o x < N), hfilt_S,
    Finset.sum_biUnion fun i _ j _ hij ↦ hG.disjoint_levelFinset_of_ne o hij]
  have hlevel : ∀ k ∈ Finset.range N, (∑ x ∈ hG.levelFinset o k,
      (∑ y ∈ hG.childrenFinset o x, (c x y : ℝ)) * ((C (G.dist o x))⁻¹ / R) ^ 2) =
      (C k)⁻¹ / R ^ 2 := fun k hk ↦ by
    have hcongr : (∑ x ∈ hG.levelFinset o k,
        (∑ y ∈ hG.childrenFinset o x, (c x y : ℝ)) * ((C (G.dist o x))⁻¹ / R) ^ 2) =
        levelCutConductance hG o c k * ((C k)⁻¹ / R) ^ 2 := by
      rw [levelCutConductance_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [hG.mem_levelFinset_iff.mp hx]
    rw [hcongr]; change C k * ((C k)⁻¹ / R) ^ 2 = (C k)⁻¹ / R ^ 2
    field_simp [(hpos k (Finset.mem_range.mp hk)).ne', hR_pos.ne']
  rw [Finset.sum_congr rfl hlevel, ← Finset.sum_div]
  change R / R ^ 2 = R⁻¹
  field_simp [hR_pos.ne']

/-- **Nash–Williams level-shorting upper bound**: for any `N ≥ 1` with positive level-cut
conductances up to `N - 1`, `effectiveConductanceInf c o ≤ (∑_{k < N} C_k⁻¹)⁻¹`. -/
theorem effectiveConductanceInf_le_inv_sum_levelCutConductance {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (o : V) {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (hc_supp : ∀ x y, 0 < c x y → G.Adj x y)
    {N : ℕ} (hN : 1 ≤ N) (hpos : ∀ k < N, 0 < levelCutConductance hG o c k) :
    effectiveConductanceInf c o ≤
      (∑ k ∈ Finset.range N, (levelCutConductance hG o c k)⁻¹)⁻¹ := by
  have hf_root : levelShortingPotential hG o c N o = 1 := by
    have hR_pos : 0 < ∑ k ∈ Finset.range N, (levelCutConductance hG o c k)⁻¹ :=
      Finset.sum_pos (fun k hk ↦ inv_pos.mpr (hpos k (Finset.mem_range.mp hk)))
        ⟨0, Finset.mem_range.mpr hN⟩
    simp only [levelShortingPotential, SimpleGraph.dist_self, Nat.not_le.mpr hN, ↓reduceIte,
      Nat.Ico_zero_eq_range, div_self hR_pos.ne']
  have hf_fin : (Function.support (levelShortingPotential hG o c N)).Finite := by
    refine (hG.ballFinset o N).finite_toSet.subset fun x hx ↦ ?_
    have hlt : G.dist o x < N := by
      by_contra hle; exact hx (ite_eq_left_iff.mpr fun h ↦ absurd (Nat.not_lt.mp hle) h)
    exact Finset.mem_coe.mpr (hG.mem_ballFinset_iff.mpr (by
      rw [SimpleGraph.vertexLength_def]; exact hlt.le))
  exact (effectiveConductanceInf_le_infNetworkEnergy c hf_root hf_fin).trans_eq
    (infNetworkEnergy_levelShortingPotential hG o hc hc_supp hN hpos)

/-- If the reciprocals of the level-cut conductances diverge on an infinite locally finite rooted
tree, then `effectiveConductanceInf c o = 0`. -/
theorem effectiveConductanceInf_zero_of_not_summable_levelCut
    {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] [Infinite V] (o : V)
    {c : V → V → ℝ≥0} (hc : IsLocallyFiniteConductance c)
    (hconn : (conductanceSupportGraph c).Connected)
    (hc_supp : ∀ x y, 0 < c x y → G.Adj x y)
    (hdiv : ¬ Summable (fun k ↦ (levelCutConductance hG o c k)⁻¹)) :
    effectiveConductanceInf c o = 0 := by
  have hpos : ∀ k, 0 < levelCutConductance hG o c k :=
    fun k ↦ levelCutConductance_pos hG o (isLocallyFiniteConductance_iff.mp hc).1 hconn hc_supp k
  have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (levelCutConductance hG o c k)⁻¹)
      atTop atTop :=
    not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun k ↦ inv_nonneg.mpr (hpos k).le) |>.mp hdiv
  have hle : ∀ N ≥ 1, effectiveConductanceInf c o ≤
      (∑ k ∈ Finset.range N, (levelCutConductance hG o c k)⁻¹)⁻¹ :=
    fun N hN ↦ effectiveConductanceInf_le_inv_sum_levelCutConductance hG o hc hc_supp hN
      (fun k _ ↦ hpos k)
  exact le_antisymm
    (ge_of_tendsto (tendsto_inv_atTop_zero.comp htend) (eventually_atTop.mpr ⟨1, hle⟩))
    (effectiveConductanceInf_nonneg c o)

/-- **Nash–Williams level-shorting recurrence criterion**: on a countable infinite locally finite
rooted tree, if `∑ k, (levelCutConductance hG o c k)⁻¹ = ∞`, then `infConductanceKernel c` is
recurrent at `o`. -/
theorem isRecurrent_of_not_summable_inv_levelCutConductance
    {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] [Infinite V]
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] (o : V)
    {c : V → V → ℝ≥0} (hc : IsLocallyFiniteConductance c)
    (hconn : (conductanceSupportGraph c).Connected)
    (hc_supp : ∀ x y, 0 < c x y → G.Adj x y)
    (hdiv : ¬ Summable (fun k ↦ (levelCutConductance hG o c k)⁻¹)) :
    (infConductanceKernel c).IsRecurrent o :=
  (isRecurrent_infConductanceKernel_iff_effectiveConductanceInf_eq_zero hc hconn o).mpr
    (effectiveConductanceInf_zero_of_not_summable_levelCut hG o hc hconn hc_supp hdiv)

/-- **Visit-frequency characterization of recurrence**: `x` is recurrent iff the chain started at
`x` visits `x` infinitely often almost surely. -/
theorem isRecurrent_iff_ae_infinite_visits {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] (x : α) :
    κ.IsRecurrent x ↔ ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, {n | ω n = x}.Infinite := by
  rw [Kernel.isRecurrent_iff, ← Kernel.ae_infinite_setOf_eq_markovChainLaw_dirac_iff]

/-- **Visit-frequency characterization of transience**: `x` is transient iff the chain started at
`x` visits `x` only finitely often almost surely. -/
theorem isTransient_iff_ae_finite_visits {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] (x : α) :
    κ.IsTransient x ↔ ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, {n | ω n = x}.Finite := by
  refine ⟨fun htr ↦ ?_, fun hfin ↦ ?_⟩
  · rw [Kernel.isTransient_iff_return_probability_lt_one] at htr
    exact Measure.ae_finite_setOf_eq_markovChainLaw (Measure.dirac x) κ htr
  · rw [Kernel.isTransient_iff, isRecurrent_iff_ae_infinite_visits]
    intro hinf
    obtain ⟨ω, hω_inf, hω_fin⟩ := (hinf.and hfin).exists
    exact hω_inf hω_fin

end LevelShorting

/-! ### 3. Ambient `List ℕ` lifting, measurable quenched kernel, `S_0`, and `S` -/

section AmbientWalkAndLaws

/-- Restriction of an ambient conductance kernel `c : α → α → ℝ≥0` to a subset `T : Set α`. -/
def restrictConductance {α : Type*} (T : Set α) (c : α → α → ℝ≥0) (u v : T) : ℝ≥0 :=
  c u.1 v.1

/-- Function-level unfolding of `restrictConductance`. -/
theorem restrictConductance_def {α : Type*} (T : Set α) (c : α → α → ℝ≥0) :
    restrictConductance T c = fun u v ↦ c u.1 v.1 := by rfl

/-- Pointwise evaluation of `restrictConductance`. -/
@[simp, grind =]
theorem restrictConductance_apply {α : Type*} (T : Set α) (c : α → α → ℝ≥0) (u v : T) :
    restrictConductance T c u v = c u.1 v.1 := by rfl

/-- Restricting a locally finite conductance network to `T` preserves local finiteness. -/
theorem isLocallyFiniteConductance_restrictConductance {α : Type*} (T : Set α)
    {c : α → α → ℝ≥0} (hc : IsLocallyFiniteConductance c) :
    IsLocallyFiniteConductance (restrictConductance T c) :=
  isLocallyFiniteConductance_iff.mpr
    ⟨isConductanceNetwork_iff.mpr fun u v ↦ hc.symm u.1 v.1,
      fun u ↦ (hc.finite_support u.1).preimage Subtype.coe_injective.injOn⟩

/-- If `c` vanishes outside `T` from `u.1 ∈ T`, then the restricted vertex conductance at `u`
equals `infVertexConductance c u.1`. -/
theorem infVertexConductance_restrictConductance {α : Type*} {T : Set α} {c : α → α → ℝ≥0}
    (u : T) (hfin : (Function.support (c u.1)).Finite) (hvanish : ∀ v ∉ T, c u.1 v = 0) :
    infVertexConductance (restrictConductance T c) u = infVertexConductance c u.1 := by
  classical
  let s : Finset α := hfin.toFinset
  let sT : Finset T := (hfin.preimage Subtype.coe_injective.injOn).toFinset
  have hs_eq : sT.image Subtype.val = s := by
    ext v
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_preimage,
      Function.mem_support, ne_eq, sT, s]
    refine ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ hx, fun hv ↦ ?_⟩
    exact ⟨⟨v, by by_contra hnot; exact hv (hvanish v hnot)⟩, hv, rfl⟩
  have hsubT : Function.support (restrictConductance T c u) ⊆ (sT : Set T) := fun x hx ↦ by
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_preimage,
      Function.mem_support, ne_eq, sT]
    simpa [Function.mem_support, restrictConductance_apply] using hx
  rw [infVertexConductance_eq_sum _ u hsubT,
    infVertexConductance_eq_sum c u.1 hfin.coe_toFinset.ge]
  change ∑ y ∈ sT, (c u.1 y.1 : ℝ) = ∑ y ∈ s, (c u.1 y : ℝ)
  rw [← hs_eq, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]

/-- Pushing forward the subtype Markov chain law under `Subtype.val` recovers the ambient
Markov chain law on `α` whenever `c` vanishes if either endpoint lies outside `T`. -/
theorem markovChainLaw_map_subtype_val {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Set α} {c : α → α → ℝ≥0}
    (hc : IsLocallyFiniteConductance c)
    (hc_vanish : ∀ u v, (u ∉ T ∨ v ∉ T) → c u v = 0)
    (hc_pos : ∀ u ∈ T, 0 < infVertexConductance c u)
    {a₀ : α} (ha₀ : a₀ ∈ T) :
    (markovChainLaw (Measure.dirac (⟨a₀, ha₀⟩ : T))
        (infConductanceKernel (restrictConductance T c))).map (fun ω n ↦ (ω n).1) =
      markovChainLaw (Measure.dirac a₀) (infConductanceKernel c) := by
  have hcomp := Measure.markovChainLaw_map_comp (Measure.dirac (⟨a₀, ha₀⟩ : T))
    (infConductanceKernel (restrictConductance T c)) (infConductanceKernel c)
    measurable_subtype_coe fun s ↦ ?_
  · simpa [Measure.map_dirac' measurable_subtype_coe] using hcomp
  · have hdisc : DiscreteMeasurableSpace α :=
      ⟨fun A ↦ (Set.to_countable A).measurableSet⟩
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton y)]
    have hfin_s := hc.finite_support s.1
    have hfin_res := (isLocallyFiniteConductance_restrictConductance T hc).finite_support s
    have hpos_s := hc_pos s.1 s.2
    have hpos_res : 0 < infVertexConductance (restrictConductance T c) s := by
      rw [infVertexConductance_restrictConductance s hfin_s fun v hv ↦
        hc_vanish s.1 v (Or.inr hv)]
      exact hpos_s
    by_cases hy : y ∈ T
    · have hpre : (Subtype.val ⁻¹' {y} : Set T) = {(⟨y, hy⟩ : T)} := by
        ext z; simp [Subtype.ext_iff]
      rw [hpre, infConductanceKernel_apply_singleton_of_pos hfin_res hpos_res ⟨y, hy⟩,
        infConductanceKernel_apply_singleton_of_pos hfin_s hpos_s y,
        infVertexConductance_restrictConductance s hfin_s fun v hv ↦
          hc_vanish s.1 v (Or.inr hv),
        restrictConductance_apply]
    · have hpre : (Subtype.val ⁻¹' {y} : Set T) = ∅ := by
        ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]; rintro rfl; exact hy z.2
      rw [hpre, measure_empty, infConductanceKernel_apply_singleton_of_pos hfin_s hpos_s y,
        hc_vanish s.1 y (Or.inr hy), NNReal.coe_zero, zero_div, ENNReal.ofReal_zero]

/-- On a countable measurable space `α` with measurable singletons, if `ω ↦ c ω x y` is measurable
and `c ω` is locally finite for every `ω`, then the quenched Markov chain law
`ω ↦ markovChainLaw (Measure.dirac x₀) (infConductanceKernel (c ω))` is measurable. -/
theorem measurable_markovChainLaw_infConductanceKernel {Ω α : Type*} [MeasurableSpace Ω]
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] (x₀ : α)
    {c : Ω → α → α → ℝ≥0} (hc_meas : ∀ x y, Measurable (fun ω ↦ c ω x y))
    (hc_lf : ∀ ω, IsLocallyFiniteConductance (c ω)) :
    Measurable (fun ω ↦ markovChainLaw (Measure.dirac x₀) (infConductanceKernel (c ω))) := by
  classical
  let C : Set (Set (ℕ → α)) := insert (∅ : Set (ℕ → α))
    {S : Set (ℕ → α) | ∃ (n : ℕ) (w : Fin (n + 1) → α),
      S = (fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' {w}}
  have hpre_sub : ∀ {m n : ℕ} (u : Fin (m + 1) → α) (v : Fin (n + 1) → α) (x : ℕ → α),
      m ≤ n → ((fun i : Fin (m + 1) ↦ x i.1) = u) → ((fun i : Fin (n + 1) ↦ x i.1) = v) →
      ((fun (y : ℕ → α) (i : Fin (n + 1)) ↦ y i.1) ⁻¹' {v}) ⊆
        ((fun (y : ℕ → α) (i : Fin (m + 1)) ↦ y i.1) ⁻¹' {u}) := by
    intro m n u v x hle hxu hxv y hy
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy ⊢
    ext i
    let idx : Fin (n + 1) := ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.add_le_add_right hle 1)⟩
    exact (congrFun hy idx).trans ((congrFun hxv idx).symm.trans (congrFun hxu i))
  have hpi : IsPiSystem C := by
    refine IsPiSystem.insert_empty ?_
    rintro _ ⟨n₁, w₁, rfl⟩ _ ⟨n₂, w₂, rfl⟩ ⟨x, hx₁, hx₂⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx₁ hx₂
    rcases le_total n₁ n₂ with hle | hle
    · rw [Set.inter_eq_right.mpr (hpre_sub w₁ w₂ x hle hx₁ hx₂)]; exact ⟨n₂, w₂, rfl⟩
    · rw [Set.inter_eq_left.mpr (hpre_sub w₂ w₁ x hle hx₂ hx₁)]; exact ⟨n₁, w₁, rfl⟩
  have hgen : (inferInstance : MeasurableSpace (ℕ → α)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine iSup_le fun k ↦ MeasurableSpace.comap_le_iff_le_map.mpr fun s _ ↦ ?_
      rw [MeasurableSpace.map_def]
      have hpre : (fun x : ℕ → α ↦ x k) ⁻¹' s =
          ⋃ (w : Fin (k + 1) → α) (_ : w (Fin.last k) ∈ s),
            (fun x (i : Fin (k + 1)) ↦ x i.1) ⁻¹' {w} := by
        ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
        refine ⟨fun hx ↦ ⟨fun i ↦ x i.1, by simpa [Fin.last] using hx, rfl⟩,
          fun ⟨w, hw, hxw⟩ ↦ ?_⟩
        have hlast : x k = w (Fin.last k) := by
          simpa [Fin.val_last] using congrFun hxw (Fin.last k)
        rwa [hlast]
      rw [hpre]
      refine MeasurableSet.iUnion fun w ↦ ?_
      by_cases hw : w (Fin.last k) ∈ s
      · simp only [hw, Set.iUnion_true]
        exact MeasurableSpace.measurableSet_generateFrom
          (Set.mem_insert_iff.mpr (Or.inr ⟨k, w, rfl⟩))
      · simp [hw]
    · rintro S (rfl | ⟨n, w, rfl⟩)
      · exact MeasurableSet.empty
      · exact (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) (measurableSet_singleton w)
  have hvc_meas : ∀ x : α, Measurable (fun ω ↦ infVertexConductance (c ω) x) := fun x ↦ by
    have hsum_eq : ∀ ω, ENNReal.ofReal (infVertexConductance (c ω) x) =
        ∑' y : α, ENNReal.ofReal (c ω x y : ℝ) := fun ω ↦ by
      have hfin := (hc_lf ω).finite_support x
      rw [infVertexConductance_eq_sum (c ω) x hfin.coe_toFinset.ge,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ NNReal.coe_nonneg _)]
      refine (tsum_eq_sum (s := hfin.toFinset) fun y hy ↦ ?_).symm
      by_contra hne
      exact hne (by simp [show c ω x y = 0 by
        by_contra hne'; exact hy (hfin.mem_toFinset.mpr (by simpa using hne'))])
    have hm_enn : Measurable (fun ω ↦ ENNReal.ofReal (infVertexConductance (c ω) x)) := by
      simp_rw [hsum_eq, tsum_eq_iSup_sum]
      exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun y _ ↦
        ENNReal.measurable_ofReal.comp (measurable_subtype_coe.comp (hc_meas x y))
    have htoReal : (fun ω ↦ infVertexConductance (c ω) x) =
        fun ω ↦ (ENNReal.ofReal (infVertexConductance (c ω) x)).toReal :=
      funext fun ω ↦ (ENNReal.toReal_ofReal (infVertexConductance_nonneg (c ω) x)).symm
    rw [htoReal]; exact hm_enn.ennreal_toReal
  have hker_meas : ∀ x y : α, Measurable (fun ω ↦ infConductanceKernel (c ω) x {y}) := by
    intro x y
    have hformula : ∀ ω, infConductanceKernel (c ω) x {y} =
        if 0 < infVertexConductance (c ω) x then
          ENNReal.ofReal ((c ω x y : ℝ) / infVertexConductance (c ω) x)
        else Measure.dirac x {y} := fun ω ↦ by
      by_cases hpos : 0 < infVertexConductance (c ω) x
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
        exact infConductanceKernel_apply_singleton_of_pos ((hc_lf ω).finite_support x) hpos y
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos, infConductanceKernel_apply]
        split_ifs with h
        · exact absurd h.2 hpos
        · rfl
    simp_rw [hformula]
    refine Measurable.ite (measurableSet_lt measurable_const (hvc_meas x)) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp
      ((measurable_subtype_coe.comp (hc_meas x y)).div (hvc_meas x))
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen hpi ?_
  rintro S (rfl | ⟨n, w, rfl⟩)
  · simp [measurable_const]
  · have hm : Measurable fun (x : ℕ → α) (i : Fin (n + 1)) ↦ x i.1 :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have heval : ∀ ω, markovChainLaw (Measure.dirac x₀) (infConductanceKernel (c ω))
        ((fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' {w}) =
        (Measure.dirac x₀) {w 0} *
          ∏ i : Fin n, infConductanceKernel (c ω) (w i.castSucc) {w i.succ} := fun ω ↦ by
      rw [← Measure.map_apply hm (measurableSet_singleton w)]
      exact markovChainLaw_map_prefix_apply_singleton (Measure.dirac x₀)
        (infConductanceKernel (c ω)) n w
    simp_rw [heval]
    exact measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦
      hker_meas (w i.castSucc) (w i.succ))

section QuenchedAndAnnealed

variable {Ω α : Type*} [MeasurableSpace Ω] [Countable α] [MeasurableSpace α]
  [MeasurableSingletonClass α] (P_env : Measure Ω) (c : Ω → α → α → ℝ≥0) (x₀ : α)
  (hc_meas : ∀ x y, Measurable (fun ω ↦ c ω x y))
  (hc_lf : ∀ ω, IsLocallyFiniteConductance (c ω))

/-- Quenched random-walk Markov kernel `ω ↦ markovChainLaw (dirac x₀) (infConductanceKernel (c ω))`
from an environment space `Ω` to path space `ℕ → α`. -/
noncomputable def rwQuenchedKernel : Kernel Ω (ℕ → α) where
  toFun ω := markovChainLaw (Measure.dirac x₀) (infConductanceKernel (c ω))
  measurable' := measurable_markovChainLaw_infConductanceKernel x₀ hc_meas hc_lf

/-- Function-level unfolding of `rwQuenchedKernel`. -/
theorem rwQuenchedKernel_def : ⇑(rwQuenchedKernel c x₀ hc_meas hc_lf) =
    fun ω ↦ markovChainLaw (Measure.dirac x₀) (infConductanceKernel (c ω)) := by rfl

/-- Pointwise evaluation of `rwQuenchedKernel`. -/
@[simp, grind =]
theorem rwQuenchedKernel_apply (ω : Ω) : rwQuenchedKernel c x₀ hc_meas hc_lf ω =
    markovChainLaw (Measure.dirac x₀) (infConductanceKernel (c ω)) := by rfl

/-- `rwQuenchedKernel` is a Markov kernel. -/
instance instIsMarkovKernelRwQuenchedKernel :
    IsMarkovKernel (rwQuenchedKernel c x₀ hc_meas hc_lf) :=
  ⟨fun ω ↦ by rw [rwQuenchedKernel_apply]; infer_instance⟩

/-- Joint environment-and-walk measure `S_0 = P_env ⊗ₘ rwQuenchedKernel`. -/
noncomputable def jointWalkMeasure : Measure (Ω × (ℕ → α)) :=
  P_env ⊗ₘ rwQuenchedKernel c x₀ hc_meas hc_lf

/-- Definitional unfolding of `jointWalkMeasure`. -/
theorem jointWalkMeasure_def : jointWalkMeasure P_env c x₀ hc_meas hc_lf =
    P_env ⊗ₘ rwQuenchedKernel c x₀ hc_meas hc_lf := by rfl

/-- Setwise evaluation of `jointWalkMeasure`. -/
@[simp, grind =]
theorem jointWalkMeasure_apply (s : Set (Ω × (ℕ → α))) :
    jointWalkMeasure P_env c x₀ hc_meas hc_lf s =
      (P_env ⊗ₘ rwQuenchedKernel c x₀ hc_meas hc_lf) s := by rfl

/-- `jointWalkMeasure` is a probability measure whenever `P_env` is a probability measure. -/
instance instIsProbabilityMeasureJointWalkMeasure [IsProbabilityMeasure P_env] :
    IsProbabilityMeasure (jointWalkMeasure P_env c x₀ hc_meas hc_lf) := by
  rw [jointWalkMeasure_def]; infer_instance

/-- Rectangle formula `S_0(F × G) = ∫⁻ ω in F, RW(ω)(G) dP_env`. -/
theorem jointWalkMeasure_prod [SFinite P_env] {F : Set Ω} {G : Set (ℕ → α)}
    (hF : MeasurableSet F) (hG : MeasurableSet G) :
    jointWalkMeasure P_env c x₀ hc_meas hc_lf (F ×ˢ G) =
      ∫⁻ ω in F, rwQuenchedKernel c x₀ hc_meas hc_lf ω G ∂P_env := by
  rw [jointWalkMeasure_def, Measure.compProd_apply_prod hF hG]

/-- Annealed random-walk path measure `S = rwQuenchedKernel ∘ₘ P_env`. -/
noncomputable def annealedWalkMeasure : Measure (ℕ → α) :=
  rwQuenchedKernel c x₀ hc_meas hc_lf ∘ₘ P_env

/-- Definitional unfolding of `annealedWalkMeasure`. -/
theorem annealedWalkMeasure_def : annealedWalkMeasure P_env c x₀ hc_meas hc_lf =
    rwQuenchedKernel c x₀ hc_meas hc_lf ∘ₘ P_env := by rfl

/-- Setwise evaluation of `annealedWalkMeasure`. -/
@[simp, grind =]
theorem annealedWalkMeasure_apply (s : Set (ℕ → α)) :
    annealedWalkMeasure P_env c x₀ hc_meas hc_lf s =
      (rwQuenchedKernel c x₀ hc_meas hc_lf ∘ₘ P_env) s := by rfl

/-- `annealedWalkMeasure` is a probability measure whenever `P_env` is a probability measure. -/
instance instIsProbabilityMeasureAnnealedWalkMeasure [IsProbabilityMeasure P_env] :
    IsProbabilityMeasure (annealedWalkMeasure P_env c x₀ hc_meas hc_lf) := by
  rw [annealedWalkMeasure_def]; infer_instance

/-- The annealed measure `S` is the path-space marginal of the joint measure `S_0`. -/
theorem annealedWalkMeasure_eq_snd_jointWalkMeasure [SFinite P_env] :
    (jointWalkMeasure P_env c x₀ hc_meas hc_lf).snd =
      annealedWalkMeasure P_env c x₀ hc_meas hc_lf := by
  rw [jointWalkMeasure_def, annealedWalkMeasure_def, Measure.snd_compProd]

/-- Specialization of `ae_annealed_iff_ae_quenched` to `annealedWalkMeasure`. -/
theorem ae_annealedWalkMeasure_iff_ae_quenched {E : (ℕ → α) → Prop}
    (hE : MeasurableSet {x | E x}) :
    (∀ᵐ x ∂annealedWalkMeasure P_env c x₀ hc_meas hc_lf, E x) ↔
      ∀ᵐ ω ∂P_env, ∀ᵐ x ∂rwQuenchedKernel c x₀ hc_meas hc_lf ω, E x :=
  Measure.ae_comp_iff hE

end QuenchedAndAnnealed

/-- First hitting time `T_n = min {k ≥ 0 : |X_k| = n}` of tree level `n` by a walk on `List ℕ`. -/
noncomputable def treeLevelHittingTime (n : ℕ) (ω : ℕ → List ℕ) : WithTop ℕ :=
  hittingAfter (fun k (x : ℕ → List ℕ) ↦ (x k).length) {n} 0 ω

/-- Function-level unfolding of `treeLevelHittingTime`. -/
theorem treeLevelHittingTime_def (n : ℕ) : treeLevelHittingTime n =
    hittingAfter (fun k (x : ℕ → List ℕ) ↦ (x k).length) {n} 0 := by rfl

/-- Pointwise evaluation of `treeLevelHittingTime`. -/
@[simp, grind =]
theorem treeLevelHittingTime_apply (n : ℕ) (ω : ℕ → List ℕ) : treeLevelHittingTime n ω =
    hittingAfter (fun k (x : ℕ → List ℕ) ↦ (x k).length) {n} 0 ω := by rfl

/-- Almost-sure linear speed `|X_n| / n → v` under a path measure `S` on `ℕ → List ℕ`. -/
def HasTreeWalkSpeed (S : Measure (ℕ → List ℕ)) (v : ℝ) : Prop :=
  ∀ᵐ x ∂S, Tendsto (fun n : ℕ ↦ ((x n).length : ℝ) / n) atTop (𝓝 v)

/-- Definitional unfolding of `HasTreeWalkSpeed`. -/
theorem hasTreeWalkSpeed_def (S : Measure (ℕ → List ℕ)) (v : ℝ) : HasTreeWalkSpeed S v =
    (∀ᵐ x ∂S, Tendsto (fun n : ℕ ↦ ((x n).length : ℝ) / n) atTop (𝓝 v)) := by rfl

/-- Characterization of `HasTreeWalkSpeed`. -/
@[simp, grind =]
theorem hasTreeWalkSpeed_iff (S : Measure (ℕ → List ℕ)) (v : ℝ) : HasTreeWalkSpeed S v ↔
    ∀ᵐ x ∂S, Tendsto (fun n : ℕ ↦ ((x n).length : ℝ) / n) atTop (𝓝 v) := by rfl

/-- Quenched-to-annealed almost-everywhere transfer for measurable path events. -/
theorem ae_annealed_iff_ae_quenched {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ : Measure Ω) (κ : Kernel Ω β) {E : β → Prop} (hE : MeasurableSet {x | E x}) :
    (∀ᵐ x ∂(κ ∘ₘ μ), E x) ↔ ∀ᵐ ω ∂μ, ∀ᵐ x ∂(κ ω), E x :=
  Measure.ae_comp_iff hE

end AmbientWalkAndLaws

end Papers.arxiv_2609_30648
