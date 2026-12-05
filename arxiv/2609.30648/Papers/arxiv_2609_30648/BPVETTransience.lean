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

public import PaperLib.Probability.BranchingProcess.UlamHarrisTree
public import PaperLib.Probability.BranchingProcess.LukasiewiczWalk
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Infinite
public import Papers.arxiv_2609_30648.BPVETGrowth
public import Papers.arxiv_2609_30648.RootedTreeWalk

import PaperLib.Probability.RandomWalk.ElectricalNetwork.NashWilliams
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Bounded-`BPVET` Transience and Trimmed-Tree Reduction for `BPVETw`

Formalizes the canonical level-cutset indexing and edge conductance network `bpvetConductance`
on Ulam–Harris branching trees, a direct standard-axiom proof of the bounded-`BPVET` transience
criterion (`ae_isTransient_bpvetLevelConductance`, Lyons 1992 Theorem 4.5 case) via the
normalized martingale subtree flow `bpvetSubtreeWeight`, and the trimmed-tree comparison
reduction `isTransient_bpvetConductance_of_shifted_transient` for `BPVETw`.

## Main declarations

* `bpvetLevelIndex`, `bpvetLevelIndex_mem_Icc`, `bpvetLevelIndex_injOn`, `bpvetLevelIndex_image`,
  `bpvetLevelIndex_replicate_zero`: canonical 1-indexed level ordering on `ulamHarrisGenFinset`.
* `bpvetConductance`, `isLocallyFiniteConductance_bpvet`,
  `connected_conductanceSupportGraph_bpvet`, `bpvetConductance_supp_le`,
  `levelCutConductance_bpvet`: `BPVETw` conductance network and level-cut identity.
* `bpvetLevelConductance`, `bpvetSubtreeWeight`, `ae_bpvetSubtreeWeight_conservation`,
  `ae_isTransient_bpvetLevelConductance`: subtree flow conservation and `a.s.` transience under
  summable `(M_{k+1} * c_{k+1})⁻¹`.
* `isTransient_bpvetConductance_of_shifted_transient`: deterministic trimmed-tree comparison.

## Source correspondence

`main__1_.tex` (`arXiv:2609.30648v1`), Section 3 (lines 321–329,
Figure 1, `treewimm3.png`).
-/

public section

namespace Papers.arxiv_2609_30648

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Canonical Ulam–Harris level indexing and `BPVET` conductance network -/
section LevelIndexingAndConductance

/-- Canonical 1-indexed lexicographic position of `v` in generation `v.length` of `ω`. -/
def bpvetLevelIndex (ω : List ℕ → ℕ) (v : List ℕ) : ℕ :=
  ((ulamHarrisGenFinset ω v.length).filter (fun u ↦ u < v)).card + 1
/-- Function-level unfolding of `bpvetLevelIndex`. -/
theorem bpvetLevelIndex_def (ω : List ℕ → ℕ) : bpvetLevelIndex ω = fun v ↦
    ((ulamHarrisGenFinset ω v.length).filter (fun u ↦ u < v)).card + 1 := by rfl
/-- Pointwise evaluation of `bpvetLevelIndex`. -/
@[simp, grind =] theorem bpvetLevelIndex_apply (ω : List ℕ → ℕ) (v : List ℕ) :
    bpvetLevelIndex ω v = ((ulamHarrisGenFinset ω v.length).filter (fun u ↦ u < v)).card + 1 :=
  by rfl
/-- `bpvetLevelIndex` is always at least `1`. -/
theorem one_le_bpvetLevelIndex (ω : List ℕ → ℕ) (v : List ℕ) : 1 ≤ bpvetLevelIndex ω v :=
  Nat.le_add_left 1 _

/-- For every alive vertex `v` at generation `k`, `bpvetLevelIndex ω v ∈ Icc 1 Z_k`. -/
theorem bpvetLevelIndex_mem_Icc {ω : List ℕ → ℕ} {k : ℕ} {v : List ℕ}
    (hv : v ∈ ulamHarrisGenFinset ω k) :
    bpvetLevelIndex ω v ∈ Finset.Icc 1 (ulamHarrisGenSize ω k) := by
  rw [Finset.mem_Icc, bpvetLevelIndex_apply, (mem_ulamHarrisGenFinset.mp hv).1]
  refine ⟨Nat.le_add_left 1 _, ?_⟩
  rw [← Finset.card_insert_of_notMem (by simp : v ∉ (ulamHarrisGenFinset ω k).filter (· < v)),
    ulamHarrisGenSize_apply]
  exact Finset.card_le_card fun _ hu ↦
    (Finset.mem_insert.mp hu).elim (fun h ↦ h ▸ hv) fun h ↦ (Finset.mem_filter.mp h).1

/-- `bpvetLevelIndex ω` is injective on generation `k`. -/
theorem bpvetLevelIndex_injOn (ω : List ℕ → ℕ) (k : ℕ) :
    Set.InjOn (bpvetLevelIndex ω) (ulamHarrisGenFinset ω k) := by
  have hlt {a b} (ha : a ∈ ulamHarrisGenFinset ω k) (hb : b ∈ ulamHarrisGenFinset ω k)
      (hab : a < b) : bpvetLevelIndex ω a < bpvetLevelIndex ω b := by
    rw [bpvetLevelIndex_apply, bpvetLevelIndex_apply, (mem_ulamHarrisGenFinset.mp ha).1,
      (mem_ulamHarrisGenFinset.mp hb).1, Nat.add_lt_add_iff_right]
    exact Finset.card_lt_card ⟨fun _ hw ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hab⟩, fun hsub ↦
      lt_irrefl a (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨ha, hab⟩))).2⟩
  intro u hu v hv huv
  rcases lt_trichotomy u v with h | rfl | h
  exacts [absurd huv (hlt hu hv h).ne, rfl, absurd huv.symm (hlt hv hu h).ne]

/-- `bpvetLevelIndex ω` maps `ulamHarrisGenFinset ω k` bijectively onto `Finset.Icc 1 Z_k`. -/
theorem bpvetLevelIndex_image (ω : List ℕ → ℕ) (k : ℕ) :
    (ulamHarrisGenFinset ω k).image (bpvetLevelIndex ω) = Finset.Icc 1 (ulamHarrisGenSize ω k) := by
  refine Finset.eq_of_subset_of_card_le (fun _ hℓ ↦ ?_) ?_
  · obtain ⟨_, hv, rfl⟩ := Finset.mem_image.mp hℓ; exact bpvetLevelIndex_mem_Icc hv
  · rw [Finset.card_image_of_injOn (bpvetLevelIndex_injOn ω k), Nat.card_Icc,
      ulamHarrisGenSize_apply]; omega

private lemma not_lt_replicate_zero {k : ℕ} {u : List ℕ} (hu : u.length = k) :
    ¬ (u < List.replicate k 0) := by
  induction u generalizing k with
  | nil => cases hu; simp
  | cons a t ih =>
    cases k with | zero => simp at hu | succ m =>
      intro (hlex : List.Lex (· < ·) (a :: t) (0 :: List.replicate m 0))
      cases hlex with
      | rel h => exact Nat.not_lt_zero a h
      | cons ht => exact ih (by simpa using hu) ht

/-- The leftmost word `List.replicate k 0` receives index `1` at generation `k`. -/
theorem bpvetLevelIndex_replicate_zero (ω : List ℕ → ℕ) (k : ℕ) :
    bpvetLevelIndex ω (List.replicate k 0) = 1 := by
  have hfilt : (ulamHarrisGenFinset ω (List.replicate k 0).length).filter
      (· < List.replicate k 0) = ∅ := Finset.filter_eq_empty_iff.mpr fun _ hu ↦
    not_lt_replicate_zero (by simpa using (mem_ulamHarrisGenFinset.mp hu).1)
  rw [bpvetLevelIndex_apply, hfilt, Finset.card_empty]

/-- Edge conductance on `ulamHarrisAliveSet ω` assigning `w |v| (bpvetLevelIndex ω v)` to each
parent-child edge `u → v = u ++ [i]` (`i < ω u`). -/
def bpvetConductance (ω : List ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0)
    (u v : ulamHarrisAliveSet ω) : ℝ≥0 :=
  if ∃ i < ω u.1, v.1 = u.1 ++ [i] then w v.1.length (bpvetLevelIndex ω v.1)
  else if ∃ i < ω v.1, u.1 = v.1 ++ [i] then w u.1.length (bpvetLevelIndex ω u.1)
  else 0
/-- Function-level unfolding of `bpvetConductance`. -/
theorem bpvetConductance_def (ω : List ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0) :
    bpvetConductance ω w = fun u v ↦
      if ∃ i < ω u.1, v.1 = u.1 ++ [i] then w v.1.length (bpvetLevelIndex ω v.1)
      else if ∃ i < ω v.1, u.1 = v.1 ++ [i] then w u.1.length (bpvetLevelIndex ω u.1)
      else 0 := by rfl
/-- Pointwise evaluation of `bpvetConductance`. -/
@[simp, grind =] theorem bpvetConductance_apply (ω : List ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0)
    (u v : ulamHarrisAliveSet ω) : bpvetConductance ω w u v =
      if ∃ i < ω u.1, v.1 = u.1 ++ [i] then w v.1.length (bpvetLevelIndex ω v.1)
      else if ∃ i < ω v.1, u.1 = v.1 ++ [i] then w u.1.length (bpvetLevelIndex ω u.1)
      else 0 := by rfl

/-- Symmetry of `bpvetConductance`. -/
theorem bpvetConductance_symm (ω : List ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0)
    (u v : ulamHarrisAliveSet ω) : bpvetConductance ω w u v = bpvetConductance ω w v u := by
  simp only [bpvetConductance_apply]
  by_cases h1 : ∃ i < ω u.1, v.1 = u.1 ++ [i]
  · simp [h1, show ¬ ∃ j < ω v.1, u.1 = v.1 ++ [j] from fun ⟨_, _, hj⟩ ↦ by
      obtain ⟨_, _, hi⟩ := h1; have := congrArg List.length (hi ▸ hj); simp at this]
  · by_cases h2 : ∃ j < ω v.1, u.1 = v.1 ++ [j] <;> simp [h1, h2]

/-- Child-edge evaluation of `bpvetConductance`. -/
theorem bpvetConductance_snoc {ω : List ℕ → ℕ} (w : ℕ → ℕ → ℝ≥0)
    {u v : ulamHarrisAliveSet ω} {i : ℕ} (hi : i < ω u.1) (hv : v.1 = u.1 ++ [i]) :
    bpvetConductance ω w u v = w v.1.length (bpvetLevelIndex ω v.1) := by
  rw [bpvetConductance_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨i, hi, hv⟩ h]

/-- Positive-conductance pairs in `bpvetConductance ω w` are edges of `aliveTreeGraph ω`. -/
theorem bpvetConductance_supp_le {ω : List ℕ → ℕ} {w : ℕ → ℕ → ℝ≥0}
    {u v : ulamHarrisAliveSet ω} (h : 0 < bpvetConductance ω w u v) :
    (aliveTreeGraph ω).Adj u v := by
  rw [bpvetConductance_apply] at h; rw [aliveTreeGraph_adj, ulamHarrisGraph_adj]
  split_ifs at h with h1 h2
  exacts [Or.inl ⟨h1.choose, h1.choose_spec.2⟩, Or.inr ⟨h2.choose, h2.choose_spec.2⟩,
    absurd h (lt_irrefl 0)]

/-- `bpvetConductance ω w` is a locally finite conductance network. -/
theorem isLocallyFiniteConductance_bpvet (ω : List ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0) :
    IsLocallyFiniteConductance (bpvetConductance ω w) :=
  isLocallyFiniteConductance_iff.mpr
    ⟨isConductanceNetwork_iff.mpr (bpvetConductance_symm ω w), fun u ↦
      ((aliveTreeGraph ω).neighborFinset u).finite_toSet.subset fun _ hv ↦
        Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr
          (bpvetConductance_supp_le (pos_iff_ne_zero.mpr hv)))⟩

/-- When all alive edges receive positive weights, the support graph of `bpvetConductance ω w`
is connected. -/
theorem connected_conductanceSupportGraph_bpvet (ω : List ℕ → ℕ) {w : ℕ → ℕ → ℝ≥0}
    (hw : ∀ k ≥ 1, ∀ ℓ ∈ Finset.Icc 1 (ulamHarrisGenSize ω k), 0 < w k ℓ) :
    (conductanceSupportGraph (bpvetConductance ω w)).Connected := by
  refine (connected_aliveTreeGraph ω).mono fun u v hadj ↦
    (conductanceSupportGraph_adj _ _ _).mpr ⟨hadj.ne, Or.inl ?_⟩
  have hpos {a b : ulamHarrisAliveSet ω} {i} (hi : b.1 = a.1 ++ [i]) :
      0 < bpvetConductance ω w a b := by
    rw [bpvetConductance_snoc w (mem_ulamHarrisAliveSet_snoc_iff.mp (hi ▸ b.2)).2 hi]
    exact hw b.1.length (by simp [hi]) _ (bpvetLevelIndex_mem_Icc (mem_ulamHarrisGenFinset.mpr
      ⟨rfl, b.2⟩))
  rcases (aliveTreeGraph_adj.trans ulamHarrisGraph_adj).mp hadj with ⟨_, hi⟩ | ⟨_, hi⟩
  · exact hpos hi
  · rw [bpvetConductance_symm]; exact hpos hi

private lemma nontrivial_ulamHarrisAliveSet {ω : List ℕ → ℕ} (h : 1 ≤ ω []) :
    Nontrivial (ulamHarrisAliveSet ω) :=
  ⟨⟨aliveRoot ω, ⟨[0], mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨nil_mem_ulamHarrisAliveSet ω, h⟩⟩,
    fun heq ↦ by simpa using congrArg Subtype.val heq⟩⟩

/-- Total cutset conductance of `bpvetConductance ω w` across level `k → k + 1` equals
`∑_{ℓ=1}^{Z_{k+1}} w_{k+1,ℓ}`. -/
theorem levelCutConductance_bpvet (ω : List ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0) (k : ℕ) :
    levelCutConductance (isTree_aliveTreeGraph ω) (aliveRoot ω) (bpvetConductance ω w) k =
      ∑ ℓ ∈ Finset.Icc 1 (ulamHarrisGenSize ω (k + 1)), (w (k + 1) ℓ : ℝ) := by
  classical
  let hT := isTree_aliveTreeGraph ω; let o := aliveRoot ω
  have hbij : (hT.levelFinset o (k + 1)).image Subtype.val = ulamHarrisGenFinset ω (k + 1) := by
    ext x; simp only [Finset.mem_image, hT.mem_levelFinset_iff, mem_ulamHarrisGenFinset,
      Subtype.exists]
    exact ⟨fun ⟨a, ha, hd, he⟩ ↦ he ▸ ⟨(dist_aliveRoot ω ⟨a, ha⟩) ▸ hd, ha⟩,
      fun ⟨hl, ha⟩ ↦ ⟨x, ha, by simpa [o, dist_aliveRoot] using hl, rfl⟩⟩
  rw [levelCutConductance_apply, show (∑ u ∈ hT.levelFinset o k, ∑ v ∈ hT.childrenFinset o u,
        (bpvetConductance ω w u v : ℝ)) = ∑ v ∈ (hT.levelFinset o k).biUnion
        (hT.childrenFinset o), (w (k + 1) (bpvetLevelIndex ω v.1) : ℝ) by
      rw [Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ hne
        ((hT.mem_childrenFinset_iff.mp hv₁).unique_parent (hT.mem_childrenFinset_iff.mp hv₂))]
      refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
      have hdu : u.1.length = k := by simpa [o, dist_aliveRoot] using hT.mem_levelFinset_iff.mp hu
      have hch := hT.mem_childrenFinset_iff.mp hv
      have hdv : v.1.length = k + 1 := by
        simpa [SimpleGraph.vertexLength_def, o, dist_aliveRoot, hdu] using hch.vertexLength_eq
      rcases aliveTreeGraph_adj.mp hch.adj with ⟨_, hi⟩ | ⟨_, hi⟩
      · rw [bpvetConductance_snoc w (mem_ulamHarrisAliveSet_snoc_iff.mp (hi ▸ v.2)).2 hi, hdv]
      · have := congrArg List.length hi; simp [hdu, hdv] at this; omega,
    ← hT.levelFinset_succ_eq_biUnion_childrenFinset o k,
    ← Finset.sum_image (f := fun v ↦ (w (k + 1) (bpvetLevelIndex ω v) : ℝ))
      (fun _ _ _ _ h ↦ Subtype.ext h),
    hbij, ← bpvetLevelIndex_image ω (k + 1),
    Finset.sum_image fun a ha b hb ↦ bpvetLevelIndex_injOn ω (k + 1) ha hb]

end LevelIndexingAndConductance

/-! ### 2. Bounded-`BPVET` transience theorem via martingale subtree flows -/
section MartingaleFlowTransience

/-- Level-dependent conductance on `ulamHarrisAliveSet ω` assigning `c |v|` to every edge
from `parent(v)` to `v`. -/
def bpvetLevelConductance (ω : List ℕ → ℕ) (c : ℕ → ℝ≥0) :
    ulamHarrisAliveSet ω → ulamHarrisAliveSet ω → ℝ≥0 := bpvetConductance ω (fun k _ ↦ c k)
/-- Function-level unfolding of `bpvetLevelConductance`. -/
theorem bpvetLevelConductance_def (ω : List ℕ → ℕ) (c : ℕ → ℝ≥0) :
    bpvetLevelConductance ω c = bpvetConductance ω (fun k _ ↦ c k) := by rfl
/-- Pointwise evaluation of `bpvetLevelConductance`. -/
@[simp, grind =] theorem bpvetLevelConductance_apply (ω : List ℕ → ℕ) (c : ℕ → ℝ≥0)
    (u v : ulamHarrisAliveSet ω) :
    bpvetLevelConductance ω c u v = bpvetConductance ω (fun k _ ↦ c k) u v := by rfl

/-- `bpvetLevelConductance ω c` is locally finite. -/
theorem isLocallyFiniteConductance_bpvetLevelConductance (ω : List ℕ → ℕ) (c : ℕ → ℝ≥0) :
    IsLocallyFiniteConductance (bpvetLevelConductance ω c) :=
  isLocallyFiniteConductance_bpvet ω (fun k _ ↦ c k)

/-- When `c k > 0` for all `k ≥ 1`, the support graph of `bpvetLevelConductance ω c` is
connected. -/
theorem connected_conductanceSupportGraph_bpvetLevelConductance (ω : List ℕ → ℕ)
    {c : ℕ → ℝ≥0} (hc : ∀ k ≥ 1, 0 < c k) :
    (conductanceSupportGraph (bpvetLevelConductance ω c)).Connected :=
  connected_conductanceSupportGraph_bpvet ω fun k hk _ _ ↦ hc k hk

/-- Normalized martingale subtree weight `θ(ω, v) = W_∞^{(|v|)}(shift v ω) / M_{|v|}`. -/
noncomputable def bpvetSubtreeWeight (μ : ℕ → Measure ℕ) (v : List ℕ) (ω : List ℕ → ℕ) : ℝ :=
  bpvetMartingaleLimit (fun n ↦ μ (v.length + n)) (ulamHarrisShift v ω) / bpvetMeanSize μ v.length
/-- Function-level unfolding of `bpvetSubtreeWeight`. -/
theorem bpvetSubtreeWeight_def (μ : ℕ → Measure ℕ) (v : List ℕ) : bpvetSubtreeWeight μ v =
    fun ω ↦ bpvetMartingaleLimit (fun n ↦ μ (v.length + n)) (ulamHarrisShift v ω) /
      bpvetMeanSize μ v.length := by rfl
/-- Pointwise evaluation of `bpvetSubtreeWeight`. -/
@[simp, grind =] theorem bpvetSubtreeWeight_apply (μ : ℕ → Measure ℕ) (v : List ℕ)
    (ω : List ℕ → ℕ) : bpvetSubtreeWeight μ v ω =
      bpvetMartingaleLimit (fun n ↦ μ (v.length + n)) (ulamHarrisShift v ω) /
        bpvetMeanSize μ v.length := by rfl
/-- At the root `[]`, `bpvetSubtreeWeight μ [] ω` equals `bpvetMartingaleLimit μ ω`. -/
theorem bpvetSubtreeWeight_nil (μ : ℕ → Measure ℕ) (ω : List ℕ → ℕ) :
    bpvetSubtreeWeight μ [] ω = bpvetMartingaleLimit μ ω := by simp [bpvetSubtreeWeight_apply]

@[instance_reducible] private def rMeas (S : Set (List ℕ)) : MeasurableSpace (List ℕ → ℕ) :=
  MeasurableSpace.comap (fun ω (v : S) ↦ ω v.1) inferInstance
private lemma rMeas_le (S : Set (List ℕ)) : rMeas S ≤ MeasurableSpace.pi :=
  (measurable_pi_iff.mpr fun v ↦ measurable_pi_apply v.1).comap_le
private lemma mCoord {S : Set (List ℕ)} {u : List ℕ} (hu : u ∈ S) :
    Measurable[rMeas S] (fun ω : List ℕ → ℕ ↦ ω u) := (measurable_pi_apply (⟨u, hu⟩ : S)).comp
  (Measurable.of_comap_le (f := fun (ω : List ℕ → ℕ) (v : S) ↦ ω v.1) le_rfl)
private lemma mAliveLt (n : ℕ) {v : List ℕ} (hv : v.length ≤ n) :
    Measurable[rMeas {w | w.length < n}] (fun ω : List ℕ → ℕ ↦ ulamHarrisAlive ω v) := by
  induction v using List.reverseRecOn with
  | nil => simp [ulamHarrisAlive_nil]
  | append_singleton w i ih =>
    have hw : w.length < n := by simp at hv; omega
    exact (show (fun ω ↦ ulamHarrisAlive ω (w ++ [i])) = fun ω ↦
        ulamHarrisAlive ω w && decide (i < ω w) from funext fun ω ↦ ulamHarrisAlive_snoc ..) ▸
      (measurable_of_countable fun p : Bool × ℕ ↦ p.1 && decide (i < p.2)).comp
        ((ih hw.le).prodMk (mCoord hw))
private lemma measurableSet_ulamHarrisAlive (v : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | ulamHarrisAlive ω v = true} :=
  rMeas_le _ _ ((mAliveLt v.length le_rfl) (measurableSet_singleton true))
private lemma mShiftPrefix (v : List ℕ) : @Measurable (List ℕ → ℕ) (List ℕ → ℕ)
    (rMeas {w | v <+: w}) MeasurableSpace.pi (ulamHarrisShift v) :=
  (@measurable_pi_iff _ _ _ (rMeas {w | v <+: w}) _ _).mpr fun s ↦ by
    simpa only [ulamHarrisShift_apply] using mCoord (S := {w | v <+: w}) ⟨s, rfl⟩
private lemma measurable_bpvetMartingaleLimit (μ : ℕ → Measure ℕ) :
    Measurable (bpvetMartingaleLimit μ) :=
  ((show bpvetMartingaleLimit μ = bpvetFiltration.limitProcess (bpvetNormSize μ)
      (bpvetTreeMeasure μ) from funext (bpvetMartingaleLimit_def μ)) ▸
    bpvetFiltration.stronglyMeasurable_limitProcess.mono (iSup_le bpvetFiltration.le)).measurable
private lemma hasBoundedOffspringSupport_shift {μ : ℕ → Measure ℕ} {D : ℕ}
    (hD : HasBoundedOffspringSupport μ D) (k : ℕ) :
    HasBoundedOffspringSupport (fun n ↦ μ (k + n)) D := hasBoundedOffspringSupport_iff.mpr
  ⟨(hasBoundedOffspringSupport_iff.mp hD).1, fun _ ↦ (hasBoundedOffspringSupport_iff.mp hD).2 _⟩

private lemma lintegral_sq_bpvetMartingaleLimit_le {μ : ℕ → Measure ℕ}
    [∀ n, IsProbabilityMeasure (μ n)] {D : ℕ} (hD : HasBoundedOffspringSupport μ D) :
    ∫⁻ ω, ENNReal.ofReal ((bpvetMartingaleLimit μ ω) ^ 2) ∂(bpvetTreeMeasure μ) ≤
      ENNReal.ofReal D := by
  have hae := (ae_tendsto_bpvetNormSize hD).mono fun ω hω ↦
    (((ENNReal.continuous_ofReal.comp (continuous_pow 2)).tendsto _).comp hω).liminf_eq.symm
  dsimp only [Function.comp_def] at hae; rw [lintegral_congr_ae hae]
  refine (lintegral_liminf_le fun n ↦ ENNReal.measurable_ofReal.comp
    ((measurable_bpvetNormSize μ n).pow_const 2)).trans
    (liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun n ↦ ?_)))
  have hbound : Integrable (fun ω ↦ (bpvetNormSize μ n ω) ^ 2) (bpvetTreeMeasure μ) := by
    refine Integrable.of_mem_Icc 0 ((D : ℝ) ^ (2 * n))
      ((measurable_bpvetNormSize μ n).pow_const 2).aemeasurable
      ((ae_forall_one_le_and_le_bpvetTreeMeasure hD).mono fun ω hω ↦ ⟨sq_nonneg _, ?_⟩)
    have hle : bpvetNormSize μ n ω ≤ (D : ℝ) ^ n := by
      rw [bpvetNormSize_apply]
      have hZ : ulamHarrisGenSize ω n ≤ D ^ n :=
        ulamHarrisGenSize_le_pow (D := D) (n := n) fun v _ ↦ (hω v).2
      exact (div_le_self (Nat.cast_nonneg _) (one_le_bpvetMeanSize hD n)).trans
        (by exact_mod_cast hZ)
    exact (pow_le_pow_left₀ (bpvetNormSize_nonneg hD n ω) hle 2).trans_eq
      (by rw [← pow_mul, mul_comm])
  dsimp only [Function.comp_def]
  rw [← ofReal_integral_eq_lintegral_ofReal hbound (.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (integral_sq_bpvetNormSize_le hD n)

private lemma bpvetMeanSize_shift_succ (μ : ℕ → Measure ℕ) (k m : ℕ) :
    bpvetMeanSize (fun n ↦ μ (k + n)) (m + 1) =
      bpvetOffspringMean μ k * bpvetMeanSize (fun n ↦ μ (k + 1 + n)) m := by
  simp only [bpvetMeanSize_apply, Finset.prod_range_succ', mul_comm _ (bpvetOffspringMean _ 0)]
  exact congrArg₂ (· * ·) (by simp [bpvetOffspringMean_apply]) (Finset.prod_congr rfl fun j _ ↦ by
    simp [bpvetOffspringMean_apply, Nat.add_assoc k 1 j, Nat.add_comm 1 j])

/-- Almost surely under `bpvetTreeMeasure μ`, the subtree weights `bpvetSubtreeWeight μ u ω`
are nonnegative and satisfy exact branching flow conservation at every word `u : List ℕ`. -/
theorem ae_bpvetSubtreeWeight_conservation {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)]
    {D : ℕ} (hD : HasBoundedOffspringSupport μ D) :
    ∀ᵐ ω ∂(bpvetTreeMeasure μ), ∀ u : List ℕ, 0 ≤ bpvetSubtreeWeight μ u ω ∧
      bpvetSubtreeWeight μ u ω = ∑ i ∈ Finset.range (ω u), bpvetSubtreeWeight μ (u ++ [i]) ω := by
  filter_upwards [ae_all_iff.mpr fun v ↦
      (MeasurePreserving.mk (measurable_ulamHarrisShift v)
        (bpvetTreeMeasure_map_ulamHarrisShift μ v)).quasiMeasurePreserving.ae
        ((ae_tendsto_bpvetNormSize (hasBoundedOffspringSupport_shift hD _)).and
          ((ae_tendsto_bpvetNormSize (hasBoundedOffspringSupport_shift hD _)).mono fun η hη ↦
            ge_of_tendsto hη (.of_forall fun m ↦ bpvetNormSize_nonneg
              (hasBoundedOffspringSupport_shift hD _) m η)))] with ω hω u
  refine ⟨div_nonneg (hω u).2 (bpvetMeanSize_pos hD u.length).le, ?_⟩
  have hcongr (m : ℕ) : bpvetNormSize (fun n ↦ μ (u.length + n)) (m + 1) (ulamHarrisShift u ω) =
      (bpvetOffspringMean μ u.length)⁻¹ * ∑ i ∈ Finset.range (ω u), bpvetNormSize
        (fun n ↦ μ ((u ++ [i]).length + n)) m (ulamHarrisShift (u ++ [i]) ω) := by
    simp only [bpvetNormSize_apply, ulamHarrisGenSize_succ_eq_sum_ulamHarrisShift,
      ulamHarrisShift_apply, List.append_nil, Nat.cast_sum, bpvetMeanSize_shift_succ,
      List.length_append, List.length_singleton, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul,
      mul_inv]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← ulamHarrisShift_append]; ring
  rw [bpvetSubtreeWeight_apply, tendsto_nhds_unique (((hω u).1.comp (tendsto_add_atTop_nat 1)).congr
      hcongr) ((tendsto_const_nhds (x := (bpvetOffspringMean μ u.length)⁻¹)).mul
      (tendsto_finsetSum (Finset.range (ω u)) fun i _ ↦ (hω (u ++ [i])).1)), div_eq_mul_inv,
    mul_right_comm, ← mul_inv, mul_comm (bpvetOffspringMean μ u.length), ← bpvetMeanSize_succ,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [bpvetSubtreeWeight_apply, List.length_append, List.length_singleton, div_eq_mul_inv,
      mul_comm]

private noncomputable def bpvetMartingaleFlow (μ : ℕ → Measure ℕ) (ω : List ℕ → ℕ)
    (u v : ulamHarrisAliveSet ω) : ℝ :=
  if ∃ i < ω u.1, v.1 = u.1 ++ [i] then bpvetSubtreeWeight μ v.1 ω / bpvetMartingaleLimit μ ω
  else if ∃ i < ω v.1, u.1 = v.1 ++ [i] then
    -(bpvetSubtreeWeight μ u.1 ω / bpvetMartingaleLimit μ ω) else 0
private lemma bpvetMartingaleFlow_anti (μ : ℕ → Measure ℕ) (ω : List ℕ → ℕ)
    (u v : ulamHarrisAliveSet ω) : bpvetMartingaleFlow μ ω u v = -bpvetMartingaleFlow μ ω v u := by
  simp only [bpvetMartingaleFlow]; by_cases h1 : ∃ i < ω u.1, v.1 = u.1 ++ [i]
  · simp [h1, show ¬ ∃ j < ω v.1, u.1 = v.1 ++ [j] from fun ⟨_, _, hj⟩ ↦ by
      obtain ⟨_, _, hi⟩ := h1; have := congrArg List.length (hi ▸ hj); simp at this]
  · by_cases h2 : ∃ j < ω v.1, u.1 = v.1 ++ [j] <;> simp [h1, h2]
private def childFinset (ω : List ℕ → ℕ) (u : ulamHarrisAliveSet ω) :
    Finset (ulamHarrisAliveSet ω) := (Finset.range (ω u.1)).attach.image fun i ↦
  ⟨u.1 ++ [i.1], mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨u.2, Finset.mem_range.mp i.2⟩⟩
private lemma mem_childFinset {ω : List ℕ → ℕ} {u v : ulamHarrisAliveSet ω} :
    v ∈ childFinset ω u ↔ ∃ i < ω u.1, v.1 = u.1 ++ [i] := by
  simp only [childFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range, Subtype.ext_iff]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h.symm⟩⟩
private lemma sum_childFinset_bpvetMartingaleFlow {μ : ℕ → Measure ℕ} (ω : List ℕ → ℕ)
    (u : ulamHarrisAliveSet ω) : ∑ v ∈ childFinset ω u, bpvetMartingaleFlow μ ω u v =
      (∑ i ∈ Finset.range (ω u.1), bpvetSubtreeWeight μ (u.1 ++ [i]) ω) /
        bpvetMartingaleLimit μ ω := by
  rw [childFinset, Finset.sum_image fun _ _ _ _ hab ↦ Subtype.ext (List.singleton_inj.mp
      (List.append_cancel_left (congrArg Subtype.val hab))), Finset.sum_div,
    ← Finset.sum_attach (Finset.range (ω u.1)) fun i ↦
      bpvetSubtreeWeight μ (u.1 ++ [i]) ω / bpvetMartingaleLimit μ ω]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [bpvetMartingaleFlow]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨i.1, Finset.mem_range.mp i.2, rfl⟩ h]

private lemma isUnitFlowToInf_bpvetMartingaleFlow {μ : ℕ → Measure ℕ}
    {ω : List ℕ → ℕ} {c : ℕ → ℝ≥0} (hc_pos : ∀ k ≥ 1, 0 < c k)
    (hW_pos : 0 < bpvetMartingaleLimit μ ω) (hcons : ∀ u : List ℕ, bpvetSubtreeWeight μ u ω =
      ∑ i ∈ Finset.range (ω u), bpvetSubtreeWeight μ (u ++ [i]) ω) :
    IsUnitFlowToInf (bpvetLevelConductance ω c) (aliveRoot ω) (bpvetMartingaleFlow μ ω) := by
  refine isUnitFlowToInf_iff.mpr ⟨bpvetMartingaleFlow_anti μ ω, fun u v hc0 ↦ ?_, ?_, fun u hu ↦ ?_⟩
  · simp only [bpvetMartingaleFlow]; split_ifs with h1 h2
    · obtain ⟨i, hi, hv⟩ := h1; rw [bpvetLevelConductance_apply, bpvetConductance_snoc _ hi hv]
        at hc0; exact absurd hc0 (hc_pos v.1.length (by simp [hv])).ne'
    · obtain ⟨i, hi, hu'⟩ := h2; rw [bpvetLevelConductance_apply, bpvetConductance_symm,
        bpvetConductance_snoc _ hi hu'] at hc0
      exact absurd hc0 (hc_pos u.1.length (by simp [hu'])).ne'
    · rfl
  · have hsupp : Function.support (bpvetMartingaleFlow μ ω (aliveRoot ω)) ⊆
        (childFinset ω (aliveRoot ω) : Set _) := fun v hv ↦ by
      rw [Function.mem_support, ne_eq, bpvetMartingaleFlow] at hv
      rw [Finset.mem_coe, mem_childFinset]; split_ifs at hv with h1 h2
      exacts [h1, by obtain ⟨_, _, hi⟩ := h2; rw [aliveRoot_coe] at hi; simp at hi, absurd rfl hv]
    rw [finsum_eq_sum_of_support_subset _ hsupp, sum_childFinset_bpvetMartingaleFlow, aliveRoot_coe,
      show ∑ i ∈ Finset.range (ω []), bpvetSubtreeWeight μ ([] ++ [i]) ω =
        bpvetMartingaleLimit μ ω from by simpa [bpvetSubtreeWeight_nil] using (hcons []).symm,
      div_self hW_pos.ne']
  · have hune : u.1 ≠ [] := fun h ↦ hu (Subtype.ext h); let p := u.1.dropLast
    have huj : u.1 = p ++ [u.1.getLast hune] := (List.dropLast_append_getLast hune).symm
    let par : ulamHarrisAliveSet ω :=
      ⟨p, mem_ulamHarrisAliveSet_of_prefix (List.dropLast_prefix u.1) u.2⟩
    have hpar_not : ¬ ∃ i < ω u.1, par.1 = u.1 ++ [i] := fun ⟨_, _, hi⟩ ↦ by
      have := congrArg List.length hi; simp [par, p, List.length_dropLast] at this
    have hsupp : Function.support (bpvetMartingaleFlow μ ω u) ⊆
        ((insert par (childFinset ω u) : Finset _) : Set _) := fun v hv ↦ by
      simp only [Function.mem_support, ne_eq, bpvetMartingaleFlow] at hv
      rw [Finset.mem_coe, Finset.mem_insert, mem_childFinset]; split_ifs at hv with h1 h2
      exacts [Or.inr h1, Or.inl (Subtype.ext (by
        obtain ⟨_, _, hu_eq⟩ := h2; simpa [p] using (congrArg List.dropLast hu_eq).symm)),
        absurd rfl hv]
    rw [finsum_eq_sum_of_support_subset _ hsupp,
      Finset.sum_insert (fun h ↦ hpar_not (mem_childFinset.mp h)),
      show bpvetMartingaleFlow μ ω u par =
          -(bpvetSubtreeWeight μ u.1 ω / bpvetMartingaleLimit μ ω) from by
        simp only [bpvetMartingaleFlow]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpar_not,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨u.1.getLast hune,
            (mem_ulamHarrisAliveSet_snoc_iff.mp (huj ▸ u.2)).2, huj⟩ h],
      sum_childFinset_bpvetMartingaleFlow, ← hcons u.1, neg_add_cancel]

private noncomputable def bpvetSubtreeTerm (μ : ℕ → Measure ℕ) (c : ℕ → ℝ≥0)
    (v : List ℕ) (ω : List ℕ → ℕ) : ℝ≥0∞ :=
  if ulamHarrisAlive ω v ∧ 1 ≤ v.length then
    ENNReal.ofReal ((bpvetSubtreeWeight μ v ω) ^ 2 / (c v.length : ℝ))
  else 0
private lemma measurable_bpvetSubtreeTerm (μ : ℕ → Measure ℕ) (c : ℕ → ℝ≥0) (v : List ℕ) :
    Measurable (bpvetSubtreeTerm μ c v) := by
  by_cases hv : 1 ≤ v.length
  · rw [show bpvetSubtreeTerm μ c v = fun ω ↦ if ulamHarrisAlive ω v = true then
        ENNReal.ofReal ((bpvetSubtreeWeight μ v ω) ^ 2 / (c v.length : ℝ)) else 0 from
      funext fun ω ↦ by simp only [bpvetSubtreeTerm, hv, and_true]]
    exact Measurable.ite (measurableSet_ulamHarrisAlive v) (ENNReal.measurable_ofReal.comp
      ((((measurable_bpvetMartingaleLimit _).comp (measurable_ulamHarrisShift v)).div_const
        _).pow_const 2 |>.div_const _)) measurable_const
  · exact (show bpvetSubtreeTerm μ c v = 0 from funext fun ω ↦ by simp [bpvetSubtreeTerm, hv]) ▸
      measurable_const

private lemma flowEnergy_bpvetMartingaleFlow_eq {μ : ℕ → Measure ℕ} (ω : List ℕ → ℕ)
    {c : ℕ → ℝ≥0} (hc_pos : ∀ k ≥ 1, 0 < c k) :
    flowEnergy (bpvetLevelConductance ω c) (bpvetMartingaleFlow μ ω) =
      ENNReal.ofReal ((bpvetMartingaleLimit μ ω) ^ 2)⁻¹ *
        ∑' v : List ℕ, bpvetSubtreeTerm μ c v ω := by
  rw [flowEnergy_def]
  let g : ulamHarrisAliveSet ω × ulamHarrisAliveSet ω → ℝ≥0∞ := fun p ↦
    if (bpvetLevelConductance ω c p.1 p.2 : ℝ) = 0 then 0 else ENNReal.ofReal
      ((bpvetMartingaleFlow μ ω p.1 p.2) ^ 2 / (bpvetLevelConductance ω c p.1 p.2 : ℝ))
  let NonRoot := {v : ulamHarrisAliveSet ω // v.1 ≠ []}
  let par (v : NonRoot) : ulamHarrisAliveSet ω :=
    ⟨v.1.1.dropLast, mem_ulamHarrisAliveSet_of_prefix (List.dropLast_prefix v.1.1) v.1.2⟩
  let e : NonRoot ⊕ NonRoot → ulamHarrisAliveSet ω × ulamHarrisAliveSet ω :=
    Sum.elim (fun v ↦ (par v, v.1)) (fun v ↦ (v.1, par v))
  have he_inj : Function.Injective e := by
    have hne (a b : NonRoot) (h : (par a, a.1) = (b.1, par b)) : False := by
      have hl := congrArg (fun p : _ × _ ↦ (p.1.1.length, p.2.1.length)) h
      have := List.length_pos_iff.mpr a.2; simp [par, List.length_dropLast] at hl; omega
    rintro (v₁ | v₁) (v₂ | v₂) h <;> dsimp only [e] at h
    exacts [congrArg Sum.inl (Subtype.ext (Prod.ext_iff.mp h).2), absurd h (hne v₁ v₂),
      absurd h.symm (hne v₂ v₁), congrArg Sum.inr (Subtype.ext (Prod.ext_iff.mp h).1)]
  have hg_out (p) (hp : p ∉ Set.range e) : g p = 0 := by
    dsimp only [g]; split_ifs with hc0; · rfl
    suffices bpvetMartingaleFlow μ ω p.1 p.2 = 0 by simp [this]
    simp only [bpvetMartingaleFlow]; split_ifs with h1 h2
    · obtain ⟨_, _, hv⟩ := h1; exact absurd ⟨Sum.inl ⟨p.2, hv ▸ by simp⟩,
        Prod.ext (Subtype.ext (by dsimp only [e, par]; simp [hv])) rfl⟩ hp
    · obtain ⟨_, _, hu⟩ := h2; exact absurd ⟨Sum.inr ⟨p.1, hu ▸ by simp⟩,
        Prod.ext rfl (Subtype.ext (by dsimp only [e, par]; simp [hu]))⟩ hp
    · rfl
  have hval (v : NonRoot) : g (par v, v.1) = ENNReal.ofReal ((bpvetMartingaleLimit μ ω) ^ 2)⁻¹ *
      bpvetSubtreeTerm μ c v.1.1 ω ∧ g (v.1, par v) = g (par v, v.1) := by
    have hv_eq : v.1.1 = (par v).1 ++ [v.1.1.getLast v.2] := (List.dropLast_append_getLast v.2).symm
    have hi_lt := (mem_ulamHarrisAliveSet_snoc_iff.mp (hv_eq ▸ v.1.2)).2
    have hlen : 1 ≤ v.1.1.length := List.length_pos_iff.mpr v.2
    refine ⟨?_, by dsimp only [g]; rw [(isLocallyFiniteConductance_bpvetLevelConductance ω c).symm
        v.1 (par v), bpvetMartingaleFlow_anti, neg_sq]⟩
    dsimp only [g]
    rw [show bpvetLevelConductance ω c (par v) v.1 = c v.1.1.length by
          rw [bpvetLevelConductance_apply, bpvetConductance_snoc _ hi_lt hv_eq],
      ite_eq_right_iff.mpr fun h ↦ absurd h (NNReal.coe_pos.mpr (hc_pos _ hlen)).ne',
      show bpvetMartingaleFlow μ ω (par v) v.1 =
          bpvetSubtreeWeight μ v.1.1 ω / bpvetMartingaleLimit μ ω by
        simp only [bpvetMartingaleFlow]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨v.1.1.getLast v.2, hi_lt, hv_eq⟩ h],
      bpvetSubtreeTerm, ite_eq_left_iff.mpr fun h ↦
        absurd ⟨mem_ulamHarrisAliveSet_iff.mp v.1.2, hlen⟩ h,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))]
    congr 1; ring
  have hsum_nr : ∑' v : NonRoot, bpvetSubtreeTerm μ c v.1.1 ω =
      ∑' v : List ℕ, bpvetSubtreeTerm μ c v ω := Function.Injective.tsum_eq
    (g := fun v : NonRoot ↦ v.1.1) (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
    (f := fun w ↦ bpvetSubtreeTerm μ c w ω) fun w hw ↦ by
      simp only [Function.mem_support, ne_eq, bpvetSubtreeTerm] at hw; split_ifs at hw with h
      exacts [⟨⟨⟨w, h.1⟩, List.length_pos_iff.mp h.2⟩, rfl⟩, absurd rfl hw]
  change (1 / 2 : ℝ≥0∞) * ∑' p, g p = _
  rw [(he_inj.tsum_eq fun p hp ↦ by by_contra h; exact hp (hg_out p h)).symm,
    CompleteLattice.summable.tsum_sum CompleteLattice.summable]
  dsimp only [e]; simp_rw [Sum.elim_inl, Sum.elim_inr, fun v ↦ (hval v).2, fun v ↦ (hval v).1,
    ← two_mul, ← mul_assoc, show (1 / 2 : ℝ≥0∞) * 2 = 1 by rw [one_div,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top], one_mul, ENNReal.tsum_mul_left,
    hsum_nr]

private lemma lintegral_bpvetSubtreeTerm_le {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)]
    {D : ℕ} (hD : HasBoundedOffspringSupport μ D) {c : ℕ → ℝ≥0} (v : List ℕ) (hv : 1 ≤ v.length) :
    ∫⁻ ω, bpvetSubtreeTerm μ c v ω ∂(bpvetTreeMeasure μ) ≤
      bpvetTreeMeasure μ {ω | ulamHarrisAlive ω v = true} *
        ENNReal.ofReal (D / ((bpvetMeanSize μ v.length) ^ 2 * (c v.length : ℝ))) := by
  let P := bpvetTreeMeasure μ; let μv : ℕ → Measure ℕ := fun n ↦ μ (v.length + n)
  let K : ℝ := ((bpvetMeanSize μ v.length) ^ 2 * (c v.length : ℝ))⁻¹
  let f : (List ℕ → ℕ) → ℝ≥0∞ := ({ω : List ℕ → ℕ | ulamHarrisAlive ω v = true}).indicator 1
  let g := fun ω ↦ ENNReal.ofReal ((bpvetMartingaleLimit μv (ulamHarrisShift v ω)) ^ 2)
  have hf_meas : Measurable[rMeas {w | w.length < v.length}] f :=
    measurable_const.indicator ((mAliveLt v.length le_rfl) (measurableSet_singleton true))
  have hg_meas : Measurable[rMeas {w | v <+: w}] g :=
    (ENNReal.measurable_ofReal.comp ((measurable_bpvetMartingaleLimit μv).pow_const 2)).comp
      (mShiftPrefix v)
  have hind := (IndepFun_iff_Indep _ _ _).mp ((iIndepFun_eval_bpvetTreeMeasure μ).indepFun_set
    {w | w.length < v.length} {w | v <+: w} (Set.disjoint_left.mpr fun w hw1 ⟨_, hs⟩ ↦ by
      have := congrArg List.length hs; rw [List.length_append] at this
      change w.length < v.length at hw1; omega) fun _ ↦ measurable_pi_apply _)
  have heq (ω) : bpvetSubtreeTerm μ c v ω = ENNReal.ofReal K * (f ω * g ω) := by
    simp only [bpvetSubtreeTerm, hv, and_true, f, g, K, bpvetSubtreeWeight_apply,
      Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    by_cases ha : ulamHarrisAlive ω v = true
    · simp only [ha, ↓reduceIte, one_mul, div_pow, div_div, ← ENNReal.ofReal_mul (inv_nonneg.mpr
        (mul_nonneg (sq_nonneg _) (NNReal.coe_nonneg _)))]; congr 1; ring
    · simp [ha]
  simp_rw [heq]
  rw [lintegral_const_mul _ ((hf_meas.mono (rMeas_le _) le_rfl).fun_mul
      (hg_meas.mono (rMeas_le _) le_rfl)),
    lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (rMeas_le _) (rMeas_le _) hind hf_meas hg_meas,
    lintegral_indicator_one (measurableSet_ulamHarrisAlive v),
    show ∫⁻ ω, g ω ∂P = ∫⁻ η, ENNReal.ofReal ((bpvetMartingaleLimit μv η) ^ 2)
        ∂(bpvetTreeMeasure μv) from by
      simpa only [g, Function.comp_def] using MeasurePreserving.lintegral_comp
        ⟨measurable_ulamHarrisShift v, bpvetTreeMeasure_map_ulamHarrisShift μ v⟩
        (ENNReal.measurable_ofReal.comp ((measurable_bpvetMartingaleLimit μv).pow_const 2))]
  have hsq := lintegral_sq_bpvetMartingaleLimit_le (hasBoundedOffspringSupport_shift hD v.length)
  calc _ ≤ ENNReal.ofReal K * (P {ω | ulamHarrisAlive ω v = true} * ENNReal.ofReal D) := by gcongr
    _ = _ := by dsimp only [P]; rw [mul_left_comm, mul_comm (ENNReal.ofReal K),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg D)]; simp [K, div_eq_mul_inv]

private lemma ae_tsum_bpvetSubtreeTerm_lt_top {μ : ℕ → Measure ℕ}
    [∀ n, IsProbabilityMeasure (μ n)] {D : ℕ} (hD : HasBoundedOffspringSupport μ D)
    {c : ℕ → ℝ≥0} (hc_pos : ∀ k ≥ 1, 0 < c k)
    (hsum : Summable (fun k : ℕ ↦ 1 / (bpvetMeanSize μ (k + 1) * (c (k + 1) : ℝ)))) :
    ∀ᵐ ω ∂(bpvetTreeMeasure μ), ∑' v : List ℕ, bpvetSubtreeTerm μ c v ω < ⊤ := by
  let P := bpvetTreeMeasure μ
  refine ae_lt_top (Measurable.tsum fun v ↦ measurable_bpvetSubtreeTerm μ c v) ?_
  rw [lintegral_tsum fun v ↦ (measurable_bpvetSubtreeTerm μ c v).aemeasurable]
  have hts : (∑' v : List ℕ, ∫⁻ ω, bpvetSubtreeTerm μ c v ω ∂P) = ∑' n : ℕ,
      ∑' v : {v : List ℕ // v.length = n + 1}, ∫⁻ ω, bpvetSubtreeTerm μ c v.1 ω ∂P := by
    rw [← (Equiv.sigmaFiberEquiv (List.length : List ℕ → ℕ)).tsum_eq
        (fun v ↦ ∫⁻ ω, bpvetSubtreeTerm μ c v ω ∂P), tsum_sigma']
    exact (Nat.succ_injective.tsum_eq fun k hk ↦ by cases k with
      | zero => exact absurd (tsum_eq_zero_iff.mpr fun v ↦ by simp [bpvetSubtreeTerm, v.2]) hk
      | succ m => exact ⟨m, rfl⟩).symm
  have hlvl (n : ℕ) : (∑' v : {v : List ℕ // v.length = n + 1},
      ∫⁻ ω, bpvetSubtreeTerm μ c v.1 ω ∂P) ≤
      ENNReal.ofReal (D / (bpvetMeanSize μ (n + 1) * (c (n + 1) : ℝ))) := by
    refine (tsum_le_tsum fun v : {v : List ℕ // v.length = n + 1} ↦ (lintegral_bpvetSubtreeTerm_le
      hD (c := c) v.1 (by rw [v.2]; exact Nat.le_add_left 1 n)).trans_eq (by rw [v.2])).trans_eq ?_
    have hsum_P : (∑' v : {v : List ℕ // v.length = n + 1}, P {ω | ulamHarrisAlive ω v.1 = true}) =
        ENNReal.ofReal (bpvetMeanSize μ (n + 1)) := by
      let ι : wordsOfLenBound D (n + 1) → {v : List ℕ // v.length = n + 1} :=
        fun v ↦ ⟨v.1, (mem_wordsOfLenBound.mp v.2).1⟩
      rw [← Function.Injective.tsum_eq (g := ι) (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          fun v hv ↦ by
            by_contra hn; apply hv
            refine measure_mono_null ?_ (ae_iff.mp (ae_forall_one_le_and_le_bpvetTreeMeasure hD))
            exact fun ω hω hbd ↦ hn ⟨⟨v.1, ulamHarrisGenFinset_subset_wordsOfLenBound (n := n + 1)
              (fun w _ ↦ (hbd w).2) (mem_ulamHarrisGenFinset.mpr ⟨v.2, hω⟩)⟩, rfl⟩,
        tsum_fintype, Finset.sum_coe_sort _ fun v ↦ P {ω | ulamHarrisAlive ω v = true}]
      simp_rw [← lintegral_indicator_one (measurableSet_ulamHarrisAlive _)]
      have hae_sum : (fun ω ↦ ∑ b ∈ wordsOfLenBound D (n + 1),
            ({ω | ulamHarrisAlive ω b = true}.indicator 1 : (List ℕ → ℕ) → ℝ≥0∞) ω) =ᵐ[P]
          fun ω ↦ ENNReal.ofReal (ulamHarrisGenSize ω (n + 1)) :=
        (ae_forall_one_le_and_le_bpvetTreeMeasure hD).mono fun ω hω ↦ by
          dsimp only; simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
          rw [← Finset.sum_filter (p := fun v ↦ ulamHarrisAlive ω v = true)
              (f := fun _ ↦ (1 : ℝ≥0∞)), show (wordsOfLenBound D (n + 1)).filter
                (fun v ↦ ulamHarrisAlive ω v = true) = ulamHarrisGenFinset ω (n + 1) from by
              ext v; simp only [Finset.mem_filter, mem_ulamHarrisGenFinset]
              exact ⟨fun ⟨hw, ha⟩ ↦ ⟨(mem_wordsOfLenBound.mp hw).1, ha⟩, fun ⟨hl, ha⟩ ↦
                ⟨ulamHarrisGenFinset_subset_wordsOfLenBound (D := D) (n := n + 1)
                  (fun w _ ↦ (hω w).2) (mem_ulamHarrisGenFinset.mpr ⟨hl, ha⟩), ha⟩⟩,
            Finset.sum_const, nsmul_eq_mul, mul_one, ← ulamHarrisGenSize_apply,
            ENNReal.ofReal_natCast]
      rw [← lintegral_finsetSum _ fun v _ ↦ measurable_one.indicator (measurableSet_ulamHarrisAlive
          v), lintegral_congr_ae hae_sum]
      dsimp only [P]
      rw [← ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ (ulamHarrisGenSize ω (n + 1) : ℝ))
          (Integrable.of_mem_Icc 0 ((D : ℝ) ^ (n + 1))
            (measurable_from_top.comp (measurable_ulamHarrisGenSize (n + 1))).aemeasurable
            ((ae_forall_one_le_and_le_bpvetTreeMeasure hD).mono fun ω hω ↦ ⟨Nat.cast_nonneg _, by
              exact_mod_cast ulamHarrisGenSize_le_pow (D := D) (n := n + 1) fun w _ ↦ (hω w).2⟩))
          (.of_forall fun _ ↦ Nat.cast_nonneg _), integral_ulamHarrisGenSize_bpvetTreeMeasure hD]
    rw [ENNReal.tsum_mul_right, hsum_P, ← ENNReal.ofReal_mul (bpvetMeanSize_pos hD (n + 1)).le]
    congr 1; have hM_ne := (bpvetMeanSize_pos hD (n + 1)).ne'
    have hc_ne := (NNReal.coe_pos.mpr (hc_pos (n + 1) (Nat.le_add_left 1 n))).ne'; field_simp
  rw [hts]; refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hlvl)
  have hsumm : Summable fun n : ℕ ↦ (D : ℝ) / (bpvetMeanSize μ (n + 1) * (c (n + 1) : ℝ)) := by
    simpa only [div_eq_mul_inv, one_mul] using Summable.mul_left (D : ℝ) hsum
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ div_nonneg (Nat.cast_nonneg D) (mul_nonneg
    (bpvetMeanSize_pos hD (n + 1)).le (NNReal.coe_nonneg _))) hsumm]
  exact ENNReal.ofReal_lt_top.ne

/-- **Bounded-`BPVET` transience theorem (Lyons 1992 Theorem 4.5 case).** If `1 ≤ ω ≤ D`
almost surely under `bpvetTreeMeasure μ`, `c k > 0` for all `k ≥ 1`, and
`∑_{k ≥ 1} (M_k c_k)⁻¹ < ∞`, then the random walk with level conductances `c k` is almost
surely transient. -/
theorem ae_isTransient_bpvetLevelConductance {μ : ℕ → Measure ℕ}
    [∀ n, IsProbabilityMeasure (μ n)] {D : ℕ} (hD : HasBoundedOffspringSupport μ D)
    {c : ℕ → ℝ≥0} (hc_pos : ∀ k ≥ 1, 0 < c k)
    (hsum : Summable (fun k : ℕ ↦ 1 / (bpvetMeanSize μ (k + 1) * (c (k + 1) : ℝ)))) :
    ∀ᵐ ω ∂(bpvetTreeMeasure μ),
      (infConductanceKernel (bpvetLevelConductance ω c)).IsTransient (aliveRoot ω) := by
  filter_upwards [ae_forall_one_le_and_le_bpvetTreeMeasure hD, ae_bpvetMartingaleLimit_pos hD,
    ae_bpvetSubtreeWeight_conservation hD, ae_tsum_bpvetSubtreeTerm_lt_top hD hc_pos hsum] with
      ω hω hW_pos hcons htsum_lt
  have hnt := nontrivial_ulamHarrisAliveSet (hω []).1
  have hfl := isUnitFlowToInf_bpvetMartingaleFlow hc_pos hW_pos fun u ↦ (hcons u).2
  have hE_lt : flowEnergy (bpvetLevelConductance ω c) (bpvetMartingaleFlow μ ω) < ⊤ :=
    (flowEnergy_bpvetMartingaleFlow_eq ω hc_pos).symm ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      htsum_lt
  let E : ℝ := (flowEnergy (bpvetLevelConductance ω c) (bpvetMartingaleFlow μ ω)).toReal + 1
  have hE_pos : 0 < E := by positivity
  exact (isTransient_infConductanceKernel_iff_effectiveConductanceInf_pos
    (isLocallyFiniteConductance_bpvetLevelConductance ω c)
    (connected_conductanceSupportGraph_bpvetLevelConductance ω hc_pos) (aliveRoot ω)).mpr
    (lt_of_lt_of_le (inv_pos.mpr hE_pos) (inv_le_effectiveConductanceInf_of_isUnitFlowToInf
      (isLocallyFiniteConductance_bpvetLevelConductance ω c) hfl hE_pos
      ((ENNReal.ofReal_toReal hE_lt.ne).symm ▸ ENNReal.ofReal_le_ofReal (by linarith))))

end MartingaleFlowTransience

/-! ### 3. Trimmed tree `T^*` reduction for `BPVETw` -/
section TrimmedTreeReduction

private lemma replicate_zero_mem_ulamHarrisGenFinset {ω : List ℕ → ℕ}
    (hω : ∀ u, 1 ≤ ω u) (k : ℕ) : List.replicate k 0 ∈ ulamHarrisGenFinset ω k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mem_ulamHarrisGenFinset] at ih ⊢
    exact ⟨List.length_replicate, by
      rw [List.replicate_succ', ulamHarrisAlive_snoc, ih.2, Bool.true_and, decide_eq_true_eq]
      exact hω _⟩

private lemma bpvetConductance_replicate_zero_succ {ω : List ℕ → ℕ} (hω : ∀ u, 1 ≤ ω u)
    (w : ℕ → ℕ → ℝ≥0) (k : ℕ) {u v : ulamHarrisAliveSet ω}
    (hu : u.1 = List.replicate k 0) (hv : v.1 = List.replicate (k + 1) 0) :
    bpvetConductance ω w u v = w (k + 1) 1 := by
  rw [bpvetConductance_snoc w (hω u.1) (by rw [hu, hv, List.replicate_succ']), hv,
    List.length_replicate, bpvetLevelIndex_replicate_zero]

private lemma bpvetLevelConductance_shift_le {ω : List ℕ → ℕ} {w : ℕ → ℕ → ℝ≥0}
    {n₀ : ℕ} {wLow : ℕ → ℝ≥0}
    (hw_le : ∀ k > n₀, ∀ ℓ ∈ Finset.Icc 1 (ulamHarrisGenSize ω k), wLow k ≤ w k ℓ)
    {v₀ : List ℕ} (hv₀_len : v₀.length = n₀) (hv₀ : v₀ ∈ ulamHarrisAliveSet ω)
    (s t : ulamHarrisAliveSet (ulamHarrisShift v₀ ω)) :
    bpvetLevelConductance (ulamHarrisShift v₀ ω) (fun k ↦ wLow (n₀ + k)) s t ≤
      bpvetConductance ω w ⟨v₀ ++ s.1, mem_ulamHarrisAliveSet_append_iff.mpr ⟨hv₀, s.2⟩⟩
        ⟨v₀ ++ t.1, mem_ulamHarrisAliveSet_append_iff.mpr ⟨hv₀, t.2⟩⟩ := by
  have hdir (a b : ulamHarrisAliveSet (ulamHarrisShift v₀ ω))
      (hab : ∃ i < ulamHarrisShift v₀ ω a.1, b.1 = a.1 ++ [i]) :
      bpvetLevelConductance (ulamHarrisShift v₀ ω) (fun k ↦ wLow (n₀ + k)) a b ≤
        bpvetConductance ω w ⟨v₀ ++ a.1, mem_ulamHarrisAliveSet_append_iff.mpr ⟨hv₀, a.2⟩⟩
          ⟨v₀ ++ b.1, mem_ulamHarrisAliveSet_append_iff.mpr ⟨hv₀, b.2⟩⟩ := by
    obtain ⟨i, hi, hb⟩ := hab
    have hlen : (v₀ ++ b.1).length = n₀ + b.1.length := by simp [hv₀_len]
    rw [bpvetLevelConductance_apply, bpvetConductance_snoc _ hi hb, bpvetConductance_snoc _
      (show i < ω (v₀ ++ a.1) from hi) (by simp [hb, List.append_assoc]), hlen]
    exact hw_le _ (by simp [hb]) _ (bpvetLevelIndex_mem_Icc (mem_ulamHarrisGenFinset.mpr
      ⟨hlen, mem_ulamHarrisAliveSet_append_iff.mpr ⟨hv₀, b.2⟩⟩))
  by_cases h1 : ∃ i < ulamHarrisShift v₀ ω s.1, t.1 = s.1 ++ [i]
  · exact hdir s t h1
  · by_cases h2 : ∃ i < ulamHarrisShift v₀ ω t.1, s.1 = t.1 ++ [i]
    · rw [(isLocallyFiniteConductance_bpvetLevelConductance _ _).symm s t, bpvetConductance_symm]
      exact hdir t s h2
    · rw [bpvetLevelConductance_apply, bpvetConductance_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      exact bot_le

private lemma spine_series_le {n : ℕ} {w f : ℕ → ℝ} (hw : ∀ k < n, 0 < w k)
    (hf0 : f 0 = 1) {C : ℝ} (hC : 0 < C) (hn : n ≠ 0) :
    1 / ((∑ k ∈ Finset.range n, (w k)⁻¹) + C⁻¹) ≤
      (∑ k ∈ Finset.range n, w k * (f k - f (k + 1)) ^ 2) + (f n) ^ 2 * C := by
  let R := ∑ k ∈ Finset.range n, (w k)⁻¹
  have hR : 0 < R := Finset.sum_pos (fun k hk ↦ inv_pos.mpr (hw k (Finset.mem_range.mp hk)))
    ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hn)⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
    (fun k ↦ (Real.sqrt (w k))⁻¹) (fun k ↦ Real.sqrt (w k) * (f k - f (k + 1)))
  rw [show ∑ k ∈ Finset.range n, (Real.sqrt (w k))⁻¹ * (Real.sqrt (w k) * (f k - f (k + 1))) =
      1 - f n from (by rw [Finset.sum_range_sub' f n, hf0] :
        ∑ k ∈ Finset.range n, (f k - f (k + 1)) = 1 - f n) ▸ Finset.sum_congr rfl fun k hk ↦ by
      have hk0 := (Real.sqrt_pos.mpr (hw k (Finset.mem_range.mp hk))).ne'; field_simp,
    show ∑ k ∈ Finset.range n, ((Real.sqrt (w k))⁻¹) ^ 2 = R from Finset.sum_congr rfl fun k hk ↦
      by rw [inv_pow, Real.sq_sqrt (hw k (Finset.mem_range.mp hk)).le],
    show ∑ k ∈ Finset.range n, (Real.sqrt (w k) * (f k - f (k + 1))) ^ 2 =
      ∑ k ∈ Finset.range n, w k * (f k - f (k + 1)) ^ 2 from Finset.sum_congr rfl fun k hk ↦ by
        rw [mul_pow, Real.sq_sqrt (hw k (Finset.mem_range.mp hk)).le]] at hcs
  have hsp := (div_le_iff₀' hR).mpr hcs
  have hser : 1 / (R + C⁻¹) ≤ (1 - f n) ^ 2 / R + (f n) ^ 2 * C := by
    rw [div_le_iff₀ (add_pos hR (inv_pos.mpr hC))]; have hC0 := hC.ne'; have hR0 := hR.ne'
    rw [show ((1 - f n) ^ 2 / R + (f n) ^ 2 * C) * (R + C⁻¹) =
        1 + ((R * C + 1) * f n - 1) ^ 2 / (R * C) by rw [inv_eq_one_div]; field_simp; ring]
    exact le_add_of_nonneg_right (by positivity)
  linarith

/-- **Trimmed-tree (`T^*`) transience comparison for `BPVETw`.** If `ω` has no leaves
(`∀ u, 1 ≤ ω u`), `w` is positive on all alive edges, and beyond level `n₀` every edge
conductance `w k ℓ` dominates `wLow k > 0` for which the shifted level-conductance tree
at `List.replicate n₀ 0` is transient, then `bpvetConductance ω w` is transient at `aliveRoot ω`. -/
theorem isTransient_bpvetConductance_of_shifted_transient {ω : List ℕ → ℕ}
    (hω : ∀ u, 1 ≤ ω u) {w : ℕ → ℕ → ℝ≥0}
    (hw_pos : ∀ k ≥ 1, ∀ ℓ ∈ Finset.Icc 1 (ulamHarrisGenSize ω k), 0 < w k ℓ)
    {n₀ : ℕ} {wLow : ℕ → ℝ≥0} (hwLow_pos : ∀ k > n₀, 0 < wLow k)
    (hw_le : ∀ k > n₀, ∀ ℓ ∈ Finset.Icc 1 (ulamHarrisGenSize ω k), wLow k ≤ w k ℓ)
    (htr : (infConductanceKernel (bpvetLevelConductance (ulamHarrisShift (List.replicate n₀ 0) ω)
      (fun k ↦ wLow (n₀ + k)))).IsTransient
      (aliveRoot (ulamHarrisShift (List.replicate n₀ 0) ω))) :
    (infConductanceKernel (bpvetConductance ω w)).IsTransient (aliveRoot ω) := by
  classical
  let v₀ : List ℕ := List.replicate n₀ 0; let ω' : List ℕ → ℕ := ulamHarrisShift v₀ ω
  let c := bpvetConductance ω w; let cSub := bpvetLevelConductance ω' (fun k ↦ wLow (n₀ + k))
  have hc_lf := isLocallyFiniteConductance_bpvet ω w
  have hcSub_lf := isLocallyFiniteConductance_bpvetLevelConductance ω' (fun k ↦ wLow (n₀ + k))
  have hc_conn := connected_conductanceSupportGraph_bpvet ω hw_pos
  have hcSub_conn := connected_conductanceSupportGraph_bpvetLevelConductance ω' fun k _ ↦
    hwLow_pos (n₀ + k) (by omega)
  have hnt := nontrivial_ulamHarrisAliveSet (hω [])
  have hnt' := nontrivial_ulamHarrisAliveSet (ω := ω') (hω (v₀ ++ []))
  have hCsub_pos := (isTransient_infConductanceKernel_iff_effectiveConductanceInf_pos
    hcSub_lf hcSub_conn (aliveRoot ω')).mp htr
  let hv₀ := (mem_ulamHarrisGenFinset.mp (replicate_zero_mem_ulamHarrisGenFinset hω n₀)).2
  let ι : ulamHarrisAliveSet ω' → ulamHarrisAliveSet ω :=
    fun s ↦ ⟨v₀ ++ s.1, mem_ulamHarrisAliveSet_append_iff.mpr ⟨hv₀, s.2⟩⟩
  have hι_inj : Function.Injective ι :=
    fun _ _ h ↦ Subtype.ext (List.append_cancel_left (Subtype.mk.inj h))
  have hc_le_sub := bpvetLevelConductance_shift_le hw_le List.length_replicate hv₀
  let C_sub := effectiveConductanceInf cSub (aliveRoot ω')
  let R_sp : ℝ := ∑ k ∈ Finset.range n₀, ((w (k + 1) 1 : ℝ))⁻¹
  have hw_sp_pos (k) (_ : k < n₀) : (0 : ℝ) < w (k + 1) 1 := NNReal.coe_pos.mpr
    (hw_pos (k + 1) (Nat.le_add_left 1 k) 1 (Finset.mem_Icc.mpr ⟨le_rfl, by
      rw [ulamHarrisGenSize_apply]
      exact Finset.card_pos.mpr ⟨_, replicate_zero_mem_ulamHarrisGenFinset hω _⟩⟩))
  have hC_ge : 1 / (R_sp + C_sub⁻¹) ≤ effectiveConductanceInf c (aliveRoot ω) := by
    rw [effectiveConductanceInf_def]
    refine le_csInf ⟨_, fun x ↦ if x = aliveRoot ω then 1 else 0, by simp,
      (Set.finite_singleton _).subset fun x hx ↦ by simpa [Function.mem_support, ne_eq] using hx,
      rfl⟩ ?_
    rintro _ ⟨f, hfa, hfin, rfl⟩
    let v_sp : ℕ → ulamHarrisAliveSet ω := fun k ↦
      ⟨List.replicate k 0, (mem_ulamHarrisGenFinset.mp
        (replicate_zero_mem_ulamHarrisGenFinset hω k)).2⟩
    let S := hfin.toFinset ∪ (hfin.toFinset.biUnion fun x ↦ (hc_lf.finite_support x).toFinset) ∪
      (Finset.range (n₀ + 1)).image v_sp
    let S' := S.preimage ι hι_inj.injOn; let g : ulamHarrisAliveSet ω' → ℝ := fun s ↦ f (ι s)
    have hS_supp : Function.support f ⊆ (S : Set _) := fun _ hx ↦ Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hx)))
    have hS_nb (x) (hx : x ∈ Function.support f) : Function.support (c x) ⊆ (S : Set _) :=
      fun _ hy ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x, hfin.mem_toFinset.mpr hx,
          (hc_lf.finite_support x).mem_toFinset.mpr hy⟩)))
    have hg_supp : Function.support g ⊆ (S' : Set _) :=
      fun _ hs ↦ Finset.mem_coe.mpr (Finset.mem_preimage.mpr (Finset.mem_coe.mp (hS_supp hs)))
    have hg_nb (s) (hs : s ∈ Function.support g) : Function.support (cSub s) ⊆ (S' : Set _) :=
      fun t ht ↦ Finset.mem_coe.mpr (Finset.mem_preimage.mpr (Finset.mem_coe.mp
        (hS_nb (ι s) hs (a := ι t) (lt_of_lt_of_le (pos_iff_ne_zero.mpr ht) (hc_le_sub s t)).ne')))
    have hE_f : infNetworkEnergy c f = (1 / 2 : ℝ) * ∑ p ∈ S ×ˢ S,
        (c p.1 p.2 : ℝ) * (f p.1 - f p.2) ^ 2 := by
      rw [infNetworkEnergy_eq_half_sum_of_support_subset hc_lf hS_supp hS_nb, Finset.sum_product]
    have hE_g : infNetworkEnergy cSub g = (1 / 2 : ℝ) * ∑ q ∈ S' ×ˢ S',
        (cSub q.1 q.2 : ℝ) * (g q.1 - g q.2) ^ 2 := by
      rw [infNetworkEnergy_eq_half_sum_of_support_subset hcSub_lf hg_supp hg_nb, Finset.sum_product]
    let F_sp := (Finset.range n₀).image fun k ↦ (v_sp k, v_sp (k + 1))
    let B_sp := (Finset.range n₀).image fun k ↦ (v_sp (k + 1), v_sp k)
    let Sub := (S' ×ˢ S').image fun q ↦ (ι q.1, ι q.2)
    have hvS (k) (hk : k ≤ n₀) : v_sp k ∈ S := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
    have hdisj : Disjoint F_sp B_sp ∧ Disjoint (F_sp ∪ B_sp) Sub := by
      refine ⟨Finset.disjoint_left.mpr fun _ h1 h2 ↦ ?_, Finset.disjoint_left.mpr fun _ h1 h2 ↦ ?_⟩
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
        have := congrArg (fun x : _ × _ ↦ (x.1.1.length, x.2.1.length)) h
        simp [v_sp] at this; omega
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
        rcases Finset.mem_union.mp h1 with h1 | h1
        · obtain ⟨_, hk, rfl⟩ := Finset.mem_image.mp h1
          have := congrArg (·.1.1.length) h; simp [v_sp, ι, v₀] at this
          have := Finset.mem_range.mp hk; omega
        · obtain ⟨_, hk, rfl⟩ := Finset.mem_image.mp h1
          have := congrArg (·.2.1.length) h; simp [v_sp, ι, v₀] at this
          have := Finset.mem_range.mp hk; omega
    have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg (s := (F_sp ∪ B_sp) ∪ Sub) (t := S ×ˢ S)
      (f := fun p : _ × _ ↦ (c p.1 p.2 : ℝ) * (f p.1 - f p.2) ^ 2)
      (Finset.union_subset (Finset.union_subset
        (Finset.image_subset_iff.mpr fun k hk ↦ Finset.mem_product.mpr
          ⟨hvS k (Finset.mem_range.mp hk).le, hvS (k + 1) (Finset.mem_range.mp hk)⟩)
        (Finset.image_subset_iff.mpr fun k hk ↦ Finset.mem_product.mpr
          ⟨hvS (k + 1) (Finset.mem_range.mp hk), hvS k (Finset.mem_range.mp hk).le⟩))
        (Finset.image_subset_iff.mpr fun q hq ↦ by
          simpa only [Finset.mem_product, Finset.mem_preimage, S'] using Finset.mem_product.mp hq))
      fun _ _ _ ↦ by positivity
    rw [Finset.sum_union hdisj.2, Finset.sum_union hdisj.1,
      Finset.sum_image fun _ _ _ _ h ↦ by simpa [v_sp] using congrArg (·.1.1.length) h,
      Finset.sum_image fun _ _ _ _ h ↦ by simpa [v_sp] using congrArg (·.2.1.length) h,
      Finset.sum_image fun _ _ _ _ h ↦
        Prod.ext (hι_inj (congrArg Prod.fst h)) (hι_inj (congrArg Prod.snd h))] at hsum_sub
    have hE_decomp : (∑ k ∈ Finset.range n₀, (w (k + 1) 1 : ℝ) *
        (f (v_sp k) - f (v_sp (k + 1))) ^ 2) + infNetworkEnergy cSub g ≤ infNetworkEnergy c f := by
      have hsub_le : 2 * infNetworkEnergy cSub g ≤ ∑ q ∈ S' ×ˢ S',
          (c (ι q.1) (ι q.2) : ℝ) * (f (ι q.1) - f (ι q.2)) ^ 2 := by
        rw [hE_g, ← mul_assoc, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul]
        exact Finset.sum_le_sum fun q _ ↦
          mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hc_le_sub q.1 q.2)) (sq_nonneg _)
      dsimp only [c] at hsum_sub
      simp_rw [fun k ↦ congrArg NNReal.toReal
          (bpvetConductance_replicate_zero_succ hω w k (u := v_sp k) (v := v_sp (k + 1)) rfl rfl),
        fun k ↦ congrArg NNReal.toReal ((hc_lf.symm (v_sp (k + 1)) (v_sp k)).trans
          (bpvetConductance_replicate_zero_succ hω w k (u := v_sp k) (v := v_sp (k + 1)) rfl rfl)),
        fun k ↦ show (f (v_sp (k + 1)) - f (v_sp k)) ^ 2 = (f (v_sp k) - f (v_sp (k + 1))) ^ 2 by
          ring] at hsum_sub
      rw [hE_f]; linarith
    let a : ℝ := f (v_sp n₀)
    have hsub_lb : a ^ 2 * C_sub ≤ infNetworkEnergy cSub g := by
      by_cases ha0 : a = 0
      · rw [ha0, zero_pow two_ne_zero, zero_mul]; exact infNetworkEnergy_nonneg cSub g
      · let h : ulamHarrisAliveSet ω' → ℝ := fun s ↦ g s / a
        have hsupp_sub : Function.support h ⊆ Function.support g := fun s hs ↦ by
          simp only [Function.mem_support, ne_eq, div_eq_zero_iff, not_or, h] at hs; exact hs.1
        have hle_C := effectiveConductanceInf_le_infNetworkEnergy cSub (show h (aliveRoot ω') = 1 by
            change f (ι (aliveRoot ω')) / a = 1
            rw [show ι (aliveRoot ω') = v_sp n₀ from Subtype.ext (by simp [ι, v₀, v_sp]),
              div_self ha0]) ((hfin.preimage hι_inj.injOn).subset hsupp_sub)
        rw [show infNetworkEnergy cSub h = (a ^ 2)⁻¹ * infNetworkEnergy cSub g from by
          rw [infNetworkEnergy_eq_half_sum_of_support_subset hcSub_lf (hsupp_sub.trans hg_supp)
              (fun s hs ↦ hg_nb s (hsupp_sub hs)), ← Finset.sum_product', hE_g,
            Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_; dsimp only [h, cSub]; ring] at hle_C
        exact (mul_le_mul_of_nonneg_left hle_C (sq_pos_of_ne_zero ha0).le).trans_eq
          (by field_simp [ha0])
    by_cases hn0 : n₀ = 0
    · have ha1 : a = 1 := by
        simpa [a, show v_sp n₀ = aliveRoot ω from Subtype.ext (by simp [v_sp, hn0])] using hfa
      simp only [hn0, R_sp, Finset.range_zero, Finset.sum_empty, zero_add, one_div, inv_inv] at *
      linarith [show a ^ 2 * C_sub = C_sub by rw [ha1, one_pow, one_mul]]
    · exact (spine_series_le (f := fun k ↦ f (v_sp k)) hw_sp_pos (by
          simpa [show v_sp 0 = aliveRoot ω from Subtype.ext rfl] using hfa)
        hCsub_pos hn0).trans (by linarith)
  exact (isTransient_infConductanceKernel_iff_effectiveConductanceInf_pos hc_lf hc_conn
    (aliveRoot ω)).mpr (lt_of_lt_of_le (one_div_pos.mpr (add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (NNReal.coe_nonneg _)) (inv_pos.mpr hCsub_pos)))
    hC_ge)

end TrimmedTreeReduction

end Papers.arxiv_2609_30648
