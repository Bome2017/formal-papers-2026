module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Jeon, Thuy-Duong Vuong, Molei Tao,
   "VGB for Masked Diffusion Model: Efficient Test-time Scaling for Reward Satisfaction and
   Sample Editing", arXiv:2606.28301 (v1), https://arxiv.org/abs/2606.28301. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28301.MomentumLift
public import PaperLib.Probability.MarkovChain.LazyKernel
public import PaperLib.Probability.MarkovChain.Unichain
public import TauCeti.Probability.MarkovChain.Period
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Dirichlet

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Irreducibility, Unichain Ergodicity, and Parity-Grading Obstructions (Momentum Lift)

Subtype restriction `flowCancelledSubtypeKernel` on closed finite subsets `S`, irreducibility and
unichain uniqueness for all `χ ∈ [0, 1]`, sharp repaired aperiodicity and total-variation
convergence for `0 < χ ≤ 1` with an interior state, and Erratum E2 parity-grading disproofs at
`χ = 0` (`n = 2`) and `n = 1` (`χ = 1`).

## Source correspondence

From `main/main_results.tex` (`arXiv:2606.28301v1`):
- `\label{thm:main_momentum_stationarity}` (repaired; see `README.md`).
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28301

/-! ### Subtype Restriction, Irreducibility, Unichain, and Repaired Ergodicity -/

section SubtypeAndErgodicity

variable {n : ℕ} {V : Type*}

/-- Lifted subset `S × {↓, ↑}` inside `LiftedState n V` for a finite state component `S`. -/
def liftedSet (S : Finset (MaskedState n V)) : Set (LiftedState n V) := {p | p.1 ∈ S}

theorem liftedSet_def (S : Finset (MaskedState n V)) :
    liftedSet S = {p : LiftedState n V | p.1 ∈ S} := by rfl

@[simp] theorem mem_liftedSet_iff {S : Finset (MaskedState n V)} {p : LiftedState n V} :
    p ∈ liftedSet S ↔ p.1 ∈ S := by rfl

theorem liftedSet_eq_preimage (S : Finset (MaskedState n V)) :
    liftedSet S = Prod.fst ⁻¹' (S : Set (MaskedState n V)) := by ext p; simp

theorem measurableSet_liftedSet [MeasurableSpace (MaskedState n V)]
    [MeasurableSingletonClass (MaskedState n V)] (S : Finset (MaskedState n V)) :
    MeasurableSet (liftedSet S) := by
  rw [liftedSet_eq_preimage]; exact S.finite_toSet.countable.measurableSet.preimage measurable_fst

/-- Canonical bijection between `↥(liftedSet S)` and `S × MomentumDir`. -/
def subLiftedEquiv (S : Finset (MaskedState n V)) : liftedSet S ≃ S × MomentumDir where
  toFun p := (⟨p.1.1, mem_liftedSet_iff.mp p.2⟩, p.1.2)
  invFun q := ⟨(q.1.1, q.2), mem_liftedSet_iff.mpr q.1.2⟩
  left_inv _ := by ext <;> rfl
  right_inv q := by rcases q with ⟨⟨_, _⟩, _⟩; rfl

@[simp] theorem subLiftedEquiv_apply (S : Finset (MaskedState n V)) (p : liftedSet S) :
    subLiftedEquiv S p = (⟨p.1.1, mem_liftedSet_iff.mp p.2⟩, p.1.2) := by rfl

@[simp] theorem subLiftedEquiv_symm_apply (S : Finset (MaskedState n V)) (q : S × MomentumDir) :
    (subLiftedEquiv S).symm q = ⟨(q.1.1, q.2), mem_liftedSet_iff.mpr q.1.2⟩ := by rfl

noncomputable instance instFintypeLiftedSet (S : Finset (MaskedState n V)) :
    Fintype (liftedSet S) := Fintype.ofEquiv (S × MomentumDir) (subLiftedEquiv S).symm

/-- Forward positive depth-increasing step inside `S`. -/
def CanMoveFwd [MeasurableSpace (MaskedState n V)]
    (S : Finset (MaskedState n V)) (K : Kernel (MaskedState n V) (MaskedState n V))
    (z c : MaskedState n V) : Prop := c ∈ S ∧ depth z < depth c ∧ 0 < (K z).real {c}

theorem CanMoveFwd_def [MeasurableSpace (MaskedState n V)] (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) (z c : MaskedState n V) :
    CanMoveFwd S K z c ↔ c ∈ S ∧ depth z < depth c ∧ 0 < (K z).real {c} := by rfl

/-- Backward positive depth-decreasing step inside `S`. -/
def CanMoveBwd [MeasurableSpace (MaskedState n V)]
    (S : Finset (MaskedState n V)) (K : Kernel (MaskedState n V) (MaskedState n V))
    (z q : MaskedState n V) : Prop := q ∈ S ∧ depth q < depth z ∧ 0 < (K z).real {q}

theorem CanMoveBwd_def [MeasurableSpace (MaskedState n V)] (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) (z q : MaskedState n V) :
    CanMoveBwd S K z q ↔ q ∈ S ∧ depth q < depth z ∧ 0 < (K z).real {q} := by rfl

/-- Reflexive-transitive forward reachability inside `S`. -/
def ReachFwd [MeasurableSpace (MaskedState n V)]
    (S : Finset (MaskedState n V)) (K : Kernel (MaskedState n V) (MaskedState n V)) :
    MaskedState n V → MaskedState n V → Prop := Relation.ReflTransGen (CanMoveFwd S K)

theorem ReachFwd_def [MeasurableSpace (MaskedState n V)] (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) :
    ReachFwd S K = Relation.ReflTransGen (CanMoveFwd S K) := by rfl

/-- Reflexive-transitive backward reachability inside `S`. -/
def ReachBwd [MeasurableSpace (MaskedState n V)]
    (S : Finset (MaskedState n V)) (K : Kernel (MaskedState n V) (MaskedState n V)) :
    MaskedState n V → MaskedState n V → Prop := Relation.ReflTransGen (CanMoveBwd S K)

theorem ReachBwd_def [MeasurableSpace (MaskedState n V)] (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) :
    ReachBwd S K = Relation.ReflTransGen (CanMoveBwd S K) := by rfl

private lemma pos_rev_step [Countable V] [MeasurableSpace (MaskedState n V)]
    [MeasurableSingletonClass (MaskedState n V)]
    {K : Kernel (MaskedState n V) (MaskedState n V)} {pi : Measure (MaskedState n V)}
    (hrev : K.IsReversible pi)
    {b c : MaskedState n V} (hb : 0 < pi.real {b}) (hc : 0 < pi.real {c})
    (hbc : 0 < (K b).real {c}) : 0 < (K c).real {b} := by
  have heq : pi.real {b} * (K b).real {c} = pi.real {c} * (K c).real {b} := by
    simpa [Measure.real_def, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal ((Kernel.isReversible_iff_singleton.mp hrev) b c)
  exact (mul_pos_iff_of_pos_left hc).mp (heq ▸ mul_pos hb hbc)

theorem reachBwd_of_reachFwd_of_isReversible [Countable V] [MeasurableSpace (MaskedState n V)]
    [MeasurableSingletonClass (MaskedState n V)]
    {S : Finset (MaskedState n V)} {K : Kernel (MaskedState n V) (MaskedState n V)}
    {pi : Measure (MaskedState n V)} (hrev : K.IsReversible pi) (hpi : ∀ w ∈ S, 0 < pi.real {w})
    {a b : MaskedState n V} (ha : a ∈ S) (h : ReachFwd S K a b) : ReachBwd S K b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    have hbS : b ∈ S := by cases hab with | refl => exact ha | tail _ hp => exact hp.1
    exact Relation.ReflTransGen.head
      ⟨hbS, hbc.2.1, pos_rev_step hrev (hpi b hbS) (hpi c hbc.1) hbc.2.2⟩ ih

theorem reachFwd_of_reachBwd_of_isReversible [Countable V] [MeasurableSpace (MaskedState n V)]
    [MeasurableSingletonClass (MaskedState n V)]
    {S : Finset (MaskedState n V)} {K : Kernel (MaskedState n V) (MaskedState n V)}
    {pi : Measure (MaskedState n V)} (hrev : K.IsReversible pi) (hpi : ∀ w ∈ S, 0 < pi.real {w})
    {a b : MaskedState n V} (ha : a ∈ S) (h : ReachBwd S K a b) : ReachFwd S K b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    have hbS : b ∈ S := by cases hab with | refl => exact ha | tail _ hp => exact hp.1
    exact Relation.ReflTransGen.head
      ⟨hbS, hbc.2.1, pos_rev_step hrev (hpi b hbS) (hpi c hbc.1) hbc.2.2⟩ ih

variable [Fintype V] [MeasurableSpace (MaskedState n V)]
  [MeasurableSingletonClass (MaskedState n V)]

/-- Restriction of `flowCancelledKernel K chi` to the invariant lifted component `liftedSet S`. -/
noncomputable def flowCancelledSubtypeKernel (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) (chi : ℝ) :
    Kernel (liftedSet S) (liftedSet S) :=
  (flowCancelledKernel K chi).subtype (measurableSet_liftedSet S)

theorem flowCancelledSubtypeKernel_def (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) (chi : ℝ) :
    flowCancelledSubtypeKernel S K chi =
      (flowCancelledKernel K chi).subtype (measurableSet_liftedSet S) := by rfl

theorem isClosedSet_liftedSet_flowCancelledKernel (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V))
    (hclosed : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S) (chi : ℝ) :
    (flowCancelledKernel K chi).IsClosedSet (liftedSet S) := by
  rw [Kernel.isClosedSet_def]; rintro ⟨z, d⟩ hzS; rw [mem_liftedSet_iff] at hzS
  rw [measure_null_iff_singleton (Set.to_countable _)]; rintro ⟨u, d'⟩ hu_compl
  have huS : u ∉ S := fun h ↦ hu_compl (mem_liftedSet_iff.mpr h)
  by_contra hne
  have hpos : 0 < flowCancelledKernel K chi (z, d) {(u, d')} := pos_iff_ne_zero.mpr hne
  by_cases hinact : fwdMass K z + bwdMass K z = 0 ∨ chi < 0 ∨ 1 < chi
  · rw [flowCancelledKernel_apply_of_inactive K d hinact] at hpos
    by_cases heq : (z, d) = (u, d')
    · have hzu : z = u := congrArg Prod.fst heq; exact huS (hzu ▸ hzS)
    · rw [dirac_pair_of_ne heq] at hpos; exact lt_irrefl _ hpos
  · push Not at hinact; rcases hinact with ⟨hz0, hchi0, hchi1⟩
    have hne_uz : u ≠ z := fun heq ↦ huS (heq ▸ hzS)
    cases d <;> cases d'
    · by_cases hlt : depth z < depth u
      · rw [flowCancelledKernel_apply_down_child K hchi0 hchi1 hz0 hlt, ENNReal.ofReal_pos] at hpos
        exact huS (hclosed z hzS u hpos)
      · rw [flowCancelledKernel_apply_down_down_of_not_lt_of_ne K hchi0 hchi1 hz0 hlt hne_uz]
          at hpos; exact lt_irrefl _ hpos
    · rw [flowCancelledKernel_apply_down_up_of_ne K hchi0 hchi1 hz0 hne_uz] at hpos
      exact lt_irrefl _ hpos
    · rw [flowCancelledKernel_apply_up_down_of_ne K hchi0 hchi1 hz0 hne_uz] at hpos
      exact lt_irrefl _ hpos
    · by_cases hlt : depth u < depth z
      · rw [flowCancelledKernel_apply_up_parent K hchi0 hchi1 hz0 hlt, ENNReal.ofReal_pos] at hpos
        exact huS (hclosed z hzS u hpos)
      · rw [flowCancelledKernel_apply_up_up_of_not_lt_of_ne K hchi0 hchi1 hz0 hlt hne_uz] at hpos
        exact lt_irrefl _ hpos

theorem isMarkovKernel_flowCancelledSubtypeKernel (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) [IsMarkovKernel K]
    (hstep : ∀ z, fwdMass K z + bwdMass K z = 0 ∨
      ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z)
    (hclosed : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S) (chi : ℝ) :
    IsMarkovKernel (flowCancelledSubtypeKernel S K chi) := by
  have := isMarkovKernel_flowCancelledKernel K hstep chi
  exact (Kernel.isMarkovKernel_subtype_iff_isClosedSet (measurableSet_liftedSet S)).mpr
    (isClosedSet_liftedSet_flowCancelledKernel S K hclosed chi)

private lemma reaches_down_of_reachFwd {S : Finset (MaskedState n V)}
    {K : Kernel (MaskedState n V) (MaskedState n V)} {chi : ℝ} (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    {a b : MaskedState n V} (ha : a ∈ S) (h : ReachFwd S K a b) :
    ∃ hb : b ∈ S,
      (flowCancelledSubtypeKernel S K chi).Reaches ⟨(a, .down), ha⟩ ⟨(b, .down), hb⟩ := by
  induction h with
  | refl => exact ⟨ha, Kernel.Reaches.refl _⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hbS, hreach⟩ := ih; refine ⟨hbc.1, hreach.trans (Kernel.reaches_of_pos ?_)⟩
    rw [flowCancelledSubtypeKernel_def, Kernel.subtype_apply_singleton]
    have hne0 : fwdMass K b + bwdMass K b ≠ 0 := by
      have hf : (K b).real {c} ≤ fwdMass K b := by
        rw [fwdMass_def]
        exact Finset.single_le_sum (fun _ _ ↦ measureReal_nonneg)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hbc.2.1⟩)
      exact (add_pos_of_pos_of_nonneg (lt_of_lt_of_le hbc.2.2 hf) (bwdMass_nonneg K b)).ne'
    rw [flowCancelledKernel_apply_down_child K hchi0 hchi1 hne0 hbc.2.1, ENNReal.ofReal_pos]
    exact hbc.2.2

private lemma reaches_up_of_reachBwd {S : Finset (MaskedState n V)}
    {K : Kernel (MaskedState n V) (MaskedState n V)} {chi : ℝ} (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    {a b : MaskedState n V} (ha : a ∈ S) (h : ReachBwd S K a b) :
    ∃ hb : b ∈ S,
      (flowCancelledSubtypeKernel S K chi).Reaches ⟨(a, .up), ha⟩ ⟨(b, .up), hb⟩ := by
  induction h with
  | refl => exact ⟨ha, Kernel.Reaches.refl _⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hbS, hreach⟩ := ih; refine ⟨hbc.1, hreach.trans (Kernel.reaches_of_pos ?_)⟩
    rw [flowCancelledSubtypeKernel_def, Kernel.subtype_apply_singleton]
    have hne0 : fwdMass K b + bwdMass K b ≠ 0 := by
      have hb : (K b).real {c} ≤ bwdMass K b := by
        rw [bwdMass_def]
        exact Finset.single_le_sum (fun _ _ ↦ measureReal_nonneg)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hbc.2.1⟩)
      exact (add_pos_of_nonneg_of_pos (fwdMass_nonneg K b) (lt_of_lt_of_le hbc.2.2 hb)).ne'
    rw [flowCancelledKernel_apply_up_parent K hchi0 hchi1 hne0 hbc.2.1, ENNReal.ofReal_pos]
    exact hbc.2.2

/-- **Irreducibility of the flow-cancelled lift for all `0 ≤ χ ≤ 1` and `1 ≤ n`**:
given structural reachability inside `S` from and to `rootState n V` and leaves,
`flowCancelledSubtypeKernel S K chi` is irreducible with respect to `Measure.count`. -/
theorem isIrreducible_flowCancelledSubtypeKernel (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) [IsMarkovKernel K]
    (hstep : ∀ z, fwdMass K z + bwdMass K z = 0 ∨
      ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z)
    {chi : ℝ} (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1) (hroot : rootState n V ∈ S)
    (hroot_act : fwdMass K (rootState n V) + bwdMass K (rootState n V) ≠ 0)
    (hleaf_act : ∀ y ∈ S, isLeaf y → fwdMass K y + bwdMass K y ≠ 0)
    (hfwd_root : ∀ z ∈ S, ReachFwd S K (rootState n V) z)
    (hbwd_root : ∀ z ∈ S, ReachBwd S K z (rootState n V))
    (hfwd_leaf : ∀ z ∈ S, ∃ y ∈ S, isLeaf y ∧ ReachFwd S K z y)
    (hbwd_leaf : ∀ z ∈ S, ∃ y ∈ S, isLeaf y ∧ ReachBwd S K y z) :
    Kernel.IsIrreducible Measure.count (flowCancelledSubtypeKernel S K chi) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hroot_fwd : fwdMass K (rootState n V) = 1 := by
    have h := (fwdMass_add_bwdMass_eq_zero_or_one K hstep (rootState n V)).resolve_left hroot_act
    simpa [bwdMass_rootState] using h
  have hroot_turn : (flowCancelledSubtypeKernel S K chi).Reaches
      ⟨(rootState n V, .up), hroot⟩ ⟨(rootState n V, .down), hroot⟩ := by
    refine Kernel.reaches_of_pos ?_
    rw [flowCancelledSubtypeKernel_def, Kernel.subtype_apply_singleton,
      flowCancelledKernel_apply_up_switch K hchi0 hchi1 hroot_act,
      minDirMass_rootState, mul_zero, sub_zero, hroot_fwd, ENNReal.ofReal_one]
    exact zero_lt_one
  have hleaf_turn : ∀ {y : MaskedState n V} (hyS : y ∈ S), isLeaf y →
      (flowCancelledSubtypeKernel S K chi).Reaches ⟨(y, .down), hyS⟩ ⟨(y, .up), hyS⟩ := by
    intro y hyS hyL; refine Kernel.reaches_of_pos ?_
    have hy_act := hleaf_act y hyS hyL
    have hy_bwd : bwdMass K y = 1 := by
      have h := (fwdMass_add_bwdMass_eq_zero_or_one K hstep y).resolve_left hy_act
      simpa [fwdMass_eq_zero_of_isLeaf K hyL] using h
    rw [flowCancelledSubtypeKernel_def, Kernel.subtype_apply_singleton,
      flowCancelledKernel_apply_down_switch K hchi0 hchi1 hy_act,
      minDirMass_of_isLeaf K hyL, mul_zero, sub_zero, hy_bwd, ENNReal.ofReal_one]
    exact zero_lt_one
  have hto_root : ∀ p : liftedSet S,
      (flowCancelledSubtypeKernel S K chi).Reaches p ⟨(rootState n V, .down), hroot⟩ := by
    rintro ⟨⟨z, d⟩, hzS⟩; cases d
    · obtain ⟨y, hyS, hyL, hzy⟩ := hfwd_leaf z hzS
      exact ((reaches_down_of_reachFwd hchi0 hchi1 hzS hzy).2.trans (hleaf_turn hyS hyL)).trans
        ((reaches_up_of_reachBwd hchi0 hchi1 hyS (hbwd_root y hyS)).2.trans hroot_turn)
    · exact (reaches_up_of_reachBwd hchi0 hchi1 hzS (hbwd_root z hzS)).2.trans hroot_turn
  have hfrom_root : ∀ q : liftedSet S,
      (flowCancelledSubtypeKernel S K chi).Reaches ⟨(rootState n V, .down), hroot⟩ q := by
    rintro ⟨⟨z, d⟩, hzS⟩; cases d
    · exact (reaches_down_of_reachFwd hchi0 hchi1 hroot (hfwd_root z hzS)).2
    · obtain ⟨y, hyS, hyL, hyz⟩ := hbwd_leaf z hzS
      exact (reaches_down_of_reachFwd hchi0 hchi1 hroot (hfwd_root y hyS)).2.trans
        ((hleaf_turn hyS hyL).trans (reaches_up_of_reachBwd hchi0 hchi1 hyS hyz).2)
  exact fun p q ↦ (hto_root p).trans (hfrom_root q)

/-- Reversible specialization of `isIrreducible_flowCancelledSubtypeKernel`: backward reachability
follows automatically from forward reachability and positivity of `pi` on `S`. -/
theorem isIrreducible_flowCancelledSubtypeKernel_of_reversible (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) [IsMarkovKernel K]
    (hstep : ∀ z, fwdMass K z + bwdMass K z = 0 ∨
      ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z)
    (pi : Measure (MaskedState n V)) (hrev : K.IsReversible pi) (hpi : ∀ w ∈ S, 0 < pi.real {w})
    {chi : ℝ} (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1) (hroot : rootState n V ∈ S)
    (hroot_act : fwdMass K (rootState n V) + bwdMass K (rootState n V) ≠ 0)
    (hleaf_act : ∀ y ∈ S, isLeaf y → fwdMass K y + bwdMass K y ≠ 0)
    (hfwd_root : ∀ z ∈ S, ReachFwd S K (rootState n V) z)
    (hfwd_leaf : ∀ z ∈ S, ∃ y ∈ S, isLeaf y ∧ ReachFwd S K z y) :
    Kernel.IsIrreducible Measure.count (flowCancelledSubtypeKernel S K chi) := by
  refine isIrreducible_flowCancelledSubtypeKernel S K hstep hchi0 hchi1 hroot hroot_act hleaf_act
    hfwd_root (fun z hzS ↦ reachBwd_of_reachFwd_of_isReversible hrev hpi hroot (hfwd_root z hzS))
    hfwd_leaf fun z hzS ↦ ?_
  obtain ⟨y, hyS, hyL, hzy⟩ := hfwd_leaf z hzS
  exact ⟨y, hyS, hyL, reachBwd_of_reachFwd_of_isReversible hrev hpi hzS hzy⟩

theorem isUnichain_flowCancelledSubtypeKernel (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) (chi : ℝ) (hroot : rootState n V ∈ S)
    (hirr : Kernel.IsIrreducible Measure.count (flowCancelledSubtypeKernel S K chi)) :
    (flowCancelledSubtypeKernel S K chi).IsUnichain := by
  have : Nonempty (liftedSet S) := ⟨⟨(rootState n V, .down), mem_liftedSet_iff.mpr hroot⟩⟩
  exact Kernel.isUnichain_of_isIrreducible (flowCancelledSubtypeKernel S K chi)

omit [Fintype V] in
private lemma liftedMeasure_comap_prob (S : Finset (MaskedState n V))
    (pi : Measure (MaskedState n V)) [IsProbabilityMeasure pi]
    (hsupp : pi (S : Set (MaskedState n V))ᶜ = 0) :
    liftedMeasure pi (liftedSet S)ᶜ = 0 ∧
      IsProbabilityMeasure ((liftedMeasure pi).comap (Subtype.val : liftedSet S → _)) := by
  have hcompl : liftedMeasure pi (liftedSet S)ᶜ = 0 := by
    have hpre : (liftedSet S)ᶜ = Prod.fst ⁻¹' (S : Set (MaskedState n V))ᶜ := by
      rw [liftedSet_eq_preimage]; rfl
    rw [hpre, ← Measure.map_apply measurable_fst
      S.finite_toSet.countable.measurableSet.compl, map_fst_liftedMeasure, hsupp]
  have hae : ∀ᵐ p ∂liftedMeasure pi, p ∈ Set.range (Subtype.val : liftedSet S → _) := by
    simpa only [Subtype.range_coe] using
      (ae_iff.mpr hcompl : ∀ᵐ p ∂liftedMeasure pi, p ∈ liftedSet S)
  exact ⟨hcompl,
    (MeasurableEmbedding.subtype_coe (measurableSet_liftedSet S)).isProbabilityMeasure_comap hae⟩

theorem stationary_flowCancelledSubtypeKernel_eq (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) [IsMarkovKernel K]
    (hstep : ∀ z, fwdMass K z + bwdMass K z = 0 ∨
      ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z)
    (hclosed : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S)
    (pi : Measure (MaskedState n V)) [IsProbabilityMeasure pi]
    (hsupp : pi (S : Set (MaskedState n V))ᶜ = 0)
    (hrev : K.IsReversible pi) (chi : ℝ) (hroot : rootState n V ∈ S)
    (hirr : Kernel.IsIrreducible Measure.count (flowCancelledSubtypeKernel S K chi)) :
    let subK := flowCancelledSubtypeKernel S K chi
    let hM := isMarkovKernel_flowCancelledSubtypeKernel S K hstep hclosed chi
    let hU := isUnichain_flowCancelledSubtypeKernel S K chi hroot hirr
    let stat : Measure (liftedSet S) := (liftedMeasure pi).comap Subtype.val
    IsProbabilityMeasure stat ∧ subK.Invariant stat ∧
      @Kernel.IsUnichain.stationary _ _ _ _ subK hM hU = stat ∧
      (∀ ν : Measure (liftedSet S), IsProbabilityMeasure ν → subK.Invariant ν → ν = stat) := by
  intro subK hM hU stat
  have := isMarkovKernel_flowCancelledKernel K hstep chi
  obtain ⟨hcompl, hprob⟩ := liftedMeasure_comap_prob S pi hsupp
  have hinv : subK.Invariant stat :=
    (Kernel.invariant_comap_subtype_iff (flowCancelledKernel K chi) (measurableSet_liftedSet S)
      (isClosedSet_liftedSet_flowCancelledKernel S K hclosed chi)
      (liftedMeasure pi) hcompl).2 (invariant_liftedMeasure_flowCancelledKernel K hstep pi hrev chi)
  have hstat_eq : @Kernel.IsUnichain.stationary _ _ _ _ subK hM hU = stat :=
    (@Kernel.IsUnichain.eq_stationary _ _ _ _ subK hM hU stat hprob hinv).symm
  refine ⟨hprob, hinv, hstat_eq, fun ν hν hν_inv ↦ ?_⟩
  rw [← hstat_eq]; exact @Kernel.IsUnichain.eq_stationary _ _ _ _ subK hM hU ν hν hν_inv

/-- **Repaired ergodicity (`thm:main_momentum_stationarity`)**: when `0 < χ ≤ 1` and `S` contains
an interior state `z` with both `0 < fwdMass K z` and `0 < bwdMass K z` (automatic when `2 ≤ n`
for single-site chains), the irreducible lifted chain is aperiodic and converges in total
variation to `stat = (liftedMeasure pi).comap Subtype.val`. -/
theorem isAperiodic_flowCancelledSubtypeKernel (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) {chi : ℝ} (hchi0 : 0 < chi) (hchi1 : chi ≤ 1)
    (hirr : Kernel.IsIrreducible Measure.count (flowCancelledSubtypeKernel S K chi))
    (hint : ∃ z ∈ S, 0 < fwdMass K z ∧ 0 < bwdMass K z) :
    (flowCancelledSubtypeKernel S K chi).IsAperiodic := by
  obtain ⟨z, hzS, hfz, hbz⟩ := hint
  have hne0 : fwdMass K z + bwdMass K z ≠ 0 := (add_pos hfz hbz).ne'
  have hz_mem : (z, MomentumDir.down) ∈ liftedSet S := mem_liftedSet_iff.mpr hzS
  have hself :
      0 < flowCancelledSubtypeKernel S K chi ⟨(z, .down), hz_mem⟩ {⟨(z, .down), hz_mem⟩} := by
    rw [flowCancelledSubtypeKernel_def, Kernel.subtype_apply_singleton,
      flowCancelledKernel_apply_down_stay K hchi0.le hchi1 hne0, ENNReal.ofReal_pos, minDirMass_def]
    exact mul_pos hchi0 (lt_min hfz hbz)
  exact (Kernel.isAperiodic_iff_period_eq_one ⟨(z, .down), hz_mem⟩).mpr
    (Kernel.period_eq_one_of_pos_apply hself)

theorem tendsto_tvDist_flowCancelledSubtypeKernel (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) [IsMarkovKernel K]
    (hstep : ∀ z, fwdMass K z + bwdMass K z = 0 ∨
      ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z)
    (hclosed : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S)
    (pi : Measure (MaskedState n V)) [IsProbabilityMeasure pi]
    (hsupp : pi (S : Set (MaskedState n V))ᶜ = 0)
    (hrev : K.IsReversible pi) {chi : ℝ} (hchi0 : 0 < chi) (hchi1 : chi ≤ 1)
    (hroot : rootState n V ∈ S)
    (hirr : Kernel.IsIrreducible Measure.count (flowCancelledSubtypeKernel S K chi))
    (hint : ∃ z ∈ S, 0 < fwdMass K z ∧ 0 < bwdMass K z)
    (ν : Measure (liftedSet S)) [IsProbabilityMeasure ν] :
    Tendsto (fun t : ℕ ↦ tvDist (((flowCancelledSubtypeKernel S K chi) ^ t) ∘ₘ ν)
        ((liftedMeasure pi).comap Subtype.val)) atTop (𝓝 0) := by
  have := isMarkovKernel_flowCancelledSubtypeKernel S K hstep hclosed chi
  have hU := isUnichain_flowCancelledSubtypeKernel S K chi hroot hirr
  have hAp := isAperiodic_flowCancelledSubtypeKernel S K hchi0 hchi1 hirr hint
  obtain ⟨_, _, hstat, _⟩ := stationary_flowCancelledSubtypeKernel_eq S K hstep hclosed pi hsupp
    hrev chi hroot hirr
  rw [← hstat]; exact hU.tendsto_tvDist_pow_comp_of_isAperiodic hAp ν

end SubtypeAndErgodicity

/-! ### Erratum E2: Parity-Grading Obstruction and Case-1 Disproofs -/

section ParityAndErratumE2

variable {n : ℕ} {V : Type*}

/-- Parity grading `(depth z + 1_{d = ↑}) % 2` on `LiftedState n V`. -/
def liftedParity (p : LiftedState n V) : ℕ :=
  (depth p.1 + if p.2 = MomentumDir.up then 1 else 0) % 2

theorem liftedParity_def (p : LiftedState n V) :
    liftedParity p = (depth p.1 + if p.2 = MomentumDir.up then 1 else 0) % 2 := by rfl

@[simp] theorem liftedParity_down (z : MaskedState n V) :
    liftedParity (z, MomentumDir.down) = depth z % 2 := by simp [liftedParity_def]

@[simp] theorem liftedParity_up (z : MaskedState n V) :
    liftedParity (z, MomentumDir.up) = (depth z + 1) % 2 := by simp [liftedParity_def]

theorem liftedParity_lt_two (p : LiftedState n V) : liftedParity p < 2 := Nat.mod_lt _ (by norm_num)

theorem liftedParity_down_ne_up (z : MaskedState n V) :
    liftedParity (z, MomentumDir.down) ≠ liftedParity (z, MomentumDir.up) := by
  rw [liftedParity_down, liftedParity_up]; omega

variable [Fintype V] [MeasurableSpace (MaskedState n V)]
  [MeasurableSingletonClass (MaskedState n V)]

/-- For any unit-step base kernel `K` on `S`, if either `chi = 0` or every state in `S` has
`fwdMass K z = 0 ∨ bwdMass K z = 0`, every positive one-step transition flips `liftedParity`. -/
theorem liftedParity_eq_of_flowCancelledSubtypeKernel_pos (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V))
    (hunit : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → depth u = depth z + 1 ∨ depth z = depth u + 1)
    {chi : ℝ} (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    (hno_stay : chi = 0 ∨ ∀ z ∈ S, fwdMass K z = 0 ∨ bwdMass K z = 0)
    (hact : ∀ z ∈ S, fwdMass K z + bwdMass K z ≠ 0)
    {x y : liftedSet S} (hpos : 0 < flowCancelledSubtypeKernel S K chi x {y}) :
    liftedParity y.1 = (liftedParity x.1 + 1) % 2 := by
  rcases x with ⟨⟨z, d⟩, hzS⟩; rcases y with ⟨⟨u, d'⟩, huS⟩
  rw [mem_liftedSet_iff] at hzS huS
  rw [flowCancelledSubtypeKernel_def, Kernel.subtype_apply_singleton] at hpos
  have hz_act := hact z hzS
  have hstay0 : chi * minDirMass K z = 0 := by
    rcases hno_stay with rfl | hz; · exact zero_mul _
    rcases hz z hzS with hf0 | hb0
    · rw [minDirMass_def, hf0, min_eq_left (bwdMass_nonneg K z), mul_zero]
    · rw [minDirMass_def, hb0, min_eq_right (fwdMass_nonneg K z), mul_zero]
  have hstepK : ∀ {v : MaskedState n V}, 0 < ENNReal.ofReal ((K z).real {v}) →
      depth v = depth z + 1 ∨ depth z = depth v + 1 :=
    fun h ↦ hunit z hzS _ (ENNReal.ofReal_pos.mp h)
  cases d <;> cases d'
  · by_cases hlt : depth z < depth u
    · rw [flowCancelledKernel_apply_down_child K hchi0 hchi1 hz_act hlt] at hpos
      rcases hstepK hpos with hup | hdn <;> [simp [liftedParity_down, hup]; omega]
    · rcases eq_or_ne u z with rfl | hne
      · rw [flowCancelledKernel_apply_down_stay K hchi0 hchi1 hz_act, hstay0,
          ENNReal.ofReal_zero] at hpos; exact (lt_irrefl _ hpos).elim
      · rw [flowCancelledKernel_apply_down_down_of_not_lt_of_ne K hchi0 hchi1 hz_act hlt hne]
          at hpos; exact (lt_irrefl _ hpos).elim
  · rcases eq_or_ne u z with rfl | hne
    · simp [liftedParity_up, liftedParity_down]
    · rw [flowCancelledKernel_apply_down_up_of_ne K hchi0 hchi1 hz_act hne] at hpos
      exact (lt_irrefl _ hpos).elim
  · rcases eq_or_ne u z with rfl | hne
    · simp only [liftedParity_down, liftedParity_up]; omega
    · rw [flowCancelledKernel_apply_up_down_of_ne K hchi0 hchi1 hz_act hne] at hpos
      exact (lt_irrefl _ hpos).elim
  · by_cases hlt : depth u < depth z
    · rw [flowCancelledKernel_apply_up_parent K hchi0 hchi1 hz_act hlt] at hpos
      rcases hstepK hpos with hup | hdn
      · omega
      · simp only [liftedParity_up, hdn]; omega
    · rcases eq_or_ne u z with rfl | hne
      · rw [flowCancelledKernel_apply_up_stay K hchi0 hchi1 hz_act, hstay0,
          ENNReal.ofReal_zero] at hpos; exact (lt_irrefl _ hpos).elim
      · rw [flowCancelledKernel_apply_up_up_of_not_lt_of_ne K hchi0 hchi1 hz_act hlt hne] at hpos
        exact (lt_irrefl _ hpos).elim

theorem liftedParity_eq_of_flowCancelledSubtypeKernel_pow_pos (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V))
    (hunit : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → depth u = depth z + 1 ∨ depth z = depth u + 1)
    {chi : ℝ} (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    (hno_stay : chi = 0 ∨ ∀ z ∈ S, fwdMass K z = 0 ∨ bwdMass K z = 0)
    (hact : ∀ z ∈ S, fwdMass K z + bwdMass K z ≠ 0) :
    ∀ (t : ℕ) (x y : liftedSet S),
      0 < ((flowCancelledSubtypeKernel S K chi) ^ t) x {y} →
      liftedParity y.1 = (liftedParity x.1 + t) % 2 := by
  intro t; induction t with
  | zero =>
    intro x y hpos
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _)] at hpos
    by_cases hxy : y = x
    · rw [hxy]; simp [Nat.mod_eq_of_lt (liftedParity_lt_two x.1)]
    · rw [Set.indicator_of_notMem (fun hm ↦ hxy (Set.mem_singleton_iff.mp hm).symm)] at hpos
      exact (lt_irrefl _ hpos).elim
  | succ t ih =>
    intro x y hpos
    rw [add_comm t 1, Kernel.pow_add_apply_singleton, pow_one, pos_iff_ne_zero, Ne,
      tsum_eq_zero_iff] at hpos
    push Not at hpos; obtain ⟨w, hw⟩ := hpos
    have hp1 := liftedParity_eq_of_flowCancelledSubtypeKernel_pos S K hunit hchi0 hchi1 hno_stay
      hact (pos_iff_ne_zero.mpr (left_ne_zero_of_mul hw))
    have hp2 := ih w y (pos_iff_ne_zero.mpr (right_ne_zero_of_mul hw))
    rw [hp2, hp1, Nat.mod_add_mod]; congr 1; omega

theorem not_isAperiodic_flowCancelledSubtypeKernel (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V))
    (hunit : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → depth u = depth z + 1 ∨ depth z = depth u + 1)
    {chi : ℝ} (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    (hno_stay : chi = 0 ∨ ∀ z ∈ S, fwdMass K z = 0 ∨ bwdMass K z = 0)
    (hact : ∀ z ∈ S, fwdMass K z + bwdMass K z ≠ 0) (x : liftedSet S) :
    (∀ t ∈ (flowCancelledSubtypeKernel S K chi).returnLengths x, 2 ∣ t) ∧
      2 ∣ (flowCancelledSubtypeKernel S K chi).period x ∧
      ¬ (flowCancelledSubtypeKernel S K chi).IsAperiodic := by
  have heven : ∀ t ∈ (flowCancelledSubtypeKernel S K chi).returnLengths x, 2 ∣ t := fun t ht ↦ by
    have hp := liftedParity_eq_of_flowCancelledSubtypeKernel_pow_pos S K hunit hchi0 hchi1
      hno_stay hact t x x (Kernel.mem_returnLengths.mp ht).2
    omega
  have hdvd := Kernel.dvd_period_iff.mpr heven
  refine ⟨heven, hdvd, fun hAp ↦ ?_⟩
  rw [Kernel.isAperiodic_iff.mp hAp x] at hdvd; omega

private lemma sum_real_singleton_filter {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    (P : α → Prop) [DecidablePred P] :
    ∑ y : α with P y, μ.real {y} = μ.real {y : α | P y} := by
  have hs : {y : α | P y} = ⋃ y ∈ (Finset.univ.filter P), {y} := by ext y; simp
  rw [Measure.real_def, hs,
    measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
      (fun y _ ↦ measurableSet_singleton y),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rfl

/-- **Parity-grading TV non-convergence (`thm:main_momentum_stationarity` Erratum E2)**:
because `tvDist` takes values in `[0, 2]`, `1 ≤ tvDist μt stat` corresponds to `1/2` in the
`[0, 1]` normalization. -/
theorem tvDist_flowCancelledSubtypeKernel_ge_one (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) [IsMarkovKernel K]
    (hstep : ∀ z, fwdMass K z + bwdMass K z = 0 ∨
      ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z)
    (hclosed : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S)
    (hunit : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → depth u = depth z + 1 ∨ depth z = depth u + 1)
    (pi : Measure (MaskedState n V)) [IsProbabilityMeasure pi]
    (hsupp : pi (S : Set (MaskedState n V))ᶜ = 0) {chi : ℝ} (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    (hno_stay : chi = 0 ∨ ∀ z ∈ S, fwdMass K z = 0 ∨ bwdMass K z = 0)
    (hact : ∀ z ∈ S, fwdMass K z + bwdMass K z ≠ 0) (x₀ : liftedSet S) :
    (∀ t : ℕ, 1 ≤ tvDist (((flowCancelledSubtypeKernel S K chi) ^ t) ∘ₘ Measure.dirac x₀)
      ((liftedMeasure pi).comap Subtype.val)) ∧
      ¬ Tendsto (fun t : ℕ ↦
        tvDist (((flowCancelledSubtypeKernel S K chi) ^ t) ∘ₘ Measure.dirac x₀)
          ((liftedMeasure pi).comap Subtype.val)) atTop (𝓝 0) := by
  classical
  have := isMarkovKernel_flowCancelledSubtypeKernel S K hstep hclosed chi
  let subK := flowCancelledSubtypeKernel S K chi
  let stat : Measure (liftedSet S) := (liftedMeasure pi).comap Subtype.val
  have : IsProbabilityMeasure stat := (liftedMeasure_comap_prob S pi hsupp).2
  have hstat_singleton : ∀ y : liftedSet S, stat.real {y} = (1 / 2 : ℝ) * pi.real {y.1.1} := by
    intro y
    rw [Measure.real_def, show stat = (liftedMeasure pi).comap Subtype.val from rfl,
      (MeasurableEmbedding.subtype_coe (measurableSet_liftedSet S)).comap_apply,
      Set.image_singleton, liftedMeasure_apply_singleton, ENNReal.toReal_mul, Measure.real_def]
    simp [one_div]
  have hpiS : ∑ z : S, pi.real {z.1} = 1 := by
    have heq : (∑ z : S, pi {z.1}) = pi (S : Set (MaskedState n V)) := by
      have hbi : (⋃ z ∈ (Finset.univ : Finset S), ({z.1} : Set (MaskedState n V))) =
          (S : Set (MaskedState n V)) := by ext w; simp
      rw [← measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr
          fun h ↦ hne (Subtype.ext h)) (fun z _ ↦ measurableSet_singleton z.1), hbi]
    have hto := congrArg ENNReal.toReal (heq.trans
      ((prob_compl_eq_zero_iff S.finite_toSet.countable.measurableSet).mp hsupp))
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), ENNReal.toReal_one] at hto
    simpa [Measure.real_def] using hto
  have hstat_par : ∀ b < 2, stat.real {y : liftedSet S | liftedParity y.1 = b} = 1 / 2 := by
    intro b hb
    rw [← sum_real_singleton_filter stat (fun y : liftedSet S ↦ liftedParity y.1 = b),
      Finset.sum_filter, Fintype.sum_equiv (subLiftedEquiv S) _
      (fun q ↦ if liftedParity (q.1.1, q.2) = b then
        stat.real {⟨(q.1.1, q.2), mem_liftedSet_iff.mpr q.1.2⟩} else 0)
      (fun p ↦ by rcases p with ⟨⟨_, _⟩, _⟩; rfl), Fintype.sum_prod_type]
    have huniv : (∑ z : S, ∑ d : MomentumDir, if liftedParity (z.1, d) = b then
        stat.real {⟨(z.1, d), mem_liftedSet_iff.mpr z.2⟩} else 0) =
        ∑ z : S, (1 / 2 : ℝ) * pi.real {z.1} := Finset.sum_congr rfl fun z _ ↦ by
      rw [sum_momentumDir, hstat_singleton, hstat_singleton]
      rcases Nat.mod_two_eq_zero_or_one (depth z.1) with hmod | hmod <;>
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
        simp [liftedParity_down, liftedParity_up, Nat.add_mod, hmod]
    rw [huniv, ← Finset.mul_sum, hpiS, mul_one]
  have hstat_univ : ∑ y : liftedSet S, stat.real {y} = 1 := by
    simpa [Measure.real_def] using
      sum_real_singleton_filter stat (fun _ : liftedSet S ↦ True)
  have hge : ∀ t : ℕ, 1 ≤ tvDist (((subK ^ t : Kernel _ _) ∘ₘ Measure.dirac x₀)) stat := by
    intro t
    let μt : Measure (liftedSet S) := (subK ^ t : Kernel _ _) ∘ₘ Measure.dirac x₀
    have hμt_eq : μt = (subK ^ t : Kernel _ _) x₀ :=
      Measure.dirac_bind (Kernel.measurable (subK ^ t : Kernel _ _)) x₀
    have : IsProbabilityMeasure μt := by rw [hμt_eq]; infer_instance
    let P : liftedSet S → Prop := fun y ↦ liftedParity y.1 = (liftedParity x₀.1 + t) % 2
    have hnull : μt {y : liftedSet S | P y}ᶜ = 0 := by
      rw [hμt_eq, (measure_null_iff_singleton (Set.to_countable _)).mpr]
      intro y hy; by_contra hne0
      exact hy (liftedParity_eq_of_flowCancelledSubtypeKernel_pow_pos S K hunit hchi0 hchi1
        hno_stay hact t x₀ y (pos_iff_ne_zero.mpr hne0))
    have hμt_not : μt.real {y : liftedSet S | ¬ P y} = 0 := by
      simpa [Measure.real_def, Set.compl_ofPred] using congrArg ENNReal.toReal hnull
    have hμt_pos : μt.real {y : liftedSet S | P y} = 1 := by
      have h1 := (prob_compl_eq_zero_iff (Set.to_countable _).measurableSet).mp hnull
      simp [Measure.real_def, h1]
    have hstat_pos : stat.real {y : liftedSet S | P y} = 1 / 2 :=
      hstat_par ((liftedParity x₀.1 + t) % 2) (Nat.mod_lt _ (by norm_num))
    have hstat_not : ∑ y : liftedSet S with ¬ P y, stat.real {y} = 1 / 2 := by
      have htot := Finset.sum_filter_add_sum_filter_not Finset.univ P (fun y ↦ stat.real {y})
      rw [sum_real_singleton_filter, hstat_pos, hstat_univ] at htot; linarith
    have hpart1 : 1 / 2 ≤ ∑ y : liftedSet S with P y, |μt.real {y} - stat.real {y}| := by
      have hle := Finset.sum_le_sum (s := Finset.univ.filter P) fun y _ ↦
        le_abs_self (μt.real {y} - stat.real {y})
      rw [Finset.sum_sub_distrib, sum_real_singleton_filter, sum_real_singleton_filter,
        hμt_pos, hstat_pos] at hle; linarith
    have hpart2 : 1 / 2 ≤ ∑ y : liftedSet S with ¬ P y, |μt.real {y} - stat.real {y}| := by
      have hle := Finset.sum_le_sum (s := Finset.univ.filter fun y ↦ ¬ P y) fun y _ ↦
        (le_abs_self (stat.real {y} - μt.real {y})).trans_eq (abs_sub_comm _ _)
      rw [Finset.sum_sub_distrib, hstat_not, sum_real_singleton_filter, hμt_not] at hle; linarith
    rw [tvDist_eq_tsum_abs_singleton, tsum_fintype,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ P (fun y ↦ |μt.real {y} - stat.real {y}|)]
    change 1 ≤ _; linarith
  refine ⟨hge, fun htend ↦ ?_⟩
  have hle : 1 ≤ (0 : ℝ) := ge_of_tendsto htend (Eventually.of_forall hge); linarith

/-! ### Concrete Non-Degenerate Witnesses (`n = 2` and `n = 1` over `Bool`) -/

/-- Unit-depth adjacency predicate on `MaskedState n V`. -/
def unitStepCompat {n : ℕ} {V : Type*} (u v : MaskedState n V) : Prop :=
  depth u + 1 = depth v ∧ ∀ i : Fin n, u i = none ∨ u i = v i

theorem unitStepCompat_def {n : ℕ} {V : Type*} (u v : MaskedState n V) :
    unitStepCompat u v ↔ depth u + 1 = depth v ∧ ∀ i : Fin n, u i = none ∨ u i = v i := by rfl

instance instDecidableUnitStepCompat {n : ℕ} {V : Type*} [DecidableEq V]
    (u v : MaskedState n V) : Decidable (unitStepCompat u v) :=
  inferInstanceAs (Decidable (depth u + 1 = depth v ∧ ∀ i : Fin n, u i = none ∨ u i = v i))

/-- Symmetric unit-step conductance `1` between masked states differing by one revealed token. -/
noncomputable def unitStepConductance (n : ℕ) (V : Type*) [DecidableEq V]
    (u v : MaskedState n V) : ℝ≥0 :=
  if unitStepCompat u v ∨ unitStepCompat v u then 1 else 0

theorem unitStepConductance_def (n : ℕ) (V : Type*) [DecidableEq V] (u v : MaskedState n V) :
    unitStepConductance n V u v =
      if unitStepCompat u v ∨ unitStepCompat v u then 1 else 0 := by rfl

theorem isConductanceNetwork_unitStepConductance (n : ℕ) (V : Type*) [DecidableEq V] :
    IsConductanceNetwork (unitStepConductance n V) := by
  rw [isConductanceNetwork_iff]; intro u v
  by_cases h : unitStepCompat u v ∨ unitStepCompat v u <;>
    simp [unitStepConductance_def, h, or_comm]

omit [Fintype V] [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)] in
private lemma unitStepCompat_revealSite {z : MaskedState n V} {j : Fin n}
    (hj : j ∉ revealedSet z) (a : V) : unitStepCompat z (revealSite z j a) := by
  refine (unitStepCompat_def _ _).mpr ⟨(depth_revealSite_of_notMem hj a).symm, fun i ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; exact Or.inl (notMem_revealedSet_iff.mp hj)
  · exact Or.inr (revealSite_apply_of_ne z hij a).symm

omit [Fintype V] [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)] in
private lemma unitStepConductance_revealSite [DecidableEq V] {z : MaskedState n V} {j : Fin n}
    (hj : j ∉ revealedSet z) (a : V) : unitStepConductance n V z (revealSite z j a) = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl (unitStepCompat_revealSite hj a)) h

omit [Fintype V] [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)] in
private lemma unitStepConductance_remaskSite [DecidableEq V] {z : MaskedState n V} {i : Fin n}
    (hi : i ∈ revealedSet z) : unitStepConductance n V z (remaskSite z i) = 1 := by
  obtain ⟨a, _, heq⟩ := revealSite_remaskSite_of_mem hi
  have hnot : i ∉ revealedSet (remaskSite z i) := by simp [revealedSet_remaskSite]
  have hc : unitStepCompat (remaskSite z i) z := by
    simpa [heq] using unitStepCompat_revealSite hnot a
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hc) h

omit [Fintype V] [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)] in
private lemma exists_notMem_revealedSet {z : MaskedState n V} (hnot : ¬ isLeaf z) :
    ∃ j : Fin n, j ∉ revealedSet z := by
  have hlt : (revealedSet z).card < Fintype.card (Fin n) := by
    simpa [depth_def, Fintype.card_fin] using not_isLeaf_iff_depth_lt.mp hnot
  by_contra h; push Not at h
  have hc := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr h)
  rw [Finset.card_univ] at hc; omega

omit [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)] in
private lemma vertexConductance_unitStep_pos [DecidableEq V] (hn : 1 ≤ n) [Nonempty V]
    (z : MaskedState n V) : 0 < vertexConductance (unitStepConductance n V) z := by
  by_cases hleaf : isLeaf z
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp
      (by rw [← depth_def, depth_eq_iff_isLeaf.mpr hleaf]; omega)
    have hle := le_vertexConductance (unitStepConductance n V) z (remaskSite z i)
    rw [unitStepConductance_remaskSite hi, NNReal.coe_one] at hle; linarith
  · obtain ⟨j, hj⟩ := exists_notMem_revealedSet hleaf; obtain ⟨a⟩ := ‹Nonempty V›
    have hle := le_vertexConductance (unitStepConductance n V) z (revealSite z j a)
    rw [unitStepConductance_revealSite hj a, NNReal.coe_one] at hle; linarith

private lemma unitStep_kernel_unit [DecidableEq V] (hn : 1 ≤ n) [Nonempty V]
    (z u : MaskedState n V)
    (hpos : 0 < (conductanceKernel (unitStepConductance n V) z).real {u}) :
    depth u = depth z + 1 ∨ depth z = depth u + 1 := by
  have hvpos := vertexConductance_unitStep_pos hn z
  rw [conductanceKernel_real_singleton_of_pos hvpos] at hpos
  have hcpos : 0 < (unitStepConductance n V z u : ℝ) := (div_pos_iff_of_pos_right hvpos).mp hpos
  have hne0 : unitStepConductance n V z u ≠ 0 := fun h0 ↦ by simp [h0] at hcpos
  have hc : unitStepCompat z u ∨ unitStepCompat u z := by
    by_contra hnot; exact hne0 (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
  exact hc.imp (fun h1 ↦ ((unitStepCompat_def z u).mp h1).1.symm)
    (fun h2 ↦ ((unitStepCompat_def u z).mp h2).1.symm)

private lemma unitStep_reachFwd_from_root [DecidableEq V] (hn : 1 ≤ n) [Nonempty V]
    (z : MaskedState n V) :
    ReachFwd Finset.univ (conductanceKernel (unitStepConductance n V)) (rootState n V) z := by
  have hprefix : ∀ (k : ℕ) (hk : k ≤ n) (z' : MaskedState n V),
      (∀ i : Fin n, k ≤ i.1 → z' i = none) →
      ReachFwd Finset.univ (conductanceKernel (unitStepConductance n V)) (rootState n V) z' := by
    intro k; induction k with
    | zero =>
      intro _ z' hz'
      rw [show z' = rootState n V from
        funext fun i ↦ (hz' i (Nat.zero_le _)).trans (rootState_apply i).symm]
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk z' hz'; let idx : Fin n := ⟨k, hk⟩; let prev := remaskSite z' idx
      have hprev : ∀ i : Fin n, k ≤ i.1 → prev i = none := fun i hi ↦ by
        by_cases hik : i = idx
        · subst hik; simp [prev]
        · have hgt : k + 1 ≤ i.1 := by have : i.1 ≠ k := fun h ↦ hik (Fin.ext h); omega
          simp [prev, remaskSite_apply_of_ne z' hik, hz' i hgt]
      have hreach := ih (Nat.le_of_succ_le hk) prev hprev
      rcases hval : z' idx with _ | a
      · rw [show z' = prev from funext fun i ↦ by
          by_cases hik : i = idx <;> simp [prev, hval, hik, remaskSite_apply_of_ne]]; exact hreach
      · have hnot : idx ∉ revealedSet prev := by simp [prev]
        have heq_rev : revealSite prev idx a = z' := funext fun i ↦ by
          by_cases hik : i = idx <;> [(subst hik; simp [hval]);
            simp [prev, revealSite_apply_of_ne prev hik, remaskSite_apply_of_ne z' hik]]
        have hvpos := vertexConductance_unitStep_pos hn prev
        have hposK : 0 < (conductanceKernel (unitStepConductance n V) prev).real {z'} := by
          rw [← heq_rev, conductanceKernel_real_singleton_of_pos hvpos,
            unitStepConductance_revealSite hnot a, NNReal.coe_one]; exact div_pos zero_lt_one hvpos
        refine Relation.ReflTransGen.tail hreach ⟨Finset.mem_univ _, ?_, hposK⟩
        rw [← heq_rev, depth_revealSite_of_notMem hnot a]; omega
  exact hprefix n (le_refl n) z fun i hi ↦ (Nat.not_le_of_gt i.isLt hi).elim

private lemma unitStep_reachFwd_to_leaf [DecidableEq V] (hn : 1 ≤ n) (a₀ : V)
    (z : MaskedState n V) :
    ∃ y ∈ (Finset.univ : Finset (MaskedState n V)),
      isLeaf y ∧ ReachFwd Finset.univ (conductanceKernel (unitStepConductance n V)) z y := by
  have : Nonempty V := ⟨a₀⟩
  have hind : ∀ (m : ℕ) (w : MaskedState n V), n - depth w = m →
      ∃ y, isLeaf y ∧ ReachFwd Finset.univ (conductanceKernel (unitStepConductance n V)) w y := by
    intro m; induction m with
    | zero =>
      intro w hm
      exact ⟨w, depth_eq_iff_isLeaf.mp (by have := depth_le w; omega), Relation.ReflTransGen.refl⟩
    | succ m ih =>
      intro w hm
      have hnotL : ¬ isLeaf w := by rw [← depth_eq_iff_isLeaf]; have := depth_le w; omega
      obtain ⟨j, hj⟩ := exists_notMem_revealedSet hnotL
      obtain ⟨y, hyL, hreach⟩ := ih (revealSite w j a₀)
        (by rw [depth_revealSite_of_notMem hj a₀]; omega)
      have hvpos := vertexConductance_unitStep_pos hn w
      have hposK :
          0 < (conductanceKernel (unitStepConductance n V) w).real {revealSite w j a₀} := by
        rw [conductanceKernel_real_singleton_of_pos hvpos, unitStepConductance_revealSite hj a₀,
          NNReal.coe_one]; exact div_pos zero_lt_one hvpos
      refine ⟨y, hyL, Relation.ReflTransGen.head ⟨Finset.mem_univ _, ?_, hposK⟩ hreach⟩
      rw [depth_revealSite_of_notMem hj a₀]; omega
  obtain ⟨y, hyL, hyR⟩ := hind (n - depth z) z rfl
  exact ⟨y, Finset.mem_univ y, hyL, hyR⟩

private lemma unitStep_setup [DecidableEq V] (hn : 1 ≤ n) [Nonempty V] (a₀ : V) (chi : ℝ)
    (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1) :
    let c := unitStepConductance n V; let K := conductanceKernel c
    let pi := (ENNReal.ofReal (totalConductance c))⁻¹ • conductanceMeasure c
    IsProbabilityMeasure pi ∧ K.IsReversible pi ∧
    (∀ z, fwdMass K z + bwdMass K z = 0 ∨
      ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z) ∧
    (∀ z : MaskedState n V, fwdMass K z + bwdMass K z ≠ 0) ∧
    (∀ z ∈ (Finset.univ : Finset (MaskedState n V)), ∀ u,
      0 < (K z).real {u} → depth u = depth z + 1 ∨ depth z = depth u + 1) ∧
    Kernel.IsIrreducible Measure.count (flowCancelledSubtypeKernel Finset.univ K chi) := by
  intro c K pi
  have hc := isConductanceNetwork_unitStepConductance n V
  have htot := lt_of_lt_of_le (vertexConductance_unitStep_pos hn (rootState n V))
    (vertexConductance_le_totalConductance c _)
  have hpi_prob := isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure htot
  have hrev : K.IsReversible pi := by
    rw [Kernel.isReversible_iff_singleton]; intro x y
    have hxy := (Kernel.isReversible_iff_singleton.mp (isReversible_conductanceKernel hc)) x y
    change ((ENNReal.ofReal (totalConductance c))⁻¹ • conductanceMeasure c) {x} * K x {y} =
      ((ENNReal.ofReal (totalConductance c))⁻¹ • conductanceMeasure c) {y} * K y {x}
    simp only [smul_apply, smul_eq_mul, mul_assoc]; congr 1
  have hpi_pos : ∀ w ∈ (Finset.univ : Finset (MaskedState n V)), 0 < pi.real {w} := fun w _ ↦ by
    change 0 < ((ENNReal.ofReal (totalConductance c))⁻¹ • conductanceMeasure c).real {w}
    rw [Measure.real_def, smul_apply, smul_eq_mul, conductanceMeasure_singleton,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal htot.le,
      ENNReal.toReal_ofReal (vertexConductance_nonneg c w)]
    exact mul_pos (inv_pos.mpr htot) (vertexConductance_unitStep_pos hn w)
  have hunit : ∀ z ∈ (Finset.univ : Finset (MaskedState n V)), ∀ u,
      0 < (K z).real {u} → depth u = depth z + 1 ∨ depth z = depth u + 1 :=
    fun z _ u h ↦ unitStep_kernel_unit hn z u h
  have hstep : ∀ z, fwdMass K z + bwdMass K z = 0 ∨
      ∀ u, 0 < (K z).real {u} → depth z < depth u ∨ depth u < depth z := fun z ↦
    Or.inr fun u h ↦ (unitStep_kernel_unit hn z u h).imp (fun h1 ↦ by omega) (fun h2 ↦ by omega)
  have hact : ∀ z : MaskedState n V, fwdMass K z + bwdMass K z ≠ 0 := fun z ↦ by
    rw [fwdMass_add_bwdMass_eq_one K fun u h ↦
      (unitStep_kernel_unit hn z u h).imp (fun h1 ↦ by omega) (fun h2 ↦ by omega)]
    exact one_ne_zero
  exact ⟨hpi_prob, hrev, hstep, hact, hunit,
    isIrreducible_flowCancelledSubtypeKernel_of_reversible Finset.univ K hstep pi hrev hpi_pos
      hchi0 hchi1 (Finset.mem_univ _) (hact _) (fun y _ _ ↦ hact y)
      (fun z _ ↦ unitStep_reachFwd_from_root hn z) (fun z _ ↦ unitStep_reachFwd_to_leaf hn a₀ z)⟩

private lemma unitStep_erratum_witness [DecidableEq V] (hn : 1 ≤ n) [Nonempty V] (a₀ : V)
    (chi : ℝ) (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    (hno_stay : chi = 0 ∨ ∀ z ∈ (Finset.univ : Finset (MaskedState n V)),
      fwdMass (conductanceKernel (unitStepConductance n V)) z = 0 ∨
      bwdMass (conductanceKernel (unitStepConductance n V)) z = 0) :
    let c := unitStepConductance n V; let K := conductanceKernel c
    let pi := (ENNReal.ofReal (totalConductance c))⁻¹ • conductanceMeasure c
    let subK := flowCancelledSubtypeKernel Finset.univ K chi
    let stat : Measure (liftedSet (Finset.univ : Finset (MaskedState n V))) :=
      (liftedMeasure pi).comap Subtype.val
    let x₀ : liftedSet (Finset.univ : Finset (MaskedState n V)) :=
      ⟨(rootState n V, MomentumDir.down), mem_liftedSet_iff.mpr (Finset.mem_univ _)⟩
    IsProbabilityMeasure pi ∧ K.IsReversible pi ∧ Kernel.IsIrreducible Measure.count subK ∧
      subK.IsUnichain ∧ subK.Invariant stat ∧ ¬ subK.IsAperiodic ∧
      (∀ t : ℕ, 1 ≤ tvDist ((subK ^ t) ∘ₘ Measure.dirac x₀) stat) ∧
      ¬ Tendsto (fun t : ℕ ↦ tvDist ((subK ^ t) ∘ₘ Measure.dirac x₀) stat) atTop (𝓝 0) := by
  intro c K pi subK stat x₀
  obtain ⟨hpi_prob, hrev, hstep, hact, hunit, hirr⟩ := unitStep_setup hn a₀ chi hchi0 hchi1
  have hclosed : ∀ z ∈ (Finset.univ : Finset (MaskedState n V)), ∀ u,
      0 < (K z).real {u} → u ∈ (Finset.univ : Finset (MaskedState n V)) :=
    fun _ _ u _ ↦ mem_univ u
  have hsupp : pi ((Finset.univ : Finset (MaskedState n V)) : Set _)ᶜ = 0 := by simp
  obtain ⟨_, hinv, _, _⟩ := stationary_flowCancelledSubtypeKernel_eq Finset.univ K hstep hclosed pi
    hsupp hrev chi (Finset.mem_univ _) hirr
  obtain ⟨htv, hnot_tend⟩ := tvDist_flowCancelledSubtypeKernel_ge_one Finset.univ K hstep hclosed
    hunit pi hsupp hchi0 hchi1 hno_stay (fun z _ ↦ hact z) x₀
  exact ⟨hpi_prob, hrev, hirr,
    isUnichain_flowCancelledSubtypeKernel Finset.univ K chi (Finset.mem_univ _) hirr, hinv,
    (not_isAperiodic_flowCancelledSubtypeKernel Finset.univ K hunit hchi0 hchi1 hno_stay
      (fun z _ ↦ hact z) x₀).2.2, htv, hnot_tend⟩

end ParityAndErratumE2

section ConcreteWitnesses

/-- **Concrete Erratum E2 witness (`n = 2, V = Bool, χ = 0`)**: the flow-cancelled lift of the
unit-step reversible chain on `MaskedState 2 Bool` at `χ = 0` is irreducible and unichain with
equal-split stationary law, yet is NOT aperiodic (period is divisible by `2`) and stays at
total-variation distance `≥ 1` from stationarity for all `t`. -/
theorem case1_n2_chi0_not_isAperiodic_and_tvDist_ge :
    let _ : MeasurableSpace (MaskedState 2 Bool) := ⊤
    let _ : MeasurableSingletonClass (MaskedState 2 Bool) := ⟨fun _ ↦ trivial⟩
    let c := unitStepConductance 2 Bool; let K := conductanceKernel c
    let pi := (ENNReal.ofReal (totalConductance c))⁻¹ • conductanceMeasure c
    let subK := flowCancelledSubtypeKernel Finset.univ K 0
    let stat : Measure (liftedSet (Finset.univ : Finset (MaskedState 2 Bool))) :=
      (liftedMeasure pi).comap Subtype.val
    let x₀ : liftedSet (Finset.univ : Finset (MaskedState 2 Bool)) :=
      ⟨(rootState 2 Bool, MomentumDir.down), mem_liftedSet_iff.mpr (Finset.mem_univ _)⟩
    IsProbabilityMeasure pi ∧ K.IsReversible pi ∧ Kernel.IsIrreducible Measure.count subK ∧
      subK.IsUnichain ∧ subK.Invariant stat ∧ ¬ subK.IsAperiodic ∧
      (∀ t : ℕ, 1 ≤ tvDist ((subK ^ t) ∘ₘ Measure.dirac x₀) stat) ∧
      ¬ Tendsto (fun t : ℕ ↦ tvDist ((subK ^ t) ∘ₘ Measure.dirac x₀) stat) atTop (𝓝 0) := by
  intro _ _
  exact unitStep_erratum_witness (n := 2) (V := Bool) (by norm_num) true 0 le_rfl zero_le_one
    (Or.inl rfl)

/-- **Repaired ergodicity witness (`n = 2, V = Bool, 0 < χ ≤ 1`)**: for any `0 < χ ≤ 1`, the
same `MaskedState 2 Bool` flow-cancelled chain is irreducible, unichain, aperiodic, and converges
in total variation to `stat` from every initial distribution `ν`. -/
theorem case1_n2_pos_chi_ergodic {chi : ℝ} (hchi0 : 0 < chi) (hchi1 : chi ≤ 1) :
    let _ : MeasurableSpace (MaskedState 2 Bool) := ⊤
    let _ : MeasurableSingletonClass (MaskedState 2 Bool) := ⟨fun _ ↦ trivial⟩
    let c := unitStepConductance 2 Bool; let K := conductanceKernel c
    let pi := (ENNReal.ofReal (totalConductance c))⁻¹ • conductanceMeasure c
    let subK := flowCancelledSubtypeKernel Finset.univ K chi
    let stat : Measure (liftedSet (Finset.univ : Finset (MaskedState 2 Bool))) :=
      (liftedMeasure pi).comap Subtype.val
    Kernel.IsIrreducible Measure.count subK ∧ subK.IsUnichain ∧ subK.IsAperiodic ∧
      ∀ (ν : Measure (liftedSet (Finset.univ : Finset (MaskedState 2 Bool)))),
        IsProbabilityMeasure ν →
        Tendsto (fun t : ℕ ↦ tvDist ((subK ^ t) ∘ₘ ν) stat) atTop (𝓝 0) := by
  intro _ _ c K pi subK stat
  obtain ⟨_, hrev, hstep, _, _, hirr⟩ :=
    unitStep_setup (n := 2) (V := Bool) (by norm_num) true chi hchi0.le hchi1
  have hclosed : ∀ z ∈ (Finset.univ : Finset (MaskedState 2 Bool)), ∀ u,
      0 < (K z).real {u} → u ∈ (Finset.univ : Finset (MaskedState 2 Bool)) :=
    fun _ _ u _ ↦ mem_univ u
  have hsupp : pi ((Finset.univ : Finset (MaskedState 2 Bool)) : Set _)ᶜ = 0 := by simp
  have hint :
      ∃ z ∈ (Finset.univ : Finset (MaskedState 2 Bool)), 0 < fwdMass K z ∧ 0 < bwdMass K z := by
    let z₁ : MaskedState 2 Bool := revealSite (rootState 2 Bool) (0 : Fin 2) true
    have h0not : (0 : Fin 2) ∉ revealedSet (rootState 2 Bool) := by simp
    have h1not : (1 : Fin 2) ∉ revealedSet z₁ := by simp [z₁]
    let c₁ := revealSite z₁ (1 : Fin 2) true
    have hdz₁ : depth z₁ = 1 := by simp [z₁, depth_revealSite_of_notMem]
    have hdc₁ : depth c₁ = 2 := by rw [depth_revealSite_of_notMem h1not, hdz₁]
    have hvpos := vertexConductance_unitStep_pos (n := 2) (V := Bool) (by norm_num) z₁
    have hKc : 0 < (K z₁).real {c₁} := by
      change 0 < (conductanceKernel c z₁).real {c₁}
      rw [conductanceKernel_real_singleton_of_pos hvpos,
        unitStepConductance_revealSite h1not true, NNReal.coe_one]; exact div_pos zero_lt_one hvpos
    have hKr : 0 < (K z₁).real {rootState 2 Bool} := by
      change 0 < (conductanceKernel c z₁).real {rootState 2 Bool}
      rw [conductanceKernel_real_singleton_of_pos hvpos,
        (isConductanceNetwork_unitStepConductance 2 Bool).symm z₁ (rootState 2 Bool),
        unitStepConductance_revealSite h0not true, NNReal.coe_one]; exact div_pos zero_lt_one hvpos
    refine ⟨z₁, Finset.mem_univ _, ?_, ?_⟩
    · rw [fwdMass_def]; exact lt_of_lt_of_le hKc (Finset.single_le_sum (a := c₁)
        (fun _ _ ↦ measureReal_nonneg) (Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, by omega⟩))
    · rw [bwdMass_def]; exact lt_of_lt_of_le hKr (Finset.single_le_sum (a := rootState 2 Bool)
        (fun _ _ ↦ measureReal_nonneg)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hdz₁, depth_rootState]; omega⟩))
  refine ⟨hirr, isUnichain_flowCancelledSubtypeKernel Finset.univ K chi (Finset.mem_univ _) hirr,
    isAperiodic_flowCancelledSubtypeKernel Finset.univ K hchi0 hchi1 hirr hint,
    fun ν _ ↦ tendsto_tvDist_flowCancelledSubtypeKernel Finset.univ K hstep hclosed pi hsupp
      hrev hchi0 hchi1 (Finset.mem_univ _) hirr hint ν⟩

/-- **Concrete Erratum E2 witness (`n = 1, V = Bool, χ = 1`)**: even under maximal cancellation
`χ = 1`, when `n = 1` there are no interior depths (`0 < depth z < 1`), so `minDirMass = 0`
everywhere, the chain remains irreducible and unichain, yet fails aperiodicity (`2 ∣ period`)
and stays at total-variation distance `≥ 1` from stationarity for all `t`. -/
theorem case1_n1_chi1_not_isAperiodic_and_tvDist_ge :
    let _ : MeasurableSpace (MaskedState 1 Bool) := ⊤
    let _ : MeasurableSingletonClass (MaskedState 1 Bool) := ⟨fun _ ↦ trivial⟩
    let c := unitStepConductance 1 Bool; let K := conductanceKernel c
    let pi := (ENNReal.ofReal (totalConductance c))⁻¹ • conductanceMeasure c
    let subK := flowCancelledSubtypeKernel Finset.univ K 1
    let stat : Measure (liftedSet (Finset.univ : Finset (MaskedState 1 Bool))) :=
      (liftedMeasure pi).comap Subtype.val
    let x₀ : liftedSet (Finset.univ : Finset (MaskedState 1 Bool)) :=
      ⟨(rootState 1 Bool, MomentumDir.down), mem_liftedSet_iff.mpr (Finset.mem_univ _)⟩
    IsProbabilityMeasure pi ∧ K.IsReversible pi ∧ Kernel.IsIrreducible Measure.count subK ∧
      subK.IsUnichain ∧ subK.Invariant stat ∧ ¬ subK.IsAperiodic ∧
      (∀ t : ℕ, 1 ≤ tvDist ((subK ^ t) ∘ₘ Measure.dirac x₀) stat) ∧
      ¬ Tendsto (fun t : ℕ ↦ tvDist ((subK ^ t) ∘ₘ Measure.dirac x₀) stat) atTop (𝓝 0) := by
  intro _ _
  refine unitStep_erratum_witness (n := 1) (V := Bool) (le_refl 1) true 1 zero_le_one (le_refl 1)
    (Or.inr fun z _ ↦ ?_)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (depth_le z) with hz0 | hz1
  · exact Or.inr (by rw [depth_eq_zero_iff.mp hz0, bwdMass_rootState])
  · exact Or.inl (fwdMass_eq_zero_of_isLeaf _ (depth_eq_iff_isLeaf.mp hz1))

end ConcreteWitnesses

end Papers.arxiv_2606_28301
