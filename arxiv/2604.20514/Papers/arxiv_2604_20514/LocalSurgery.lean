module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klippel, "Macroscopic loops in the
   random loop model on sparse random graphs", arXiv:2604.20514,
   https://arxiv.org/abs/2604.20514. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20514.LoopModel
public import Papers.arxiv_2604_20514.CutIntervals
public import TauCeti.Combinatorics.Enumerative.PerfectMatching
public import TauCeti.GroupTheory.Perm.SwapFactors
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Local Surgery and Slice Identities

Local indicator identities and integrability, the local split--merge--rewire rule
(`lem:local-surgery`), pointwise and integrated slice identities (`lem:pointwise-slice`,
`cor:integrated-slice`), and the sparsity upper bound (`lem:slice`).

## Main declarations

- `Papers.arxiv_2604_20514.indPlus_mul_indMinus_eq_zero`,
  `indPlus_add_indMinus_add_indNeq`, `indSame_eq_indPlus_add_indMinus`,
  `indPlus_ae_integrable`, `indMinus_ae_integrable`, `JPlus_add_JMinus_le_card`:
  indicator identities, integrability, and `J_+ + J_- ≤ |E|`.
- `Papers.arxiv_2604_20514.loopCount_insertMark_cross_sub`,
  `loopCount_insertMark_bar_sub`: local split--merge--rewire identities (`lem:local-surgery`).
- `Papers.arxiv_2604_20514.sum_indSame_eq_sum_inducedEdgeCount`,
  `JPlus_add_JMinus_eq_integral_slice`,
  `JPlus_add_JMinus_le_of_not_isMacroLoop`: slice identities and sparsity bound.

## Source correspondence

- `main.tex`: Section 3.1 (`839–925`), Section 3.3 (`1193–1335`).

## Formalization Notes

None.
-/

open MeasureTheory Set TauCeti

namespace Papers.arxiv_2604_20514

public section

/-! ### Local indicator identities and integrability -/

/-- `indPlus` is nonnegative everywhere. -/
theorem indPlus_nonneg {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) (s : UnitAddCircle) :
    0 ≤ indPlus ω e s := by
  by_cases hs : s ∈ ω.times
  · rw [indPlus_of_mem ω e hs]
  · rcases e with ⟨e_val, he⟩
    induction e_val using Sym2.ind with | _ x y =>
      classical
      rw [indPlus_apply_mk ω he hs]
      split_ifs <;> norm_num

/-- `indPlus` is at most `1` everywhere. -/
theorem indPlus_le_one {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) (s : UnitAddCircle) :
    indPlus ω e s ≤ 1 := by
  by_cases hs : s ∈ ω.times
  · rw [indPlus_of_mem ω e hs]; norm_num
  · rcases e with ⟨e_val, he⟩
    induction e_val using Sym2.ind with | _ x y =>
      classical
      rw [indPlus_apply_mk ω he hs]
      split_ifs <;> norm_num

/-- `indMinus` is nonnegative everywhere. -/
theorem indMinus_nonneg {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) (s : UnitAddCircle) :
    0 ≤ indMinus ω e s := by
  by_cases hs : s ∈ ω.times
  · rw [indMinus_of_mem ω e hs]
  · rcases e with ⟨e_val, he⟩
    induction e_val using Sym2.ind with | _ x y =>
      classical
      rw [indMinus_apply_mk ω he hs]
      split_ifs <;> norm_num

/-- `indMinus` is at most `1` everywhere. -/
theorem indMinus_le_one {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) (s : UnitAddCircle) :
    indMinus ω e s ≤ 1 := by
  by_cases hs : s ∈ ω.times
  · rw [indMinus_of_mem ω e hs]; norm_num
  · rcases e with ⟨e_val, he⟩
    induction e_val using Sym2.ind with | _ x y =>
      classical
      rw [indMinus_apply_mk ω he hs]
      split_ifs <;> norm_num

/-- At any time `s`, `indPlus` and `indMinus` cannot both be nonzero. -/
theorem indPlus_mul_indMinus_eq_zero {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) (s : UnitAddCircle) :
    indPlus ω e s * indMinus ω e s = 0 := by
  by_cases hs : s ∈ ω.times
  · simp [indPlus_of_mem ω e hs]
  · rcases e with ⟨e_val, he⟩
    induction e_val using Sym2.ind with | _ x y =>
      classical
      rw [indPlus_apply_mk ω he hs, indMinus_apply_mk ω he hs]
      split_ifs with h1 h2
      · exfalso
        let i := intervalOf (cutTimes ω) s
        let v := vertMatch (V := V) (cutTimes ω).card
        let m := (markMatching G ω (cutTimes ω)).val
        rw [loopPermOn_def] at h1 h2
        have hperm : (v * m).SameCycle (y, i, false) (y, i, true) := h2.symm.trans h1
        have hstep : (v * m) (m (y, i, false)) = (y, i, true) := by
          rw [Equiv.Perm.mul_apply]
          dsimp only [m, v]
          rw [(markMatching G ω (cutTimes ω)).2.apply_apply, vertMatch_apply, Bool.not_false]
        have hstep' : (v * m).SameCycle (m (y, i, false)) (y, i, true) :=
          ⟨(1 : ℤ), by rw [zpow_one]; exact hstep⟩
        have hrev : (v * m).SameCycle (y, i, false) (m (y, i, false)) := hperm.trans hstep'.symm
        exact (isPerfectMatching_vertMatch _).not_sameCycle_self_apply
          (markMatching G ω (cutTimes ω)).2 (y, i, false) hrev
      · simp
      · simp
      · simp

/-- `indNeq` is nonnegative everywhere. -/
theorem indNeq_nonneg {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) (s : UnitAddCircle) :
    0 ≤ indNeq ω e s := by
  by_cases hs : s ∈ ω.times
  · rw [indNeq_of_mem ω e hs]
  · rw [indNeq_of_not_mem ω e hs]
    have hp := indPlus_nonneg ω e s
    have hp1 := indPlus_le_one ω e s
    have hm := indMinus_nonneg ω e s
    have hm1 := indMinus_le_one ω e s
    have hmul := indPlus_mul_indMinus_eq_zero ω e s
    rcases mul_eq_zero.1 hmul with h | h <;> linarith

/-- `indNeq` is at most `1` everywhere. -/
theorem indNeq_le_one {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) (s : UnitAddCircle) :
    indNeq ω e s ≤ 1 := by
  by_cases hs : s ∈ ω.times
  · rw [indNeq_of_mem ω e hs]; norm_num
  · rw [indNeq_of_not_mem ω e hs]
    linarith [indPlus_nonneg ω e s, indMinus_nonneg ω e s]

/-- At regular times `s ∉ ω.times`, the three local indicators sum to `1`. -/
theorem indPlus_add_indMinus_add_indNeq {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times) :
    indPlus ω e s + indMinus ω e s + indNeq ω e s = 1 := by
  rw [indNeq_of_not_mem ω e hs]
  ring

/-- At regular times `s ∉ ω.times`, `indSame = indPlus + indMinus`. -/
theorem indSame_eq_indPlus_add_indMinus {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times) :
    indSame ω e s = indPlus ω e s + indMinus ω e s := by
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with | _ x y =>
    classical
    rw [indSame_apply_mk ω he hs, indPlus_apply_mk ω he hs, indMinus_apply_mk ω he hs]
    let i := intervalOf (cutTimes ω) s
    let v := vertMatch (V := V) (cutTimes ω).card
    let m := (markMatching G ω (cutTimes ω)).val
    have hv : Function.Involutive v := (isPerfectMatching_vertMatch _).involutive
    have hm : Function.Involutive m := (markMatching G ω (cutTimes ω)).2.involutive
    have hfinv : v⁻¹ = v := by
      apply Equiv.Perm.ext; intro r; exact v.symm_apply_eq.mpr (hv r).symm
    have hginv : m⁻¹ = m := by
      apply Equiv.Perm.ext; intro r; exact m.symm_apply_eq.mpr (hm r).symm
    have hleft : ∀ p q, (v * m).SameCycle (v p) (v q) ↔ (v * m).SameCycle p q := by
      intro p q
      have hinv : (v * m)⁻¹ = m * v := by rw [mul_inv_rev, hfinv, hginv]
      calc (v * m).SameCycle (v p) (v q)
          ↔ (m * v).SameCycle (v p) (v q) := by
            rw [← Equiv.Perm.sameCycle_inv (f := v * m), hinv]
        _ ↔ (m * v).SameCycle p q := hm.sameCycle_apply_apply_iff hv
        _ ↔ (v * m).SameCycle p q := by
            rw [← hinv, Equiv.Perm.sameCycle_inv]
    have heqv : loopOfStrand ω (x, i, false) = loopOfStrand ω (y, i, false) ↔
        (loopPermOn ω (cutTimes ω)).SameCycle (x, i, true) (y, i, true) ∨
          (loopPermOn ω (cutTimes ω)).SameCycle (x, i, true) (y, i, false) := by
      rw [loopOfStrand_def, loopOfStrand_def]
      change Quotient.mk (loopSetoid ω) (x, i, false) =
        Quotient.mk (loopSetoid ω) (y, i, false) ↔ _
      rw [Quotient.eq]
      change Relation.EqvGen (fun a b ↦ b = m a ∨ b = v a) (x, i, false) (y, i, false) ↔ _
      have h1 : (v * m).SameCycle (x, i, false) (y, i, false) ↔
          (v * m).SameCycle (x, i, true) (y, i, true) := by
        have h' := (hleft (x, i, false) (y, i, false)).symm
        dsimp only [v] at h'
        rwa [vertMatch_apply, vertMatch_apply, Bool.not_false] at h'
      have hstep : (v * m) (m (x, i, false)) = (x, i, true) := by
        rw [Equiv.Perm.mul_apply, hm (x, i, false)]
        dsimp only [v]
        rw [vertMatch_apply, Bool.not_false]
      have hstep' : (v * m).SameCycle (m (x, i, false)) (x, i, true) :=
        ⟨(1 : ℤ), by rw [zpow_one]; exact hstep⟩
      have h2 : (v * m).SameCycle (m (x, i, false)) (y, i, false) ↔
          (v * m).SameCycle (x, i, true) (y, i, false) :=
        ⟨fun h ↦ hstep'.symm.trans h, fun h ↦ hstep'.trans h⟩
      rw [hv.eqvGen_iff_sameCycle hm, h1, h2, loopPermOn_def]
    have hnot : ¬ ((loopPermOn ω (cutTimes ω)).SameCycle (x, i, true) (y, i, true) ∧
        (loopPermOn ω (cutTimes ω)).SameCycle (x, i, true) (y, i, false)) := by
      rintro ⟨h1, h2⟩
      rw [loopPermOn_def] at h1 h2
      have hperm : (v * m).SameCycle (y, i, false) (y, i, true) := h2.symm.trans h1
      have hstep : (v * m) (m (y, i, false)) = (y, i, true) := by
        rw [Equiv.Perm.mul_apply, hm (y, i, false)]
        dsimp only [v]
        rw [vertMatch_apply, Bool.not_false]
      have hstep' : (v * m).SameCycle (m (y, i, false)) (y, i, true) :=
        ⟨(1 : ℤ), by rw [zpow_one]; exact hstep⟩
      exact (isPerfectMatching_vertMatch _).not_sameCycle_self_apply
        (markMatching G ω (cutTimes ω)).2 (y, i, false) (hperm.trans hstep'.symm)
    by_cases hp : (loopPermOn ω (cutTimes ω)).SameCycle (x, i, true) (y, i, true) <;>
      by_cases hmi : (loopPermOn ω (cutTimes ω)).SameCycle (x, i, true) (y, i, false)
    · exfalso; exact hnot ⟨hp, hmi⟩
    · have hs' : loopOfStrand ω (x, i, false) = loopOfStrand ω (y, i, false) :=
        heqv.2 (Or.inl hp)
      dsimp only [i] at hs' hp hmi
      simp [hs', hp, hmi]
    · have hs' : loopOfStrand ω (x, i, false) = loopOfStrand ω (y, i, false) :=
        heqv.2 (Or.inr hmi)
      dsimp only [i] at hs' hp hmi
      simp [hs', hp, hmi]
    · have hs' : loopOfStrand ω (x, i, false) ≠ loopOfStrand ω (y, i, false) := by
        intro h; rcases heqv.1 h with h' | h' <;> contradiction
      dsimp only [i] at hs' hp hmi
      simp [hs', hp, hmi]

private lemma measurable_intervalOf_cutTimes {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) : Measurable (intervalOf (cutTimes ω)) := by
  classical
  refine measurable_to_countable' fun i ↦ ?_
  have hpre : intervalOf (cutTimes ω) ⁻¹' {i} =
      {s : UnitAddCircle | unitCoord (timeAt (cutTimes ω) i) ≤ unitCoord s} ∩
        if i + 1 = 0 then Set.univ
        else {s : UnitAddCircle | unitCoord s < unitCoord (timeAt (cutTimes ω) (i + 1))} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
      intervalOf_eq_iff (zero_mem_cutTimes ω) s i]
    split_ifs with hi
    · simp [hi]
    · simp [hi]
  rw [hpre]
  refine (measurableSet_le measurable_const measurable_unitCoord).inter ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact measurableSet_lt measurable_unitCoord measurable_const

/-- `indPlus ω e` is integrable on `UnitAddCircle`. -/
theorem indPlus_ae_integrable {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) : Integrable (indPlus ω e) := by
  classical
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with | _ x y =>
    let f : Fin (cutTimes ω).card → ℝ := fun i ↦
      if (loopPermOn ω (cutTimes ω)).SameCycle (x, i, true) (y, i, true) then 1 else 0
    have hfun : indPlus ω ⟨s(x, y), he⟩ = fun s ↦
        if s ∈ ω.times then 0 else f (intervalOf (cutTimes ω) s) := by
      ext s
      by_cases hs : s ∈ ω.times
      · simp [hs]
      · simp [indPlus_apply_mk ω he hs, hs, f]
    have hmeas : Measurable (indPlus ω ⟨s(x, y), he⟩) := by
      rw [hfun]
      exact Measurable.ite ω.times.finite_toSet.measurableSet measurable_const
        (show Measurable (f ∘ intervalOf (cutTimes ω)) from
          Measurable.of_discrete.comp (measurable_intervalOf_cutTimes ω))
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_of_nonneg (indPlus_nonneg ω ⟨s(x, y), he⟩ s)]
    exact indPlus_le_one ω ⟨s(x, y), he⟩ s

/-- `indMinus ω e` is integrable on `UnitAddCircle`. -/
theorem indMinus_ae_integrable {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) : Integrable (indMinus ω e) := by
  classical
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with | _ x y =>
    let f : Fin (cutTimes ω).card → ℝ := fun i ↦
      if (loopPermOn ω (cutTimes ω)).SameCycle (x, i, true) (y, i, false) then 1 else 0
    have hfun : indMinus ω ⟨s(x, y), he⟩ = fun s ↦
        if s ∈ ω.times then 0 else f (intervalOf (cutTimes ω) s) := by
      ext s
      by_cases hs : s ∈ ω.times
      · simp [hs]
      · simp [indMinus_apply_mk ω he hs, hs, f]
    have hmeas : Measurable (indMinus ω ⟨s(x, y), he⟩) := by
      rw [hfun]
      exact Measurable.ite ω.times.finite_toSet.measurableSet measurable_const
        (show Measurable (f ∘ intervalOf (cutTimes ω)) from
          Measurable.of_discrete.comp (measurable_intervalOf_cutTimes ω))
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_of_nonneg (indMinus_nonneg ω ⟨s(x, y), he⟩ s)]
    exact indMinus_le_one ω ⟨s(x, y), he⟩ s

/-- `JPlus ω` is nonnegative. -/
theorem JPlus_nonneg {V : Type*} [Fintype V] {G : SimpleGraph V} (ω : TimedConfig G) :
    0 ≤ JPlus ω := by
  rw [JPlus_def]
  exact Finset.sum_nonneg fun e _ ↦ integral_nonneg (indPlus_nonneg ω e)

/-- `JMinus ω` is nonnegative. -/
theorem JMinus_nonneg {V : Type*} [Fintype V] {G : SimpleGraph V} (ω : TimedConfig G) :
    0 ≤ JMinus ω := by
  rw [JMinus_def]
  exact Finset.sum_nonneg fun e _ ↦ integral_nonneg (indMinus_nonneg ω e)

/-- `JPlus ω + JMinus ω` is bounded above by the edge count `|E|`. -/
theorem JPlus_add_JMinus_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (ω : TimedConfig G) :
    JPlus ω + JMinus ω ≤ Fintype.card (GraphEdge G) := by
  rw [JPlus_def, JMinus_def, ← Finset.sum_add_distrib]
  have hle : ∀ e : GraphEdge G,
      (∫ s : UnitAddCircle, indPlus ω e s) + (∫ s : UnitAddCircle, indMinus ω e s) ≤ 1 := by
    intro e
    rw [← integral_add (indPlus_ae_integrable ω e) (indMinus_ae_integrable ω e)]
    have hpt : ∀ s : UnitAddCircle, indPlus ω e s + indMinus ω e s ≤ 1 := by
      intro s
      by_cases hs : s ∈ ω.times
      · simp [indPlus_of_mem ω e hs, indMinus_of_mem ω e hs]
      · linarith [indPlus_add_indMinus_add_indNeq ω e hs, indNeq_nonneg ω e s]
    have h1 : (∫ _ : UnitAddCircle, (1 : ℝ)) = 1 := by
      simp [integral_const, smul_eq_mul, measureReal_def]
    calc ∫ s : UnitAddCircle, indPlus ω e s + indMinus ω e s
        ≤ ∫ _ : UnitAddCircle, (1 : ℝ) :=
          integral_mono ((indPlus_ae_integrable ω e).add (indMinus_ae_integrable ω e))
            (integrable_const 1) hpt
      _ = 1 := h1
  calc ∑ e : GraphEdge G,
        ((∫ s : UnitAddCircle, indPlus ω e s) + (∫ s : UnitAddCircle, indMinus ω e s))
      ≤ ∑ _e : GraphEdge G, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ hle e
    _ = Fintype.card (GraphEdge G) := by simp

/-! ### Local split--merge--rewire rule (`lem:local-surgery`) -/

private lemma sameCycle_exists_nat {α : Type*} [Finite α] {σ : Equiv.Perm α} {c d : α}
    (h : σ.SameCycle c d) : ∃ n : ℕ, (σ ^ n) c = d := by
  obtain ⟨k, hk⟩ := h
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hm : 0 < orderOf σ := hfin.orderOf_pos
  let m : ℕ := orderOf σ
  let q : ℤ := k / (m : ℤ)
  let r : ℕ := k.natMod m
  have hmod : (k % (m : ℤ)) = (r : ℤ) := by
    dsimp only [r]
    rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg k (by positivity))]
  have hk_eq0 : k = (m : ℤ) * q + k % (m : ℤ) := by dsimp only [q]; rw [Int.emod_def]; ring
  have hk_eq : k = (m : ℤ) * q + (r : ℤ) := by rw [← hmod]; exact hk_eq0
  have hpow : σ ^ k = σ ^ r := by
    rw [hk_eq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one, one_zpow,
      one_mul]
  exact ⟨r, by rw [← hk, ← hpow]⟩

private lemma orbitCount_mul_swap_mul_swap {α : Type*} [Finite α] [DecidableEq α]
    {σ : Equiv.Perm α} {a b c d : α}
    (hne_ab : a ≠ b) (hne_cd : c ≠ d) (hne_ac : a ≠ c) (hne_bd : b ≠ d)
    (hne_ad : a ≠ d) (hne_bc : b ≠ c)
    (_hd : ¬ σ.SameCycle a d) (hc : ¬ σ.SameCycle b c)
    (hab : σ.SameCycle a b ↔ σ.SameCycle d c)
    (hac : σ.SameCycle a c ↔ σ.SameCycle d b) :
    (σ.SameCycle a b → orbitCount (σ * Equiv.swap a b * Equiv.swap c d) = orbitCount σ + 2) ∧
    (σ.SameCycle a c → orbitCount (σ * Equiv.swap a b * Equiv.swap c d) = orbitCount σ) ∧
    (¬ σ.SameCycle a b ∧ ¬ σ.SameCycle a c →
      orbitCount (σ * Equiv.swap a b * Equiv.swap c d) + 2 = orbitCount σ) := by
  let τ := Equiv.swap a b
  have hτc : τ c = c := Equiv.swap_apply_of_ne_of_ne hne_ac.symm hne_bc.symm
  have hτd : τ d = d := Equiv.swap_apply_of_ne_of_ne hne_ad.symm hne_bd.symm
  have hconj : σ * τ = τ * (τ * σ) * τ⁻¹ := by
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.swap_inv, τ, Equiv.swap_apply_self, mul_assoc]
  have hcomm_cd : (σ * τ).SameCycle c d ↔ (τ * σ).SameCycle c d := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hconj, conj_zpow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_inv] at hk
      change τ (((τ * σ) ^ k) (τ c)) = d at hk
      rw [hτc] at hk
      exact τ.injective (hk.trans hτd.symm)
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hconj, conj_zpow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_inv]
      change τ (((τ * σ) ^ k) (τ c)) = d
      rw [hτc, hk, hτd]
  refine ⟨?_, ?_, ?_⟩
  · intro h_ab
    have h_dc : σ.SameCycle d c := hab.1 h_ab
    have h_cd : σ.SameCycle c d := h_dc.symm
    have h1 : orbitCount (σ * τ) = orbitCount σ + 1 :=
      orbitCount_mul_swap_of_sameCycle hne_ab h_ab
    have hc_not_a : ¬ σ.SameCycle c a := fun h ↦ hc (h_ab.symm.trans h.symm)
    have hc_not_b : ¬ σ.SameCycle c b := fun h ↦ hc h.symm
    have h_cd_prod : (σ * τ).SameCycle c d := by
      have hτσ_ab : (τ * σ).SameCycle c d := by
        have hpow : ∀ n : ℕ, ((τ * σ) ^ n) c = (σ ^ n) c := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [pow_succ', Equiv.Perm.mul_apply, ihn, Equiv.Perm.mul_apply]
            have hne1 : σ ((σ ^ n) c) ≠ a := by
              intro h; exact hc_not_a ⟨((n + 1 : ℕ) : ℤ), by
                rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply]; exact h⟩
            have hne2 : σ ((σ ^ n) c) ≠ b := by
              intro h; exact hc_not_b ⟨((n + 1 : ℕ) : ℤ), by
                rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply]; exact h⟩
            dsimp only [τ]
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, ← Equiv.Perm.mul_apply, ← pow_succ']
        obtain ⟨n, hn⟩ := sameCycle_exists_nat h_cd
        exact ⟨(n : ℤ), by rw [zpow_natCast]; exact (hpow n).trans hn⟩
      exact hcomm_cd.2 hτσ_ab
    have h2 : orbitCount (σ * τ * Equiv.swap c d) = orbitCount (σ * τ) + 1 :=
      orbitCount_mul_swap_of_sameCycle hne_cd h_cd_prod
    dsimp only [τ] at h1 h2
    omega
  · intro h_ac
    have h_not_ab : ¬ σ.SameCycle a b := fun h ↦ hc (h.symm.trans h_ac)
    have h_db : σ.SameCycle d b := hac.1 h_ac
    have h1 : orbitCount (σ * τ) + 1 = orbitCount σ :=
      orbitCount_mul_swap_add_one_of_not_sameCycle h_not_ab
    have hb_per : b ∈ Function.periodicPts σ := by
      refine ⟨orderOf σ, (isOfFinOrder_of_finite σ).orderOf_pos, ?_⟩
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow,
        pow_orderOf_eq_one, Equiv.Perm.coe_one, id]
    have hτσ_ab : (τ * σ).SameCycle a b :=
      sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle hb_per h_not_ab
    have hτσ_ca : (τ * σ).SameCycle c a :=
      Equiv.Perm.SameCycle.swap_mul_of_sameCycle hτσ_ab h_ac.symm
    have hτσ_bd : (τ * σ).SameCycle b d :=
      Equiv.Perm.SameCycle.swap_mul_of_sameCycle hτσ_ab h_db.symm
    have h_cd_prod : (σ * τ).SameCycle c d := hcomm_cd.2 ((hτσ_ca.trans hτσ_ab).trans hτσ_bd)
    have h2 : orbitCount (σ * τ * Equiv.swap c d) = orbitCount (σ * τ) + 1 :=
      orbitCount_mul_swap_of_sameCycle hne_cd h_cd_prod
    dsimp only [τ] at h1 h2
    omega
  · rintro ⟨h_not_ab, h_not_ac⟩
    have h_not_dc : ¬ σ.SameCycle d c := fun h ↦ h_not_ab (hab.2 h)
    have h1 : orbitCount (σ * τ) + 1 = orbitCount σ :=
      orbitCount_mul_swap_add_one_of_not_sameCycle h_not_ab
    have h_not_cd_prod : ¬ (σ * τ).SameCycle c d := by
      intro hcd
      have hcd' := hcomm_cd.1 hcd
      rcases Equiv.Perm.SameCycle.sameCycle_or_of_swap_mul hcd' with h | ⟨h1', _⟩
      · exact h_not_dc h.symm
      · rcases h1' with hca | hcb
        · exact h_not_ac hca.symm
        · exact hc hcb.symm
    have h2 : orbitCount (σ * τ * Equiv.swap c d) + 1 = orbitCount (σ * τ) :=
      orbitCount_mul_swap_add_one_of_not_sameCycle h_not_cd_prod
    dsimp only [τ] at h1 h2
    omega

private lemma edgeFlip_mk_left {V : Type*} {G : SimpleGraph V} {x y : V}
    (he : s(x, y) ∈ G.edgeSet) : edgeFlip s(x, y) x = y := by
  have hmem : edgeFlip s(x, y) x ∈ s(x, y) :=
    (edgeFlip_mem_iff s(x, y) x).2 (Sym2.mem_mk_left x y)
  have hne : edgeFlip s(x, y) x ≠ x := edgeFlip_ne_of_mem he (Sym2.mem_mk_left x y)
  exact (Sym2.mem_iff.1 hmem).resolve_left hne

private lemma edgeFlip_mk_right {V : Type*} {G : SimpleGraph V} {x y : V}
    (he : s(x, y) ∈ G.edgeSet) : edgeFlip s(x, y) y = x := by
  rw [Sym2.eq_swap]; exact edgeFlip_mk_left (Sym2.eq_swap ▸ he)

private lemma seamMap_false_eq_of_mark_eq {V : Type*} {G : SimpleGraph V}
    (S : Finset UnitAddCircle) [NeZero S.card]
    {m₁ m₂ : UnitAddCircle → Option (GraphEdge G × LoopMark)}
    (v : V) (j : Fin S.card) (h : m₁ (timeAt S j) = m₂ (timeAt S j)) :
    seamMap G S m₁ (v, j, false) = seamMap G S m₂ (v, j, false) := by
  classical
  cases hm₂ : m₂ (timeAt S j) with
  | none =>
    rw [seamMap_false_none G S m₁ v j (h.trans hm₂), seamMap_false_none G S m₂ v j hm₂]
  | some em =>
    rcases em with ⟨e, mk⟩
    cases mk
    · rw [seamMap_false_cross G S m₁ v j e (h.trans hm₂), seamMap_false_cross G S m₂ v j e hm₂]
    · by_cases hv : v ∈ e.1
      · rw [seamMap_false_bar_mem G S m₁ v j e (h.trans hm₂) hv,
          seamMap_false_bar_mem G S m₂ v j e hm₂ hv]
      · rw [seamMap_false_bar_not_mem G S m₁ v j e (h.trans hm₂) hv,
          seamMap_false_bar_not_mem G S m₂ v j e hm₂ hv]

private lemma seamMap_true_eq_of_mark_eq {V : Type*} {G : SimpleGraph V}
    (S : Finset UnitAddCircle) [NeZero S.card]
    {m₁ m₂ : UnitAddCircle → Option (GraphEdge G × LoopMark)}
    (v : V) (j : Fin S.card) (h : m₁ (timeAt S (j + 1)) = m₂ (timeAt S (j + 1))) :
    seamMap G S m₁ (v, j, true) = seamMap G S m₂ (v, j, true) := by
  classical
  cases hm₂ : m₂ (timeAt S (j + 1)) with
  | none =>
    rw [seamMap_true_none G S m₁ v j (h.trans hm₂), seamMap_true_none G S m₂ v j hm₂]
  | some em =>
    rcases em with ⟨e, mk⟩
    cases mk
    · rw [seamMap_true_cross G S m₁ v j e (h.trans hm₂), seamMap_true_cross G S m₂ v j e hm₂]
    · by_cases hv : v ∈ e.1
      · rw [seamMap_true_bar_mem G S m₁ v j e (h.trans hm₂) hv,
          seamMap_true_bar_mem G S m₂ v j e hm₂ hv]
      · rw [seamMap_true_bar_not_mem G S m₁ v j e (h.trans hm₂) hv,
          seamMap_true_bar_not_mem G S m₂ v j e hm₂ hv]

private lemma markMatching_insertMark_cross {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times)
    {x y : V} (he : e.1 = s(x, y))
    {k : Fin (cutTimes (ω.insertMark G e s .cross)).card}
    (hk : timeAt (cutTimes (ω.insertMark G e s .cross)) k = s) :
    let S' := cutTimes (ω.insertMark G e s .cross)
    markMatching G (ω.insertMark G e s .cross) S' =
      (markMatching G ω S').reconnect (x, k - 1, true) (y, k, false) := by
  classical
  let S' := cutTimes (ω.insertMark G e s .cross)
  let D := markMatching G ω S'
  have hωs : ω.mark s = none := by
    by_contra h; exact hs ((ω.mem_times_iff s).2 (Option.isSome_iff_ne_none.mpr h))
  have hxy : x ≠ y := G.ne_of_adj ((G.mem_edgeSet).1 (he ▸ e.2))
  have hk_add : (k - 1) + 1 = k := sub_add_cancel k 1
  have hDx : D.val (x, k - 1, true) = (x, k, false) := by
    rw [markMatching_val_apply,
      seamMap_true_none G S' ω.mark x (k - 1) (by rw [hk_add, hk, hωs]), hk_add]
  have hDy : D.val (y, k, false) = (y, k - 1, true) := by
    rw [markMatching_val_apply, seamMap_false_none G S' ω.mark y k (by rw [hk, hωs])]
  have hba : (y, k, false) ≠ (x, k - 1, true) := fun h ↦ hxy (congrArg Prod.fst h).symm
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro p
  rcases p with ⟨v, j, b⟩
  rw [markMatching_val_apply]
  cases b
  · by_cases hj : j = k
    · rcases hj with rfl
      have hm : (ω.insertMark G e s .cross).mark (timeAt S' j) = some (e, .cross) := by
        rw [hk, TimedConfig.mark_insertMark_self]
      rw [seamMap_false_cross G S' _ v j e hm]
      by_cases hvx : v = x
      · rcases hvx with rfl
        have hflip : edgeFlip e.1 v = y := he ▸ edgeFlip_mk_left (he ▸ e.2)
        rw [hflip, ← hDx, D.reconnect_val_val_self hba, hDy]
      · by_cases hvy : v = y
        · rcases hvy with rfl
          have hflip : edgeFlip e.1 v = x := he ▸ edgeFlip_mk_right (he ▸ e.2)
          rw [hflip, D.reconnect_val_right hba]
        · have hvnot : v ∉ e.1 := by rw [he]; simp [hvx, hvy]
          rw [edgeFlip_of_not_mem hvnot]
          have h1 : (v, j, false) ≠ (x, j - 1, true) := by simp
          have h2 : (v, j, false) ≠ (y, j, false) := fun h ↦ hvy (congrArg Prod.fst h)
          have h3 : (v, j, false) ≠ D.val (x, j - 1, true) := by
            rw [hDx]; exact fun h ↦ hvx (congrArg Prod.fst h)
          have h4 : (v, j, false) ≠ D.val (y, j, false) := by rw [hDy]; simp
          rw [D.reconnect_val_of_ne h1 h2 h3 h4, markMatching_val_apply,
            seamMap_false_none G S' ω.mark v j (by rw [hk, hωs])]
    · have hne : timeAt S' j ≠ s := fun h ↦ hj (timeAt_injective S' (h.trans hk.symm))
      have hm : (ω.insertMark G e s .cross).mark (timeAt S' j) = ω.mark (timeAt S' j) :=
        TimedConfig.mark_insertMark_of_ne G ω e .cross hne
      have h1 : (v, j, false) ≠ (x, k - 1, true) := by simp
      have h2 : (v, j, false) ≠ (y, k, false) := fun h ↦ hj (congrArg (fun p ↦ p.2.1) h)
      have h3 : (v, j, false) ≠ D.val (x, k - 1, true) := by
        rw [hDx]; exact fun h ↦ hj (congrArg (fun p ↦ p.2.1) h)
      have h4 : (v, j, false) ≠ D.val (y, k, false) := by rw [hDy]; simp
      rw [D.reconnect_val_of_ne h1 h2 h3 h4, markMatching_val_apply]
      exact seamMap_false_eq_of_mark_eq S' v j hm
  · by_cases hj : j + 1 = k
    · have hj' : j = k - 1 := eq_sub_of_add_eq hj
      rcases hj' with rfl
      have hm : (ω.insertMark G e s .cross).mark (timeAt S' (k - 1 + 1)) =
          some (e, .cross) := by
        rw [hk_add, hk, TimedConfig.mark_insertMark_self]
      rw [seamMap_true_cross G S' _ v (k - 1) e hm, hk_add]
      by_cases hvx : v = x
      · rcases hvx with rfl
        have hflip : edgeFlip e.1 v = y := he ▸ edgeFlip_mk_left (he ▸ e.2)
        rw [hflip, D.reconnect_val_self hba]
      · by_cases hvy : v = y
        · rcases hvy with rfl
          have hflip : edgeFlip e.1 v = x := he ▸ edgeFlip_mk_right (he ▸ e.2)
          rw [hflip, ← hDy, D.reconnect_val_val_right hba, hDx]
        · have hvnot : v ∉ e.1 := by rw [he]; simp [hvx, hvy]
          rw [edgeFlip_of_not_mem hvnot]
          have h1 : (v, k - 1, true) ≠ (x, k - 1, true) := fun h ↦ hvx (congrArg Prod.fst h)
          have h2 : (v, k - 1, true) ≠ (y, k, false) := by simp
          have h3 : (v, k - 1, true) ≠ D.val (x, k - 1, true) := by rw [hDx]; simp
          have h4 : (v, k - 1, true) ≠ D.val (y, k, false) := by
            rw [hDy]; exact fun h ↦ hvy (congrArg Prod.fst h)
          rw [D.reconnect_val_of_ne h1 h2 h3 h4, markMatching_val_apply,
            seamMap_true_none G S' ω.mark v (k - 1) (by rw [hk_add, hk, hωs]), hk_add]
    · have hne : timeAt S' (j + 1) ≠ s := fun h ↦ hj (timeAt_injective S' (h.trans hk.symm))
      have hm : (ω.insertMark G e s .cross).mark (timeAt S' (j + 1)) = ω.mark (timeAt S' (j + 1)) :=
        TimedConfig.mark_insertMark_of_ne G ω e .cross hne
      have hjne : j ≠ k - 1 := fun h ↦ hj (by rw [h, hk_add])
      have h1 : (v, j, true) ≠ (x, k - 1, true) := fun h ↦ hjne (congrArg (fun p ↦ p.2.1) h)
      have h2 : (v, j, true) ≠ (y, k, false) := by simp
      have h3 : (v, j, true) ≠ D.val (x, k - 1, true) := by rw [hDx]; simp
      have h4 : (v, j, true) ≠ D.val (y, k, false) := by
        rw [hDy]; exact fun h ↦ hjne (congrArg (fun p ↦ p.2.1) h)
      rw [D.reconnect_val_of_ne h1 h2 h3 h4, markMatching_val_apply]
      exact seamMap_true_eq_of_mark_eq S' v j hm

private lemma markMatching_insertMark_bar {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times)
    {x y : V} (he : e.1 = s(x, y))
    {k : Fin (cutTimes (ω.insertMark G e s .bar)).card}
    (hk : timeAt (cutTimes (ω.insertMark G e s .bar)) k = s) :
    let S' := cutTimes (ω.insertMark G e s .bar)
    markMatching G (ω.insertMark G e s .bar) S' =
      (markMatching G ω S').reconnect (x, k - 1, true) (y, k - 1, true) := by
  classical
  let S' := cutTimes (ω.insertMark G e s .bar)
  let D := markMatching G ω S'
  have hωs : ω.mark s = none := by
    by_contra h; exact hs ((ω.mem_times_iff s).2 (Option.isSome_iff_ne_none.mpr h))
  have hxy : x ≠ y := G.ne_of_adj ((G.mem_edgeSet).1 (he ▸ e.2))
  have hk_add : (k - 1) + 1 = k := sub_add_cancel k 1
  have hDx : D.val (x, k - 1, true) = (x, k, false) := by
    rw [markMatching_val_apply,
      seamMap_true_none G S' ω.mark x (k - 1) (by rw [hk_add, hk, hωs]), hk_add]
  have hDy : D.val (y, k - 1, true) = (y, k, false) := by
    rw [markMatching_val_apply,
      seamMap_true_none G S' ω.mark y (k - 1) (by rw [hk_add, hk, hωs]), hk_add]
  have hba : (y, k - 1, true) ≠ (x, k - 1, true) := fun h ↦ hxy (congrArg Prod.fst h).symm
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro p
  rcases p with ⟨v, j, b⟩
  rw [markMatching_val_apply]
  cases b
  · by_cases hj : j = k
    · rcases hj with rfl
      have hm : (ω.insertMark G e s .bar).mark (timeAt S' j) = some (e, .bar) := by
        rw [hk, TimedConfig.mark_insertMark_self]
      by_cases hvx : v = x
      · rcases hvx with rfl
        have hvmem : v ∈ e.1 := he ▸ Sym2.mem_mk_left v y
        have hflip : edgeFlip e.1 v = y := he ▸ edgeFlip_mk_left (he ▸ e.2)
        rw [seamMap_false_bar_mem G S' _ v j e hm hvmem, hflip, ← hDx, ← hDy,
          D.reconnect_val_val_self hba]
      · by_cases hvy : v = y
        · rcases hvy with rfl
          have hvmem : v ∈ e.1 := he ▸ Sym2.mem_mk_right x v
          have hflip : edgeFlip e.1 v = x := he ▸ edgeFlip_mk_right (he ▸ e.2)
          rw [seamMap_false_bar_mem G S' _ v j e hm hvmem, hflip, ← hDy, ← hDx,
            D.reconnect_val_val_right hba]
        · have hvnot : v ∉ e.1 := by rw [he]; simp [hvx, hvy]
          rw [seamMap_false_bar_not_mem G S' _ v j e hm hvnot]
          have h1 : (v, j, false) ≠ (x, j - 1, true) := by simp
          have h2 : (v, j, false) ≠ (y, j - 1, true) := by simp
          have h3 : (v, j, false) ≠ D.val (x, j - 1, true) := by
            rw [hDx]; exact fun h ↦ hvx (congrArg Prod.fst h)
          have h4 : (v, j, false) ≠ D.val (y, j - 1, true) := by
            rw [hDy]; exact fun h ↦ hvy (congrArg Prod.fst h)
          rw [D.reconnect_val_of_ne h1 h2 h3 h4, markMatching_val_apply,
            seamMap_false_none G S' ω.mark v j (by rw [hk, hωs])]
    · have hne : timeAt S' j ≠ s := fun h ↦ hj (timeAt_injective S' (h.trans hk.symm))
      have hm : (ω.insertMark G e s .bar).mark (timeAt S' j) = ω.mark (timeAt S' j) :=
        TimedConfig.mark_insertMark_of_ne G ω e .bar hne
      have h1 : (v, j, false) ≠ (x, k - 1, true) := by simp
      have h2 : (v, j, false) ≠ (y, k - 1, true) := by simp
      have h3 : (v, j, false) ≠ D.val (x, k - 1, true) := by
        rw [hDx]; exact fun h ↦ hj (congrArg (fun p ↦ p.2.1) h)
      have h4 : (v, j, false) ≠ D.val (y, k - 1, true) := by
        rw [hDy]; exact fun h ↦ hj (congrArg (fun p ↦ p.2.1) h)
      rw [D.reconnect_val_of_ne h1 h2 h3 h4, markMatching_val_apply]
      exact seamMap_false_eq_of_mark_eq S' v j hm
  · by_cases hj : j + 1 = k
    · have hj' : j = k - 1 := eq_sub_of_add_eq hj
      rcases hj' with rfl
      have hm : (ω.insertMark G e s .bar).mark (timeAt S' (k - 1 + 1)) =
          some (e, .bar) := by
        rw [hk_add, hk, TimedConfig.mark_insertMark_self]
      by_cases hvx : v = x
      · rcases hvx with rfl
        have hvmem : v ∈ e.1 := he ▸ Sym2.mem_mk_left v y
        have hflip : edgeFlip e.1 v = y := he ▸ edgeFlip_mk_left (he ▸ e.2)
        rw [seamMap_true_bar_mem G S' _ v (k - 1) e hm hvmem, hflip, D.reconnect_val_self hba]
      · by_cases hvy : v = y
        · rcases hvy with rfl
          have hvmem : v ∈ e.1 := he ▸ Sym2.mem_mk_right x v
          have hflip : edgeFlip e.1 v = x := he ▸ edgeFlip_mk_right (he ▸ e.2)
          rw [seamMap_true_bar_mem G S' _ v (k - 1) e hm hvmem, hflip, D.reconnect_val_right hba]
        · have hvnot : v ∉ e.1 := by rw [he]; simp [hvx, hvy]
          rw [seamMap_true_bar_not_mem G S' _ v (k - 1) e hm hvnot, hk_add]
          have h1 : (v, k - 1, true) ≠ (x, k - 1, true) := fun h ↦ hvx (congrArg Prod.fst h)
          have h2 : (v, k - 1, true) ≠ (y, k - 1, true) := fun h ↦ hvy (congrArg Prod.fst h)
          have h3 : (v, k - 1, true) ≠ D.val (x, k - 1, true) := by rw [hDx]; simp
          have h4 : (v, k - 1, true) ≠ D.val (y, k - 1, true) := by rw [hDy]; simp
          rw [D.reconnect_val_of_ne h1 h2 h3 h4, markMatching_val_apply,
            seamMap_true_none G S' ω.mark v (k - 1) (by rw [hk_add, hk, hωs]), hk_add]
    · have hne : timeAt S' (j + 1) ≠ s := fun h ↦ hj (timeAt_injective S' (h.trans hk.symm))
      have hm : (ω.insertMark G e s .bar).mark (timeAt S' (j + 1)) = ω.mark (timeAt S' (j + 1)) :=
        TimedConfig.mark_insertMark_of_ne G ω e .bar hne
      have hjne : j ≠ k - 1 := fun h ↦ hj (by rw [h, hk_add])
      have h1 : (v, j, true) ≠ (x, k - 1, true) := fun h ↦ hjne (congrArg (fun p ↦ p.2.1) h)
      have h2 : (v, j, true) ≠ (y, k - 1, true) := fun h ↦ hjne (congrArg (fun p ↦ p.2.1) h)
      have h3 : (v, j, true) ≠ D.val (x, k - 1, true) := by rw [hDx]; simp
      have h4 : (v, j, true) ≠ D.val (y, k - 1, true) := by rw [hDy]; simp
      rw [D.reconnect_val_of_ne h1 h2 h3 h4, markMatching_val_apply]
      exact seamMap_true_eq_of_mark_eq S' v j hm

private lemma loopCount_insertMark_cases {V : Type*} [Finite V] {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times)
    (m : LoopMark) :
    (indPlus ω e s = 1 →
      loopCount (ω.insertMark G e s m) =
        match m with | .cross => loopCount ω + 1 | .bar => loopCount ω) ∧
    (indMinus ω e s = 1 →
      loopCount (ω.insertMark G e s m) =
        match m with | .cross => loopCount ω | .bar => loopCount ω + 1) ∧
    (indNeq ω e s = 1 →
      loopCount (ω.insertMark G e s m) + 1 = loopCount ω) := by
  classical
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with | _ x y =>
    let e' : GraphEdge G := ⟨s(x, y), he⟩
    have hxy : x ≠ y := G.ne_of_adj ((G.mem_edgeSet).1 he)
    let S' := cutTimes (ω.insertMark G e' s m)
    have hsub : cutTimes ω ⊆ S' := by
      intro t ht
      rcases (mem_cutTimes_iff ω t).1 ht with rfl | ht'
      · exact zero_mem_cutTimes _
      · exact times_subset_cutTimes _ (by simp [TimedConfig.times_insertMark, ht'])
    have hω_oc : orbitCount (loopPermOn ω S') / 2 = loopCount ω :=
      loopCount_eq_orbitCount_div_two_of_subset ω S' hsub
    have heven_ω : Even (orbitCount (loopPermOn ω S')) := by
      rw [loopPermOn_def]
      exact (isPerfectMatching_vertMatch S'.card).even_orbitCount_mul (markMatching G ω S').2
    have hs_mem : s ∈ S' := times_subset_cutTimes _ (by simp [TimedConfig.times_insertMark])
    obtain ⟨k, hk⟩ := exists_timeAt_eq hs_mem
    have hωs : ω.mark s = none := by
      by_contra h; exact hs ((ω.mem_times_iff s).2 (Option.isSome_iff_ne_none.mpr h))
    let D := markMatching G ω S'
    let σ := loopPermOn ω S'
    let v := vertMatch (V := V) S'.card
    have hk_add : (k - 1) + 1 = k := sub_add_cancel k 1
    have hDx : D.val (x, k - 1, true) = (x, k, false) := by
      rw [markMatching_val_apply,
        seamMap_true_none G S' ω.mark x (k - 1) (by rw [hk_add, hk, hωs]), hk_add]
    have hDy : D.val (y, k - 1, true) = (y, k, false) := by
      rw [markMatching_val_apply,
        seamMap_true_none G S' ω.mark y (k - 1) (by rw [hk_add, hk, hωs]), hk_add]
    have hDy' : D.val (y, k, false) = (y, k - 1, true) := D.apply_eq_of_apply_eq hDy
    have h_xt_xf : ¬ σ.SameCycle (x, k - 1, true) (x, k, false) := by
      dsimp only [σ]
      rw [loopPermOn_def, ← hDx]
      exact (isPerfectMatching_vertMatch _).not_sameCycle_self_apply D.2 (x, k - 1, true)
    have h_yt_yf : ¬ σ.SameCycle (y, k - 1, true) (y, k, false) := by
      dsimp only [σ]
      rw [loopPermOn_def, ← hDy]
      exact (isPerfectMatching_vertMatch _).not_sameCycle_self_apply D.2 (y, k - 1, true)
    have h_yf_yt : ¬ σ.SameCycle (y, k, false) (y, k - 1, true) := fun h ↦ h_yt_yf h.symm
    have hvinv : v⁻¹ = v := by
      apply Equiv.Perm.ext; intro r
      exact v.symm_apply_eq.mpr ((isPerfectMatching_vertMatch S'.card).involutive r).symm
    have hDinv : D.val⁻¹ = D.val := by
      apply Equiv.Perm.ext; intro r
      exact D.val.symm_apply_eq.mpr (D.2.involutive r).symm
    have hv_conj : v * σ * v⁻¹ = σ⁻¹ := by
      apply Equiv.Perm.ext; intro r
      dsimp only [σ, v]
      rw [loopPermOn_def]
      have hσinv : (vertMatch S'.card * D.val)⁻¹ = D.val * vertMatch S'.card := by
        rw [mul_inv_rev, hvinv, hDinv]
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσinv, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, hvinv,
        (isPerfectMatching_vertMatch S'.card).involutive (D.val (vertMatch S'.card r))]
    have hconj : ∀ p q : HalfStrand V S'.card, σ.SameCycle p q ↔ σ.SameCycle (v p) (v q) := by
      intro p q
      rw [← Equiv.Perm.sameCycle_inv (f := σ), ← hv_conj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        rw [conj_zpow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hvinv] at hn
        have h := congrArg v hn
        dsimp only [v] at h
        rw [(isPerfectMatching_vertMatch S'.card).involutive] at h
        exact h
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        rw [conj_zpow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hvinv, hn]
        dsimp only [v]
        exact (isPerfectMatching_vertMatch S'.card).involutive q
    have hDx' : D.val (x, k, false) = (x, k - 1, true) := D.apply_eq_of_apply_eq hDx
    have h_x_step : σ (x, k, false) = v (x, k - 1, true) := by
      dsimp only [σ]; rw [loopPermOn_def, Equiv.Perm.mul_apply, hDx']
    have h_y_step : σ (y, k, false) = v (y, k - 1, true) := by
      dsimp only [σ]; rw [loopPermOn_def, Equiv.Perm.mul_apply, hDy']
    have h_y_rev : σ (y, k - 1, true) = v (y, k, false) := by
      dsimp only [σ]; rw [loopPermOn_def, Equiv.Perm.mul_apply, hDy]
    have hsc_x_step : σ.SameCycle (x, k, false) (v (x, k - 1, true)) :=
      ⟨(1 : ℤ), by rw [zpow_one]; exact h_x_step⟩
    have hsc_y_step : σ.SameCycle (y, k, false) (v (y, k - 1, true)) :=
      ⟨(1 : ℤ), by rw [zpow_one]; exact h_y_step⟩
    have hsc_y_rev : σ.SameCycle (y, k - 1, true) (v (y, k, false)) :=
      ⟨(1 : ℤ), by rw [zpow_one]; exact h_y_rev⟩
    have hab_iff : σ.SameCycle (x, k - 1, true) (y, k - 1, true) ↔
        σ.SameCycle (x, k, false) (y, k, false) := by
      rw [hconj (x, k - 1, true) (y, k - 1, true)]
      exact ⟨fun h ↦ hsc_x_step.trans (h.trans hsc_y_step.symm),
        fun h ↦ hsc_x_step.symm.trans (h.trans hsc_y_step)⟩
    have hac_iff : σ.SameCycle (x, k - 1, true) (y, k, false) ↔
        σ.SameCycle (x, k, false) (y, k - 1, true) := by
      rw [hconj (x, k - 1, true) (y, k, false)]
      exact ⟨fun h ↦ hsc_x_step.trans (h.trans hsc_y_rev.symm),
        fun h ↦ hsc_x_step.symm.trans (h.trans hsc_y_rev)⟩
    have hsc_bridge := sameCycle_cutTimes_iff_refined ω e' hs m rfl hk
    have hp_iff : indPlus ω e' s = 1 ↔ σ.SameCycle (x, k - 1, true) (y, k - 1, true) := by
      rw [hsc_bridge.1, indPlus_apply_mk ω he hs]
      split_ifs with h <;> simp [h]
    have hm_iff : indMinus ω e' s = 1 ↔ σ.SameCycle (x, k - 1, true) (y, k, false) := by
      rw [hsc_bridge.2, indMinus_apply_mk ω he hs]
      split_ifs with h <;> simp [h]
    have hn_iff : indNeq ω e' s = 1 ↔
        ¬ σ.SameCycle (x, k - 1, true) (y, k - 1, true) ∧
        ¬ σ.SameCycle (x, k - 1, true) (y, k, false) := by
      rw [indNeq_of_not_mem ω e' hs, indPlus_apply_mk ω he hs, indMinus_apply_mk ω he hs,
        ← hsc_bridge.1, ← hsc_bridge.2]
      dsimp only [σ]
      by_cases h1 : (loopPermOn ω S').SameCycle (x, k - 1, true) (y, k - 1, true) <;>
        by_cases h2 : (loopPermOn ω S').SameCycle (x, k - 1, true) (y, k, false) <;>
        simp [S', h1, h2]; norm_num
    have hσ_eq : orbitCount σ = 2 * loopCount ω := by
      dsimp only [σ, S', e'] at hω_oc heven_ω ⊢
      rcases heven_ω with ⟨r, hr⟩
      omega
    cases m
    · have hperm : loopPermOn (ω.insertMark G e' s .cross) S' =
          σ * Equiv.swap (x, k - 1, true) (y, k - 1, true) *
            Equiv.swap (y, k, false) (x, k, false) := by
        rw [loopPermOn_def, markMatching_insertMark_cross ω e' hs rfl hk,
          TauCeti.PerfectMatching.reconnect_val_eq_mul_swap_mul_swap, hDy', hDx,
          ← mul_assoc, ← mul_assoc]
        dsimp only [σ, D]
        rw [loopPermOn_def]
      have hoc := orbitCount_mul_swap_mul_swap (σ := σ)
        (a := (x, k - 1, true)) (b := (y, k - 1, true))
        (c := (y, k, false)) (d := (x, k, false))
        (fun h ↦ hxy (congrArg Prod.fst h)) (fun h ↦ hxy (congrArg Prod.fst h).symm)
        (fun h ↦ hxy (congrArg Prod.fst h)) (fun h ↦ hxy (congrArg Prod.fst h).symm)
        (by simp) (by simp)
        h_xt_xf h_yt_yf
        (by simpa [Equiv.Perm.sameCycle_comm] using hab_iff)
        (by simpa [Equiv.Perm.sameCycle_comm] using hac_iff)
      refine ⟨fun hp ↦ ?_, fun hm ↦ ?_, fun hn ↦ ?_⟩
      · have h_oc := hoc.1 (hp_iff.1 hp)
        dsimp only [S', e'] at hperm
        rw [loopCount_def, hperm, h_oc, hσ_eq]
        dsimp only; omega
      · have h_oc := hoc.2.1 (hm_iff.1 hm)
        dsimp only [S', e'] at hperm
        rw [loopCount_def, hperm, h_oc, hσ_eq]
        dsimp only; omega
      · have h_oc := hoc.2.2 (hn_iff.1 hn)
        dsimp only [S', e'] at hperm
        rw [loopCount_def, hperm]
        omega
    · have hperm : loopPermOn (ω.insertMark G e' s .bar) S' =
          σ * Equiv.swap (x, k - 1, true) (y, k, false) *
            Equiv.swap (y, k - 1, true) (x, k, false) := by
        rw [loopPermOn_def, markMatching_insertMark_bar ω e' hs rfl hk,
          TauCeti.PerfectMatching.reconnect_val_eq_mul_swap_mul_swap, hDy, hDx,
          ← mul_assoc, ← mul_assoc]
        dsimp only [σ, D]
        rw [loopPermOn_def]
      have hoc := orbitCount_mul_swap_mul_swap (σ := σ)
        (a := (x, k - 1, true)) (b := (y, k, false))
        (c := (y, k - 1, true)) (d := (x, k, false))
        (fun h ↦ hxy (congrArg Prod.fst h)) (fun h ↦ hxy (congrArg Prod.fst h).symm)
        (fun h ↦ hxy (congrArg Prod.fst h)) (fun h ↦ hxy (congrArg Prod.fst h).symm)
        (by simp) (by simp)
        h_xt_xf h_yf_yt
        (by simpa [Equiv.Perm.sameCycle_comm] using hac_iff)
        (by simpa [Equiv.Perm.sameCycle_comm] using hab_iff)
      refine ⟨fun hp ↦ ?_, fun hm ↦ ?_, fun hn ↦ ?_⟩
      · have h_oc := hoc.2.1 (hp_iff.1 hp)
        dsimp only [S', e'] at hperm
        rw [loopCount_def, hperm, h_oc, hσ_eq]
        dsimp only; omega
      · have h_oc := hoc.1 (hm_iff.1 hm)
        dsimp only [S', e'] at hperm
        rw [loopCount_def, hperm, h_oc, hσ_eq]
        dsimp only; omega
      · have h_oc := hoc.2.2 ⟨(hn_iff.1 hn).2, (hn_iff.1 hn).1⟩
        dsimp only [S', e'] at hperm
        rw [loopCount_def, hperm]
        omega

/-- Inserting a cross at a regular time with `I_≠ = 1` merges two loops into one. -/
theorem loopCount_insertMark_cross_of_indNeq {V : Type*} [Finite V] {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times)
    (hind : indNeq ω e s = 1) :
    loopCount (ω.insertMark G e s .cross) + 1 = loopCount ω :=
  (loopCount_insertMark_cases ω e hs .cross).2.2 hind

/-- Inserting a bar at a regular time with `I_≠ = 1` merges two loops into one. -/
theorem loopCount_insertMark_bar_of_indNeq {V : Type*} [Finite V] {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times)
    (hind : indNeq ω e s = 1) :
    loopCount (ω.insertMark G e s .bar) + 1 = loopCount ω :=
  (loopCount_insertMark_cases ω e hs .bar).2.2 hind

/-- Inserting a cross at a regular time with `I_+ = 1` splits one loop into two. -/
theorem loopCount_insertMark_cross_of_indPlus {V : Type*} [Finite V] {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times)
    (hind : indPlus ω e s = 1) :
    loopCount (ω.insertMark G e s .cross) = loopCount ω + 1 :=
  (loopCount_insertMark_cases ω e hs .cross).1 hind

/-- Inserting a bar at a regular time with `I_+ = 1` rewires the loop without changing count. -/
theorem loopCount_insertMark_bar_of_indPlus {V : Type*} [Finite V] {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times)
    (hind : indPlus ω e s = 1) :
    loopCount (ω.insertMark G e s .bar) = loopCount ω :=
  (loopCount_insertMark_cases ω e hs .bar).1 hind

/-- Inserting a bar at a regular time with `I_- = 1` splits one loop into two. -/
theorem loopCount_insertMark_bar_of_indMinus {V : Type*} [Finite V] {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times)
    (hind : indMinus ω e s = 1) :
    loopCount (ω.insertMark G e s .bar) = loopCount ω + 1 :=
  (loopCount_insertMark_cases ω e hs .bar).2.1 hind

/-- Inserting a cross at a regular time with `I_- = 1` rewires the loop without changing count. -/
theorem loopCount_insertMark_cross_of_indMinus {V : Type*} [Finite V] {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times)
    (hind : indMinus ω e s = 1) :
    loopCount (ω.insertMark G e s .cross) = loopCount ω :=
  (loopCount_insertMark_cases ω e hs .cross).2.1 hind

/-- At any regular time `s ∉ ω.times`, one of `I_+`, `I_-`, `I_≠` takes value `1`. -/
lemma indicator_trichotomy {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times) :
    indPlus ω e s = 1 ∨ indMinus ω e s = 1 ∨ indNeq ω e s = 1 := by
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with | _ x y =>
    classical
    rw [indNeq_of_not_mem ω ⟨s(x, y), he⟩ hs, indPlus_apply_mk ω he hs, indMinus_apply_mk ω he hs]
    by_cases h1 : (loopPermOn ω (cutTimes ω)).SameCycle
        (x, intervalOf (cutTimes ω) s, true) (y, intervalOf (cutTimes ω) s, true)
    · exact Or.inl (by simp [h1])
    · by_cases h2 : (loopPermOn ω (cutTimes ω)).SameCycle
          (x, intervalOf (cutTimes ω) s, true) (y, intervalOf (cutTimes ω) s, false)
      · exact Or.inr (Or.inl (by simp [h2]))
      · exact Or.inr (Or.inr (by simp [h1, h2]))

/-- Real change in loop count upon inserting a cross at a regular time: `I_+ - I_≠`. -/
theorem loopCount_insertMark_cross_sub {V : Type*} [Finite V] {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times) :
    (loopCount (ω.insertMark G e s .cross) : ℝ) - (loopCount ω : ℝ) =
      indPlus ω e s - indNeq ω e s := by
  have hmul := indPlus_mul_indMinus_eq_zero ω e s
  have hsum := indPlus_add_indMinus_add_indNeq ω e hs
  rcases indicator_trichotomy ω e hs with h | h | h
  · have hm : indMinus ω e s = 0 := by nlinarith
    have hn : indNeq ω e s = 0 := by linarith
    have hc := loopCount_insertMark_cross_of_indPlus ω e hs h
    rw [hc, h, hn]; push_cast; ring
  · have hp : indPlus ω e s = 0 := by nlinarith
    have hn : indNeq ω e s = 0 := by linarith
    have hc := loopCount_insertMark_cross_of_indMinus ω e hs h
    rw [hc, hp, hn]; ring
  · have hp : indPlus ω e s = 0 := by
      have hp0 := indPlus_nonneg ω e s
      have hm0 := indMinus_nonneg ω e s
      linarith
    have hc := loopCount_insertMark_cross_of_indNeq ω e hs h
    have hsub : (loopCount (ω.insertMark G e s .cross) : ℝ) + 1 = loopCount ω := by
      exact_mod_cast hc
    rw [hp, h]; linarith

/-- Real change in loop count upon inserting a bar at a regular time: `I_- - I_≠`. -/
theorem loopCount_insertMark_bar_sub {V : Type*} [Finite V] {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times) :
    (loopCount (ω.insertMark G e s .bar) : ℝ) - (loopCount ω : ℝ) =
      indMinus ω e s - indNeq ω e s := by
  have hmul := indPlus_mul_indMinus_eq_zero ω e s
  have hsum := indPlus_add_indMinus_add_indNeq ω e hs
  rcases indicator_trichotomy ω e hs with h | h | h
  · have hm : indMinus ω e s = 0 := by nlinarith
    have hn : indNeq ω e s = 0 := by linarith
    have hc := loopCount_insertMark_bar_of_indPlus ω e hs h
    rw [hc, hm, hn]; ring
  · have hp : indPlus ω e s = 0 := by nlinarith
    have hn : indNeq ω e s = 0 := by linarith
    have hc := loopCount_insertMark_bar_of_indMinus ω e hs h
    rw [hc, h, hn]; push_cast; ring
  · have hm : indMinus ω e s = 0 := by
      have hp0 := indPlus_nonneg ω e s
      have hm0 := indMinus_nonneg ω e s
      linarith
    have hc := loopCount_insertMark_bar_of_indNeq ω e hs h
    have hsub : (loopCount (ω.insertMark G e s .bar) : ℝ) + 1 = loopCount ω := by
      exact_mod_cast hc
    rw [hm, h]; linarith

/-! ### Slice identities and sparsity bound (`lem:pointwise-slice`, `cor:integrated-slice`,
`lem:slice`) -/

private lemma finset_integrable_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hf1 : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hf2 : Integrable (fun x ↦ ∑ j ∈ s, f j x) μ :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; simp [Finset.sum_insert hi]
    rw [hsum]
    exact hf1.add hf2

private lemma finset_integral_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hf1 : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hf2 : Integrable (fun x ↦ ∑ j ∈ s, f j x) μ :=
      finset_integrable_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; simp [Finset.sum_insert hi]
    rw [hsum, integral_add hf1 hf2, Finset.sum_insert hi, ih fun j hj ↦
      hf j (Finset.mem_insert_of_mem hj)]

private lemma measure_finset_unitAddCircle_zero (T : Finset UnitAddCircle) :
    volume (T : Set UnitAddCircle) = 0 := by
  have hsing : ∀ t : UnitAddCircle, volume ({t} : Set UnitAddCircle) = 0 := by
    intro t
    have hsub : ({t} : Set UnitAddCircle) ⊆ Metric.closedBall t 0 := by simp
    have hball : volume (Metric.closedBall t (0 : ℝ)) = 0 := by
      rw [AddCircle.volume_closedBall]
      simp
    exact measure_mono_null hsub hball
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T _ ih =>
    rw [Finset.coe_insert, Set.insert_eq]
    exact measure_union_null (hsing t) ih

/-- Pointwise slice identity: summing `I_same` over edges equals the sum of induced edge counts
of loop slices `S_γ(s)` at any regular time `s ∉ ω.times`. -/
theorem sum_indSame_eq_sum_inducedEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (ω : TimedConfig G) {s : UnitAddCircle}
    (hs : s ∉ ω.times) :
    ∑ e : GraphEdge G, indSame ω e s =
      ∑ γ : Loop ω, (inducedEdgeCount G (loopSlice ω γ s) : ℝ) := by
  classical
  have hterm : ∀ e : GraphEdge G, indSame ω e s =
      ∑ γ : Loop ω, if ∀ v ∈ e.1, v ∈ loopSlice ω γ s then (1 : ℝ) else 0 := by
    intro e
    rcases e with ⟨e_val, he⟩
    induction e_val using Sym2.ind with | _ x y =>
      rw [indSame_apply_mk ω he hs]
      let γx := loopOfStrand ω (x, intervalOf (cutTimes ω) s, false)
      let γy := loopOfStrand ω (y, intervalOf (cutTimes ω) s, false)
      have hcond : ∀ γ : Loop ω,
          (∀ v ∈ s(x, y), v ∈ loopSlice ω γ s) ↔ γ = γx ∧ γ = γy := by
        intro γ
        simp only [Sym2.mem_iff, mem_loopSlice_iff, γx, γy, eq_comm]
        exact ⟨fun h ↦ ⟨h x (Or.inl rfl), h y (Or.inr rfl)⟩,
          by rintro ⟨hx, hy⟩ v (rfl | rfl) <;> assumption⟩
      calc (if γx = γy then (1 : ℝ) else 0)
          = ∑ γ : Loop ω, if γ = γx ∧ γ = γy then (1 : ℝ) else 0 := by
            by_cases h : γx = γy
            · simp only [h, ↓reduceIte]; symm
              rw [Finset.sum_eq_single γy
                (fun g _ hg ↦ by rw [ite_eq_right_iff]; exact fun h' ↦ absurd h'.2 hg)
                (fun hny ↦ absurd (Finset.mem_univ γy) hny)]
              simp
            · simp only [h, ↓reduceIte]
              symm
              refine Finset.sum_eq_zero fun γ _ ↦ ?_
              split_ifs with h'
              · exact absurd (h'.1.symm.trans h'.2) h
              · rfl
        _ = ∑ γ : Loop ω, if ∀ v ∈ s(x, y), v ∈ loopSlice ω γ s then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [if_congr (hcond γ).symm rfl rfl]
  rw [Finset.sum_congr rfl fun e _ ↦ hterm e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  let eqv : GraphEdge G ≃ G.edgeFinset :=
    { toFun := fun e ↦ ⟨e.1, (G.mem_edgeFinset).2 e.2⟩
      invFun := fun e ↦ ⟨e.1, (G.mem_edgeFinset).1 e.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [inducedEdgeCount_eq_sum_ite, Nat.cast_sum, ← Finset.sum_coe_sort G.edgeFinset
    (fun e ↦ ((if ∀ v ∈ e, v ∈ loopSlice ω γ s then 1 else 0 : ℕ) : ℝ))]
  refine Fintype.sum_equiv eqv _ _ fun e ↦ ?_
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rfl

/-- Integrated slice identity (`cor:integrated-slice`): `J_+ + J_-` equals the integral of the
slice induced edge sum over `S^1`. -/
theorem JPlus_add_JMinus_eq_integral_slice {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (ω : TimedConfig G) :
    JPlus ω + JMinus ω =
      ∫ s : UnitAddCircle, ∑ γ : Loop ω, (inducedEdgeCount G (loopSlice ω γ s) : ℝ) := by
  rw [JPlus_def, JMinus_def, ← Finset.sum_add_distrib]
  have hint : ∀ e : GraphEdge G, Integrable fun s ↦ indPlus ω e s + indMinus ω e s :=
    fun e ↦ (indPlus_ae_integrable ω e).add (indMinus_ae_integrable ω e)
  have hsum : ∑ e : GraphEdge G,
      ((∫ s : UnitAddCircle, indPlus ω e s) + (∫ s : UnitAddCircle, indMinus ω e s)) =
      ∫ s : UnitAddCircle, ∑ e : GraphEdge G, (indPlus ω e s + indMinus ω e s) := by
    calc ∑ e : GraphEdge G,
          ((∫ s : UnitAddCircle, indPlus ω e s) + (∫ s : UnitAddCircle, indMinus ω e s))
        = ∑ e : GraphEdge G, ∫ s : UnitAddCircle, (indPlus ω e s + indMinus ω e s) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [← integral_add (indPlus_ae_integrable ω e) (indMinus_ae_integrable ω e)]
      _ = ∫ s : UnitAddCircle, ∑ e : GraphEdge G, (indPlus ω e s + indMinus ω e s) :=
          (finset_integral_sum Finset.univ fun e _ ↦ hint e).symm
  rw [hsum]
  refine integral_congr_ae ?_
  have hnull : volume (ω.times : Set UnitAddCircle) = 0 := measure_finset_unitAddCircle_zero ω.times
  have hae : ∀ᵐ s : UnitAddCircle, s ∉ ω.times := by
    rw [ae_iff]
    convert hnull using 2
    ext s
    simp
  filter_upwards [hae] with s hs
  calc ∑ e : GraphEdge G, (indPlus ω e s + indMinus ω e s)
      = ∑ e : GraphEdge G, indSame ω e s :=
        Finset.sum_congr rfl fun e _ ↦ (indSame_eq_indPlus_add_indMinus ω e hs).symm
    _ = ∑ γ : Loop ω, (inducedEdgeCount G (loopSlice ω γ s) : ℝ) :=
        sum_indSame_eq_sum_inducedEdgeCount ω hs

/-- Under small-set sparsity `(A1)`, if no loop has vertex support `> η n`, then
`J_+(ω) + J_-(ω) ≤ (1 + ε) n` (`lem:slice`). -/
theorem JPlus_add_JMinus_le_of_not_isMacroLoop {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ω : TimedConfig G} {η ε : ℝ}
    (hsp : smallSetSparsity G η ε) (hnot : ¬ isMacroLoop ω η) :
    JPlus ω + JMinus ω ≤ (1 + ε) * Fintype.card V := by
  rw [JPlus_add_JMinus_eq_integral_slice]
  rw [isMacroLoop_iff] at hnot
  rw [smallSetSparsity_iff] at hsp
  have hsupp : ∀ γ : Loop ω, ((loopSupport ω γ).card : ℝ) ≤ η * Fintype.card V := by
    intro γ
    by_contra h
    exact hnot ⟨γ, lt_of_not_ge h⟩
  have hpt : ∀ s : UnitAddCircle,
      ∑ γ : Loop ω, (inducedEdgeCount G (loopSlice ω γ s) : ℝ) ≤
        (1 + ε) * Fintype.card V := by
    intro s
    have hle_γ : ∀ γ : Loop ω,
        (inducedEdgeCount G (loopSlice ω γ s) : ℝ) ≤ (1 + ε) * (loopSlice ω γ s).card := by
      intro γ
      refine hsp (loopSlice ω γ s) ?_
      have hcard_le : ((loopSlice ω γ s).card : ℝ) ≤ (loopSupport ω γ).card := by
        exact_mod_cast Finset.card_le_card (loopSlice_subset_loopSupport ω γ s)
      exact hcard_le.trans (hsupp γ)
    calc ∑ γ : Loop ω, (inducedEdgeCount G (loopSlice ω γ s) : ℝ)
        ≤ ∑ γ : Loop ω, (1 + ε) * (loopSlice ω γ s).card :=
          Finset.sum_le_sum fun γ _ ↦ hle_γ γ
      _ = (1 + ε) * ∑ γ : Loop ω, ((loopSlice ω γ s).card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = (1 + ε) * Fintype.card V := by
          congr 1
          exact_mod_cast sum_card_loopSlice ω s
  have hint_ind : Integrable fun s : UnitAddCircle ↦
      ∑ e : GraphEdge G, (indPlus ω e s + indMinus ω e s) :=
    finset_integrable_sum Finset.univ fun e _ ↦
      (indPlus_ae_integrable ω e).add (indMinus_ae_integrable ω e)
  have hint_slice : Integrable fun s : UnitAddCircle ↦
      ∑ γ : Loop ω, (inducedEdgeCount G (loopSlice ω γ s) : ℝ) := by
    refine hint_ind.congr ?_
    have hnull : volume (ω.times : Set UnitAddCircle) = 0 :=
      measure_finset_unitAddCircle_zero ω.times
    have hae : ∀ᵐ s : UnitAddCircle, s ∉ ω.times := by
      rw [ae_iff]
      convert hnull using 2
      ext s
      simp
    filter_upwards [hae] with s hs
    calc ∑ e : GraphEdge G, (indPlus ω e s + indMinus ω e s)
        = ∑ e : GraphEdge G, indSame ω e s :=
          Finset.sum_congr rfl fun e _ ↦ (indSame_eq_indPlus_add_indMinus ω e hs).symm
      _ = ∑ γ : Loop ω, (inducedEdgeCount G (loopSlice ω γ s) : ℝ) :=
          sum_indSame_eq_sum_inducedEdgeCount ω hs
  calc ∫ s : UnitAddCircle, ∑ γ : Loop ω, (inducedEdgeCount G (loopSlice ω γ s) : ℝ)
      ≤ ∫ _ : UnitAddCircle, ((1 + ε) * Fintype.card V : ℝ) :=
        integral_mono hint_slice (integrable_const _) hpt
    _ = (1 + ε) * Fintype.card V := by
        simp [integral_const, smul_eq_mul, measureReal_def]

end

end Papers.arxiv_2604_20514
