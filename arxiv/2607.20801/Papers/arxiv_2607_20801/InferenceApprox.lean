module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Liell-Cock, Sam Staton, "Imprecise
   Probabilistic Programming, Precisely: Credal Sets via Graded Monads, BDDs, and
   Semiring-Parametric Inference (Functional Pearl)", arXiv:2607.20801 (v1),
   https://arxiv.org/abs/2607.20801v1, DOI: https://doi.org/10.1145/3828698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2607_20801.Inference
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forward-Mode AD and Conservative Interval Arithmetic Semirings (§5.2, §5.3)

Formalizes the gradient and interval semiring instantiations for weighted model counting over
compiled BDDs:

1. **Forward-mode automatic differentiation (`DualS`, `§5.2`)**:
   Multi-variable dual numbers `DualS K := TrivSqZeroExt ℝ (K → ℝ)`, `dualSeedWeights`, agreement of
   the primal part with real `wmc` (`wmc_dual_fst`), exact equality between the tangent derivative
   and the finite difference `wmc(θ[k ↦ 1]) - wmc(θ[k ↦ 0])` (`wmc_dual_snd_eq_diff`), interior
   analytic differentiability (`hasDerivAt_wmc_continuousRealWeights`, `hasDerivAt_expected_wmc`),
   and boundary-inclusive `Set.Icc (0 : ℝ) 1` differentiability
   (`hasDerivWithinAt_wmc_continuousRealWeights`, `hasDerivWithinAt_expected_wmc`).
2. **Conservative interval arithmetic (`IntervalS`, `§5.3`)**:
   Nonnegative interval semiring `IntervalS`, canonical Mathlib bridges
   (`IntervalS.toNonemptyInterval`, `IntervalS.coe_toNonemptyInterval_mul`,
   `IntervalS.toNNRealInterval`), `intervalWeights`, WMC enclosure (`wmc_mem_intervalWMC`),
   `intervalMassApprox` (`intervalMassApprox_sound`), `intervalProbabilityApprox`
   (`intervalProbabilityApprox_sound`, `intervalProbabilityApprox_encloses_intervalProbability`),
   `intervalExpectationApprox` (`intervalExpectationApprox_sound`,
   `intervalExpectationApprox_credalSet_sound`), and `marginalApprox` (`marginalApprox_sound`).

## Main declarations

- `Papers.arxiv_2607_20801.DualS`, `Papers.arxiv_2607_20801.dualSeedWeights`,
  `Papers.arxiv_2607_20801.wmc_dual_fst`, `Papers.arxiv_2607_20801.wmc_dual_snd_eq_diff`,
  `Papers.arxiv_2607_20801.hasDerivAt_wmc_continuousRealWeights`,
  `Papers.arxiv_2607_20801.hasDerivWithinAt_wmc_continuousRealWeights`,
  `Papers.arxiv_2607_20801.hasDerivWithinAt_expected_wmc`: forward-mode AD and
  derivative soundness (interior and boundary-inclusive on `[0, 1]`).
- `Papers.arxiv_2607_20801.IntervalS`, `Papers.arxiv_2607_20801.IntervalS.toNonemptyInterval`,
  `Papers.arxiv_2607_20801.IntervalS.toNNRealInterval`,
  `Papers.arxiv_2607_20801.intervalWeights`, `Papers.arxiv_2607_20801.wmc_mem_intervalWMC`,
  `Papers.arxiv_2607_20801.intervalProbabilityApprox_sound`,
  `Papers.arxiv_2607_20801.intervalExpectationApprox_sound`,
  `Papers.arxiv_2607_20801.marginalApprox`: conservative interval WMC inference and soundness.

## Source correspondence

- `pearl.tex` §5.2 (`\label{sec:ad}`, `DualS`, forward-mode AD) and §5.3
  (`\label{sec:interval-wmc}`, `IntervalS`, `intervalProbabilityApprox`,
  `intervalExpectationApprox`, `marginalApprox`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_20801

/-! ### Forward-Mode Automatic Differentiation Semiring (§5.2) -/

/-- Multi-variable dual-number commutative ring `ℝ ⊕ (K → ℝ)` (`DualS` in `§5.2`), instantiated
via Mathlib's trivial square-zero extension `TrivSqZeroExt`. -/
abbrev DualS (K : Type*) := TrivSqZeroExt ℝ (K → ℝ)

/-- Seed dual weights at continuous Knightian biases `θ : KnightName → ℝ` (`§5.2`): probabilistic
variables carry zero tangent vector, while Knightian variable `n` carries tangent `± e_n`. -/
def dualSeedWeights (st : CompileState) (θ : KnightName → ℝ) :
    SemiringWeights (DualS KnightName) :=
  fun u ↦
    match st.probWeights.find? fun p ↦ decide (p.1 = u) with
    | some (_, bias) => (TrivSqZeroExt.inl (1 - bias), TrivSqZeroExt.inl bias)
    | none =>
      match st.knightVars.find? fun p ↦ decide (p.2 = u) with
      | some (n, _) =>
        let t := clamp01 (θ n)
        (TrivSqZeroExt.inl (1 - t) - TrivSqZeroExt.inr (Pi.single n 1),
         TrivSqZeroExt.inl t + TrivSqZeroExt.inr (Pi.single n 1))
      | none => (1, 0)

theorem dualSeedWeights_def (st : CompileState) (θ : KnightName → ℝ) (u : VarLabel) :
    dualSeedWeights st θ u =
      match st.probWeights.find? fun p ↦ decide (p.1 = u) with
      | some (_, bias) => (TrivSqZeroExt.inl (1 - bias), TrivSqZeroExt.inl bias)
      | none =>
        match st.knightVars.find? fun p ↦ decide (p.2 = u) with
        | some (n, _) =>
          let t := clamp01 (θ n)
          (TrivSqZeroExt.inl (1 - t) - TrivSqZeroExt.inr (Pi.single n 1),
           TrivSqZeroExt.inl t + TrivSqZeroExt.inr (Pi.single n 1))
        | none => (1, 0) := by rfl

/-- Primal part soundness (`§5.2`): projecting `(wmc (dualSeedWeights st θ) mgr b).fst` recovers
exact real weighted model counting `wmc (continuousRealWeights st θ) mgr b`. -/
theorem wmc_dual_fst (st : CompileState) (θ : KnightName → ℝ) (mgr : BDDManager) (b : BDD) :
    (wmc (dualSeedWeights st θ) mgr b).fst = wmc (continuousRealWeights st θ) mgr b := by
  let φ : DualS KnightName →+* ℝ :=
    (TrivSqZeroExt.fstHom ℝ ℝ (KnightName → ℝ)).toRingHom
  have hmap := map_wmc φ (dualSeedWeights st θ) mgr b
  have hw : (fun u ↦ (φ (dualSeedWeights st θ u).1, φ (dualSeedWeights st θ u).2)) =
      continuousRealWeights st θ := by
    funext u
    rw [dualSeedWeights_def, continuousRealWeights_def]
    cases st.probWeights.find? fun p ↦ decide (p.1 = u) with
    | some pb =>
      simp [φ, TrivSqZeroExt.fstHom_apply]
    | none =>
      cases st.knightVars.find? fun p ↦ decide (p.2 = u) with
      | some kv =>
        simp [φ, TrivSqZeroExt.fstHom_apply]
      | none =>
        simp [φ, TrivSqZeroExt.fstHom_apply]
  rw [hw] at hmap
  exact hmap

/-- Local topological rank of a BDD node reference for strong induction. -/
private def bddRank : BDD → ℕ
  | .bddTrue => 0
  | .bddFalse => 0
  | .bddRef id => id + 1
  | .bddComp id => id + 1

private lemma bddRank_bddNot (b : BDD) : bddRank (bddNot b) = bddRank b := by
  cases b <;> simp [bddRank]

private lemma bddRank_low_lt {mgr : BDDManager} (hmgr : IsValidMgr mgr) {id : NodeId}
    (hid : id < mgr.length) : bddRank (mgr[id]).bddLow < id + 1 := by
  have hlo := (hmgr id hid).1
  cases h : (mgr[id]).bddLow with
  | bddTrue | bddFalse => simp [bddRank]
  | bddRef cid | bddComp cid =>
    simp only [h, BDD.allRefsLt_bddRef, BDD.allRefsLt_bddComp, decide_eq_true_eq] at hlo
    simp only [bddRank]
    exact Nat.succ_lt_succ hlo

private lemma bddRank_high_lt {mgr : BDDManager} (hmgr : IsValidMgr mgr) {id : NodeId}
    (hid : id < mgr.length) : bddRank (mgr[id]).bddHigh < id + 1 := by
  have hhi := (hmgr id hid).2
  cases h : (mgr[id]).bddHigh with
  | bddTrue | bddFalse => simp [bddRank]
  | bddRef cid | bddComp cid =>
    simp only [h, BDD.allRefsLt_bddRef, BDD.allRefsLt_bddComp, decide_eq_true_eq] at hhi
    simp only [bddRank]
    exact Nat.succ_lt_succ hhi

/-- Uniqueness of the BDD variable label bound to a Knightian name under `CompileStateInv`. -/
private lemma knightVar_label_unique {st : CompileState} (hinv : CompileStateInv st)
    {k : KnightName} {u₁ u₂ : VarLabel}
    (h1 : (k, u₁) ∈ st.knightVars) (h2 : (k, u₂) ∈ st.knightVars) :
    u₁ = u₂ := by
  have hnd : (st.knightVars.map Prod.fst).Nodup := hinv.knightNamesNodup
  generalize hkvs : st.knightVars = kvs at h1 h2 hnd
  clear hkvs
  induction kvs with
  | nil => simp at h1
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at h1 h2
    rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
    · exact (Prod.mk.inj (h1'.trans h2'.symm)).2
    · exact False.elim (hnd.1 (List.mem_map.mpr ⟨(k, u₂), h2', h1' ▸ rfl⟩))
    · exact False.elim (hnd.1 (List.mem_map.mpr ⟨(k, u₁), h1', h2' ▸ rfl⟩))
    · exact ih h1' h2' hnd.2

/-- Dichotomy for `dualSeedWeights` at coordinate `k` on variable `u`. -/
private lemma dualSeedWeights_coord_dichotomy (st : CompileState) (θ : KnightName → ℝ)
    (k : KnightName) (u : VarLabel) :
    ((k, u) ∈ st.knightVars ∧
      (dualSeedWeights st θ u).1.snd k = -1 ∧
      (dualSeedWeights st θ u).2.snd k = 1 ∧
      (continuousRealWeights st (Function.update θ k 1) u).1 = 0 ∧
      (continuousRealWeights st (Function.update θ k 0) u).1 = 1 ∧
      (continuousRealWeights st (Function.update θ k 1) u).2 = 1 ∧
      (continuousRealWeights st (Function.update θ k 0) u).2 = 0) ∨
    ((dualSeedWeights st θ u).1.snd k = 0 ∧
      (dualSeedWeights st θ u).2.snd k = 0 ∧
      continuousRealWeights st (Function.update θ k 1) u = continuousRealWeights st θ u ∧
      continuousRealWeights st (Function.update θ k 0) u = continuousRealWeights st θ u) := by
  rw [dualSeedWeights_def, continuousRealWeights_def, continuousRealWeights_def,
    continuousRealWeights_def]
  cases hp : st.probWeights.find? fun p ↦ decide (p.1 = u) with
  | some pb =>
    right
    simp [TrivSqZeroExt.snd_inl]
  | none =>
    cases hk : st.knightVars.find? fun p ↦ decide (p.2 = u) with
    | some kv =>
      have hmem := List.mem_of_find?_eq_some hk
      have hpred : decide (kv.2 = u) = true :=
        List.find?_some (p := fun p : KnightName × VarLabel ↦ decide (p.2 = u)) hk
      simp only [decide_eq_true_eq] at hpred
      by_cases hkn : kv.1 = k
      · left
        have hkv : (k, u) ∈ st.knightVars := by
          rw [← hkn, ← hpred]
          exact hmem
        refine ⟨hkv, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [hkn, Pi.single_eq_same]
      · right
        have hne : k ≠ kv.1 := Ne.symm hkn
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [hkn, hne]
    | none =>
      right
      simp

private lemma dualSeedWeights_fst_eq (st : CompileState) (θ : KnightName → ℝ) (u : VarLabel) :
    (dualSeedWeights st θ u).1.fst = (continuousRealWeights st θ u).1 ∧
      (dualSeedWeights st θ u).2.fst = (continuousRealWeights st θ u).2 := by
  rw [dualSeedWeights_def, continuousRealWeights_def]
  cases st.probWeights.find? fun p ↦ decide (p.1 = u) with
  | some _ => simp
  | none =>
    cases st.knightVars.find? fun p ↦ decide (p.2 = u) with
    | some _ => simp
    | none => simp

/-- If `b` is ordered on `[minVar, maxVar)` and `u₀` is the unique Knightian label for `k`
with `u₀ < minVar` (or `maxVar ≤ u₀`), then `wmc` and its `k`-derivative do not depend on `θ k`. -/
private lemma wmc_dual_indep_of_outside {st : CompileState} (hinv : CompileStateInv st)
    (θ : KnightName → ℝ) {k : KnightName} {u₀ : VarLabel} (hu₀ : (k, u₀) ∈ st.knightVars)
    {minVar maxVar : ℕ} {b : BDD} (hord : IsOrderedAbove st.mgr hinv.validMgr minVar maxVar b)
    (hout : u₀ < minVar ∨ maxVar ≤ u₀) :
    (wmc (dualSeedWeights st θ) st.mgr b).snd k = 0 ∧
      wmc (continuousRealWeights st (Function.update θ k 1)) st.mgr b =
        wmc (continuousRealWeights st θ) st.mgr b ∧
      wmc (continuousRealWeights st (Function.update θ k 0)) st.mgr b =
        wmc (continuousRealWeights st θ) st.mgr b := by
  have hvar_not_k : ∀ v, minVar ≤ v → v < maxVar →
      (dualSeedWeights st θ v).1.snd k = 0 ∧
      (dualSeedWeights st θ v).2.snd k = 0 ∧
      continuousRealWeights st (Function.update θ k 1) v = continuousRealWeights st θ v ∧
      continuousRealWeights st (Function.update θ k 0) v = continuousRealWeights st θ v := by
    intro v hv1 hv2
    rcases dualSeedWeights_coord_dichotomy st θ k v with ⟨hkv, _⟩ | hrest
    · have heq := knightVar_label_unique hinv hu₀ hkv
      rw [← heq] at hv1 hv2
      rcases hout with hlt | hle
      · exact False.elim (Nat.not_lt_of_ge hv1 hlt)
      · exact False.elim (Nat.not_lt_of_ge hle hv2)
    · exact hrest
  refine ⟨?_,
    wmc_congr_of_isOrderedAbove _ _ hord (fun v hv1 hv2 ↦ (hvar_not_k v hv1 hv2).2.2.1),
    wmc_congr_of_isOrderedAbove _ _ hord (fun v hv1 hv2 ↦ (hvar_not_k v hv1 hv2).2.2.2)⟩
  generalize hk_idx : bddRank b = idx
  induction idx using Nat.strong_induction_on generalizing b minVar with
  | ind idx ih =>
    cases b with
    | bddTrue => simp
    | bddFalse => simp
    | bddRef id =>
      simp only [bddRank] at hk_idx
      subst hk_idx
      rw [isOrderedAbove_bddRef_iff] at hord
      rcases hord with ⟨hid, hmin, hmax, hlo, hhi⟩
      rw [wmc_bddRef_of_lt _ hinv.validMgr hid]
      have hv_zero := hvar_not_k (st.mgr[id]).bddVar hmin hmax
      have hout' : u₀ < (st.mgr[id]).bddVar + 1 ∨ maxVar ≤ u₀ := by
        rcases hout with hlt | hle
        · exact Or.inl (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hlt hmin))
        · exact Or.inr hle
      have hlo_zero := ih (bddRank (st.mgr[id]).bddLow) (bddRank_low_lt hinv.validMgr hid) hlo
        hout' (fun v hv1 hv2 ↦ hvar_not_k v (by omega) hv2) rfl
      have hhi_zero := ih (bddRank (st.mgr[id]).bddHigh) (bddRank_high_lt hinv.validMgr hid) hhi
        hout' (fun v hv1 hv2 ↦ hvar_not_k v (by omega) hv2) rfl
      simp [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul,
        hv_zero.1, hv_zero.2.1, hlo_zero, hhi_zero]
    | bddComp id =>
      simp only [bddRank] at hk_idx
      subst hk_idx
      rw [isOrderedAbove_bddComp_iff] at hord
      rcases hord with ⟨hid, hmin, hmax, hlo, hhi⟩
      rw [wmc_bddComp_of_lt _ hinv.validMgr hid]
      have hv_zero := hvar_not_k (st.mgr[id]).bddVar hmin hmax
      have hout' : u₀ < (st.mgr[id]).bddVar + 1 ∨ maxVar ≤ u₀ := by
        rcases hout with hlt | hle
        · exact Or.inl (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hlt hmin))
        · exact Or.inr hle
      have hlo_zero := ih (bddRank (bddNot (st.mgr[id]).bddLow))
        (by rw [bddRank_bddNot]; exact bddRank_low_lt hinv.validMgr hid)
        (isOrderedAbove_bddNot hlo) hout' (fun v hv1 hv2 ↦ hvar_not_k v (by omega) hv2) rfl
      have hhi_zero := ih (bddRank (bddNot (st.mgr[id]).bddHigh))
        (by rw [bddRank_bddNot]; exact bddRank_high_lt hinv.validMgr hid)
        (isOrderedAbove_bddNot hhi) hout' (fun v hv1 hv2 ↦ hvar_not_k v (by omega) hv2) rfl
      simp [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul,
        hv_zero.1, hv_zero.2.1, hlo_zero, hhi_zero]

/-- Forward-mode AD gradient soundness (`§5.2`): for any valid compiled state `st` and ordered
BDD `b`, the `k`-th tangent coordinate `(wmc (dualSeedWeights st θ) st.mgr b).snd k` equals the
exact finite difference `wmc(θ[k ↦ 1]) - wmc(θ[k ↦ 0])`. -/
theorem wmc_dual_snd_eq_diff {st : CompileState} (hinv : CompileStateInv st)
    (θ : KnightName → ℝ) (k : KnightName) {minVar maxVar : ℕ} {b : BDD}
    (hord : IsOrderedAbove st.mgr hinv.validMgr minVar maxVar b) :
    (wmc (dualSeedWeights st θ) st.mgr b).snd k =
      wmc (continuousRealWeights st (Function.update θ k 1)) st.mgr b -
      wmc (continuousRealWeights st (Function.update θ k 0)) st.mgr b := by
  generalize hk_idx : bddRank b = idx
  induction idx using Nat.strong_induction_on generalizing b minVar with
  | ind idx ih =>
    cases b with
    | bddTrue => simp
    | bddFalse => simp
    | bddRef id =>
      simp only [bddRank] at hk_idx
      subst hk_idx
      rw [isOrderedAbove_bddRef_iff] at hord
      rcases hord with ⟨hid, hmin, hmax, hlo, hhi⟩
      rw [wmc_bddRef_of_lt _ hinv.validMgr hid,
          wmc_bddRef_of_lt _ hinv.validMgr hid,
          wmc_bddRef_of_lt _ hinv.validMgr hid]
      set v := (st.mgr[id]).bddVar
      rcases dualSeedWeights_coord_dichotomy st θ k v with
        ⟨hkv, hs1, hs2, hw1_1, hw0_1, hw1_2, hw0_2⟩ | ⟨hs1, hs2, hw1_eq, hw0_eq⟩
      · have hlo_ind := wmc_dual_indep_of_outside hinv θ hkv hlo (Or.inl (Nat.lt_succ_self v))
        have hhi_ind := wmc_dual_indep_of_outside hinv θ hkv hhi (Or.inl (Nat.lt_succ_self v))
        have hlo_fst := wmc_dual_fst st θ st.mgr (st.mgr[id]).bddLow
        have hhi_fst := wmc_dual_fst st θ st.mgr (st.mgr[id]).bddHigh
        simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, Pi.add_apply, Pi.smul_apply,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
        rw [hs1, hs2, hlo_ind.1, hhi_ind.1, hlo_fst, hhi_fst,
            hw1_1, hw0_1, hw1_2, hw0_2, hlo_ind.2.1, hlo_ind.2.2, hhi_ind.2.1, hhi_ind.2.2]
        ring
      · have hlo_ih := ih (bddRank (st.mgr[id]).bddLow) (bddRank_low_lt hinv.validMgr hid) hlo rfl
        have hhi_ih := ih (bddRank (st.mgr[id]).bddHigh) (bddRank_high_lt hinv.validMgr hid) hhi rfl
        have hlo_fst := wmc_dual_fst st θ st.mgr (st.mgr[id]).bddLow
        have hhi_fst := wmc_dual_fst st θ st.mgr (st.mgr[id]).bddHigh
        have hvfst := dualSeedWeights_fst_eq st θ v
        simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, Pi.add_apply, Pi.smul_apply,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
        rw [hs1, hs2, hlo_fst, hhi_fst, hlo_ih, hhi_ih, hw1_eq, hw0_eq, hvfst.1, hvfst.2]
        ring
    | bddComp id =>
      simp only [bddRank] at hk_idx
      subst hk_idx
      rw [isOrderedAbove_bddComp_iff] at hord
      rcases hord with ⟨hid, hmin, hmax, hlo, hhi⟩
      rw [wmc_bddComp_of_lt _ hinv.validMgr hid,
          wmc_bddComp_of_lt _ hinv.validMgr hid,
          wmc_bddComp_of_lt _ hinv.validMgr hid]
      set v := (st.mgr[id]).bddVar
      rcases dualSeedWeights_coord_dichotomy st θ k v with
        ⟨hkv, hs1, hs2, hw1_1, hw0_1, hw1_2, hw0_2⟩ | ⟨hs1, hs2, hw1_eq, hw0_eq⟩
      · have hlo_ind := wmc_dual_indep_of_outside hinv θ hkv (isOrderedAbove_bddNot hlo)
          (Or.inl (Nat.lt_succ_self v))
        have hhi_ind := wmc_dual_indep_of_outside hinv θ hkv (isOrderedAbove_bddNot hhi)
          (Or.inl (Nat.lt_succ_self v))
        have hlo_fst := wmc_dual_fst st θ st.mgr (bddNot (st.mgr[id]).bddLow)
        have hhi_fst := wmc_dual_fst st θ st.mgr (bddNot (st.mgr[id]).bddHigh)
        simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, Pi.add_apply, Pi.smul_apply,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
        rw [hs1, hs2, hlo_ind.1, hhi_ind.1, hlo_fst, hhi_fst,
            hw1_1, hw0_1, hw1_2, hw0_2, hlo_ind.2.1, hlo_ind.2.2, hhi_ind.2.1, hhi_ind.2.2]
        ring
      · have hlo_ih := ih (bddRank (bddNot (st.mgr[id]).bddLow))
          (by rw [bddRank_bddNot]; exact bddRank_low_lt hinv.validMgr hid)
          (isOrderedAbove_bddNot hlo) rfl
        have hhi_ih := ih (bddRank (bddNot (st.mgr[id]).bddHigh))
          (by rw [bddRank_bddNot]; exact bddRank_high_lt hinv.validMgr hid)
          (isOrderedAbove_bddNot hhi) rfl
        have hlo_fst := wmc_dual_fst st θ st.mgr (bddNot (st.mgr[id]).bddLow)
        have hhi_fst := wmc_dual_fst st θ st.mgr (bddNot (st.mgr[id]).bddHigh)
        have hvfst := dualSeedWeights_fst_eq st θ v
        simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, Pi.add_apply, Pi.smul_apply,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
        rw [hs1, hs2, hlo_fst, hhi_fst, hlo_ih, hhi_ih, hw1_eq, hw0_eq, hvfst.1, hvfst.2]
        ring

/-- Analytic partial derivative soundness (`§5.2`): on the interior `t ∈ Set.Ioo 0 1`,
the tangent coordinate computed by `wmc (dualSeedWeights ...)` equals the genuine calculus
derivative `HasDerivAt` with respect to Knightian bias `θ k`. -/
theorem hasDerivAt_wmc_continuousRealWeights {st : CompileState} (hinv : CompileStateInv st)
    (θ : KnightName → ℝ) (k : KnightName) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {minVar : ℕ} {b : BDD}
    (hord : IsOrderedAbove st.mgr hinv.validMgr minVar st.nextVar b) :
    HasDerivAt
      (fun x : ℝ ↦ wmc (continuousRealWeights st (Function.update θ k x)) st.mgr b)
      ((wmc (dualSeedWeights st (Function.update θ k t)) st.mgr b).snd k) t := by
  rw [wmc_dual_snd_eq_diff hinv _ k hord]
  simp only [Function.update_idem]
  set c0 := wmc (continuousRealWeights st (Function.update θ k 0)) st.mgr b
  set c1 := wmc (continuousRealWeights st (Function.update θ k 1)) st.mgr b
  have hlin : HasDerivAt (fun x : ℝ ↦ (1 - x) * c0 + x * c1) (c1 - c0) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) * c0) (-1 * c0) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const c0 |>.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ x * c1) (1 * c1) t :=
      (hasDerivAt_id t).mul_const c1
    exact (h1.add h2).congr_deriv (by ring)
  refine hlin.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) ?_)
  intro x hx
  have haff := wmc_continuousRealWeights_affine hinv (Function.update θ k x) k hord
  simp only [Function.update_self, Function.update_idem,
    clamp01_eq_of_mem_Icc (le_of_lt hx.1) (le_of_lt hx.2)] at haff
  exact haff

/-- Expected score forward-mode AD differentiability (`§5.2`): the linear score expectation over
compiled worlds is differentiable on `Set.Ioo 0 1` with exact derivative computed by `DualS`. -/
theorem hasDerivAt_expected_wmc {α : Type} {st : CompileState} (hinv : CompileStateInv st)
    (worlds : List (World α))
    (hord : ∀ w ∈ worlds, IsOrderedAbove st.mgr hinv.validMgr 0 st.nextVar w.2)
    (score : α → ℝ) (θ : KnightName → ℝ) (k : KnightName) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun x : ℝ ↦
        (worlds.map fun w ↦
          score w.1 * wmc (continuousRealWeights st (Function.update θ k x)) st.mgr w.2).sum)
      (worlds.map fun w ↦
        score w.1 * (wmc (dualSeedWeights st (Function.update θ k t)) st.mgr w.2).snd k).sum
      t := by
  induction worlds with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact hasDerivAt_const t 0
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons]
    have hw := (hasDerivAt_wmc_continuousRealWeights hinv θ k ht
      (hord w List.mem_cons_self)).const_mul (score w.1)
    have hws := ih (fun w' hw' ↦ hord w' (List.mem_cons_of_mem w hw'))
    exact hw.add hws

/-- Boundary-inclusive analytic partial derivative soundness (`§5.2`): for every `t ∈ [0, 1]`
(including endpoints `0` and `1`), the tangent coordinate computed by `wmc (dualSeedWeights ...)`
equals the within-interval derivative `HasDerivWithinAt` on `Set.Icc (0 : ℝ) 1`. -/
theorem hasDerivWithinAt_wmc_continuousRealWeights {st : CompileState} (hinv : CompileStateInv st)
    (θ : KnightName → ℝ) (k : KnightName) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {minVar : ℕ} {b : BDD}
    (hord : IsOrderedAbove st.mgr hinv.validMgr minVar st.nextVar b) :
    HasDerivWithinAt
      (fun x : ℝ ↦ wmc (continuousRealWeights st (Function.update θ k x)) st.mgr b)
      ((wmc (dualSeedWeights st (Function.update θ k t)) st.mgr b).snd k)
      (Set.Icc (0 : ℝ) 1) t := by
  rw [wmc_dual_snd_eq_diff hinv _ k hord]
  simp only [Function.update_idem]
  set c0 := wmc (continuousRealWeights st (Function.update θ k 0)) st.mgr b
  set c1 := wmc (continuousRealWeights st (Function.update θ k 1)) st.mgr b
  have hlin : HasDerivAt (fun x : ℝ ↦ (1 - x) * c0 + x * c1) (c1 - c0) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) * c0) (-1 * c0) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const c0 |>.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ x * c1) (1 * c1) t :=
      (hasDerivAt_id t).mul_const c1
    exact (h1.add h2).congr_deriv (by ring)
  have haff_on : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      wmc (continuousRealWeights st (Function.update θ k x)) st.mgr b = (1 - x) * c0 + x * c1 := by
    intro x hx
    have haff := wmc_continuousRealWeights_affine hinv (Function.update θ k x) k hord
    simp only [Function.update_self, Function.update_idem,
      clamp01_eq_of_mem_Icc hx.1 hx.2] at haff
    exact haff
  exact (hlin.hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)).congr haff_on (haff_on t ht)

/-- Boundary-inclusive expected score forward-mode AD differentiability (`§5.2`): the linear
score expectation over compiled worlds is differentiable within `Set.Icc (0 : ℝ) 1` (including
endpoints `0` and `1`) with exact derivative computed by `DualS`. -/
theorem hasDerivWithinAt_expected_wmc {α : Type} {st : CompileState} (hinv : CompileStateInv st)
    (worlds : List (World α))
    (hord : ∀ w ∈ worlds, IsOrderedAbove st.mgr hinv.validMgr 0 st.nextVar w.2)
    (score : α → ℝ) (θ : KnightName → ℝ) (k : KnightName) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun x : ℝ ↦
        (worlds.map fun w ↦
          score w.1 * wmc (continuousRealWeights st (Function.update θ k x)) st.mgr w.2).sum)
      (worlds.map fun w ↦
        score w.1 * (wmc (dualSeedWeights st (Function.update θ k t)) st.mgr w.2).snd k).sum
      (Set.Icc (0 : ℝ) 1) t := by
  induction worlds with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) 0
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons]
    have hw := (hasDerivWithinAt_wmc_continuousRealWeights hinv θ k ht
      (hord w List.mem_cons_self)).const_mul (score w.1)
    have hws := ih (fun w' hw' ↦ hord w' (List.mem_cons_of_mem w hw'))
    exact hw.add hws

/-! ### Conservative Interval Arithmetic Semiring (§5.3) -/

/-- Closed real interval `[lo, hi]` forming the conservative interval arithmetic semiring
(`IntervalS` in `§5.3`). -/
@[ext]
structure IntervalS where
  /-- Lower endpoint of the probability interval. -/
  lo : ℝ
  /-- Upper endpoint of the probability interval. -/
  hi : ℝ

instance : Zero IntervalS := ⟨⟨0, 0⟩⟩
instance : One IntervalS := ⟨⟨1, 1⟩⟩
instance : Add IntervalS := ⟨fun x y ↦ ⟨x.lo + y.lo, x.hi + y.hi⟩⟩
instance : Mul IntervalS := ⟨fun x y ↦ ⟨x.lo * y.lo, x.hi * y.hi⟩⟩

@[simp] theorem IntervalS.zero_lo : (0 : IntervalS).lo = 0 := rfl
@[simp] theorem IntervalS.zero_hi : (0 : IntervalS).hi = 0 := rfl
@[simp] theorem IntervalS.one_lo : (1 : IntervalS).lo = 1 := rfl
@[simp] theorem IntervalS.one_hi : (1 : IntervalS).hi = 1 := rfl
@[simp] theorem IntervalS.add_lo (x y : IntervalS) : (x + y).lo = x.lo + y.lo := rfl
@[simp] theorem IntervalS.add_hi (x y : IntervalS) : (x + y).hi = x.hi + y.hi := rfl
@[simp] theorem IntervalS.mul_lo (x y : IntervalS) : (x * y).lo = x.lo * y.lo := rfl
@[simp] theorem IntervalS.mul_hi (x y : IntervalS) : (x * y).hi = x.hi * y.hi := rfl

instance : CommSemiring IntervalS where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by ext <;> simp [mul_add]
  right_distrib a b c := by ext <;> simp [add_mul]
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp [mul_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  npow := npowRec
  natCast n := ⟨n, n⟩
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  mul_comm a b := by ext <;> simp [mul_comm]

/-- Lower-endpoint semiring projection `IntervalS →+* ℝ`. -/
def IntervalS.loHom : IntervalS →+* ℝ where
  toFun x := x.lo
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem IntervalS.loHom_apply (x : IntervalS) : IntervalS.loHom x = x.lo := by rfl

/-- Upper-endpoint semiring projection `IntervalS →+* ℝ`. -/
def IntervalS.hiHom : IntervalS →+* ℝ where
  toFun x := x.hi
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem IntervalS.hiHom_apply (x : IntervalS) : IntervalS.hiHom x = x.hi := by rfl

/-- Nonnegativity and ordering invariant `0 ≤ lo ≤ hi` for probability intervals. -/
@[expose]
def IntervalS.IsValid (x : IntervalS) : Prop :=
  0 ≤ x.lo ∧ x.lo ≤ x.hi

@[simp]
theorem IntervalS.isValid_iff (x : IntervalS) :
    x.IsValid ↔ 0 ≤ x.lo ∧ x.lo ≤ x.hi := Iff.rfl

/-- Containment `r ∈ x` meaning `x.lo ≤ r ∧ r ≤ x.hi`. -/
@[expose]
def IntervalS.Contains (x : IntervalS) (r : ℝ) : Prop :=
  x.lo ≤ r ∧ r ≤ x.hi

@[simp]
theorem IntervalS.contains_iff (x : IntervalS) (r : ℝ) :
    x.Contains r ↔ x.lo ≤ r ∧ r ≤ x.hi := Iff.rfl

theorem IntervalS.isValid_zero : (0 : IntervalS).IsValid := ⟨le_refl 0, le_refl 0⟩
theorem IntervalS.isValid_one : (1 : IntervalS).IsValid := ⟨zero_le_one, le_refl 1⟩

theorem IntervalS.isValid_add {x y : IntervalS} (hx : x.IsValid) (hy : y.IsValid) :
    (x + y).IsValid :=
  ⟨add_nonneg hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem IntervalS.isValid_mul {x y : IntervalS} (hx : x.IsValid) (hy : y.IsValid) :
    (x * y).IsValid :=
  ⟨mul_nonneg hx.1 hy.1, mul_le_mul hx.2 hy.2 hy.1 (le_trans hx.1 hx.2)⟩

theorem IntervalS.zero_contains : (0 : IntervalS).Contains 0 := ⟨le_refl 0, le_refl 0⟩
theorem IntervalS.one_contains : (1 : IntervalS).Contains 1 := ⟨le_refl 1, le_refl 1⟩

theorem IntervalS.add_contains {x y : IntervalS} {r₁ r₂ : ℝ}
    (h1 : x.Contains r₁) (h2 : y.Contains r₂) : (x + y).Contains (r₁ + r₂) :=
  ⟨add_le_add h1.1 h2.1, add_le_add h1.2 h2.2⟩

theorem IntervalS.mul_contains {x y : IntervalS} {r₁ r₂ : ℝ}
    (hx : x.IsValid) (hy : y.IsValid)
    (h1 : x.Contains r₁) (h2 : y.Contains r₂) : (x * y).Contains (r₁ * r₂) :=
  ⟨mul_le_mul h1.1 h2.1 hy.1 (le_trans hx.1 h1.1),
   mul_le_mul h1.2 h2.2 (le_trans hy.1 h2.1) (le_trans hx.1 hx.2)⟩

/-- Canonical Mathlib `NonemptyInterval ℝ` representation of a valid `IntervalS`. -/
def IntervalS.toNonemptyInterval (x : IntervalS) (hx : x.IsValid) : NonemptyInterval ℝ :=
  ⟨⟨x.lo, x.hi⟩, hx.2⟩

@[simp]
theorem IntervalS.toNonemptyInterval_fst (x : IntervalS) (hx : x.IsValid) :
    (x.toNonemptyInterval hx).fst = x.lo := by rfl

@[simp]
theorem IntervalS.toNonemptyInterval_snd (x : IntervalS) (hx : x.IsValid) :
    (x.toNonemptyInterval hx).snd = x.hi := by rfl

@[simp]
theorem IntervalS.mem_toNonemptyInterval_iff (x : IntervalS) (hx : x.IsValid) (r : ℝ) :
    r ∈ x.toNonemptyInterval hx ↔ x.Contains r := by rfl

theorem IntervalS.coe_toNonemptyInterval (x : IntervalS) (hx : x.IsValid) :
    ((x.toNonemptyInterval hx : NonemptyInterval ℝ) : Set ℝ) = Set.Icc x.lo x.hi := by rfl

theorem IntervalS.toNonemptyInterval_zero :
    IntervalS.toNonemptyInterval 0 IntervalS.isValid_zero = 0 := by rfl

theorem IntervalS.toNonemptyInterval_one :
    IntervalS.toNonemptyInterval 1 IntervalS.isValid_one = 1 := by rfl

theorem IntervalS.toNonemptyInterval_add {x y : IntervalS} (hx : x.IsValid) (hy : y.IsValid) :
    IntervalS.toNonemptyInterval (x + y) (IntervalS.isValid_add hx hy) =
      x.toNonemptyInterval hx + y.toNonemptyInterval hy := by rfl

section
open scoped Pointwise

/-- Set-level pointwise multiplication agreement for valid `IntervalS` intervals on `ℝ`
(note: Mathlib intentionally omits `Mul (NonemptyInterval ℝ)` because `ℝ` is not `MulLeftMono`,
so real interval multiplication is expressed via `Set.mul` or `NonemptyInterval NNReal`). -/
theorem IntervalS.coe_toNonemptyInterval_mul {x y : IntervalS} (hx : x.IsValid) (hy : y.IsValid) :
    ((IntervalS.toNonemptyInterval (x * y) (IntervalS.isValid_mul hx hy) :
        NonemptyInterval ℝ) : Set ℝ) =
      (x.toNonemptyInterval hx : Set ℝ) * (y.toNonemptyInterval hy : Set ℝ) := by
  simp only [IntervalS.coe_toNonemptyInterval, IntervalS.mul_lo, IntervalS.mul_hi]
  ext z
  rw [Set.mem_mul]
  constructor
  · rintro ⟨hzlo, hzhi⟩
    by_cases hzh : z ≤ x.hi * y.lo
    · by_cases hy0 : y.lo = 0
      · have hz0 : z = 0 := le_antisymm (by simpa [hy0] using hzh)
          (by simpa [hy0] using hzlo)
        exact ⟨x.lo, ⟨le_rfl, hx.2⟩, y.lo, ⟨le_rfl, hy.2⟩, by simp [hy0, hz0]⟩
      · have hypos : 0 < y.lo := lt_of_le_of_ne hy.1 (Ne.symm hy0)
        refine ⟨z / y.lo, ⟨?_, ?_⟩, y.lo, ⟨le_rfl, hy.2⟩, div_mul_cancel₀ z hy0⟩
        · exact (le_div_iff₀ hypos).mpr hzlo
        · exact (div_le_iff₀ hypos).mpr hzh
    · have hxpos : 0 < x.hi := by
        by_contra hxle
        have hx0 : x.hi = 0 := le_antisymm (not_lt.mp hxle) (le_trans hx.1 hx.2)
        have hhi0 : x.hi * y.hi = 0 := by simp [hx0]
        have hlo0 : x.hi * y.lo = 0 := by simp [hx0]
        linarith
      refine ⟨x.hi, ⟨hx.2, le_rfl⟩, z / x.hi, ⟨?_, ?_⟩, mul_div_cancel₀ z hxpos.ne'⟩
      · exact (le_div_iff₀ hxpos).mpr (by linarith)
      · exact (div_le_iff₀ hxpos).mpr (by linarith)
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact IntervalS.mul_contains hx hy ha hb

end

/-- Canonical Mathlib `NonemptyInterval NNReal` representation of a valid `IntervalS`, inheriting
Mathlib's `CommSemiring (NonemptyInterval NNReal)` structure (`0`, `1`, `+`, and `*`). -/
noncomputable def IntervalS.toNNRealInterval (x : IntervalS) (hx : x.IsValid) :
    NonemptyInterval NNReal :=
  ⟨⟨⟨x.lo, hx.1⟩, ⟨x.hi, le_trans hx.1 hx.2⟩⟩, hx.2⟩

@[simp]
theorem IntervalS.toNNRealInterval_fst (x : IntervalS) (hx : x.IsValid) :
    ((x.toNNRealInterval hx).fst : ℝ) = x.lo := by rfl

@[simp]
theorem IntervalS.toNNRealInterval_snd (x : IntervalS) (hx : x.IsValid) :
    ((x.toNNRealInterval hx).snd : ℝ) = x.hi := by rfl

theorem IntervalS.toNNRealInterval_zero :
    IntervalS.toNNRealInterval 0 IntervalS.isValid_zero = 0 := by rfl

theorem IntervalS.toNNRealInterval_one :
    IntervalS.toNNRealInterval 1 IntervalS.isValid_one = 1 := by rfl

theorem IntervalS.toNNRealInterval_add {x y : IntervalS} (hx : x.IsValid) (hy : y.IsValid) :
    IntervalS.toNNRealInterval (x + y) (IntervalS.isValid_add hx hy) =
      x.toNNRealInterval hx + y.toNNRealInterval hy := by rfl

theorem IntervalS.toNNRealInterval_mul {x y : IntervalS} (hx : x.IsValid) (hy : y.IsValid) :
    IntervalS.toNNRealInterval (x * y) (IntervalS.isValid_mul hx hy) =
      x.toNNRealInterval hx * y.toNNRealInterval hy := by rfl

/-- Interval semiring weights (`§5.3`): probabilistic flips get point intervals `[1-p, 1-p]` and
`[p, p]`, while Knightian choices get `[0, 1]`. -/
def intervalWeights (st : CompileState) : SemiringWeights IntervalS :=
  fun u ↦
    match st.probWeights.find? fun p ↦ decide (p.1 = u) with
    | some (_, bias) => (⟨1 - bias, 1 - bias⟩, ⟨bias, bias⟩)
    | none =>
      match st.knightVars.find? fun p ↦ decide (p.2 = u) with
      | some _ => (⟨0, 1⟩, ⟨0, 1⟩)
      | none => (⟨1, 1⟩, ⟨0, 0⟩)

theorem intervalWeights_def (st : CompileState) (u : VarLabel) :
    intervalWeights st u =
      match st.probWeights.find? fun p ↦ decide (p.1 = u) with
      | some (_, bias) => (⟨1 - bias, 1 - bias⟩, ⟨bias, bias⟩)
      | none =>
        match st.knightVars.find? fun p ↦ decide (p.2 = u) with
        | some _ => (⟨0, 1⟩, ⟨0, 1⟩)
        | none => (⟨1, 1⟩, ⟨0, 0⟩) := by rfl

/-- Soundness of conservative interval WMC (`§5.3`): for every valid bias vector
`θ : KnightName → ℝ` and valid probabilistic biases in `st`, the exact real `wmc` is enclosed
by the interval `wmc`. -/
theorem wmc_mem_intervalWMC (st : CompileState)
    (hprob : ∀ p ∈ st.probWeights, 0 ≤ p.2 ∧ p.2 ≤ 1)
    (θ : KnightName → ℝ) (mgr : BDDManager) (b : BDD) :
    (wmc (intervalWeights st) mgr b).IsValid ∧
      (wmc (intervalWeights st) mgr b).Contains (wmc (continuousRealWeights st θ) mgr b) := by
  let wLo : SemiringWeights ℝ :=
    fun u ↦ (IntervalS.loHom (intervalWeights st u).1, IntervalS.loHom (intervalWeights st u).2)
  let wHi : SemiringWeights ℝ :=
    fun u ↦ (IntervalS.hiHom (intervalWeights st u).1, IntervalS.hiHom (intervalWeights st u).2)
  have hlo_eq : (wmc (intervalWeights st) mgr b).lo = wmc wLo mgr b :=
    map_wmc IntervalS.loHom (intervalWeights st) mgr b
  have hhi_eq : (wmc (intervalWeights st) mgr b).hi = wmc wHi mgr b :=
    map_wmc IntervalS.hiHom (intervalWeights st) mgr b
  have hw : ∀ u : VarLabel,
      (0 ≤ (wLo u).1 ∧ 0 ≤ (wLo u).2) ∧
      ((wLo u).1 ≤ (continuousRealWeights st θ u).1 ∧
       (wLo u).2 ≤ (continuousRealWeights st θ u).2) ∧
      ((continuousRealWeights st θ u).1 ≤ (wHi u).1 ∧
       (continuousRealWeights st θ u).2 ≤ (wHi u).2) := by
    intro u
    simp only [wLo, wHi, IntervalS.loHom, IntervalS.hiHom, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk]
    rw [intervalWeights_def, continuousRealWeights_def]
    cases hp : st.probWeights.find? fun p ↦ decide (p.1 = u) with
    | some pb =>
      have ⟨h0, h1⟩ := hprob pb (List.mem_of_find?_eq_some hp)
      exact ⟨⟨by linarith, h0⟩, ⟨le_refl _, le_refl _⟩, ⟨le_refl _, le_refl _⟩⟩
    | none =>
      cases st.knightVars.find? fun p ↦ decide (p.2 = u) with
      | some kv =>
        exact ⟨⟨le_refl 0, le_refl 0⟩,
          ⟨one_sub_clamp01_nonneg _, clamp01_nonneg _⟩,
          ⟨sub_le_self 1 (clamp01_nonneg _), clamp01_le_one _⟩⟩
      | none =>
        exact ⟨⟨zero_le_one, le_refl 0⟩, ⟨le_refl 1, le_refl 0⟩, ⟨le_refl 1, le_refl 0⟩⟩
  have hreal_nonneg : ∀ u : VarLabel,
      0 ≤ (continuousRealWeights st θ u).1 ∧ 0 ≤ (continuousRealWeights st θ u).2 :=
    fun u ↦ ⟨le_trans (hw u).1.1 (hw u).2.1.1, le_trans (hw u).1.2 (hw u).2.1.2⟩
  have hlo_le : wmc wLo mgr b ≤ wmc (continuousRealWeights st θ) mgr b :=
    wmc_mono (fun u ↦ (hw u).1) (fun u ↦ (hw u).2.1) mgr b
  have hhi_le : wmc (continuousRealWeights st θ) mgr b ≤ wmc wHi mgr b :=
    wmc_mono hreal_nonneg (fun u ↦ (hw u).2.2) mgr b
  rw [IntervalS.IsValid, IntervalS.Contains, hlo_eq, hhi_eq]
  exact ⟨⟨wmc_nonneg (fun u ↦ (hw u).1) mgr b, le_trans hlo_le hhi_le⟩, hlo_le, hhi_le⟩

/-- Conservative unnormalized interval mass of event `pred` (`§5.3`). -/
def intervalMassApprox {α : Type} {g : List KnightName}
    (m : Imp g α) (pred : α → Bool) : IntervalS :=
  let (worlds, st) := compile m
  ((worlds.filter fun w ↦ pred w.1).map fun w ↦ wmc (intervalWeights st) st.mgr w.2).sum

theorem intervalMassApprox_def {α : Type} {g : List KnightName}
    (m : Imp g α) (pred : α → Bool) :
    intervalMassApprox m pred =
      let (worlds, st) := compile m
      ((worlds.filter fun w ↦ pred w.1).map fun w ↦ wmc (intervalWeights st) st.mgr w.2).sum := by
  rfl

private lemma intervalSum_encloses_realSum {α : Type} {st : CompileState}
    (hprob : ∀ p ∈ st.probWeights, 0 ≤ p.2 ∧ p.2 ≤ 1)
    (θ : KnightName → ℝ) (ws : List (World α)) :
    let iv : IntervalS := (ws.map fun w ↦ wmc (intervalWeights st) st.mgr w.2).sum
    let r : ℝ := (ws.map fun w ↦ wmc (continuousRealWeights st θ) st.mgr w.2).sum
    0 ≤ r ∧ iv.IsValid ∧ iv.Contains r := by
  induction ws with
  | nil =>
    exact ⟨le_refl 0, IntervalS.isValid_zero, IntervalS.zero_contains⟩
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons]
    have ⟨hval, hcont⟩ := wmc_mem_intervalWMC st hprob θ st.mgr w.2
    have ⟨hr0, hiv, hrc⟩ := ih
    exact ⟨add_nonneg (le_trans hval.1 hcont.1) hr0,
      IntervalS.isValid_add hval hiv, IntervalS.add_contains hcont hrc⟩

/-- Soundness of `intervalMassApprox` (`§5.3`): for every continuous bias vector `θ` (and every
Boolean valuation `v`), the interval mass encloses the exact unnormalized event mass. -/
theorem intervalMassApprox_sound {α : Type} {g : List KnightName}
    (m : Imp g α) (pred : α → Bool) (θ : KnightName → ℝ) :
    let (worlds, st) := compile m
    (intervalMassApprox m pred).IsValid ∧
      (intervalMassApprox m pred).Contains
        ((worlds.filter fun w ↦ pred w.1).map fun w ↦
          wmc (continuousRealWeights st θ) st.mgr w.2).sum := by
  rw [intervalMassApprox_def]
  exact (intervalSum_encloses_realSum (compile_probWeights_mem_Icc m) θ _).2

/-- Denotational soundness corollary for `intervalMassApprox` at any Boolean valuation `v`. -/
theorem intervalMassApprox_sound_valuation {α : Type} {g : List KnightName}
    (m : Imp g α) (pred : α → Bool) (v : KnightValuation) :
    (intervalMassApprox m pred).Contains
      (((weightedOutcomes m v).filter fun p ↦ pred p.1).map Prod.snd).sum := by
  classical
  have hs := (intervalMassApprox_sound m pred (fun n ↦ if v n then 1 else 0)).2
  simp only [continuousRealWeights_bool_eq_inducedRealWeights] at hs
  have hscore := worlds_map_score_compile_eq m v (fun a ↦ if pred a then 1 else 0)
  dsimp only at hscore
  have heq : (((compile m).1.filter fun w ↦ pred w.1).map fun w ↦
        wmc (inducedRealWeights (compile m).2 v) (compile m).2.mgr w.2).sum =
      (((weightedOutcomes m v).filter fun p ↦ pred p.1).map Prod.snd).sum := by
    have h1 : (((compile m).1.filter fun w ↦ pred w.1).map fun w ↦
          wmc (inducedRealWeights (compile m).2 v) (compile m).2.mgr w.2).sum =
        ((compile m).1.map fun w ↦
          wmc (inducedRealWeights (compile m).2 v) (compile m).2.mgr w.2 *
            if pred w.1 then 1 else 0).sum := by
      clear hs hscore
      induction (compile m).1 with
      | nil => simp
      | cons w ws ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases pred w.1 <;> simp [ih]
    have h2 : (((weightedOutcomes m v).filter fun p ↦ pred p.1).map Prod.snd).sum =
        ((weightedOutcomes m v).map fun p ↦ p.2 * if pred p.1 then 1 else 0).sum := by
      clear hs hscore h1
      induction weightedOutcomes m v with
      | nil => simp
      | cons p ps ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases pred p.1 <;> simp [ih]
    rw [h1, h2, hscore]
  rwa [← heq]

/-- Conservative normalized interval probability estimator (`intervalProbabilityApprox`
in `§5.3`). -/
noncomputable def intervalProbabilityApprox {α : Type} {g : List KnightName}
    (m : Imp g α) (pred : α → Bool) : IntervalS :=
  let (worlds, st) := compile m
  let tMass := ((worlds.filter fun w ↦ pred w.1).map fun w ↦
    wmc (intervalWeights st) st.mgr w.2).sum
  let fMass := ((worlds.filter fun w ↦ !(pred w.1)).map fun w ↦
    wmc (intervalWeights st) st.mgr w.2).sum
  let lo := if tMass.lo + fMass.hi = 0 then 0 else tMass.lo / (tMass.lo + fMass.hi)
  let hi := if tMass.hi + fMass.lo = 0 then 0 else tMass.hi / (tMass.hi + fMass.lo)
  ⟨lo, hi⟩

theorem intervalProbabilityApprox_def {α : Type} {g : List KnightName}
    (m : Imp g α) (pred : α → Bool) :
    intervalProbabilityApprox m pred =
      let (worlds, st) := compile m
      let tMass := ((worlds.filter fun w ↦ pred w.1).map fun w ↦
        wmc (intervalWeights st) st.mgr w.2).sum
      let fMass := ((worlds.filter fun w ↦ !(pred w.1)).map fun w ↦
        wmc (intervalWeights st) st.mgr w.2).sum
      let lo := if tMass.lo + fMass.hi = 0 then 0 else tMass.lo / (tMass.lo + fMass.hi)
      let hi := if tMass.hi + fMass.lo = 0 then 0 else tMass.hi / (tMass.hi + fMass.lo)
      ⟨lo, hi⟩ := by rfl

private lemma interval_ratio_valid {tMass fMass : IntervalS}
    (ht : tMass.IsValid) (hf : fMass.IsValid) :
    let lo := if tMass.lo + fMass.hi = 0 then 0 else tMass.lo / (tMass.lo + fMass.hi)
    let hi := if tMass.hi + fMass.lo = 0 then 0 else tMass.hi / (tMass.hi + fMass.lo)
    0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 := by
  dsimp only
  have ht0 := ht.1
  have ht1 := ht.2
  have hf0 := hf.1
  have hf1 := hf.2
  have hlo0 : 0 ≤ (if tMass.lo + fMass.hi = 0 then 0 else tMass.lo / (tMass.lo + fMass.hi)) := by
    split_ifs
    · exact le_refl 0
    · exact div_nonneg ht0 (add_nonneg ht0 (le_trans hf0 hf1))
  have hhi1 : (if tMass.hi + fMass.lo = 0 then 0 else tMass.hi / (tMass.hi + fMass.lo)) ≤ 1 := by
    split_ifs with h
    · exact zero_le_one
    · have hpos : 0 < tMass.hi + fMass.lo :=
        lt_of_le_of_ne (add_nonneg (le_trans ht0 ht1) hf0) (Ne.symm h)
      exact (div_le_one hpos).mpr (le_add_of_nonneg_right hf0)
  have hlohi : (if tMass.lo + fMass.hi = 0 then 0 else tMass.lo / (tMass.lo + fMass.hi)) ≤
      (if tMass.hi + fMass.lo = 0 then 0 else tMass.hi / (tMass.hi + fMass.lo)) := by
    split_ifs with h1 h2 h2
    · exact le_refl 0
    · exact div_nonneg (le_trans ht0 ht1) (add_nonneg (le_trans ht0 ht1) hf0)
    · have ht_hi_zero : tMass.hi = 0 := by linarith
      have ht_lo_zero : tMass.lo = 0 := by linarith
      simp [ht_lo_zero]
    · have hpos1 : 0 < tMass.lo + fMass.hi :=
        lt_of_le_of_ne (add_nonneg ht0 (le_trans hf0 hf1)) (Ne.symm h1)
      have hpos2 : 0 < tMass.hi + fMass.lo :=
        lt_of_le_of_ne (add_nonneg (le_trans ht0 ht1) hf0) (Ne.symm h2)
      rw [div_le_div_iff₀ hpos1 hpos2]
      have hprod : tMass.lo * fMass.lo ≤ tMass.hi * fMass.hi :=
        mul_le_mul ht1 hf1 hf0 (le_trans ht0 ht1)
      nlinarith
  exact ⟨hlo0, hlohi, hhi1⟩

private lemma interval_ratio_contains {tMass fMass : IntervalS}
    (ht : tMass.IsValid) (hf : fMass.IsValid) {t f : ℝ}
    (htc : tMass.Contains t) (hfc : fMass.Contains f) (htf : t + f ≠ 0) :
    let lo := if tMass.lo + fMass.hi = 0 then 0 else tMass.lo / (tMass.lo + fMass.hi)
    let hi := if tMass.hi + fMass.lo = 0 then 0 else tMass.hi / (tMass.hi + fMass.lo)
    lo ≤ t / (t + f) ∧ t / (t + f) ≤ hi := by
  dsimp only
  have ht0 : 0 ≤ t := le_trans ht.1 htc.1
  have hf0 : 0 ≤ f := le_trans hf.1 hfc.1
  have hpos : 0 < t + f := lt_of_le_of_ne (add_nonneg ht0 hf0) (Ne.symm htf)
  constructor
  · split_ifs with h1
    · exact div_nonneg ht0 (le_of_lt hpos)
    · have hpos1 : 0 < tMass.lo + fMass.hi :=
        lt_of_le_of_ne (add_nonneg ht.1 (le_trans hf.1 hf.2)) (Ne.symm h1)
      rw [div_le_div_iff₀ hpos1 hpos]
      have hcross : tMass.lo * f ≤ t * fMass.hi :=
        mul_le_mul htc.1 hfc.2 hf0 ht0
      nlinarith
  · split_ifs with h2
    · have ht_hi_zero : tMass.hi = 0 := by linarith [ht.1, ht.2, hf.1]
      have ht_zero : t = 0 := by linarith [htc.2]
      simp [ht_zero]
    · have hpos2 : 0 < tMass.hi + fMass.lo :=
        lt_of_le_of_ne (add_nonneg (le_trans ht.1 ht.2) hf.1) (Ne.symm h2)
      rw [div_le_div_iff₀ hpos hpos2]
      have hcross : t * fMass.lo ≤ tMass.hi * f :=
        mul_le_mul htc.2 hfc.1 hf.1 (le_trans ht.1 ht.2)
      nlinarith

/-- Soundness of `intervalProbabilityApprox` (`§5.3`): returns a valid interval in `[0, 1]`
enclosing the exact normalized probability for every feasible valuation `v` (even under `observe`).
-/
theorem intervalProbabilityApprox_valid {α : Type} {g : List KnightName}
    (m : Imp g α) (pred : α → Bool) :
    (intervalProbabilityApprox m pred).IsValid ∧
      (intervalProbabilityApprox m pred).hi ≤ 1 := by
  rw [intervalProbabilityApprox_def]
  have h1 := (intervalSum_encloses_realSum (compile_probWeights_mem_Icc m)
    (fun _ ↦ 0) ((compile m).1.filter fun w ↦ pred w.1)).2.1
  have h2 := (intervalSum_encloses_realSum (compile_probWeights_mem_Icc m)
    (fun _ ↦ 0) ((compile m).1.filter fun w ↦ !(pred w.1))).2.1
  have hv := interval_ratio_valid h1 h2
  exact ⟨⟨hv.1, hv.2.1⟩, hv.2.2⟩

/-- Exact per-valuation containment soundness for `intervalProbabilityApprox` (`§5.3`). -/
theorem intervalProbabilityApprox_sound {α : Type} {g : List KnightName}
    (m : Imp g α) (pred : α → Bool) {v : KnightValuation} (hv : totalMassOfImp m v ≠ 0) :
    (intervalProbabilityApprox m pred).Contains
      ((((weightedOutcomes m v).filter fun p ↦ pred p.1).map Prod.snd).sum /
        totalMassOfImp m v) := by
  classical
  rw [intervalProbabilityApprox_def]
  let θ : KnightName → ℝ := fun n ↦ if v n then 1 else 0
  have ht := intervalSum_encloses_realSum (compile_probWeights_mem_Icc m) θ
    ((compile m).1.filter fun w ↦ pred w.1)
  have hf := intervalSum_encloses_realSum (compile_probWeights_mem_Icc m) θ
    ((compile m).1.filter fun w ↦ !(pred w.1))
  have ht_eq : (((compile m).1.filter fun w ↦ pred w.1).map fun w ↦
        wmc (continuousRealWeights (compile m).2 θ) (compile m).2.mgr w.2).sum =
      (((weightedOutcomes m v).filter fun p ↦ pred p.1).map Prod.snd).sum := by
    simp only [θ, continuousRealWeights_bool_eq_inducedRealWeights]
    have hscore := worlds_map_score_compile_eq m v (fun a ↦ if pred a then 1 else 0)
    dsimp only at hscore
    have h1 : (((compile m).1.filter fun w ↦ pred w.1).map fun w ↦
          wmc (inducedRealWeights (compile m).2 v) (compile m).2.mgr w.2).sum =
        ((compile m).1.map fun w ↦
          wmc (inducedRealWeights (compile m).2 v) (compile m).2.mgr w.2 *
            if pred w.1 then 1 else 0).sum := by
      clear ht hf hscore
      induction (compile m).1 with
      | nil => simp
      | cons w ws ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases pred w.1 <;> simp [ih]
    have h2 : (((weightedOutcomes m v).filter fun p ↦ pred p.1).map Prod.snd).sum =
        ((weightedOutcomes m v).map fun p ↦ p.2 * if pred p.1 then 1 else 0).sum := by
      clear ht hf hscore h1
      induction weightedOutcomes m v with
      | nil => simp
      | cons p ps ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases pred p.1 <;> simp [ih]
    rw [h1, h2, hscore]
  have hf_eq : (((compile m).1.filter fun w ↦ !(pred w.1)).map fun w ↦
        wmc (continuousRealWeights (compile m).2 θ) (compile m).2.mgr w.2).sum =
      (((weightedOutcomes m v).filter fun p ↦ !(pred p.1)).map Prod.snd).sum := by
    simp only [θ, continuousRealWeights_bool_eq_inducedRealWeights]
    have hscore := worlds_map_score_compile_eq m v (fun a ↦ if !(pred a) then 1 else 0)
    dsimp only at hscore
    have h1 : (((compile m).1.filter fun w ↦ !(pred w.1)).map fun w ↦
          wmc (inducedRealWeights (compile m).2 v) (compile m).2.mgr w.2).sum =
        ((compile m).1.map fun w ↦
          wmc (inducedRealWeights (compile m).2 v) (compile m).2.mgr w.2 *
            if !(pred w.1) then 1 else 0).sum := by
      clear ht hf hscore ht_eq
      induction (compile m).1 with
      | nil => simp
      | cons w ws ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases pred w.1 <;> simp [ih]
    have h2 : (((weightedOutcomes m v).filter fun p ↦ !(pred p.1)).map Prod.snd).sum =
        ((weightedOutcomes m v).map fun p ↦ p.2 * if !(pred p.1) then 1 else 0).sum := by
      clear ht hf hscore ht_eq h1
      induction weightedOutcomes m v with
      | nil => simp
      | cons p ps ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases pred p.1 <;> simp [ih]
    rw [h1, h2, hscore]
  have hsum_eq : (((weightedOutcomes m v).filter fun p ↦ pred p.1).map Prod.snd).sum +
      (((weightedOutcomes m v).filter fun p ↦ !(pred p.1)).map Prod.snd).sum =
      totalMassOfImp m v := by
    rw [totalMassOfImp_def]
    induction weightedOutcomes m v with
    | nil => simp
    | cons p ps ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases pred p.1 <;> simp <;> linarith
  have hrc := interval_ratio_contains ht.2.1 hf.2.1 ht.2.2 hf.2.2
    (by rw [ht_eq, hf_eq, hsum_eq]; exact hv)
  rw [ht_eq, hf_eq, hsum_eq] at hrc
  exact hrc

private lemma foldl_min_max_encloses {lo hi : ℝ} (xs : List ℝ) (xMin xMax : ℝ)
    (hxMin : lo ≤ xMin) (hxMax : xMax ≤ hi) (hxs : ∀ y ∈ xs, lo ≤ y ∧ y ≤ hi) :
    lo ≤ xs.foldl min xMin ∧ xs.foldl max xMax ≤ hi := by
  induction xs generalizing xMin xMax with
  | nil => exact ⟨hxMin, hxMax⟩
  | cons y ys ih =>
    have hy := hxs y List.mem_cons_self
    exact ih (min xMin y) (max xMax y) (le_min hxMin hy.1) (max_le hxMax hy.2)
      fun z hz ↦ hxs z (List.mem_cons_of_mem y hz)

/-- Outer enclosure theorem (`§5.3`): whenever `m` has at least one feasible valuation,
`intervalProbabilityApprox m pred` encloses the exact credal interval
`intervalProbability m pred`. -/
theorem intervalProbabilityApprox_encloses_intervalProbability {α : Type} {g : List KnightName}
    (m : Imp g α) (pred : α → Bool) (hfeas : ∃ v ∈ allValuations g, totalMassOfImp m v ≠ 0) :
    let approx := intervalProbabilityApprox m pred
    let exact := intervalProbability m pred
    approx.lo ≤ exact.1 ∧ exact.2 ≤ approx.hi := by
  rw [intervalProbability_def]
  have hmem : ∀ v ∈ (allValuations g).filter (fun v ↦ decide (totalMassOfImp m v ≠ 0)),
      (intervalProbabilityApprox m pred).Contains
        ((((weightedOutcomes m v).filter fun p ↦ pred p.1).map Prod.snd).sum /
          totalMassOfImp m v) := by
    intro v hv
    rw [List.mem_filter, decide_eq_true_eq] at hv
    exact intervalProbabilityApprox_sound m pred hv.2
  cases hfilt : (allValuations g).filter (fun v ↦ decide (totalMassOfImp m v ≠ 0)) with
  | nil =>
    rcases hfeas with ⟨v0, hv0_mem, hv0_ne⟩
    have h0_mem : v0 ∈ (allValuations g).filter fun v ↦ decide (totalMassOfImp m v ≠ 0) :=
      List.mem_filter.mpr ⟨hv0_mem, decide_eq_true hv0_ne⟩
    rw [hfilt] at h0_mem
    simp at h0_mem
  | cons v0 vs =>
    simp only [List.map_cons]
    have hv0_mem : v0 ∈ (allValuations g).filter fun v ↦ decide (totalMassOfImp m v ≠ 0) := by
      rw [hfilt]; exact List.mem_cons_self
    have hv0 := hmem v0 hv0_mem
    have hvs : ∀ y ∈ vs.map (fun v ↦ (((weightedOutcomes m v).filter fun p ↦ pred p.1).map
        Prod.snd).sum / totalMassOfImp m v),
        (intervalProbabilityApprox m pred).Contains y := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨vy, hvy, rfl⟩
      have hvy_mem : vy ∈ (allValuations g).filter fun v ↦ decide (totalMassOfImp m v ≠ 0) := by
        rw [hfilt]; exact List.mem_cons_of_mem v0 hvy
      exact hmem vy hvy_mem
    exact foldl_min_max_encloses _ _ _ hv0.1 hv0.2 hvs

/-- Normalized expected score under Knightian valuation `v` (`0` if infeasible). -/
noncomputable def expectedScore {α : Type} {g : List KnightName} (m : Imp g α)
    (v : KnightValuation) (score : α → ℝ) : ℝ :=
  if totalMassOfImp m v = 0 then 0
  else (((weightedOutcomes m v).map fun p ↦ p.2 * score p.1).sum) / totalMassOfImp m v

theorem expectedScore_def {α : Type} {g : List KnightName} (m : Imp g α)
    (v : KnightValuation) (score : α → ℝ) :
    expectedScore m v score =
      if totalMassOfImp m v = 0 then 0
      else (((weightedOutcomes m v).map fun p ↦ p.2 * score p.1).sum) / totalMassOfImp m v := by
  rfl

/-- Conservative interval expectation estimator for unconditioned programs (`§5.3`). -/
noncomputable def intervalExpectationApprox {α : Type} {g : List KnightName}
    (m : Imp g α) (score : α → ℝ) : IntervalS :=
  let (worlds, st) := compile m
  (worlds.map fun w ↦
    let iv := wmc (intervalWeights st) st.mgr w.2
    let c := score w.1
    if 0 ≤ c then ⟨c * iv.lo, c * iv.hi⟩ else ⟨c * iv.hi, c * iv.lo⟩).sum

theorem intervalExpectationApprox_def {α : Type} {g : List KnightName}
    (m : Imp g α) (score : α → ℝ) :
    intervalExpectationApprox m score =
      let (worlds, st) := compile m
      (worlds.map fun w ↦
        let iv := wmc (intervalWeights st) st.mgr w.2
        let c := score w.1
        if 0 ≤ c then ⟨c * iv.lo, c * iv.hi⟩ else ⟨c * iv.hi, c * iv.lo⟩).sum := by rfl

private lemma intervalExpectationApprox_list_sound {α : Type} (st : CompileState)
    (hprob : ∀ p ∈ st.probWeights, 0 ≤ p.2 ∧ p.2 ≤ 1)
    (score : α → ℝ) (θ : KnightName → ℝ) (ws : List (World α)) :
    let iv : IntervalS := (ws.map fun w ↦
      let ivw := wmc (intervalWeights st) st.mgr w.2
      let c := score w.1
      if 0 ≤ c then ⟨c * ivw.lo, c * ivw.hi⟩ else ⟨c * ivw.hi, c * ivw.lo⟩).sum
    iv.lo ≤ iv.hi ∧
      iv.Contains (ws.map fun w ↦ score w.1 * wmc (continuousRealWeights st θ) st.mgr w.2).sum := by
  induction ws with
  | nil =>
    simp only [List.map_nil, List.sum_nil, IntervalS.zero_lo, IntervalS.zero_hi, le_refl, true_and]
    exact IntervalS.zero_contains
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons]
    have ⟨hiv, hcont⟩ := wmc_mem_intervalWMC st hprob θ st.mgr w.2
    have hhead_ord : (if 0 ≤ score w.1
          then ⟨score w.1 * (wmc (intervalWeights st) st.mgr w.2).lo,
                score w.1 * (wmc (intervalWeights st) st.mgr w.2).hi⟩
          else ⟨score w.1 * (wmc (intervalWeights st) st.mgr w.2).hi,
                score w.1 * (wmc (intervalWeights st) st.mgr w.2).lo⟩ : IntervalS).lo ≤
        (if 0 ≤ score w.1
          then ⟨score w.1 * (wmc (intervalWeights st) st.mgr w.2).lo,
                score w.1 * (wmc (intervalWeights st) st.mgr w.2).hi⟩
          else ⟨score w.1 * (wmc (intervalWeights st) st.mgr w.2).hi,
                score w.1 * (wmc (intervalWeights st) st.mgr w.2).lo⟩ : IntervalS).hi := by
      split_ifs with hc
      · exact mul_le_mul_of_nonneg_left hiv.2 hc
      · exact mul_le_mul_of_nonpos_left hiv.2 (le_of_not_ge hc)
    have hhead_cont : IntervalS.Contains
        (if 0 ≤ score w.1
          then ⟨score w.1 * (wmc (intervalWeights st) st.mgr w.2).lo,
                score w.1 * (wmc (intervalWeights st) st.mgr w.2).hi⟩
          else ⟨score w.1 * (wmc (intervalWeights st) st.mgr w.2).hi,
                score w.1 * (wmc (intervalWeights st) st.mgr w.2).lo⟩)
        (score w.1 * wmc (continuousRealWeights st θ) st.mgr w.2) := by
      split_ifs with hc
      · exact ⟨mul_le_mul_of_nonneg_left hcont.1 hc, mul_le_mul_of_nonneg_left hcont.2 hc⟩
      · exact ⟨mul_le_mul_of_nonpos_left hcont.2 (le_of_not_ge hc),
               mul_le_mul_of_nonpos_left hcont.1 (le_of_not_ge hc)⟩
    exact ⟨add_le_add hhead_ord ih.1, IntervalS.add_contains hhead_cont ih.2⟩

/-- Unnormalized expectation enclosure soundness for `intervalExpectationApprox` (`§5.3`). -/
theorem intervalExpectationApprox_unnorm_sound {α : Type} {g : List KnightName}
    (m : Imp g α) (score : α → ℝ) (θ : KnightName → ℝ) :
    let (worlds, st) := compile m
    (intervalExpectationApprox m score).lo ≤ (intervalExpectationApprox m score).hi ∧
      (intervalExpectationApprox m score).Contains
        (worlds.map fun w ↦ score w.1 * wmc (continuousRealWeights st θ) st.mgr w.2).sum := by
  rw [intervalExpectationApprox_def]
  exact intervalExpectationApprox_list_sound (compile m).2 (compile_probWeights_mem_Icc m)
    score θ (compile m).1

/-- Soundness of `intervalExpectationApprox` (`§5.3`) for any unconditioned valuation
(`totalMassOfImp m v = 1`). -/
theorem intervalExpectationApprox_sound {α : Type} {g : List KnightName}
    (m : Imp g α) (score : α → ℝ) {v : KnightValuation} (htot : totalMassOfImp m v = 1) :
    (intervalExpectationApprox m score).Contains (expectedScore m v score) := by
  have h := (intervalExpectationApprox_unnorm_sound m score (fun n ↦ if v n then 1 else 0)).2
  rw [continuousRealWeights_bool_eq_inducedRealWeights] at h
  have hscore := worlds_map_score_compile_eq m v score
  dsimp only at hscore
  have hcom : ((compile m).1.map fun w ↦
        score w.1 * wmc (inducedRealWeights (compile m).2 v) (compile m).2.mgr w.2).sum =
      ((weightedOutcomes m v).map fun p ↦ p.2 * score p.1).sum := by
    simpa [mul_comm] using hscore
  rw [hcom] at h
  simpa [expectedScore_def, htot] using h

/-- Credal-set soundness for `intervalExpectationApprox` (`§5.3`): for unconditioned models on a
finite outcome type, every distribution `p ∈ credalSet m` has expected score inside
`intervalExpectationApprox m score`. -/
theorem intervalExpectationApprox_credalSet_sound {α : Type} [Fintype α] [DecidableEq α]
    {g : List KnightName} (m : Imp g α) (score : α → ℝ)
    (htot : ∀ v : KnightValuation, totalMassOfImp m v = 1)
    {p : α → ℝ} (hp : p ∈ credalSet m) :
    (intervalExpectationApprox m score).Contains (∑ a : α, p a * score a) := by
  let iv := intervalExpectationApprox m score
  have hsub : { q : α → ℝ | ∃ v : KnightValuation,
      totalMassOfImp m v ≠ 0 ∧ q = condProbOfImp m v } ⊆
      { q : α → ℝ | iv.Contains (∑ a : α, q a * score a) } := by
    rintro q ⟨v, _, rfl⟩
    have hv1 := htot v
    have hcont := intervalExpectationApprox_sound m score hv1
    have hsum_eq : (∑ a : α, condProbOfImp m v a * score a) = expectedScore m v score := by
      simp only [condProbOfImp_def, expectedScore_def, hv1, one_ne_zero, ↓reduceIte, div_one]
      have hg := sum_map_mul_eq_finset (weightedOutcomes m v) score (S := Finset.univ)
        fun _ _ ↦ Finset.mem_univ _
      rw [hg]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [massOfImp_def]
    change iv.Contains (∑ a : α, condProbOfImp m v a * score a)
    rwa [hsum_eq]
  have hconv : Convex ℝ { q : α → ℝ | iv.Contains (∑ a : α, q a * score a) } := by
    intro x hx y hy a b ha hb hab
    have hsum : (∑ c : α, (a * x c + b * y c) * score c) =
        a * (∑ c : α, x c * score c) + b * (∑ c : α, y c * score c) := by
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    change iv.lo ≤ (∑ c : α, (a • x + b • y) c * score c) ∧
      (∑ c : α, (a • x + b • y) c * score c) ≤ iv.hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    constructor
    · calc iv.lo = a * iv.lo + b * iv.lo := by linear_combination -iv.lo * hab
        _ ≤ a * (∑ c : α, x c * score c) + b * (∑ c : α, y c * score c) :=
          add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
    · calc a * (∑ c : α, x c * score c) + b * (∑ c : α, y c * score c)
          ≤ a * iv.hi + b * iv.hi :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
        _ = iv.hi := by linear_combination iv.hi * hab
  rw [mem_credalSet_iff] at hp
  exact convexHull_min hsub hconv hp

/-- Conservative marginal probability bounds for each distinct outcome in `compile m`
(`marginalApprox` in `§5.3`). -/
noncomputable def marginalApprox {α : Type} [DecidableEq α] {g : List KnightName}
    (m : Imp g α) : List (α × ℝ × ℝ) :=
  let (worlds, _) := compile m
  ((worlds.map Prod.fst).eraseDups).map fun a ↦
    let iv := intervalProbabilityApprox m (fun x ↦ decide (x = a))
    (a, iv.lo, iv.hi)

theorem marginalApprox_def {α : Type} [DecidableEq α] {g : List KnightName}
    (m : Imp g α) :
    marginalApprox m =
      let (worlds, _) := compile m
      ((worlds.map Prod.fst).eraseDups).map fun a ↦
        let iv := intervalProbabilityApprox m (fun x ↦ decide (x = a))
        (a, iv.lo, iv.hi) := by rfl

/-- Soundness of `marginalApprox` (`§5.3`): every emitted interval `(a, lo, hi)` encloses
`condProbOfImp m v a` for every feasible valuation `v`. -/
theorem marginalApprox_sound {α : Type} [DecidableEq α] {g : List KnightName}
    (m : Imp g α) {a : α} {lo hi : ℝ} (hmem : (a, lo, hi) ∈ marginalApprox m)
    {v : KnightValuation} (hv : totalMassOfImp m v ≠ 0) :
    lo ≤ condProbOfImp m v a ∧ condProbOfImp m v a ≤ hi := by
  rw [marginalApprox_def] at hmem
  rcases List.mem_map.mp hmem with ⟨a', _, heq⟩
  injection heq with ha hrest
  subst ha
  injection hrest with hlo hhi
  subst hlo; subst hhi
  have hs := intervalProbabilityApprox_sound m (fun x ↦ decide (x = a')) hv
  rw [IntervalS.Contains] at hs
  simpa [condProbOfImp_def, massOfImp_def, hv] using hs

end Papers.arxiv_2607_20801
