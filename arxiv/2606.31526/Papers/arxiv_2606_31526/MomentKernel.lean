module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Ayala, "The number of labeled
   partial orders and topologies on 19 points", arXiv:2606.31526 (v1),
   https://arxiv.org/abs/2606.31526v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31526.Defs
public import Papers.arxiv_2606_31526.FastZeta
public import Papers.arxiv_2606_31526.InsertionHarvest
public import Papers.arxiv_2606_31526.ModularCRT
public import PaperLib.Order.Extension.LinearExtension

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2606_31526.AlexandrovStirling
import Papers.arxiv_2606_31526.ErneStege

/-!
# Single-Pass Moment-Transfer Kernel, Algorithm 1, and Validation (`arXiv:2606.31526v1`)

Formalizes the binomial collapse (`eq:collapse`), Proposition 1 (`prop:kernel`), Algorithm 1
(`alg:kernel`) with shard-partition additivity and CRT recovery, quadratic chain insertion
count (`d(d + 1) / 2`), structural validation checks (lower anchors `G(16, 0) = P(16)`, weight
checksum modulo `crtPrime`, `P(n) ≤ T(n)`, and `N = 17, 18` Erné–Stege reductions), and
concrete diagram witnesses for Figures 2, 4, and 5 of Rafael Ayala's *"The number of labeled
partial orders and topologies on 19 points"* (`arXiv:2606.31526v1`).

## Main declarations

- `cSupMoment`, `sum_below_bStar_pow_eq_collapse`, `insertionMomentSum_eq_binomial_collapse`:
  binomial collapse (`eq:collapse`) decoupling `cSub J` and `cSup D`.
- `KernelState`, `runMomentKernel`, `kernelMomentSweep`, `kernelMomentSweep_eq_insertionMomentSum`,
  `prop_moment_transfer_kernel`, `prop_moment_transfer_kernel_le_mul`: Proposition 1
  (`prop:kernel`), exact single-pass execution over four `d`-word buffers with executed operation
  bounds for all finite `Q` and `K : ℕ` (`≤ 18 d m K` when `1 ≤ K ≤ m`).
- `shardResidue`, `algKernelResidue`, `algKernelResidue_modEq`, `sum_shardResidue_modEq`,
  `crtReconstruct_algKernelResidue_eq`: Algorithm 1 (`alg:kernel`) shard additivity and exact
  CRT moment reconstruction.
- `card_admissibleInsertion_linearOrder`: quadratic `d(d + 1) / 2` insertion count on chains.
- `posetCount_le_topologyCount`, `posetCount_17_erneStege`, `posetCount_18_erneStege`,
  `moment_sixteen_zero`, `sum_posetClass_classWeight_modEq`: validation anchors (`Section 3.2`).
- `fig_insertion_two_chain_witness`, `fig_bstar_four_point_witness`,
  `fig_idealzeta_three_point_witness`: concrete witnesses for Figures 2, 4, and 5.

## Source correspondence

- `p19.tex`, Sections 2.1, 2.2, 2.3, 3.1, and 3.2 (`eq:collapse`,
  `prop:kernel`, `alg:kernel`, `fig:insertion`, `fig:bstar`, `fig:idealzeta`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_31526

public section

open scoped Papers.arxiv_2606_31526

/-! ### Higher Moments `M_j` and Binomial Collapse (`eq:collapse`) -/

section BinomialCollapse

/-- The `j`-th moment `M_j(X) = DownZeta(cSup^j)(X) = ∑_{D ≤ X} cSup(D)^j`. -/
noncomputable def cSupMoment {Q : Type*} [PartialOrder Q] [Finite Q]
    (j : ℕ) (X : LowerSet Q) : ℕ :=
  downZeta (fun D : LowerSet Q => cSup D ^ j) X

theorem cSupMoment_def {Q : Type*} [PartialOrder Q] [Finite Q] (j : ℕ) (X : LowerSet Q) :
    cSupMoment j X = downZeta (fun D : LowerSet Q => cSup D ^ j) X := by
  rfl

/-- `M_0 = DownZeta(1) = cSub`. -/
@[simp]
theorem cSupMoment_zero {Q : Type*} [PartialOrder Q] [Finite Q] (X : LowerSet Q) :
    cSupMoment 0 X = cSub X := by
  simp only [cSupMoment_def, pow_zero]
  exact downZeta_ones_eq_cSub X

private lemma sum_below_bStar_pow_eq_collapse_sum {Q : Type*} [PartialOrder Q] [Finite Q]
    (J : LowerSet Q) (k : ℕ) [Fintype { D : LowerSet Q // D ≤ bStar Q J }] :
    ∑ D : { D : LowerSet Q // D ≤ bStar Q J }, (cSub J + cSup D.1) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        k.choose j * cSub J ^ (k - j) * cSupMoment j (bStar Q J) := by
  classical
  let _ : Fintype (LowerSet Q) := instFintypeLowerSet Q
  let s : Finset (LowerSet Q) := Finset.univ.filter (· ≤ bStar Q J)
  let eqv : { D : LowerSet Q // D ≤ bStar Q J } ≃ s :=
    { toFun := fun D => ⟨D.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.2⟩⟩
      invFun := fun D => ⟨D.1, (Finset.mem_filter.mp D.2).2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [Fintype.sum_equiv eqv
    (fun D : { D : LowerSet Q // D ≤ bStar Q J } => (cSub J + cSup D.1) ^ k)
    (fun D : s => (cSub J + cSup D.1) ^ k) (fun _ => rfl),
    Finset.sum_coe_sort s (fun D => (cSub J + cSup D) ^ k)]
  have hexp : ∀ D : LowerSet Q, (cSub J + cSup D) ^ k =
      ∑ j ∈ Finset.range (k + 1), k.choose j * cSub J ^ (k - j) * cSup D ^ j := fun D => by
    rw [add_comm (cSub J) (cSup D), add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.cast_id]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, cSupMoment_def, downZeta_eq_sum Q]

/-- Binomial collapse (`eq:collapse`): summing `(cSub J + cSup D)^k` over `D ≤ bStar Q J`
decouples into `∑ j ≤ k, choose k j * cSub J ^ (k - j) * M_j(bStar Q J)`. -/
theorem sum_below_bStar_pow_eq_collapse {Q : Type*} [PartialOrder Q] [Finite Q]
    (J : LowerSet Q) (k : ℕ) :
    ∑ᶠ D : { D : LowerSet Q // D ≤ bStar Q J }, (cSub J + cSup D.1) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        k.choose j * cSub J ^ (k - j) * cSupMoment j (bStar Q J) := by
  let _ : Finite (LowerSet Q) := instFiniteLowerSet Q
  let _ : Finite { D : LowerSet Q // D ≤ bStar Q J } := Subtype.finite
  let _ : Fintype { D : LowerSet Q // D ≤ bStar Q J } := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  exact sum_below_bStar_pow_eq_collapse_sum J k

/-- Per-parent insertion moment identity (`prop:kernel`, via `eq:collapse`):
`S_k(Q) = ∑ J ∈ LowerSet Q, ∑ j ≤ k, choose k j * cSub J ^ (k - j) * cSupMoment j (bStar Q J)`. -/
theorem insertionMomentSum_eq_binomial_collapse {Q : Type*} [PartialOrder Q] [Finite Q]
    (k : ℕ) :
    insertionMomentSum Q k =
      ∑ J : LowerSet Q,
        ∑ j ∈ Finset.range (k + 1),
          k.choose j * cSub J ^ (k - j) * cSupMoment j (bStar Q J) := by
  classical
  let _ : Fintype (LowerSet Q) := instFintypeLowerSet Q
  let _ : ∀ J : LowerSet Q, Fintype { D : LowerSet Q // D ≤ bStar Q J } :=
    fun J => Fintype.ofFinite _
  rw [insertionMomentSum_eq_sum_cSub_cSup]
  rw [Fintype.sum_equiv (admissibleInsertionEquiv Q)
    (fun ins : AdmissibleInsertion Q => (cSub ins.above.compl + cSup ins.below) ^ k)
    (fun p => (cSub p.1 + cSup p.2.1) ^ k) (fun ins => by simp)]
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun J _ => sum_below_bStar_pow_eq_collapse_sum J k

end BinomialCollapse

/-! ### Proposition 1 (`prop:kernel`) and Algorithm 1 (`alg:kernel`) -/

section KernelAndAlgorithm

/-- Chosen linear extension of a finite poset `Q`. -/
noncomputable def chosenLinearExtension (Q : Type*) [PartialOrder Q] [Fintype Q] :
    { e : Fin (Fintype.card Q) ≃ Q // e.IsLinearExtension } :=
  let h := Equiv.exists_isLinearExtension Q
  ⟨h.choose, h.choose_spec⟩

/-- Chosen linear extension of the ideal lattice `LowerSet Q`. -/
noncomputable def chosenIdealLinearExtension (Q : Type*) [PartialOrder Q] [Finite Q] :
    { E : Fin (idealCount Q) ≃ LowerSet Q // E.IsLinearExtension } :=
  let _ : Fintype (LowerSet Q) := instFintypeLowerSet Q
  let h := Equiv.exists_isLinearExtension (LowerSet Q)
  ⟨(finCongr (idealCount_eq_card Q)).trans h.choose, fun _ _ hij =>
    Fin.le_def.mpr (by simpa using Fin.le_def.mp (h.choose_spec hij))⟩

/-- Execution state of the single-pass moment-transfer kernel (`prop:kernel`, `alg:kernel`),
holding four `d`-word working arrays (`0`: `B*` indices, `1`: `cSup`, `2`: `cSub`, `3`: active
moment array `M_j`), the `K + 1` output accumulators `acc`, and executed operation count `ops`. -/
structure KernelState (d K : ℕ) where
  /-- Four `d`-word working buffers (`B*` indices, `cSup`, `cSub`, and active `M_j`). -/
  working : Fin 4 → Fin d → ℕ
  /-- Output accumulators for moments `S_0(Q), ..., S_K(Q)`. -/
  acc : Fin (K + 1) → ℕ
  /-- Total executed scalar operations (sweeps, powers, and binomial combines). -/
  ops : ℕ

private def powBufWithOps {d : ℕ} (base : Fin d → ℕ) : ℕ → (Fin d → ℕ) × ℕ
  | 0 => (fun _ => 1, 0)
  | j + 1 =>
    let prev := powBufWithOps base j
    (fun idx => prev.1 idx * base idx, prev.2 + d)

private lemma powBufWithOps_fst {d : ℕ} (base : Fin d → ℕ) (j : ℕ) (idx : Fin d) :
    (powBufWithOps base j).1 idx = base idx ^ j := by
  induction j with
  | zero => simp [powBufWithOps]
  | succ j ih => simp [powBufWithOps, ih, pow_succ]

private lemma powBufWithOps_snd {d : ℕ} (base : Fin d → ℕ) (j : ℕ) :
    (powBufWithOps base j).2 = j * d := by
  induction j with
  | zero => simp [powBufWithOps]
  | succ j ih =>
    simp only [powBufWithOps, ih]
    ring

private def combineKLoop (j cSubJ mB K : ℕ) (r : ℕ) (acc : Fin (K + 1) → ℕ)
    (cSubPow ops : ℕ) : (Fin (K + 1) → ℕ) × ℕ × ℕ :=
  match r with
  | 0 => (acc, cSubPow, ops)
  | r + 1 =>
    let prev := combineKLoop j cSubJ mB K r acc cSubPow ops
    if hr : j + r ≤ K then
      let k : Fin (K + 1) := ⟨j + r, Nat.lt_succ_of_le hr⟩
      (Function.update prev.1 k (prev.1 k + (j + r).choose j * prev.2.1 * mB),
        prev.2.1 * cSubJ, prev.2.2 + 4)
    else prev

private lemma combineKLoop_cSubPow (j cSubJ mB K : ℕ) (acc : Fin (K + 1) → ℕ) (ops : ℕ) :
    ∀ r : ℕ, j + r ≤ K + 1 → (combineKLoop j cSubJ mB K r acc 1 ops).2.1 = cSubJ ^ r
  | 0, _ => by simp [combineKLoop]
  | r + 1, hr => by
    have hr' : j + r ≤ K := by omega
    have ih := combineKLoop_cSubPow j cSubJ mB K acc ops r (by omega)
    simp only [combineKLoop, hr', ↓reduceDIte, ih, pow_succ]

private lemma combineKLoop_acc (j cSubJ mB K : ℕ) (acc : Fin (K + 1) → ℕ) (ops : ℕ) :
    ∀ (r : ℕ) (k : Fin (K + 1)),
      (combineKLoop j cSubJ mB K r acc 1 ops).1 k =
        acc k + if j ≤ k.1 ∧ k.1 < j + r then k.1.choose j * cSubJ ^ (k.1 - j) * mB else 0
  | 0, k => by simp [combineKLoop]
  | r + 1, k => by
    have ih := combineKLoop_acc j cSubJ mB K acc ops r k
    dsimp only [combineKLoop]
    by_cases hr : j + r ≤ K
    · rw [dite_eq_left hr]
      dsimp only
      let k₀ : Fin (K + 1) := ⟨j + r, Nat.lt_succ_of_le hr⟩
      by_cases hk : k = k₀
      · subst hk
        have hpow := combineKLoop_cSubPow j cSubJ mB K acc ops r (by omega)
        change Function.update (combineKLoop j cSubJ mB K r acc 1 ops).1 k₀ _ k₀ = _
        rw [Function.update_self, ih, hpow]
        have hlt_t : j ≤ (k₀ : ℕ) ∧ (k₀ : ℕ) < j + (r + 1) := by dsimp [k₀]; omega
        have hsub : (k₀ : ℕ) - j = r := by dsimp [k₀]; omega
        simp [k₀, hlt_t, hsub]
      · change Function.update (combineKLoop j cSubJ mB K r acc 1 ops).1 k₀ _ k = _
        rw [Function.update_of_ne hk, ih]
        have hne : k.1 ≠ j + r := fun h => hk (Fin.ext h)
        by_cases hcond : j ≤ k.1 ∧ k.1 < j + r
        · have hcond' : j ≤ k.1 ∧ k.1 < j + (r + 1) := ⟨hcond.1, by omega⟩
          rw [ite_eq_left hcond, ite_eq_left hcond']
        · have hcond' : ¬ (j ≤ k.1 ∧ k.1 < j + (r + 1)) := by omega
          rw [ite_eq_right hcond, ite_eq_right hcond']
    · rw [dite_eq_right hr, ih]
      have hklt : k.1 < K + 1 := k.isLt
      have hiff : (j ≤ k.1 ∧ k.1 < j + (r + 1)) ↔ (j ≤ k.1 ∧ k.1 < j + r) := by omega
      simp only [hiff]

private lemma combineKLoop_ops (j cSubJ mB K : ℕ) (acc : Fin (K + 1) → ℕ) (cSubPow ops : ℕ) :
    ∀ r : ℕ, (combineKLoop j cSubJ mB K r acc cSubPow ops).2.2 ≤ ops + 4 * r
  | 0 => by simp [combineKLoop]
  | r + 1 => by
    have ih := combineKLoop_ops j cSubJ mB K acc cSubPow ops r
    dsimp only [combineKLoop]
    by_cases hr : j + r ≤ K
    · rw [dite_eq_left hr]
      dsimp only
      omega
    · rw [dite_eq_right hr]
      omega

private def combineJLoop {d K : ℕ} (j : ℕ) (bIdx : Fin d → Fin d)
    (cSubBuf mBuf : Fin d → ℕ) (r : ℕ) (acc : Fin (K + 1) → ℕ) (ops : ℕ) :
    (Fin (K + 1) → ℕ) × ℕ :=
  match r with
  | 0 => (acc, ops)
  | r + 1 =>
    let prev := combineJLoop j bIdx cSubBuf mBuf r acc ops
    if hr : r < d then
      let J : Fin d := ⟨r, hr⟩
      let res := combineKLoop j (cSubBuf J) (mBuf (bIdx J)) K (K + 1 - j) prev.1 1 prev.2
      (res.1, res.2.2)
    else prev

private lemma combineJLoop_acc {d K : ℕ} (j : ℕ) (bIdx : Fin d → Fin d)
    (cSubBuf mBuf : Fin d → ℕ) (acc : Fin (K + 1) → ℕ) (ops : ℕ) :
    ∀ (r : ℕ) (k : Fin (K + 1)),
      (combineJLoop j bIdx cSubBuf mBuf r acc ops).1 k =
        acc k + if j ≤ k.1 then
          ∑ J ∈ Finset.univ.filter (fun J : Fin d => (J : ℕ) < r),
            k.1.choose j * cSubBuf J ^ (k.1 - j) * mBuf (bIdx J)
        else 0
  | 0, k => by simp [combineJLoop]
  | r + 1, k => by
    have ih := combineJLoop_acc j bIdx cSubBuf mBuf acc ops r k
    dsimp only [combineJLoop]
    by_cases hr : r < d
    · rw [dite_eq_left hr]
      dsimp only
      let J₀ : Fin d := ⟨r, hr⟩
      rw [combineKLoop_acc, ih]
      have hfilt : (Finset.univ.filter fun J : Fin d => (J : ℕ) < r + 1) =
          insert J₀ (Finset.univ.filter fun J : Fin d => (J : ℕ) < r) := by
        ext J
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, J₀]
        omega
      have hnot : J₀ ∉ Finset.univ.filter (fun J : Fin d => (J : ℕ) < r) := by
        simp [J₀]
      by_cases hjk : j ≤ k.1
      · have hklt : k.1 < j + (K + 1 - j) := by omega
        simp only [hjk, hklt, and_self, ↓reduceIte, hfilt, Finset.sum_insert hnot]
        dsimp [J₀]
        ring
      · simp only [hjk, false_and, ↓reduceIte, add_zero]
    · rw [dite_eq_right hr, ih]
      have hfilt : (Finset.univ.filter fun J : Fin d => (J : ℕ) < r + 1) =
          Finset.univ.filter fun J : Fin d => (J : ℕ) < r := by
        ext J
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hJd : (J : ℕ) < d := J.isLt
        omega
      rw [hfilt]

private lemma combineJLoop_ops {d K : ℕ} (j : ℕ) (bIdx : Fin d → Fin d)
    (cSubBuf mBuf : Fin d → ℕ) (acc : Fin (K + 1) → ℕ) (ops : ℕ) :
    ∀ r : ℕ, (combineJLoop j bIdx cSubBuf mBuf r acc ops).2 ≤ ops + 4 * r * (K + 1 - j)
  | 0 => by simp [combineJLoop]
  | r + 1 => by
    have ih := combineJLoop_ops j bIdx cSubBuf mBuf acc ops r
    dsimp only [combineJLoop]
    by_cases hr : r < d
    · rw [dite_eq_left hr]
      dsimp only
      have hk := combineKLoop_ops j (cSubBuf ⟨r, hr⟩) (mBuf (bIdx ⟨r, hr⟩)) K
        (combineJLoop j bIdx cSubBuf mBuf r acc ops).1 1
        (combineJLoop j bIdx cSubBuf mBuf r acc ops).2 (K + 1 - j)
      have hmul : 4 * r * (K + 1 - j) + 4 * (K + 1 - j) = 4 * (r + 1) * (K + 1 - j) := by ring
      omega
    · rw [dite_eq_right hr]
      have hle : 4 * r * (K + 1 - j) ≤ 4 * (r + 1) * (K + 1 - j) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.le_succ r))
      omega

private noncomputable def momentKernelLoop (Q : Type*) [PartialOrder Q] [Fintype Q]
    (e : Fin (Fintype.card Q) ≃ Q) (E : Fin (idealCount Q) ≃ LowerSet Q)
    (K : ℕ) (bIdx : Fin (idealCount Q) → Fin (idealCount Q)) :
    ℕ → KernelState (idealCount Q) K
  | 0 =>
    let upRes := inPlaceUpSweepWithOps e E (fun _ => (1 : ℕ))
    { working := fun s => match s with
        | 0 => fun idx => (bIdx idx).1
        | 1 => upRes.1
        | 2 => fun _ => 0
        | 3 => fun _ => 0
      acc := fun _ => 0
      ops := upRes.2 }
  | j + 1 =>
    let prev := momentKernelLoop Q e E K bIdx j
    if _ : j ≤ K then
      let fillRes := powBufWithOps (prev.working 1) j
      let downRes := inPlaceDownSweepWithOps e E fillRes.1
      let cSubBuf := if j = 0 then downRes.1 else prev.working 2
      let combRes := combineJLoop j bIdx cSubBuf downRes.1 (idealCount Q) prev.acc
        (prev.ops + fillRes.2 + downRes.2)
      { working := fun s => match s with
          | 0 => prev.working 0
          | 1 => prev.working 1
          | 2 => cSubBuf
          | 3 => downRes.1
        acc := combRes.1
        ops := combRes.2 }
    else prev

/-- Single-pass moment-transfer kernel (`prop:kernel`, `alg:kernel`): executes one
`inPlaceUpSweep` and `K + 1` `inPlaceDownSweep` passes along linear extensions of `Q` and
`LowerSet Q` over four `d`-word buffers (`KernelState (idealCount Q) K`), computing
`(S_0(Q), ..., S_K(Q))` without enumerating insertions or constructing child posets. -/
noncomputable def runMomentKernel (Q : Type*) [PartialOrder Q] [Fintype Q] (K : ℕ) :
    KernelState (idealCount Q) K :=
  let e := (chosenLinearExtension Q).1
  let E := (chosenIdealLinearExtension Q).1
  let bIdx : Fin (idealCount Q) → Fin (idealCount Q) := fun idx => E.symm (bStar Q (E idx))
  momentKernelLoop Q e E K bIdx (K + 1)

private lemma momentKernelLoop_spec (Q : Type*) [PartialOrder Q] [Fintype Q]
    (e : Fin (Fintype.card Q) ≃ Q) (he : e.IsLinearExtension)
    (E : Fin (idealCount Q) ≃ LowerSet Q) (hE : E.IsLinearExtension)
    (K : ℕ) (bIdx : Fin (idealCount Q) → Fin (idealCount Q)) :
    ∀ t : ℕ, t ≤ K + 1 →
      (∀ idx : Fin (idealCount Q), (momentKernelLoop Q e E K bIdx t).working 0 idx = (bIdx idx).1) ∧
      (∀ idx : Fin (idealCount Q), (momentKernelLoop Q e E K bIdx t).working 1 idx = cSup (E idx)) ∧
      (1 ≤ t → ∀ idx : Fin (idealCount Q),
        (momentKernelLoop Q e E K bIdx t).working 2 idx = cSub (E idx)) ∧
      (1 ≤ t → ∀ idx : Fin (idealCount Q),
        (momentKernelLoop Q e E K bIdx t).working 3 idx = cSupMoment (t - 1) (E idx)) ∧
      (∀ k : Fin (K + 1),
        (momentKernelLoop Q e E K bIdx t).acc k =
          ∑ j ∈ Finset.range (min t (k.1 + 1)),
            ∑ J : Fin (idealCount Q),
              k.1.choose j * cSub (E J) ^ (k.1 - j) * cSupMoment j (E (bIdx J))) ∧
      (momentKernelLoop Q e E K bIdx t).ops ≤
        idealCount Q * Fintype.card Q +
          ∑ j ∈ Finset.range t,
            (j * idealCount Q + idealCount Q * Fintype.card Q +
              4 * idealCount Q * (K + 1 - j))
  | 0, _ => by
    refine ⟨fun _ => rfl, fun idx => ?_, fun h => by omega, fun h => by omega,
      fun k => by simp [momentKernelLoop], ?_⟩
    · dsimp only [momentKernelLoop]
      have hup := inPlaceUpSweepWithOps_fst_eq_upZeta he hE (fun _ => (1 : ℕ)) idx
      simpa [Function.comp_def, upZeta_ones_eq_cSup] using hup
    · dsimp only [momentKernelLoop]
      simpa using inPlaceUpSweepWithOps_snd_le e E (fun _ => (1 : ℕ))
  | j + 1, ht => by
    have hj : j ≤ K := by omega
    obtain ⟨ih0, ih1, ih2, _, ihAcc, ihOps⟩ := momentKernelLoop_spec Q e he E hE K bIdx j (by omega)
    dsimp only [momentKernelLoop]
    rw [dite_eq_left hj]
    have hfill : ∀ idx : Fin (idealCount Q),
        (powBufWithOps ((momentKernelLoop Q e E K bIdx j).working 1) j).1 idx =
          cSup (E idx) ^ j := fun idx => by
      rw [powBufWithOps_fst, ih1 idx]
    have hdown : ∀ idx : Fin (idealCount Q),
        (inPlaceDownSweepWithOps e E
          (powBufWithOps ((momentKernelLoop Q e E K bIdx j).working 1) j).1).1 idx =
          cSupMoment j (E idx) := fun idx => by
      have hfun : (powBufWithOps ((momentKernelLoop Q e E K bIdx j).working 1) j).1 =
          (fun D => cSup D ^ j) ∘ E := funext hfill
      rw [hfun, inPlaceDownSweepWithOps_fst_eq_downZeta he hE]
      rfl
    have hcSub : ∀ idx : Fin (idealCount Q),
        (if j = 0 then
          (inPlaceDownSweepWithOps e E
            (powBufWithOps ((momentKernelLoop Q e E K bIdx j).working 1) j).1).1
        else (momentKernelLoop Q e E K bIdx j).working 2) idx = cSub (E idx) := fun idx => by
      split_ifs with hj0
      · subst hj0
        simpa using hdown idx
      · exact ih2 (by omega) idx
    refine ⟨fun idx => ih0 idx, fun idx => ih1 idx, fun _ idx => hcSub idx,
      fun _ idx => by simpa using hdown idx, fun k => ?_, ?_⟩
    · dsimp only
      rw [combineJLoop_acc, ihAcc k]
      have hfilt : (Finset.univ.filter fun J : Fin (idealCount Q) => (J : ℕ) < idealCount Q) =
          Finset.univ := by
        ext J
        simp
      rw [hfilt]
      by_cases hjk : j ≤ k.1
      · have hmin1 : min (j + 1) (k.1 + 1) = j + 1 := Nat.min_eq_left (by omega)
        have hmin0 : min j (k.1 + 1) = j := Nat.min_eq_left (by omega)
        rw [ite_eq_left hjk, hmin1, hmin0, Finset.sum_range_succ]
        congr 1
        exact Finset.sum_congr rfl fun J _ => by
          rw [hcSub J, hdown (bIdx J)]
      · have hmin1 : min (j + 1) (k.1 + 1) = k.1 + 1 := Nat.min_eq_right (by omega)
        have hmin0 : min j (k.1 + 1) = k.1 + 1 := Nat.min_eq_right (by omega)
        rw [ite_eq_right hjk, hmin1, hmin0, add_zero]
    · dsimp only
      have hcomb := combineJLoop_ops j bIdx
        (if j = 0 then
          (inPlaceDownSweepWithOps e E
            (powBufWithOps ((momentKernelLoop Q e E K bIdx j).working 1) j).1).1
        else (momentKernelLoop Q e E K bIdx j).working 2)
        (inPlaceDownSweepWithOps e E
          (powBufWithOps ((momentKernelLoop Q e E K bIdx j).working 1) j).1).1
        (momentKernelLoop Q e E K bIdx j).acc
        ((momentKernelLoop Q e E K bIdx j).ops +
          (powBufWithOps ((momentKernelLoop Q e E K bIdx j).working 1) j).2 +
          (inPlaceDownSweepWithOps e E
            (powBufWithOps ((momentKernelLoop Q e E K bIdx j).working 1) j).1).2)
        (idealCount Q)
      have hfill_ops := powBufWithOps_snd ((momentKernelLoop Q e E K bIdx j).working 1) j
      have hdown_ops := inPlaceDownSweepWithOps_snd_le e E
        (powBufWithOps ((momentKernelLoop Q e E K bIdx j).working 1) j).1
      rw [Finset.sum_range_succ]
      omega

/-- Scalar moment-transfer kernel output `S_k(Q)` from `runMomentKernel Q K`. -/
noncomputable def kernelMomentSweep (Q : Type*) [PartialOrder Q] [Fintype Q] (K : ℕ)
    (k : Fin (K + 1)) : ℕ :=
  (runMomentKernel Q K).acc k

theorem kernelMomentSweep_def (Q : Type*) [PartialOrder Q] [Fintype Q] (K : ℕ)
    (k : Fin (K + 1)) :
    kernelMomentSweep Q K k = (runMomentKernel Q K).acc k := by
  rfl

/-- Exact correctness of the single-pass array kernel:
`(runMomentKernel Q K).acc k = insertionMomentSum Q k.1` for all finite `Q`, all `K : ℕ`,
and all `k : Fin (K + 1)`. -/
theorem kernelMomentSweep_eq_insertionMomentSum (Q : Type*) [PartialOrder Q] [Fintype Q]
    (K : ℕ) (k : Fin (K + 1)) :
    kernelMomentSweep Q K k = insertionMomentSum Q k.1 := by
  classical
  let _ : Fintype (LowerSet Q) := instFintypeLowerSet Q
  let e := (chosenLinearExtension Q).1
  let he := (chosenLinearExtension Q).2
  let E := (chosenIdealLinearExtension Q).1
  let hE := (chosenIdealLinearExtension Q).2
  let bIdx : Fin (idealCount Q) → Fin (idealCount Q) := fun idx => E.symm (bStar Q (E idx))
  obtain ⟨_, _, _, _, hacc, _⟩ := momentKernelLoop_spec Q e he E hE K bIdx (K + 1) le_rfl
  have hspec := hacc k
  have hmin : min (K + 1) (k.1 + 1) = k.1 + 1 := Nat.min_eq_right k.isLt
  rw [kernelMomentSweep_def, runMomentKernel]
  change (momentKernelLoop Q e E K bIdx (K + 1)).acc k = insertionMomentSum Q k.1
  rw [hspec, hmin, Finset.sum_comm, insertionMomentSum_eq_binomial_collapse]
  have hb : ∀ J : Fin (idealCount Q), E (bIdx J) = bStar Q (E J) := fun J => by
    dsimp [bIdx]
    exact E.apply_symm_apply (bStar Q (E J))
  simp_rw [hb]
  exact (Fintype.sum_equiv E
    (fun J : Fin (idealCount Q) =>
      ∑ j ∈ Finset.range (k.1 + 1),
        k.1.choose j * cSub (E J) ^ (k.1 - j) * cSupMoment j (bStar Q (E J)))
    (fun J : LowerSet Q =>
      ∑ j ∈ Finset.range (k.1 + 1),
        k.1.choose j * cSub J ^ (k.1 - j) * cSupMoment j (bStar Q J))
    fun _ => rfl)

private lemma sum_range_id_le_succ (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), j ≤ (K + 1) * (K + 2) / 2 := by
  have h : ∑ j ∈ Finset.range (K + 1), j = K * (K + 1) / 2 := by
    induction K with
    | zero => decide
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hmul : (k + 1) * (k + 2) = k * (k + 1) + (k + 1) * 2 := by ring
      rw [hmul, Nat.add_mul_div_right _ _ (by omega)]
  rw [h]
  exact Nat.div_le_div_right (Nat.mul_le_mul (Nat.le_succ K) (Nat.le_succ (K + 1)))

private lemma sum_range_sub_eq (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), (K + 1 - j) = (K + 1) * (K + 2) / 2 := by
  induction K with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∑ j ∈ Finset.range (k + 1), (k + 1 + 1 - (j + 1)) =
        ∑ j ∈ Finset.range (k + 1), (k + 1 - j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      omega
    rw [hshift, ih, Nat.sub_zero]
    have hmul : (k + 2) * (k + 3) = (k + 1) * (k + 2) + (k + 2) * 2 := by ring
    rw [hmul, Nat.add_mul_div_right _ _ (by omega)]

/-- The number of order ideals `d(Q)` of any `m`-point poset is at least `m + 1`. -/
theorem card_add_one_le_idealCount (Q : Type*) [PartialOrder Q] [Fintype Q] :
    Fintype.card Q + 1 ≤ idealCount Q := by
  classical
  let _ : Fintype (LowerSet Q) := instFintypeLowerSet Q
  let e := (chosenLinearExtension Q).1
  have he : e.IsLinearExtension := (chosenLinearExtension Q).2
  let pref : Fin (Fintype.card Q + 1) → LowerSet Q := fun r =>
    ⟨{ x : Q | (e.symm x : ℕ) < r.1 }, fun _ _ hba ha =>
      lt_of_le_of_lt (Fin.le_def.mp (he.symm_le_of_le hba)) ha⟩
  have hinj : Function.Injective pref := by
    intro r₁ r₂ hr
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hr1 : (r₁ : ℕ) < Fintype.card Q := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ r₂.isLt)
      let x := e ⟨r₁.1, hr1⟩
      have hx2 : x ∈ pref r₂ := by
        change (e.symm (e ⟨r₁.1, hr1⟩) : ℕ) < r₂.1
        rw [e.symm_apply_apply]
        exact hlt
      have hx1 : x ∈ pref r₁ := hr ▸ hx2
      have hcontra : (r₁ : ℕ) < r₁ := by
        change (e.symm (e ⟨r₁.1, hr1⟩) : ℕ) < r₁.1 at hx1
        rwa [e.symm_apply_apply] at hx1
      omega
    · have hr2 : (r₂ : ℕ) < Fintype.card Q := Nat.lt_of_lt_of_le hgt (Nat.le_of_lt_succ r₁.isLt)
      let x := e ⟨r₂.1, hr2⟩
      have hx1 : x ∈ pref r₁ := by
        change (e.symm (e ⟨r₂.1, hr2⟩) : ℕ) < r₁.1
        rw [e.symm_apply_apply]
        exact hgt
      have hx2 : x ∈ pref r₂ := hr ▸ hx1
      have hcontra : (r₂ : ℕ) < r₂ := by
        change (e.symm (e ⟨r₂.1, hr2⟩) : ℕ) < r₂.1 at hx2
        rwa [e.symm_apply_apply] at hx2
      omega
  rw [idealCount_eq_card]
  simpa using Fintype.card_le_of_injective pref hinj

/-- **Proposition 1 (`prop:kernel`)**: for **every** finite poset `Q` (`d = idealCount Q`,
`m = Fintype.card Q`) and **every** `K : ℕ` (including `K = 0` and `K > m`),
`runMomentKernel Q K` computes `S_0(Q), ..., S_K(Q)` exactly via `1` in-place up-zeta sweep
and `K + 1` in-place down-zeta sweeps on four `d`-word buffers (`4 * d` working words holding
`bStar` indices, `cSup`, `cSub`, and `M_K`), executing at most
`(K + 2) * d * m + 5 * d * ((K + 1) * (K + 2) / 2)` arithmetic ops. -/
theorem prop_moment_transfer_kernel (Q : Type*) [PartialOrder Q] [Fintype Q] (K : ℕ) :
    (∀ k : Fin (K + 1), (runMomentKernel Q K).acc k = insertionMomentSum Q k.1) ∧
      (runMomentKernel Q K).ops ≤
        (K + 2) * idealCount Q * Fintype.card Q +
          5 * idealCount Q * ((K + 1) * (K + 2) / 2) ∧
      ∃ E : Fin (idealCount Q) ≃ LowerSet Q, E.IsLinearExtension ∧
        (∀ idx, (runMomentKernel Q K).working 0 idx = (E.symm (bStar Q (E idx))).1) ∧
        (∀ idx, (runMomentKernel Q K).working 1 idx = cSup (E idx)) ∧
        (∀ idx, (runMomentKernel Q K).working 2 idx = cSub (E idx)) ∧
        (∀ idx, (runMomentKernel Q K).working 3 idx = cSupMoment K (E idx)) ∧
        Fintype.card (Fin 4 × Fin (idealCount Q)) = 4 * idealCount Q := by
  let d := idealCount Q
  let m := Fintype.card Q
  let e := (chosenLinearExtension Q).1
  let he := (chosenLinearExtension Q).2
  let E := (chosenIdealLinearExtension Q).1
  let hE := (chosenIdealLinearExtension Q).2
  let bIdx : Fin d → Fin d := fun idx => E.symm (bStar Q (E idx))
  obtain ⟨hw0, hw1, hw2, hw3, _, hops⟩ :=
    momentKernelLoop_spec Q e he E hE K bIdx (K + 1) le_rfl
  refine ⟨fun k => kernelMomentSweep_eq_insertionMomentSum Q K k, ?_,
    E, hE, hw0, hw1, hw2 (Nat.succ_pos K),
    fun idx => (hw3 (Nat.succ_pos K) idx).trans (by simp), by simp⟩
  change (momentKernelLoop Q e E K bIdx (K + 1)).ops ≤
    (K + 2) * d * m + 5 * d * ((K + 1) * (K + 2) / 2)
  have hsum : d * m + ∑ j ∈ Finset.range (K + 1), (j * d + d * m + 4 * d * (K + 1 - j)) ≤
      (K + 2) * d * m + 5 * d * ((K + 1) * (K + 2) / 2) := by
    have hsplit : ∑ j ∈ Finset.range (K + 1), (j * d + d * m + 4 * d * (K + 1 - j)) =
        (∑ j ∈ Finset.range (K + 1), j * d) +
          (∑ _ ∈ Finset.range (K + 1), d * m) +
          (∑ j ∈ Finset.range (K + 1), 4 * d * (K + 1 - j)) := by
      simp_rw [Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Finset.range (K + 1), j * d ≤ d * ((K + 1) * (K + 2) / 2) := by
      rw [← Finset.sum_mul, mul_comm _ d]
      exact Nat.mul_le_mul_left d (sum_range_id_le_succ K)
    have h2 : ∑ _ ∈ Finset.range (K + 1), d * m = (K + 1) * (d * m) := by
      simp [smul_eq_mul]
    have h3 : ∑ j ∈ Finset.range (K + 1), 4 * d * (K + 1 - j) =
        4 * d * ((K + 1) * (K + 2) / 2) := by
      rw [← Finset.mul_sum, sum_range_sub_eq]
    rw [hsplit, h2, h3]
    calc
      d * m + (∑ j ∈ Finset.range (K + 1), j * d + (K + 1) * (d * m) +
          4 * d * ((K + 1) * (K + 2) / 2))
        ≤ d * m + (d * ((K + 1) * (K + 2) / 2) + (K + 1) * (d * m) +
            4 * d * ((K + 1) * (K + 2) / 2)) := by omega
      _ = (K + 2) * d * m + 5 * d * ((K + 1) * (K + 2) / 2) := by ring
  exact hops.trans hsum

/-- Asymptotic `O(d m K)` operation bound for `runMomentKernel Q K` whenever `1 ≤ K ≤ |Q|`
(`p19.tex`, Proposition 1). -/
theorem prop_moment_transfer_kernel_le_mul (Q : Type*) [PartialOrder Q] [Fintype Q]
    (K : ℕ) (hK : 1 ≤ K) (hKm : K ≤ Fintype.card Q) :
    (runMomentKernel Q K).ops ≤ 18 * idealCount Q * Fintype.card Q * K := by
  have hops := (prop_moment_transfer_kernel Q K).2.1
  let d := idealCount Q
  let m := Fintype.card Q
  have hz1 : K + 2 ≤ 3 * K := by omega
  have hz : (K + 2) * d * m ≤ 3 * d * m * K := by
    calc
      (K + 2) * d * m ≤ (3 * K) * d * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_right d hz1)
      _ = 3 * d * m * K := by ring
  have hK2 : 2 ≤ 2 * K := by omega
  have hc1 : (K + 1) * (K + 2) ≤ 2 * (3 * K * K) := by
    calc
      (K + 1) * (K + 2) ≤ (K + K) * (K + 2 * K) :=
        Nat.mul_le_mul (Nat.add_le_add_left hK K) (Nat.add_le_add_left hK2 K)
      _ = 2 * (3 * K * K) := by ring
  have hc2 : (K + 1) * (K + 2) / 2 ≤ 3 * K * K := Nat.div_le_of_le_mul hc1
  have hc3 : 3 * K * K ≤ 3 * m * K := Nat.mul_le_mul_right K (Nat.mul_le_mul_left 3 hKm)
  have hc : 5 * d * ((K + 1) * (K + 2) / 2) ≤ 15 * d * m * K := by
    calc
      5 * d * ((K + 1) * (K + 2) / 2) ≤ 5 * d * (3 * K * K) := Nat.mul_le_mul_left _ hc2
      _ ≤ 5 * d * (3 * m * K) := Nat.mul_le_mul_left _ hc3
      _ = 15 * d * m * K := by ring
  calc
    (runMomentKernel Q K).ops ≤ (K + 2) * d * m + 5 * d * ((K + 1) * (K + 2) / 2) := hops
    _ ≤ 3 * d * m * K + 15 * d * m * K := Nat.add_le_add hz hc
    _ = 18 * d * m * K := by ring

/-- Kernel per-class moment sum lifted to isomorphism classes `PosetClass m`. -/
noncomputable def classKernelMomentSum (m K : ℕ) (k : Fin (K + 1)) : PosetClass m → ℕ :=
  Quotient.lift (fun Q : PartialOrder (Fin m) => @kernelMomentSweep (Fin m) Q _ K k)
    fun Q₁ Q₂ h => by
      let ⟨e⟩ := posetIsoSetoid_rel_iff.mp h
      rw [@kernelMomentSweep_eq_insertionMomentSum (Fin m) Q₁ _ K k,
        @kernelMomentSweep_eq_insertionMomentSum (Fin m) Q₂ _ K k]
      exact @orderIso_insertionMomentSum_eq (Fin m) (Fin m) Q₁ Q₂ _ _ e k.1

@[simp]
theorem classKernelMomentSum_mk (m K : ℕ) (k : Fin (K + 1)) (Q : PartialOrder (Fin m)) :
    classKernelMomentSum m K k (Quotient.mk (posetIsoSetoid m) Q) =
      @kernelMomentSweep (Fin m) Q _ K k := by
  rfl

/-- Per-class kernel moment sum equals `classInsertionMomentSum`. -/
theorem classKernelMomentSum_eq_classInsertionMomentSum (m K : ℕ) (k : Fin (K + 1))
    (c : PosetClass m) :
    classKernelMomentSum m K k c = classInsertionMomentSum k.1 c := by
  induction c using Quotient.inductionOn with
  | h Q =>
    rw [classKernelMomentSum_mk, classInsertionMomentSum_mk]
    exact @kernelMomentSweep_eq_insertionMomentSum (Fin m) Q _ K k

/-- Algorithm 1 (`alg:kernel`) modular accumulator modulo the `i`-th CRT prime over any finite
subset `S` of unlabeled `m`-point parents (`PosetClass m`). -/
noncomputable def shardResidue (m K : ℕ) (k : Fin (K + 1)) (i : Fin 4)
    (S : Finset (PosetClass m)) : ℕ :=
  (∑ c ∈ S, classWeight c * classKernelMomentSum m K k c) % crtPrime i

/-- Full-sweep Algorithm 1 residue modulo `crtPrime i`. -/
noncomputable def algKernelResidue (m K : ℕ) (k : Fin (K + 1)) (i : Fin 4) : ℕ :=
  shardResidue m K k i Finset.univ

/-- **Algorithm 1 (`alg:kernel`) modular congruence**: `algKernelResidue m K k i` matches
`moment (m + 1) k.1` modulo `crtPrime i`. -/
theorem algKernelResidue_modEq (m K : ℕ) (k : Fin (K + 1)) (i : Fin 4) :
    algKernelResidue m K k i ≡ moment (m + 1) k.1 [MOD crtPrime i] := by
  dsimp only [algKernelResidue, shardResidue]
  have hsum : ∑ c : PosetClass m, classWeight c * classKernelMomentSum m K k c =
      moment (m + 1) k.1 := by
    rw [moment_succ_eq_sum_posetClass_insertion]
    exact Finset.sum_congr rfl fun c _ => by
      rw [classKernelMomentSum_eq_classInsertionMomentSum]
  rw [hsum]
  exact Nat.mod_modEq (moment (m + 1) k.1) (crtPrime i)

private lemma modEq_sum {ι : Type*} (s : Finset ι) {n : ℕ} {f g : ι → ℕ}
    (h : ∀ a ∈ s, f a ≡ g a [MOD n]) :
    (∑ a ∈ s, f a) ≡ ∑ a ∈ s, g a [MOD n] := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Nat.ModEq.add (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- **Shard additivity (`p19.tex`, Section 3.1)**: summing `shardResidue` across any pairwise
disjoint partition of `PosetClass m` into worker blocks recovers `algKernelResidue` modulo
`crtPrime i`. -/
theorem sum_shardResidue_modEq {ι : Type*} (s : Finset ι) {m K : ℕ} (k : Fin (K + 1))
    (i : Fin 4) (block : ι → Finset (PosetClass m))
    (hdisj : (s : Set ι).PairwiseDisjoint block)
    (hcov : ∀ c : PosetClass m, ∃ a ∈ s, c ∈ block a) :
    (∑ a ∈ s, shardResidue m K k i (block a)) ≡ moment (m + 1) k.1 [MOD crtPrime i] := by
  have hmod : (∑ a ∈ s, shardResidue m K k i (block a)) ≡
      ∑ a ∈ s, ∑ c ∈ block a, classWeight c * classKernelMomentSum m K k c [MOD crtPrime i] :=
    modEq_sum s fun a _ => Nat.mod_modEq _ (crtPrime i)
  have hcov' : s.disjiUnion block hdisj = Finset.univ := by
    ext c
    simp only [Finset.mem_disjiUnion, Finset.mem_univ, iff_true]
    exact hcov c
  have hbi : (∑ a ∈ s, ∑ c ∈ block a, classWeight c * classKernelMomentSum m K k c) =
      moment (m + 1) k.1 := by
    rw [← Finset.sum_disjiUnion s block hdisj, hcov', moment_succ_eq_sum_posetClass_insertion]
    exact Finset.sum_congr rfl fun c _ => by
      rw [classKernelMomentSum_eq_classInsertionMomentSum]
  rw [hbi] at hmod
  exact hmod

/-- Reducing the sum of shard residues modulo `crtPrime i` equals `algKernelResidue m K k i`. -/
theorem sum_shardResidue_mod_eq_algKernelResidue {ι : Type*} (s : Finset ι) {m K : ℕ}
    (k : Fin (K + 1)) (i : Fin 4) (block : ι → Finset (PosetClass m))
    (hdisj : (s : Set ι).PairwiseDisjoint block)
    (hcov : ∀ c : PosetClass m, ∃ a ∈ s, c ∈ block a) :
    (∑ a ∈ s, shardResidue m K k i (block a)) % crtPrime i = algKernelResidue m K k i := by
  have h1 := sum_shardResidue_modEq s k i block hdisj hcov
  have h2 := algKernelResidue_modEq m K k i
  have hlt : algKernelResidue m K k i < crtPrime i := by
    dsimp only [algKernelResidue, shardResidue]
    exact Nat.mod_lt _ (crtPrime_prime i).pos
  have heq : (∑ a ∈ s, shardResidue m K k i (block a)) % crtPrime i =
      algKernelResidue m K k i % crtPrime i := h1.trans h2.symm
  rwa [Nat.mod_eq_of_lt hlt] at heq

/-- **Algorithm 1 (`alg:kernel`) CRT reconstruction**: whenever `G(m + 1, k) < ∏ i, crtPrime i`,
reconstructing from the four modular accumulators recovers `moment (m + 1) k.1` exactly. -/
theorem crtReconstruct_algKernelResidue_eq (m K : ℕ) (k : Fin (K + 1))
    (hlt : moment (m + 1) k.1 < ∏ i : Fin 4, crtPrime i) :
    (crtReconstruct (algKernelResidue m K k)).1 = moment (m + 1) k.1 :=
  crtReconstruct_eq_of_lt hlt fun i => (algKernelResidue_modEq m K k i).symm

/-- Whenever `G(m + 1, k) < 2^182`, the four-prime CRT reconstruction of `algKernelResidue`
matches `moment (m + 1) k.1` exactly (with one redundant prime). -/
theorem crtReconstruct_algKernelResidue_eq_of_lt_pow182 (m K : ℕ) (k : Fin (K + 1))
    (hlt : moment (m + 1) k.1 < 2 ^ 182) :
    (crtReconstruct (algKernelResidue m K k)).1 = moment (m + 1) k.1 :=
  crtReconstruct_algKernelResidue_eq m K k
    (hlt.trans (lt_of_lt_of_le (prod_crtPrime_erase_gt_pow182 0) (by
      have hmul := Finset.mul_prod_erase Finset.univ crtPrime (Finset.mem_univ (0 : Fin 4))
      have hpos : 0 < crtPrime 0 := (crtPrime_prime 0).pos
      rw [← hmul]
      exact Nat.le_mul_of_pos_left _ hpos)))

end KernelAndAlgorithm

/-! ### Chain Quadratic Insertion Count (`p19.tex`, Section 2.3) and Diagram Witnesses -/

section ChainAndDiagramWitnesses

/-- General `O(d^2)` upper bound: every finite poset `Q` admits at most `d(Q)^2` admissible
insertions. -/
theorem card_admissibleInsertion_le_sq (Q : Type*) [PartialOrder Q] [Finite Q] :
    Nat.card (AdmissibleInsertion Q) ≤ idealCount Q * idealCount Q := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype (LowerSet Q) := instFintypeLowerSet Q
  let _ : Fintype (AdmissibleInsertion Q) := instFintypeAdmissibleInsertion Q
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (admissibleInsertionEquiv Q),
    Fintype.card_sigma, idealCount_eq_card]
  calc
    ∑ J : LowerSet Q, Fintype.card { D : LowerSet Q // D ≤ bStar Q J }
      ≤ ∑ _ : LowerSet Q, Fintype.card (LowerSet Q) := by
        refine Finset.sum_le_sum fun J _ => Fintype.card_subtype_le _
    _ = Fintype.card (LowerSet Q) * Fintype.card (LowerSet Q) := by
        simp [smul_eq_mul]

/-- In any linear order `Q`, `bStar Q J = J` for every lower set `J`. -/
@[simp]
theorem bStar_eq_self_of_linearOrder {Q : Type*} [LinearOrder Q] (J : LowerSet Q) :
    bStar Q J = J := by
  refine le_antisymm (bStar_le_self J) fun x hx => mem_bStar_iff.mpr ⟨hx, fun u hu => ?_⟩
  by_contra hnot
  exact hu (J.lower (le_of_not_ge hnot) hx)

private def linearPref {Q : Type*} [LinearOrder Q] [Fintype Q]
    (eIso : Q ≃o Fin (Fintype.card Q)) (r : ℕ) : LowerSet Q :=
  ⟨{ x : Q | (eIso x : ℕ) < r }, fun _ _ hba ha =>
    lt_of_le_of_lt (Fin.le_def.mp (eIso.monotone hba)) ha⟩

private noncomputable def linearCard {Q : Type*} [LinearOrder Q] [Fintype Q]
    (eIso : Q ≃o Fin (Fintype.card Q)) (J : LowerSet Q) : ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun i : Fin (Fintype.card Q) => eIso.symm i ∈ J).card

private lemma linearCard_le {Q : Type*} [LinearOrder Q] [Fintype Q]
    (eIso : Q ≃o Fin (Fintype.card Q)) (J : LowerSet Q) :
    linearCard eIso J ≤ Fintype.card Q := by
  classical
  dsimp only [linearCard]
  calc
    (Finset.univ.filter fun i : Fin (Fintype.card Q) => eIso.symm i ∈ J).card
      ≤ (Finset.univ : Finset (Fin (Fintype.card Q))).card := Finset.card_filter_le _ _
    _ = Fintype.card Q := Fintype.card_fin _

private lemma linearOrder_lowerSet_eq_pref {Q : Type*} [LinearOrder Q] [Fintype Q]
    (eIso : Q ≃o Fin (Fintype.card Q)) (J : LowerSet Q) :
    J = linearPref eIso (linearCard eIso J) := by
  classical
  let f := Finset.univ.filter fun i : Fin (Fintype.card Q) => eIso.symm i ∈ J
  have hfc : linearCard eIso J = f.card := rfl
  have hf_down : ∀ i j : Fin (Fintype.card Q), i ≤ j → j ∈ f → i ∈ f := fun i j hij hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      J.lower (eIso.symm.monotone hij) (Finset.mem_filter.mp hj).2⟩
  have hf_eq : f = Finset.univ.filter fun i : Fin (Fintype.card Q) => (i : ℕ) < f.card := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      have hcard := Finset.card_le_card fun j hj => hf_down j i (Finset.mem_Iic.mp hj) hi
      rw [Fin.card_Iic] at hcard; omega
    · intro hi
      by_contra hnot
      have hsub : f ⊆ Finset.Iio i := fun j hj => by
        rw [Finset.mem_Iio]; by_contra hji
        exact hnot (hf_down i j (le_of_not_gt hji) hj)
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hcard; omega
  ext x
  have hx_f : eIso x ∈ f ↔ x ∈ J := by simp [f]
  change x ∈ J ↔ x ∈ linearPref eIso (linearCard eIso J)
  rw [← hx_f, hf_eq, hfc]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.rfl

private lemma card_filter_lt_eq {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter fun i : Fin n => (i : ℕ) < r).card = r := by
  have hbij : (Finset.univ.filter fun i : Fin n => (i : ℕ) < r).card = (Finset.range r).card := by
    refine Finset.card_bij (fun i _ => (i : ℕ))
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.ext h)
      fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
  rw [hbij, Finset.card_range]

private lemma linearCard_linearPref {Q : Type*} [LinearOrder Q] [Fintype Q]
    (eIso : Q ≃o Fin (Fintype.card Q)) {r : ℕ} (hr : r ≤ Fintype.card Q) :
    linearCard eIso (linearPref eIso r) = r := by
  classical
  dsimp only [linearCard]
  have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card Q) =>
      eIso.symm i ∈ linearPref eIso r) =
      Finset.univ.filter fun i : Fin (Fintype.card Q) => (i : ℕ) < r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (eIso (eIso.symm i) : ℕ) < r ↔ (i : ℕ) < r
    simp
  rw [hfilt, card_filter_lt_eq hr]

/-- A finite linear order `Q` has `idealCount Q = Fintype.card Q + 1` order ideals. -/
theorem idealCount_linearOrder (Q : Type*) [LinearOrder Q] [Fintype Q] :
    idealCount Q = Fintype.card Q + 1 := by
  classical
  let _ : Fintype (LowerSet Q) := instFintypeLowerSet Q
  let eIso : Q ≃o Fin (Fintype.card Q) := (Fintype.orderIsoFinOfCardEq Q rfl).symm
  let phi : LowerSet Q ≃ Fin (Fintype.card Q + 1) :=
    { toFun := fun J => ⟨linearCard eIso J, Nat.lt_succ_of_le (linearCard_le eIso J)⟩
      invFun := fun r => linearPref eIso r.1
      left_inv := fun J => (linearOrder_lowerSet_eq_pref eIso J).symm
      right_inv := fun r => Fin.ext (linearCard_linearPref eIso (Nat.le_of_lt_succ r.isLt)) }
  rw [idealCount_eq_card, Fintype.card_congr phi, Fintype.card_fin]

/-- Exact chain count (`p19.tex`, Section 2.3): a finite chain `Q` with `d = d(Q)` order ideals
admits exactly `d * (d + 1) / 2` admissible one-point insertions. -/
theorem card_admissibleInsertion_linearOrder (Q : Type*) [LinearOrder Q] [Finite Q] :
    Nat.card (AdmissibleInsertion Q) = idealCount Q * (idealCount Q + 1) / 2 := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype (LowerSet Q) := instFintypeLowerSet Q
  let _ : Fintype (AdmissibleInsertion Q) := instFintypeAdmissibleInsertion Q
  let eIso : Q ≃o Fin (Fintype.card Q) := (Fintype.orderIsoFinOfCardEq Q rfl).symm
  let phi : LowerSet Q ≃ Fin (Fintype.card Q + 1) :=
    { toFun := fun J => ⟨linearCard eIso J, Nat.lt_succ_of_le (linearCard_le eIso J)⟩
      invFun := fun r => linearPref eIso r.1
      left_inv := fun J => (linearOrder_lowerSet_eq_pref eIso J).symm
      right_inv := fun r => Fin.ext (linearCard_linearPref eIso (Nat.le_of_lt_succ r.isLt)) }
  have hcard_J : ∀ r : Fin (Fintype.card Q + 1),
      Fintype.card { D : LowerSet Q // D ≤ linearPref eIso r.1 } = r.1 + 1 := by
    intro r
    let psi : { D : LowerSet Q // D ≤ linearPref eIso r.1 } ≃ Fin (r.1 + 1) :=
      { toFun := fun D =>
          ⟨linearCard eIso D.1, by
            have hsub : (Finset.univ.filter fun i : Fin (Fintype.card Q) => eIso.symm i ∈ D.1) ⊆
                Finset.univ.filter fun i : Fin (Fintype.card Q) => (i : ℕ) < r.1 := fun i hi =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hmem : eIso.symm i ∈ linearPref eIso r.1 :=
                  D.2 (Finset.mem_filter.mp hi).2
                change (eIso (eIso.symm i) : ℕ) < r.1 at hmem
                simpa using hmem⟩
            have hle : linearCard eIso D.1 ≤
                (Finset.univ.filter fun i : Fin (Fintype.card Q) => (i : ℕ) < r.1).card := by
              dsimp only [linearCard]
              exact Finset.card_le_card hsub
            rw [card_filter_lt_eq (Nat.le_of_lt_succ r.isLt)] at hle
            omega⟩
        invFun := fun s => ⟨linearPref eIso s.1, fun x hx =>
          lt_of_lt_of_le hx (Nat.le_of_lt_succ s.isLt)⟩
        left_inv := fun D => Subtype.ext (linearOrder_lowerSet_eq_pref eIso D.1).symm
        right_inv := fun s => Fin.ext (linearCard_linearPref eIso
          (Nat.le_trans (Nat.le_of_lt_succ s.isLt) (Nat.le_of_lt_succ r.isLt))) }
    rw [Fintype.card_congr psi, Fintype.card_fin]
  have hsum_eq :
      (∑ J : LowerSet Q, Fintype.card { D : LowerSet Q // D ≤ J }) =
        ∑ r : Fin (Fintype.card Q + 1),
          Fintype.card { D : LowerSet Q // D ≤ linearPref eIso r.1 } :=
    (Fintype.sum_equiv phi.symm _ _ fun _ => rfl).symm
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (admissibleInsertionEquiv Q),
    Fintype.card_sigma]
  simp_rw [bStar_eq_self_of_linearOrder]
  rw [hsum_eq]
  simp_rw [hcard_J]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1)]
  have hsum : ∑ i ∈ Finset.range (Fintype.card Q + 1), (i + 1) =
      (Fintype.card Q + 1) * (Fintype.card Q + 2) / 2 := by
    induction Fintype.card Q with
    | zero => decide
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hmul : (n + 1 + 1) * (n + 1 + 2) = (n + 1) * (n + 2) + (n + 2) * 2 := by ring
      rw [hmul, Nat.add_mul_div_right _ _ (by omega)]
  rw [hsum, idealCount_linearOrder]

/-- Concrete `bStar` witness from Figure 4 (`fig:bstar`, `p19.tex`): on `{a, b, p, q}` (`Fin 4`)
with `a < p`, `a < q`, `b < p` and `J = {a, b}`, one has `a ∈ bStar Q J` and `b ∉ bStar Q J`. -/
theorem fig_bstar_four_point_witness :
    let rel : Fin 4 → Fin 4 → Bool := fun x y =>
      x == y || (x == 0 && (y == 2 || y == 3)) || (x == 1 && y == 2)
    let Q : PartialOrder (Fin 4) :=
      { le := fun x y => rel x y = true
        lt := fun x y => rel x y = true ∧ ¬ rel y x = true
        lt_iff_le_not_ge := fun _ _ => Iff.rfl
        le_refl := by decide
        le_trans := by decide
        le_antisymm := by decide }
    let J : @LowerSet (Fin 4) Q.toLE :=
      @LowerSet.mk (Fin 4) Q.toLE { x : Fin 4 | x = 0 ∨ x = 1 } (by
        intro a b hab ha
        rcases ha with rfl | rfl
        · change rel b 0 = true at hab
          revert b hab
          decide
        · change rel b 1 = true at hab
          revert b hab
          decide)
    ((0 : Fin 4) ∈ @bStar (Fin 4) Q J) ∧ ((1 : Fin 4) ∉ @bStar (Fin 4) Q J) := by
  intro rel Q J
  rw [@mem_bStar_iff (Fin 4) Q J 0, @mem_bStar_iff (Fin 4) Q J 1]
  constructor
  · refine ⟨Or.inl rfl, fun u hu => ?_⟩
    change rel 0 u = true
    fin_cases u
    · exact False.elim (hu (Or.inl rfl))
    · exact False.elim (hu (Or.inr rfl))
    · rfl
    · rfl
  · rintro ⟨_, h1⟩
    have h13 : rel 1 3 = true := h1 3 (by
      change ¬ ((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1)
      decide)
    revert h13
    decide

private lemma lowerSet_ext {α : Type*} [LE α] {I₁ I₂ : LowerSet α}
    (h : ∀ x, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

/-- Concrete zeta witness from Figure 5 (`fig:idealzeta`, `p19.tex`): on the 3-point V-poset
`{a, b, c}` (`Fin 3`) with `a < c` and `b < c`, `d(Q) = 5`, `cSub({a, b}) = 4`, and
`cSup({a}) = 3`. -/
theorem fig_idealzeta_three_point_witness :
    let rel : Fin 3 → Fin 3 → Bool := fun x y =>
      x == y || ((x == 0 || x == 1) && y == 2)
    let Q : PartialOrder (Fin 3) :=
      { le := fun x y => rel x y = true
        lt := fun x y => rel x y = true ∧ ¬ rel y x = true
        lt_iff_le_not_ge := fun _ _ => Iff.rfl
        le_refl := by decide
        le_trans := by decide
        le_antisymm := by decide }
    let J : @LowerSet (Fin 3) Q.toLE :=
      @LowerSet.mk (Fin 3) Q.toLE { x : Fin 3 | x = 0 ∨ x = 1 } (by
        intro a b hab ha
        rcases ha with rfl | rfl
        · change rel b 0 = true at hab
          revert b hab
          decide
        · change rel b 1 = true at hab
          revert b hab
          decide)
    let D : @LowerSet (Fin 3) Q.toLE :=
      @LowerSet.mk (Fin 3) Q.toLE { x : Fin 3 | x = 0 } (by
        intro a b hab ha
        subst ha
        change rel b 0 = true at hab
        revert b hab
        decide)
    @idealCount (Fin 3) Q = 5 ∧ @cSub (Fin 3) Q J = 4 ∧ @cSup (Fin 3) Q D = 3 := by
  intro rel Q J D
  classical
  let e : @LowerSet (Fin 3) Q.toLE ≃ { b : Fin 3 → Bool //
      ∀ x y : Fin 3, rel x y = true → b y = true → b x = true } :=
    { toFun := fun I => ⟨fun x => decide (x ∈ (I : Set (Fin 3))), fun x y hxy hy => by
        rw [decide_eq_true_eq] at hy ⊢
        exact @LowerSet.lower (Fin 3) Q.toLE I y x hxy hy⟩
      invFun := fun b => @LowerSet.mk (Fin 3) Q.toLE { x : Fin 3 | b.1 x = true }
        (fun _ _ hxy hy => b.2 _ _ hxy hy)
      left_inv := fun I => @lowerSet_ext (Fin 3) Q.toLE _ _ fun x => by
        change decide (x ∈ (I : Set (Fin 3))) = true ↔ x ∈ (I : Set (Fin 3))
        simp only [decide_eq_true_eq]
      right_inv := fun b => Subtype.ext (funext fun x => by
        dsimp only
        by_cases hbx : b.1 x = true
        · have hmem : x ∈ (@LowerSet.mk (Fin 3) Q.toLE { y : Fin 3 | b.1 y = true }
              (fun _ _ hxy hy => b.2 _ _ hxy hy) : Set (Fin 3)) := hbx
          rw [decide_eq_true hmem, hbx]
        · have hmem : x ∉ (@LowerSet.mk (Fin 3) Q.toLE { y : Fin 3 | b.1 y = true }
              (fun _ _ hxy hy => b.2 _ _ hxy hy) : Set (Fin 3)) := hbx
          rw [decide_eq_false hmem, Bool.eq_false_of_not_eq_true hbx]) }
  have hQ : @idealCount (Fin 3) Q = 5 := by
    rw [@idealCount_def (Fin 3) Q, Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  let eSub : { I : @LowerSet (Fin 3) Q.toLE // I ≤ J } ≃
      { b : { b : Fin 3 → Bool // ∀ x y : Fin 3, rel x y = true → b y = true → b x = true } //
        b.1 2 = false } :=
    { toFun := fun I => ⟨e I.1, by
        by_contra h
        have h2 : (e I.1).1 2 = true := Bool.eq_true_of_not_eq_false h
        have hm2 : (2 : Fin 3) ∈ (I.1 : Set (Fin 3)) := of_decide_eq_true h2
        rcases I.2 hm2 with h0 | h1
        · exact absurd h0 (by decide)
        · exact absurd h1 (by decide)⟩
      invFun := fun b => ⟨e.symm b.1, fun x hx => by
        have hx' : b.1.1 x = true := hx
        fin_cases x
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso
          change b.1.1 2 = true at hx'
          have h2 : b.1.1 2 = false := b.2
          rw [h2] at hx'
          exact Bool.false_ne_true hx'⟩
      left_inv := fun I => Subtype.ext (e.left_inv I.1)
      right_inv := fun b => Subtype.ext (e.right_inv b.1) }
  have hcSub : @cSub (Fin 3) Q J = 4 := by
    rw [@cSub_def (Fin 3) Q J, Nat.card_congr eSub, Nat.card_eq_fintype_card]
    decide
  let eSup : { I : @LowerSet (Fin 3) Q.toLE // D ≤ I } ≃
      { b : { b : Fin 3 → Bool // ∀ x y : Fin 3, rel x y = true → b y = true → b x = true } //
        b.1 0 = true } :=
    { toFun := fun I => ⟨e I.1, decide_eq_true (I.2 rfl)⟩
      invFun := fun b => ⟨e.symm b.1, fun x hx => by
        change x = 0 at hx
        subst hx
        exact b.2⟩
      left_inv := fun I => Subtype.ext (e.left_inv I.1)
      right_inv := fun b => Subtype.ext (e.right_inv b.1) }
  have hcSup : @cSup (Fin 3) Q D = 3 := by
    rw [@cSup_def (Fin 3) Q D, Nat.card_congr eSup, Nat.card_eq_fintype_card]
    decide
  exact ⟨hQ, hcSub, hcSup⟩

/-- Concrete insertion and inadmissibility witness from Figure 2 (`fig:insertion`, `p19.tex`):
on the 2-chain `Q = Fin 2` (`a = 0 < b = 1`), there are `6` admissible insertions, `{b}` fails
downward closure (`(2)(a)`), and placing `b < z` with `z < a` fails admissibility (`(2)(b)`). -/
theorem fig_insertion_two_chain_witness :
    Nat.card (AdmissibleInsertion (Fin 2)) = 6 ∧
      ¬ IsLowerSet ({(1 : Fin 2)} : Set (Fin 2)) ∧
      (∀ ins : AdmissibleInsertion (Fin 2),
        (1 : Fin 2) ∈ ins.below → (0 : Fin 2) ∉ ins.above) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_admissibleInsertion_linearOrder (Fin 2), idealCount_linearOrder (Fin 2),
      Fintype.card_fin]
  · intro hlow
    have hmem : (0 : Fin 2) ∈ ({(1 : Fin 2)} : Set (Fin 2)) :=
      hlow (show (0 : Fin 2) ≤ 1 by decide) rfl
    revert hmem
    decide
  · intro ins h1 h0
    have hle : (1 : Fin 2) ≤ 0 := ins.le_of_mem h1 h0
    revert hle
    decide

end ChainAndDiagramWitnesses

/-! ### Structural Validation Anchors (`p19.tex`, Sections 2.1 & 3.2) -/

section ValidationAnchors

/-- Every labeled partial order induces a `T₀` topology, so `P(n) ≤ T(n)` for all `n`. -/
theorem posetCount_le_topologyCount (n : ℕ) : posetCount n ≤ topologyCount n := by
  rw [topologyCount_eq_sum_stirlingSecond, Finset.sum_range_succ, Nat.stirlingSecond_self, one_mul]
  exact Nat.le_add_left _ _

/-- Lower anchor check (`Section 3.2`): `G(16, 0) = P(16)`. -/
theorem moment_sixteen_zero : moment 16 0 = posetCount 16 :=
  moment_right_zero 16

/-- Modular weight checksum (`Section 3.2`): summing `m! / |Aut Q|` over `PosetClass m`
is congruent to `P(m)` modulo each CRT prime `crtPrime i` (and in fact equals `P(m)`). -/
theorem sum_posetClass_classWeight_modEq (m : ℕ) (i : Fin 4) :
    (∑ C : PosetClass m, classWeight C) ≡ posetCount m [MOD crtPrime i] := by
  rw [sum_posetClass_classWeight]

/-- Erné–Stege reduction for `P(17)` (`p19.tex`, Section 2.1): requires only moments with
`m ≤ 14`. -/
theorem posetCount_17_erneStege :
    (posetCount 17 : ℤ) =
      (153 : ℤ) * (posetCount 16 : ℤ) -
        ∑ m ∈ Finset.range 15, (-1 : ℤ) ^ (17 - m) *
          ((((16 - m).choose 2 : ℕ) : ℤ) *
            ((((17 : ℕ).choose m : ℕ) : ℤ) * (moment m (17 - m) : ℤ))) := by
  have h := posetCount_erneStege_reduction (N := 17) (by omega)
  have h18 : (((17 + 1).choose 2 : ℕ) : ℤ) = 153 := by decide
  simpa [h18] using h

/-- Erné–Stege reduction for `P(18)` (`p19.tex`, Section 2.1): requires only moments with
`m ≤ 15`. -/
theorem posetCount_18_erneStege :
    (posetCount 18 : ℤ) =
      (171 : ℤ) * (posetCount 17 : ℤ) -
        ∑ m ∈ Finset.range 16, (-1 : ℤ) ^ (18 - m) *
          ((((17 - m).choose 2 : ℕ) : ℤ) *
            ((((18 : ℕ).choose m : ℕ) : ℤ) * (moment m (18 - m) : ℤ))) := by
  have h := posetCount_erneStege_reduction (N := 18) (by omega)
  have h19 : (((18 + 1).choose 2 : ℕ) : ℤ) = 171 := by decide
  simpa [h19] using h

end ValidationAnchors

end

end Papers.arxiv_2606_31526
