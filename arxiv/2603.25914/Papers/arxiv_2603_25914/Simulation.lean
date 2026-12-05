module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "An $Ω((\log n/\log\log
   n)^2)$ Cell-Probe Lower Bound for Dynamic Boolean Data Structures", arXiv:2603.25914,
   https://arxiv.org/abs/2603.25914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25914.Trace
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# New Simulation Theorem (Section 3.1 of arXiv:2603.25914)

Formalizes the New Simulation Theorem (`main.tex` lines 857–959) and Claim 3.2
(`cl:advantage_lower_bound`): any dynamic cell-probe data structure for the Multiphase Problem
with `cells ≤ 2 ^ w` cells of `w ≥ 1` bits, update time `t_u ≥ 1`, and query time `t_tot ≥ 1`
yields a 2.5-round Multiphase Communication Game protocol `P` with exact message-length bounds
and per-database advantage lower bound.

See `README.md` (`## Formalization Notes`) for the exact constant/exponent refinements in the
Simulation Theorem (`2w` bits per `(address, content)` cell pair giving `4 p w t_u` in `|Φ(U)|`,
and the epoch-size Chernoff exponent `exp(-Ω(p t_u n_min))`), which leave Corollary 3.3 and
the main theorem completely unchanged.
-/

public section

namespace Papers.arxiv_2603_25914

open Cslib Cslib.CellProbe Cslib.BitString Cslib.Probability.PMF PaperLib.InformationTheory
open scoped BigOperators ENNReal

/-- **New Simulation Theorem** (`main.tex` Theorem 3.1 & Claim 3.2 `cl:advantage_lower_bound`):
Given a dynamic cell-probe data structure `ds` for the Multiphase Problem for `f` with `m > 0`
queries, `n` updates, `cells ≤ 2 ^ w` cells of `w ≥ 1` bits, update time `t_u ≥ 1`, and query time
`t_tot ≥ 1`, and Chronogram parameters `β ≥ 2`, `ℓ ≥ 3` with `totalEpochSize β ℓ ≤ n`, and
sampling probability `p ∈ (0, 1/3)`:
there exists a 2.5-round Multiphase Communication Game protocol `P` satisfying exact message-length
bounds:
* `|U| ≤ (2 * w + 2) * t_u * n + n + log₂(ℓ + 1) + log₂(t_u * n + 1) + 1`,
* `|Φ(U)| ≤ n - n_min + 2 * w * (t_u * (β ^ ℓ / (β - 1)) + 2 * p * t_u * β ^ ℓ) + ...`,
* `|A_q| ≤ (2 * w + 1) * t_tot + K * log₂(t_tot + 1) + log₂(t_tot + 1) + 2`,
and achieving, for EVERY fixed database `vecS`, advantage at least
`(9/10) * (t_tot + 1)^(-K) * (p^K - exp(-(2 ln 2 - 1) * p * t_u * n_min))`,
where `K = 100 * t_tot / ℓ` and `n_min = β ^ (2 * ℓ / 3)`. -/
theorem new_simulation_theorem {m n cells w t_u t_tot : ℕ} [NeZero m]
    {f : BitString n → BitString n → Bool}
    (ds : MultiphaseDataStructure (m := m) f cells w t_u t_tot)
    (hcells : cells ≤ 2 ^ w) (hw : 1 ≤ w) (htu : 1 ≤ t_u) (httot : 1 ≤ t_tot)
    {β ℓ : ℕ} (hβ : 2 ≤ β) (hℓ : 3 ≤ ℓ) (hepoch : totalEpochSize β ℓ ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 3)
    (hβp : 2 * (w : ℝ) * (t_u : ℝ) / ((β : ℝ) - 1) + 4 * p * (w : ℝ) * (t_u : ℝ) ≤ 1 / 2) :
    let K : ℕ := 100 * t_tot / ℓ
    let iMin : ℕ := 2 * ℓ / 3
    let nMin : ℕ := β ^ iMin
    ∃ P : MultiphaseProtocol25 m n,
      P.HasMsgUBound ((2 * w + 2 : ℝ) * (t_u * n) + n +
        Real.logb 2 (ℓ + 1) + Real.logb 2 (t_u * n + 1) + 1) ∧
      P.HasMsgPhiBound ((n : ℝ) - (nMin : ℝ) / 2 +
        Real.logb 2 (ℓ + 1) + 2 * Real.logb 2 (t_u * n + 1) + 2) ∧
      P.HasMsgABound ((2 * w + 1 : ℝ) * t_tot + (K : ℝ) * Real.logb 2 (t_tot + 1) +
        Real.logb 2 (t_tot + 1) + 2) ∧
      ∀ vecS : Fin m → BitString n,
        (9 / 10 : ℝ) * ((t_tot + 1 : ℝ) ^ (-(K : ℝ))) *
          (p ^ K - Real.exp (-(2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ))) ≤
          P.advantageFixed f vecS := by
  classical
  intro K iMin nMin
  -- Epoch range `I = [iMin, ℓ]` (in epoch index `i ∈ {1, ..., ℓ}`).
  let I : Finset ℕ := Finset.Icc iMin ℓ
  have hI_card : ℓ / 3 ≤ I.card := by
    simp only [I, Nat.card_Icc, iMin]
    omega
  have hiMin_pos : 1 ≤ iMin := by dsimp [iMin]; omega
  have hβ_pos : 0 < β := by omega
  have hnMin_le_pow : nMin ≤ β ^ ℓ := Nat.pow_le_pow_right hβ_pos (by dsimp [iMin]; omega)
  have hpow_le_tot : β ^ ℓ ≤ totalEpochSize β ℓ := by
    have hmem : ℓ - 1 ∈ Finset.range ℓ := Finset.mem_range.mpr (by omega)
    calc β ^ ℓ = β ^ ((ℓ - 1) + 1) := by congr 1; omega
      _ ≤ ∑ k ∈ Finset.range ℓ, β ^ (k + 1) :=
        Finset.single_le_sum (f := fun k => β ^ (k + 1)) (fun _ _ => Nat.zero_le _) hmem
  have hpow_le_n : β ^ ℓ ≤ n := hpow_le_tot.trans hepoch
  have hnMin_le_n : nMin ≤ n := hnMin_le_pow.trans hpow_le_n
  -- Helper: segment index `j = ℓ + 1 - i` corresponding to epoch `i ∈ I`.
  let segOfEpoch (i : ℕ) : ℕ := ℓ + 1 - i
  let epochCellsOf (vecS : Fin m → BitString n) (X : BitString n) (i : ℕ) : Finset (Fin cells) :=
    (ds.toIndexedScheme vecS).lastCells (chronogramSeg β ℓ X) 0 (ds.preprocess vecS) (ℓ + 1)
      (segOfEpoch i)
  let laterCellsOf (vecS : Fin m → BitString n) (X : BitString n) (i : ℕ) : Finset (Fin cells) :=
    (ds.toIndexedScheme vecS).laterCells (chronogramSeg β ℓ X) 0 (ds.preprocess vecS) (ℓ + 1)
      (segOfEpoch i)
  let finalMemOf (vecS : Fin m → BitString n) (X : BitString n) : Mem cells w :=
    (ds.toIndexedScheme vecS).segMem (chronogramSeg β ℓ X) 0 (ds.preprocess vecS) (ℓ + 1)
  have hfinal_eq (vecS : Fin m → BitString n) (X : BitString n) :
      finalMemOf vecS X = ((ds.toIndexedScheme vecS).runSeq (updateOps X)).2 := by
    have hr := (ds.toIndexedScheme vecS).runInterval_flatMap_range (chronogramSeg β ℓ X) 0
      (ds.preprocess vecS) (ℓ + 1)
    rw [chronogramSeg_flatMap β ℓ hepoch X] at hr
    exact hr.1.symm
  -- Existence of good epoch `i* ∈ I` with `∑_q t_q[i*] ≤ m * (10 * t_tot / ℓ)`.
  have hexists_epoch (vecS : Fin m → BitString n) (X : BitString n) :
      ∃ i ∈ I,
        (∑ q : Fin m, epochProbeCount (epochCellsOf vecS X i) (ds.queryTree q)
          (finalMemOf vecS X) : ℝ) ≤ (m : ℝ) * (10 * (t_tot : ℝ) / (ℓ : ℝ)) := by
    have hdisj : (I : Set ℕ).PairwiseDisjoint (epochCellsOf vecS X) := by
      intro i₁ hi₁ i₂ hi₂ hne
      have h1 := Finset.mem_Icc.mp hi₁
      have h2 := Finset.mem_Icc.mp hi₂
      exact (ds.toIndexedScheme vecS).disjoint_lastCells (chronogramSeg β ℓ X) 0
        (ds.preprocess vecS) (show segOfEpoch i₁ < ℓ + 1 by dsimp [segOfEpoch]; omega)
        (show segOfEpoch i₂ < ℓ + 1 by dsimp [segOfEpoch]; omega)
        (by dsimp [segOfEpoch]; omega)
    have hsum_all :
        ∑ i ∈ I, ∑ q : Fin m,
          epochProbeCount (epochCellsOf vecS X i) (ds.queryTree q) (finalMemOf vecS X) ≤
          m * t_tot := by
      rw [Finset.sum_comm]
      calc ∑ q : Fin m, ∑ i ∈ I,
            epochProbeCount (epochCellsOf vecS X i) (ds.queryTree q) (finalMemOf vecS X)
          ≤ ∑ q : Fin m, (ds.queryTree q).probes (finalMemOf vecS X) :=
            Finset.sum_le_sum fun q _ =>
              sum_epochProbeCount_le_probes I (epochCellsOf vecS X) hdisj _ _
        _ ≤ ∑ _q : Fin m, t_tot :=
            Finset.sum_le_sum fun q _ =>
              ((ds.queryTree q).probes_le_depth _).trans (ds.query_depth_le q)
        _ = m * t_tot := by simp
    have hI_pos : 0 < I.card := by omega
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image I
      (fun i => ∑ q : Fin m,
        epochProbeCount (epochCellsOf vecS X i) (ds.queryTree q) (finalMemOf vecS X))
      (Finset.card_pos.mp hI_pos)
    refine ⟨i₀, hi₀, ?_⟩
    have hle_mul : I.card *
        (∑ q : Fin m,
          epochProbeCount (epochCellsOf vecS X i₀) (ds.queryTree q) (finalMemOf vecS X)) ≤
        m * t_tot := by
      calc I.card * _ = ∑ _i ∈ I, _ := by simp
        _ ≤ ∑ i ∈ I, _ := Finset.sum_le_sum fun i hi => hmin i hi
        _ ≤ m * t_tot := hsum_all
    have hle_R : (I.card : ℝ) *
        (∑ q : Fin m,
          (epochProbeCount (epochCellsOf vecS X i₀) (ds.queryTree q) (finalMemOf vecS X) : ℝ)) ≤
        (m : ℝ) * (t_tot : ℝ) := by
      have hR : (I.card : ℝ) *
          ((∑ q : Fin m,
            epochProbeCount (epochCellsOf vecS X i₀) (ds.queryTree q) (finalMemOf vecS X) : ℕ) :
            ℝ) ≤ (m : ℝ) * (t_tot : ℝ) := by exact_mod_cast hle_mul
      push_cast at hR
      exact hR
    have hI_R : (ℓ : ℝ) / 10 ≤ (I.card : ℝ) := by
      have : (ℓ : ℕ) ≤ 10 * I.card := by omega
      have hR : (ℓ : ℝ) ≤ 10 * (I.card : ℝ) := by exact_mod_cast this
      linarith
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
    have hsum_nonneg : (0 : ℝ) ≤ ∑ q : Fin m,
        (epochProbeCount (epochCellsOf vecS X i₀) (ds.queryTree q) (finalMemOf vecS X) : ℝ) := by
      positivity
    have hmul_le : ((ℓ : ℝ) / 10) *
        (∑ q : Fin m,
          (epochProbeCount (epochCellsOf vecS X i₀) (ds.queryTree q) (finalMemOf vecS X) : ℝ)) ≤
        (m : ℝ) * (t_tot : ℝ) :=
      (mul_le_mul_of_nonneg_right hI_R hsum_nonneg).trans hle_R
    rw [show (m : ℝ) * (10 * (t_tot : ℝ) / (ℓ : ℝ)) =
        ((m : ℝ) * (t_tot : ℝ)) / ((ℓ : ℝ) / 10) by field_simp]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  let chooseEpoch (vecS : Fin m → BitString n) (X : BitString n) : ℕ :=
    (hexists_epoch vecS X).choose
  -- Upper bounds on `|updatedCells|`, `|C_i|`, `|C_{<i}|`:
  let allUpdatedOf (vecS : Fin m → BitString n) (X : BitString n) : Finset (Fin cells) :=
    (ds.toIndexedScheme vecS).probedCellsSeq (updateOps X)
  have hallUpd_le (vecS : Fin m → BitString n) (X : BitString n) :
      (allUpdatedOf vecS X).card ≤ t_u * n := by
    have h1 := (ds.toIndexedScheme vecS).card_probedCellsInterval_le_probesInterval 0
      (ds.preprocess vecS) (updateOps X)
    have h2 := (ds.toIndexedScheme vecS).probesInterval_le_mul_length 0 (ds.preprocess vecS)
      (updateOps X) (fun t op _ => ds.update_depth_le t op)
    rw [updateOps_length] at h2
    exact h1.trans h2
  have hseg_sub_all (vecS : Fin m → BitString n) (X : BitString n) (j : ℕ) (hj : j < ℓ + 1) :
      (ds.toIndexedScheme vecS).segCells (chronogramSeg β ℓ X) 0 (ds.preprocess vecS) j ⊆
        allUpdatedOf vecS X := by
    have hrec : ∀ L : ℕ, ∀ k < L,
        (ds.toIndexedScheme vecS).segCells (chronogramSeg β ℓ X) 0 (ds.preprocess vecS) k ⊆
          (ds.toIndexedScheme vecS).probedCellsInterval 0 (ds.preprocess vecS)
            ((List.range L).flatMap (chronogramSeg β ℓ X)) := by
      intro L
      induction L with
      | zero => intro _ hk; omega
      | succ L ihL =>
        intro k hk
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          IndexedScheme.probedCellsInterval_append]
        have hr := (ds.toIndexedScheme vecS).runInterval_flatMap_range (chronogramSeg β ℓ X) 0
          (ds.preprocess vecS) L
        rw [hr.1, hr.2]
        by_cases hkL : k < L
        · exact (ihL k hkL).trans Finset.subset_union_left
        · have hkeq : k = L := by omega
          subst hkeq
          exact Finset.subset_union_right
    have := hrec (ℓ + 1) j hj
    rwa [chronogramSeg_flatMap β ℓ hepoch X] at this
  have hCi_le (vecS : Fin m → BitString n) (X : BitString n) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ ℓ) :
      (epochCellsOf vecS X i).card ≤ t_u * β ^ i := by
    have hsub := (ds.toIndexedScheme vecS).lastCells_subset_segCells (chronogramSeg β ℓ X) 0
      (ds.preprocess vecS) (ℓ + 1) (segOfEpoch i)
    have h1 := (Finset.card_le_card hsub).trans
      ((ds.toIndexedScheme vecS).card_probedCellsInterval_le_probesInterval _ _ _)
    have h2 := (ds.toIndexedScheme vecS).probesInterval_le_mul_length
      (IndexedScheme.segStart (chronogramSeg β ℓ X) 0 (segOfEpoch i))
      ((ds.toIndexedScheme vecS).segMem (chronogramSeg β ℓ X) 0 (ds.preprocess vecS) (segOfEpoch i))
      (chronogramSeg β ℓ X (segOfEpoch i))
      (fun t op _ => ds.update_depth_le t op)
    have hlen := chronogramSeg_length β ℓ hepoch X
      (show 1 ≤ segOfEpoch i by dsimp [segOfEpoch]; omega)
      (show segOfEpoch i ≤ ℓ by dsimp [segOfEpoch]; omega)
    rw [hlen, show ℓ + 1 - segOfEpoch i = i by dsimp [segOfEpoch]; omega] at h2
    exact h1.trans h2
  have hCi_sub_all (vecS : Fin m → BitString n) (X : BitString n) (i : ℕ)
      (hi1 : 1 ≤ i) (hi2 : i ≤ ℓ) :
      epochCellsOf vecS X i ⊆ allUpdatedOf vecS X :=
    ((ds.toIndexedScheme vecS).lastCells_subset_segCells _ _ _ _ _).trans
      (hseg_sub_all vecS X (segOfEpoch i) (by dsimp [segOfEpoch]; omega))
  have hlater_sub_all (vecS : Fin m → BitString n) (X : BitString n) (i : ℕ) :
      laterCellsOf vecS X i ⊆ allUpdatedOf vecS X := by
    intro c hc
    obtain ⟨k, _, hkL, hck⟩ :=
      ((ds.toIndexedScheme vecS).mem_laterCells (chronogramSeg β ℓ X) 0 (ds.preprocess vecS)).mp hc
    exact hseg_sub_all vecS X k hkL hck
  have hlater_le (vecS : Fin m → BitString n) (X : BitString n) (i : ℕ)
      (hi1 : 1 ≤ i) (hi2 : i ≤ ℓ) :
      (laterCellsOf vecS X i).card ≤ t_u * (β ^ i / (β - 1)) := by
    have h1 := (ds.toIndexedScheme vecS).card_laterCells_le (chronogramSeg β ℓ X) 0
      (ds.preprocess vecS) (d := t_u) (L := ℓ + 1) (j := segOfEpoch i)
      (fun _ _ t op _ => ds.update_depth_le t op)
    have hsum : ∑ k ∈ Finset.Ioo (segOfEpoch i) (ℓ + 1), (chronogramSeg β ℓ X k).length =
        ∑ r ∈ Finset.range (i - 1), β ^ (r + 1) := by
      have hbij : ∑ k ∈ Finset.Ioo (segOfEpoch i) (ℓ + 1), (chronogramSeg β ℓ X k).length =
          ∑ k ∈ Finset.Ioo (segOfEpoch i) (ℓ + 1), β ^ (ℓ + 1 - k) :=
        Finset.sum_congr rfl fun k hk => by
          have hk' := Finset.mem_Ioo.mp hk
          exact chronogramSeg_length β ℓ hepoch X (by dsimp [segOfEpoch] at hk'; omega)
            (by omega)
      rw [hbij]
      refine Finset.sum_bij (fun k _ => ℓ - k) ?_ ?_ ?_ ?_
      · intro k hk; have := Finset.mem_Ioo.mp hk
        exact Finset.mem_range.mpr (by dsimp [segOfEpoch] at this; omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1' := Finset.mem_Ioo.mp hk₁
        have h2' := Finset.mem_Ioo.mp hk₂
        omega
      · intro r hr
        have hr' := Finset.mem_range.mp hr
        refine ⟨ℓ - r, Finset.mem_Ioo.mpr ⟨by dsimp [segOfEpoch]; omega, by omega⟩, by omega⟩
      · intro k hk; have := Finset.mem_Ioo.mp hk; congr 1; omega
    rw [hsum] at h1
    have hgeom : ∑ r ∈ Finset.range (i - 1), β ^ (r + 1) ≤ β ^ i / (β - 1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (sum_pow_lt_div β i hβ)
    exact h1.trans (Nat.mul_le_mul_left t_u hgeom)
  -- Prefix bit-length of `X^{(>i)}` for `1 ≤ i ≤ ℓ`:
  let prefLen (i : ℕ) : ℕ :=
    (n - totalEpochSize β ℓ) + ∑ r ∈ Finset.range (ℓ - i), β ^ (ℓ - r)
  have hprefLen_le (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ ℓ) : prefLen i ≤ n - β ^ i := by
    have hsum_split : ∑ r ∈ Finset.range (ℓ - i), β ^ (ℓ - r) +
        ∑ r ∈ Finset.range i, β ^ (r + 1) = totalEpochSize β ℓ := by
      have htot : ∑ r ∈ Finset.range ℓ, β ^ (ℓ - r) = totalEpochSize β ℓ :=
        totalEpochSize_eq_sum_reflect β ℓ
      rw [← htot, ← Finset.sum_range_add_sum_Ico _ (show ℓ - i ≤ ℓ by omega)]
      congr 1
      refine Finset.sum_bij (fun r _ => ℓ - 1 - r) ?_ ?_ ?_ ?_
      · intro r hr; have := Finset.mem_range.mp hr
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro r₁ hr₁ r₂ hr₂ h
        have := Finset.mem_range.mp hr₁; have := Finset.mem_range.mp hr₂; omega
      · intro k hk; have := Finset.mem_Ico.mp hk
        exact ⟨ℓ - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr; have := Finset.mem_range.mp hr; congr 1; omega
    have hni_le : β ^ i ≤ ∑ r ∈ Finset.range i, β ^ (r + 1) := by
      have hmem : i - 1 ∈ Finset.range i := Finset.mem_range.mpr (by omega)
      calc β ^ i = β ^ ((i - 1) + 1) := by congr 1; omega
        _ ≤ ∑ r ∈ Finset.range i, β ^ (r + 1) :=
          Finset.single_le_sum (f := fun r => β ^ (r + 1)) (fun _ _ => Nat.zero_le _) hmem
    dsimp [prefLen]
    omega
  -- Per-epoch sampling & later-cell bounds:
  let EpochIdx : Type := { i : Fin (ℓ + 1) // iMin ≤ i.1 }
  let LltOf (i : ℕ) : ℕ := t_u * (β ^ i / (β - 1))
  let LsampOf (i : ℕ) : ℕ := Nat.floor (2 * p * (t_u * (β ^ i : ℝ)))
  have hLlt_le (i : ℕ) (hi : i ≤ ℓ) : LltOf i ≤ t_u * n := by
    have hdiv : β ^ i / (β - 1) ≤ β ^ i := Nat.div_le_self _ _
    exact Nat.mul_le_mul_left t_u
      ((hdiv.trans (Nat.pow_le_pow_right hβ_pos hi)).trans hpow_le_n)
  have hLsamp_le (i : ℕ) (hi : i ≤ ℓ) : LsampOf i ≤ t_u * n := by
    have h1 : (LsampOf i : ℝ) ≤ 2 * p * (t_u * (β ^ i : ℝ)) :=
      Nat.floor_le (by positivity)
    have h2 : 2 * p * (t_u * (β ^ i : ℝ)) ≤ (t_u * n : ℕ) := by
      have hbn : (β ^ i : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast ((Nat.pow_le_pow_right hβ_pos hi).trans hpow_le_n)
      push_cast
      calc 2 * p * ((t_u : ℝ) * (β : ℝ) ^ i)
          ≤ 1 * ((t_u : ℝ) * (n : ℝ)) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hbn (by positivity))
              (by positivity) (by norm_num)
        _ = (t_u : ℝ) * (n : ℝ) := one_mul _
    exact_mod_cast (h1.trans h2)
  -- Concrete finite message and randomness types for `P`:
  let MsgU_t : Type :=
    Fin (ℓ + 1) × BitString n ×
      BoundedList (Fin cells × Fin (2 ^ w) × Bool × Bool) (t_u * n)
  let MsgPhi_t : Type :=
    Option (Σ idx : EpochIdx, BitString (n - β ^ idx.1.1) ×
      BoundedList (Fin cells × Fin (2 ^ w)) (LltOf idx.1.1) ×
      BoundedList (Fin cells × Fin (2 ^ w)) (LsampOf idx.1.1))
  let SubsetChoice : Type := { R : Finset (Fin t_tot) // R.card ≤ K }
  let MsgA_t : Type :=
    Option (SubsetChoice × BoundedList (TraceStep cells w) t_tot × Bool)
  let RandPhi_t : Type := Fin cells → Bool
  let RandA_t : Type := SubsetChoice
  let RandB_t : Type := Bool
  -- Nonempty instances:
  have : Nonempty MsgU_t :=
    ⟨(⟨0, Nat.zero_lt_succ ℓ⟩, fun _ => false, ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩)⟩
  have : Nonempty MsgPhi_t := ⟨none⟩
  have : Nonempty SubsetChoice := ⟨⟨∅, by simp⟩⟩
  have : Nonempty MsgA_t := ⟨none⟩
  -- Merlin's function:
  let merlinFn (vecS : Fin m → BitString n) (X : BitString n) : MsgU_t :=
    let i := chooseEpoch vecS X
    let hi_le : i ≤ ℓ := (Finset.mem_Icc.mp (hexists_epoch vecS X).choose_spec.1).2
    let upd := allUpdatedOf vecS X
    let Ci := epochCellsOf vecS X i
    let later := laterCellsOf vecS X i
    let fm := finalMemOf vecS X
    let bl : BoundedList (Fin cells × Fin (2 ^ w) × Bool × Bool) (t_u * n) :=
      ⟨⟨upd.card, Nat.lt_succ_of_le (hallUpd_le vecS X)⟩,
        fun idx =>
          let c := (upd.orderEmbOfFin rfl) idx
          (c, fm c, decide (c ∈ Ci), decide (c ∈ later))⟩
    (⟨i, Nat.lt_succ_of_le hi_le⟩, X, bl)
  -- Helper to extract `(Ci, later, upd, val)` from `u : MsgU_t`:
  let extractFromU (u : MsgU_t) :
      Finset (Fin cells) × Finset (Fin cells) × Finset (Fin cells) ×
        (Fin cells → Fin (2 ^ w)) :=
    let bl := u.2.2
    let upd : Finset (Fin cells) := Finset.univ.image fun idx => (bl.2 idx).1
    let Ci : Finset (Fin cells) :=
      (Finset.univ.filter fun idx => (bl.2 idx).2.2.1 = true).image fun idx => (bl.2 idx).1
    let later : Finset (Fin cells) :=
      (Finset.univ.filter fun idx => (bl.2 idx).2.2.2 = true).image fun idx => (bl.2 idx).1
    let val : Fin cells → Fin (2 ^ w) := fun c =>
      (boundedListLookup ⟨bl.1, fun idx => ((bl.2 idx).1, (bl.2 idx).2.1)⟩ c).getD
        ⟨0, Nat.two_pow_pos w⟩
    (Ci, later, upd, val)
  -- Verify `extractFromU (merlinFn vecS X)` recovers the exact sets and values!
  have hextract_merlin (vecS : Fin m → BitString n) (X : BitString n) :
      let res := extractFromU (merlinFn vecS X)
      let i := chooseEpoch vecS X
      res.1 = epochCellsOf vecS X i ∧
      res.2.1 = laterCellsOf vecS X i ∧
      res.2.2.1 = allUpdatedOf vecS X ∧
      (∀ c ∈ allUpdatedOf vecS X, res.2.2.2 c = finalMemOf vecS X c) := by
    dsimp only [extractFromU, merlinFn]
    set i := chooseEpoch vecS X
    have hi_mem := (hexists_epoch vecS X).choose_spec.1
    have hi1 : 1 ≤ i := hiMin_pos.trans (Finset.mem_Icc.mp hi_mem).1
    have hi2 : i ≤ ℓ := (Finset.mem_Icc.mp hi_mem).2
    set upd := allUpdatedOf vecS X
    set Ci := epochCellsOf vecS X i
    set later := laterCellsOf vecS X i
    set fm := finalMemOf vecS X
    have hrange : ∀ c : Fin cells,
        (∃ idx : Fin upd.card, (upd.orderEmbOfFin rfl) idx = c) ↔ c ∈ upd := by
      intro c
      have hr : Set.range (upd.orderEmbOfFin rfl) = (upd : Set (Fin cells)) := by
        simp [Finset.range_orderEmbOfFin]
      rw [← Finset.mem_coe, ← hr]
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext c
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq]
      constructor
      · rintro ⟨idx, hci, rfl⟩; exact hci
      · intro hc
        obtain ⟨idx, hidx⟩ := (hrange c).mpr (hCi_sub_all vecS X i hi1 hi2 hc)
        exact ⟨idx, hidx.symm ▸ hc, hidx⟩
    · ext c
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq]
      constructor
      · rintro ⟨idx, hlat, rfl⟩; exact hlat
      · intro hc
        obtain ⟨idx, hidx⟩ := (hrange c).mpr (hlater_sub_all vecS X i hc)
        exact ⟨idx, hidx.symm ▸ hc, hidx⟩
    · ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact hrange c
    · intro c hc
      have hlook := boundedListLookup_finset upd fm (hallUpd_le vecS X) c
      change (boundedListLookup (finsetKVToBoundedList upd fm (hallUpd_le vecS X)) c).getD _ = fm c
      rw [hlook]
      split_ifs with h
      · rfl
      · exact absurd hc h
  -- Bob's Round-0.5 function `Φ(U, rPhi)`:
  let phiFn (u : MsgU_t) (rPhi : RandPhi_t) : MsgPhi_t :=
    let ext := extractFromU u
    let Ci := ext.1
    let later := ext.2.1
    let val := ext.2.2.2
    let sampSet := Ci.filter fun c => rPhi c = true
    if hi : iMin ≤ u.1.1 then
      if h1 : later.card ≤ LltOf u.1.1 then
        if h2 : sampSet.card ≤ LsampOf u.1.1 then
          some ⟨⟨u.1, hi⟩,
            (fun j : Fin (n - β ^ u.1.1) => u.2.1 ⟨j.1, by omega⟩,
            finsetKVToBoundedList later val h1,
            finsetKVToBoundedList sampSet val h2)⟩
        else none
      else none
    else none
  -- Alice's Round-1 function `alice vecS p rA q`:
  let aliceFn (vecS : Fin m → BitString n) (pMsg : MsgPhi_t) (rA : RandA_t) (q : Fin m) :
      MsgA_t :=
    match pMsg with
    | none => none
    | some ⟨iIdx, Xpref, blLater, blSamp⟩ =>
      let Xpad : BitString n := fun idx =>
        if h : idx.1 < n - β ^ iIdx.1.1 then Xpref ⟨idx.1, h⟩ else false
      let mBefore : Mem cells w :=
        (ds.toIndexedScheme vecS).segMem (chronogramSeg β ℓ Xpad) 0 (ds.preprocess vecS)
          (segOfEpoch iIdx.1.1)
      let mOverlay : Mem cells w := fun c => (boundedListLookup blLater c).getD (mBefore c)
      let sample : Fin cells → Option (Fin (2 ^ w)) := boundedListLookup blSamp
      let R : Finset ℕ := rA.1.image Fin.val
      match hsim : simTrace mOverlay sample R (ds.queryTree q) 0 ∅ with
      | none => none
      | some (tr, zOut) =>
        if hlen : tr.length ≤ t_tot then
          some (rA, listToBoundedList tr hlen, zOut)
        else none
  -- Bob's Round-2 function `bob X u p q a rB`:
  let bobFn (_X : BitString n) (u : MsgU_t) (pMsg : MsgPhi_t) (_q : Fin m) (aMsg : MsgA_t)
      (rB : RandB_t) : Bool :=
    match pMsg, aMsg with
    | some _, some (Rsub, trBl, zOut) =>
      let ext := extractFromU u
      let Ci := ext.1
      let upd := ext.2.2.1
      let val := ext.2.2.2
      let R : Finset ℕ := Rsub.1.image Fin.val
      let tr : List (TraceStep cells w) := List.ofFn trBl.2
      if bobVerifyTrace Ci upd val R tr 0 ∅ then zOut else rB
    | _, _ => rB
  -- Randomness distributions:
  let randPhiDist : PMF RandPhi_t := pi fun _ : Fin cells => bernoulliPMF p hp0.le (by linarith)
  let randADist : PMF RandA_t := uniformOfFintype SubsetChoice
  let randBDist : PMF RandB_t := uniformOfFintype Bool
  -- Assemble the 2.5-round protocol `P`:
  let P : MultiphaseProtocol25 m n :=
    { MsgU := MsgU_t
      MsgPhi := MsgPhi_t
      MsgA := MsgA_t
      RandPhi := RandPhi_t
      RandA := RandA_t
      RandB := RandB_t
      merlin := merlinFn
      phi := phiFn
      alice := aliceFn
      bob := bobFn
      randPhiDist := randPhiDist
      randADist := randADist
      randBDist := randBDist }
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · -- (1) `P.HasMsgUBound`:
    change Real.logb 2 (Fintype.card MsgU_t) ≤ _
    have hcard_entry :
        Fintype.card (Fin cells × Fin (2 ^ w) × Bool × Bool) ≤ 2 ^ (2 * w + 2) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      calc cells * (2 ^ w * (2 * 2))
          ≤ 2 ^ w * (2 ^ w * (2 * 2)) := Nat.mul_le_mul_right _ hcells
        _ = 2 ^ (2 * w + 2) := by
          rw [show 2 * w + 2 = w + w + 2 by omega, pow_add, pow_add]
          norm_num; ring
    have hcard_bl :
        Fintype.card (BoundedList (Fin cells × Fin (2 ^ w) × Bool × Bool) (t_u * n)) ≤
          (t_u * n + 1) * (2 ^ (2 * w + 2)) ^ (t_u * n) :=
      card_boundedList_le_of_card_le hcard_entry (Nat.one_le_two_pow) (t_u * n)
    have hcard_U : Fintype.card MsgU_t ≤
        (ℓ + 1) * 2 ^ n * ((t_u * n + 1) * 2 ^ ((2 * w + 2) * (t_u * n))) := by
      simp only [MsgU_t, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ]
      rw [← pow_mul] at hcard_bl
      calc (ℓ + 1) * (2 ^ n * Fintype.card (BoundedList _ (t_u * n)))
          ≤ (ℓ + 1) * (2 ^ n * ((t_u * n + 1) * 2 ^ ((2 * w + 2) * (t_u * n)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard_bl)
        _ = (ℓ + 1) * 2 ^ n * ((t_u * n + 1) * 2 ^ ((2 * w + 2) * (t_u * n))) := by ring
    have hcard_pos : (0 : ℝ) < (Fintype.card MsgU_t : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hcard_R : (Fintype.card MsgU_t : ℝ) ≤
        ((ℓ + 1 : ℝ) * (2 : ℝ) ^ n) *
          ((t_u * n + 1 : ℝ) * (2 : ℝ) ^ ((2 * w + 2) * (t_u * n))) := by
      exact_mod_cast hcard_U
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcard_pos hcard_R
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
    push_cast at hlog
    linarith
  · -- (2) `P.HasMsgPhiBound`:
    change Real.logb 2 (Fintype.card MsgPhi_t) ≤ _
    have hcard_pair : Fintype.card (Fin cells × Fin (2 ^ w)) ≤ 2 ^ (2 * w) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      calc cells * 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ hcells
        _ = 2 ^ (2 * w) := by rw [two_mul, pow_add]
    have hfiber : ∀ idx : EpochIdx,
        (Fintype.card (BitString (n - β ^ idx.1.1) ×
          BoundedList (Fin cells × Fin (2 ^ w)) (LltOf idx.1.1) ×
          BoundedList (Fin cells × Fin (2 ^ w)) (LsampOf idx.1.1)) : ℝ) ≤
        ((t_u * n + 1 : ℝ) * (t_u * n + 1 : ℝ)) * (2 : ℝ) ^ ((n : ℝ) - (nMin : ℝ) / 2) := by
      intro idx
      have hi1 : iMin ≤ idx.1.1 := idx.2
      have hi2 : idx.1.1 ≤ ℓ := Nat.lt_succ_iff.mp idx.1.2
      have hbi_le_n : β ^ idx.1.1 ≤ n :=
        (Nat.pow_le_pow_right hβ_pos hi2).trans hpow_le_n
      have hbl1 := card_boundedList_le_of_card_le hcard_pair Nat.one_le_two_pow (LltOf idx.1.1)
      have hbl2 := card_boundedList_le_of_card_le hcard_pair Nat.one_le_two_pow (LsampOf idx.1.1)
      rw [← pow_mul] at hbl1 hbl2
      have hbl1' : Fintype.card (BoundedList (Fin cells × Fin (2 ^ w)) (LltOf idx.1.1)) ≤
          (t_u * n + 1) * 2 ^ (2 * w * LltOf idx.1.1) :=
        hbl1.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hLlt_le idx.1.1 hi2) 1))
      have hbl2' : Fintype.card (BoundedList (Fin cells × Fin (2 ^ w)) (LsampOf idx.1.1)) ≤
          (t_u * n + 1) * 2 ^ (2 * w * LsampOf idx.1.1) :=
        hbl2.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hLsamp_le idx.1.1 hi2) 1))
      have hNat : Fintype.card (BitString (n - β ^ idx.1.1) ×
          BoundedList (Fin cells × Fin (2 ^ w)) (LltOf idx.1.1) ×
          BoundedList (Fin cells × Fin (2 ^ w)) (LsampOf idx.1.1)) ≤
          (t_u * n + 1) * (t_u * n + 1) *
            2 ^ (n - β ^ idx.1.1 + 2 * w * LltOf idx.1.1 + 2 * w * LsampOf idx.1.1) := by
        simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        calc 2 ^ (n - β ^ idx.1.1) * (Fintype.card _ * Fintype.card _)
            ≤ 2 ^ (n - β ^ idx.1.1) * (((t_u * n + 1) * 2 ^ (2 * w * LltOf idx.1.1)) *
                ((t_u * n + 1) * 2 ^ (2 * w * LsampOf idx.1.1))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hbl1' hbl2')
          _ = (t_u * n + 1) * (t_u * n + 1) *
                (2 ^ (n - β ^ idx.1.1) * 2 ^ (2 * w * LltOf idx.1.1) *
                  2 ^ (2 * w * LsampOf idx.1.1)) := by ring
          _ = _ := by rw [pow_add, pow_add]
      have hR : (Fintype.card (BitString (n - β ^ idx.1.1) ×
          BoundedList (Fin cells × Fin (2 ^ w)) (LltOf idx.1.1) ×
          BoundedList (Fin cells × Fin (2 ^ w)) (LsampOf idx.1.1)) : ℝ) ≤
          ((t_u * n + 1 : ℝ) * (t_u * n + 1 : ℝ)) *
            (2 : ℝ) ^ ((n - β ^ idx.1.1 + 2 * w * LltOf idx.1.1 +
              2 * w * LsampOf idx.1.1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        have : (Fintype.card _ : ℝ) ≤ (((t_u * n + 1) * (t_u * n + 1) *
            2 ^ (n - β ^ idx.1.1 + 2 * w * LltOf idx.1.1 + 2 * w * LsampOf idx.1.1) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hNat
        push_cast at this
        exact this
      refine hR.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity))
      have hsub_R : ((n - β ^ idx.1.1 : ℕ) : ℝ) = (n : ℝ) - (β : ℝ) ^ idx.1.1 := by
        rw [Nat.cast_sub hbi_le_n, Nat.cast_pow]
      have hLlt_R : (LltOf idx.1.1 : ℝ) ≤ (t_u : ℝ) * ((β : ℝ) ^ idx.1.1 / ((β : ℝ) - 1)) := by
        dsimp [LltOf]
        push_cast
        have hdiv_le : ((β ^ idx.1.1 / (β - 1) : ℕ) : ℝ) ≤
            ((β ^ idx.1.1 : ℕ) : ℝ) / ((β - 1 : ℕ) : ℝ) := Nat.cast_div_le
        have hsub_β : ((β - 1 : ℕ) : ℝ) = (β : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ β), Nat.cast_one]
        rw [hsub_β, Nat.cast_pow] at hdiv_le
        exact mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      have hLsamp_R : (LsampOf idx.1.1 : ℝ) ≤ 2 * p * (t_u : ℝ) * (β : ℝ) ^ idx.1.1 := by
        have := Nat.floor_le (show 0 ≤ 2 * p * ((t_u : ℝ) * (β ^ idx.1.1 : ℝ)) by positivity)
        dsimp [LsampOf]; linarith
      have hnMin_le_bi : (nMin : ℝ) ≤ (β : ℝ) ^ idx.1.1 := by
        have : nMin ≤ β ^ idx.1.1 := Nat.pow_le_pow_right hβ_pos hi1
        exact_mod_cast this
      have hmul_le : (2 * (w : ℝ) * (t_u : ℝ) / ((β : ℝ) - 1) + 4 * p * (w : ℝ) * (t_u : ℝ)) *
          (β : ℝ) ^ idx.1.1 ≤ (1 / 2 : ℝ) * (β : ℝ) ^ idx.1.1 :=
        mul_le_mul_of_nonneg_right hβp (by positivity)
      push_cast
      rw [hsub_R]
      have hw_nn : (0 : ℝ) ≤ 2 * (w : ℝ) := by positivity
      have hL1 := mul_le_mul_of_nonneg_left hLlt_R hw_nn
      have hL2 := mul_le_mul_of_nonneg_left hLsamp_R hw_nn
      have hcoeff : 2 * (w : ℝ) * ((t_u : ℝ) * ((β : ℝ) ^ idx.1.1 / ((β : ℝ) - 1))) +
          2 * (w : ℝ) * (2 * p * (t_u : ℝ) * (β : ℝ) ^ idx.1.1) =
          (2 * (w : ℝ) * (t_u : ℝ) / ((β : ℝ) - 1) + 4 * p * (w : ℝ) * (t_u : ℝ)) *
            (β : ℝ) ^ idx.1.1 := by ring
      linarith
    have hcard_R : (Fintype.card MsgPhi_t : ℝ) ≤
        2 * (((ℓ + 1 : ℝ) * ((t_u * n + 1 : ℝ) * (t_u * n + 1 : ℝ))) *
          (2 : ℝ) ^ ((n : ℝ) - (nMin : ℝ) / 2)) := by
      have : Nonempty EpochIdx := ⟨⟨⟨ℓ, Nat.lt_succ_self ℓ⟩, by dsimp [iMin]; omega⟩⟩
      have : Nonempty (Σ idx : EpochIdx, BitString (n - β ^ idx.1.1) ×
          BoundedList (Fin cells × Fin (2 ^ w)) (LltOf idx.1.1) ×
          BoundedList (Fin cells × Fin (2 ^ w)) (LsampOf idx.1.1)) :=
        ⟨⟨Classical.arbitrary EpochIdx,
          (fun _ => false, ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩,
            ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩)⟩⟩
      have hsig : (Fintype.card (Σ idx : EpochIdx, BitString (n - β ^ idx.1.1) ×
          BoundedList (Fin cells × Fin (2 ^ w)) (LltOf idx.1.1) ×
          BoundedList (Fin cells × Fin (2 ^ w)) (LsampOf idx.1.1)) : ℝ) ≤
          ((ℓ + 1 : ℝ) * ((t_u * n + 1 : ℝ) * (t_u * n + 1 : ℝ))) *
            (2 : ℝ) ^ ((n : ℝ) - (nMin : ℝ) / 2) := by
        rw [Fintype.card_sigma, Nat.cast_sum]
        calc ∑ idx : EpochIdx, (Fintype.card _ : ℝ)
            ≤ ∑ _idx : EpochIdx, (((t_u * n + 1 : ℝ) * (t_u * n + 1 : ℝ)) *
                (2 : ℝ) ^ ((n : ℝ) - (nMin : ℝ) / 2)) :=
              Finset.sum_le_sum fun idx _ => hfiber idx
          _ = (Fintype.card EpochIdx : ℝ) * (((t_u * n + 1 : ℝ) * (t_u * n + 1 : ℝ)) *
                (2 : ℝ) ^ ((n : ℝ) - (nMin : ℝ) / 2)) := by simp
          _ ≤ (ℓ + 1 : ℝ) * (((t_u * n + 1 : ℝ) * (t_u * n + 1 : ℝ)) *
                (2 : ℝ) ^ ((n : ℝ) - (nMin : ℝ) / 2)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hle : Fintype.card EpochIdx ≤ ℓ + 1 := by
                simpa [EpochIdx] using Fintype.card_subtype_le (fun i : Fin (ℓ + 1) => iMin ≤ i.1)
              exact_mod_cast hle
          _ = _ := by ring
      have hopt : Fintype.card MsgPhi_t ≤ 2 * Fintype.card (Σ idx : EpochIdx,
          BitString (n - β ^ idx.1.1) ×
            BoundedList (Fin cells × Fin (2 ^ w)) (LltOf idx.1.1) ×
            BoundedList (Fin cells × Fin (2 ^ w)) (LsampOf idx.1.1)) := by
        simp only [MsgPhi_t, Fintype.card_option]
        have hpos : 1 ≤ Fintype.card (Σ idx : EpochIdx, BitString (n - β ^ idx.1.1) ×
            BoundedList (Fin cells × Fin (2 ^ w)) (LltOf idx.1.1) ×
            BoundedList (Fin cells × Fin (2 ^ w)) (LsampOf idx.1.1)) := Fintype.card_pos
        omega
      have hoptR : (Fintype.card MsgPhi_t : ℝ) ≤ 2 * (Fintype.card (Σ idx : EpochIdx,
          BitString (n - β ^ idx.1.1) ×
            BoundedList (Fin cells × Fin (2 ^ w)) (LltOf idx.1.1) ×
            BoundedList (Fin cells × Fin (2 ^ w)) (LsampOf idx.1.1)) : ℝ) := by
        exact_mod_cast hopt
      linarith
    have hcard_pos : (0 : ℝ) < (Fintype.card MsgPhi_t : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcard_pos hcard_R
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_self_eq_one (by norm_num)] at hlog
    linarith
  · -- (3) `P.HasMsgABound`:
    change Real.logb 2 (Fintype.card MsgA_t) ≤ _
    have hcard_sub : Fintype.card SubsetChoice ≤ (t_tot + 1) ^ K :=
      card_powerset_le_card_le_pow t_tot K
    have hcard_tr : Fintype.card (TraceStep cells w) ≤ 2 ^ (2 * w + 1) :=
      card_traceStep_le hcells
    have hcard_bl := card_boundedList_le_of_card_le hcard_tr Nat.one_le_two_pow t_tot
    rw [← pow_mul] at hcard_bl
    have hcard_A : Fintype.card MsgA_t ≤
        4 * ((t_tot + 1) ^ K * ((t_tot + 1) * 2 ^ ((2 * w + 1) * t_tot))) := by
      have : Nonempty (BoundedList (TraceStep cells w) t_tot) :=
        ⟨⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩⟩
      simp only [MsgA_t, Fintype.card_option, Fintype.card_prod, Fintype.card_bool]
      have hpos : 1 ≤ Fintype.card SubsetChoice *
          (Fintype.card (BoundedList (TraceStep cells w) t_tot) * 2) :=
        Nat.mul_pos Fintype.card_pos (Nat.mul_pos Fintype.card_pos (by omega))
      have hmul : Fintype.card SubsetChoice *
          Fintype.card (BoundedList (TraceStep cells w) t_tot) ≤
          (t_tot + 1) ^ K * ((t_tot + 1) * 2 ^ ((2 * w + 1) * t_tot)) :=
        Nat.mul_le_mul hcard_sub hcard_bl
      have hmul2 : Fintype.card SubsetChoice *
          (Fintype.card (BoundedList (TraceStep cells w) t_tot) * 2) =
          2 * (Fintype.card SubsetChoice *
            Fintype.card (BoundedList (TraceStep cells w) t_tot)) := by
        ring
      omega
    have hcard_pos : (0 : ℝ) < (Fintype.card MsgA_t : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_R : (Fintype.card MsgA_t : ℝ) ≤
        4 * (((t_tot + 1 : ℝ) ^ K) * ((t_tot + 1 : ℝ) * (2 : ℝ) ^ ((2 * w + 1) * t_tot))) := by
      have : (Fintype.card MsgA_t : ℝ) ≤
          ((4 * ((t_tot + 1) ^ K * ((t_tot + 1) * 2 ^ ((2 * w + 1) * t_tot))) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcard_A
      push_cast at this
      linarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcard_pos hcard_R
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      show Real.logb 2 4 = 2 by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num] at hlog
    push_cast at hlog
    linarith
  · -- (4) Per-database advantage lower bound `∀ vecS, ... ≤ P.advantageFixed f vecS`:
    intro vecS
    -- Define the deterministic correctness predicate `accepts X q rPhi rA`:
    let accepts (X : BitString n) (q : Fin m) (rPhi : RandPhi_t) (rA : RandA_t) : Prop :=
      let u := merlinFn vecS X
      let pMsg := phiFn u rPhi
      let aMsg := aliceFn vecS pMsg rA q
      match pMsg, aMsg with
      | some _, some (Rsub, trBl, _) =>
        let ext := extractFromU u
        bobVerifyTrace ext.1 ext.2.2.1 ext.2.2.2 (Rsub.1.image Fin.val) (List.ofFn trBl.2) 0 ∅ =
          true
      | _, _ => False
    -- Soundness: for every `(X, q, rPhi, rA)`, summing over `rB` yields `1` if `accepts` else `0`!
    have hsum_rB : ∀ (X : BitString n) (q : Fin m) (rPhi : RandPhi_t) (rA : RandA_t),
        ∑ rB : Bool, (randBDist rB).toReal *
            (signVal (bobFn X (merlinFn vecS X) (phiFn (merlinFn vecS X) rPhi) q
              (aliceFn vecS (phiFn (merlinFn vecS X) rPhi) rA q) rB) *
              signVal (f (vecS q) X)) =
          if accepts X q rPhi rA then 1 else 0 := by
      intro X q rPhi rA
      have hrandB : ∀ b : Bool, (randBDist b).toReal = (1 / 2 : ℝ) := by
        intro b
        rw [show randBDist b = ((Fintype.card Bool : ℝ≥0∞)⁻¹) from uniformOfFintype_apply b,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_bool]
        norm_num
      have hzero_rB : ∑ rB : Bool, (randBDist rB).toReal *
          (signVal rB * signVal (f (vecS q) X)) = 0 := by
        rw [Fintype.sum_bool, hrandB true, hrandB false]
        simp only [signVal, Bool.false_eq_true, ↓reduceIte]
        ring
      set u := merlinFn vecS X
      rcases Option.eq_none_or_eq_some (phiFn u rPhi) with hp | ⟨pTuple, hp⟩
      · have hbob : ∀ rB : Bool,
            bobFn X u (phiFn u rPhi) q (aliceFn vecS (phiFn u rPhi) rA q) rB = rB := fun rB => by
          dsimp only [bobFn]; rw [hp]
        have hacc : ¬accepts X q rPhi rA := by dsimp only [accepts]; rw [hp]; exact id
        simp_rw [hbob]
        rw [hzero_rB]
        simp only [hacc, ↓reduceIte]
      · rcases Option.eq_none_or_eq_some (aliceFn vecS (some pTuple) rA q) with ha | ⟨aTuple, ha⟩
        · have hbob : ∀ rB : Bool,
              bobFn X u (phiFn u rPhi) q (aliceFn vecS (phiFn u rPhi) rA q) rB = rB := fun rB => by
            dsimp only [bobFn]; rw [hp, ha]
          have hacc : ¬accepts X q rPhi rA := by dsimp only [accepts]; rw [hp, ha]; exact id
          simp_rw [hbob]
          rw [hzero_rB]
          simp only [hacc, ↓reduceIte]
        · rcases aTuple with ⟨Rsub, trBl, zOut⟩
          by_cases hver : bobVerifyTrace (extractFromU u).1 (extractFromU u).2.2.1
              (extractFromU u).2.2.2 (Rsub.1.image Fin.val) (List.ofFn trBl.2) 0 ∅ = true
          · have hbob : ∀ rB : Bool,
                bobFn X u (phiFn u rPhi) q (aliceFn vecS (phiFn u rPhi) rA q) rB = zOut :=
              fun rB => by dsimp only [bobFn]; rw [hp, ha]; simp only [hver, ↓reduceIte]
            have hacc : accepts X q rPhi rA := by dsimp only [accepts]; rw [hp, ha]; exact hver
            simp_rw [hbob]
            simp only [hacc, ↓reduceIte]
            -- Prove `zOut = f (vecS q) X` via `simTrace_verify_sound_gen`!
            rcases pTuple with ⟨iIdx, Xpref, blLater, blSamp⟩
            have hphi_eq : phiFn u rPhi = some ⟨iIdx, Xpref, blLater, blSamp⟩ := hp
            dsimp only [phiFn] at hphi_eq
            split_ifs at hphi_eq with hi h1 h2
            have hinj := Option.some.inj hphi_eq
            obtain ⟨rfl, hrest⟩ := Sigma.mk.inj_iff.mp hinj
            have hrest' := eq_of_heq hrest
            have h1' := (Prod.mk.inj hrest').1
            have h2' := Prod.mk.inj (Prod.mk.inj hrest').2
            rcases h1' with rfl
            rcases h2' with ⟨rfl, rfl⟩
            -- Unpack `aliceFn` to get `simTrace ... = some (tr, zOut)`:
            dsimp only [aliceFn] at ha
            split at ha
            · simp at ha
            · rename_i tr zOut' hsim
              have hlen : tr.length ≤ t_tot := by
                by_contra h
                simp [h] at ha
              simp only [hlen, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at ha
              rcases ha with ⟨rfl, hbl_eq, rfl⟩
              rw [← hbl_eq, ofFn_listToBoundedList] at hver
              -- Verify the 3 hypotheses of `simTrace_verify_sound_gen`:
              have hext := hextract_merlin vecS X
              dsimp only [u, merlinFn] at hext
              set i := chooseEpoch vecS X
              have hi_mem := (hexists_epoch vecS X).choose_spec.1
              have hi1 : 1 ≤ i := hiMin_pos.trans (Finset.mem_Icc.mp hi_mem).1
              have hi2 : i ≤ ℓ := (Finset.mem_Icc.mp hi_mem).2
              have hupd_hyp : ∀ c ∈ (extractFromU u).2.2.1, c ∉ (∅ : Finset (Fin cells)) →
                  (extractFromU u).2.2.2 c = finalMemOf vecS X c := by
                intro c hc _
                exact hext.2.2.2 c (hext.2.2.1 ▸ hc)
              have hsamp_hyp : ∀ c v, c ∉ (∅ : Finset (Fin cells)) →
                  boundedListLookup (finsetKVToBoundedList
                    ((extractFromU u).1.filter fun c => rPhi c = true)
                    (extractFromU u).2.2.2 h2) c = some v →
                  c ∈ (extractFromU u).1 ∧ v = finalMemOf vecS X c := by
                intro c v _ hlook
                rw [boundedListLookup_finset] at hlook
                split_ifs at hlook with hmem
                have hci : c ∈ (extractFromU u).1 := (Finset.mem_filter.mp hmem).1
                have hv : v = (extractFromU u).2.2.2 c := (Option.some.inj hlook).symm
                refine ⟨hci, hv.trans (hext.2.2.2 c (hCi_sub_all vecS X i hi1 hi2 (hext.1 ▸ hci)))⟩
              have hover_hyp : ∀ c, c ∉ (extractFromU u).1 ∨ c ∈ (∅ : Finset (Fin cells)) →
                  ((boundedListLookup (finsetKVToBoundedList (extractFromU u).2.1
                    (extractFromU u).2.2.2 h1) c).getD
                    ((ds.toIndexedScheme vecS).segMem
                      (chronogramSeg β ℓ (fun idx =>
                        if h : idx.1 < n - β ^ u.1.1 then u.2.1 ⟨idx.1, by omega⟩ else false))
                      0 (ds.preprocess vecS) (segOfEpoch u.1.1) c)) = finalMemOf vecS X c := by
                intro c hc
                have hnotCi : c ∉ epochCellsOf vecS X i := by
                  rcases hc with h | h
                  · rwa [← hext.1]
                  · simp at h
                have hpref_agree : ∀ k < segOfEpoch i,
                    chronogramSeg β ℓ (fun idx =>
                      if h : idx.1 < n - β ^ i then X ⟨idx.1, by omega⟩ else false) k =
                    chronogramSeg β ℓ X k :=
                  chronogramSeg_eq_of_prefix β ℓ _ X
                    (show 1 ≤ segOfEpoch i by dsimp [segOfEpoch]; omega)
                    (show segOfEpoch i ≤ ℓ by dsimp [segOfEpoch]; omega)
                    (fun idx hidx => by
                      have hseg : segOfEpoch i - 1 = ℓ - i := by dsimp [segOfEpoch]; omega
                      rw [hseg] at hidx
                      have hlt : idx.1 < n - β ^ i := lt_of_lt_of_le hidx (hprefLen_le i hi1 hi2)
                      simp [hlt])
                have hmBefore_eq :
                    (ds.toIndexedScheme vecS).segMem
                      (chronogramSeg β ℓ (fun idx =>
                        if h : idx.1 < n - β ^ i then X ⟨idx.1, by omega⟩ else false))
                      0 (ds.preprocess vecS) (segOfEpoch i) =
                    (ds.toIndexedScheme vecS).segMem (chronogramSeg β ℓ X) 0
                      (ds.preprocess vecS) (segOfEpoch i) :=
                  (ds.toIndexedScheme vecS).segMem_congr 0 (ds.preprocess vecS) hpref_agree
                change ((boundedListLookup (finsetKVToBoundedList (extractFromU u).2.1
                    (extractFromU u).2.2.2 h1) c).getD
                    ((ds.toIndexedScheme vecS).segMem
                      (chronogramSeg β ℓ (fun idx =>
                        if h : idx.1 < n - β ^ i then X ⟨idx.1, by omega⟩ else false))
                      0 (ds.preprocess vecS) (segOfEpoch i) c)) = finalMemOf vecS X c
                rw [hmBefore_eq, boundedListLookup_finset]
                by_cases hlat : c ∈ laterCellsOf vecS X i
                · have hlat' : c ∈ (extractFromU u).2.1 := hext.2.1.symm ▸ hlat
                  simp only [hlat', ↓reduceIte, Option.getD_some]
                  exact hext.2.2.2 c (hlater_sub_all vecS X i hlat)
                · have hlat' : c ∉ (extractFromU u).2.1 := hext.2.1.symm ▸ hlat
                  simp only [hlat', ↓reduceIte, Option.getD_none]
                  have hov := (ds.toIndexedScheme vecS).overlayMem_eq_of_notMem_lastCells
                    (seg := chronogramSeg β ℓ X) (t₀ := 0) (m₀ := ds.preprocess vecS)
                    (show segOfEpoch i < ℓ + 1 by dsimp [segOfEpoch]; omega) hnotCi
                  have hov2 := (ds.toIndexedScheme vecS).overlayMem_eq_segMem_of_notMem_laterCells
                    (seg := chronogramSeg β ℓ X) (t₀ := 0) (m₀ := ds.preprocess vecS)
                    (L := ℓ + 1) (j := segOfEpoch i) hlat
                  exact hov2.symm.trans hov
              have hsound := simTrace_verify_sound_gen (extractFromU u).1 (extractFromU u).2.2.1
                (extractFromU u).2.2.2 _ (rA.1.image Fin.val) (ds.queryTree q) _ (finalMemOf vecS X)
                0 ∅ tr zOut' hupd_hyp hsamp_hyp hover_hyp hsim hver
              have hz : zOut' = f (vecS q) X := by
                have h2snd := congrArg Prod.snd hsound
                rw [probeTrace_snd, hfinal_eq] at h2snd
                exact h2snd.trans (ds.correct vecS X q)
              rw [hz]
              rw [Fintype.sum_bool, hrandB true, hrandB false]
              simp only [signVal_mul_self]
              ring
          · have hbob : ∀ rB : Bool,
                bobFn X u (phiFn u rPhi) q (aliceFn vecS (phiFn u rPhi) rA q) rB = rB :=
              fun rB => by
                dsimp only [bobFn]; rw [hp, ha]
                have hfalse : bobVerifyTrace (extractFromU u).1 (extractFromU u).2.2.1
                    (extractFromU u).2.2.2 (Rsub.1.image Fin.val) (List.ofFn trBl.2) 0 ∅ = false :=
                  Bool.eq_false_iff.mpr hver
                simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
            have hacc : ¬accepts X q rPhi rA := by dsimp only [accepts]; rw [hp, ha]; exact hver
            simp_rw [hbob]
            rw [hzero_rB]
            simp only [hacc, ↓reduceIte]
    -- Rewrite `P.advantageFixed f vecS` as the average of `if accepts ... then 1 else 0`:
    have hadv_eq : P.advantageFixed f vecS =
        ∑ X : BitString n, ((uniformOfFintype (BitString n)) X).toReal *
          ∑ q : Fin m, ((uniformOfFintype (Fin m)) q).toReal *
            ∑ rPhi : RandPhi_t, (randPhiDist rPhi).toReal *
              ∑ rA : RandA_t, (randADist rA).toReal *
                (if accepts X q rPhi rA then 1 else 0) := by
      rw [P.advantageFixed_eq_sum_nested f vecS]
      refine Finset.sum_congr rfl fun X _ => congrArg _ ?_
      refine Finset.sum_congr rfl fun q _ => congrArg _ ?_
      refine Finset.sum_congr rfl fun rPhi _ => congrArg _ ?_
      refine Finset.sum_congr rfl fun rA _ => congrArg _ ?_
      exact hsum_rB X q rPhi rA
    rw [hadv_eq]
    -- Lower-bound the inner sum for each `X : BitString n`!
    have hperX : ∀ X : BitString n,
        (9 / 10 : ℝ) * ((t_tot + 1 : ℝ) ^ (-(K : ℝ))) *
          (p ^ K - Real.exp (-(2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ))) ≤
        ∑ q : Fin m, ((uniformOfFintype (Fin m)) q).toReal *
          ∑ rPhi : RandPhi_t, (randPhiDist rPhi).toReal *
            ∑ rA : RandA_t, (randADist rA).toReal *
              (if accepts X q rPhi rA then 1 else 0) := by
      intro X
      set i := chooseEpoch vecS X
      have hi_mem := (hexists_epoch vecS X).choose_spec.1
      have hi_sum := (hexists_epoch vecS X).choose_spec.2
      have hi1 : 1 ≤ i := hiMin_pos.trans (Finset.mem_Icc.mp hi_mem).1
      have hi2 : i ≤ ℓ := (Finset.mem_Icc.mp hi_mem).2
      let goodQ : Finset (Fin m) :=
        Finset.univ.filter fun q =>
          epochProbeCount (epochCellsOf vecS X i) (ds.queryTree q) (finalMemOf vecS X) ≤ K
      -- Markov's inequality on `goodQ`: `9/10 ≤ |goodQ| / m`.
      let epc (q : Fin m) : ℕ :=
        epochProbeCount (epochCellsOf vecS X i) (ds.queryTree q) (finalMemOf vecS X)
      have hgoodQ_card : (9 / 10 : ℝ) * (m : ℝ) ≤ (goodQ.card : ℝ) := by
        have hbad : ((Finset.univ.filter fun q : Fin m => K < epc q).card : ℝ) * ((K : ℝ) + 1) ≤
            (m : ℝ) * (10 * (t_tot : ℝ) / (ℓ : ℝ)) := by
          have hNat : (Finset.univ.filter fun q : Fin m => K < epc q).card * (K + 1) ≤
              ∑ q : Fin m, epc q := by
            calc _ = ∑ _q ∈ Finset.univ.filter _, (K + 1) := by simp
              _ ≤ ∑ q ∈ Finset.univ.filter _, epc q :=
                  Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2
              _ ≤ ∑ q : Fin m, epc q :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          have hR : ((Finset.univ.filter fun q : Fin m => K < epc q).card : ℝ) * ((K : ℝ) + 1) ≤
              (∑ q : Fin m, epc q : ℝ) := by
            exact_mod_cast hNat
          exact hR.trans hi_sum
        have hK1 : 100 * (t_tot : ℝ) / (ℓ : ℝ) < (K : ℝ) + 1 := by
          have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
          have hdiv : (100 * t_tot : ℕ) < (K + 1) * ℓ := by
            rw [add_mul, one_mul]
            exact Nat.lt_div_mul_add (a := 100 * t_tot) (b := ℓ) (by omega)
          have hdivR : (100 * (t_tot : ℝ)) < ((K : ℝ) + 1) * (ℓ : ℝ) := by exact_mod_cast hdiv
          exact (div_lt_iff₀ hℓ_pos).mpr hdivR
        have hbad_le : ((Finset.univ.filter fun q : Fin m => K < epc q).card : ℝ) ≤
            (m : ℝ) / 10 := by
          have h10 : (0 : ℝ) < 10 * (t_tot : ℝ) / (ℓ : ℝ) := by positivity
          have h1 : ((Finset.univ.filter fun q : Fin m => K < epc q).card : ℝ) *
                (100 * (t_tot : ℝ) / (ℓ : ℝ)) ≤
              (m : ℝ) * (10 * (t_tot : ℝ) / (ℓ : ℝ)) :=
            (mul_le_mul_of_nonneg_left hK1.le (Nat.cast_nonneg _)).trans hbad
          have h100_eq : 100 * (t_tot : ℝ) / (ℓ : ℝ) = 10 * (10 * (t_tot : ℝ) / (ℓ : ℝ)) := by ring
          rw [h100_eq] at h1
          have h2 : (((Finset.univ.filter fun q : Fin m => K < epc q).card : ℝ) * 10 - (m : ℝ)) *
              (10 * (t_tot : ℝ) / (ℓ : ℝ)) ≤ 0 := by linarith
          nlinarith
        have hsplit_card : (goodQ.card : ℝ) +
            ((Finset.univ.filter fun q : Fin m => K < epc q).card : ℝ) = (m : ℝ) := by
          have hNat := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
            (fun q => epc q ≤ K)
          have hnot : (Finset.univ.filter fun q : Fin m => ¬(epc q ≤ K)) =
              Finset.univ.filter fun q : Fin m => K < epc q := by
            ext q; simp
          rw [hnot, Finset.card_univ, Fintype.card_fin] at hNat
          exact_mod_cast hNat
        linarith
      -- For every good `q ∈ goodQ`, lower-bound the `(rPhi, rA)` expectation!
      have hperQ : ∀ q ∈ goodQ,
          ((t_tot + 1 : ℝ) ^ (-(K : ℝ))) *
            (p ^ K - Real.exp (-(2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ))) ≤
          ∑ rPhi : RandPhi_t, (randPhiDist rPhi).toReal *
            ∑ rA : RandA_t, (randADist rA).toReal *
              (if accepts X q rPhi rA then 1 else 0) := by
        intro q hq
        have hqK : epc q ≤ K := (Finset.mem_filter.mp hq).2
        -- Construct the true subset `R_true : SubsetChoice`:
        let R_true_nat : Finset ℕ :=
          trueEpochProbeTimes (epochCellsOf vecS X i) (ds.queryTree q) (finalMemOf vecS X) 0 ∅
        have hR_bound : ∀ s ∈ R_true_nat, s < t_tot := by
          intro s hs
          have h1 := (mem_trueEpochProbeTimes_bounds _ _ _ 0 ∅ hs).2
          have h2 :=
            ((ds.queryTree q).probes_le_depth (finalMemOf vecS X)).trans (ds.query_depth_le q)
          omega
        let R_true_fin : Finset (Fin t_tot) :=
          R_true_nat.attach.image fun s => ⟨s.1, hR_bound s.1 s.2⟩
        have hR_img : R_true_fin.image Fin.val = R_true_nat := by
          ext s
          simp only [R_true_fin, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · rintro ⟨_, ⟨s', hs', rfl⟩, rfl⟩; exact hs'
          · intro hs; exact ⟨⟨s, hR_bound s hs⟩, ⟨s, hs, rfl⟩, rfl⟩
        have hR_card : R_true_fin.card ≤ K := by
          have hinj : Set.InjOn Fin.val (R_true_fin : Set (Fin t_tot)) := fun _ _ _ _ h => Fin.ext h
          rw [← Finset.card_image_of_injOn hinj, hR_img]
          exact (card_trueEpochProbeTimes_le _ _ _ 0 ∅).trans hqK
        let R_true : SubsetChoice := ⟨R_true_fin, hR_card⟩
        -- For every `rPhi` satisfying `Hit ∧ NoAbort`, `accepts X q rPhi R_true` holds!
        let T_read : Finset (Fin cells) :=
          trueEpochReadCells (epochCellsOf vecS X i) (ds.queryTree q) (finalMemOf vecS X) ∅
        have hT_card : T_read.card ≤ K :=
          (card_trueEpochReadCells_le _ _ _ 0 ∅).trans
            ((card_trueEpochProbeTimes_le _ _ _ 0 ∅).trans hqK)
        let evHit : Set RandPhi_t := {rPhi | ∀ c ∈ T_read, rPhi c = true}
        let evNoAbort : Set RandPhi_t :=
          {rPhi | ((epochCellsOf vecS X i).filter fun c => rPhi c = true).card ≤ LsampOf i}
        have hgood_rPhi : ∀ rPhi ∈ evHit ∩ evNoAbort, accepts X q rPhi R_true := by
          intro rPhi ⟨hHit, hNoAb⟩
          dsimp only [accepts]
          set u := merlinFn vecS X
          have hext := hextract_merlin vecS X
          dsimp only [u, merlinFn] at hext
          have hi_ge : iMin ≤ u.1.1 := (Finset.mem_Icc.mp hi_mem).1
          have h1 : (extractFromU u).2.1.card ≤ LltOf u.1.1 := by
            rw [hext.2.1]; exact hlater_le vecS X i hi1 hi2
          have h2 : ((extractFromU u).1.filter fun c => rPhi c = true).card ≤ LsampOf u.1.1 := by
            rw [hext.1]; exact hNoAb
          have hphi_eq : phiFn u rPhi =
              some ⟨⟨u.1, hi_ge⟩,
                (fun j : Fin (n - β ^ u.1.1) => u.2.1 ⟨j.1, by omega⟩,
                finsetKVToBoundedList (extractFromU u).2.1 (extractFromU u).2.2.2 h1,
                finsetKVToBoundedList ((extractFromU u).1.filter fun c => rPhi c = true)
                  (extractFromU u).2.2.2 h2)⟩ := by
            dsimp only [phiFn]; simp only [hi_ge, h1, h2, ↓reduceDIte]
          rw [hphi_eq]
          -- Apply `simTrace_verify_complete`!
          have hupd_hyp : ∀ c ∈ (extractFromU u).2.2.1, c ∉ (∅ : Finset (Fin cells)) →
              (extractFromU u).2.2.2 c = finalMemOf vecS X c := by
            intro c hc _; exact hext.2.2.2 c (hext.2.2.1 ▸ hc)
          have hsamp_hit : ∀ c ∈ trueEpochReadCells (extractFromU u).1 (ds.queryTree q)
              (finalMemOf vecS X) ∅,
              boundedListLookup (finsetKVToBoundedList
                ((extractFromU u).1.filter fun c => rPhi c = true)
                (extractFromU u).2.2.2 h2) c = some (finalMemOf vecS X c) := by
            intro c hc
            have hc' : c ∈ T_read := by dsimp only [T_read]; rwa [← hext.1]
            have hci : c ∈ (extractFromU u).1 := (mem_trueEpochReadCells_spec _ _ _ _ hc).1
            have hmem : c ∈ (extractFromU u).1.filter fun c => rPhi c = true :=
              Finset.mem_filter.mpr ⟨hci, hHit c hc'⟩
            rw [boundedListLookup_finset]
            simp only [hmem, ↓reduceIte]
            exact congrArg some (hext.2.2.2 c (hCi_sub_all vecS X i hi1 hi2 (hext.1 ▸ hci)))
          have hover_hyp : ∀ c, c ∉ (extractFromU u).1 ∨ c ∈ (∅ : Finset (Fin cells)) →
              ((boundedListLookup (finsetKVToBoundedList (extractFromU u).2.1
                (extractFromU u).2.2.2 h1) c).getD
                ((ds.toIndexedScheme vecS).segMem
                  (chronogramSeg β ℓ (fun idx =>
                    if h : idx.1 < n - β ^ u.1.1 then u.2.1 ⟨idx.1, by omega⟩ else false))
                  0 (ds.preprocess vecS) (segOfEpoch u.1.1) c)) = finalMemOf vecS X c := by
            intro c hc
            have hnotCi : c ∉ epochCellsOf vecS X i := by
              rcases hc with h | h
              · rwa [← hext.1]
              · simp at h
            have hpref_agree : ∀ k < segOfEpoch i,
                chronogramSeg β ℓ (fun idx =>
                  if h : idx.1 < n - β ^ i then X ⟨idx.1, by omega⟩ else false) k =
                chronogramSeg β ℓ X k :=
              chronogramSeg_eq_of_prefix β ℓ _ X
                (show 1 ≤ segOfEpoch i by dsimp [segOfEpoch]; omega)
                (show segOfEpoch i ≤ ℓ by dsimp [segOfEpoch]; omega)
                (fun idx hidx => by
                  have hseg : segOfEpoch i - 1 = ℓ - i := by dsimp [segOfEpoch]; omega
                  rw [hseg] at hidx
                  have hlt : idx.1 < n - β ^ i := lt_of_lt_of_le hidx (hprefLen_le i hi1 hi2)
                  simp [hlt])
            have hmBefore_eq :=
              (ds.toIndexedScheme vecS).segMem_congr 0 (ds.preprocess vecS) hpref_agree
            change ((boundedListLookup (finsetKVToBoundedList (extractFromU u).2.1
                (extractFromU u).2.2.2 h1) c).getD
                ((ds.toIndexedScheme vecS).segMem
                  (chronogramSeg β ℓ (fun idx =>
                    if h : idx.1 < n - β ^ i then X ⟨idx.1, by omega⟩ else false))
                  0 (ds.preprocess vecS) (segOfEpoch i) c)) = finalMemOf vecS X c
            rw [hmBefore_eq, boundedListLookup_finset]
            by_cases hlat : c ∈ laterCellsOf vecS X i
            · have hlat' : c ∈ (extractFromU u).2.1 := hext.2.1.symm ▸ hlat
              simp only [hlat', ↓reduceIte, Option.getD_some]
              exact hext.2.2.2 c (hlater_sub_all vecS X i hlat)
            · have hlat' : c ∉ (extractFromU u).2.1 := hext.2.1.symm ▸ hlat
              simp only [hlat', ↓reduceIte, Option.getD_none]
              have hov := (ds.toIndexedScheme vecS).overlayMem_eq_of_notMem_lastCells
                (seg := chronogramSeg β ℓ X) (t₀ := 0) (m₀ := ds.preprocess vecS)
                (show segOfEpoch i < ℓ + 1 by dsimp [segOfEpoch]; omega) hnotCi
              have hov2 := (ds.toIndexedScheme vecS).overlayMem_eq_segMem_of_notMem_laterCells
                (seg := chronogramSeg β ℓ X) (t₀ := 0) (m₀ := ds.preprocess vecS)
                (L := ℓ + 1) (j := segOfEpoch i) hlat
              exact hov2.symm.trans hov
          have hcomp := simTrace_verify_complete (extractFromU u).1 (extractFromU u).2.2.1
            (extractFromU u).2.2.2 _ (ds.queryTree q) _ (finalMemOf vecS X) 0 ∅
            hupd_hyp hsamp_hit hover_hyp
          have hR_eq : R_true.1.image Fin.val =
              trueEpochProbeTimes (extractFromU u).1 (ds.queryTree q) (finalMemOf vecS X) 0 ∅ := by
            rw [hext.1]; exact hR_img
          have hlen_tr : (probeTrace (ds.queryTree q) (finalMemOf vecS X)).1.length ≤ t_tot := by
            rw [probeTrace_length]
            exact ((ds.queryTree q).probes_le_depth _).trans (ds.query_depth_le q)
          dsimp only [aliceFn]
          rw [hR_eq, hcomp.1]
          simp only [hlen_tr, ↓reduceDIte, ofFn_listToBoundedList]
          rw [hR_eq]
          exact hcomp.2
        -- Lower-bound the inner `rA` sum by the single term `rA = R_true`:
        have hstep1 : (randADist R_true).toReal *
            ∑ rPhi : RandPhi_t, (randPhiDist rPhi).toReal *
              (if rPhi ∈ evHit ∩ evNoAbort then (1 : ℝ) else 0) ≤
            ∑ rPhi : RandPhi_t, (randPhiDist rPhi).toReal *
              ∑ rA : RandA_t, (randADist rA).toReal *
                (if accepts X q rPhi rA then 1 else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun rPhi _ => ?_
          rw [← mul_assoc, mul_comm (randADist R_true).toReal, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hsingle : (randADist R_true).toReal *
              (if accepts X q rPhi R_true then (1 : ℝ) else 0) ≤
              ∑ rA : RandA_t, (randADist rA).toReal *
                (if accepts X q rPhi rA then 1 else 0) :=
            Finset.single_le_sum (f := fun rA : RandA_t => (randADist rA).toReal *
                (if accepts X q rPhi rA then (1 : ℝ) else 0))
              (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
              (Finset.mem_univ R_true)
          refine le_trans ?_ hsingle
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases h : rPhi ∈ evHit ∩ evNoAbort
          · simp [h, hgood_rPhi rPhi h]
          · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
        -- Lower-bound `(randADist R_true).toReal ≥ (t_tot + 1) ^ (-K)`:
        have hrandA_ge : ((t_tot + 1 : ℝ) ^ (-(K : ℝ))) ≤ (randADist R_true).toReal := by
          have hcard_sub : Fintype.card SubsetChoice ≤ (t_tot + 1) ^ K :=
            card_powerset_le_card_le_pow t_tot K
          have hcard_pos : (0 : ℝ) < (Fintype.card SubsetChoice : ℝ) :=
            Nat.cast_pos.mpr Fintype.card_pos
          have hcard_R : (Fintype.card SubsetChoice : ℝ) ≤ (t_tot + 1 : ℝ) ^ K := by
            exact_mod_cast hcard_sub
          have hinv : ((t_tot + 1 : ℝ) ^ K)⁻¹ ≤ ((Fintype.card SubsetChoice : ℝ))⁻¹ :=
            inv_anti₀ hcard_pos hcard_R
          rw [show (randADist R_true).toReal = ((Fintype.card SubsetChoice : ℝ))⁻¹ by
            rw [show randADist R_true = ((Fintype.card SubsetChoice : ℝ≥0∞)⁻¹) from
              uniformOfFintype_apply R_true, ENNReal.toReal_inv, ENNReal.toReal_natCast]]
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
          exact hinv
        -- Lower-bound `Pr[evHit ∩ evNoAbort] ≥ p^K - exp(-(2 ln 2 - 1) * p * t_u * nMin)`:
        have hprob_ge : p ^ K - Real.exp (-(2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ)) ≤
            ∑ rPhi : RandPhi_t, (randPhiDist rPhi).toReal *
              (if rPhi ∈ evHit ∩ evNoAbort then (1 : ℝ) else 0) := by
          have hsum_eq : ∑ rPhi : RandPhi_t, (randPhiDist rPhi).toReal *
              (if rPhi ∈ evHit ∩ evNoAbort then (1 : ℝ) else 0) =
              (randPhiDist.toOuterMeasure (evHit ∩ evNoAbort)).toReal := by
            rw [toOuterMeasure_apply_toReal]
            refine Finset.sum_congr rfl fun rPhi _ => by split_ifs <;> ring
          rw [hsum_eq]
          have hhit_eq : (randPhiDist.toOuterMeasure evHit).toReal = p ^ T_read.card :=
            bernoulli_subset_prob T_read hp0.le (by linarith)
          have hhit_ge : p ^ K ≤ (randPhiDist.toOuterMeasure evHit).toReal := by
            rw [hhit_eq]
            exact pow_le_pow_of_le_one hp0.le (by linarith) hT_card
          have habort_le : (randPhiDist.toOuterMeasure evNoAbortᶜ).toReal ≤
              Real.exp (-(2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ)) := by
            have hCi_card : (epochCellsOf vecS X i).card ≤ t_u * β ^ i := hCi_le vecS X i hi1 hi2
            have hch := bernoulli_subset_card_gt_le (epochCellsOf vecS X i) hCi_card hp0 hp1
            have hLsamp_eq : LsampOf i = Nat.floor (2 * p * ((t_u * β ^ i : ℕ) : ℝ)) := by
              dsimp [LsampOf]; push_cast; rfl
            have hcomp_eq : evNoAbortᶜ =
                {rPhi : RandPhi_t |
                  Nat.floor (2 * p * ((t_u * β ^ i : ℕ) : ℝ)) <
                    ((epochCellsOf vecS X i).filter fun c => rPhi c = true).card} := by
              ext rPhi; simp [evNoAbort, hLsamp_eq]
            rw [hcomp_eq]
            refine hch.trans (Real.exp_le_exp.mpr ?_)
            have h2ln2 : (0 : ℝ) ≤ (2 * Real.log 2 - 1) * p := by
              have := Real.log_two_gt_d9
              have : 0 ≤ 2 * Real.log 2 - 1 := by linarith
              exact mul_nonneg this hp0.le
            have hnMin_R : (t_u * nMin : ℝ) ≤ ((t_u * β ^ i : ℕ) : ℝ) := by
              have hbi : nMin ≤ β ^ i := Nat.pow_le_pow_right hβ_pos (Finset.mem_Icc.mp hi_mem).1
              have : t_u * nMin ≤ t_u * β ^ i := Nat.mul_le_mul_left t_u hbi
              exact_mod_cast this
            have := mul_le_mul_of_nonneg_left hnMin_R h2ln2
            linarith
          have hunion : (randPhiDist.toOuterMeasure evHit).toReal ≤
              (randPhiDist.toOuterMeasure (evHit ∩ evNoAbort)).toReal +
              (randPhiDist.toOuterMeasure evNoAbortᶜ).toReal := by
            rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
              toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun r _ => ?_
            by_cases h1 : r ∈ evHit <;> by_cases h2 : r ∈ evNoAbort <;>
              simp [h1, h2, ENNReal.toReal_nonneg]
          linarith
        -- Combine `hrandA_ge`, `hprob_ge`, and `hstep1`:
        have hmul_step : ((t_tot + 1 : ℝ) ^ (-(K : ℝ))) *
            (p ^ K - Real.exp (-(2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ))) ≤
            (randADist R_true).toReal *
              ∑ rPhi : RandPhi_t, (randPhiDist rPhi).toReal *
                (if rPhi ∈ evHit ∩ evNoAbort then (1 : ℝ) else 0) := by
          have hprob_nonneg : 0 ≤ ∑ rPhi : RandPhi_t, (randPhiDist rPhi).toReal *
              (if rPhi ∈ evHit ∩ evNoAbort then (1 : ℝ) else 0) :=
            Finset.sum_nonneg fun _ _ =>
              mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
          by_cases hpos : 0 ≤ p ^ K - Real.exp (-(2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ))
          · calc _ ≤ (randADist R_true).toReal *
                  (p ^ K - Real.exp (-(2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ))) :=
                mul_le_mul_of_nonneg_right hrandA_ge hpos
              _ ≤ (randADist R_true).toReal *
                  ∑ rPhi : RandPhi_t, (randPhiDist rPhi).toReal *
                    (if rPhi ∈ evHit ∩ evNoAbort then (1 : ℝ) else 0) :=
                mul_le_mul_of_nonneg_left hprob_ge ENNReal.toReal_nonneg
          · push Not at hpos
            have h1 : ((t_tot + 1 : ℝ) ^ (-(K : ℝ))) *
                (p ^ K - Real.exp (-(2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ))) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) hpos.le
            exact h1.trans (mul_nonneg ENNReal.toReal_nonneg hprob_nonneg)
        exact hmul_step.trans hstep1
      -- Sum `hperQ` over `goodQ` (each term in the full sum is nonneg):
      have hunif_q : ∀ q : Fin m, ((uniformOfFintype (Fin m)) q).toReal = (m : ℝ)⁻¹ := fun q => by
        rw [show (uniformOfFintype (Fin m)) q = ((Fintype.card (Fin m) : ℝ≥0∞)⁻¹) from
          uniformOfFintype_apply q, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin]
      simp_rw [hunif_q, ← Finset.mul_sum]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
      set boundQ : ℝ := ((t_tot + 1 : ℝ) ^ (-(K : ℝ))) *
        (p ^ K - Real.exp (-(2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ)))
      set termQ : Fin m → ℝ := fun q => ∑ rPhi : RandPhi_t, (randPhiDist rPhi).toReal *
        ∑ rA : RandA_t, (randADist rA).toReal * (if accepts X q rPhi rA then 1 else 0)
      have htermQ_nonneg : ∀ q : Fin m, 0 ≤ termQ q := fun _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
            (by split_ifs <;> norm_num))
      have hsum_ge_good : (goodQ.card : ℝ) * boundQ ≤ ∑ q : Fin m, termQ q := by
        calc (goodQ.card : ℝ) * boundQ
            = ∑ _q ∈ goodQ, boundQ := by simp
          _ ≤ ∑ q ∈ goodQ, termQ q := Finset.sum_le_sum fun q hq => hperQ q hq
          _ ≤ ∑ q : Fin m, termQ q :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun q _ _ => htermQ_nonneg q)
      have hdiv_ge : (9 / 10 : ℝ) ≤ (m : ℝ)⁻¹ * (goodQ.card : ℝ) := by
        rw [inv_mul_eq_div, le_div_iff₀ hm_pos]
        exact hgoodQ_card
      by_cases hpos : 0 ≤ boundQ
      · calc (9 / 10 : ℝ) * ((t_tot + 1 : ℝ) ^ (-(K : ℝ))) *
              (p ^ K - Real.exp (-(2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ)))
            = (9 / 10 : ℝ) * boundQ := by dsimp only [boundQ]; ring
          _ ≤ ((m : ℝ)⁻¹ * (goodQ.card : ℝ)) * boundQ := mul_le_mul_of_nonneg_right hdiv_ge hpos
          _ = (m : ℝ)⁻¹ * ((goodQ.card : ℝ) * boundQ) := by ring
          _ ≤ (m : ℝ)⁻¹ * ∑ q : Fin m, termQ q :=
              mul_le_mul_of_nonneg_left hsum_ge_good (by positivity)
      · push Not at hpos
        have h1 : (9 / 10 : ℝ) * boundQ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by norm_num) hpos.le
        have hnonneg : 0 ≤ (m : ℝ)⁻¹ * ∑ q : Fin m, termQ q :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => htermQ_nonneg q)
        have hrew : (9 / 10 : ℝ) * ((t_tot + 1 : ℝ) ^ (-(K : ℝ))) *
            (p ^ K - Real.exp (-(2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ))) =
            (9 / 10 : ℝ) * boundQ := by dsimp only [boundQ]; ring
        linarith
    -- Average `hperX` over uniform `X : BitString n`:
    set boundAll : ℝ := (9 / 10 : ℝ) * ((t_tot + 1 : ℝ) ^ (-(K : ℝ))) *
      (p ^ K - Real.exp (-(2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ)))
    calc boundAll = ∑ X : BitString n, ((uniformOfFintype (BitString n)) X).toReal * boundAll := by
          rw [← Finset.sum_mul, sum_toReal, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun X _ =>
          mul_le_mul_of_nonneg_left (hperX X) ENNReal.toReal_nonneg

end Papers.arxiv_2603_25914
