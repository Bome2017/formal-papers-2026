module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esty Kelman, Uri Meir, Kai Zhe Zheng,
   "Optimal Testing of Reed-Muller Codes with an Online Adversary", arXiv:2605.22813,
   https://arxiv.org/abs/2605.22813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22813.Defs

import Cslib.Probability.PMF
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_22813.Grassmannian

/-!
# Repeated Semi-Sample-Based Online Testers and Adaptive Hitting Bounds (Section 6.2)

This module constructs the repeated nonadaptive semi-sample-based testers used in Sections 6.2 and
6.4 (`main.tex:1420-1476, 1499-1538`) of `arXiv:2605.22813`:

## Main definitions

* `erasureSemiSampleTester` and `corruptionSemiSampleTester`: the $R$-fold repeated nonadaptive
  semi-sample-based `RandOnlineTester` (reusing `Cslib.Probability.PMF.uniformOfFintype`) in the
  online erasure (1-sided error) and online corruption (2-sided error) models.

## Main results

* `prob_hit_budgetManaging_le`: adaptive online hitting-probability bound `t * Q^2 / q^k`
  (`eq: see erasure prob`, `main.tex:1446`) holding against every budget-managing online adversary.
* `erasureSemiSampleTester_valid` and `corruptionSemiSampleTester_valid`: completeness and soundness
  amplification from single-shot semi-sample-based soundness to online erasure/corruption testing.
-/

public section

namespace Papers.arxiv_2605_22813

open Finset

section RepeatedOnlineEngine

/-- Coin space (in `Type 0` for universe polymorphism over `F : Type u`) for `R` independent runs
of the semi-sample-based tester choosing a `k`-dimensional subspace of `F^n` and `s` points in
`F^k`. -/
abbrev SemiSampleCoin (F : Type*) [Field F] [Fintype F] (n k s R : ℕ) : Type :=
  Fin R → Fin (@Fintype.card (LinearSubspaceK F n k) (fintypeLinearSubspaceK F n k)) ×
    (Fin s → Fin (Fintype.card (Fin k → F)))

variable {F : Type*} [Field F] [Fintype F]

private theorem card_linearSubspaceK_pos_nat {n k : ℕ} (hkn : k ≤ n) :
    0 < @Fintype.card (LinearSubspaceK F n k) (fintypeLinearSubspaceK F n k) := by
  let _ : Fintype (LinearSubspaceK F n k) := fintypeLinearSubspaceK F n k
  have h := card_linearSubspaceK_pos (F := F) hkn
  exact_mod_cast h

private theorem nonempty_semiSampleCoin {n k s R : ℕ} (hkn : k ≤ n) :
    Nonempty (SemiSampleCoin F n k s R) := by
  have hA : 0 < @Fintype.card (LinearSubspaceK F n k) (fintypeLinearSubspaceK F n k) :=
    card_linearSubspaceK_pos_nat hkn
  have hZ : 0 < Fintype.card (Fin k → F) := Fintype.card_pos
  exact ⟨fun _ ↦ (⟨0, hA⟩, fun _ ↦ ⟨0, hZ⟩)⟩

/-- Decoding the `r`-th sampled `k`-subspace from a coin `ω : SemiSampleCoin F n k s R`. -/
private noncomputable def coinSubspace {n k s R : ℕ} (ω : SemiSampleCoin F n k s R) (r : Fin R) :
    LinearSubspaceK F n k :=
  let _ : Fintype (LinearSubspaceK F n k) := fintypeLinearSubspaceK F n k
  (Fintype.equivFin (LinearSubspaceK F n k)).symm (ω r).1

/-- Decoding the `j`-th sampled coordinate in `F^k` during the `r`-th run from `ω`. -/
private noncomputable def coinCoord {n k s R : ℕ} (ω : SemiSampleCoin F n k s R)
    (r : Fin R) (j : Fin s) : Fin k → F :=
  (Fintype.equivFin (Fin k → F)).symm ((ω r).2 j)

/-- Query sequence `Fin (R * s) → (Fin n → F)` determined by coin `ω` when `1 ≤ s`. -/
noncomputable def coinQuerySeq {n k s R : ℕ} (hs : 1 ≤ s) (ω : SemiSampleCoin F n k s R)
    (idx : Fin (R * s)) : Fin n → F :=
  let r : Fin R := ⟨idx.1 / s, Nat.div_lt_of_lt_mul (Nat.mul_comm R s ▸ idx.2)⟩
  let j : Fin s := ⟨idx.1 % s, Nat.mod_lt _ hs⟩
  linearEmbed (coinSubspace ω r) (coinCoord ω r j)

/-- Repeated nonadaptive semi-sample-based `RandOnlineTester` in the online erasure model:
accepts immediately if any queried answer is `none` ($\perp$), or if every repetition is consistent
with some function in `restrictedFamily C k` (`main.tex:1440`). -/
noncomputable def erasureSemiSampleTester {n k s R : ℕ} (hkn : k ≤ n) (hs : 1 ≤ s)
    (C : Set ((Fin n → F) → F)) : RandOnlineTester (Fin n → F) (Option F) (R * s) :=
  let _ : Nonempty (SemiSampleCoin F n k s R) := nonempty_semiSampleCoin hkn
  { Coin := SemiSampleCoin F n k s R
    dist := Cslib.Probability.PMF.uniformOfFintype (SemiSampleCoin F n k s R)
    tester := fun ω ↦
      { nextQuery := fun idx _ ↦ coinQuerySeq hs ω idx
        decide := fun tr ↦
          @decide ((∃ idx : Fin (R * s), (tr idx).2 = none) ∨
            ∀ r : Fin R, ∃ g ∈ restrictedFamily C k, ∀ j : Fin s,
              some (g (coinCoord ω r j)) =
                (tr ⟨r.1 * s + j.1, by
                  have hr : r.1 + 1 ≤ R := r.2
                  calc r.1 * s + j.1 < r.1 * s + s := Nat.add_lt_add_left j.2 _
                    _ = (r.1 + 1) * s := by ring
                    _ ≤ R * s := Nat.mul_le_mul_right s hr⟩).2) (Classical.propDecidable _) } }

/-- Repeated nonadaptive semi-sample-based `RandOnlineTester` in the online corruption model:
accepts iff every repetition is consistent with some function in `restrictedFamily C k`
(`main.tex:1455-1476`). -/
noncomputable def corruptionSemiSampleTester {n k s R : ℕ} (hkn : k ≤ n) (hs : 1 ≤ s)
    (C : Set ((Fin n → F) → F)) : RandOnlineTester (Fin n → F) F (R * s) :=
  let _ : Nonempty (SemiSampleCoin F n k s R) := nonempty_semiSampleCoin hkn
  { Coin := SemiSampleCoin F n k s R
    dist := Cslib.Probability.PMF.uniformOfFintype (SemiSampleCoin F n k s R)
    tester := fun ω ↦
      { nextQuery := fun idx _ ↦ coinQuerySeq hs ω idx
        decide := fun tr ↦
          @decide (∀ r : Fin R, ∃ g ∈ restrictedFamily C k, ∀ j : Fin s,
            g (coinCoord ω r j) =
              (tr ⟨r.1 * s + j.1, by
                have hr : r.1 + 1 ≤ R := r.2
                calc r.1 * s + j.1 < r.1 * s + s := Nat.add_lt_add_left j.2 _
                  _ = (r.1 + 1) * s := by ring
                  _ ≤ R * s := Nat.mul_le_mul_right s hr⟩).2) (Classical.propDecidable _) } }

/-- Evaluation of `detTranscript` for any nonadaptive deterministic tester. -/
private theorem detTranscript_nonadaptive {X Y : Type*} {Q : ℕ}
    (qSeq : Fin Q → X) (dec : (Fin Q → X × Y) → Bool) (adv : OnlineAdversary X Y) :
    ∀ (m : ℕ) (hm : m ≤ Q) (i : Fin m),
      detTranscript ⟨fun idx _ ↦ qSeq idx, dec⟩ adv m hm i =
        (qSeq ⟨i.1, lt_of_lt_of_le i.2 hm⟩,
         adv i.1 (fun j ↦ qSeq ⟨j.1, lt_trans j.2 (lt_of_lt_of_le i.2 hm)⟩)
           (qSeq ⟨i.1, lt_of_lt_of_le i.2 hm⟩)) := by
  intro m
  induction m with
  | zero => intro _ i; exact Fin.elim0 i
  | succ m ih =>
    intro hm i
    rw [detTranscript_succ]
    dsimp only
    by_cases hlt : i.1 < m
    · have hi : i = Fin.castSucc ⟨i.1, hlt⟩ := Fin.ext rfl
      rw [hi, Fin.snoc_castSucc]
      exact ih (Nat.le_of_succ_le hm) ⟨i.1, hlt⟩
    · have heq : i.1 = m := by omega
      have hi : i = Fin.last m := Fin.ext heq
      rw [hi, Fin.snoc_last]
      congr 1
      have hhist : (fun j : Fin m ↦
          (detTranscript ⟨fun idx _ ↦ qSeq idx, dec⟩ adv m (Nat.le_of_succ_le hm) j).1) =
          (fun j : Fin m ↦ qSeq ⟨j.1, lt_trans j.2 hm⟩) := by
        ext j
        rw [ih (Nat.le_of_succ_le hm) j]
      simp [Fin.last, hhist]

/-- An erasure adversary only ever answers `some (f x)` or `none`. -/
private theorem erasureAdversary_eq_some_or_none {X Y : Type*} {f : X → Y}
    {adv : OnlineAdversary X (Option Y)} (her : IsErasureAdversary f adv)
    (hist : ℕ → X) (i : ℕ) (x : X) :
    adv i (fun j ↦ hist j.1) x = some (f x) ∨ adv i (fun j ↦ hist j.1) x = none := by
  rw [isErasureAdversary_iff] at her
  induction i with
  | zero => left; exact congrFun (her.1 _) x
  | succ i ih =>
    rcases her.2 hist i x with hsame | hnone
    · rwa [hsame]
    · right; exact hnone

/-- For a uniform `PMF` on a finite nonempty type `α`, `∑ ω, if P ω then (dist ω).toReal else 0`
equals `(Finset.univ.filter P).card / Fintype.card α`. -/
private theorem sum_uniformOfFintype_ite {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop)
    [DecidablePred P] :
    (∑ ω : α, if P ω then (Cslib.Probability.PMF.uniformOfFintype α ω).toReal else 0) =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  have hval : ∀ ω : α, (Cslib.Probability.PMF.uniformOfFintype α ω).toReal =
      (Fintype.card α : ℝ)⁻¹ := fun ω ↦ by
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hval, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- **Adaptive Online Hitting-Probability Bound** (`eq: see erasure prob`, `main.tex:1444-1447`):
Against ANY adaptive `t`-online budget-managing adversary `adv` (`0 ≤ t`) starting from `f₀`, the
probability over the random coins of the `R`-fold semi-sample-based tester (`Q = R * s` queries)
that ANY query hits a point where the current oracle differs from `f₀` is at most
`((R * s : ℕ) : ℝ)^2 * t / q^k`. -/
theorem prob_hit_budgetManaging_le {Y : Type*} {n k s R : ℕ} (hkn : k ≤ n) (hs : 1 ≤ s)
    {t : ℝ} (ht : 0 ≤ t) (f₀ : (Fin n → F) → Y) (adv : OnlineAdversary (Fin n → F) Y)
    (hadv : IsBudgetManagingAdversary t f₀ adv) :
    let _ : DecidablePred (fun ω : SemiSampleCoin F n k s R ↦
      ∃ i : Fin (R * s),
        adv i.1 (fun j ↦ coinQuerySeq hs ω ⟨j.1, lt_trans j.2 i.2⟩) (coinQuerySeq hs ω i) ≠
          f₀ (coinQuerySeq hs ω i)) := Classical.decPred _
    ((Finset.univ.filter fun ω : SemiSampleCoin F n k s R ↦
        ∃ i : Fin (R * s),
          adv i.1 (fun j ↦ coinQuerySeq hs ω ⟨j.1, lt_trans j.2 i.2⟩) (coinQuerySeq hs ω i) ≠
            f₀ (coinQuerySeq hs ω i)).card : ℝ) /
      (Fintype.card (SemiSampleCoin F n k s R) : ℝ) ≤
      (((R * s : ℕ) : ℝ) ^ 2 * t) / (Fintype.card F : ℝ) ^ k := by
  classical
  intro _
  let _ : Fintype (LinearSubspaceK F n k) := fintypeLinearSubspaceK F n k
  have _ : Nonempty (SemiSampleCoin F n k s R) := nonempty_semiSampleCoin hkn
  have hCoin_pos : (0 : ℝ) < (Fintype.card (SemiSampleCoin F n k s R) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hqk_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ k := card_field_pow_pos F k
  -- Step 1: single-step bound for each `i : Fin (R * s)`
  have hstep : ∀ i : Fin (R * s),
      ((Finset.univ.filter fun ω : SemiSampleCoin F n k s R ↦
          adv i.1 (fun j ↦ coinQuerySeq hs ω ⟨j.1, lt_trans j.2 i.2⟩) (coinQuerySeq hs ω i) ≠
            f₀ (coinQuerySeq hs ω i)).card : ℝ) /
        (Fintype.card (SemiSampleCoin F n k s R) : ℝ) ≤
        ((R * s : ℕ) : ℝ) * t / (Fintype.card F : ℝ) ^ k := by
    intro i
    let r₀ : Fin R := ⟨i.1 / s, Nat.div_lt_of_lt_mul (Nat.mul_comm R s ▸ i.2)⟩
    let j₀ : Fin s := ⟨i.1 % s, Nat.mod_lt _ hs⟩
    -- Decompose `Coin` into `(z₀, rest)` where `z₀ = (ω r₀).2 j₀` and `rest` holds everything else
    let AType := Fin (Fintype.card (LinearSubspaceK F n k))
    let ZType := Fin (Fintype.card (Fin k → F))
    let eR := Equiv.piSplitAt r₀ (fun _ : Fin R ↦ AType × (Fin s → ZType))
    let eS := Equiv.piSplitAt j₀ (fun _ : Fin s ↦ ZType)
    let RestType := AType × ({j : Fin s // j ≠ j₀} → ZType) ×
      ({r : Fin R // r ≠ r₀} → AType × (Fin s → ZType))
    let eCoord : SemiSampleCoin F n k s R ≃ ZType × RestType :=
      eR.trans
        (((Equiv.refl AType).prodCongr eS |>.prodCongr (Equiv.refl _)).trans
          { toFun := fun p ↦ (p.1.2.1, (p.1.1, p.1.2.2, p.2))
            invFun := fun q ↦ ((q.2.1, (q.1, q.2.2.1)), q.2.2.2)
            left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, ⟨_, _, _⟩⟩ ↦ rfl })
    -- Show `coinSubspace (eCoord.symm (z, rest)) r₀` is independent of `z`
    have hsub_indep : ∀ (z₁ z₂ : ZType) (rest : RestType),
        coinSubspace (eCoord.symm (z₁, rest)) r₀ = coinSubspace (eCoord.symm (z₂, rest)) r₀ := by
      intro z₁ z₂ rest
      unfold coinSubspace
      have h1 : (eCoord.symm (z₁, rest) r₀).1 = rest.1 := by
        change ((eR (eCoord.symm (z₁, rest))).1).1 = rest.1
        simp [eCoord, eR]
      have h2 : (eCoord.symm (z₂, rest) r₀).1 = rest.1 := by
        change ((eR (eCoord.symm (z₂, rest))).1).1 = rest.1
        simp [eCoord, eR]
      rw [h1, h2]
    -- Show `coinCoord (eCoord.symm (z, rest)) r₀ j₀ = (Fintype.equivFin _).symm z`
    have hcoord_eq : ∀ (z : ZType) (rest : RestType),
        coinCoord (eCoord.symm (z, rest)) r₀ j₀ = (Fintype.equivFin (Fin k → F)).symm z := by
      intro z rest
      unfold coinCoord
      congr 1
      change (eS ((eR (eCoord.symm (z, rest))).1).2).1 = z
      simp [eCoord, eR, eS]
    -- Show every earlier query `l < i` is independent of `z`
    have hearlier_indep : ∀ (z₁ z₂ : ZType) (rest : RestType) (l : Fin i.1),
        coinQuerySeq hs (eCoord.symm (z₁, rest)) ⟨l.1, lt_trans l.2 i.2⟩ =
          coinQuerySeq hs (eCoord.symm (z₂, rest)) ⟨l.1, lt_trans l.2 i.2⟩ := by
      intro z₁ z₂ rest l
      let r_l : Fin R :=
        ⟨l.1 / s, Nat.div_lt_of_lt_mul (Nat.mul_comm R s ▸ lt_trans l.2 i.2)⟩
      let j_l : Fin s := ⟨l.1 % s, Nat.mod_lt _ hs⟩
      change linearEmbed (coinSubspace (eCoord.symm (z₁, rest)) r_l)
          (coinCoord (eCoord.symm (z₁, rest)) r_l j_l) =
        linearEmbed (coinSubspace (eCoord.symm (z₂, rest)) r_l)
          (coinCoord (eCoord.symm (z₂, rest)) r_l j_l)
      by_cases hrr : r_l = r₀
      · have hjj : j_l ≠ j₀ := by
          intro hjeq
          have h1 : l.1 = r_l.1 * s + j_l.1 := (Nat.div_add_mod' l.1 s).symm
          have hr0 : r_l.1 = i.1 / s := congrArg Fin.val hrr
          have h2 : i.1 = r_l.1 * s + j₀.1 := by
            rw [hr0]; exact (Nat.div_add_mod' i.1 s).symm
          have hjval : j_l.1 = j₀.1 := congrArg Fin.val hjeq
          have hli : l.1 = i.1 := by omega
          exact (ne_of_lt l.2) hli
        rw [hrr, hsub_indep z₁ z₂ rest]
        congr 1
        unfold coinCoord
        congr 1
        have hc1 : (eCoord.symm (z₁, rest) r₀).2 j_l = rest.2.1 ⟨j_l, hjj⟩ := by
          change (eS ((eR (eCoord.symm (z₁, rest))).1).2).2 ⟨j_l, hjj⟩ = rest.2.1 ⟨j_l, hjj⟩
          simp [eCoord, eR, eS]
        have hc2 : (eCoord.symm (z₂, rest) r₀).2 j_l = rest.2.1 ⟨j_l, hjj⟩ := by
          change (eS ((eR (eCoord.symm (z₂, rest))).1).2).2 ⟨j_l, hjj⟩ = rest.2.1 ⟨j_l, hjj⟩
          simp [eCoord, eR, eS]
        rw [hc1, hc2]
      · have hpair1 : eCoord.symm (z₁, rest) r_l = rest.2.2 ⟨r_l, hrr⟩ := by
          change (eR (eCoord.symm (z₁, rest))).2 ⟨r_l, hrr⟩ = rest.2.2 ⟨r_l, hrr⟩
          simp [eCoord, eR]
        have hpair2 : eCoord.symm (z₂, rest) r_l = rest.2.2 ⟨r_l, hrr⟩ := by
          change (eR (eCoord.symm (z₂, rest))).2 ⟨r_l, hrr⟩ = rest.2.2 ⟨r_l, hrr⟩
          simp [eCoord, eR]
        unfold coinSubspace coinCoord
        rw [hpair1, hpair2]
    -- Fiber bound: for each fixed `rest`, at most `(R * s) * t` values of `z : ZType` hit
    have hz0 : Nonempty ZType := ⟨⟨0, Fintype.card_pos⟩⟩
    let zDef : ZType := Classical.arbitrary ZType
    have hfiber : ∀ rest : RestType,
        ((Finset.univ.filter fun z : ZType ↦
            adv i.1 (fun j ↦ coinQuerySeq hs (eCoord.symm (z, rest)) ⟨j.1, lt_trans j.2 i.2⟩)
              (coinQuerySeq hs (eCoord.symm (z, rest)) i) ≠
              f₀ (coinQuerySeq hs (eCoord.symm (z, rest)) i)).card : ℝ) ≤
          ((R * s : ℕ) : ℝ) * t := by
      intro rest
      let A : LinearSubspaceK F n k := coinSubspace (eCoord.symm (zDef, rest)) r₀
      let histFun : ℕ → (Fin n → F) := fun m ↦
        if h : m < i.1 then coinQuerySeq hs (eCoord.symm (zDef, rest)) ⟨m, lt_trans h i.2⟩ else 0
      let O_i : (Fin n → F) → Y := adv i.1 (fun j : Fin i.1 ↦ histFun j.1)
      have hcard_le : (Finset.univ.filter fun z : ZType ↦
            adv i.1 (fun j ↦ coinQuerySeq hs (eCoord.symm (z, rest)) ⟨j.1, lt_trans j.2 i.2⟩)
              (coinQuerySeq hs (eCoord.symm (z, rest)) i) ≠
              f₀ (coinQuerySeq hs (eCoord.symm (z, rest)) i)).card ≤
          hammingDist f₀ O_i := by
        refine Finset.card_le_card_of_injOn
          (fun z ↦ linearEmbed A ((Fintype.equivFin (Fin k → F)).symm z))
          (fun z hz ↦ ?_) (fun z₁ _ z₂ _ h ↦
            (Fintype.equivFin (Fin k → F)).symm.injective (linearEmbed_injective A h))
        have hne := (Finset.mem_filter.mp hz).2
        have hq_eq : coinQuerySeq hs (eCoord.symm (z, rest)) i =
            linearEmbed A ((Fintype.equivFin (Fin k → F)).symm z) := by
          unfold coinQuerySeq
          change linearEmbed (coinSubspace (eCoord.symm (z, rest)) r₀)
              (coinCoord (eCoord.symm (z, rest)) r₀ j₀) = _
          rw [hsub_indep z zDef rest, hcoord_eq z rest]
        have hhist_eq : (fun j : Fin i.1 ↦
            coinQuerySeq hs (eCoord.symm (z, rest)) ⟨j.1, lt_trans j.2 i.2⟩) =
            (fun j : Fin i.1 ↦ histFun j.1) := by
          funext j
          simp only [histFun, j.2, ↓reduceDIte]
          exact hearlier_indep z zDef rest j
        rw [hq_eq, hhist_eq] at hne
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩
      have hbud := ((isBudgetManagingAdversary_iff t f₀ adv).mp hadv).2 histFun i.1
      rw [((isBudgetManagingAdversary_iff t f₀ adv).mp hadv).1] at hbud
      have hi_le : (i.1 : ℝ) ≤ ((R * s : ℕ) : ℝ) := by exact_mod_cast (le_of_lt i.2)
      calc
        ((Finset.univ.filter fun z : ZType ↦ _).card : ℝ)
          ≤ (hammingDist f₀ O_i : ℝ) := Nat.cast_le.mpr hcard_le
        _ ≤ (i.1 : ℝ) * t := hbud
        _ ≤ ((R * s : ℕ) : ℝ) * t := mul_le_mul_of_nonneg_right hi_le ht
    -- Sum over `rest : RestType` using `eCoord`
    have hcount_eq : ((Finset.univ.filter fun ω : SemiSampleCoin F n k s R ↦
          adv i.1 (fun j ↦ coinQuerySeq hs ω ⟨j.1, lt_trans j.2 i.2⟩) (coinQuerySeq hs ω i) ≠
            f₀ (coinQuerySeq hs ω i)).card : ℝ) =
        ∑ rest : RestType,
          ((Finset.univ.filter fun z : ZType ↦
            adv i.1 (fun j ↦ coinQuerySeq hs (eCoord.symm (z, rest)) ⟨j.1, lt_trans j.2 i.2⟩)
              (coinQuerySeq hs (eCoord.symm (z, rest)) i) ≠
              f₀ (coinQuerySeq hs (eCoord.symm (z, rest)) i)).card : ℝ) := by
      have hbij : (Finset.univ.filter fun ω : SemiSampleCoin F n k s R ↦
            adv i.1 (fun j ↦ coinQuerySeq hs ω ⟨j.1, lt_trans j.2 i.2⟩) (coinQuerySeq hs ω i) ≠
              f₀ (coinQuerySeq hs ω i)).card =
          (Finset.univ.filter fun p : ZType × RestType ↦
            adv i.1 (fun j ↦ coinQuerySeq hs (eCoord.symm p) ⟨j.1, lt_trans j.2 i.2⟩)
              (coinQuerySeq hs (eCoord.symm p) i) ≠
              f₀ (coinQuerySeq hs (eCoord.symm p) i)).card := by
        refine Finset.card_bij (fun ω _ ↦ eCoord ω)
          (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp hω).2⟩)
          (fun a _ b _ h ↦ eCoord.injective h)
          (fun p hp ↦ ⟨eCoord.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hp).2⟩, eCoord.apply_symm_apply p⟩)
      rw [hbij, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Fintype.sum_prod_type,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun rest _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_one, mul_one]
    have hcard_prod : (Fintype.card (SemiSampleCoin F n k s R) : ℝ) =
        (Fintype.card F : ℝ) ^ k * (Fintype.card RestType : ℝ) := by
      have h := Fintype.card_congr eCoord
      rw [Fintype.card_prod] at h
      have hZ : Fintype.card ZType = Fintype.card F ^ k := by simp [ZType]
      rw [hZ] at h
      exact_mod_cast h
    have hsum_le : ((Finset.univ.filter fun ω : SemiSampleCoin F n k s R ↦
          adv i.1 (fun j ↦ coinQuerySeq hs ω ⟨j.1, lt_trans j.2 i.2⟩) (coinQuerySeq hs ω i) ≠
            f₀ (coinQuerySeq hs ω i)).card : ℝ) ≤
        (Fintype.card RestType : ℝ) * (((R * s : ℕ) : ℝ) * t) := by
      rw [hcount_eq]
      calc
        _ ≤ ∑ _rest : RestType, (((R * s : ℕ) : ℝ) * t) :=
          Finset.sum_le_sum fun rest _ ↦ hfiber rest
        _ = (Fintype.card RestType : ℝ) * (((R * s : ℕ) : ℝ) * t) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcard_prod, div_le_div_iff₀ (by
        rw [← hcard_prod]; exact hCoin_pos) hqk_pos]
    have h1 := mul_le_mul_of_nonneg_right hsum_le hqk_pos.le
    linarith
  -- Step 2: union bound over `i : Fin (R * s)`
  have hsub : (Finset.univ.filter fun ω : SemiSampleCoin F n k s R ↦
        ∃ i : Fin (R * s),
          adv i.1 (fun j ↦ coinQuerySeq hs ω ⟨j.1, lt_trans j.2 i.2⟩) (coinQuerySeq hs ω i) ≠
            f₀ (coinQuerySeq hs ω i)) ⊆
      Finset.univ.biUnion fun i : Fin (R * s) ↦
        Finset.univ.filter fun ω : SemiSampleCoin F n k s R ↦
          adv i.1 (fun j ↦ coinQuerySeq hs ω ⟨j.1, lt_trans j.2 i.2⟩) (coinQuerySeq hs ω i) ≠
            f₀ (coinQuerySeq hs ω i) := by
    intro ω hω
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hω).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hi⟩⟩
  have hcard_u : ((Finset.univ.filter fun ω : SemiSampleCoin F n k s R ↦
        ∃ i : Fin (R * s),
          adv i.1 (fun j ↦ coinQuerySeq hs ω ⟨j.1, lt_trans j.2 i.2⟩) (coinQuerySeq hs ω i) ≠
            f₀ (coinQuerySeq hs ω i)).card : ℝ) ≤
      ∑ i : Fin (R * s), ((Finset.univ.filter fun ω : SemiSampleCoin F n k s R ↦
        adv i.1 (fun j ↦ coinQuerySeq hs ω ⟨j.1, lt_trans j.2 i.2⟩) (coinQuerySeq hs ω i) ≠
          f₀ (coinQuerySeq hs ω i)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ (∑ i : Fin (R * s), ((Finset.univ.filter fun ω : SemiSampleCoin F n k s R ↦
          adv i.1 (fun j ↦ coinQuerySeq hs ω ⟨j.1, lt_trans j.2 i.2⟩) (coinQuerySeq hs ω i) ≠
            f₀ (coinQuerySeq hs ω i)).card : ℝ)) /
          (Fintype.card (SemiSampleCoin F n k s R) : ℝ) :=
        div_le_div_of_nonneg_right hcard_u hCoin_pos.le
    _ = ∑ i : Fin (R * s), ((Finset.univ.filter fun ω : SemiSampleCoin F n k s R ↦
          adv i.1 (fun j ↦ coinQuerySeq hs ω ⟨j.1, lt_trans j.2 i.2⟩) (coinQuerySeq hs ω i) ≠
            f₀ (coinQuerySeq hs ω i)).card : ℝ) /
          (Fintype.card (SemiSampleCoin F n k s R) : ℝ) := by
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ ∑ _i : Fin (R * s), (((R * s : ℕ) : ℝ) * t / (Fintype.card F : ℝ) ^ k) :=
        Finset.sum_le_sum fun i _ ↦ hstep i
    _ = (((R * s : ℕ) : ℝ) ^ 2 * t) / (Fintype.card F : ℝ) ^ k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Exact probability over `ω : SemiSampleCoin F n k s R` that all `R` uncorrupted repetitions
accept `f` equals `(1 - semiSampleRejectProb C k s f) ^ R`. -/
private theorem prob_uncorrupted_all_accept_eq {n k s R : ℕ} (hkn : k ≤ n)
    (C : Set ((Fin n → F) → F)) (f : (Fin n → F) → F) :
    let _ : DecidablePred (fun ω : SemiSampleCoin F n k s R ↦
      ∀ r : Fin R, ∃ g ∈ restrictedFamily C k, ∀ j : Fin s,
        g (coinCoord ω r j) = f (linearEmbed (coinSubspace ω r) (coinCoord ω r j))) :=
      Classical.decPred _
    ((Finset.univ.filter fun ω : SemiSampleCoin F n k s R ↦
        ∀ r : Fin R, ∃ g ∈ restrictedFamily C k, ∀ j : Fin s,
          g (coinCoord ω r j) = f (linearEmbed (coinSubspace ω r) (coinCoord ω r j))).card : ℝ) /
      (Fintype.card (SemiSampleCoin F n k s R) : ℝ) =
      (1 - semiSampleRejectProb C k s f) ^ R := by
  classical
  intro _
  let _ : Fintype (LinearSubspaceK F n k) := fintypeLinearSubspaceK F n k
  let eOne : (Fin (Fintype.card (LinearSubspaceK F n k)) ×
        (Fin s → Fin (Fintype.card (Fin k → F)))) ≃
      (LinearSubspaceK F n k × (Fin s → (Fin k → F))) :=
    (Fintype.equivFin (LinearSubspaceK F n k)).symm.prodCongr
      ((Equiv.refl (Fin s)).arrowCongr (Fintype.equivFin (Fin k → F)).symm)
  let AccOne : Finset (Fin (Fintype.card (LinearSubspaceK F n k)) ×
      (Fin s → Fin (Fintype.card (Fin k → F)))) :=
    Finset.univ.filter fun p ↦
      ∃ g ∈ restrictedFamily C k, ∀ j : Fin s,
        g ((eOne p).2 j) = f (linearEmbed (eOne p).1 ((eOne p).2 j))
  have hpi : (Finset.univ.filter fun ω : SemiSampleCoin F n k s R ↦
        ∀ r : Fin R, ∃ g ∈ restrictedFamily C k, ∀ j : Fin s,
          g (coinCoord ω r j) = f (linearEmbed (coinSubspace ω r) (coinCoord ω r j))) =
      Fintype.piFinset (fun _ : Fin R ↦ AccOne) := by
    ext ω
    rw [Finset.mem_filter]
    simp [AccOne, eOne, coinSubspace, coinCoord]
  have hcard_coin : Fintype.card (SemiSampleCoin F n k s R) =
      (Fintype.card (LinearSubspaceK F n k) * Fintype.card (Fin s → (Fin k → F))) ^ R := by
    simp [SemiSampleCoin, Fintype.card_prod]
  -- Count `AccOne` via `eOne`
  have hAccOne_card : (AccOne.card : ℝ) /
      ((Fintype.card (LinearSubspaceK F n k) : ℝ) * (Fintype.card (Fin s → (Fin k → F)) : ℝ)) =
      1 - semiSampleRejectProb C k s f := by
    have hbij : AccOne.card = (Finset.univ.filter fun q : LinearSubspaceK F n k ×
          (Fin s → (Fin k → F)) ↦
        ∃ g ∈ restrictedFamily C k, ∀ j : Fin s, g (q.2 j) =
          restrictLinear f q.1 (q.2 j)).card := by
      refine Finset.card_bij (fun p _ ↦ eOne p)
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [AccOne, restrictLinear_apply] using (Finset.mem_filter.mp hp).2⟩)
        (fun a _ b _ h ↦ eOne.injective h)
        (fun q hq ↦ ⟨eOne.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [AccOne, restrictLinear_apply] using (Finset.mem_filter.mp hq).2⟩,
          eOne.apply_symm_apply q⟩)
    have hsum : ((Finset.univ.filter fun q : LinearSubspaceK F n k × (Fin s → (Fin k → F)) ↦
          ∃ g ∈ restrictedFamily C k, ∀ j : Fin s,
            g (q.2 j) = restrictLinear f q.1 (q.2 j)).card : ℝ) =
        ∑ A : LinearSubspaceK F n k,
          ((Finset.univ.filter fun S : Fin s → (Fin k → F) ↦
            ∃ g ∈ restrictedFamily C k, ∀ j : Fin s, g (S j) =
              restrictLinear f A (S j)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_one, mul_one]
    have hterm : ∀ A : LinearSubspaceK F n k,
        ((Finset.univ.filter fun S : Fin s → (Fin k → F) ↦
            ∃ g ∈ restrictedFamily C k, ∀ j : Fin s, g (S j) = restrictLinear f A (S j)).card : ℝ) /
          (Fintype.card (Fin s → (Fin k → F)) : ℝ) =
          1 - sampleBasedRejectProb (restrictedFamily C k) s (restrictLinear f A) := by
      intro A
      rw [sampleBasedRejectProb_eq_div]
      have hcompl := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin s → (Fin k → F))))
        (p := fun S ↦ ∃ g ∈ restrictedFamily C k, ∀ j : Fin s, g (S j) = restrictLinear f A (S j))
      have hcast : ((Finset.univ.filter fun S : Fin s → (Fin k → F) ↦
            ∃ g ∈ restrictedFamily C k, ∀ j : Fin s, g (S j) = restrictLinear f A (S j)).card : ℝ) +
          ((Finset.univ.filter fun S : Fin s → (Fin k → F) ↦
            ¬ ∃ g ∈ restrictedFamily C k, ∀ j : Fin s, g (S j) =
              restrictLinear f A (S j)).card : ℝ) =
          (Fintype.card (Fin s → (Fin k → F)) : ℝ) := by
        rw [Finset.card_univ] at hcompl; exact_mod_cast hcompl
      have hS_pos : (0 : ℝ) < (Fintype.card (Fin s → (Fin k → F)) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      field_simp
      linarith
    have hGk_pos : (0 : ℝ) < (Fintype.card (LinearSubspaceK F n k) : ℝ) :=
      Nat.cast_pos.mpr (card_linearSubspaceK_pos (F := F) hkn)
    have hS_pos : (0 : ℝ) < (Fintype.card (Fin s → (Fin k → F)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [hbij, hsum, semiSampleRejectProb_eq_div]
    calc
      (∑ A : LinearSubspaceK F n k,
          ((Finset.univ.filter fun S : Fin s → (Fin k → F) ↦
            ∃ g ∈ restrictedFamily C k, ∀ j : Fin s, g (S j) =
              restrictLinear f A (S j)).card : ℝ)) /
          ((Fintype.card (LinearSubspaceK F n k) : ℝ) * (Fintype.card (Fin s → (Fin k → F)) : ℝ))
        = (∑ A : LinearSubspaceK F n k,
            ((Finset.univ.filter fun S : Fin s → (Fin k → F) ↦
              ∃ g ∈ restrictedFamily C k, ∀ j : Fin s, g (S j) =
                restrictLinear f A (S j)).card : ℝ) /
              (Fintype.card (Fin s → (Fin k → F)) : ℝ)) /
            (Fintype.card (LinearSubspaceK F n k) : ℝ) := by
            rw [← Finset.sum_div, div_div, mul_comm (Fintype.card (Fin s → (Fin k → F)) : ℝ)]
      _ = (∑ A : LinearSubspaceK F n k,
            (1 - sampleBasedRejectProb (restrictedFamily C k) s (restrictLinear f A))) /
            (Fintype.card (LinearSubspaceK F n k) : ℝ) := by simp_rw [hterm]
      _ = 1 - (∑ A : LinearSubspaceK F n k,
            sampleBasedRejectProb (restrictedFamily C k) s (restrictLinear f A)) /
            (Fintype.card (LinearSubspaceK F n k) : ℝ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              sub_div, div_self (ne_of_gt hGk_pos)]
  rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hcard_coin]
  push_cast
  rw [← div_pow, hAccOne_card]

/-- Generic online-erasure soundness & 1-sided completeness theorem for `erasureSemiSampleTester`
given single-run soundness `min (s * ε / 8) (1 / 128)` and hitting bound `Q^2 * t / q^k ≤ 1 / 5`. -/
theorem erasureSemiSampleTester_valid {n k s : ℕ} (hkn : k ≤ n) (hs : 1 ≤ s)
    {C : Set ((Fin n → F) → F)} {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (hsound : ∀ f : (Fin n → F) → F, IsFar f C ε →
      min ((s : ℝ) * ε / 8) (1 / 128 : ℝ) ≤ semiSampleRejectProb C k s f)
    (hhit :
      let R : ℕ := Nat.ceil (24 / ((s : ℝ) * ε)) + 384
      (((R * s : ℕ) : ℝ) ^ 2 * t) / (Fintype.card F : ℝ) ^ k ≤ 1 / 5) :
    let R : ℕ := Nat.ceil (24 / ((s : ℝ) * ε)) + 384
    IsOneSidedOnlineErasureTester (erasureSemiSampleTester hkn hs C (R := R)) C ε t := by
  classical
  intro R
  have _ : Nonempty (SemiSampleCoin F n k s R) := nonempty_semiSampleCoin hkn
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  rw [isOneSidedOnlineErasureTester_iff]
  refine ⟨fun f hf adv hadv ↦ ?_, fun f hfar adv hadv ↦ ?_⟩
  · -- 1-sided completeness: every coin accepts!
    rw [isOnlineErasureAdversary_iff] at hadv
    rw [onlineAcceptProb_eq]
    have hall : ∀ ω : SemiSampleCoin F n k s R,
        detRun ((erasureSemiSampleTester hkn hs C (R := R)).tester ω) adv = true := by
      intro ω
      rw [detRun_eq]
      unfold erasureSemiSampleTester
      dsimp only
      rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
      by_cases her : ∃ idx : Fin (R * s),
          (detTranscript ((erasureSemiSampleTester hkn hs C (R := R)).tester ω) adv (R * s)
            le_rfl idx).2 = none
      · exact Or.inl her
      · push Not at her
        refine Or.inr fun r ↦ ⟨restrictLinear f (coinSubspace ω r),
          mem_restrictedFamily_iff.mpr ⟨f, hf, coinSubspace ω r, rfl⟩, fun j ↦ ?_⟩
        let idx : Fin (R * s) := ⟨r.1 * s + j.1, by
          have hr : r.1 + 1 ≤ R := r.2
          calc r.1 * s + j.1 < r.1 * s + s := Nat.add_lt_add_left j.2 _
            _ = (r.1 + 1) * s := by ring
            _ ≤ R * s := Nat.mul_le_mul_right s hr⟩
        have htr := detTranscript_nonadaptive (coinQuerySeq hs ω)
          ((erasureSemiSampleTester hkn hs C (R := R)).tester ω).decide adv (R * s) le_rfl idx
        have hnone := her idx
        unfold erasureSemiSampleTester at hnone htr
        dsimp only at hnone htr
        rw [htr] at hnone
        have htr' : (detTranscript
            ((erasureSemiSampleTester hkn hs C (R := R)).tester ω) adv (R * s) le_rfl idx).2 =
            adv idx.1 (fun l ↦ coinQuerySeq hs ω ⟨l.1, lt_trans l.2 idx.2⟩)
              (coinQuerySeq hs ω idx) := congrArg Prod.snd htr
        unfold erasureSemiSampleTester at htr'
        dsimp only at htr'
        change some (restrictLinear f (coinSubspace ω r) (coinCoord ω r j)) =
          (detTranscript _ adv (R * s) le_rfl idx).2
        rw [htr']
        let hist : ℕ → (Fin n → F) := fun m ↦
          if h : m < R * s then coinQuerySeq hs ω ⟨m, h⟩ else 0
        have hhist_eq : (fun l : Fin idx.1 ↦ coinQuerySeq hs ω ⟨l.1, lt_trans l.2 idx.2⟩) =
            (fun l : Fin idx.1 ↦ hist l.1) := by
          funext l; simp [hist, lt_trans l.2 idx.2]
        rw [hhist_eq] at hnone ⊢
        have hor := erasureAdversary_eq_some_or_none hadv.2 hist idx.1 (coinQuerySeq hs ω idx)
        have hsome : adv idx.1 (fun l ↦ hist l.1) (coinQuerySeq hs ω idx) =
            some (f (coinQuerySeq hs ω idx)) := hor.resolve_right hnone
        rw [hsome, restrictLinear_apply]
        congr 2
        unfold coinQuerySeq
        have hdiv : idx.1 / s = r.1 := by
          change (r.1 * s + j.1) / s = r.1
          rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt j.2, Nat.add_zero]
        have hmod : idx.1 % s = j.1 := by
          change (r.1 * s + j.1) % s = j.1
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        have hr_eq : (⟨idx.1 / s, Nat.div_lt_of_lt_mul (Nat.mul_comm R s ▸ idx.2)⟩ : Fin R) = r :=
          Fin.ext hdiv
        have hj_eq : (⟨idx.1 % s, Nat.mod_lt _ hs⟩ : Fin s) = j := Fin.ext hmod
        rw [hr_eq, hj_eq]
    have hprob := sum_uniformOfFintype_ite (α := SemiSampleCoin F n k s R)
      (fun ω ↦ detRun ((erasureSemiSampleTester hkn hs C (R := R)).tester ω) adv = true)
    change (∑ ω : SemiSampleCoin F n k s R,
      if detRun ((erasureSemiSampleTester hkn hs C (R := R)).tester ω) adv = true then
        (Cslib.Probability.PMF.uniformOfFintype (SemiSampleCoin F n k s R) ω).toReal else 0) = 1
    rw [hprob]
    have hflt : (Finset.univ.filter fun ω : SemiSampleCoin F n k s R ↦
        detRun ((erasureSemiSampleTester hkn hs C (R :=
          R)).tester ω) adv = true) = Finset.univ := by
      ext ω; simp [hall ω]
    rw [hflt, Finset.card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  · -- Soundness: `onlineRejectProb ≥ 9/10 - t * Q^2 / q^k ≥ 7/10 ≥ 2/3`
    rw [isOnlineErasureAdversary_iff] at hadv
    rw [onlineRejectProb_eq]
    have hprob := sum_uniformOfFintype_ite (α := SemiSampleCoin F n k s R)
      (fun ω ↦ detRun ((erasureSemiSampleTester hkn hs C (R := R)).tester ω) adv = false)
    change (2 : ℝ) / 3 ≤ ∑ ω : SemiSampleCoin F n k s R,
      if detRun ((erasureSemiSampleTester hkn hs C (R := R)).tester ω) adv = false then
        (Cslib.Probability.PMF.uniformOfFintype (SemiSampleCoin F n k s R) ω).toReal else 0
    rw [hprob]
    let AccUnc : Finset (SemiSampleCoin F n k s R) := Finset.univ.filter fun ω ↦
      ∀ r : Fin R, ∃ g ∈ restrictedFamily C k, ∀ j : Fin s,
        g (coinCoord ω r j) = f (linearEmbed (coinSubspace ω r) (coinCoord ω r j))
    let Hit : Finset (SemiSampleCoin F n k s R) := Finset.univ.filter fun ω ↦
      ∃ i : Fin (R * s),
        adv i.1 (fun j ↦ coinQuerySeq hs ω ⟨j.1, lt_trans j.2 i.2⟩) (coinQuerySeq hs ω i) ≠
          some (f (coinQuerySeq hs ω i))
    let Rej : Finset (SemiSampleCoin F n k s R) := Finset.univ.filter fun ω ↦
      detRun ((erasureSemiSampleTester hkn hs C (R := R)).tester ω) adv = false
    have hcover : (Finset.univ : Finset (SemiSampleCoin F n k s R)) ⊆ Rej ∪ AccUnc ∪ Hit := by
      intro ω _
      by_cases hhitω : ω ∈ Hit
      · exact Finset.mem_union_right _ hhitω
      · by_cases haccω : ω ∈ AccUnc
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ haccω)
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_⟩))
          rw [detRun_eq]
          unfold erasureSemiSampleTester
          dsimp only
          rw [@decide_eq_false_iff_not _ (Classical.propDecidable _)]
          have hnohit : ∀ i : Fin (R * s),
              adv i.1 (fun j ↦ coinQuerySeq hs ω ⟨j.1, lt_trans j.2 i.2⟩) (coinQuerySeq hs ω i) =
                some (f (coinQuerySeq hs ω i)) := by
            intro i
            by_contra hne
            exact hhitω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hne⟩)
          rintro (⟨idx, hnone⟩ | hall_ok)
          · have htr := detTranscript_nonadaptive (coinQuerySeq hs ω)
              ((erasureSemiSampleTester hkn hs C (R := R)).tester ω).decide adv (R * s) le_rfl idx
            dsimp only [erasureSemiSampleTester] at htr
            rw [htr, hnohit idx] at hnone
            exact Option.some_ne_none _ hnone
          · apply haccω
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_⟩
            obtain ⟨g, hg, hgj⟩ := hall_ok r
            refine ⟨g, hg, fun j ↦ ?_⟩
            let idx : Fin (R * s) := ⟨r.1 * s + j.1, by
              have hr : r.1 + 1 ≤ R := r.2
              calc r.1 * s + j.1 < r.1 * s + s := Nat.add_lt_add_left j.2 _
                _ = (r.1 + 1) * s := by ring
                _ ≤ R * s := Nat.mul_le_mul_right s hr⟩
            have h1 := hgj j
            have htr := detTranscript_nonadaptive (coinQuerySeq hs ω)
              ((erasureSemiSampleTester hkn hs C (R := R)).tester ω).decide adv (R * s) le_rfl idx
            dsimp only [erasureSemiSampleTester] at htr
            change some (g (coinCoord ω r j)) = (detTranscript _ adv (R * s) le_rfl idx).2 at h1
            rw [htr, hnohit idx] at h1
            have hq_eq : coinQuerySeq hs ω idx =
              linearEmbed (coinSubspace ω r) (coinCoord ω r j) := by
              unfold coinQuerySeq
              have hdiv : idx.1 / s = r.1 := by
                change (r.1 * s + j.1) / s = r.1
                rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt j.2, Nat.add_zero]
              have hmod : idx.1 % s = j.1 := by
                change (r.1 * s + j.1) % s = j.1
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
              have hr_eq : (⟨idx.1 / s, Nat.div_lt_of_lt_mul (Nat.mul_comm R s ▸ idx.2)⟩ : Fin R) =
                  r := Fin.ext hdiv
              have hj_eq : (⟨idx.1 % s, Nat.mod_lt _ hs⟩ : Fin s) = j := Fin.ext hmod
              rw [hr_eq, hj_eq]
            rw [hq_eq] at h1
            exact Option.some.inj h1
    have hCoin_pos : (0 : ℝ) < (Fintype.card (SemiSampleCoin F n k s R) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hcard_sum : (Fintype.card (SemiSampleCoin F n k s R) : ℝ) ≤
        (Rej.card : ℝ) + (AccUnc.card : ℝ) + (Hit.card : ℝ) := by
      have h1 : Fintype.card (SemiSampleCoin F n k s R) ≤ Rej.card + AccUnc.card + Hit.card := by
        calc
          Fintype.card (SemiSampleCoin F n k s R) = (Finset.univ : Finset _).card := rfl
          _ ≤ (Rej ∪ AccUnc ∪ Hit).card := Finset.card_le_card hcover
          _ ≤ (Rej ∪ AccUnc).card + Hit.card := Finset.card_union_le _ _
          _ ≤ Rej.card + AccUnc.card + Hit.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      exact_mod_cast h1
    have hAcc_le : (AccUnc.card : ℝ) / (Fintype.card (SemiSampleCoin F n k s R) : ℝ) ≤ 1 / 10 := by
      have heq : (AccUnc.card : ℝ) / (Fintype.card (SemiSampleCoin F n k s R) : ℝ) =
          (1 - semiSampleRejectProb C k s f) ^ R :=
        (congrArg (fun x : ℕ ↦ (x : ℝ) / (Fintype.card (SemiSampleCoin F n k s R) : ℝ))
          (congrArg Finset.card (by ext ω; simp only [AccUnc, Finset.mem_filter]))).trans
          (prob_uncorrupted_all_accept_eq hkn C f (s := s) (R := R))
      rw [heq]
      have hp_ge : min ((s : ℝ) * ε / 8) (1 / 128 : ℝ) ≤ semiSampleRejectProb C k s f :=
        hsound f hfar
      have hp_le1 : semiSampleRejectProb C k s f ≤ 1 := semiSampleRejectProb_le_one C k s f
      have hRp : (3 : ℝ) ≤ (R : ℝ) * semiSampleRejectProb C k s f := by
        have hR1 : 24 / ((s : ℝ) * ε) ≤ (R : ℝ) := by
          have := Nat.le_ceil (24 / ((s : ℝ) * ε))
          unfold R; push_cast; linarith
        have hR2 : (384 : ℝ) ≤ (R : ℝ) := by unfold R; push_cast; linarith
        rcases min_cases ((s : ℝ) * ε / 8) (1 / 128 : ℝ) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin] at hp_ge
          calc (3 : ℝ) = (24 / ((s : ℝ) * ε)) * ((s : ℝ) * ε / 8) := by field_simp; norm_num
            _ ≤ (R : ℝ) * semiSampleRejectProb C k s f :=
                mul_le_mul hR1 hp_ge (by positivity) (by positivity)
        · rw [hmin] at hp_ge
          nlinarith
      have hexp : (1 - semiSampleRejectProb C k s f) ^ R ≤ Real.exp (-3) := by
        have hbase : 1 - semiSampleRejectProb C k s f ≤
          Real.exp (-semiSampleRejectProb C k s f) := by
          linarith [Real.add_one_le_exp (-semiSampleRejectProb C k s f)]
        calc
          (1 - semiSampleRejectProb C k s f) ^ R
            ≤ (Real.exp (-semiSampleRejectProb C k s f)) ^ R :=
              pow_le_pow_left₀ (by linarith) hbase R
          _ = Real.exp (-((R : ℝ) * semiSampleRejectProb C k s f)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
      have he3 : Real.exp (-3) ≤ 1 / 10 := by
        rw [Real.exp_neg, one_div]
        refine inv_anti₀ (by norm_num) ?_
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow : (10 : ℝ) ≤ (2.7 : ℝ) ^ (3 : ℕ) := by norm_num
        have h3 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h3]
        exact hpow.trans (pow_le_pow_left₀ (by norm_num) he 3)
      exact hexp.trans he3
    have hHit_le : (Hit.card : ℝ) / (Fintype.card (SemiSampleCoin F n k s R) : ℝ) ≤ 1 / 5 := by
      have h1 := prob_hit_budgetManaging_le (R := R) hkn hs ht (fun x ↦ some (f x)) adv hadv.1
      exact (le_of_eq (congrArg (fun x : ℕ ↦ (x : ℝ) /
        (Fintype.card (SemiSampleCoin F n k s R) : ℝ))
        (congrArg Finset.card (by ext ω; simp only [Hit, Finset.mem_filter])))).trans
        (h1.trans hhit)
    have hdiv := div_le_div_of_nonneg_right hcard_sum hCoin_pos.le
    rw [div_self (ne_of_gt hCoin_pos), add_div, add_div] at hdiv
    linarith

/-- Generic online-corruption completeness & soundness theorem for `corruptionSemiSampleTester`. -/
theorem corruptionSemiSampleTester_valid {n k s : ℕ} (hkn : k ≤ n) (hs : 1 ≤ s)
    {C : Set ((Fin n → F) → F)} {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (hsound : ∀ f : (Fin n → F) → F, IsFar f C ε →
      min ((s : ℝ) * ε / 8) (1 / 128 : ℝ) ≤ semiSampleRejectProb C k s f)
    (hhit :
      let R : ℕ := Nat.ceil (24 / ((s : ℝ) * ε)) + 384
      (((R * s : ℕ) : ℝ) ^ 2 * t) / (Fintype.card F : ℝ) ^ k ≤ 1 / 5) :
    let R : ℕ := Nat.ceil (24 / ((s : ℝ) * ε)) + 384
    IsOnlineCorruptionTester (corruptionSemiSampleTester hkn hs C (R := R)) C ε t := by
  classical
  intro R
  have _ : Nonempty (SemiSampleCoin F n k s R) := nonempty_semiSampleCoin hkn
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hCoin_pos : (0 : ℝ) < (Fintype.card (SemiSampleCoin F n k s R) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [isOnlineCorruptionTester_iff]
  refine ⟨fun f hf adv hadv ↦ ?_, fun f hfar adv hadv ↦ ?_⟩
  · -- Completeness: accepts whenever no corrupted point is queried (`≥ 1 - 1/5 = 4/5 ≥ 2/3`)
    rw [isOnlineCorruptionAdversary_iff] at hadv
    rw [onlineAcceptProb_eq]
    have hprob := sum_uniformOfFintype_ite (α := SemiSampleCoin F n k s R)
      (fun ω ↦ detRun ((corruptionSemiSampleTester hkn hs C (R := R)).tester ω) adv = true)
    change (2 : ℝ) / 3 ≤ ∑ ω : SemiSampleCoin F n k s R,
      if detRun ((corruptionSemiSampleTester hkn hs C (R := R)).tester ω) adv = true then
        (Cslib.Probability.PMF.uniformOfFintype (SemiSampleCoin F n k s R) ω).toReal else 0
    rw [hprob]
    let Hit : Finset (SemiSampleCoin F n k s R) := Finset.univ.filter fun ω ↦
      ∃ i : Fin (R * s),
        adv i.1 (fun j ↦ coinQuerySeq hs ω ⟨j.1, lt_trans j.2 i.2⟩) (coinQuerySeq hs ω i) ≠
          f (coinQuerySeq hs ω i)
    let Acc : Finset (SemiSampleCoin F n k s R) := Finset.univ.filter fun ω ↦
      detRun ((corruptionSemiSampleTester hkn hs C (R := R)).tester ω) adv = true
    have hcover : (Finset.univ : Finset (SemiSampleCoin F n k s R)) ⊆ Acc ∪ Hit := by
      intro ω _
      by_cases hhitω : ω ∈ Hit
      · exact Finset.mem_union_right _ hhitω
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        rw [detRun_eq]
        unfold corruptionSemiSampleTester
        dsimp only
        rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
        intro r
        refine ⟨restrictLinear f (coinSubspace ω r),
          mem_restrictedFamily_iff.mpr ⟨f, hf, coinSubspace ω r, rfl⟩, fun j ↦ ?_⟩
        let idx : Fin (R * s) := ⟨r.1 * s + j.1, by
          have hr : r.1 + 1 ≤ R := r.2
          calc r.1 * s + j.1 < r.1 * s + s := Nat.add_lt_add_left j.2 _
            _ = (r.1 + 1) * s := by ring
            _ ≤ R * s := Nat.mul_le_mul_right s hr⟩
        have hnohit : adv idx.1 (fun l ↦ coinQuerySeq hs ω ⟨l.1, lt_trans l.2 idx.2⟩)
            (coinQuerySeq hs ω idx) = f (coinQuerySeq hs ω idx) := by
          by_contra hne; exact hhitω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx, hne⟩)
        have htr := detTranscript_nonadaptive (coinQuerySeq hs ω)
          ((corruptionSemiSampleTester hkn hs C (R := R)).tester ω).decide adv (R * s) le_rfl idx
        dsimp only [corruptionSemiSampleTester] at htr
        change restrictLinear f (coinSubspace ω r) (coinCoord ω r j) =
          (detTranscript _ adv (R * s) le_rfl idx).2
        rw [htr, hnohit, restrictLinear_apply]
        congr 1
        unfold coinQuerySeq
        have hdiv : idx.1 / s = r.1 := by
          change (r.1 * s + j.1) / s = r.1
          rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt j.2, Nat.add_zero]
        have hmod : idx.1 % s = j.1 := by
          change (r.1 * s + j.1) % s = j.1
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        have hr_eq : (⟨idx.1 / s, Nat.div_lt_of_lt_mul (Nat.mul_comm R s ▸ idx.2)⟩ : Fin R) = r :=
          Fin.ext hdiv
        have hj_eq : (⟨idx.1 % s, Nat.mod_lt _ hs⟩ : Fin s) = j := Fin.ext hmod
        rw [hr_eq, hj_eq]
    have hcard_sum : (Fintype.card (SemiSampleCoin F n k s R) : ℝ) ≤
      (Acc.card : ℝ) + (Hit.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le Acc Hit)
    have hHit_le : (Hit.card : ℝ) / (Fintype.card (SemiSampleCoin F n k s R) : ℝ) ≤ 1 / 5 := by
      have h1 := prob_hit_budgetManaging_le (R := R) hkn hs ht f adv hadv
      exact (le_of_eq (congrArg (fun x : ℕ ↦ (x : ℝ) /
        (Fintype.card (SemiSampleCoin F n k s R) : ℝ))
        (congrArg Finset.card (by ext ω; simp only [Hit, Finset.mem_filter])))).trans
        (h1.trans hhit)
    have hdiv := div_le_div_of_nonneg_right hcard_sum hCoin_pos.le
    rw [div_self (ne_of_gt hCoin_pos), add_div] at hdiv
    linarith
  · -- Soundness: same as erasure case (`≥ 9/10 - 1/5 = 7/10 ≥ 2/3`)
    rw [isOnlineCorruptionAdversary_iff] at hadv
    rw [onlineRejectProb_eq]
    have hprob := sum_uniformOfFintype_ite (α := SemiSampleCoin F n k s R)
      (fun ω ↦ detRun ((corruptionSemiSampleTester hkn hs C (R := R)).tester ω) adv = false)
    change (2 : ℝ) / 3 ≤ ∑ ω : SemiSampleCoin F n k s R,
      if detRun ((corruptionSemiSampleTester hkn hs C (R := R)).tester ω) adv = false then
        (Cslib.Probability.PMF.uniformOfFintype (SemiSampleCoin F n k s R) ω).toReal else 0
    rw [hprob]
    let AccUnc : Finset (SemiSampleCoin F n k s R) := Finset.univ.filter fun ω ↦
      ∀ r : Fin R, ∃ g ∈ restrictedFamily C k, ∀ j : Fin s,
        g (coinCoord ω r j) = f (linearEmbed (coinSubspace ω r) (coinCoord ω r j))
    let Hit : Finset (SemiSampleCoin F n k s R) := Finset.univ.filter fun ω ↦
      ∃ i : Fin (R * s),
        adv i.1 (fun j ↦ coinQuerySeq hs ω ⟨j.1, lt_trans j.2 i.2⟩) (coinQuerySeq hs ω i) ≠
          f (coinQuerySeq hs ω i)
    let Rej : Finset (SemiSampleCoin F n k s R) := Finset.univ.filter fun ω ↦
      detRun ((corruptionSemiSampleTester hkn hs C (R := R)).tester ω) adv = false
    have hcover : (Finset.univ : Finset (SemiSampleCoin F n k s R)) ⊆ Rej ∪ AccUnc ∪ Hit := by
      intro ω _
      by_cases hhitω : ω ∈ Hit
      · exact Finset.mem_union_right _ hhitω
      · by_cases haccω : ω ∈ AccUnc
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ haccω)
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_⟩))
          rw [detRun_eq]
          unfold corruptionSemiSampleTester
          dsimp only
          rw [@decide_eq_false_iff_not _ (Classical.propDecidable _)]
          intro hall_ok
          apply haccω
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_⟩
          obtain ⟨g, hg, hgj⟩ := hall_ok r
          refine ⟨g, hg, fun j ↦ ?_⟩
          let idx : Fin (R * s) := ⟨r.1 * s + j.1, by
            have hr : r.1 + 1 ≤ R := r.2
            calc r.1 * s + j.1 < r.1 * s + s := Nat.add_lt_add_left j.2 _
              _ = (r.1 + 1) * s := by ring
              _ ≤ R * s := Nat.mul_le_mul_right s hr⟩
          have hnohit : adv idx.1 (fun l ↦ coinQuerySeq hs ω ⟨l.1, lt_trans l.2 idx.2⟩)
              (coinQuerySeq hs ω idx) = f (coinQuerySeq hs ω idx) := by
            by_contra hne; exact hhitω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx, hne⟩)
          have h1 := hgj j
          have htr := detTranscript_nonadaptive (coinQuerySeq hs ω)
            ((corruptionSemiSampleTester hkn hs C (R := R)).tester ω).decide adv (R * s) le_rfl idx
          dsimp only [corruptionSemiSampleTester] at htr
          change g (coinCoord ω r j) = (detTranscript _ adv (R * s) le_rfl idx).2 at h1
          rw [htr, hnohit] at h1
          have hq_eq : coinQuerySeq hs ω idx =
            linearEmbed (coinSubspace ω r) (coinCoord ω r j) := by
            unfold coinQuerySeq
            have hdiv : idx.1 / s = r.1 := by
              change (r.1 * s + j.1) / s = r.1
              rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt j.2, Nat.add_zero]
            have hmod : idx.1 % s = j.1 := by
              change (r.1 * s + j.1) % s = j.1
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
            have hr_eq : (⟨idx.1 / s, Nat.div_lt_of_lt_mul (Nat.mul_comm R s ▸ idx.2)⟩ : Fin R) =
                r := Fin.ext hdiv
            have hj_eq : (⟨idx.1 % s, Nat.mod_lt _ hs⟩ : Fin s) = j := Fin.ext hmod
            rw [hr_eq, hj_eq]
          rwa [hq_eq] at h1
    have hcard_sum : (Fintype.card (SemiSampleCoin F n k s R) : ℝ) ≤
        (Rej.card : ℝ) + (AccUnc.card : ℝ) + (Hit.card : ℝ) := by
      have h1 : Fintype.card (SemiSampleCoin F n k s R) ≤ Rej.card + AccUnc.card + Hit.card := by
        calc
          Fintype.card (SemiSampleCoin F n k s R) = (Finset.univ : Finset _).card := rfl
          _ ≤ (Rej ∪ AccUnc ∪ Hit).card := Finset.card_le_card hcover
          _ ≤ (Rej ∪ AccUnc).card + Hit.card := Finset.card_union_le _ _
          _ ≤ Rej.card + AccUnc.card + Hit.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      exact_mod_cast h1
    have hAcc_le : (AccUnc.card : ℝ) / (Fintype.card (SemiSampleCoin F n k s R) : ℝ) ≤ 1 / 10 := by
      have heq : (AccUnc.card : ℝ) / (Fintype.card (SemiSampleCoin F n k s R) : ℝ) =
          (1 - semiSampleRejectProb C k s f) ^ R :=
        (congrArg (fun x : ℕ ↦ (x : ℝ) / (Fintype.card (SemiSampleCoin F n k s R) : ℝ))
          (congrArg Finset.card (by ext ω; simp only [AccUnc, Finset.mem_filter]))).trans
          (prob_uncorrupted_all_accept_eq hkn C f (s := s) (R := R))
      rw [heq]
      have hp_ge : min ((s : ℝ) * ε / 8) (1 / 128 : ℝ) ≤ semiSampleRejectProb C k s f :=
        hsound f hfar
      have hp_le1 : semiSampleRejectProb C k s f ≤ 1 := semiSampleRejectProb_le_one C k s f
      have hRp : (3 : ℝ) ≤ (R : ℝ) * semiSampleRejectProb C k s f := by
        have hR1 : 24 / ((s : ℝ) * ε) ≤ (R : ℝ) := by
          have := Nat.le_ceil (24 / ((s : ℝ) * ε))
          unfold R; push_cast; linarith
        have hR2 : (384 : ℝ) ≤ (R : ℝ) := by unfold R; push_cast; linarith
        rcases min_cases ((s : ℝ) * ε / 8) (1 / 128 : ℝ) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin] at hp_ge
          calc (3 : ℝ) = (24 / ((s : ℝ) * ε)) * ((s : ℝ) * ε / 8) := by field_simp; norm_num
            _ ≤ (R : ℝ) * semiSampleRejectProb C k s f :=
                mul_le_mul hR1 hp_ge (by positivity) (by positivity)
        · rw [hmin] at hp_ge
          nlinarith
      have hexp : (1 - semiSampleRejectProb C k s f) ^ R ≤ Real.exp (-3) := by
        have hbase : 1 - semiSampleRejectProb C k s f ≤
          Real.exp (-semiSampleRejectProb C k s f) := by
          linarith [Real.add_one_le_exp (-semiSampleRejectProb C k s f)]
        calc
          (1 - semiSampleRejectProb C k s f) ^ R
            ≤ (Real.exp (-semiSampleRejectProb C k s f)) ^ R :=
              pow_le_pow_left₀ (by linarith) hbase R
          _ = Real.exp (-((R : ℝ) * semiSampleRejectProb C k s f)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
      have he3 : Real.exp (-3) ≤ 1 / 10 := by
        rw [Real.exp_neg, one_div]
        refine inv_anti₀ (by norm_num) ?_
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow : (10 : ℝ) ≤ (2.7 : ℝ) ^ (3 : ℕ) := by norm_num
        have h3 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h3]
        exact hpow.trans (pow_le_pow_left₀ (by norm_num) he 3)
      exact hexp.trans he3
    have hHit_le : (Hit.card : ℝ) / (Fintype.card (SemiSampleCoin F n k s R) : ℝ) ≤ 1 / 5 := by
      have h1 := prob_hit_budgetManaging_le (R := R) hkn hs ht f adv hadv
      exact (le_of_eq (congrArg (fun x : ℕ ↦ (x : ℝ) /
        (Fintype.card (SemiSampleCoin F n k s R) : ℝ))
        (congrArg Finset.card (by ext ω; simp only [Hit, Finset.mem_filter])))).trans
        (h1.trans hhit)
    have hdiv := div_le_div_of_nonneg_right hcard_sum hCoin_pos.le
    rw [div_self (ne_of_gt hCoin_pos), add_div, add_div] at hdiv
    linarith

end RepeatedOnlineEngine

end Papers.arxiv_2605_22813
