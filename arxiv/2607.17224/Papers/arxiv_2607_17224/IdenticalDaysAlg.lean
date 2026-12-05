module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kui-Wang Choi, Minming Li, "Temporal Fair
   Division of Indivisible Goods with Structured Constraints", arXiv:2607.17224,
   https://arxiv.org/abs/2607.17224. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.EnvyCycle
public import Papers.arxiv_2607_17224.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Identical Days: Algorithm 3 (`MAX-ECE`), Algorithm 4, and Theorem 3 (`1/2`-TEFX)

Formalization of **Algorithm 3 (`\label{alg:MAX-ECE}`, `main.tex:759-779`)**,
**Algorithm 4 (`\label{alg:atefxidenticaldays}`, `main.tex:780-808`)**, and
**Theorem 3 (`\label{thm:atefxidenticaldays}`, `main.tex:582-585`)** from Section 4 and
Appendix A.2 of Kui-Wang Choi and Minming Li, *Temporal Fair Division of Indivisible Goods
with Structured Constraints* (`arXiv:2607.17224`).

Algorithm 3 (`MAX-ECE`) directly reuses
`Cslib.GameTheory.FairDivision.Indivisible.MonotoneValuation.eliminateCycles` and
`AdditiveValuation.bestGood` from `CslibFrontier`.

## Main definitions

* `maxECESteps`, `maxECERun`, `maxECE`: **Algorithm 3 (`\label{alg:MAX-ECE}`,
  `main.tex:759-779`)**.
* `identicalDaysHalfTEFXAlloc`: **Algorithm 4 (`\label{alg:atefxidenticaldays}`,
  `main.tex:780-808`)** for two agents under identical days.

## Main results

* `isComplete_maxECE`, `isEF1_maxECE`, `maxECERun_totalCycleSwaps_le`: completeness, `EF1`,
  and polynomial `O(m n²)` cycle-swap bound for `MAX-ECE`.
* `isEFX_maxECE_of_identical`: under identical additive valuations, `MAX-ECE` yields an exact
  `EFX` allocation.
* `isComplete_identicalDaysHalfTEFXAlloc`, `isHalfTEFX_identicalDaysHalfTEFXAlloc`,
  `thm_atefxidenticaldays`: **Theorem 3 (`\label{thm:atefxidenticaldays}`, `main.tex:582-585`)**.
-/

public section

namespace Papers.arxiv_2607_17224

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Part 1: Algorithm 3 (`MAX-ECE`, `main.tex:759-779`) -/

section MaxECE

variable {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- **Algorithm 3 (`\label{alg:MAX-ECE}`, `main.tex:759-779`)**: executes `k` iterations of
maximum-value envy-cycle elimination, directly reusing `eliminateCycles` and `bestGood` from
`CslibFrontier`. -/
@[expose] def maxECESteps (W : AdditiveValuation n m R) (hn : 0 < n) : ℕ → LMMSResult n m
  | 0 => { alloc := BundleAllocation.empty, totalCycleSwaps := 0 }
  | k + 1 =>
    let prev := maxECESteps W hn k
    let cyc := W.toMonotoneValuation.eliminateCycles hn prev.alloc
    let rem : Finset (Fin m) := Finset.univ \ cyc.alloc.allocatedGoods
    if hrem : rem.Nonempty then
      let g := W.bestGood cyc.source rem hrem
      have hg : g ∉ cyc.alloc.allocatedGoods :=
        (Finset.mem_sdiff.1 (W.bestGood_mem cyc.source rem hrem)).2
      { alloc := cyc.alloc.giveGood cyc.source g hg
        totalCycleSwaps := prev.totalCycleSwaps + cyc.cycleSwaps }
    else
      { alloc := cyc.alloc
        totalCycleSwaps := prev.totalCycleSwaps + cyc.cycleSwaps }

/-- Full `m`-step run of **Algorithm 3 (`MAX-ECE`)** with total cycle-swap counter. -/
@[expose] def maxECERun (W : AdditiveValuation n m R) (hn : 0 < n) : LMMSResult n m :=
  maxECESteps W hn m

/-- Allocation returned by **Algorithm 3 (`MAX-ECE`)**. -/
@[expose] def maxECE (W : AdditiveValuation n m R) (hn : 0 < n) : BundleAllocation n m :=
  (maxECERun W hn).alloc

private theorem maxECESteps_spec (W : AdditiveValuation n m R) (hn : 0 < n) :
    ∀ k ≤ m,
      let res := maxECESteps W hn k
      W.toMonotoneValuation.IsEF1 res.alloc ∧
        res.alloc.allocatedGoods.card = k ∧
        res.totalCycleSwaps ≤ k * (n * (n - 1))
  | 0, _ => ⟨W.toMonotoneValuation.isEF1_empty, by simp [maxECESteps], Nat.zero_le _⟩
  | k + 1, hk => by
    obtain ⟨hEF1_p, hcard_p, hswaps_p⟩ := maxECESteps_spec W hn k (Nat.le_of_succ_le hk)
    set prev := maxECESteps W hn k
    obtain ⟨hUn, hEF1_c, halloc_c, hswaps_c⟩ := W.toMonotoneValuation.eliminateCycles_spec hn hEF1_p
    set cyc := W.toMonotoneValuation.eliminateCycles hn prev.alloc
    set rem : Finset (Fin m) := Finset.univ \ cyc.alloc.allocatedGoods
    have hrem_card : rem.card = m - k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        halloc_c, hcard_p]
    have hrem : rem.Nonempty := Finset.card_pos.1 (by omega)
    dsimp only [maxECESteps]
    rw [dite_eq_left hrem]
    set g := W.bestGood cyc.source rem hrem
    have hg : g ∉ cyc.alloc.allocatedGoods :=
      (Finset.mem_sdiff.1 (W.bestGood_mem cyc.source rem hrem)).2
    refine ⟨hEF1_c.giveGood_of_isUnenvied hUn hg, ?_, ?_⟩
    · rw [BundleAllocation.allocatedGoods_giveGood, Finset.card_insert_of_notMem hg, halloc_c,
        hcard_p]
    · calc prev.totalCycleSwaps + cyc.cycleSwaps
          ≤ k * (n * (n - 1)) + n * (n - 1) := Nat.add_le_add hswaps_p hswaps_c
        _ = (k + 1) * (n * (n - 1)) := (Nat.succ_mul k (n * (n - 1))).symm

/-- **Algorithm 3 (`MAX-ECE`)** allocates all `m` goods (`IsComplete`). -/
theorem isComplete_maxECE (W : AdditiveValuation n m R) (hn : 0 < n) :
    (maxECE W hn).IsComplete := by
  rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ]
  exact Finset.eq_univ_of_card _
    (by simpa [maxECE, maxECERun] using (maxECESteps_spec W hn m le_rfl).2.1)

/-- **Algorithm 3 (`MAX-ECE`)** returns an `EF1` allocation for every nonnegative additive
valuation. -/
theorem isEF1_maxECE (W : AdditiveValuation n m R) (hn : 0 < n) :
    W.toMonotoneValuation.IsEF1 (maxECE W hn) :=
  (maxECESteps_spec W hn m le_rfl).1

/-- Polynomial cycle-rotation bound for **Algorithm 3 (`MAX-ECE`)**: at most `m * n * (n - 1)`
cycle rotations. -/
theorem maxECERun_totalCycleSwaps_le (W : AdditiveValuation n m R) (hn : 0 < n) :
    (maxECERun W hn).totalCycleSwaps ≤ m * (n * (n - 1)) :=
  (maxECESteps_spec W hn m le_rfl).2.2

/-- Under identical additive valuations, an unenvied agent already exists in every allocation, so
`eliminateCycles` performs `0` rotations and leaves the allocation unchanged. -/
private theorem eliminateCycles_eq_of_identical {W : AdditiveValuation n m R} (hn : 0 < n)
    (hid : ∀ g i j, W.weight i g = W.weight j g) (A : BundleAllocation n m) :
    (W.toMonotoneValuation.eliminateCycles hn A).alloc = A ∧
      ∀ i : Fin n,
        W.bundleVal ⟨0, hn⟩ (A.bundle (W.toMonotoneValuation.eliminateCycles hn A).source) ≤
          W.bundleVal ⟨0, hn⟩ (A.bundle i) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsame (i j : Fin n) (S : Finset (Fin m)) : W.bundleVal i S = W.bundleVal j S :=
    Finset.sum_congr rfl fun g _ => hid g i j
  let f : Fin n → R := fun i => W.bundleVal ⟨0, hn⟩ (A.bundle i)
  have hmin_ex : ∃ s : Fin n, ∀ i : Fin n, f s ≤ f i := by
    obtain ⟨s, -, hs⟩ := Finset.mem_image.1
      (Finset.min'_mem (Finset.univ.image f) (Finset.univ_nonempty.image f))
    exact ⟨s, fun i => hs.symm ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ i))⟩
  obtain ⟨s₀, hs₀⟩ := hmin_ex
  have hUn₀ : W.toMonotoneValuation.IsUnenvied A s₀ := fun i henv => by
    simp only [MonotoneValuation.envies, AdditiveValuation.toMonotoneValuation_val] at henv
    rw [hsame i ⟨0, hn⟩, hsame i ⟨0, hn⟩] at henv
    exact not_lt_of_ge (hs₀ i) henv
  have hne : (Finset.univ.filter fun s => W.toMonotoneValuation.IsUnenvied A s).Nonempty :=
    ⟨s₀, Finset.mem_filter.2 ⟨Finset.mem_univ s₀, hUn₀⟩⟩
  have hcyc : W.toMonotoneValuation.eliminateCycles hn A =
      { alloc := A
        source := (Finset.univ.filter fun s => W.toMonotoneValuation.IsUnenvied A s).min' hne
        cycleSwaps := 0 } := by
    dsimp only [MonotoneValuation.eliminateCycles]
    cases W.toMonotoneValuation.envyEdgeCount A <;>
      dsimp only [MonotoneValuation.eliminateCyclesAux] <;>
      rw [dite_eq_left hne]
  rw [hcyc]
  refine ⟨rfl, fun i => ?_⟩
  have hUn : W.toMonotoneValuation.IsUnenvied A
      ((Finset.univ.filter fun s => W.toMonotoneValuation.IsUnenvied A s).min' hne) :=
    (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  have hnot := hUn i
  simp only [MonotoneValuation.envies, AdditiveValuation.toMonotoneValuation_val, not_lt] at hnot
  rwa [hsame i ⟨0, hn⟩, hsame i ⟨0, hn⟩] at hnot

/-- Key property of **Algorithm 3 (`MAX-ECE`)** used in Theorem 3 (`main.tex:788,797,815`): under
identical additive valuations, `maxECE W hn` produces an **exact EFX** allocation. -/
theorem isEFX_maxECE_of_identical {W : AdditiveValuation n m R} (hn : 0 < n)
    (hid : ∀ g i j, W.weight i g = W.weight j g) :
    IsEFX W (maxECE W hn) := by
  have hsame (i j : Fin n) (S : Finset (Fin m)) : W.bundleVal i S = W.bundleVal j S :=
    Finset.sum_congr rfl fun g _ => hid g i j
  have hstep : ∀ k ≤ m,
      let A := (maxECESteps W hn k).alloc
      IsEFX W A ∧
        ∀ g ∈ A.allocatedGoods, ∀ h ∉ A.allocatedGoods,
          W.weight ⟨0, hn⟩ h ≤ W.weight ⟨0, hn⟩ g := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨isEFX_empty W, fun g hg => absurd hg (by simp [maxECESteps])⟩
    | succ k ih =>
      intro hk
      obtain ⟨hEFX_p, hord_p⟩ := ih (Nat.le_of_succ_le hk)
      have hcard_p := (maxECESteps_spec W hn k (Nat.le_of_succ_le hk)).2.1
      set prev := maxECESteps W hn k
      obtain ⟨hcyc_eq, hmin_src⟩ := eliminateCycles_eq_of_identical hn hid prev.alloc
      set cyc := W.toMonotoneValuation.eliminateCycles hn prev.alloc
      set rem : Finset (Fin m) := Finset.univ \ cyc.alloc.allocatedGoods
      have hrem_card : rem.card = m - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hcyc_eq, hcard_p]
      have hrem : rem.Nonempty := Finset.card_pos.1 (by omega)
      dsimp only [maxECESteps]
      rw [dite_eq_left hrem]
      set g := W.bestGood cyc.source rem hrem
      have hg : g ∉ cyc.alloc.allocatedGoods :=
        (Finset.mem_sdiff.1 (W.bestGood_mem cyc.source rem hrem)).2
      have hbest : ∀ h ∈ rem, W.weight ⟨0, hn⟩ h ≤ W.weight ⟨0, hn⟩ g := fun h hh => by
        rw [hid h ⟨0, hn⟩ cyc.source, hid g ⟨0, hn⟩ cyc.source]
        exact W.weight_le_bestGood cyc.source hrem hh
      refine ⟨fun i j x hx => ?_, fun a ha b hb => ?_⟩
      · simp only [AdditiveValuation.toMonotoneValuation_val]
        have hmono_i : W.bundleVal i (prev.alloc.bundle i) ≤
            W.bundleVal i ((cyc.alloc.giveGood cyc.source g hg).bundle i) := by
          rcases eq_or_ne i cyc.source with rfl | his
          · rw [BundleAllocation.giveGood_bundle_self, hcyc_eq]
            exact W.toMonotoneValuation.mono cyc.source (Finset.subset_insert _ _)
          · rw [BundleAllocation.giveGood_bundle_of_ne _ g hg his, hcyc_eq]
        rcases eq_or_ne j cyc.source with hj | hjs
        · subst hj
          rw [BundleAllocation.giveGood_bundle_self] at hx ⊢
          have hg_not_s : g ∉ cyc.alloc.bundle cyc.source := fun hm =>
            hg (BundleAllocation.mem_allocatedGoods.2 ⟨cyc.source, hm⟩)
          rcases Finset.mem_insert.1 hx with rfl | hxold
          · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hg_not_s]
            calc W.bundleVal i (cyc.alloc.bundle cyc.source)
                = W.bundleVal ⟨0, hn⟩ (prev.alloc.bundle cyc.source) := by
                  rw [hcyc_eq, hsame i ⟨0, hn⟩]
              _ ≤ W.bundleVal ⟨0, hn⟩ (prev.alloc.bundle i) := hmin_src i
              _ = W.bundleVal i (prev.alloc.bundle i) := (hsame i ⟨0, hn⟩ _).symm
              _ ≤ W.bundleVal i ((cyc.alloc.giveGood cyc.source g hg).bundle i) := hmono_i
          · have hgx : g ≠ x := fun e => hg_not_s (e ▸ hxold)
            have hsdiff : insert g (cyc.alloc.bundle cyc.source) \ {x} =
                insert g (cyc.alloc.bundle cyc.source \ {x}) := by
              ext y
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨hy, hne⟩ => hy.imp_right (⟨·, hne⟩),
                fun hy => hy.elim (fun e => ⟨Or.inl e, e ▸ hgx⟩)
                  (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
            have hg_not' : g ∉ cyc.alloc.bundle cyc.source \ {x} := fun hm =>
              hg_not_s (Finset.mem_sdiff.1 hm).1
            rw [hsdiff, W.bundleVal_insert hg_not']
            have hwx_ge : W.weight i g ≤ W.weight i x := by
              rw [hid g i ⟨0, hn⟩, hid x i ⟨0, hn⟩]
              exact hord_p x (hcyc_eq ▸ BundleAllocation.mem_allocatedGoods.2 ⟨cyc.source, hxold⟩)
                g (hcyc_eq ▸ hg)
            have hadd := W.bundleVal_sdiff_singleton_add (i := i) hxold
            calc W.bundleVal i (cyc.alloc.bundle cyc.source \ {x}) + W.weight i g
                ≤ W.bundleVal i (cyc.alloc.bundle cyc.source \ {x}) + W.weight i x :=
                  add_le_add_right hwx_ge _
              _ = W.bundleVal i (cyc.alloc.bundle cyc.source) := hadd
              _ = W.bundleVal ⟨0, hn⟩ (prev.alloc.bundle cyc.source) := by
                rw [hcyc_eq, hsame i ⟨0, hn⟩]
              _ ≤ W.bundleVal ⟨0, hn⟩ (prev.alloc.bundle i) := hmin_src i
              _ = W.bundleVal i (prev.alloc.bundle i) := (hsame i ⟨0, hn⟩ _).symm
              _ ≤ W.bundleVal i ((cyc.alloc.giveGood cyc.source g hg).bundle i) := hmono_i
        · rw [BundleAllocation.giveGood_bundle_of_ne _ g hg hjs] at hx ⊢
          have hle : W.bundleVal i (cyc.alloc.bundle j \ {x}) ≤
              W.bundleVal i (prev.alloc.bundle i) := by
            rw [hcyc_eq]
            exact hEFX_p i j x (hcyc_eq ▸ hx)
          exact hle.trans hmono_i
      · rw [BundleAllocation.allocatedGoods_giveGood, Finset.mem_insert] at ha hb
        push Not at hb
        have hb_rem : b ∈ rem := Finset.mem_sdiff.2 ⟨Finset.mem_univ b, hb.2⟩
        rcases ha with rfl | haold
        · exact hbest b hb_rem
        · exact hord_p a (hcyc_eq ▸ haold) b (hcyc_eq ▸ hb.2)
  exact (hstep m le_rfl).1

end MaxECE

/-! ### Part 2: Algorithm 4 & Theorem 3 -/

section Theorem3

/-- Core two-agent identical-days `1/2`-TEFX algebra: given a single-day valuation `(v₁, v₂)` on
`Fin k` and two partitions `(odd0, odd1)` (EFX for `v₁`, EF for `v₂`) and `(even0, even1)`
(EF for `v₁`, EFX for `v₂`), repeating `(odd0, odd1)` on odd rounds (`0, 2, 4, …`) and
`(even0, even1)` on even rounds (`1, 3, 5, …`) is `1/2`-TEFX at every round `t`. -/
private theorem half_tefx_two_agent_core {k : ℕ} (v₁ v₂ : Fin k → ℝ)
    (hv₁ : ∀ x, 0 ≤ v₁ x) (hv₂ : ∀ x, 0 ≤ v₂ x)
    (odd0 odd1 even0 even1 : Finset (Fin k))
    (hodd_disj : Disjoint odd0 odd1) (hodd_univ : odd0 ∪ odd1 = Finset.univ)
    (heven_disj : Disjoint even0 even1) (heven_univ : even0 ∪ even1 = Finset.univ)
    (hodd_efx1 : ∀ x ∈ odd1, ∑ y ∈ odd1 \ {x}, v₁ y ≤ ∑ y ∈ odd0, v₁ y)
    (hodd_ef2 : ∑ y ∈ odd0, v₂ y ≤ ∑ y ∈ odd1, v₂ y)
    (heven_ef1 : ∑ y ∈ even1, v₁ y ≤ ∑ y ∈ even0, v₁ y)
    (heven_efx2 : ∀ x ∈ even0, ∑ y ∈ even0 \ {x}, v₂ y ≤ ∑ y ∈ even1, v₂ y)
    (cOdd cEven : ℕ) (hrel : cOdd = cEven ∨ cOdd = cEven + 1) :
    ((cOdd = 1 ∧ cEven = 0 → ∀ x ∈ odd1,
        (1 / 2 : ℝ) * (∑ y ∈ odd1 \ {x}, v₁ y) ≤ ∑ y ∈ odd0, v₁ y) ∧
      (¬ (cOdd = 1 ∧ cEven = 0) →
        (1 / 2 : ℝ) * ((cOdd : ℝ) * (∑ y ∈ odd1, v₁ y) + (cEven : ℝ) * (∑ y ∈ even1, v₁ y)) ≤
          (cOdd : ℝ) * (∑ y ∈ odd0, v₁ y) + (cEven : ℝ) * (∑ y ∈ even0, v₁ y))) ∧
    (1 / 2 : ℝ) * ((cOdd : ℝ) * (∑ y ∈ odd0, v₂ y) + (cEven : ℝ) * (∑ y ∈ even0, v₂ y)) ≤
      (cOdd : ℝ) * (∑ y ∈ odd1, v₂ y) + (cEven : ℝ) * (∑ y ∈ even1, v₂ y) := by
  have hsum_nn (f : Fin k → ℝ) (hf : ∀ x, 0 ≤ f x) (S : Finset (Fin k)) : 0 ≤ ∑ y ∈ S, f y :=
    Finset.sum_nonneg fun y _ => hf y
  have hhalf_of_card_ne_one (f : Fin k → ℝ) (hf : ∀ x, 0 ≤ f x) (A B : Finset (Fin k))
      (hefx : ∀ x ∈ B, ∑ y ∈ B \ {x}, f y ≤ ∑ y ∈ A, f y) (hcard : B.card ≠ 1) :
      (1 / 2 : ℝ) * (∑ y ∈ B, f y) ≤ ∑ y ∈ A, f y := by
    rcases Nat.eq_zero_or_pos B.card with h0 | hpos
    · rw [Finset.card_eq_zero.1 h0, Finset.sum_empty, mul_zero]
      exact hsum_nn f hf A
    · obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < B.card)
      have h1 : ∑ y ∈ B, f y - f x₁ ≤ ∑ y ∈ A, f y := by
        have hadd := Finset.sum_sdiff_eq_sub (Finset.singleton_subset_iff.2 hx₁) (f := f)
        rw [Finset.sum_singleton] at hadd
        linarith [hefx x₁ hx₁]
      have h2 : ∑ y ∈ B, f y - f x₂ ≤ ∑ y ∈ A, f y := by
        have hadd := Finset.sum_sdiff_eq_sub (Finset.singleton_subset_iff.2 hx₂) (f := f)
        rw [Finset.sum_singleton] at hadd
        linarith [hefx x₂ hx₂]
      have hpair : f x₁ + f x₂ ≤ ∑ y ∈ B, f y := by
        rw [← Finset.sum_pair hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.insert_subset_iff.2 ⟨hx₁, Finset.singleton_subset_iff.2 hx₂⟩)
          fun y _ _ => hf y
      linarith
  have htot (f : Fin k → ℝ) :
      (∑ y ∈ odd0, f y) + (∑ y ∈ odd1, f y) = (∑ y ∈ even0, f y) + (∑ y ∈ even1, f y) := by
    rw [← Finset.sum_union hodd_disj, ← Finset.sum_union heven_disj, hodd_univ, heven_univ]
  constructor
  · constructor
    · rintro ⟨_, _⟩ x hx
      have hnn := hsum_nn v₁ hv₁ (odd1 \ {x})
      linarith [hodd_efx1 x hx]
    · intro hnot10
      by_cases hcard : odd1.card = 1
      · obtain ⟨g, rfl⟩ := Finset.card_eq_one.1 hcard
        have hg_even : g ∈ even0 ∨ g ∈ even1 := by
          have : g ∈ even0 ∪ even1 := by rw [heven_univ]; exact Finset.mem_univ g
          exact Finset.mem_union.1 this
        have hge_g : v₁ g ≤ ∑ y ∈ even0, v₁ y := by
          rcases hg_even with h0 | h1
          · exact Finset.single_le_sum (fun y _ => hv₁ y) h0
          · exact (Finset.single_le_sum (fun y _ => hv₁ y) h1).trans heven_ef1
        have hsum_odd1 : ∑ y ∈ ({g} : Finset (Fin k)), v₁ y = v₁ g := Finset.sum_singleton _ _
        rw [hsum_odd1]
        have htot1 : (∑ y ∈ odd0, v₁ y) + v₁ g = (∑ y ∈ even0, v₁ y) + (∑ y ∈ even1, v₁ y) := by
          simpa [hsum_odd1] using htot v₁
        have hnn0 := hsum_nn v₁ hv₁ odd0
        have hnn_g := hv₁ g
        have he1_le_o0 : ∑ y ∈ even1, v₁ y ≤ ∑ y ∈ odd0, v₁ y := by linarith
        rcases hrel with rfl | rfl
        · have hday : (1 / 2 : ℝ) * (v₁ g + ∑ y ∈ even1, v₁ y) ≤
              (∑ y ∈ odd0, v₁ y) + (∑ y ∈ even0, v₁ y) := by linarith
          have hmul := mul_le_mul_of_nonneg_left hday (Nat.cast_nonneg cOdd : (0 : ℝ) ≤ cOdd)
          linarith
        · have hce_pos : 1 ≤ cEven := by omega
          have hce_r : (1 : ℝ) ≤ (cEven : ℝ) := by exact_mod_cast hce_pos
          have hce_nn : (0 : ℝ) ≤ (cEven : ℝ) := by linarith
          have hm1 : (cEven : ℝ) * v₁ g ≤ (cEven : ℝ) * (∑ y ∈ even0, v₁ y) :=
            mul_le_mul_of_nonneg_left hge_g hce_nn
          have hm2 : v₁ g ≤ (cEven : ℝ) * (∑ y ∈ even0, v₁ y) := by
            have := mul_le_mul_of_nonneg_right hce_r hnn_g
            linarith
          have hm3 : (cEven : ℝ) * (∑ y ∈ even1, v₁ y) ≤ (cEven : ℝ) * (∑ y ∈ odd0, v₁ y) :=
            mul_le_mul_of_nonneg_left he1_le_o0 hce_nn
          have hm4 : (0 : ℝ) ≤ (cEven : ℝ) * (∑ y ∈ odd0, v₁ y) := mul_nonneg hce_nn hnn0
          push_cast
          linarith
      · have hhalf := hhalf_of_card_ne_one v₁ hv₁ odd0 odd1 hodd_efx1 hcard
        have hco : (0 : ℝ) ≤ (cOdd : ℝ) := Nat.cast_nonneg _
        have hce : (0 : ℝ) ≤ (cEven : ℝ) := Nat.cast_nonneg _
        have hnn_e1 := hsum_nn v₁ hv₁ even1
        have hm1 : (cOdd : ℝ) * ((1 / 2 : ℝ) * (∑ y ∈ odd1, v₁ y)) ≤
            (cOdd : ℝ) * (∑ y ∈ odd0, v₁ y) := mul_le_mul_of_nonneg_left hhalf hco
        have hm2 : (cEven : ℝ) * ((1 / 2 : ℝ) * (∑ y ∈ even1, v₁ y)) ≤
            (cEven : ℝ) * (∑ y ∈ even0, v₁ y) :=
          mul_le_mul_of_nonneg_left (by linarith) hce
        linarith
  · by_cases hcard : even0.card = 1
    · obtain ⟨g, rfl⟩ := Finset.card_eq_one.1 hcard
      have hg_odd : g ∈ odd0 ∨ g ∈ odd1 := by
        have : g ∈ odd0 ∪ odd1 := by rw [hodd_univ]; exact Finset.mem_univ g
        exact Finset.mem_union.1 this
      have hge_g : v₂ g ≤ ∑ y ∈ odd1, v₂ y := by
        rcases hg_odd with h0 | h1
        · exact (Finset.single_le_sum (fun y _ => hv₂ y) h0).trans hodd_ef2
        · exact Finset.single_le_sum (fun y _ => hv₂ y) h1
      have hsum_even0 : ∑ y ∈ ({g} : Finset (Fin k)), v₂ y = v₂ g := Finset.sum_singleton _ _
      rw [hsum_even0]
      have hco_ge : (cEven : ℝ) ≤ (cOdd : ℝ) := by
        rcases hrel with rfl | rfl
        · exact le_rfl
        · push_cast; linarith
      have hce : (0 : ℝ) ≤ (cEven : ℝ) := Nat.cast_nonneg _
      have hco : (0 : ℝ) ≤ (cOdd : ℝ) := Nat.cast_nonneg _
      have hnn_e1 := hsum_nn v₂ hv₂ even1
      have hm1 : (cOdd : ℝ) * (∑ y ∈ odd0, v₂ y) ≤ (cOdd : ℝ) * (∑ y ∈ odd1, v₂ y) :=
        mul_le_mul_of_nonneg_left hodd_ef2 hco
      have hm2 : (cEven : ℝ) * v₂ g ≤ (cOdd : ℝ) * v₂ g :=
        mul_le_mul_of_nonneg_right hco_ge (hv₂ g)
      have hm3 : (cOdd : ℝ) * v₂ g ≤ (cOdd : ℝ) * (∑ y ∈ odd1, v₂ y) :=
        mul_le_mul_of_nonneg_left hge_g hco
      have hm4 : (0 : ℝ) ≤ (cEven : ℝ) * (∑ y ∈ even1, v₂ y) := mul_nonneg hce hnn_e1
      linarith
    · have hhalf := hhalf_of_card_ne_one v₂ hv₂ even1 even0 heven_efx2 hcard
      have hco : (0 : ℝ) ≤ (cOdd : ℝ) := Nat.cast_nonneg _
      have hce : (0 : ℝ) ≤ (cEven : ℝ) := Nat.cast_nonneg _
      have hnn_o0 := hsum_nn v₂ hv₂ odd0
      have hm1 : (cOdd : ℝ) * ((1 / 2 : ℝ) * (∑ y ∈ odd0, v₂ y)) ≤
          (cOdd : ℝ) * (∑ y ∈ odd1, v₂ y) :=
        mul_le_mul_of_nonneg_left (by linarith) hco
      have hm2 : (cEven : ℝ) * ((1 / 2 : ℝ) * (∑ y ∈ even0, v₂ y)) ≤
          (cEven : ℝ) * (∑ y ∈ even1, v₂ y) :=
        mul_le_mul_of_nonneg_left hhalf hce
      linarith

/-- **Algorithm 4 (`\label{alg:atefxidenticaldays}`, `main.tex:780-808`)**: given day-0-to-day-`t`
valuation-preserving bijections on a 2-agent identical-days instance with `0 < T`, computes the
odd-day and even-day partitions via `maxECE` on day `0` and assigns every day accordingly. -/
noncomputable def identicalDaysHalfTEFXAlloc {m T : ℕ} (I : TemporalInstance 2 m T ℝ) (hT : 0 < T)
    (dayBij : ∀ t : Fin T,
      {g : Fin m // g ∈ I.roundGoods ⟨0, hT⟩} ≃ {g : Fin m // g ∈ I.roundGoods t}) :
    BundleAllocation 2 m :=
  let k := (I.roundGoods ⟨0, hT⟩).card
  let e0 : Fin k ≃ {g : Fin m // g ∈ I.roundGoods ⟨0, hT⟩} :=
    (I.roundGoods ⟨0, hT⟩).equivFin.symm
  let W1 : AdditiveValuation 2 k ℝ :=
    { weight := fun _ x => I.val.weight 0 (e0 x).1
      weight_nonneg := fun _ x => I.val.weight_nonneg 0 (e0 x).1 }
  let W2 : AdditiveValuation 2 k ℝ :=
    { weight := fun _ x => I.val.weight 1 (e0 x).1
      weight_nonneg := fun _ x => I.val.weight_nonneg 1 (e0 x).1 }
  let A1 := maxECE W1 (by decide)
  let A2 := maxECE W2 (by decide)
  let odd0 : Finset (Fin k) :=
    if ∑ x ∈ A1.bundle 0, I.val.weight 1 (e0 x).1 ≥ ∑ x ∈ A1.bundle 1, I.val.weight 1 (e0 x).1
    then A1.bundle 1 else A1.bundle 0
  let even0 : Finset (Fin k) :=
    if ∑ x ∈ A2.bundle 0, I.val.weight 0 (e0 x).1 ≥ ∑ x ∈ A2.bundle 1, I.val.weight 0 (e0 x).1
    then A2.bundle 0 else A2.bundle 1
  BundleAllocation.ofAssignment fun g : Fin m =>
    let t := I.arrival g
    let x := e0.symm ((dayBij t).symm ⟨g, (I.mem_roundGoods t g).2 rfl⟩)
    if t.val % 2 = 0 then (if x ∈ odd0 then 0 else 1)
    else (if x ∈ even0 then 0 else 1)

theorem isComplete_identicalDaysHalfTEFXAlloc {m T : ℕ} (I : TemporalInstance 2 m T ℝ) (hT : 0 < T)
    (dayBij : ∀ t : Fin T,
      {g : Fin m // g ∈ I.roundGoods ⟨0, hT⟩} ≃ {g : Fin m // g ∈ I.roundGoods t}) :
    (identicalDaysHalfTEFXAlloc I hT dayBij).IsComplete :=
  BundleAllocation.isComplete_ofAssignment _

/-- Correctness of **Algorithm 4**: produces a `1/2`-TEFX
allocation for every 2-agent identical-days instance with `0 < T`. -/
theorem isHalfTEFX_identicalDaysHalfTEFXAlloc {m T : ℕ} (I : TemporalInstance 2 m T ℝ) (hT : 0 < T)
    (dayBij : ∀ t : Fin T,
      {g : Fin m // g ∈ I.roundGoods ⟨0, hT⟩} ≃ {g : Fin m // g ∈ I.roundGoods t})
    (hpres : ∀ (t : Fin T) (i : Fin 2) (g : {x : Fin m // x ∈ I.roundGoods ⟨0, hT⟩}),
      I.val.weight i g.1 = I.val.weight i (dayBij t g).1) :
    I.IsAlphaTEFX (1 / 2 : ℝ) (identicalDaysHalfTEFXAlloc I hT dayBij) := by
  let k := (I.roundGoods ⟨0, hT⟩).card
  let e0 : Fin k ≃ {g : Fin m // g ∈ I.roundGoods ⟨0, hT⟩} :=
    (I.roundGoods ⟨0, hT⟩).equivFin.symm
  let W1 : AdditiveValuation 2 k ℝ :=
    { weight := fun _ x => I.val.weight 0 (e0 x).1
      weight_nonneg := fun _ x => I.val.weight_nonneg 0 (e0 x).1 }
  let W2 : AdditiveValuation 2 k ℝ :=
    { weight := fun _ x => I.val.weight 1 (e0 x).1
      weight_nonneg := fun _ x => I.val.weight_nonneg 1 (e0 x).1 }
  let A1 := maxECE W1 (by decide)
  let A2 := maxECE W2 (by decide)
  have hA1_comp : A1.IsComplete := isComplete_maxECE W1 (by decide)
  have hA2_comp : A2.IsComplete := isComplete_maxECE W2 (by decide)
  have hA1_efx : IsEFX W1 A1 := isEFX_maxECE_of_identical (by decide) (fun _ _ _ => rfl)
  have hA2_efx : IsEFX W2 A2 := isEFX_maxECE_of_identical (by decide) (fun _ _ _ => rfl)
  let v₁ : Fin k → ℝ := fun x => I.val.weight 0 (e0 x).1
  let v₂ : Fin k → ℝ := fun x => I.val.weight 1 (e0 x).1
  let odd0 : Finset (Fin k) :=
    if ∑ x ∈ A1.bundle 0, v₂ x ≥ ∑ x ∈ A1.bundle 1, v₂ x then A1.bundle 1 else A1.bundle 0
  let odd1 : Finset (Fin k) :=
    if ∑ x ∈ A1.bundle 0, v₂ x ≥ ∑ x ∈ A1.bundle 1, v₂ x then A1.bundle 0 else A1.bundle 1
  let even0 : Finset (Fin k) :=
    if ∑ x ∈ A2.bundle 0, v₁ x ≥ ∑ x ∈ A2.bundle 1, v₁ x then A2.bundle 0 else A2.bundle 1
  let even1 : Finset (Fin k) :=
    if ∑ x ∈ A2.bundle 0, v₁ x ≥ ∑ x ∈ A2.bundle 1, v₁ x then A2.bundle 1 else A2.bundle 0
  have hpart (B : BundleAllocation 2 k) (hB : B.IsComplete) :
      Disjoint (B.bundle 0) (B.bundle 1) ∧ B.bundle 0 ∪ B.bundle 1 = Finset.univ := by
    refine ⟨B.pairwiseDisjoint (by decide), Finset.eq_univ_iff_forall.2 fun x => ?_⟩
    obtain ⟨i, hi⟩ := hB x
    fin_cases i
    · exact Finset.mem_union_left _ hi
    · exact Finset.mem_union_right _ hi
  have hodd_disj : Disjoint odd0 odd1 := by
    dsimp only [odd0, odd1]
    split_ifs
    · exact (hpart A1 hA1_comp).1.symm
    · exact (hpart A1 hA1_comp).1
  have hodd_univ : odd0 ∪ odd1 = Finset.univ := by
    dsimp only [odd0, odd1]
    split_ifs
    · rw [Finset.union_comm]; exact (hpart A1 hA1_comp).2
    · exact (hpart A1 hA1_comp).2
  have heven_disj : Disjoint even0 even1 := by
    dsimp only [even0, even1]
    split_ifs
    · exact (hpart A2 hA2_comp).1
    · exact (hpart A2 hA2_comp).1.symm
  have heven_univ : even0 ∪ even1 = Finset.univ := by
    dsimp only [even0, even1]
    split_ifs
    · exact (hpart A2 hA2_comp).2
    · rw [Finset.union_comm]; exact (hpart A2 hA2_comp).2
  have hodd_efx1 : ∀ x ∈ odd1, ∑ y ∈ odd1 \ {x}, v₁ y ≤ ∑ y ∈ odd0, v₁ y := by
    dsimp only [odd0, odd1]
    split_ifs
    · exact fun x hx => hA1_efx 1 0 x hx
    · exact fun x hx => hA1_efx 0 1 x hx
  have hodd_ef2 : ∑ y ∈ odd0, v₂ y ≤ ∑ y ∈ odd1, v₂ y := by
    dsimp only [odd0, odd1]
    split_ifs with h
    · exact h
    · exact le_of_not_ge h
  have heven_ef1 : ∑ y ∈ even1, v₁ y ≤ ∑ y ∈ even0, v₁ y := by
    dsimp only [even0, even1]
    split_ifs with h
    · exact h
    · exact le_of_not_ge h
  have heven_efx2 : ∀ x ∈ even0, ∑ y ∈ even0 \ {x}, v₂ y ≤ ∑ y ∈ even1, v₂ y := by
    dsimp only [even0, even1]
    split_ifs
    · exact fun x hx => hA2_efx 1 0 x hx
    · exact fun x hx => hA2_efx 0 1 x hx
  have hnot_odd : ∀ y : Fin k, y ∉ odd0 ↔ y ∈ odd1 := fun y =>
    ⟨fun h => (Finset.mem_union.1 (hodd_univ ▸ Finset.mem_univ y)).resolve_left h,
     fun h hm => Finset.disjoint_left.1 hodd_disj hm h⟩
  have hnot_even : ∀ y : Fin k, y ∉ even0 ↔ y ∈ even1 := fun y =>
    ⟨fun h => (Finset.mem_union.1 (heven_univ ▸ Finset.mem_univ y)).resolve_left h,
     fun h hm => Finset.disjoint_left.1 heven_disj hm h⟩
  set A := identicalDaysHalfTEFXAlloc I hT dayBij
  have hday_sum (s : Fin T) (ag i : Fin 2) :
      I.val.bundleVal i (A.bundle ag ∩ I.roundGoods s) =
        if s.val % 2 = 0 then
          ∑ x ∈ (if ag = 0 then odd0 else odd1), I.val.weight i (e0 x).1
        else
          ∑ x ∈ (if ag = 0 then even0 else even1), I.val.weight i (e0 x).1 := by
    let φ : Fin k → Fin m := fun x => (dayBij s (e0 x)).1
    have hφ_inj : Function.Injective φ := fun x₁ x₂ h =>
      e0.injective ((dayBij s).injective (Subtype.ext h))
    have hset : A.bundle ag ∩ I.roundGoods s =
        (if s.val % 2 = 0 then (if ag = 0 then odd0 else odd1)
         else (if ag = 0 then even0 else even1)).image φ := by
      ext g
      simp only [Finset.mem_inter, TemporalInstance.mem_roundGoods, Finset.mem_image]
      constructor
      · rintro ⟨hgA, hgs⟩
        let x := e0.symm ((dayBij s).symm ⟨g, (I.mem_roundGoods s g).2 hgs⟩)
        refine ⟨x, ?_, by simp [φ, x]⟩
        have hmemA := BundleAllocation.mem_ofAssignment.1 hgA
        subst hgs
        change (if (I.arrival g).val % 2 = 0 then (if x ∈ odd0 then (0 : Fin 2) else 1)
          else (if x ∈ even0 then (0 : Fin 2) else 1)) = ag at hmemA
        by_cases hp : (I.arrival g).val % 2 = 0
        · rw [ite_eq_left hp] at hmemA ⊢
          by_cases hx : x ∈ odd0
          · rw [ite_eq_left hx] at hmemA; subst hmemA; simpa using hx
          · rw [ite_eq_right hx] at hmemA; subst hmemA
            simpa [show (1 : Fin 2) ≠ 0 by decide] using (hnot_odd x).1 hx
        · rw [ite_eq_right hp] at hmemA ⊢
          by_cases hx : x ∈ even0
          · rw [ite_eq_left hx] at hmemA; subst hmemA; simpa using hx
          · rw [ite_eq_right hx] at hmemA; subst hmemA
            simpa [show (1 : Fin 2) ≠ 0 by decide] using (hnot_even x).1 hx
      · rintro ⟨x, hx, rfl⟩
        have hmemR : φ x ∈ I.roundGoods s := (dayBij s (e0 x)).2
        have harr : I.arrival (φ x) = s := (I.mem_roundGoods s (φ x)).1 hmemR
        refine ⟨BundleAllocation.mem_ofAssignment.2 ?_, harr⟩
        have hsub : e0.symm ((dayBij (I.arrival (φ x))).symm
            ⟨φ x, (I.mem_roundGoods (I.arrival (φ x)) (φ x)).2 rfl⟩) = x := by
          generalize_proofs hp1
          revert hp1
          rw [harr]
          intro _; simp [φ]
        change (if (I.arrival (φ x)).val % 2 = 0 then
            (if e0.symm ((dayBij (I.arrival (φ x))).symm
              ⟨φ x, (I.mem_roundGoods (I.arrival (φ x)) (φ x)).2 rfl⟩) ∈ odd0
              then (0 : Fin 2) else 1)
          else
            (if e0.symm ((dayBij (I.arrival (φ x))).symm
              ⟨φ x, (I.mem_roundGoods (I.arrival (φ x)) (φ x)).2 rfl⟩) ∈ even0
              then (0 : Fin 2) else 1)) = ag
        rw [hsub, harr]
        by_cases hp : s.val % 2 = 0
        · rw [ite_eq_left hp] at hx ⊢
          fin_cases ag
          · exact ite_eq_left hx
          · exact ite_eq_right ((hnot_odd x).2 hx)
        · rw [ite_eq_right hp] at hx ⊢
          fin_cases ag
          · exact ite_eq_left hx
          · exact ite_eq_right ((hnot_even x).2 hx)
    rw [hset, AdditiveValuation.bundleVal, Finset.sum_image (fun _ _ _ _ h => hφ_inj h)]
    have hwt (x : Fin k) : I.val.weight i (φ x) = I.val.weight i (e0 x).1 :=
      (hpres s i (e0 x)).symm
    split_ifs <;> exact Finset.sum_congr rfl fun x _ => hwt x
  have hcum_sum (t : Fin T) (ag i : Fin 2) :
      let oddDays := (Finset.univ.filter fun s : Fin T => s ≤ t ∧ s.val % 2 = 0).card
      let evenDays := (Finset.univ.filter fun s : Fin T => s ≤ t ∧ s.val % 2 ≠ 0).card
      I.val.bundleVal i ((I.prefixAlloc A t).bundle ag) =
        (oddDays : ℝ) * (∑ x ∈ (if ag = 0 then odd0 else odd1), I.val.weight i (e0 x).1) +
        (evenDays : ℝ) * (∑ x ∈ (if ag = 0 then even0 else even1), I.val.weight i (e0 x).1) := by
    intro oddDays evenDays
    have hpart_t : (I.prefixAlloc A t).bundle ag =
        (Finset.univ.filter fun s : Fin T => s ≤ t).biUnion
          fun s => A.bundle ag ∩ I.roundGoods s := by
      ext g
      simp only [TemporalInstance.prefixAlloc_bundle, Finset.mem_inter,
        TemporalInstance.mem_prefixGoods, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, TemporalInstance.mem_roundGoods]
      exact ⟨fun ⟨hgA, hle⟩ => ⟨I.arrival g, hle, hgA, rfl⟩,
        fun ⟨s, hst, hgA, hgs⟩ => ⟨hgA, hgs ▸ hst⟩⟩
    have hdisj_t : Set.PairwiseDisjoint (↑(Finset.univ.filter fun s : Fin T => s ≤ t))
        (fun s => A.bundle ag ∩ I.roundGoods s) := fun s₁ _ s₂ _ hne =>
      (I.pairwiseDisjoint_roundGoods hne).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [hpart_t, AdditiveValuation.bundleVal, Finset.sum_biUnion hdisj_t]
    have hstep : ∀ s ∈ Finset.univ.filter (fun s : Fin T => s ≤ t),
        ∑ g ∈ A.bundle ag ∩ I.roundGoods s, I.val.weight i g =
          if s.val % 2 = 0 then
            ∑ x ∈ (if ag = 0 then odd0 else odd1), I.val.weight i (e0 x).1
          else
            ∑ x ∈ (if ag = 0 then even0 else even1), I.val.weight i (e0 x).1 :=
      fun s _ => hday_sum s ag i
    rw [Finset.sum_congr rfl hstep,
      ← Finset.sum_filter_add_sum_filter_not _ (fun s : Fin T => s.val % 2 = 0)]
    have hodd_f : (Finset.univ.filter fun s : Fin T => s ≤ t).filter (fun s => s.val % 2 = 0) =
        Finset.univ.filter fun s : Fin T => s ≤ t ∧ s.val % 2 = 0 := by
      ext s; simp
    have heven_f : (Finset.univ.filter fun s : Fin T => s ≤ t).filter (fun s => ¬ s.val % 2 = 0) =
        Finset.univ.filter fun s : Fin T => s ≤ t ∧ s.val % 2 ≠ 0 := by
      ext s; simp
    rw [hodd_f, heven_f]
    have hs1 : ∑ s ∈ Finset.univ.filter (fun s : Fin T => s ≤ t ∧ s.val % 2 = 0),
        (if s.val % 2 = 0 then ∑ x ∈ (if ag = 0 then odd0 else odd1), I.val.weight i (e0 x).1
         else ∑ x ∈ (if ag = 0 then even0 else even1), I.val.weight i (e0 x).1) =
        (oddDays : ℝ) * (∑ x ∈ (if ag = 0 then odd0 else odd1), I.val.weight i (e0 x).1) := by
      calc ∑ s ∈ Finset.univ.filter (fun s : Fin T => s ≤ t ∧ s.val % 2 = 0),
            (if s.val % 2 = 0 then ∑ x ∈ (if ag = 0 then odd0 else odd1), I.val.weight i (e0 x).1
             else ∑ x ∈ (if ag = 0 then even0 else even1), I.val.weight i (e0 x).1)
          = ∑ _s ∈ Finset.univ.filter (fun s : Fin T => s ≤ t ∧ s.val % 2 = 0),
              (∑ x ∈ (if ag = 0 then odd0 else odd1), I.val.weight i (e0 x).1) :=
            Finset.sum_congr rfl fun s hs => ite_eq_left (Finset.mem_filter.1 hs).2.2
        _ = (oddDays : ℝ) * (∑ x ∈ (if ag = 0 then odd0 else odd1), I.val.weight i (e0 x).1) := by
            simp [oddDays]
    have hs2 : ∑ s ∈ Finset.univ.filter (fun s : Fin T => s ≤ t ∧ s.val % 2 ≠ 0),
        (if s.val % 2 = 0 then ∑ x ∈ (if ag = 0 then odd0 else odd1), I.val.weight i (e0 x).1
         else ∑ x ∈ (if ag = 0 then even0 else even1), I.val.weight i (e0 x).1) =
        (evenDays : ℝ) * (∑ x ∈ (if ag = 0 then even0 else even1), I.val.weight i (e0 x).1) := by
      calc ∑ s ∈ Finset.univ.filter (fun s : Fin T => s ≤ t ∧ s.val % 2 ≠ 0),
            (if s.val % 2 = 0 then ∑ x ∈ (if ag = 0 then odd0 else odd1), I.val.weight i (e0 x).1
             else ∑ x ∈ (if ag = 0 then even0 else even1), I.val.weight i (e0 x).1)
          = ∑ _s ∈ Finset.univ.filter (fun s : Fin T => s ≤ t ∧ s.val % 2 ≠ 0),
              (∑ x ∈ (if ag = 0 then even0 else even1), I.val.weight i (e0 x).1) :=
            Finset.sum_congr rfl fun s hs => ite_eq_right (Finset.mem_filter.1 hs).2.2
        _ = (evenDays : ℝ) *
              (∑ x ∈ (if ag = 0 then even0 else even1), I.val.weight i (e0 x).1) := by
            simp [evenDays]
    rw [hs1, hs2]
  have hcounts (t : Fin T) :
      let oddDays := (Finset.univ.filter fun s : Fin T => s ≤ t ∧ s.val % 2 = 0).card
      let evenDays := (Finset.univ.filter fun s : Fin T => s ≤ t ∧ s.val % 2 ≠ 0).card
      (oddDays = evenDays ∨ oddDays = evenDays + 1) ∧
        (oddDays = 1 ∧ evenDays = 0 ↔ t.val = 0) := by
    intro oddDays evenDays
    have hcard_eq : ∀ P : ℕ → Prop, [DecidablePred P] →
        (Finset.univ.filter fun s : Fin T => s ≤ t ∧ P s.val).card =
          ((Finset.range (t.val + 1)).filter P).card := fun P _ => by
      refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
      · intro s hs
        obtain ⟨hle, hP⟩ := (Finset.mem_filter.1 hs).2
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hle), hP⟩
      · intro s₁ _ s₂ _ h; exact Fin.ext h
      · intro b hb
        obtain ⟨hblt, hP⟩ := Finset.mem_filter.1 hb
        have hblt' : b < t.val + 1 := Finset.mem_range.1 hblt
        exact ⟨⟨b, by omega⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.2 (by dsimp; omega), hP⟩,
          rfl⟩
    have hodd_r : oddDays = ((Finset.range (t.val + 1)).filter fun x => x % 2 = 0).card :=
      hcard_eq (fun x => x % 2 = 0)
    have heven_r : evenDays = ((Finset.range (t.val + 1)).filter fun x => x % 2 ≠ 0).card :=
      hcard_eq (fun x => x % 2 ≠ 0)
    have hind : ∀ r : ℕ,
        ((Finset.range (r + 1)).filter fun x => x % 2 = 0).card = r / 2 + 1 ∧
        ((Finset.range (r + 1)).filter fun x => x % 2 ≠ 0).card = (r + 1) / 2 := by
      intro r
      induction r with
      | zero => decide
      | succ r ih =>
        rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
        have hnot : r + 1 ∉ Finset.range (r + 1) := Finset.notMem_range_self
        by_cases hp : (r + 1) % 2 = 0
        · rw [ite_eq_left hp, ite_eq_right (not_not.2 hp),
            Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.1 h).1)]
          omega
        · rw [ite_eq_right hp, ite_eq_left hp,
            Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.1 h).1)]
          omega
    obtain ⟨h1, h2⟩ := hind t.val
    rw [hodd_r, heven_r, h1, h2]
    omega
  rw [TemporalInstance.isAlphaTEFX_iff]
  intro t
  rw [isAlphaEFX_iff]
  intro i j g hg
  have hmono_rem : I.val.bundleVal i ((I.prefixAlloc A t).bundle j \ {g}) ≤
      I.val.bundleVal i ((I.prefixAlloc A t).bundle j) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => I.val.weight_nonneg i _
  rcases eq_or_ne i j with rfl | hij
  · have hnn := I.val.bundleVal_nonneg i ((I.prefixAlloc A t).bundle i \ {g})
    linarith
  · obtain ⟨hrel, ht0_iff⟩ := hcounts t
    set oddDays := (Finset.univ.filter fun s : Fin T => s ≤ t ∧ s.val % 2 = 0).card
    set evenDays := (Finset.univ.filter fun s : Fin T => s ≤ t ∧ s.val % 2 ≠ 0).card
    have hcore := half_tefx_two_agent_core v₁ v₂ (fun x => I.val.weight_nonneg 0 (e0 x).1)
      (fun x => I.val.weight_nonneg 1 (e0 x).1) odd0 odd1 even0 even1 hodd_disj hodd_univ
      heven_disj heven_univ hodd_efx1 hodd_ef2 heven_ef1 heven_efx2 oddDays evenDays hrel
    have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by
      rcases x with ⟨v, hv⟩
      rcases Nat.eq_zero_or_pos v with rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr (Fin.ext (by dsimp; omega))
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · exact absurd rfl hij
    · by_cases ht0 : t.val = 0
      · have ht_eq : t = ⟨0, hT⟩ := Fin.ext ht0
        subst ht_eq
        have hpref0 (ag : Fin 2) : (I.prefixAlloc A ⟨0, hT⟩).bundle ag =
            A.bundle ag ∩ I.roundGoods ⟨0, hT⟩ := by
          ext y
          simp only [TemporalInstance.prefixAlloc_bundle, Finset.mem_inter,
            TemporalInstance.mem_prefixGoods, TemporalInstance.mem_roundGoods,
            Fin.le_iff_val_le_val, Fin.ext_iff]
          exact and_congr_right fun _ => by omega
        have hval0 : I.val.bundleVal 0 ((I.prefixAlloc A ⟨0, hT⟩).bundle 0) =
            ∑ x ∈ odd0, v₁ x := by
          rw [hpref0 0, hday_sum ⟨0, hT⟩ 0 0]; simp [v₁]
        have hval1 : I.val.bundleVal 0 ((I.prefixAlloc A ⟨0, hT⟩).bundle 1) =
            ∑ x ∈ odd1, v₁ x := by
          rw [hpref0 1, hday_sum ⟨0, hT⟩ 1 0]; simp [v₁]
        have hg_arr : I.arrival g = ⟨0, hT⟩ := by
          rw [hpref0 1, Finset.mem_inter, TemporalInstance.mem_roundGoods] at hg
          exact hg.2
        let x : Fin k := e0.symm ((dayBij ⟨0, hT⟩).symm ⟨g, (I.mem_roundGoods _ g).2 hg_arr⟩)
        have hwg : I.val.weight 0 g = v₁ x := by
          have h1 := hpres ⟨0, hT⟩ 0 (e0 x)
          simpa [v₁, x] using h1.symm
        have hx_odd1 : x ∈ odd1 := by
          have hgA : g ∈ A.bundle 1 := (Finset.mem_inter.1 (hpref0 1 ▸ hg)).1
          have hmemA := BundleAllocation.mem_ofAssignment.1 hgA
          have hx_not0 : x ∉ odd0 := by
            intro h0
            have h0eq : (if (I.arrival g).val % 2 = 0 then
                (if e0.symm ((dayBij (I.arrival g)).symm
                  ⟨g, (I.mem_roundGoods (I.arrival g) g).2 rfl⟩) ∈ odd0
                  then (0 : Fin 2) else 1)
              else
                (if e0.symm ((dayBij (I.arrival g)).symm
                  ⟨g, (I.mem_roundGoods (I.arrival g) g).2 rfl⟩) ∈ even0
                  then (0 : Fin 2) else 1)) = 1 := hmemA
            have hx_eq : e0.symm ((dayBij (I.arrival g)).symm
                ⟨g, (I.mem_roundGoods (I.arrival g) g).2 rfl⟩) = x := by
              dsimp only [x]; congr 1
              generalize_proofs hp1 hp2
              revert hp1 hp2
              rw [hg_arr]
              intro _ _; rfl
            rw [hx_eq, hg_arr] at h0eq
            simp [h0] at h0eq
          exact (hnot_odd x).1 hx_not0
        have hadd := I.val.bundleVal_sdiff_singleton_add (i := 0) hg
        have hadd_x := Finset.sum_sdiff_eq_sub (Finset.singleton_subset_iff.2 hx_odd1) (f := v₁)
        rw [Finset.sum_singleton] at hadd_x
        have hrem_eq : I.val.bundleVal 0 ((I.prefixAlloc A ⟨0, hT⟩).bundle 1 \ {g}) =
            ∑ y ∈ odd1 \ {x}, v₁ y := by
          linarith
        rw [hrem_eq, hval0]
        exact hcore.1.1 (ht0_iff.2 rfl) x hx_odd1
      · have hnot : ¬ (oddDays = 1 ∧ evenDays = 0) := fun h => ht0 (ht0_iff.1 h)
        have h0 := hcum_sum t 0 0
        have h1 := hcum_sum t 1 0
        simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at h0 h1
        have hle := hcore.1.2 hnot
        calc (1 / 2 : ℝ) * I.val.bundleVal 0 ((I.prefixAlloc A t).bundle 1 \ {g})
            ≤ (1 / 2 : ℝ) * I.val.bundleVal 0 ((I.prefixAlloc A t).bundle 1) := by linarith
          _ ≤ I.val.bundleVal 0 ((I.prefixAlloc A t).bundle 0) := by rw [h0, h1]; exact hle
    · have h0 := hcum_sum t 0 1
      have h1 := hcum_sum t 1 1
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at h0 h1
      calc (1 / 2 : ℝ) * I.val.bundleVal 1 ((I.prefixAlloc A t).bundle 0 \ {g})
          ≤ (1 / 2 : ℝ) * I.val.bundleVal 1 ((I.prefixAlloc A t).bundle 0) := by linarith
        _ ≤ I.val.bundleVal 1 ((I.prefixAlloc A t).bundle 1) := by rw [h0, h1]; exact hcore.2
    · exact absurd rfl hij

/-- **Theorem 3 (`\label{thm:atefxidenticaldays}`, `main.tex:582-585`)**: for every 2-agent
identical-days temporal fair division instance, a complete `1/2`-TEFX allocation exists and is
computed in polynomial time by Algorithm 4 (`identicalDaysHalfTEFXAlloc`). -/
theorem thm_atefxidenticaldays {m T : ℕ} (I : TemporalInstance 2 m T ℝ)
    (hID : I.IsIdenticalDays) :
    ∃ A : BundleAllocation 2 m, A.IsComplete ∧ I.IsAlphaTEFX (1 / 2 : ℝ) A := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · refine ⟨BundleAllocation.empty, fun g => Fin.elim0 (I.arrival g), ?_⟩
    rw [TemporalInstance.isAlphaTEFX_iff]
    intro t; exact Fin.elim0 t
  · have hID' := (TemporalInstance.isIdenticalDays_iff I).1 hID
    choose dayBij hpres using fun t : Fin T => hID' ⟨0, hT⟩ t
    exact ⟨identicalDaysHalfTEFXAlloc I hT dayBij,
      isComplete_identicalDaysHalfTEFXAlloc I hT dayBij,
      isHalfTEFX_identicalDaysHalfTEFXAlloc I hT dayBij hpres⟩

end Theorem3

end Papers.arxiv_2607_17224
