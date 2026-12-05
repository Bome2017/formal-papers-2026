module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klim Efremenko, Gillat Kol, Raghuvansh R.
   Saxena, and Zhijun Zhang, "White-Box Adversarial Streaming Lower Bounds Beyond Two-Party
   Communication", lipics-icalp-2026-87, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.87.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2026_87.Model
public import Papers.lipics_icalp_2026_87.HypergeometricTail
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Set-Union Promise Problem, Hybrid Adversaries, and Coupling Tools

This module formalizes Definition 8 (`SU_{k,n,t,w}`), the hybrid adversary classes `A_i` from
Section 4.2 of `lipics-icalp-2026-87`, deterministic-tail reduction, fiber-preserving permutations,
and the coupled tail adversary construction used to prove Lemma 11 in `SetUnionBound.lean`.

## Main definitions

* `Papers.lipics_icalp_2026_87.setUnionRel`: Definition 8 (`SU_{k,n,t,w}`).
* `Papers.lipics_icalp_2026_87.HybridAdv`: Section 4.2 adversary class `A_i`.
* `Papers.lipics_icalp_2026_87.qSup`: maximal YES probability over `A_i`.
-/

public section

namespace Papers.lipics_icalp_2026_87

open Finset
open scoped ENNReal

/-- YES promise of `SU_{k,n,t,w}`: all `k` parties hold the same `t`-subset. -/
@[expose] def SetUnionYes {k n t : ℕ} (x : Fin k → ↥(kSubsets n t)) : Prop :=
  ∀ p q : Fin k, x p = x q

/-- NO promise of `SU_{k,n,t,w}`: the union of all `k` subsets has size at least
`t + (k - 1) * t * w`. -/
@[expose] def SetUnionNo (k n t : ℕ) (w : ℝ) (x : Fin k → ↥(kSubsets n t)) : Prop :=
  (t : ℝ) + ((k : ℝ) - 1) * (t : ℝ) * w ≤
    ((Finset.univ.biUnion fun p : Fin k => (x p).1).card : ℝ)

/-- Characterization of `SetUnionNo`. -/
theorem SetUnionNo_iff (k n t : ℕ) (w : ℝ) (x : Fin k → ↥(kSubsets n t)) :
    SetUnionNo k n t w x ↔
      (t : ℝ) + ((k : ℝ) - 1) * (t : ℝ) * w ≤
        ((Finset.univ.biUnion fun p : Fin k => (x p).1).card : ℝ) :=
  Iff.rfl

/-- **Definition 8** (`SU_{k,n,t,w}`): distinguish all-equal `t`-subsets (`true`) from union size
at least `t + (k - 1) * t * w` (`false`). -/
@[expose] def setUnionRel (k n t : ℕ) (w : ℝ) (x : Fin k → ↥(kSubsets n t)) (y : Bool) : Prop :=
  (SetUnionYes x → y = true) ∧ (SetUnionNo k n t w x → y = false)

theorem setUnionYes_union_card {k n t : ℕ} (hk : 1 ≤ k) {x : Fin k → ↥(kSubsets n t)}
    (hx : SetUnionYes x) :
    (Finset.univ.biUnion fun p : Fin k => (x p).1).card = t := by
  have heq : Finset.univ.biUnion (fun p : Fin k => (x p).1) = (x ⟨0, hk⟩).1 := by
    ext a
    simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨p, hp⟩ => by rwa [hx p ⟨0, hk⟩] at hp, fun h => ⟨⟨0, hk⟩, h⟩⟩
  rw [heq]
  exact (mem_powersetCard.mp (x ⟨0, hk⟩).2).2

theorem setUnionYes_not_no {k n t : ℕ} {w : ℝ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hw : 0 < w)
    {x : Fin k → ↥(kSubsets n t)} (hx : SetUnionYes x) : ¬ SetUnionNo k n t w x := by
  intro hno
  unfold SetUnionNo at hno
  rw [setUnionYes_union_card (by omega) hx] at hno
  have hk_r : (1 : ℝ) < k := by exact_mod_cast hk
  have ht_r : (0 : ℝ) < t := by exact_mod_cast ht
  have hpos : 0 < ((k : ℝ) - 1) * (t : ℝ) * w :=
    mul_pos (mul_pos (sub_pos.mpr hk_r) ht_r) hw
  linarith

/-- Uniform distribution on `↥(kSubsets n t)` when `t ≤ n`. -/
@[expose] noncomputable def unifKSubsets (n t : ℕ) (ht : t ≤ n) : PMF ↥(kSubsets n t) :=
  ⟨fun _ => (n.choose t : ℝ≥0∞)⁻¹, by
    have hpos : (n.choose t : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos ht).ne'
    have htop : (n.choose t : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hsum : ∑ _x : ↥(kSubsets n t), (n.choose t : ℝ≥0∞)⁻¹ = 1 := by
      simp [card_kSubsets, ENNReal.mul_inv_cancel hpos htop]
    exact hsum ▸ hasSum_fintype _⟩

theorem unifKSubsets_apply (n t : ℕ) (ht : t ≤ n) (x : ↥(kSubsets n t)) :
    unifKSubsets n t ht x = (n.choose t : ℝ≥0∞)⁻¹ :=
  rfl

/-- Replace a protocol's initial message while preserving all transition/randomness fields. -/
@[expose] def protoWithInit {m : ℕ} {X : Fin (m + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol m X Y) (m₀ : π.Msg) : WhiteBoxProtocol m X Y where
  Msg := π.Msg
  init := m₀
  Rand := π.Rand
  rand := π.rand
  step := π.step
  final := π.final

/-- Message type of `protoWithInit π m₀`. -/
@[simp] theorem protoWithInit_Msg {m : ℕ} {X : Fin (m + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol m X Y) (m₀ : π.Msg) : (protoWithInit π m₀).Msg = π.Msg :=
  rfl

/-- Initial message of `protoWithInit π m₀`. -/
@[simp] theorem protoWithInit_init {m : ℕ} {X : Fin (m + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol m X Y) (m₀ : π.Msg) : (protoWithInit π m₀).init = m₀ :=
  rfl

/-- Randomness type family of `protoWithInit π m₀`. -/
@[simp] theorem protoWithInit_Rand {m : ℕ} {X : Fin (m + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol m X Y) (m₀ : π.Msg) : (protoWithInit π m₀).Rand = π.Rand :=
  rfl

/-- Randomness distribution of `protoWithInit π m₀`. -/
@[simp] theorem protoWithInit_rand {m : ℕ} {X : Fin (m + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol m X Y) (m₀ : π.Msg) (i : Fin (m + 1)) :
    (protoWithInit π m₀).rand i = π.rand i :=
  rfl

/-- Step function of `protoWithInit π m₀`. -/
@[simp] theorem protoWithInit_step {m : ℕ} {X : Fin (m + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol m X Y) (m₀ : π.Msg) (i : Fin m) (msg : π.Msg)
    (x : X i.castSucc) (r : π.Rand i.castSucc) :
    (protoWithInit π m₀).step i msg x r = π.step i msg x r :=
  rfl

/-- Final output function of `protoWithInit π m₀`. -/
@[simp] theorem protoWithInit_final {m : ℕ} {X : Fin (m + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol m X Y) (m₀ : π.Msg) (msg : π.Msg)
    (x : X (Fin.last m)) (r : π.Rand (Fin.last m)) :
    (protoWithInit π m₀).final msg x r = π.final msg x r :=
  rfl

/-- Generate the joint input distribution of a white-box adversary under randomness distributions
`rand`, independent of protocol messages. -/
@[expose] noncomputable def advInputs :
    {m : ℕ} → {X : Fin (m + 1) → Type*} → {R : Fin (m + 1) → Type*} →
    (∀ j, PMF (R j)) → WhiteBoxAdversary m X R → PMF (∀ j, X j)
  | 0, _, _, _, .base pick =>
      pick.map fun x₀ => Fin.cons x₀ (fun i : Fin 0 => i.elim0)
  | _ + 1, _, _, rand, .step pick next =>
      pick.bind fun x₀ =>
        (rand 0).bind fun r₀ =>
          (advInputs (fun j => rand j.succ) (next x₀ r₀)).map (Fin.cons x₀)

/-- Base case of `advInputs`. -/
theorem advInputs_base {X : Fin 1 → Type*} {R : Fin 1 → Type*}
    (rand : ∀ j, PMF (R j)) (pick : PMF (X 0)) :
    advInputs rand (WhiteBoxAdversary.base pick) =
      pick.map fun x₀ => Fin.cons x₀ (fun i : Fin 0 => i.elim0) :=
  rfl

/-- Step case of `advInputs`. -/
theorem advInputs_step {m : ℕ} {X : Fin (m + 2) → Type*} {R : Fin (m + 2) → Type*}
    (rand : ∀ j, PMF (R j)) (pick : PMF (X 0))
    (next : X 0 → R 0 → WhiteBoxAdversary m (fun j => X j.succ) (fun j => R j.succ)) :
    advInputs rand (WhiteBoxAdversary.step pick next) =
      pick.bind fun x₀ =>
        (rand 0).bind fun r₀ =>
          (advInputs (fun j => rand j.succ) (next x₀ r₀)).map (Fin.cons x₀) :=
  rfl

theorem run_map_fst_eq_advInputs :
    {m : ℕ} → {X : Fin (m + 1) → Type*} → {Y : Type*} →
    (π : WhiteBoxProtocol m X Y) → (adv : WhiteBoxAdversary m X π.Rand) →
    (π.run adv).map Prod.fst = advInputs π.rand adv
  | 0, _, _, π, .base pick => by
    simp only [WhiteBoxProtocol.run_base, advInputs, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def]
    refine congrArg (pick.bind ·) (funext fun x₀ => ?_)
    exact PMF.bind_const _ _
  | _ + 1, _, _, π, .step pick next => by
    simp only [WhiteBoxProtocol.run_step, advInputs, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def]
    refine congrArg (pick.bind ·) (funext fun x₀ => ?_)
    refine congrArg ((π.rand 0).bind ·) (funext fun r₀ => ?_)
    have ih := run_map_fst_eq_advInputs (π.tail (π.step 0 π.init x₀ r₀)) (next x₀ r₀)
    change ((π.tail (π.step 0 π.init x₀ r₀)).run (next x₀ r₀)).map Prod.fst =
      advInputs (fun j => π.rand j.succ) (next x₀ r₀) at ih
    simpa [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      using congrArg (·.bind fun a => PMF.pure (Fin.cons x₀ a)) ih

/-- Construct `m` pairwise disjoint `t`-element subsets of `Fin n`, all disjoint from `U`. -/
noncomputable def disjointSets {n : ℕ} (U : Finset (Fin n)) (m t : ℕ) (h : U.card + m * t ≤ n) :
    Fin m → ↥(kSubsets n t) :=
  match m with
  | 0 => Fin.elim0
  | m' + 1 =>
      have hrem : t ≤ (Finset.univ \ U).card := by
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
        have h1 : t ≤ (m' + 1) * t := Nat.le_mul_of_pos_left t (Nat.succ_pos m')
        omega
      let S₀_spec := Finset.exists_subset_card_eq hrem
      let S₀ : Finset (Fin n) := Classical.choose S₀_spec
      have hS₀ : S₀ ⊆ Finset.univ \ U ∧ S₀.card = t := Classical.choose_spec S₀_spec
      have hS₀_mem : S₀ ∈ kSubsets n t := mem_powersetCard.mpr ⟨subset_univ S₀, hS₀.2⟩
      have hdisj : Disjoint S₀ U := Finset.disjoint_left.mpr fun a ha hU =>
        (mem_sdiff.mp (hS₀.1 ha)).2 hU
      have hnext : (U ∪ S₀).card + m' * t ≤ n := by
        rw [card_union_of_disjoint hdisj.symm, hS₀.2]
        nlinarith
      Fin.cons ⟨S₀, hS₀_mem⟩ (disjointSets (U ∪ S₀) m' t hnext)

theorem disjointSets_card {n : ℕ} (U : Finset (Fin n)) (m t : ℕ) (h : U.card + m * t ≤ n) :
    (U ∪ Finset.univ.biUnion fun j : Fin m => (disjointSets U m t h j).1).card =
      U.card + m * t := by
  induction m generalizing U with
  | zero =>
    simp [disjointSets]
  | succ m' ih =>
    have hrem : t ≤ (Finset.univ \ U).card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
      have h1 : t ≤ (m' + 1) * t := Nat.le_mul_of_pos_left t (Nat.succ_pos m')
      omega
    let S₀_spec := Finset.exists_subset_card_eq hrem
    let S₀ : Finset (Fin n) := Classical.choose S₀_spec
    have hS₀ : S₀ ⊆ Finset.univ \ U ∧ S₀.card = t := Classical.choose_spec S₀_spec
    have hdisj : Disjoint S₀ U := Finset.disjoint_left.mpr fun a ha hU =>
      (mem_sdiff.mp (hS₀.1 ha)).2 hU
    have hnext : (U ∪ S₀).card + m' * t ≤ n := by
      rw [card_union_of_disjoint hdisj.symm, hS₀.2]
      nlinarith
    have hbi : (Finset.univ.biUnion fun j : Fin (m' + 1) =>
        (disjointSets U (m' + 1) t h j).1) =
        S₀ ∪ Finset.univ.biUnion fun j : Fin m' => (disjointSets (U ∪ S₀) m' t hnext j).1 := by
      ext a
      simp only [mem_biUnion, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨j, hj⟩
        cases j using Fin.cases with
        | zero => exact Or.inl (by simpa [disjointSets] using hj)
        | succ j' => exact Or.inr ⟨j', by simpa [disjointSets] using hj⟩
      · rintro (ha | ⟨j', hj'⟩)
        · exact ⟨0, by simpa [disjointSets] using ha⟩
        · exact ⟨j'.succ, by simpa [disjointSets] using hj'⟩
    rw [hbi, ← union_assoc, ih (U ∪ S₀) hnext, card_union_of_disjoint hdisj.symm, hS₀.2]
    ring

/-- Type-`i` input property in Section 4.2 (`1 ≤ i ≤ k' + 1`). -/
@[expose] def IsTypeI (k' n t : ℕ) (w : ℝ) (i : ℕ)
    (x : Fin (k' + 1) → ↥(kSubsets n t)) : Prop :=
  (∀ p₁ p₂ : Fin (k' + 1), p₁.val ≤ k' + 1 - i → p₂.val ≤ k' + 1 - i → x p₁ = x p₂) ∧
    (t : ℝ) + ((i : ℝ) - 1) * (t : ℝ) * w ≤
      ((Finset.univ.biUnion fun p : Fin (k' + 1) => (x p).1).card : ℝ)

/-- Adversary class `A_i`: generates Type-`i` inputs with `x 0` uniformly distributed over
`kSubsets n t`. -/
@[expose] def HybridAdv {k' n t : ℕ} {R : Fin (k' + 1) → Type*}
    (rand : ∀ j, PMF (R j)) (ht : t ≤ n) (w : ℝ) (i : ℕ)
    (adv : WhiteBoxAdversary k' (fun _ => ↥(kSubsets n t)) R) : Prop :=
  (∀ x ∈ (advInputs rand adv).support, IsTypeI k' n t w i x) ∧
    (advInputs rand adv).map (fun x => x 0) = unifKSubsets n t ht

/-- Probability that protocol `π` outputs `true` (YES) against adversary `adv`. -/
@[expose] noncomputable def yesProb {k' n t : ℕ}
    (π : WhiteBoxProtocol k' (fun _ => ↥(kSubsets n t)) Bool)
    (adv : WhiteBoxAdversary k' (fun _ => ↥(kSubsets n t)) π.Rand) : ℝ :=
  π.successProb (fun _ y => y = true) adv

/-- Characterization of `yesProb`. -/
theorem yesProb_eq {k' n t : ℕ}
    (π : WhiteBoxProtocol k' (fun _ => ↥(kSubsets n t)) Bool)
    (adv : WhiteBoxAdversary k' (fun _ => ↥(kSubsets n t)) π.Rand) :
    yesProb π adv = π.successProb (fun _ y => y = true) adv :=
  rfl

/-- Maximum probability of outputting YES against adversaries in `A_i`. -/
@[expose] noncomputable def qSup {k' n t : ℕ} (ht : t ≤ n) (w : ℝ) (i : ℕ)
    (π : WhiteBoxProtocol k' (fun _ => ↥(kSubsets n t)) Bool) : ℝ :=
  sSup { yesProb π adv | (adv : WhiteBoxAdversary k' (fun _ => ↥(kSubsets n t)) π.Rand)
    (_ : HybridAdv π.rand ht w i adv) }

/-- Constant/fixed-tuple adversary executing deterministic input sequence `f`. -/
@[expose] noncomputable def pureTuple {n t : ℕ} : (m : ℕ) → {R' : Fin (m + 1) → Type*} →
    (Fin (m + 1) → ↥(kSubsets n t)) → WhiteBoxAdversary m (fun _ => ↥(kSubsets n t)) R'
  | 0, _, f => WhiteBoxAdversary.base (PMF.pure (f 0))
  | m + 1, _, f => WhiteBoxAdversary.step (PMF.pure (f 0)) fun _ _ =>
      pureTuple m (fun q => f q.succ)

theorem advInputs_pureTuple {n t : ℕ} :
    ∀ (m : ℕ) {R' : Fin (m + 1) → Type*} (rand' : ∀ q, PMF (R' q))
      (f : Fin (m + 1) → ↥(kSubsets n t)),
      advInputs rand' (pureTuple m f) = PMF.pure f
  | 0, _, _, f => by
    simp only [pureTuple, advInputs, PMF.map, PMF.pure_bind, Function.comp_def]
    congr 1; funext q; rw [Fin.eq_zero q]; rfl
  | m + 1, _, rand', f => by
    simp only [pureTuple, advInputs, PMF.pure_bind]
    simp_rw [advInputs_pureTuple m (fun q => rand' q.succ)]
    simp only [PMF.map, PMF.pure_bind, Function.comp_def, PMF.bind_const]
    congr 1; exact Fin.cons_self_tail f

/-- Uniform YES adversary `∈ A_1`: samples `x₀ ~ unifKSubsets` and repeats `x₀` at every party. -/
@[expose] noncomputable def uniformYesAdv {k' n t : ℕ} (ht : t ≤ n)
    {R : Fin (k' + 1) → Type*} : WhiteBoxAdversary k' (fun _ => ↥(kSubsets n t)) R :=
  match k' with
  | 0 => WhiteBoxAdversary.base (unifKSubsets n t ht)
  | m + 1 => WhiteBoxAdversary.step (unifKSubsets n t ht) fun x₀ _ =>
      pureTuple m (fun _ => x₀)

theorem hybridAdv_uniformYesAdv {k' n t : ℕ} (ht : t ≤ n) (w : ℝ)
    {R : Fin (k' + 1) → Type*} (rand : ∀ j, PMF (R j)) :
    HybridAdv rand ht w 1 (uniformYesAdv ht) := by
  classical
  cases k' with
  | zero =>
    refine ⟨fun x _ => ⟨fun p₁ p₂ _ _ => by rw [Fin.eq_zero p₁, Fin.eq_zero p₂], ?_⟩, ?_⟩
    · simp only [Nat.cast_one, sub_self, zero_mul, add_zero]
      have h0 := (mem_powersetCard.mp (x 0).2).2
      have hsub : (x 0).1 ⊆ Finset.univ.biUnion fun p : Fin 1 => (x p).1 :=
        subset_biUnion_of_mem (fun p : Fin 1 => (x p).1) (mem_univ (0 : Fin 1))
      exact_mod_cast h0 ▸ card_le_card hsub
    · simp only [uniformYesAdv, advInputs, PMF.map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def]
      exact PMF.bind_pure (unifKSubsets n t ht)
  | succ m =>
    have hadv : advInputs rand (uniformYesAdv ht) =
        (unifKSubsets n t ht).map fun x₀ => (fun _ => x₀) := by
      simp only [uniformYesAdv, advInputs, PMF.map]
      refine congrArg ((unifKSubsets n t ht).bind ·) (funext fun x₀ => ?_)
      simp_rw [advInputs_pureTuple m (fun j => rand j.succ)]
      simp only [PMF.pure_bind, Function.comp_def, PMF.bind_const]
      congr 1
      funext j
      cases j using Fin.cases <;> rfl
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hadv, PMF.support_map] at hx
      rcases hx with ⟨x₀, _, rfl⟩
      refine ⟨fun p₁ p₂ _ _ => rfl, ?_⟩
      simp only [Nat.cast_one, sub_self, zero_mul, add_zero]
      have h0 := (mem_powersetCard.mp x₀.2).2
      have hsub : x₀.1 ⊆ Finset.univ.biUnion fun _ : Fin (m + 2) => x₀.1 :=
        subset_biUnion_of_mem (fun _ : Fin (m + 2) => x₀.1) (mem_univ (0 : Fin (m + 2)))
      exact_mod_cast h0 ▸ card_le_card hsub
    · rw [hadv, PMF.map_comp]
      exact PMF.map_id (unifKSubsets n t ht)

theorem hybridAdv_ne_empty_of_le {k' n t : ℕ} (ht : t ≤ n) (hn : (k' + 1) * t ≤ n)
    (w : ℝ) (hw : w ≤ 1) {R : Fin (k' + 1) → Type*} (rand : ∀ j, PMF (R j))
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k' + 1) :
    ∃ adv : WhiteBoxAdversary k' (fun _ => ↥(kSubsets n t)) R, HybridAdv rand ht w i adv := by
  classical
  cases k' with
  | zero =>
    have hi_eq : i = 1 := by omega
    subst hi_eq
    exact ⟨uniformYesAdv ht, hybridAdv_uniformYesAdv ht w rand⟩
  | succ k'' =>
    let j := (k'' + 1) + 1 - i
    let rem := i - 1
    have hrem_le : 1 + rem ≤ k'' + 2 := by omega
    let makeTuple (x₀ : ↥(kSubsets n t)) : Fin (k'' + 2) → ↥(kSubsets n t) := fun p =>
      if hp : p.val ≤ j then x₀
      else
        have hp_rem : p.val - (j + 1) < rem := by omega
        have hbound : x₀.1.card + rem * t ≤ n := by
          rw [(mem_powersetCard.mp x₀.2).2]
          have : (1 + rem) * t ≤ (k'' + 2) * t := Nat.mul_le_mul_right t hrem_le
          linarith
        disjointSets x₀.1 rem t hbound ⟨p.val - (j + 1), hp_rem⟩
    let adv : WhiteBoxAdversary (k'' + 1) (fun _ => ↥(kSubsets n t)) R :=
      WhiteBoxAdversary.step (unifKSubsets n t ht) fun x₀ _ =>
        pureTuple k'' (fun q => makeTuple x₀ q.succ)
    have hadv : advInputs rand adv = (unifKSubsets n t ht).map makeTuple := by
      simp only [adv, advInputs, PMF.map]
      refine congrArg ((unifKSubsets n t ht).bind ·) (funext fun x₀ => ?_)
      simp_rw [advInputs_pureTuple k'' (fun q => rand q.succ)]
      simp only [PMF.pure_bind, Function.comp_def, PMF.bind_const]
      congr 1
      have h0 : makeTuple x₀ 0 = x₀ := by simp [makeTuple]
      rw [← h0]
      exact Fin.cons_self_tail (makeTuple x₀)
    refine ⟨adv, fun x hx => ?_, ?_⟩
    · rw [hadv, PMF.support_map] at hx
      rcases hx with ⟨x₀, _, rfl⟩
      refine ⟨fun p₁ p₂ hp₁ hp₂ => ?_, ?_⟩
      · have hp₁' : p₁.val ≤ j := hp₁
        have hp₂' : p₂.val ≤ j := hp₂
        simp [makeTuple, hp₁', hp₂']
      · have hbound : x₀.1.card + rem * t ≤ n := by
          rw [(mem_powersetCard.mp x₀.2).2]
          have : (1 + rem) * t ≤ (k'' + 2) * t := Nat.mul_le_mul_right t hrem_le
          linarith
        have hbi : (Finset.univ.biUnion fun p : Fin (k'' + 2) => (makeTuple x₀ p).1) =
            x₀.1 ∪ Finset.univ.biUnion fun q : Fin rem => (disjointSets x₀.1 rem t hbound q).1 := by
          ext a
          simp only [mem_biUnion, mem_univ, true_and, mem_union]
          constructor
          · rintro ⟨p, hp⟩
            by_cases hpj : p.val ≤ j
            · exact Or.inl (by simpa [makeTuple, hpj] using hp)
            · right
              have hlt : p.val - (j + 1) < rem := by omega
              refine ⟨⟨p.val - (j + 1), hlt⟩, ?_⟩
              simpa [makeTuple, hpj] using hp
          · rintro (ha | ⟨q, hq⟩)
            · exact ⟨0, by simpa [makeTuple] using ha⟩
            · have hp_lt : j + 1 + q.val < k'' + 2 := by omega
              refine ⟨⟨j + 1 + q.val, hp_lt⟩, ?_⟩
              have hnot : ¬ j + 1 + q.val ≤ j := by omega
              simpa [makeTuple, hnot] using hq
        rw [hbi, disjointSets_card x₀.1 rem t hbound, (mem_powersetCard.mp x₀.2).2]
        have hrem_r : ((i : ℝ) - 1) = (rem : ℝ) := by
          rw [Nat.cast_sub hi1, Nat.cast_one]
        have hle : ((t : ℝ) + ((i : ℝ) - 1) * (t : ℝ) * w) ≤ ((t + rem * t : ℕ) : ℝ) := by
          push_cast
          rw [hrem_r]
          have hwt : 0 ≤ (rem : ℝ) * (t : ℝ) := by positivity
          nlinarith
        exact hle
    · rw [hadv, PMF.map_comp]
      have hcomp : (fun x => makeTuple x 0) = id := funext fun x => by simp [makeTuple]
      simpa only [Function.comp_def, hcomp] using PMF.map_id (unifKSubsets n t ht)

private lemma exists_bind_le_toReal {α β : Type*} (μ : PMF α) (f : α → PMF β) (E : Set β) :
    ∃ a ∈ μ.support, ((μ.bind f).toOuterMeasure E).toReal ≤ ((f a).toOuterMeasure E).toReal := by
  by_contra h
  push Not at h
  have hne : (μ.bind f).toOuterMeasure E ≠ ⊤ :=
    Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  have hlt : ∀ a ∈ μ.support, (f a).toOuterMeasure E < (μ.bind f).toOuterMeasure E := by
    intro a ha
    have hlt_real := h a ha
    rwa [← ENNReal.toReal_lt_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hne]
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have hstrict : μ a₀ * (f a₀).toOuterMeasure E < μ a₀ * (μ.bind f).toOuterMeasure E :=
    ENNReal.mul_lt_mul_right ha₀ (PMF.apply_ne_top μ a₀) (hlt a₀ ha₀)
  have hle : ∀ a, μ a * (f a).toOuterMeasure E ≤ μ a * (μ.bind f).toOuterMeasure E := by
    intro a
    by_cases ha : a ∈ μ.support
    · exact mul_le_mul_right (hlt a ha).le _
    · rw [PMF.apply_eq_zero_iff _ _ |>.mpr ha, zero_mul, zero_mul]
  have hne_sum : (∑' a, μ a * (f a).toOuterMeasure E) ≠ ⊤ := by
    have hle1 : (∑' a, μ a * (f a).toOuterMeasure E) ≤ ∑' a, μ a * (μ.bind f).toOuterMeasure E :=
      tsum_le_tsum hle
    have hne2 : (∑' a, μ a * (μ.bind f).toOuterMeasure E) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
      exact hne
    exact ne_of_lt (lt_of_le_of_lt hle1 hne2.lt_top)
  have hsum : (∑' a, μ a * (f a).toOuterMeasure E) < ∑' a, μ a * (μ.bind f).toOuterMeasure E :=
    ENNReal.tsum_lt_tsum hne_sum hle hstrict
  rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul, ← PMF.toOuterMeasure_bind_apply] at hsum
  exact lt_irrefl _ hsum

private lemma toReal_bind_ge_of_forall {α β : Type*} (μ : PMF α) (f g : α → PMF β) (E : Set β)
    (h : ∀ a, ((g a).toOuterMeasure E).toReal ≤ ((f a).toOuterMeasure E).toReal) :
    ((μ.bind g).toOuterMeasure E).toReal ≤ ((μ.bind f).toOuterMeasure E).toReal := by
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun a => mul_le_mul_right ?_ _
  rw [← ENNReal.toReal_le_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  exact h a

private lemma toOuterMeasure_bind_cons_eq {m : ℕ} {X : Fin (m + 2) → Type*} {Y : Type*}
    (μ : PMF ((∀ i : Fin (m + 1), X i.succ) × Y)) (x₀ : X 0)
    (rel : (∀ i : Fin (m + 2), X i) → Y → Prop) :
    (μ.bind (fun p => PMF.pure (Fin.cons x₀ p.1, p.2))).toOuterMeasure {p | rel p.1 p.2} =
      μ.toOuterMeasure {p | rel (Fin.cons x₀ p.1) p.2} := by
  classical
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun ⟨x', y⟩ => ?_
  by_cases h : rel (Fin.cons x₀ x') y <;> simp [PMF.toOuterMeasure_pure_apply, h]

private lemma toOuterMeasure_bind_cons_true {m : ℕ} {α : Type*}
    (μ : PMF ((Fin (m + 1) → α) × Bool)) (x₀ : α) :
    (μ.bind (fun p => PMF.pure (Fin.cons (α := fun _ => α) x₀ p.1, p.2))).toOuterMeasure
      {p | p.2 = true} =
      μ.toOuterMeasure {p | p.2 = true} :=
  toOuterMeasure_bind_cons_eq (X := fun _ => α) μ x₀ (fun _ y => y = true)

theorem exists_det_support_ge_successProb :
    {m : ℕ} → {X : Fin (m + 1) → Type*} → {Y : Type*} →
    (π : WhiteBoxProtocol m X Y) → (rel : (∀ i, X i) → Y → Prop) →
    (adv : WhiteBoxAdversary m X π.Rand) →
    ∃ d : DetWhiteBoxAdversary m X π.Rand,
      (∀ x ∈ (advInputs π.rand d.toRand).support, x ∈ (advInputs π.rand adv).support) ∧
      π.successProb rel adv ≤ π.successProb rel d.toRand
  | 0, _, _, π, rel, .base pick => by
    obtain ⟨x₀, hx₀_supp, hx₀⟩ := exists_bind_le_toReal pick
      (fun x₀ => (π.rand 0).bind fun r₀ =>
        PMF.pure (Fin.cons x₀ (fun i : Fin 0 => i.elim0), π.final π.init x₀ r₀))
      {p | rel p.1 p.2}
    refine ⟨DetWhiteBoxAdversary.base x₀, fun x hx => ?_, ?_⟩
    · simp only [advInputs, DetWhiteBoxAdversary.toRand_base] at hx ⊢
      rw [PMF.support_map] at hx ⊢
      rcases hx with ⟨a, ha, rfl⟩
      rw [PMF.support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact ⟨x₀, hx₀_supp, rfl⟩
    · simpa [WhiteBoxProtocol.successProb_eq, WhiteBoxProtocol.run_base,
        DetWhiteBoxAdversary.toRand_base] using hx₀
  | m + 1, _, _, π, rel, .step pick next => by
    let stepFn := fun x₀ => (π.rand 0).bind fun r₀ =>
      ((π.tail (π.step 0 π.init x₀ r₀)).run (next x₀ r₀)).bind fun p =>
        PMF.pure (Fin.cons x₀ p.1, p.2)
    obtain ⟨x₀, hx₀_supp, hx₀⟩ := exists_bind_le_toReal pick stepFn {p | rel p.1 p.2}
    have ih := fun r₀ => exists_det_support_ge_successProb (π.tail (π.step 0 π.init x₀ r₀))
      (fun x' y => rel (Fin.cons x₀ x') y) (next x₀ r₀)
    choose d_next hd_supp hd_next using ih
    refine ⟨DetWhiteBoxAdversary.step x₀ d_next, fun x hx => ?_, ?_⟩
    · have hadv_det : advInputs π.rand (DetWhiteBoxAdversary.step x₀ d_next).toRand =
          (π.rand 0).bind fun r₀ =>
            (advInputs (fun j => π.rand j.succ) (d_next r₀).toRand).map (Fin.cons x₀) :=
        PMF.pure_bind x₀ _
      rw [hadv_det] at hx
      simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image,
        exists_prop] at hx
      rcases hx with ⟨r₀, hr₀, x', hx', rfl⟩
      simp only [advInputs, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image,
        exists_prop]
      exact ⟨x₀, hx₀_supp, r₀, hr₀, x', hd_supp r₀ x' hx', rfl⟩
    · have hr : π.run (DetWhiteBoxAdversary.step x₀ d_next).toRand =
          (π.rand 0).bind fun r₀ =>
            ((π.tail (π.step 0 π.init x₀ r₀)).run (d_next r₀).toRand).bind fun p =>
              PMF.pure (Fin.cons x₀ p.1, p.2) :=
        PMF.pure_bind x₀ _
      have hstep : ((stepFn x₀).toOuterMeasure {p | rel p.1 p.2}).toReal ≤
          ((π.run (DetWhiteBoxAdversary.step x₀ d_next).toRand).toOuterMeasure
            {p | rel p.1 p.2}).toReal := by
        rw [hr]
        refine toReal_bind_ge_of_forall (π.rand 0) _ _ _ fun r₀ => ?_
        refine (congrArg ENNReal.toReal (toOuterMeasure_bind_cons_eq _ x₀ rel)).trans_le ?_
        refine le_trans (hd_next r₀) ?_
        exact (congrArg ENNReal.toReal (toOuterMeasure_bind_cons_eq _ x₀ rel)).symm.le
      exact show ((pick.bind stepFn).toOuterMeasure {p | rel p.1 p.2}).toReal ≤ _ from
        hx₀.trans hstep

/-- A tail-deterministic adversary: step `0` keeps `pick₀`, while steps `1..m+1` are
deterministic given previous choices and protocol coins. -/
@[expose] noncomputable def tailDetAdv {m : ℕ} {X : Fin (m + 2) → Type*}
    {R : Fin (m + 2) → Type*} (pick₀ : PMF (X 0))
    (detNext : X 0 → R 0 → DetWhiteBoxAdversary m (fun j => X j.succ) (fun j => R j.succ)) :
    WhiteBoxAdversary (m + 1) X R :=
  WhiteBoxAdversary.step pick₀ fun x₀ r₀ => (detNext x₀ r₀).toRand

/-- Characterization of `tailDetAdv`. -/
theorem tailDetAdv_eq {m : ℕ} {X : Fin (m + 2) → Type*} {R : Fin (m + 2) → Type*}
    (pick₀ : PMF (X 0))
    (detNext : X 0 → R 0 → DetWhiteBoxAdversary m (fun j => X j.succ) (fun j => R j.succ)) :
    tailDetAdv pick₀ detNext =
      WhiteBoxAdversary.step pick₀ (fun x₀ r₀ => (detNext x₀ r₀).toRand) :=
  rfl

theorem exists_tailDet_ge_yesProb {k'' n t : ℕ} (ht : t ≤ n) (w : ℝ) (i : ℕ)
    (π : WhiteBoxProtocol (k'' + 1) (fun _ => ↥(kSubsets n t)) Bool)
    (adv : WhiteBoxAdversary (k'' + 1) (fun _ => ↥(kSubsets n t)) π.Rand)
    (hadv : HybridAdv π.rand ht w i adv) :
    ∃ (detNext : ↥(kSubsets n t) → π.Rand 0 →
        DetWhiteBoxAdversary k'' (fun _ => ↥(kSubsets n t)) (fun j => π.Rand j.succ)),
      HybridAdv π.rand ht w i
        (tailDetAdv (X := fun _ => ↥(kSubsets n t))
          (advInputs π.rand adv |>.map (fun x => x 0)) detNext) ∧
        yesProb π adv ≤
          yesProb π (tailDetAdv (X := fun _ => ↥(kSubsets n t))
            (advInputs π.rand adv |>.map (fun x => x 0)) detNext) := by
  classical
  cases adv with
  | step pick next =>
    have hsub (x₀ : ↥(kSubsets n t)) (r₀ : π.Rand 0) := exists_det_support_ge_successProb
      (π.tail (π.step 0 π.init x₀ r₀)) (fun _ y => y = true) (next x₀ r₀)
    choose detNext hsupp hge using hsub
    have hstep_pick :
        ∀ nxt : ↥(kSubsets n t) → π.Rand 0 →
          WhiteBoxAdversary k'' (fun _ => ↥(kSubsets n t)) (fun j => π.Rand j.succ),
        (advInputs π.rand (WhiteBoxAdversary.step pick nxt :
          WhiteBoxAdversary (k'' + 1) (fun _ => ↥(kSubsets n t)) π.Rand)).map (fun x => x 0) =
          pick := fun nxt => by
      simp only [advInputs, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Fin.cons_zero]
      simp_rw [PMF.bind_const]
      exact PMF.bind_pure pick
    have hpick_eq := hstep_pick next
    refine ⟨detNext, ⟨fun x hx => ?_, ?_⟩, ?_⟩
    · rw [hpick_eq] at hx
      apply hadv.1 x
      simp only [tailDetAdv, advInputs, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
        Set.mem_image, exists_prop] at hx ⊢
      rcases hx with ⟨x₀, hx₀, r₀, hr₀, x', hx', rfl⟩
      exact ⟨x₀, hx₀, r₀, hr₀, x', hsupp x₀ r₀ x' hx', rfl⟩
    · rw [hpick_eq]
      exact (hstep_pick (fun x₀ r₀ => (detNext x₀ r₀).toRand)).trans (hpick_eq.symm.trans hadv.2)
    · rw [hpick_eq]
      simp only [tailDetAdv, yesProb, WhiteBoxProtocol.successProb_eq, WhiteBoxProtocol.run_step]
      refine toReal_bind_ge_of_forall pick _ _ _ fun x₀ => ?_
      refine toReal_bind_ge_of_forall (π.rand 0) _ _ _ fun r₀ => ?_
      have hL := congrArg ENNReal.toReal
        (toOuterMeasure_bind_cons_true ((π.tail (π.step 0 π.init x₀ r₀)).run (next x₀ r₀)) x₀)
      have hR := congrArg ENNReal.toReal
        (toOuterMeasure_bind_cons_true
          ((π.tail (π.step 0 π.init x₀ r₀)).run (detNext x₀ r₀).toRand) x₀)
      exact hL.trans_le ((hge x₀ r₀).trans hR.symm.le)

/-- Fiber-preserving permutations of a finite set `α` relative to `M : α → β`. -/
abbrev FiberPerm {α β : Type*} (M : α → β) : Type _ :=
  { σ : Equiv.Perm α // ∀ a, M (σ a) = M a }

theorem fiberPerm_nonempty {α β : Type*} (M : α → β) : Nonempty (FiberPerm M) :=
  ⟨⟨Equiv.refl α, fun _ => rfl⟩⟩

theorem sum_fiberPerm_apply {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (M : α → β) (a : α) (f : α → ℝ) :
    ((∑ σ : FiberPerm M, f (σ.1 a)) : ℝ) / (Fintype.card (FiberPerm M) : ℝ) =
      (∑ b ∈ Finset.univ.filter (fun b => M b = M a), f b) /
        ((Finset.univ.filter (fun b => M b = M a)).card : ℝ) := by
  classical
  let Z := Finset.univ.filter (fun b => M b = M a)
  have haZ : a ∈ Z := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hmem : ∀ σ : FiberPerm M, σ.1 a ∈ Z := fun σ => mem_filter.mpr ⟨mem_univ _, σ.2 a⟩
  have hfib_eq : ∀ b ∈ Z,
      (Finset.univ.filter fun σ : FiberPerm M => σ.1 a = b).card =
        (Finset.univ.filter fun σ : FiberPerm M => σ.1 a = a).card := by
    intro b hb
    have hMab : M b = M a := (mem_filter.mp hb).2
    let sw : FiberPerm M :=
      ⟨Equiv.swap a b, fun x => by
        by_cases hxa : x = a
        · subst hxa; simpa [Equiv.swap_apply_left] using hMab
        · by_cases hxb : x = b
          · subst hxb; simp [Equiv.swap_apply_right, hMab]
          · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]⟩
    refine Finset.card_bij (fun σ _ => ⟨sw.1 * σ.1, fun x => by simp [sw.2, σ.2]⟩)
      (fun σ hσ => ?_) (fun σ₁ _ σ₂ _ h => ?_) (fun σ hσ => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      change sw.1 (σ.1 a) = a
      rw [hσ, Equiv.swap_apply_right]
    · refine Subtype.ext (Equiv.ext fun x => ?_)
      have := congrArg (fun (τ : FiberPerm M) => sw.1 (τ.1 x)) h
      simpa [sw] using this
    · simp only [mem_filter, mem_univ, true_and] at hσ
      refine ⟨⟨sw.1 * σ.1, fun x => by simp [sw.2, σ.2]⟩,
        mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · change sw.1 (σ.1 a) = b
        rw [hσ, Equiv.swap_apply_left]
      · refine Subtype.ext (Equiv.ext fun x => ?_)
        simp [sw]
  have hcard_tot : (Fintype.card (FiberPerm M) : ℝ) =
      (Z.card : ℝ) * ((Finset.univ.filter fun σ : FiberPerm M => σ.1 a = a).card : ℝ) := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun σ : FiberPerm M => σ.1 a)
      (s := Finset.univ) (t := Z) (fun σ _ => hmem σ)
    rw [Finset.card_univ] at hpart
    rw [hpart, sum_congr rfl hfib_eq, sum_const, nsmul_eq_mul]
    push_cast
    ring
  have hsum_tot : (∑ σ : FiberPerm M, f (σ.1 a)) =
      ((Finset.univ.filter fun σ : FiberPerm M => σ.1 a = a).card : ℝ) * (∑ b ∈ Z, f b) := by
    have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Z)
      (g := fun σ : FiberPerm M => σ.1 a) (fun σ _ => hmem σ)
      (fun σ : FiberPerm M => f (σ.1 a))
    rw [← hpart]
    have hinner : ∀ b ∈ Z,
        (∑ σ ∈ Finset.univ.filter (fun σ : FiberPerm M => σ.1 a = b), f (σ.1 a)) =
          ((Finset.univ.filter fun σ : FiberPerm M => σ.1 a = a).card : ℝ) * f b := by
      intro b hb
      rw [sum_congr rfl (fun σ hσ => by rw [(mem_filter.mp hσ).2]), sum_const, nsmul_eq_mul,
        hfib_eq b hb]
    rw [sum_congr rfl hinner, ← Finset.mul_sum]
  have hne_stab : (Finset.univ.filter fun σ : FiberPerm M => σ.1 a = a).Nonempty :=
    ⟨⟨Equiv.refl α, fun _ => rfl⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hstab_pos : (0 : ℝ) < (Finset.univ.filter fun σ : FiberPerm M => σ.1 a = a).card := by
    exact_mod_cast Finset.card_pos.mpr hne_stab
  have hZ_pos : (0 : ℝ) < Z.card := by exact_mod_cast Finset.card_pos.mpr ⟨a, haZ⟩
  rw [hsum_tot, hcard_tot]
  dsimp only [Z] at hZ_pos ⊢
  field_simp

theorem yesProb_bind_eq {α β : Type*} (μ : PMF α) (g : α → PMF (β × Bool)) :
    ((μ.bind g).toOuterMeasure {p | p.2 = true}).toReal =
      ∑' a, (μ a).toReal * ((g a).toOuterMeasure {p | p.2 = true}).toReal := by
  rw [PMF.toOuterMeasure_bind_apply]
  have hne : ∀ a, μ a * (g a).toOuterMeasure {p | p.2 = true} ≠ ⊤ := fun a =>
    ENNReal.mul_ne_top (PMF.apply_ne_top μ a) (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
  rw [ENNReal.tsum_toReal_eq hne]
  refine tsum_congr fun a => ?_
  rw [ENNReal.toReal_mul]

/-- Modify `DetWhiteBoxAdversary` tail from `rem` steps by switching to disjoint `t`-subsets
whenever the union plus remaining capacity falls below `T`. -/
@[expose] noncomputable def coupledTailDet {n t : ℕ} (T : ℝ) :
    (rem : ℕ) → {R : Fin (rem + 1) → Type*} →
    (U : Finset (Fin n)) → (U.card + (rem + 1) * t ≤ n) →
    (T ≤ (U.card : ℝ) + ((rem + 1 : ℕ) : ℝ) * (t : ℝ)) →
    DetWhiteBoxAdversary rem (fun _ => ↥(kSubsets n t)) R →
    WhiteBoxAdversary rem (fun _ => ↥(kSubsets n t)) R
  | 0, _, U, hU, _, .base x =>
      if ((U ∪ x.1).card : ℝ) ≥ T then
        WhiteBoxAdversary.base (PMF.pure x)
      else
        have h1 : U.card + 1 * t ≤ n := by simpa using hU
        WhiteBoxAdversary.base (PMF.pure (disjointSets U 1 t h1 0))
  | rem + 1, _, U, hU, _, .step x next =>
      if hcard : T ≤ ((U ∪ x.1).card : ℝ) + ((rem + 1 : ℕ) : ℝ) * (t : ℝ) then
        have hU' : (U ∪ x.1).card + (rem + 1) * t ≤ n := by
          have hxt : x.1.card = t := (mem_powersetCard.mp x.2).2
          have hle : (U ∪ x.1).card ≤ U.card + t := (card_union_le U x.1).trans (by rw [hxt])
          nlinarith
        WhiteBoxAdversary.step (PMF.pure x) fun _ r =>
          coupledTailDet T rem (U ∪ x.1) hU' hcard (next r)
      else
        pureTuple (rem + 1) (disjointSets U (rem + 2) t (by simpa using hU))

theorem coupledTailDet_union_ge {n t : ℕ} (T : ℝ) :
    ∀ (rem : ℕ) {R : Fin (rem + 1) → Type*} (rand : ∀ q, PMF (R q))
      (U : Finset (Fin n)) (hU : U.card + (rem + 1) * t ≤ n)
      (hU_lower : T ≤ (U.card : ℝ) + ((rem + 1 : ℕ) : ℝ) * (t : ℝ))
      (d : DetWhiteBoxAdversary rem (fun _ => ↥(kSubsets n t)) R)
      (x : Fin (rem + 1) → ↥(kSubsets n t)),
      x ∈ (advInputs rand (coupledTailDet T rem U hU hU_lower d)).support →
      T ≤ ((U ∪ Finset.univ.biUnion fun p => (x p).1).card : ℝ) := by
  intro rem
  induction rem with
  | zero =>
    intro R rand U hU hU_lower d x hx
    cases d with
    | base x₀ =>
      simp only [coupledTailDet] at hx
      split_ifs at hx with hcond
      · simp only [advInputs] at hx
        rw [PMF.support_map] at hx
        rcases hx with ⟨a, ha, rfl⟩
        rw [PMF.support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        have hbi : (Finset.univ.biUnion fun p : Fin 1 =>
            ((Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀
              (fun i : Fin 0 => i.elim0) p)).1) = x₀.1 := by
          ext b; simp
        rwa [hbi]
      · simp only [advInputs] at hx
        rw [PMF.support_map] at hx
        rcases hx with ⟨a, ha, rfl⟩
        rw [PMF.support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        have h1 : U.card + 1 * t ≤ n := by simpa using hU
        have hbi : (Finset.univ.biUnion fun p : Fin 1 =>
            ((Fin.cons (α := fun _ => ↥(kSubsets n t)) (disjointSets U 1 t h1 0)
              (fun i : Fin 0 => i.elim0) p)).1) =
            Finset.univ.biUnion fun p : Fin 1 => (disjointSets U 1 t h1 p).1 := by
          ext b; simp
        rw [hbi, disjointSets_card U 1 t h1]
        push_cast
        simpa using hU_lower
  | succ rem ih =>
    intro R rand U hU hU_lower d x hx
    cases d with
    | step x₀ next =>
      simp only [coupledTailDet] at hx
      split_ifs at hx with hcond
      · simp only [advInputs, PMF.pure_bind, PMF.support_bind, PMF.support_map,
          Set.mem_iUnion, Set.mem_image] at hx
        rcases hx with ⟨r₀, _, x', hx', rfl⟩
        have hU' : (U ∪ x₀.1).card + (rem + 1) * t ≤ n := by
          have hxt : x₀.1.card = t := (mem_powersetCard.mp x₀.2).2
          have hle : (U ∪ x₀.1).card ≤ U.card + t := (card_union_le U x₀.1).trans (by rw [hxt])
          nlinarith
        have ih_res := ih (fun q => rand q.succ) (U ∪ x₀.1) hU' hcond (next r₀) x' hx'
        have hbi : U ∪ Finset.univ.biUnion (fun p : Fin (rem + 2) =>
            (Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ x' p).1) =
            (U ∪ x₀.1) ∪ Finset.univ.biUnion (fun p : Fin (rem + 1) => (x' p).1) := by
          ext a
          simp only [mem_union, mem_biUnion, mem_univ, true_and]
          constructor
          · rintro (ha | ⟨p, hp⟩)
            · exact Or.inl (Or.inl ha)
            · cases p using Fin.cases with
              | zero => exact Or.inl (Or.inr (by simpa using hp))
              | succ q => exact Or.inr ⟨q, by simpa using hp⟩
          · rintro ((ha | ha) | ⟨q, hq⟩)
            · exact Or.inl ha
            · exact Or.inr ⟨0, by simpa using ha⟩
            · exact Or.inr ⟨q.succ, by simpa using hq⟩
        rwa [hbi]
      · rw [advInputs_pureTuple (rem + 1) rand] at hx
        simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        rw [hx, disjointSets_card U (rem + 2) t (by simpa using hU)]
        push_cast at hU_lower ⊢
        linarith

theorem yesProb_sub_coupledTailDet_le {n t : ℕ} (T : ℝ) :
    ∀ (rem : ℕ) (π : WhiteBoxProtocol rem (fun _ => ↥(kSubsets n t)) Bool)
      (U : Finset (Fin n)) (hU : U.card + (rem + 1) * t ≤ n)
      (hU_lower : T ≤ (U.card : ℝ) + ((rem + 1 : ℕ) : ℝ) * (t : ℝ))
      (d : DetWhiteBoxAdversary rem (fun _ => ↥(kSubsets n t)) π.Rand),
      yesProb π d.toRand - yesProb π (coupledTailDet T rem U hU hU_lower d) ≤
        ((π.run d.toRand).toOuterMeasure
          {p | ((U ∪ Finset.univ.biUnion fun q => (p.1 q).1).card : ℝ) < T}).toReal := by
  intro rem
  induction rem with
  | zero =>
    intro π U hU hU_lower d
    cases d with
    | base x₀ =>
      simp only [coupledTailDet]
      split_ifs with hcond
      · simp only [DetWhiteBoxAdversary.toRand_base, sub_self]
        exact ENNReal.toReal_nonneg
      · push Not at hcond
        have h1 : U.card + 1 * t ≤ n := by simpa using hU
        have hprob1 : yesProb π (DetWhiteBoxAdversary.base x₀).toRand ≤ 1 :=
          WhiteBoxProtocol.successProb_le_one _ _ _
        have hprob2 : 0 ≤ yesProb π (WhiteBoxAdversary.base (PMF.pure (disjointSets U 1 t h1 0))) :=
          WhiteBoxProtocol.successProb_nonneg _ _ _
        have hmeasure1 : ((π.run (DetWhiteBoxAdversary.base x₀).toRand).toOuterMeasure
            {p | ((U ∪ Finset.univ.biUnion fun q => (p.1 q).1).card : ℝ) < T}).toReal = 1 := by
          have hsupp : (π.run (DetWhiteBoxAdversary.base x₀).toRand).support ⊆
              {p | ((U ∪ Finset.univ.biUnion fun q => (p.1 q).1).card : ℝ) < T} := by
            intro p hp
            simp only [DetWhiteBoxAdversary.toRand_base, WhiteBoxProtocol.run_base, PMF.pure_bind,
              PMF.support_bind, PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hp
            rcases hp with ⟨r₀, _, rfl⟩
            have hbi : (Finset.univ.biUnion fun q : Fin 1 =>
                ((Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀
                  (fun i : Fin 0 => i.elim0) q)).1) = x₀.1 := by ext a; simp
            simpa [Set.mem_ofPred_eq, hbi] using hcond
          have htot : (π.run (DetWhiteBoxAdversary.base x₀).toRand).toOuterMeasure
              {p | ((U ∪ Finset.univ.biUnion fun q => (p.1 q).1).card : ℝ) < T} = 1 := by
            rw [PMF.toOuterMeasure_apply_eq_one_iff]
            exact hsupp
          rw [htot, ENNReal.toReal_one]
        linarith
  | succ rem ih =>
    intro π U hU hU_lower d
    cases d with
    | step x₀ next =>
      simp only [coupledTailDet]
      split_ifs with hcond
      · have hU' : (U ∪ x₀.1).card + (rem + 1) * t ≤ n := by
          have hxt : x₀.1.card = t := (mem_powersetCard.mp x₀.2).2
          have hle : (U ∪ x₀.1).card ≤ U.card + t := (card_union_le U x₀.1).trans (by rw [hxt])
          nlinarith
        simp only [yesProb, WhiteBoxProtocol.successProb_eq, DetWhiteBoxAdversary.toRand_step,
          WhiteBoxProtocol.run_step, PMF.pure_bind]
        rw [yesProb_bind_eq, yesProb_bind_eq]
        have hbad_eq : ((π.rand 0).bind (fun r₀ =>
            ((π.tail (π.step 0 π.init x₀ r₀)).run (next r₀).toRand).bind
              fun p => PMF.pure (Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ p.1, p.2)
            )).toOuterMeasure
              {p | ((U ∪ Finset.univ.biUnion fun q => (p.1 q).1).card : ℝ) < T} =
            ∑' r₀, π.rand 0 r₀ *
              ((π.tail (π.step 0 π.init x₀ r₀)).run (next r₀).toRand).toOuterMeasure
                {p | (((U ∪ x₀.1) ∪ Finset.univ.biUnion fun q => (p.1 q).1).card : ℝ) < T} := by
          rw [PMF.toOuterMeasure_bind_apply]
          refine tsum_congr fun r₀ => congrArg (π.rand 0 r₀ * ·) ?_
          rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
          refine tsum_congr fun ⟨x', y⟩ => ?_
          have hbi : U ∪ Finset.univ.biUnion (fun q : Fin (rem + 2) =>
              (Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ x' q).1) =
              (U ∪ x₀.1) ∪ Finset.univ.biUnion (fun q : Fin (rem + 1) => (x' q).1) := by
            ext a
            simp only [mem_union, mem_biUnion, mem_univ, true_and]
            constructor
            · rintro (ha | ⟨p, hp⟩)
              · exact Or.inl (Or.inl ha)
              · cases p using Fin.cases with
                | zero => exact Or.inl (Or.inr (by simpa using hp))
                | succ q => exact Or.inr ⟨q, by simpa using hp⟩
            · rintro ((ha | ha) | ⟨q, hq⟩)
              · exact Or.inl ha
              · exact Or.inr ⟨0, by simpa using ha⟩
              · exact Or.inr ⟨q.succ, by simpa using hq⟩
          rw [PMF.toOuterMeasure_pure_apply, Set.indicator_apply]
          simp only [Set.mem_ofPred_eq, hbi]
          split_ifs <;> simp
        rw [hbad_eq]
        have hne_bad : ∀ r₀, π.rand 0 r₀ *
            ((π.tail (π.step 0 π.init x₀ r₀)).run (next r₀).toRand).toOuterMeasure
              {p | (((U ∪ x₀.1) ∪ Finset.univ.biUnion fun q => (p.1 q).1).card : ℝ) < T} ≠ ⊤ :=
          fun r₀ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        rw [ENNReal.tsum_toReal_eq hne_bad]
        have hbad_toReal :
            (∑' r₀, (π.rand 0 r₀ *
              ((π.tail (π.step 0 π.init x₀ r₀)).run (next r₀).toRand).toOuterMeasure
                {p | (((U ∪ x₀.1) ∪ Finset.univ.biUnion fun q => (p.1 q).1).card : ℝ) < T}
                  ).toReal) =
            ∑' r₀, (π.rand 0 r₀).toReal *
              (((π.tail (π.step 0 π.init x₀ r₀)).run (next r₀).toRand).toOuterMeasure
                {p | (((U ∪ x₀.1) ∪ Finset.univ.biUnion fun q => (p.1 q).1).card : ℝ) < T}
                  ).toReal :=
          tsum_congr fun r₀ => ENNReal.toReal_mul
        rw [hbad_toReal]
        have hterm (r₀ : π.Rand 0) :
            (π.rand 0 r₀).toReal *
              ((((π.tail (π.step 0 π.init x₀ r₀)).run (next r₀).toRand).bind
                fun p => PMF.pure (Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ p.1, p.2)
                ).toOuterMeasure {p | p.2 = true}).toReal -
            (π.rand 0 r₀).toReal *
              ((((π.tail (π.step 0 π.init x₀ r₀)).run
                  (coupledTailDet T rem (U ∪ x₀.1) hU' hcond (next r₀))).bind
                fun p => PMF.pure (Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ p.1, p.2)
                ).toOuterMeasure {p | p.2 = true}).toReal ≤
            (π.rand 0 r₀).toReal *
              (((π.tail (π.step 0 π.init x₀ r₀)).run (next r₀).toRand).toOuterMeasure
                {p | (((U ∪ x₀.1) ∪ Finset.univ.biUnion fun q => (p.1 q).1).card : ℝ) < T}
                  ).toReal := by
          have h1 := congrArg ENNReal.toReal
            (toOuterMeasure_bind_cons_true ((π.tail (π.step 0 π.init x₀ r₀)).run (next r₀).toRand)
              x₀)
          have h2 := congrArg ENNReal.toReal
            (toOuterMeasure_bind_cons_true
              ((π.tail (π.step 0 π.init x₀ r₀)).run
                (coupledTailDet T rem (U ∪ x₀.1) hU' hcond (next r₀))) x₀)
          have hih := ih (π.tail (π.step 0 π.init x₀ r₀)) (U ∪ x₀.1) hU' hcond (next r₀)
          have hsub_le := (congrArg₂ (· - ·) h1 h2).trans_le hih
          rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left hsub_le ENNReal.toReal_nonneg
        have hmk (g : π.Rand 0 → ℝ) (hg : ∀ r₀, 0 ≤ g r₀ ∧ g r₀ ≤ 1) :
            Summable fun r₀ => (π.rand 0 r₀).toReal * g r₀ := by
          refine Summable.of_nonneg_of_le
            (fun r₀ => mul_nonneg ENNReal.toReal_nonneg (hg r₀).1)
            (fun r₀ => ?_) (Cslib.Probability.PMF.summable_toReal (π.rand 0))
          calc (π.rand 0 r₀).toReal * g r₀ ≤ (π.rand 0 r₀).toReal * 1 :=
                mul_le_mul_of_nonneg_left (hg r₀).2 ENNReal.toReal_nonneg
            _ = (π.rand 0 r₀).toReal := mul_one _
        have hs1 := hmk (fun r₀ =>
          ((((π.tail (π.step 0 π.init x₀ r₀)).run (next r₀).toRand).bind
            fun p => PMF.pure (Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ p.1, p.2)
            ).toOuterMeasure {p | p.2 = true}).toReal)
          fun _ => ⟨ENNReal.toReal_nonneg,
            Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _⟩
        have hs2 := hmk (fun r₀ =>
          ((((π.tail (π.step 0 π.init x₀ r₀)).run
              (coupledTailDet T rem (U ∪ x₀.1) hU' hcond (next r₀))).bind
            fun p => PMF.pure (Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ p.1, p.2)
            ).toOuterMeasure {p | p.2 = true}).toReal)
          fun _ => ⟨ENNReal.toReal_nonneg,
            Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _⟩
        have hs3 := hmk (fun r₀ =>
          (((π.tail (π.step 0 π.init x₀ r₀)).run (next r₀).toRand).toOuterMeasure
            {p | (((U ∪ x₀.1) ∪ Finset.univ.biUnion fun q => (p.1 q).1).card : ℝ) < T}).toReal)
          fun _ => ⟨ENNReal.toReal_nonneg,
            Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _⟩
        exact (le_of_eq (hs1.tsum_sub hs2).symm).trans ((hs1.sub hs2).tsum_le_tsum hterm hs3)
      · push Not at hcond
        have hprob1 : yesProb π (DetWhiteBoxAdversary.step x₀ next).toRand ≤ 1 :=
          WhiteBoxProtocol.successProb_le_one _ _ _
        have hprob2 : 0 ≤ yesProb π
            (pureTuple (rem + 1) (disjointSets U (rem + 2) t (by simpa using hU))) :=
          WhiteBoxProtocol.successProb_nonneg _ _ _
        have htot : (π.run (DetWhiteBoxAdversary.step x₀ next).toRand).toOuterMeasure
            {p | ((U ∪ Finset.univ.biUnion fun q => (p.1 q).1).card : ℝ) < T} = 1 := by
          rw [PMF.toOuterMeasure_apply_eq_one_iff]
          intro p hp
          simp only [DetWhiteBoxAdversary.toRand_step, WhiteBoxProtocol.run_step, PMF.pure_bind,
            PMF.support_bind, PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hp
          rcases hp with ⟨r₀, _, ⟨x', y⟩, _, rfl⟩
          have hcard_le : (U ∪ Finset.univ.biUnion fun q : Fin (rem + 2) =>
              (Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ x' q).1).card ≤
              (U ∪ x₀.1).card + (rem + 1) * t := by
            have hbi : U ∪ Finset.univ.biUnion (fun q : Fin (rem + 2) =>
                (Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ x' q).1) =
                (U ∪ x₀.1) ∪ Finset.univ.biUnion (fun q : Fin (rem + 1) => (x' q).1) := by
              ext a
              simp only [mem_union, mem_biUnion, mem_univ, true_and]
              constructor
              · rintro (ha | ⟨p, hp⟩)
                · exact Or.inl (Or.inl ha)
                · cases p using Fin.cases with
                  | zero => exact Or.inl (Or.inr (by simpa using hp))
                  | succ q => exact Or.inr ⟨q, by simpa using hp⟩
              · rintro ((ha | ha) | ⟨q, hq⟩)
                · exact Or.inl ha
                · exact Or.inr ⟨0, by simpa using ha⟩
                · exact Or.inr ⟨q.succ, by simpa using hq⟩
            rw [hbi]
            refine (card_union_le _ _).trans ?_
            refine Nat.add_le_add_left ?_ _
            refine (card_biUnion_le).trans ?_
            have hsum_t : (∑ q : Fin (rem + 1), (x' q).1.card) = (rem + 1) * t := by
              have hq : ∀ q : Fin (rem + 1), (x' q).1.card = t := fun q =>
                (mem_powersetCard.mp (x' q).2).2
              rw [sum_congr rfl fun q _ => hq q, sum_const, card_univ, Fintype.card_fin,
                smul_eq_mul]
            exact hsum_t.le
          have hcard_r : ((U ∪ Finset.univ.biUnion fun q : Fin (rem + 2) =>
              (Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ x' q).1).card : ℝ) ≤
              ((U ∪ x₀.1).card : ℝ) + ((rem + 1 : ℕ) : ℝ) * (t : ℝ) := by
            exact_mod_cast hcard_le
          exact hcard_r.trans_lt hcond
        simp only [htot, ENNReal.toReal_one]
        linarith

/-- First-party input chosen by a step-stage deterministic white-box adversary. -/
@[expose] def detStepHead {m : ℕ} {X : Fin (m + 2) → Type*} {R : Fin (m + 2) → Type*} :
    DetWhiteBoxAdversary (m + 1) X R → X 0
  | .step x₀ _ => x₀

/-- Step case of `detStepHead`. -/
@[simp] theorem detStepHead_step {m : ℕ} {X : Fin (m + 2) → Type*} {R : Fin (m + 2) → Type*}
    (x₀ : X 0) (next : R 0 → DetWhiteBoxAdversary m (fun j => X j.succ) (fun j => R j.succ)) :
    detStepHead (DetWhiteBoxAdversary.step x₀ next) = x₀ :=
  rfl

/-- Continuation of a step-stage deterministic white-box adversary after observing party `0`'s
randomness. -/
@[expose] def detStepTail {m : ℕ} {X : Fin (m + 2) → Type*} {R : Fin (m + 2) → Type*} :
    DetWhiteBoxAdversary (m + 1) X R → R 0 →
      DetWhiteBoxAdversary m (fun j => X j.succ) (fun j => R j.succ)
  | .step _ next => next

/-- Step case of `detStepTail`. -/
@[simp] theorem detStepTail_step {m : ℕ} {X : Fin (m + 2) → Type*} {R : Fin (m + 2) → Type*}
    (x₀ : X 0) (next : R 0 → DetWhiteBoxAdversary m (fun j => X j.succ) (fun j => R j.succ)) :
    detStepTail (DetWhiteBoxAdversary.step x₀ next) = next :=
  rfl

theorem detStepHead_eq_of_support {m : ℕ} {X : Fin (m + 2) → Type*}
    {R : Fin (m + 2) → Type*} (rand : ∀ j, PMF (R j))
    (d : DetWhiteBoxAdversary (m + 1) X R) (x₀ : X 0)
    (h : ∀ x ∈ (advInputs rand d.toRand).support, x 0 = x₀) :
    detStepHead d = x₀ := by
  cases d with
  | step y₀ next =>
    obtain ⟨r₀, hr₀⟩ := (rand 0).support_nonempty
    obtain ⟨x', hx'⟩ := (advInputs (fun j => rand j.succ) (next r₀).toRand).support_nonempty
    have hmem : Fin.cons y₀ x' ∈
        (advInputs rand (DetWhiteBoxAdversary.step y₀ next).toRand).support := by
      simp only [DetWhiteBoxAdversary.toRand_step, advInputs, PMF.pure_bind, PMF.support_bind,
        PMF.support_map, Set.mem_iUnion, Set.mem_image]
      exact ⟨r₀, hr₀, x', hx', rfl⟩
    exact h (Fin.cons y₀ x') hmem

theorem yesProb_withInit_eq_tail {m : ℕ} {X : Fin (m + 2) → Type*}
    (π : WhiteBoxProtocol (m + 1) X Bool) (m₀ : π.Msg)
    (pick : PMF (X 0)) (nxt : X 0 → π.Rand 0 → WhiteBoxAdversary m (fun i => X i.succ)
      (fun i => π.Rand i.succ)) :
    ((protoWithInit π m₀).run (WhiteBoxAdversary.step pick nxt) |>.toOuterMeasure
        {p | p.2 = true}).toReal =
      ∑' x₀, (pick x₀).toReal * ∑' r₀, (π.rand 0 r₀).toReal *
        (((π.tail (π.step 0 m₀ x₀ r₀)).run (nxt x₀ r₀)).toOuterMeasure
          {p | p.2 = true}).toReal := by
  have hrun :
      (protoWithInit π m₀).run (WhiteBoxAdversary.step pick nxt) =
        pick.bind fun x₀ => (π.rand 0).bind fun r₀ =>
          ((π.tail (π.step 0 m₀ x₀ r₀)).run (nxt x₀ r₀)).bind
            fun (x', y) => PMF.pure (Fin.cons x₀ x', y) :=
    rfl
  rw [hrun]
  rw [yesProb_bind_eq]
  refine tsum_congr fun x₀ => congrArg ((pick x₀).toReal * ·) ?_
  rw [yesProb_bind_eq]
  refine tsum_congr fun r₀ => congrArg ((π.rand 0 r₀).toReal * ·) ?_
  exact congrArg ENNReal.toReal
    (toOuterMeasure_bind_cons_eq ((π.tail (π.step 0 m₀ x₀ r₀)).run (nxt x₀ r₀)) x₀
      (fun _ y => y = true))

end Papers.lipics_icalp_2026_87
