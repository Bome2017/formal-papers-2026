module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Razeghi, "Tail-Calibrated
   Soft-Output GRAND for Finite-Memory Noise-Effect Posteriors", arXiv:2608.04068 (v1),
   https://arxiv.org/abs/2608.04068v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Chain
public import Papers.arxiv_2608_04068.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tail-Calibrated Soft-Output GRAND: Noise-Pattern Enumeration and Forward Recursion

Exact forward-recursion partition identities, higher-order binary shift-register trellises,
burst-atom excess-energy decompositions, unique separated maximal-run representations, memoryless
versus stationary binary Markov burst benchmarks, and approximate energy-ordering ratio bounds.

## Main declarations

* `Papers.arxiv_2608_04068.sub_eq_sub_of_gibbsPosterior_eq`,
  `Papers.arxiv_2608_04068.excessEnergy_eq_of_gibbsPosterior_eq`,
  `Papers.arxiv_2608_04068.burstAtomExcess_eq_of_gibbsPosterior_eq`,
  `Papers.arxiv_2608_04068.isBurstFavoring_iff_of_gibbsPosterior_eq`: invariance of excess
  energies and burst-favoring models under posterior-preserving reparameterizations.
* `Papers.arxiv_2608_04068.prefixFirstOrderEnergy`,
  `Papers.arxiv_2608_04068.forwardMass_eq_sum_prefix`,
  `Papers.arxiv_2608_04068.energyPartition_firstOrderEnergy_eq_forwardMass_add`,
  `Papers.arxiv_2608_04068.higherOrderEnergy`, `Papers.arxiv_2608_04068.trellisForwardMass`,
  `Papers.arxiv_2608_04068.sum_trellisForwardMass_last_eq_energyPartition`: first-order and
  memory-`m` binary shift-register forward recursions for the partition function.
* `Papers.arxiv_2608_04068.deltaIn`, `Papers.arxiv_2608_04068.deltaStay`,
  `Papers.arxiv_2608_04068.deltaOut`,
  `Papers.arxiv_2608_04068.burstAtomExcess_firstOrderEnergy`,
  `Papers.arxiv_2608_04068.AreSeparatedRuns`, `Papers.arxiv_2608_04068.maximalRuns`,
  `Papers.arxiv_2608_04068.existsUnique_separatedRuns_eq_sum_intervalVec`,
  `Papers.arxiv_2608_04068.excessEnergy_firstOrderEnergy_sum_separatedRuns`: interval-atom
  expansion, unique separated maximal-run decomposition, and multi-burst excess-energy additivity.
* `Papers.arxiv_2608_04068.not_isBurstFavoring_memoryless`,
  `Papers.arxiv_2608_04068.stationaryMarkovPMF`,
  `Papers.arxiv_2608_04068.isBurstFavoring_markov_of_add_lt_one`: memoryless non-burst-favoring
  benchmark and burst-favoring stationary two-state Markov noise in positive correlation.
* `Papers.arxiv_2608_04068.approxControlSet`, `Papers.arxiv_2608_04068.approxControlMass`,
  `Papers.arxiv_2608_04068.log_gibbsPosterior_ratio_div`,
  `Papers.arxiv_2608_04068.abs_div_log_gibbsPosterior_ratio_le`,
  `Papers.arxiv_2608_04068.gibbsPosterior_ratio_bounds`,
  `Papers.arxiv_2608_04068.approx_energy_lt_of_gap`,
  `Papers.arxiv_2608_04068.exists_approx_order_reversal_two`: approximate energy-ordering ratio
  distortion bounds, gap-based order preservation, and order-reversal counterexample.

## Source correspondence

From `main.tex` (`arXiv:2608.04068v1`):

* Section 2.1 (`main.tex:246-248`): reparameterization invariance of `excessEnergy`,
  `burstAtomExcess`, and `IsBurstFavoring`.
* Section 3 & Section 3.3 (`\label{eq:forward_recursion}`,
  `main.tex:289-306`, `468-478`): `prefixFirstOrderEnergy`, `forwardMass_eq_sum_prefix`,
  `energyPartition_firstOrderEnergy_eq_forwardMass_add`, `higherOrderEnergy`, `trellisForwardMass`.
* Section 3.2.1 & Section 5.4.4 (`\label{eq:burst_atom_expansion}`, `main.tex:368-411`,
  `1656-1663`): `deltaIn`, `deltaStay`,
  `deltaOut`, `burstAtomExcess_firstOrderEnergy`, `AreSeparatedRuns`, `maximalRuns`,
  `existsUnique_separatedRuns_eq_sum_intervalVec`,
  `excessEnergy_firstOrderEnergy_sum_separatedRuns`, `not_isBurstFavoring_memoryless`,
  `stationaryMarkovPMF`, `isBurstFavoring_markov_of_add_lt_one`.
* Section 3.2.2 (`\label{eq:energy_approx_uniform}`,
  `main.tex:417-459`): `approxControlSet`, `approxControlMass`, `log_gibbsPosterior_ratio_div`,
  `abs_div_log_gibbsPosterior_ratio_le`, `gibbsPosterior_ratio_bounds`,
  `approx_energy_lt_of_gap`, `exists_approx_order_reversal_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_04068

open Finset Real

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma sum_zmod2 (f : ZMod 2 → ℝ) : (∑ b : ZMod 2, f b) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
    ext x; simp [zmod2_eq_zero_or_one x]
  rw [huniv, Finset.sum_pair (by decide)]

/-! ### Reparameterization invariance of excess energy and burst-favoring models -/

section ReparameterizationInvariance

/-- Ratio of Gibbs posterior weights equals `exp(E(v) - E(u))`, cancelling the partition sum. -/
theorem gibbsPosterior_div_gibbsPosterior {n : ℕ} (E : (Fin n → ZMod 2) → ℝ)
    (u v : Fin n → ZMod 2) :
    gibbsPosterior E u / gibbsPosterior E v = Real.exp (E v - E u) := by
  rw [gibbsPosterior_def, gibbsPosterior_def,
    div_div_div_cancel_right₀ (energyPartition_ne_zero E), ← Real.exp_sub]
  congr 1; ring

/-- Two energies inducing the same Gibbs posterior differ by an additive constant. -/
theorem sub_eq_sub_of_gibbsPosterior_eq {n : ℕ} {E₁ E₂ : (Fin n → ZMod 2) → ℝ}
    (h : gibbsPosterior E₁ = gibbsPosterior E₂) (z : Fin n → ZMod 2) :
    E₁ z - E₂ z = E₁ 0 - E₂ 0 := by
  have hz : gibbsPosterior E₁ z / gibbsPosterior E₁ 0 =
      gibbsPosterior E₂ z / gibbsPosterior E₂ 0 := by rw [congrFun h z, congrFun h 0]
  rw [gibbsPosterior_div_gibbsPosterior, gibbsPosterior_div_gibbsPosterior] at hz
  linarith [Real.exp_injective hz]

/-- Two energies induce the same Gibbs posterior iff their difference is constant on `{0, 1}^n`. -/
theorem gibbsPosterior_eq_iff {n : ℕ} {E₁ E₂ : (Fin n → ZMod 2) → ℝ} :
    gibbsPosterior E₁ = gibbsPosterior E₂ ↔ ∀ z, E₁ z - E₂ z = E₁ 0 - E₂ 0 := by
  refine ⟨sub_eq_sub_of_gibbsPosterior_eq, fun h ↦ funext fun z ↦ ?_⟩
  have hexp : ∀ u, Real.exp (-E₁ u) = Real.exp (-(E₁ 0 - E₂ 0)) * Real.exp (-E₂ u) := fun u ↦ by
    have hu : -E₁ u = -(E₁ 0 - E₂ 0) + -E₂ u := by linarith [h u]
    rw [hu, Real.exp_add]
  rw [gibbsPosterior_def, gibbsPosterior_def, energyPartition_def, energyPartition_def]
  simp_rw [hexp]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_ne_zero _)]

/-- Excess energy relative to `0^n` depends only on the induced Gibbs posterior. -/
theorem excessEnergy_eq_of_gibbsPosterior_eq {n : ℕ} {E₁ E₂ : (Fin n → ZMod 2) → ℝ}
    (h : gibbsPosterior E₁ = gibbsPosterior E₂) :
    excessEnergy E₁ = excessEnergy E₂ := by
  funext z; rw [excessEnergy_def, excessEnergy_def]
  linarith [sub_eq_sub_of_gibbsPosterior_eq h z]

/-- Interval-atom excess energy `Γ([ℓ, r])` is invariant under posterior-preserving shifts. -/
theorem burstAtomExcess_eq_of_gibbsPosterior_eq {n : ℕ} {E₁ E₂ : (Fin n → ZMod 2) → ℝ}
    (h : gibbsPosterior E₁ = gibbsPosterior E₂) :
    burstAtomExcess E₁ = burstAtomExcess E₂ := by
  funext ℓ r; rw [burstAtomExcess_def, burstAtomExcess_def, excessEnergy_eq_of_gibbsPosterior_eq h]

/-- `IsBurstFavoring` is invariant under reparameterizations preserving `gibbsPosterior`. -/
theorem isBurstFavoring_iff_of_gibbsPosterior_eq {n : ℕ} {E₁ E₂ : (Fin n → ZMod 2) → ℝ}
    (h : gibbsPosterior E₁ = gibbsPosterior E₂) (ℓ r : ℕ) :
    IsBurstFavoring E₁ ℓ r ↔ IsBurstFavoring E₂ ℓ r := by
  rw [isBurstFavoring_iff, isBurstFavoring_iff, burstAtomExcess_eq_of_gibbsPosterior_eq h]

end ReparameterizationInvariance

/-! ### Forward recursion and higher-order shift-register trellises -/

section ForwardRecursionAndTrellis

/-- First-order posterior energy truncated to the prefix of length `i.1 + 1` (`0 ≤ i < n`). -/
def prefixFirstOrderEnergy {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ)
    (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) (i : Fin n) (u : Fin (i.1 + 1) → ZMod 2) : ℝ :=
  (∑ j : Fin (i.1 + 1), alpha ⟨j.1, by omega⟩ (u j)) +
    ∑ j : Fin i.1, beta ⟨j.1, by omega⟩ (u ⟨j.1, by omega⟩) (u ⟨j.1 + 1, by omega⟩)

/-- Definitional unfolding of `prefixFirstOrderEnergy`. -/
lemma prefixFirstOrderEnergy_def {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ)
    (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) (i : Fin n) (u : Fin (i.1 + 1) → ZMod 2) :
    prefixFirstOrderEnergy alpha beta i u =
      (∑ j : Fin (i.1 + 1), alpha ⟨j.1, by omega⟩ (u j)) +
        ∑ j : Fin i.1, beta ⟨j.1, by omega⟩ (u ⟨j.1, by omega⟩) (u ⟨j.1 + 1, by omega⟩) := by rfl

private lemma prefixFirstOrderEnergy_snoc {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ)
    (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) {k : ℕ} (hk : k + 1 < n)
    (v : Fin (k + 1) → ZMod 2) (b : ZMod 2) :
    prefixFirstOrderEnergy alpha beta ⟨k + 1, hk⟩ (Fin.snoc v b) =
      prefixFirstOrderEnergy alpha beta ⟨k, by omega⟩ v + alpha ⟨k + 1, hk⟩ b +
        beta ⟨k, by omega⟩ (v ⟨k, Nat.lt_succ_self k⟩) b := by
  rw [prefixFirstOrderEnergy_def, prefixFirstOrderEnergy_def]
  have halpha : (∑ j : Fin (k + 2), alpha ⟨j.1, by omega⟩
        ((Fin.snoc v b : Fin (k + 2) → ZMod 2) j)) =
      (∑ j : Fin (k + 1), alpha ⟨j.1, by omega⟩ (v j)) + alpha ⟨k + 1, hk⟩ b := by
    rw [Fin.sum_univ_castSucc, Fin.snoc_last]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.snoc_castSucc]; rfl
  have hbeta : (∑ j : Fin (k + 1), beta ⟨j.1, by omega⟩
        ((Fin.snoc v b : Fin (k + 2) → ZMod 2) ⟨j.1, by omega⟩)
        ((Fin.snoc v b : Fin (k + 2) → ZMod 2) ⟨j.1 + 1, by omega⟩)) =
      (∑ j : Fin k, beta ⟨j.1, by omega⟩ (v ⟨j.1, by omega⟩) (v ⟨j.1 + 1, by omega⟩)) +
        beta ⟨k, by omega⟩ (v ⟨k, Nat.lt_succ_self k⟩) b := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      change beta _ ((Fin.snoc v b : Fin (k + 2) → ZMod 2) (Fin.castSucc ⟨j.1, by omega⟩))
        ((Fin.snoc v b : Fin (k + 2) → ZMod 2) (Fin.castSucc ⟨j.1 + 1, by omega⟩)) = _
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    · change beta _ ((Fin.snoc v b : Fin (k + 2) → ZMod 2)
          (Fin.castSucc ⟨k, Nat.lt_succ_self k⟩))
        ((Fin.snoc v b : Fin (k + 2) → ZMod 2) (Fin.last (k + 1))) = _
      rw [Fin.snoc_castSucc, Fin.snoc_last]; rfl
  dsimp only
  rw [halpha, hbeta]
  ring

/-- The forward-recursion state mass `F_i(b)` equals the total unnormalized Boltzmann weight of
all binary prefixes of length `i.1 + 1` ending in bit `b`. -/
theorem forwardMass_eq_sum_prefix {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ)
    (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) (i : Fin n) (b : ZMod 2) :
    forwardMass alpha beta i b =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (i.1 + 1) → ZMod 2 ↦
          u ⟨i.1, Nat.lt_succ_self _⟩ = b),
        Real.exp (-prefixFirstOrderEnergy alpha beta i u) := by
  obtain ⟨k, hk⟩ := i
  revert b hk
  induction k with
  | zero =>
    intro b hk
    rw [forwardMass_zero]
    have hflt : (Finset.univ.filter (fun u : Fin 1 → ZMod 2 ↦
          u ⟨0, Nat.lt_succ_self 0⟩ = b)) = {fun _ ↦ b} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hu ↦ funext fun j ↦ by fin_cases j; exact hu, fun h ↦ by subst h; rfl⟩
    rw [hflt, Finset.sum_singleton, prefixFirstOrderEnergy_def]; simp
  | succ k ih =>
    intro b hk
    rw [forwardMass_succ]
    have hbij : (∑ u ∈ Finset.univ.filter (fun u : Fin (k + 2) → ZMod 2 ↦
          u ⟨k + 1, Nat.lt_succ_self _⟩ = b),
        Real.exp (-prefixFirstOrderEnergy alpha beta ⟨k + 1, hk⟩ u)) =
        ∑ v : Fin (k + 1) → ZMod 2,
          Real.exp (-prefixFirstOrderEnergy alpha beta ⟨k + 1, hk⟩ (Fin.snoc v b)) := by
      symm
      refine Finset.sum_bij (fun v _ ↦ Fin.snoc v b)
        (fun v _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.snoc_last (α := fun _ ↦ ZMod 2) b v⟩)
        (fun v₁ _ v₂ _ h ↦ by simpa [Fin.init_snoc] using congrArg Fin.init h) ?_ (fun _ _ ↦ rfl)
      intro u hu
      refine ⟨Fin.init u, Finset.mem_univ _, ?_⟩
      rw [← (Finset.mem_filter.mp hu).2]
      exact Fin.snoc_init_self u
    rw [hbij]; simp_rw [prefixFirstOrderEnergy_snoc]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : Fin (k + 1) → ZMod 2 ↦
      v ⟨k, Nat.lt_succ_self k⟩) (fun _ _ ↦ Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ih a (by omega), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [(Finset.mem_filter.mp hv).2, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Every forward-recursion state mass `F_i(b)` is strictly positive. -/
theorem forwardMass_pos {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ)
    (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) (i : Fin n) (b : ZMod 2) :
    0 < forwardMass alpha beta i b := by
  rw [forwardMass_eq_sum_prefix]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨fun _ ↦ b, by simp⟩

/-- Terminal forward-recursion identity `Z(r^n) = F_{n-1}(0) + F_{n-1}(1)` when `0 < n`. -/
theorem energyPartition_firstOrderEnergy_eq_forwardMass_add {n : ℕ} (hn : 0 < n)
    (alpha : Fin n → ZMod 2 → ℝ) (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) :
    energyPartition (firstOrderEnergy alpha beta) =
      forwardMass alpha beta ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 0 +
        forwardMass alpha beta ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1 := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  rw [← sum_zmod2 (forwardMass alpha beta lastIdx)]
  simp_rw [forwardMass_eq_sum_prefix]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), energyPartition_def]
  let e : Fin (lastIdx.1 + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
  refine Finset.sum_bij (fun z _ ↦ z ∘ e) (fun _ _ ↦ Finset.mem_univ _)
    (fun z₁ _ z₂ _ h ↦ funext fun i ↦ by simpa using congrFun h (e.symm i))
    (fun u _ ↦ ⟨u ∘ e.symm, Finset.mem_univ _, by ext j; simp⟩) fun z _ ↦ ?_
  congr 2; rw [firstOrderEnergy_def, prefixFirstOrderEnergy_def]; congr 1
  exact (Equiv.sum_comp e (fun i : Fin n ↦ alpha i (z i))).symm

/-- Exact ambient tail-mass formula under a first-order energy via `F_{n-1}(0) + F_{n-1}(1)`. -/
theorem ambientTailMass_gibbsPosterior_firstOrderEnergy {n : ℕ} (hn : 0 < n)
    (alpha : Fin n → ZMod 2 → ℝ) (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) :
    ambientTailMass zOrd q (gibbsPosterior (firstOrderEnergy alpha beta)) =
      1 - (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) ↦ j.1 < q),
          Real.exp (-firstOrderEnergy alpha beta (zOrd j))) /
        (forwardMass alpha beta ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 0 +
          forwardMass alpha beta ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1) := by
  rw [ambientTailMass_eq_one_sub zOrd q (sum_gibbsPosterior_eq_one _)]
  simp only [gibbsPosterior_def, ← Finset.sum_div,
    energyPartition_firstOrderEnergy_eq_forwardMass_add hn]

/-- Binary shift-register transition inserting bit `b` at lag `0` and shifting lags right. -/
def shiftState {m : ℕ} (s : Fin m → ZMod 2) (b : ZMod 2) : Fin m → ZMod 2 :=
  fun j ↦ if j.1 = 0 then b else s ⟨j.1 - 1, by omega⟩

/-- Definitional unfolding of `shiftState`. -/
lemma shiftState_def {m : ℕ} (s : Fin m → ZMod 2) (b : ZMod 2) :
    shiftState s b = fun j ↦ if j.1 = 0 then b else s ⟨j.1 - 1, by omega⟩ := by rfl

@[simp]
lemma shiftState_apply {m : ℕ} (s : Fin m → ZMod 2) (b : ZMod 2) (j : Fin m) :
    shiftState s b j = if j.1 = 0 then b else s ⟨j.1 - 1, by omega⟩ := by rfl

/-- Terminal memory-`m` trellis state reached from `s₀` after reading `u : Fin L → ZMod 2`. -/
def trellisState {m : ℕ} (s₀ : Fin m → ZMod 2) : {L : ℕ} → (Fin L → ZMod 2) → Fin m → ZMod 2
  | 0, _ => s₀
  | _ + 1, u => shiftState (trellisState s₀ (Fin.init u)) (u (Fin.last _))

@[simp]
lemma trellisState_zero {m : ℕ} (s₀ : Fin m → ZMod 2) (u : Fin 0 → ZMod 2) :
    trellisState s₀ u = s₀ := by rfl

@[simp]
lemma trellisState_succ {m L : ℕ} (s₀ : Fin m → ZMod 2) (u : Fin (L + 1) → ZMod 2) :
    trellisState s₀ u = shiftState (trellisState s₀ (Fin.init u)) (u (Fin.last L)) := by rfl

/-- Explicit lag formula showing `trellisState` stores the `m` most recent noise symbols. -/
theorem trellisState_apply {m : ℕ} (s₀ : Fin m → ZMod 2) :
    ∀ {L : ℕ} (u : Fin L → ZMod 2) (j : Fin m),
      trellisState s₀ u j =
        if h : j.1 < L then u ⟨L - 1 - j.1, by omega⟩ else s₀ ⟨j.1 - L, by omega⟩
  | 0, _, _ => by simp
  | L + 1, u, j => by
    rw [trellisState_succ, shiftState_apply]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceIte, Nat.zero_lt_succ, ↓reduceDIte]
      exact congrArg u (Fin.ext (by simp))
    · simp only [hj0, ↓reduceIte, trellisState_apply s₀ (Fin.init u) ⟨j.1 - 1, by omega⟩]
      by_cases hlt : j.1 - 1 < L
      · have hlt' : j.1 < L + 1 := by omega
        simp only [hlt, hlt', ↓reduceDIte, Fin.init]
        exact congrArg u (Fin.ext (by simp; omega))
      · have hlt' : ¬ j.1 < L + 1 := by omega
        simp only [hlt, hlt', ↓reduceDIte]
        exact congrArg s₀ (Fin.ext (by dsimp only; omega))

/-- Memory-`m` shift-register posterior energy `E(z^n) = ∑_{i=0}^{n-1} ψ_i(s_i(z^n), z_i)`. -/
def higherOrderEnergy {n m : ℕ} (s₀ : Fin m → ZMod 2)
    (psi : Fin n → (Fin m → ZMod 2) → ZMod 2 → ℝ) (z : Fin n → ZMod 2) : ℝ :=
  ∑ i : Fin n, psi i (trellisState s₀ (fun j : Fin i.1 ↦ z ⟨j.1, by omega⟩)) (z i)

/-- Definitional unfolding of `higherOrderEnergy`. -/
lemma higherOrderEnergy_def {n m : ℕ} (s₀ : Fin m → ZMod 2)
    (psi : Fin n → (Fin m → ZMod 2) → ZMod 2 → ℝ) (z : Fin n → ZMod 2) :
    higherOrderEnergy s₀ psi z =
      ∑ i : Fin n, psi i (trellisState s₀ (fun j : Fin i.1 ↦ z ⟨j.1, by omega⟩)) (z i) := by rfl

/-- Specializing `higherOrderEnergy` to memory `m = 1` recovers `firstOrderEnergy` identically. -/
theorem higherOrderEnergy_one_eq_firstOrderEnergy {n : ℕ} (s₀ : Fin 1 → ZMod 2)
    (alpha : Fin n → ZMod 2 → ℝ) (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ)
    (z : Fin n → ZMod 2) :
    higherOrderEnergy s₀
        (fun i s b ↦ alpha i b +
          if h : 0 < i.1 then beta ⟨i.1 - 1, by omega⟩ (s 0) b else 0) z =
      firstOrderEnergy alpha beta z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [higherOrderEnergy_def, firstOrderEnergy_def]
  · rw [higherOrderEnergy_def, firstOrderEnergy_def, Finset.sum_add_distrib]; congr 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjpos : 0 < (j.succ).1 := Nat.succ_pos j.1
    simp only [hjpos, ↓reduceDIte]
    have hstate : trellisState s₀ (fun k : Fin (j.succ).1 ↦ z ⟨k.1, by omega⟩) 0 =
        z ⟨j.1, by omega⟩ := by
      rw [trellisState_apply]; simp
    rw [hstate]; rfl

private lemma higherOrderEnergy_snoc {k m : ℕ} (s₀ : Fin m → ZMod 2)
    (psi : Fin (k + 1) → (Fin m → ZMod 2) → ZMod 2 → ℝ) (v : Fin k → ZMod 2) (b : ZMod 2) :
    higherOrderEnergy s₀ psi (Fin.snoc v b) =
      higherOrderEnergy s₀ (fun i : Fin k ↦ psi i.castSucc) v +
        psi (Fin.last k) (trellisState s₀ v) b := by
  rw [higherOrderEnergy_def, higherOrderEnergy_def, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.snoc_castSucc]; congr 2; ext j
    exact Fin.snoc_castSucc (α := fun _ ↦ ZMod 2) b v ⟨j.1, lt_trans j.2 i.2⟩
  · rw [Fin.snoc_last]; congr 2; ext j
    exact Fin.snoc_castSucc (α := fun _ ↦ ZMod 2) b v j

/-- `2^m`-state forward recursion on the memory-`m` binary shift-register trellis. -/
def trellisForwardMass {n m : ℕ} (s₀ : Fin m → ZMod 2)
    (psi : Fin n → (Fin m → ZMod 2) → ZMod 2 → ℝ) : Fin (n + 1) → (Fin m → ZMod 2) → ℝ
  | ⟨0, _⟩, s => if s = s₀ then 1 else 0
  | ⟨k + 1, hk⟩, s =>
      ∑ p ∈ Finset.univ.filter (fun p : (Fin m → ZMod 2) × ZMod 2 ↦ shiftState p.1 p.2 = s),
        trellisForwardMass s₀ psi ⟨k, by omega⟩ p.1 * Real.exp (-psi ⟨k, by omega⟩ p.1 p.2)

@[simp]
lemma trellisForwardMass_zero {n m : ℕ} (s₀ : Fin m → ZMod 2)
    (psi : Fin n → (Fin m → ZMod 2) → ZMod 2 → ℝ) (s : Fin m → ZMod 2) :
    trellisForwardMass s₀ psi 0 s = if s = s₀ then 1 else 0 := by
  unfold trellisForwardMass; rfl

@[simp]
lemma trellisForwardMass_succ {n m : ℕ} (s₀ : Fin m → ZMod 2)
    (psi : Fin n → (Fin m → ZMod 2) → ZMod 2 → ℝ) {k : ℕ} (hk : k + 1 < n + 1)
    (s : Fin m → ZMod 2) :
    trellisForwardMass s₀ psi ⟨k + 1, hk⟩ s =
      ∑ p ∈ Finset.univ.filter (fun p : (Fin m → ZMod 2) × ZMod 2 ↦ shiftState p.1 p.2 = s),
        trellisForwardMass s₀ psi ⟨k, by omega⟩ p.1 * Real.exp (-psi ⟨k, by omega⟩ p.1 p.2) := by
  simp [trellisForwardMass]

/-- At step `t : Fin (n + 1)`, `trellisForwardMass` equals the total Boltzmann weight of all
prefixes `u : Fin t.1 → ZMod 2` ending in trellis state `s`. -/
theorem trellisForwardMass_eq_sum_prefix {n m : ℕ} (s₀ : Fin m → ZMod 2)
    (psi : Fin n → (Fin m → ZMod 2) → ZMod 2 → ℝ) (t : Fin (n + 1)) (s : Fin m → ZMod 2) :
    trellisForwardMass s₀ psi t s =
      ∑ u ∈ Finset.univ.filter (fun u : Fin t.1 → ZMod 2 ↦ trellisState s₀ u = s),
        Real.exp (-higherOrderEnergy s₀ (fun i : Fin t.1 ↦ psi ⟨i.1, by omega⟩) u) := by
  obtain ⟨k, hk⟩ := t
  revert s hk
  induction k with
  | zero =>
    intro s hk
    conv_lhs => rw [Fin.zero_eta, trellisForwardMass_zero]
    rcases eq_or_ne s s₀ with rfl | hs
    · have hE : ∀ u : Fin 0 → ZMod 2,
          higherOrderEnergy s (fun i : Fin 0 ↦ psi ⟨i.1, by omega⟩) u = 0 :=
        fun _ ↦ by simp [higherOrderEnergy_def]
      simp [hE]
    · simp only [hs, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun _ hu ↦ (hs (Finset.mem_filter.mp hu).2.symm).elim
  | succ k ih =>
    intro s hk
    rw [trellisForwardMass_succ]
    have hih : ∀ p : Fin m → ZMod 2, trellisForwardMass s₀ psi ⟨k, by omega⟩ p =
        ∑ u ∈ Finset.univ.filter (fun u : Fin k → ZMod 2 ↦ trellisState s₀ u = p),
          Real.exp (-higherOrderEnergy s₀ (fun i : Fin k ↦ psi ⟨i.1, by omega⟩) u) :=
      fun p ↦ ih p (by omega)
    simp_rw [hih]
    let psi' : Fin (k + 1) → (Fin m → ZMod 2) → ZMod 2 → ℝ := fun i ↦ psi ⟨i.1, by omega⟩
    have hsum : (∑ p ∈ Finset.univ.filter
            (fun p : (Fin m → ZMod 2) × ZMod 2 ↦ shiftState p.1 p.2 = s),
          (∑ u ∈ Finset.univ.filter (fun u : Fin k → ZMod 2 ↦ trellisState s₀ u = p.1),
            Real.exp (-higherOrderEnergy s₀ (fun i : Fin k ↦ psi ⟨i.1, by omega⟩) u)) *
          Real.exp (-psi ⟨k, by omega⟩ p.1 p.2)) =
        ∑ q ∈ Finset.univ.filter (fun q : (Fin k → ZMod 2) × ZMod 2 ↦
            shiftState (trellisState s₀ q.1) q.2 = s),
          Real.exp (-higherOrderEnergy s₀ psi' (Fin.snoc q.1 q.2)) := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun q : (Fin k → ZMod 2) × ZMod 2 ↦
          shiftState (trellisState s₀ q.1) q.2 = s))
        (t := Finset.univ.filter (fun p : (Fin m → ZMod 2) × ZMod 2 ↦ shiftState p.1 p.2 = s))
        (g := fun q : (Fin k → ZMod 2) × ZMod 2 ↦ (trellisState s₀ q.1, q.2))
        (f := fun q ↦ Real.exp (-higherOrderEnergy s₀ psi' (Fin.snoc q.1 q.2)))
        (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
      rw [← hfib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun v _ ↦ (v, p.2)) ?_ (fun _ _ _ _ h ↦ congrArg Prod.fst h) ?_ ?_
      · intro v hv
        have hv1 : trellisState s₀ v = p.1 := (Finset.mem_filter.mp hv).2
        have hp1 : shiftState p.1 p.2 = s := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rw [hv1, hp1]⟩,
            Prod.ext hv1 rfl⟩
      · intro q hq
        obtain ⟨_, hqp⟩ := Finset.mem_filter.mp hq
        exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hqp⟩,
          Prod.ext rfl (congrArg Prod.snd hqp).symm⟩
      · intro v hv
        rw [higherOrderEnergy_snoc, (Finset.mem_filter.mp hv).2, neg_add, Real.exp_add]; rfl
    rw [hsum]
    refine Finset.sum_bij (fun q _ ↦ Fin.snoc q.1 q.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro q hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [trellisState_succ, Fin.init_snoc, Fin.snoc_last]; exact (Finset.mem_filter.mp hq).2
    · intro q₁ _ q₂ _ h
      exact Prod.ext (by simpa [Fin.init_snoc] using congrArg Fin.init h)
        (by simpa [Fin.snoc_last] using congrArg (fun u ↦ u (Fin.last k)) h)
    · intro u hu
      exact ⟨(Fin.init u, u (Fin.last k)), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [trellisState_succ] using (Finset.mem_filter.mp hu).2⟩, Fin.snoc_init_self u⟩

/-- Summing the `2^m`-state trellis forward recursion at step `n` yields `energyPartition`. -/
theorem sum_trellisForwardMass_last_eq_energyPartition {n m : ℕ} (s₀ : Fin m → ZMod 2)
    (psi : Fin n → (Fin m → ZMod 2) → ZMod 2 → ℝ) :
    (∑ s : Fin m → ZMod 2, trellisForwardMass s₀ psi (Fin.last n) s) =
      energyPartition (higherOrderEnergy s₀ psi) := by
  simp_rw [trellisForwardMass_eq_sum_prefix]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), energyPartition_def]
  rfl

/-- Predecessor shift-register state on `Fin (m + 1)` with dropped oldest bit `a` at lag `m`. -/
def unshiftState {m : ℕ} (s : Fin (m + 1) → ZMod 2) (a : ZMod 2) : Fin (m + 1) → ZMod 2 :=
  fun j ↦ if h : j.1 < m then s ⟨j.1 + 1, by omega⟩ else a

/-- Definitional unfolding of `unshiftState`. -/
lemma unshiftState_def {m : ℕ} (s : Fin (m + 1) → ZMod 2) (a : ZMod 2) :
    unshiftState s a = fun j ↦ if h : j.1 < m then s ⟨j.1 + 1, by omega⟩ else a := by rfl

@[simp]
lemma unshiftState_apply {m : ℕ} (s : Fin (m + 1) → ZMod 2) (a : ZMod 2) (j : Fin (m + 1)) :
    unshiftState s a j = if h : j.1 < m then s ⟨j.1 + 1, by omega⟩ else a := by rfl

/-- Two-predecessor binary shift-register update per state for positive memory `m + 1`. -/
theorem trellisForwardMass_succ_eq_sum_droppedBit {n m : ℕ} (s₀ : Fin (m + 1) → ZMod 2)
    (psi : Fin n → (Fin (m + 1) → ZMod 2) → ZMod 2 → ℝ) {k : ℕ} (hk : k + 1 < n + 1)
    (s : Fin (m + 1) → ZMod 2) :
    trellisForwardMass s₀ psi ⟨k + 1, hk⟩ s =
      ∑ a : ZMod 2, trellisForwardMass s₀ psi ⟨k, by omega⟩ (unshiftState s a) *
        Real.exp (-psi ⟨k, by omega⟩ (unshiftState s a) (s 0)) := by
  rw [trellisForwardMass_succ]; symm
  refine Finset.sum_bij (fun a _ ↦ (unshiftState s a, s 0)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro a _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j ↦ ?_⟩
    rw [shiftState_apply]
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceIte]; exact congrArg s (Fin.ext hj.symm)
    · have hlt : j.1 - 1 < m := by omega
      simp only [hj, ↓reduceIte, unshiftState_apply, hlt, ↓reduceDIte]
      exact congrArg s (Fin.ext (by simp; omega))
  · intro a₁ _ a₂ _ h
    simpa [unshiftState_apply] using congrFun (congrArg Prod.fst h) (Fin.last m)
  · intro p hp
    have hps : shiftState p.1 p.2 = s := (Finset.mem_filter.mp hp).2
    have hb : p.2 = s 0 := by simpa [shiftState_apply] using congrFun hps 0
    have hp1 : unshiftState s (p.1 (Fin.last m)) = p.1 := by
      ext j; rw [unshiftState_apply]
      by_cases hj : j.1 < m
      · simp only [hj, ↓reduceDIte]
        simpa [shiftState_apply] using (congrFun hps ⟨j.1 + 1, by omega⟩).symm
      · simp only [hj, ↓reduceDIte]; exact congrArg p.1 (Fin.ext (by simp; omega))
    exact ⟨p.1 (Fin.last m), Finset.mem_univ _, Prod.ext hp1 hb.symm⟩

end ForwardRecursionAndTrellis

/-! ### Burst-atom decomposition, unique maximal runs, and Markov benchmarks -/

section BurstAtomDecomposition

/-- Entry transition excess cost `Δ_{\mathrm{in}}(ℓ) = β_{ℓ-1}(0, 1) - β_{ℓ-1}(0, 0)`. -/
def deltaIn {n : ℕ} (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) (ℓ : ℕ) : ℝ :=
  if h : 0 < ℓ ∧ ℓ < n then beta ⟨ℓ - 1, by omega⟩ 0 1 - beta ⟨ℓ - 1, by omega⟩ 0 0 else 0

/-- Definitional unfolding of `deltaIn`. -/
lemma deltaIn_def {n : ℕ} (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) (ℓ : ℕ) :
    deltaIn beta ℓ =
      if h : 0 < ℓ ∧ ℓ < n then beta ⟨ℓ - 1, by omega⟩ 0 1 - beta ⟨ℓ - 1, by omega⟩ 0 0
      else 0 := by rfl

@[simp]
lemma deltaIn_zero {n : ℕ} (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) :
    deltaIn beta 0 = 0 := by
  simp [deltaIn_def]

/-- Continuation transition excess cost `Δ_{\mathrm{stay}}(i) = β_{i-1}(1, 1) - β_{i-1}(0, 0)`. -/
def deltaStay {n : ℕ} (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) (i : ℕ) : ℝ :=
  if h : 0 < i ∧ i < n then beta ⟨i - 1, by omega⟩ 1 1 - beta ⟨i - 1, by omega⟩ 0 0 else 0

/-- Definitional unfolding of `deltaStay`. -/
lemma deltaStay_def {n : ℕ} (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) (i : ℕ) :
    deltaStay beta i =
      if h : 0 < i ∧ i < n then beta ⟨i - 1, by omega⟩ 1 1 - beta ⟨i - 1, by omega⟩ 0 0
      else 0 := by rfl

/-- Exit transition excess cost `Δ_{\mathrm{out}}(r) = β_r(1, 0) - β_r(0, 0)` for `r + 1 < n`. -/
def deltaOut {n : ℕ} (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) (r : ℕ) : ℝ :=
  if h : r + 1 < n then beta ⟨r, by omega⟩ 1 0 - beta ⟨r, by omega⟩ 0 0 else 0

/-- Definitional unfolding of `deltaOut`. -/
lemma deltaOut_def {n : ℕ} (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) (r : ℕ) :
    deltaOut beta r =
      if h : r + 1 < n then beta ⟨r, by omega⟩ 1 0 - beta ⟨r, by omega⟩ 0 0 else 0 := by rfl

@[simp]
lemma deltaOut_sub_one {n : ℕ} (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) :
    deltaOut beta (n - 1) = 0 := by
  rw [deltaOut_def]
  exact dite_eq_right_iff.mpr fun h ↦ by omega

/-- Exact interval-atom expansion of `burstAtomExcess` for `firstOrderEnergy`. -/
theorem burstAtomExcess_firstOrderEnergy {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ)
    (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) {ℓ r : ℕ} (hℓr : ℓ ≤ r) (hr : r < n) :
    burstAtomExcess (firstOrderEnergy alpha beta) ℓ r =
      (∑ i : Fin n with ℓ ≤ i.1 ∧ i.1 ≤ r, (alpha i 1 - alpha i 0)) +
        deltaIn beta ℓ + (∑ k ∈ Finset.Ioc ℓ r, deltaStay beta k) + deltaOut beta r := by
  rw [burstAtomExcess_def, excessEnergy_def, firstOrderEnergy_def, firstOrderEnergy_def]
  simp only [Pi.zero_apply]
  have halpha : (∑ i : Fin n, alpha i (intervalVec n ℓ r i)) - (∑ i : Fin n, alpha i 0) =
      ∑ i : Fin n with ℓ ≤ i.1 ∧ i.1 ≤ r, (alpha i 1 - alpha i 0) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalVec_apply]; split_ifs <;> ring
  have hbeta : (∑ j : Fin (n - 1), beta j (intervalVec n ℓ r ⟨j.1, by omega⟩)
          (intervalVec n ℓ r ⟨j.1 + 1, by omega⟩)) - (∑ j : Fin (n - 1), beta j 0 0) =
      deltaIn beta ℓ + (∑ k ∈ Finset.Ioc ℓ r, deltaStay beta k) + deltaOut beta r := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin (n - 1),
        beta j (intervalVec n ℓ r ⟨j.1, by omega⟩) (intervalVec n ℓ r ⟨j.1 + 1, by omega⟩) -
          beta j 0 0 =
        (if j.1 + 1 = ℓ then beta j 0 1 - beta j 0 0 else 0) +
          (if ℓ ≤ j.1 ∧ j.1 + 1 ≤ r then beta j 1 1 - beta j 0 0 else 0) +
          (if j.1 = r then beta j 1 0 - beta j 0 0 else 0) := by
      intro j
      have ha_eq : ∀ {m : ℕ} (hm : m < n), intervalVec n ℓ r ⟨m, hm⟩ =
          if ℓ ≤ m ∧ m ≤ r then 1 else 0 := fun _ ↦ by simp only [intervalVec_apply]
      rw [ha_eq, ha_eq]
      split_ifs <;> first | omega | ring
    simp_rw [hterm]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; congr 2
    · rw [deltaIn_def]
      by_cases hℓ : 0 < ℓ ∧ ℓ < n
      · simp only [hℓ, and_self, ↓reduceDIte, ← Finset.sum_filter]
        have hsing : (Finset.univ.filter fun j : Fin (n - 1) ↦ j.1 + 1 = ℓ) =
            {⟨ℓ - 1, by omega⟩} := by ext j; simp [Fin.ext_iff]; omega
        rw [hsing, Finset.sum_singleton]
      · simp only [hℓ, ↓reduceDIte]
        exact Finset.sum_eq_zero fun j _ ↦
          ite_eq_right_iff.mpr fun _ ↦ (hℓ ⟨by omega, by omega⟩).elim
    · rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ ↦ j.1 + 1) ?_ (fun _ _ _ _ h ↦ Fin.ext (by omega)) ?_ ?_
      · intro j hj
        obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_Ioc.mpr ⟨by omega, h2⟩
      · intro k hk
        obtain ⟨_, _⟩ := Finset.mem_Ioc.mp hk
        exact ⟨⟨k - 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
      · intro j hj
        obtain ⟨_, _⟩ := (Finset.mem_filter.mp hj).2
        have hjk : 0 < j.1 + 1 ∧ j.1 + 1 < n := ⟨by omega, by omega⟩
        simp only [deltaStay_def, hjk, and_self, ↓reduceDIte, Nat.add_sub_cancel]
    · rw [deltaOut_def]
      by_cases hr' : r + 1 < n
      · simp only [hr', ↓reduceDIte, ← Finset.sum_filter]
        have hsing : (Finset.univ.filter fun j : Fin (n - 1) ↦ j.1 = r) =
            {⟨r, by omega⟩} := by ext j; simp [Fin.ext_iff]
        rw [hsing, Finset.sum_singleton]
      · simp only [hr', ↓reduceDIte]
        exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun _ ↦ (hr' (by omega)).elim
  linarith

/-- Valid ordered intervals `[ℓ_j, r_j]` in `{0, ..., n - 1}` separated by `r_j + 1 < ℓ_{j+1}`. -/
def AreSeparatedRuns (n : ℕ) (runs : List (ℕ × ℕ)) : Prop :=
  (∀ B ∈ runs, B.1 ≤ B.2 ∧ B.2 < n) ∧ List.IsChain (fun a b ↦ a.2 + 1 < b.1) runs

/-- Definitional unfolding of `AreSeparatedRuns`. -/
lemma areSeparatedRuns_def (n : ℕ) (runs : List (ℕ × ℕ)) :
    AreSeparatedRuns n runs =
      ((∀ B ∈ runs, B.1 ≤ B.2 ∧ B.2 < n) ∧ List.IsChain (fun a b ↦ a.2 + 1 < b.1) runs) := by rfl

@[simp]
theorem areSeparatedRuns_iff {n : ℕ} {runs : List (ℕ × ℕ)} :
    AreSeparatedRuns n runs ↔
      (∀ B ∈ runs, B.1 ≤ B.2 ∧ B.2 < n) ∧ List.IsChain (fun a b ↦ a.2 + 1 < b.1) runs := by rfl

private lemma areSeparatedRuns_cons_iff {n : ℕ} {B : ℕ × ℕ} {tail : List (ℕ × ℕ)} :
    AreSeparatedRuns n (B :: tail) ↔
      (B.1 ≤ B.2 ∧ B.2 < n) ∧ (∀ C ∈ tail, B.2 + 1 < C.1) ∧ AreSeparatedRuns n tail := by
  induction tail generalizing B with
  | nil => simp [AreSeparatedRuns]
  | cons C rest ih =>
    constructor
    · rintro ⟨hbnd, hchain⟩
      rw [List.isChain_cons_cons] at hchain
      have htail : AreSeparatedRuns n (C :: rest) :=
        ⟨fun D hD ↦ hbnd D (List.mem_cons_of_mem B hD), hchain.2⟩
      obtain ⟨_, hCrest, _⟩ := ih.mp htail
      refine ⟨hbnd B List.mem_cons_self, fun D hD ↦ ?_, htail⟩
      rcases List.mem_cons.mp hD with rfl | hD'
      · exact hchain.1
      · have := hCrest D hD'; omega
    · rintro ⟨hBbnd, hBtail, htail⟩
      exact ⟨fun D hD ↦ (List.mem_cons.mp hD).elim (fun h ↦ h ▸ hBbnd) (htail.1 D),
        List.isChain_cons_cons.mpr ⟨hBtail C List.mem_cons_self, htail.2⟩⟩

/-- Explicit ordered list of maximal contiguous runs of `1`s of `z : Fin n → ZMod 2`. -/
def maximalRuns : {n : ℕ} → (Fin n → ZMod 2) → List (ℕ × ℕ)
  | 0, _ => []
  | _ + 1, z =>
      let tailRuns := (maximalRuns (Fin.tail z)).map fun B ↦ (B.1 + 1, B.2 + 1)
      if z 0 = 1 then
        match tailRuns with
        | [] => [(0, 0)]
        | B :: rest => if B.1 = 1 then (0, B.2) :: rest else (0, 0) :: B :: rest
      else tailRuns

@[simp]
lemma maximalRuns_zero_len (z : Fin 0 → ZMod 2) : maximalRuns z = [] := by rfl

lemma maximalRuns_succ_len {m : ℕ} (z : Fin (m + 1) → ZMod 2) :
    maximalRuns z =
      let tailRuns := (maximalRuns (Fin.tail z)).map fun B ↦ (B.1 + 1, B.2 + 1)
      if z 0 = 1 then
        match tailRuns with
        | [] => [(0, 0)]
        | B :: rest => if B.1 = 1 then (0, B.2) :: rest else (0, 0) :: B :: rest
      else tailRuns := by rfl

private lemma areSeparatedRuns_map_succ {m : ℕ} {runs : List (ℕ × ℕ)}
    (h : AreSeparatedRuns m runs) :
    AreSeparatedRuns (m + 1) (runs.map fun B ↦ (B.1 + 1, B.2 + 1)) ∧
      ∀ B ∈ runs.map (fun B ↦ (B.1 + 1, B.2 + 1)), 1 ≤ B.1 := by
  induction runs with
  | nil => simp [AreSeparatedRuns]
  | cons B tail ih =>
    obtain ⟨hB, hBtail, htail⟩ := areSeparatedRuns_cons_iff.mp h
    obtain ⟨htail', hpos⟩ := ih htail
    simp only [List.map_cons]
    refine ⟨areSeparatedRuns_cons_iff.mpr ⟨⟨by omega, by omega⟩, ?_, htail'⟩, ?_⟩
    · intro C hC; rcases List.mem_map.mp hC with ⟨D, hD, rfl⟩; have := hBtail D hD; omega
    · intro C hC; rcases List.mem_cons.mp hC with rfl | hC'; · omega
      · exact hpos C hC'

/-- `maximalRuns z` always consists of ordered valid intervals separated by at least one zero. -/
theorem areSeparatedRuns_maximalRuns {n : ℕ} (z : Fin n → ZMod 2) :
    AreSeparatedRuns n (maximalRuns z) := by
  induction n with
  | zero => simp [AreSeparatedRuns]
  | succ m ih =>
    rw [maximalRuns_succ_len]
    obtain ⟨htail, hpos⟩ := areSeparatedRuns_map_succ (ih (Fin.tail z))
    dsimp only; split_ifs with hz0
    · cases hEq : List.map (fun B ↦ (B.1 + 1, B.2 + 1)) (maximalRuns (Fin.tail z)) with
      | nil =>
        exact areSeparatedRuns_cons_iff.mpr
          ⟨⟨le_rfl, Nat.zero_lt_succ m⟩, by simp, by simp [AreSeparatedRuns]⟩
      | cons B rest =>
        rw [hEq] at htail hpos
        obtain ⟨hB, hBrest, hrest⟩ := areSeparatedRuns_cons_iff.mp htail
        have hB1 : 1 ≤ B.1 := hpos B List.mem_cons_self
        dsimp only; split_ifs with h1
        · exact areSeparatedRuns_cons_iff.mpr ⟨⟨Nat.zero_le _, hB.2⟩, hBrest, hrest⟩
        · refine areSeparatedRuns_cons_iff.mpr ⟨⟨le_rfl, Nat.zero_lt_succ m⟩, ?_,
            areSeparatedRuns_cons_iff.mpr ⟨hB, hBrest, hrest⟩⟩
          intro C hC; rcases List.mem_cons.mp hC with rfl | hC'; · omega
          · have := hBrest C hC'; omega
    · exact htail

private lemma sum_map_intervalVec_apply_eq_one_iff {n : ℕ} {runs : List (ℕ × ℕ)}
    (hruns : AreSeparatedRuns n runs) (i : Fin n) :
    ((runs.map fun B ↦ intervalVec n B.1 B.2).sum) i = 1 ↔
      ∃ B ∈ runs, B.1 ≤ i.1 ∧ i.1 ≤ B.2 := by
  induction runs with
  | nil => simp
  | cons B tail ih =>
    obtain ⟨_, hBtail, htail⟩ := areSeparatedRuns_cons_iff.mp hruns
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, intervalVec_apply, List.mem_cons,
      exists_eq_or_imp]
    by_cases hiB : B.1 ≤ i.1 ∧ i.1 ≤ B.2
    · have htail0 : ((tail.map fun C ↦ intervalVec n C.1 C.2).sum) i = 0 := by
        rcases zmod2_eq_zero_or_one (((tail.map fun C ↦ intervalVec n C.1 C.2).sum) i) with h0 | h1
        · exact h0
        · obtain ⟨C, hC, _⟩ := (ih htail).mp h1; have := hBtail C hC; omega
      rw [ite_eq_left_iff.mpr fun h ↦ (h hiB).elim, htail0, add_zero]
      exact ⟨fun _ ↦ Or.inl hiB, fun _ ↦ rfl⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ (hiB h).elim, zero_add]
      exact (ih htail).trans ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ (hiB h').elim) id⟩

private lemma mem_maximalRuns_iff {n : ℕ} (z : Fin n → ZMod 2) (i : Fin n) :
    (∃ B ∈ maximalRuns z, B.1 ≤ i.1 ∧ i.1 ≤ B.2) ↔ z i = 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [maximalRuns_succ_len]; dsimp only
    have hmap : ∀ k : Fin m,
        (∃ B ∈ (maximalRuns (Fin.tail z)).map (fun B ↦ (B.1 + 1, B.2 + 1)),
          B.1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ B.2) ↔ z k.succ = 1 := fun k ↦ by
      change _ ↔ Fin.tail z k = 1
      rw [← ih (Fin.tail z) k]; simp only [List.mem_map]
      exact ⟨fun ⟨_, ⟨B, hB, rfl⟩, _, _⟩ ↦ ⟨B, hB, by omega, by omega⟩,
        fun ⟨B, hB, _, _⟩ ↦ ⟨(B.1 + 1, B.2 + 1), ⟨B, hB, rfl⟩, by omega, by omega⟩⟩
    obtain ⟨_, hpos⟩ := areSeparatedRuns_map_succ (areSeparatedRuns_maximalRuns (Fin.tail z))
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · split_ifs with hz0
      · simp only [hz0, iff_true]
        cases List.map (fun B ↦ (B.1 + 1, B.2 + 1)) (maximalRuns (Fin.tail z)) with
        | nil => exact ⟨(0, 0), List.mem_cons_self, le_rfl, le_rfl⟩
        | cons B rest =>
          dsimp only; split_ifs
          · exact ⟨(0, B.2), List.mem_cons_self, le_rfl, Nat.zero_le _⟩
          · exact ⟨(0, 0), List.mem_cons_self, le_rfl, le_rfl⟩
      · simp only [hz0, iff_false, not_exists, not_and]
        intro B hB h1 _; have := hpos B hB; simp at h1; omega
    · rw [Fin.val_succ, ← hmap k]; split_ifs with hz0
      · cases List.map (fun B ↦ (B.1 + 1, B.2 + 1)) (maximalRuns (Fin.tail z)) with
        | nil => simp
        | cons B rest =>
          dsimp only; split_ifs with hB1
          · simp only [List.mem_cons, exists_eq_or_imp]
            exact or_congr_left ⟨fun ⟨_, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨_, h2⟩ ↦ ⟨by omega, h2⟩⟩
          · simp only [List.mem_cons, exists_eq_or_imp]
            simp
      · rfl

/-- Every binary word `z` equals the `ZMod 2` sum of the indicator vectors of `maximalRuns z`. -/
theorem sum_map_intervalVec_maximalRuns {n : ℕ} (z : Fin n → ZMod 2) :
    ((maximalRuns z).map fun B ↦ intervalVec n B.1 B.2).sum = z := by
  ext i
  have hiff := (sum_map_intervalVec_apply_eq_one_iff (areSeparatedRuns_maximalRuns z) i).trans
    (mem_maximalRuns_iff z i)
  rcases zmod2_eq_zero_or_one (((maximalRuns z).map fun B ↦ intervalVec n B.1 B.2).sum i) with
      hL | hL <;>
    rcases zmod2_eq_zero_or_one (z i) with hR | hR <;> simp_all

/-- Any separated run collection summing to `z` coincides with `maximalRuns z`. -/
theorem separatedRuns_eq_maximalRuns {n : ℕ} {z : Fin n → ZMod 2} {runs : List (ℕ × ℕ)}
    (hsep : AreSeparatedRuns n runs)
    (hsum : (runs.map fun B ↦ intervalVec n B.1 B.2).sum = z) :
    runs = maximalRuns z := by
  suffices ∀ {r₁ r₂ : List (ℕ × ℕ)}, AreSeparatedRuns n r₁ → AreSeparatedRuns n r₂ →
      (∀ k < n, (∃ B ∈ r₁, B.1 ≤ k ∧ k ≤ B.2) ↔ (∃ B ∈ r₂, B.1 ≤ k ∧ k ≤ B.2)) → r₁ = r₂ by
    refine this hsep (areSeparatedRuns_maximalRuns z) fun k hk ↦ ?_
    rw [← sum_map_intervalVec_apply_eq_one_iff hsep ⟨k, hk⟩,
      ← sum_map_intervalVec_apply_eq_one_iff (areSeparatedRuns_maximalRuns z) ⟨k, hk⟩,
      hsum, sum_map_intervalVec_maximalRuns]
  intro r₁; induction r₁ with
  | nil =>
    intro r₂ _ hr₂ hcov; cases r₂ with
    | nil => rfl
    | cons B₂ tail₂ =>
      obtain ⟨hB₂, _, _⟩ := areSeparatedRuns_cons_iff.mp hr₂
      obtain ⟨B, hB, _⟩ := (hcov B₂.1 (by omega)).mpr ⟨B₂, List.mem_cons_self, le_rfl, hB₂.1⟩
      cases hB
  | cons B₁ tail₁ ih =>
    intro r₂ hr₁ hr₂ hcov
    obtain ⟨hB₁, hB₁tail, htail₁⟩ := areSeparatedRuns_cons_iff.mp hr₁
    cases r₂ with
    | nil =>
      obtain ⟨B, hB, _⟩ := (hcov B₁.1 (by omega)).mp ⟨B₁, List.mem_cons_self, le_rfl, hB₁.1⟩
      cases hB
    | cons B₂ tail₂ =>
      obtain ⟨hB₂, hB₂tail, htail₂⟩ := areSeparatedRuns_cons_iff.mp hr₂
      have hleft₁ : B₂.1 ≤ B₁.1 := by
        obtain ⟨C, hC, hC1, _⟩ := (hcov B₁.1 (by omega)).mp ⟨B₁, List.mem_cons_self, le_rfl, hB₁.1⟩
        rcases List.mem_cons.mp hC with rfl | hC'; · exact hC1
        · have := hB₂tail C hC'; omega
      have hleft₂ : B₁.1 ≤ B₂.1 := by
        obtain ⟨C, hC, hC1, _⟩ := (hcov B₂.1 (by omega)).mpr ⟨B₂, List.mem_cons_self, le_rfl, hB₂.1⟩
        rcases List.mem_cons.mp hC with rfl | hC'; · exact hC1
        · have := hB₁tail C hC'; omega
      have hfst : B₁.1 = B₂.1 := le_antisymm hleft₂ hleft₁
      have hright₁ : B₂.2 ≤ B₁.2 := by
        by_contra hlt; push Not at hlt
        obtain ⟨C, hC, _, _⟩ := (hcov (B₁.2 + 1) (by omega)).mpr
          ⟨B₂, List.mem_cons_self, by omega, by omega⟩
        rcases List.mem_cons.mp hC with rfl | hC'; · omega
        · have := hB₁tail C hC'; omega
      have hright₂ : B₁.2 ≤ B₂.2 := by
        by_contra hlt; push Not at hlt
        obtain ⟨C, hC, _, _⟩ := (hcov (B₂.2 + 1) (by omega)).mp
          ⟨B₁, List.mem_cons_self, by omega, by omega⟩
        rcases List.mem_cons.mp hC with rfl | hC'; · omega
        · have := hB₂tail C hC'; omega
      have hB_eq : B₁ = B₂ := Prod.ext hfst (le_antisymm hright₂ hright₁)
      subst hB_eq; congr 1
      refine ih htail₁ htail₂ fun k hk ↦ ?_
      by_cases hkB : k ≤ B₁.2
      · exact ⟨fun ⟨C, hC, _, _⟩ ↦ by have := hB₁tail C hC; omega,
          fun ⟨C, hC, _, _⟩ ↦ by have := hB₂tail C hC; omega⟩
      · have hnotB : ¬ (B₁.1 ≤ k ∧ k ≤ B₁.2) := by omega
        simpa [List.mem_cons, exists_eq_or_imp, hnotB] using hcov k hk

@[simp]
lemma maximalRuns_zero_vec {n : ℕ} : maximalRuns (0 : Fin n → ZMod 2) = [] :=
  (separatedRuns_eq_maximalRuns (by simp [AreSeparatedRuns]) (by simp)).symm

/-- The maximal-run list is empty (`m = 0`) if and only if `z = 0^n`. -/
theorem maximalRuns_eq_nil_iff {n : ℕ} {z : Fin n → ZMod 2} :
    maximalRuns z = [] ↔ z = 0 :=
  ⟨fun h ↦ by rw [← sum_map_intervalVec_maximalRuns z, h]; simp, fun h ↦ h ▸ maximalRuns_zero_vec⟩

/-- Existence and uniqueness of the separated interval-run decomposition of `z ∈ {0, 1}^n`. -/
theorem existsUnique_separatedRuns_eq_sum_intervalVec {n : ℕ} (z : Fin n → ZMod 2) :
    ∃! runs : List (ℕ × ℕ),
      AreSeparatedRuns n runs ∧ (runs.map fun B ↦ intervalVec n B.1 B.2).sum = z :=
  ⟨maximalRuns z, ⟨areSeparatedRuns_maximalRuns z, sum_map_intervalVec_maximalRuns z⟩,
    fun _ h ↦ separatedRuns_eq_maximalRuns h.1 h.2⟩

private lemma excessEnergy_firstOrderEnergy_add_of_separated {n : ℕ}
    (alpha : Fin n → ZMod 2 → ℝ) (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ)
    {z₁ z₂ : Fin n → ZMod 2} {r : ℕ}
    (hz₁ : ∀ i : Fin n, r < i.1 → z₁ i = 0) (hz₂ : ∀ i : Fin n, i.1 ≤ r + 1 → z₂ i = 0) :
    excessEnergy (firstOrderEnergy alpha beta) (z₁ + z₂) =
      excessEnergy (firstOrderEnergy alpha beta) z₁ +
        excessEnergy (firstOrderEnergy alpha beta) z₂ := by
  simp only [excessEnergy_def, firstOrderEnergy_def, Pi.zero_apply]
  have halpha : (∑ i : Fin n, alpha i ((z₁ + z₂) i)) - (∑ i : Fin n, alpha i 0) =
      ((∑ i : Fin n, alpha i (z₁ i)) - (∑ i : Fin n, alpha i 0)) +
        ((∑ i : Fin n, alpha i (z₂ i)) - (∑ i : Fin n, alpha i 0)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Pi.add_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.1 ≤ r
    · rw [hz₂ i (by omega), add_zero]; ring
    · rw [hz₁ i (by omega), zero_add]; ring
  have hbeta : (∑ j : Fin (n - 1),
          beta j ((z₁ + z₂) ⟨j.1, by omega⟩) ((z₁ + z₂) ⟨j.1 + 1, by omega⟩)) -
        (∑ j : Fin (n - 1), beta j 0 0) =
      ((∑ j : Fin (n - 1), beta j (z₁ ⟨j.1, by omega⟩) (z₁ ⟨j.1 + 1, by omega⟩)) -
          (∑ j : Fin (n - 1), beta j 0 0)) +
        ((∑ j : Fin (n - 1), beta j (z₂ ⟨j.1, by omega⟩) (z₂ ⟨j.1 + 1, by omega⟩)) -
          (∑ j : Fin (n - 1), beta j 0 0)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Pi.add_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 ≤ r
    · rw [hz₂ ⟨j.1, by omega⟩ (by dsimp only; omega),
        hz₂ ⟨j.1 + 1, by omega⟩ (by dsimp only; omega), add_zero, add_zero]; ring
    · rw [hz₁ ⟨j.1, by omega⟩ (by dsimp only; omega),
        hz₁ ⟨j.1 + 1, by omega⟩ (by dsimp only; omega), zero_add, zero_add]; ring
  linarith

/-- Exact multi-burst excess-energy additivity over any separated interval collection. -/
theorem excessEnergy_firstOrderEnergy_sum_separatedRuns {n : ℕ}
    (alpha : Fin n → ZMod 2 → ℝ) (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ)
    {runs : List (ℕ × ℕ)} (hruns : AreSeparatedRuns n runs) :
    excessEnergy (firstOrderEnergy alpha beta) ((runs.map fun B ↦ intervalVec n B.1 B.2).sum) =
      (runs.map fun B ↦ burstAtomExcess (firstOrderEnergy alpha beta) B.1 B.2).sum := by
  induction runs with
  | nil => simp
  | cons B tail ih =>
    obtain ⟨_, hBtail, htail⟩ := areSeparatedRuns_cons_iff.mp hruns
    simp only [List.map_cons, List.sum_cons]
    rw [excessEnergy_firstOrderEnergy_add_of_separated alpha beta (r := B.2) ?_ ?_,
      burstAtomExcess_def, ih htail]
    · intro i hi; simp only [intervalVec_apply, ite_eq_right_iff]; omega
    · intro i hi
      rcases zmod2_eq_zero_or_one (((tail.map fun C ↦ intervalVec n C.1 C.2).sum) i) with h0 | h1
      · exact h0
      · obtain ⟨C, hC, _⟩ := (sum_map_intervalVec_apply_eq_one_iff htail i).mp h1
        have := hBtail C hC; omega

/-- Multi-burst additivity specialized to `maximalRuns z`. -/
theorem excessEnergy_firstOrderEnergy_eq_sum_maximalRuns {n : ℕ}
    (alpha : Fin n → ZMod 2 → ℝ) (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ)
    (z : Fin n → ZMod 2) :
    excessEnergy (firstOrderEnergy alpha beta) z =
      ((maximalRuns z).map fun B ↦ burstAtomExcess (firstOrderEnergy alpha beta) B.1 B.2).sum := by
  conv_lhs => rw [← sum_map_intervalVec_maximalRuns z]
  exact excessEnergy_firstOrderEnergy_sum_separatedRuns alpha beta (areSeparatedRuns_maximalRuns z)

/-- Ordering binary noise patterns by `firstOrderEnergy` is equivalent to ordering `maximalRuns`
by total `burstAtomExcess`. -/
theorem firstOrderEnergy_le_iff_sum_maximalRuns_le {n : ℕ}
    (alpha : Fin n → ZMod 2 → ℝ) (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ)
    (z₁ z₂ : Fin n → ZMod 2) :
    firstOrderEnergy alpha beta z₁ ≤ firstOrderEnergy alpha beta z₂ ↔
      ((maximalRuns z₁).map fun B ↦
          burstAtomExcess (firstOrderEnergy alpha beta) B.1 B.2).sum ≤
        ((maximalRuns z₂).map fun B ↦
          burstAtomExcess (firstOrderEnergy alpha beta) B.1 B.2).sum := by
  rw [← excessEnergy_firstOrderEnergy_eq_sum_maximalRuns,
    ← excessEnergy_firstOrderEnergy_eq_sum_maximalRuns, excessEnergy_def, excessEnergy_def]
  exact ⟨fun h ↦ sub_le_sub_right h _, fun h ↦ by linarith⟩

/-- Ordering separated run collections by pattern energy is equivalent to ordering by total
`burstAtomExcess`. -/
theorem firstOrderEnergy_sum_separatedRuns_le_iff {n : ℕ}
    (alpha : Fin n → ZMod 2 → ℝ) (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ)
    {runs₁ runs₂ : List (ℕ × ℕ)} (h₁ : AreSeparatedRuns n runs₁) (h₂ : AreSeparatedRuns n runs₂) :
    firstOrderEnergy alpha beta ((runs₁.map fun B ↦ intervalVec n B.1 B.2).sum) ≤
        firstOrderEnergy alpha beta ((runs₂.map fun B ↦ intervalVec n B.1 B.2).sum) ↔
      (runs₁.map fun B ↦ burstAtomExcess (firstOrderEnergy alpha beta) B.1 B.2).sum ≤
        (runs₂.map fun B ↦ burstAtomExcess (firstOrderEnergy alpha beta) B.1 B.2).sum := by
  rw [← excessEnergy_firstOrderEnergy_sum_separatedRuns alpha beta h₁,
    ← excessEnergy_firstOrderEnergy_sum_separatedRuns alpha beta h₂,
    excessEnergy_def, excessEnergy_def]
  exact ⟨fun h ↦ sub_le_sub_right h _, fun h ↦ by linarith⟩

/-- Submodular interaction identity for `Γ([ℓ, r]) - ∑_{k=ℓ}^r Γ({k})` on `firstOrderEnergy`. -/
theorem burstAtomExcess_sub_sum_singletons_firstOrderEnergy {n : ℕ}
    (alpha : Fin n → ZMod 2 → ℝ) (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ)
    {ℓ r : ℕ} (hℓr : ℓ ≤ r) (hr : r < n) :
    burstAtomExcess (firstOrderEnergy alpha beta) ℓ r -
        (∑ k ∈ Finset.Icc ℓ r, burstAtomExcess (firstOrderEnergy alpha beta) k k) =
      ∑ m ∈ Finset.Ioc ℓ r,
        if hm : 0 < m ∧ m < n then
          beta ⟨m - 1, by omega⟩ 1 1 + beta ⟨m - 1, by omega⟩ 0 0 -
            beta ⟨m - 1, by omega⟩ 0 1 - beta ⟨m - 1, by omega⟩ 1 0
        else 0 := by
  rw [burstAtomExcess_firstOrderEnergy alpha beta hℓr hr]
  have hsing : (∑ k ∈ Finset.Icc ℓ r, burstAtomExcess (firstOrderEnergy alpha beta) k k) =
      (∑ i : Fin n with ℓ ≤ i.1 ∧ i.1 ≤ r, (alpha i 1 - alpha i 0)) +
        (∑ k ∈ Finset.Icc ℓ r, deltaIn beta k) + (∑ k ∈ Finset.Icc ℓ r, deltaOut beta k) := by
    have h1 : ∀ k ∈ Finset.Icc ℓ r, burstAtomExcess (firstOrderEnergy alpha beta) k k =
        (if hk : k < n then alpha ⟨k, hk⟩ 1 - alpha ⟨k, hk⟩ 0 else 0) +
          deltaIn beta k + deltaOut beta k := fun k hk ↦ by
      have hkn : k < n := lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hr
      rw [burstAtomExcess_firstOrderEnergy alpha beta le_rfl hkn, Finset.Ioc_self,
        Finset.sum_empty, add_zero]; simp only [hkn, ↓reduceDIte]
      congr 2
      have hflt : (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 ≤ k) = {⟨k, hkn⟩} := by
        ext i; simp [Fin.ext_iff]; omega
      rw [hflt, Finset.sum_singleton]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]; congr 2; symm
    refine Finset.sum_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun i _ ↦ by simp [i.2])
    intro k hk
    exact ⟨⟨k, lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hk⟩, rfl⟩
  have hIcc1 : Finset.Icc ℓ r = insert ℓ (Finset.Ioc ℓ r) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  have hIcc2 : Finset.Icc ℓ r = insert r (Finset.Ico ℓ r) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hIn : (∑ k ∈ Finset.Icc ℓ r, deltaIn beta k) =
      deltaIn beta ℓ + ∑ m ∈ Finset.Ioc ℓ r, deltaIn beta m := by
    rw [hIcc1, Finset.sum_insert (by simp)]
  have hOut : (∑ k ∈ Finset.Icc ℓ r, deltaOut beta k) =
      deltaOut beta r + ∑ m ∈ Finset.Ioc ℓ r, deltaOut beta (m - 1) := by
    rw [hIcc2, Finset.sum_insert (by simp)]; congr 1
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
    · intro k hk
      obtain ⟨_, _⟩ := Finset.mem_Ico.mp hk
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro m hm; obtain ⟨_, _⟩ := Finset.mem_Ioc.mp hm
      exact ⟨m - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  have hcomb : (∑ m ∈ Finset.Ioc ℓ r, deltaStay beta m) -
      (∑ m ∈ Finset.Ioc ℓ r, deltaIn beta m) - (∑ m ∈ Finset.Ioc ℓ r, deltaOut beta (m - 1)) =
      ∑ m ∈ Finset.Ioc ℓ r,
        if hm : 0 < m ∧ m < n then
          beta ⟨m - 1, by omega⟩ 1 1 + beta ⟨m - 1, by omega⟩ 0 0 -
            beta ⟨m - 1, by omega⟩ 0 1 - beta ⟨m - 1, by omega⟩ 1 0
        else 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨_, _⟩ := Finset.mem_Ioc.mp hm
    have hm1 : 0 < m ∧ m < n := ⟨by omega, by omega⟩
    have hm2 : m - 1 + 1 < n := by omega
    simp only [deltaStay_def, deltaIn_def, deltaOut_def, hm1, hm2, and_self, ↓reduceDIte]
    ring
  linarith

/-- Memoryless first-order interval excess energy equals the sum of singleton excess energies. -/
theorem burstAtomExcess_memoryless_eq_sum_singletons {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ)
    {ℓ r : ℕ} (hℓr : ℓ ≤ r) (hr : r < n) :
    burstAtomExcess (firstOrderEnergy alpha 0) ℓ r =
      ∑ k ∈ Finset.Icc ℓ r, burstAtomExcess (firstOrderEnergy alpha 0) k k := by
  have h := burstAtomExcess_sub_sum_singletons_firstOrderEnergy alpha 0 hℓr hr
  have h0 : (∑ m ∈ Finset.Ioc ℓ r,
      if hm : 0 < m ∧ m < n then
        (0 : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) ⟨m - 1, by omega⟩ 1 1 +
          (0 : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) ⟨m - 1, by omega⟩ 0 0 -
          (0 : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) ⟨m - 1, by omega⟩ 0 1 -
          (0 : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) ⟨m - 1, by omega⟩ 1 0
      else 0) = 0 := Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp
  linarith

/-- Memoryless posterior models (`beta = 0`) are never burst-favoring on any interval `[ℓ, r]`. -/
theorem not_isBurstFavoring_memoryless {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ) (ℓ r : ℕ) :
    ¬ IsBurstFavoring (firstOrderEnergy alpha 0) ℓ r := by
  rw [isBurstFavoring_iff]; rintro ⟨hℓr, hr, hlt⟩
  linarith [burstAtomExcess_memoryless_eq_sum_singletons alpha hℓr.le hr]

/-- Stationary marginal distribution of the two-state binary Markov chain `(p01, p10)`. -/
def stationaryProb (p01 p10 : ℝ) (b : ZMod 2) : ℝ :=
  if b = 0 then p10 / (p01 + p10) else p01 / (p01 + p10)

/-- Definitional unfolding of `stationaryProb`. -/
lemma stationaryProb_def (p01 p10 : ℝ) (b : ZMod 2) :
    stationaryProb p01 p10 b =
      if b = 0 then p10 / (p01 + p10) else p01 / (p01 + p10) := by rfl

@[simp]
lemma stationaryProb_zero (p01 p10 : ℝ) : stationaryProb p01 p10 0 = p10 / (p01 + p10) := by
  simp [stationaryProb]

@[simp]
lemma stationaryProb_one (p01 p10 : ℝ) : stationaryProb p01 p10 1 = p01 / (p01 + p10) := by
  simp [stationaryProb]

/-- Transition kernel `P(Z_i = b | Z_{i-1} = a)` of the binary Markov noise process. -/
def markovTransProb (p01 p10 : ℝ) (a b : ZMod 2) : ℝ :=
  if a = 0 then (if b = 0 then 1 - p01 else p01) else (if b = 0 then p10 else 1 - p10)

/-- Definitional unfolding of `markovTransProb`. -/
lemma markovTransProb_def (p01 p10 : ℝ) (a b : ZMod 2) :
    markovTransProb p01 p10 a b =
      if a = 0 then (if b = 0 then 1 - p01 else p01)
      else (if b = 0 then p10 else 1 - p10) := by rfl

@[simp]
lemma markovTransProb_zero_zero (p01 p10 : ℝ) : markovTransProb p01 p10 0 0 = 1 - p01 := by
  simp [markovTransProb]

@[simp]
lemma markovTransProb_zero_one (p01 p10 : ℝ) : markovTransProb p01 p10 0 1 = p01 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [markovTransProb, h10]

@[simp]
lemma markovTransProb_one_zero (p01 p10 : ℝ) : markovTransProb p01 p10 1 0 = p10 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [markovTransProb, h10]

@[simp]
lemma markovTransProb_one_one (p01 p10 : ℝ) : markovTransProb p01 p10 1 1 = 1 - p10 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [markovTransProb, h10]

/-- Joint probability mass function of the length-`n` stationary binary Markov noise process. -/
def stationaryMarkovPMF {n : ℕ} (p01 p10 : ℝ) (z : Fin n → ZMod 2) : ℝ :=
  if h0 : 0 < n then
    stationaryProb p01 p10 (z ⟨0, h0⟩) *
      ∏ j : Fin (n - 1), markovTransProb p01 p10 (z ⟨j.1, by omega⟩) (z ⟨j.1 + 1, by omega⟩)
  else 1

/-- Definitional unfolding of `stationaryMarkovPMF`. -/
lemma stationaryMarkovPMF_def {n : ℕ} (p01 p10 : ℝ) (z : Fin n → ZMod 2) :
    stationaryMarkovPMF p01 p10 z =
      if h0 : 0 < n then
        stationaryProb p01 p10 (z ⟨0, h0⟩) *
          ∏ j : Fin (n - 1), markovTransProb p01 p10 (z ⟨j.1, by omega⟩) (z ⟨j.1 + 1, by omega⟩)
      else 1 := by rfl

@[simp]
lemma stationaryMarkovPMF_zero_len (p01 p10 : ℝ) (z : Fin 0 → ZMod 2) :
    stationaryMarkovPMF p01 p10 z = 1 := by
  simp [stationaryMarkovPMF]

/-- Unary negative log-probability potential placing `-log π_stat(z_0)` at coordinate `0`. -/
def markovAlpha {n : ℕ} (p01 p10 : ℝ) (i : Fin n) (b : ZMod 2) : ℝ :=
  if i.1 = 0 then -Real.log (stationaryProb p01 p10 b) else 0

/-- Definitional unfolding of `markovAlpha`. -/
lemma markovAlpha_def {n : ℕ} (p01 p10 : ℝ) :
    markovAlpha (n := n) p01 p10 =
      fun i b ↦ if i.1 = 0 then -Real.log (stationaryProb p01 p10 b) else 0 := by rfl

@[simp]
lemma markovAlpha_apply {n : ℕ} (p01 p10 : ℝ) (i : Fin n) (b : ZMod 2) :
    markovAlpha p01 p10 i b =
      if i.1 = 0 then -Real.log (stationaryProb p01 p10 b) else 0 := by rfl

/-- Pairwise negative log-transition potential `-log P(b | a)` of the binary Markov chain. -/
def markovBeta {n : ℕ} (p01 p10 : ℝ) (_ : Fin (n - 1)) (a b : ZMod 2) : ℝ :=
  -Real.log (markovTransProb p01 p10 a b)

/-- Definitional unfolding of `markovBeta`. -/
lemma markovBeta_def {n : ℕ} (p01 p10 : ℝ) :
    markovBeta (n := n) p01 p10 = fun _ a b ↦ -Real.log (markovTransProb p01 p10 a b) := by rfl

@[simp]
lemma markovBeta_apply {n : ℕ} (p01 p10 : ℝ) (j : Fin (n - 1)) (a b : ZMod 2) :
    markovBeta p01 p10 j a b = -Real.log (markovTransProb p01 p10 a b) := by rfl

/-- Exponentiating `-firstOrderEnergy (markovAlpha p01 p10) (markovBeta p01 p10)` recovers
`stationaryMarkovPMF p01 p10`. -/
theorem exp_neg_firstOrderEnergy_markov_eq_stationaryMarkovPMF {n : ℕ} {p01 p10 : ℝ}
    (hp01 : 0 < p01) (hp01' : p01 < 1) (hp10 : 0 < p10) (hp10' : p10 < 1)
    (z : Fin n → ZMod 2) :
    Real.exp (-firstOrderEnergy (markovAlpha p01 p10) (markovBeta p01 p10) z) =
      stationaryMarkovPMF p01 p10 z := by
  rw [stationaryMarkovPMF_def, firstOrderEnergy_def]
  by_cases h0 : 0 < n
  · simp only [h0, ↓reduceDIte]
    have hsum_alpha : (∑ i : Fin n, markovAlpha p01 p10 i (z i)) =
        -Real.log (stationaryProb p01 p10 (z ⟨0, h0⟩)) := by
      simp only [markovAlpha_apply, ← Finset.sum_filter]
      have hflt : (Finset.univ.filter fun i : Fin n ↦ i.1 = 0) = {⟨0, h0⟩} := by
        ext i; simp [Fin.ext_iff]
      rw [hflt, Finset.sum_singleton]
    have hspos : 0 < stationaryProb p01 p10 (z ⟨0, h0⟩) := by
      rw [stationaryProb_def]; split_ifs <;> positivity
    rw [hsum_alpha, neg_add, neg_neg, Real.exp_add, Real.exp_log hspos]; congr 1
    simp only [markovBeta_apply, Finset.sum_neg_distrib, neg_neg, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ Real.exp_log ?_
    rw [markovTransProb_def]; split_ifs <;> linarith
  · simp only [h0, ↓reduceDIte]
    obtain rfl : n = 0 := by omega
    simp

/-- The stationary binary Markov joint PMF sums to `1` over `{0, 1}^n`, so the induced
first-order energy has unit partition function and exact Gibbs posterior `stationaryMarkovPMF`. -/
theorem gibbsPosterior_markov_eq_stationaryMarkovPMF {n : ℕ} {p01 p10 : ℝ}
    (hp01 : 0 < p01) (hp01' : p01 < 1) (hp10 : 0 < p10) (hp10' : p10 < 1) :
    gibbsPosterior (firstOrderEnergy (markovAlpha (n := n) p01 p10) (markovBeta p01 p10)) =
      stationaryMarkovPMF p01 p10 := by
  have hZ : energyPartition
      (firstOrderEnergy (markovAlpha (n := n) p01 p10) (markovBeta p01 p10)) = 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [energyPartition_def]
      simp [exp_neg_firstOrderEnergy_markov_eq_stationaryMarkovPMF hp01 hp01' hp10 hp10']
    · have hfwd : ∀ (k : ℕ) (hk : k < n) (b : ZMod 2),
          forwardMass (markovAlpha (n := n) p01 p10) (markovBeta p01 p10) ⟨k, hk⟩ b =
            stationaryProb p01 p10 b := by
        intro k
        induction k with
        | zero =>
          intro hk b
          have hspos : 0 < stationaryProb p01 p10 b := by
            rw [stationaryProb_def]; split_ifs <;> positivity
          rw [forwardMass_zero, markovAlpha_apply]
          simp [Real.exp_log hspos]
        | succ k ih =>
          intro hk b
          rw [forwardMass_succ, markovAlpha_apply]
          simp only [Nat.succ_ne_zero, ↓reduceIte, neg_zero, Real.exp_zero, one_mul,
            sum_zmod2, ih (by omega)]
          have ht0 : 0 < markovTransProb p01 p10 0 b := by
            rw [markovTransProb_def]; split_ifs <;> linarith
          have ht1 : 0 < markovTransProb p01 p10 1 b := by
            rw [markovTransProb_def]; split_ifs <;> linarith
          rw [markovBeta_apply, markovBeta_apply, neg_neg, neg_neg,
            Real.exp_log ht0, Real.exp_log ht1]
          have hsum_pos : p01 + p10 ≠ 0 := by positivity
          rcases zmod2_eq_zero_or_one b with rfl | rfl <;> · simp; field_simp [hsum_pos]; ring
      rw [energyPartition_firstOrderEnergy_eq_forwardMass_add hn, hfwd, hfwd,
        stationaryProb_zero, stationaryProb_one, ← add_div, add_comm p10 p01,
        div_self (by positivity)]
  funext z
  rw [gibbsPosterior_def,
    exp_neg_firstOrderEnergy_markov_eq_stationaryMarkovPMF hp01 hp01' hp10 hp10', hZ, div_one]

/-- In the positive-correlation regime `p01 + p10 < 1` (`0 < p01`, `0 < p10`), the stationary
binary Markov posterior energy is strictly burst-favoring on every `[ℓ, r]` with `ℓ < r < n`. -/
theorem isBurstFavoring_markov_of_add_lt_one {n : ℕ} {p01 p10 : ℝ}
    (hp01 : 0 < p01) (hp10 : 0 < p10) (hcorr : p01 + p10 < 1)
    {ℓ r : ℕ} (hℓr : ℓ < r) (hr : r < n) :
    IsBurstFavoring
      (firstOrderEnergy (markovAlpha (n := n) p01 p10) (markovBeta p01 p10)) ℓ r := by
  rw [isBurstFavoring_iff]; refine ⟨hℓr, hr, ?_⟩
  have hdiff := burstAtomExcess_sub_sum_singletons_firstOrderEnergy
    (markovAlpha (n := n) p01 p10) (markovBeta p01 p10) hℓr.le hr
  have hneg : (∑ m ∈ Finset.Ioc ℓ r,
      if hm : 0 < m ∧ m < n then
        markovBeta (n := n) p01 p10 ⟨m - 1, by omega⟩ 1 1 +
          markovBeta (n := n) p01 p10 ⟨m - 1, by omega⟩ 0 0 -
          markovBeta (n := n) p01 p10 ⟨m - 1, by omega⟩ 0 1 -
          markovBeta (n := n) p01 p10 ⟨m - 1, by omega⟩ 1 0
      else 0) < 0 := by
    refine Finset.sum_neg (fun m hm ↦ ?_) ⟨ℓ + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    obtain ⟨_, _⟩ := Finset.mem_Ioc.mp hm
    have hm' : 0 < m ∧ m < n := ⟨by omega, by omega⟩
    have h01 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [hm', and_self, ↓reduceDIte, markovBeta_apply, markovTransProb_def, h01, ↓reduceIte]
    have hlog := Real.log_lt_log (mul_pos hp01 hp10)
      (by nlinarith : p01 * p10 < (1 - p01) * (1 - p10))
    rw [Real.log_mul hp01.ne' hp10.ne', Real.log_mul (by linarith) (by linarith)] at hlog
    linarith
  linarith

end BurstAtomDecomposition

/-! ### Approximate energy ordering and posterior-ratio distortion -/

section ApproxEnergyOrdering

/-- Concentration control set `T_n(δ) = {z ∈ {0, 1}^n : |-(1/n) log π(z) - h| ≤ δ}`. -/
def approxControlSet {n : ℕ} (pi : (Fin n → ZMod 2) → ℝ) (h δ : ℝ) :
    Finset (Fin n → ZMod 2) :=
  let _ := Classical.decPred fun z : Fin n → ZMod 2 ↦
    |-(1 / (n : ℝ)) * Real.log (pi z) - h| ≤ δ
  Finset.univ.filter fun z ↦ |-(1 / (n : ℝ)) * Real.log (pi z) - h| ≤ δ

/-- Definitional unfolding of `approxControlSet`. -/
lemma approxControlSet_def {n : ℕ} (pi : (Fin n → ZMod 2) → ℝ) (h δ : ℝ) :
    approxControlSet pi h δ =
      let _ := Classical.decPred fun z : Fin n → ZMod 2 ↦
        |-(1 / (n : ℝ)) * Real.log (pi z) - h| ≤ δ
      Finset.univ.filter fun z ↦ |-(1 / (n : ℝ)) * Real.log (pi z) - h| ≤ δ := by rfl

@[simp]
lemma mem_approxControlSet_iff {n : ℕ} (pi : (Fin n → ZMod 2) → ℝ) (h δ : ℝ)
    (z : Fin n → ZMod 2) :
    z ∈ approxControlSet pi h δ ↔ |-(1 / (n : ℝ)) * Real.log (pi z) - h| ≤ δ := by
  simp [approxControlSet_def]

/-- Total posterior mass `Π_n(δ) = ∑_{z ∈ T_n(δ)} π(z)` carried by `approxControlSet`. -/
def approxControlMass {n : ℕ} (pi : (Fin n → ZMod 2) → ℝ) (h δ : ℝ) : ℝ :=
  ∑ z ∈ approxControlSet pi h δ, pi z

/-- Definitional unfolding of `approxControlMass`. -/
lemma approxControlMass_def {n : ℕ} (pi : (Fin n → ZMod 2) → ℝ) (h δ : ℝ) :
    approxControlMass pi h δ = ∑ z ∈ approxControlSet pi h δ, pi z := by rfl

/-- For any normalized nonnegative posterior `π`, `approxControlMass` lies in `[0, 1]`. -/
theorem approxControlMass_bounds {n : ℕ} {pi : (Fin n → ZMod 2) → ℝ}
    (hnonneg : ∀ z, 0 ≤ pi z) (hsum : ∑ z : Fin n → ZMod 2, pi z = 1) (h δ : ℝ) :
    0 ≤ approxControlMass pi h δ ∧ approxControlMass pi h δ ≤ 1 := by
  rw [approxControlMass_def]
  exact ⟨Finset.sum_nonneg fun z _ ↦ hnonneg z,
    hsum ▸ Finset.sum_le_univ_sum_of_nonneg hnonneg⟩

/-- Exact log-odds ratio cancellation between target energy `E` and approximate energy `Ehat`. -/
theorem log_gibbsPosterior_ratio_div {n : ℕ} (E Ehat : (Fin n → ZMod 2) → ℝ)
    (u v : Fin n → ZMod 2) :
    Real.log ((gibbsPosterior E u / gibbsPosterior E v) /
        (gibbsPosterior Ehat u / gibbsPosterior Ehat v)) =
      (Ehat u - E u) - (Ehat v - E v) := by
  rw [gibbsPosterior_div_gibbsPosterior, gibbsPosterior_div_gibbsPosterior, ← Real.exp_sub]
  rw [show E v - E u - (Ehat v - Ehat u) = (Ehat u - E u) - (Ehat v - E v) by ring, Real.log_exp]

/-- Normalized energy error `≤ ξ` on `T` bounds normalized log-ratio distortion by `2 * ξ`. -/
theorem abs_div_log_gibbsPosterior_ratio_le {n : ℕ} (hn : 0 < n)
    {E Ehat : (Fin n → ZMod 2) → ℝ} {T : Finset (Fin n → ZMod 2)} {ξ : ℝ}
    (happrox : ∀ z ∈ T, (1 / (n : ℝ)) * |Ehat z - E z| ≤ ξ)
    {u v : Fin n → ZMod 2} (hu : u ∈ T) (hv : v ∈ T) :
    (1 / (n : ℝ)) *
        |Real.log ((gibbsPosterior E u / gibbsPosterior E v) /
          (gibbsPosterior Ehat u / gibbsPosterior Ehat v))| ≤ 2 * ξ := by
  rw [log_gibbsPosterior_ratio_div]
  calc
    (1 / (n : ℝ)) * |(Ehat u - E u) - (Ehat v - E v)|
        ≤ (1 / (n : ℝ)) * (|Ehat u - E u| + |Ehat v - E v|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    _ = (1 / (n : ℝ)) * |Ehat u - E u| + (1 / (n : ℝ)) * |Ehat v - E v| := by ring
    _ ≤ ξ + ξ := add_le_add (happrox u hu) (happrox v hv)
    _ = 2 * ξ := by ring

/-- Multiplicative posterior-ratio sandwich on `T` within `exp(±2 n ξ)`. -/
theorem gibbsPosterior_ratio_bounds {n : ℕ} (hn : 0 < n)
    {E Ehat : (Fin n → ZMod 2) → ℝ} {T : Finset (Fin n → ZMod 2)} {ξ : ℝ}
    (happrox : ∀ z ∈ T, (1 / (n : ℝ)) * |Ehat z - E z| ≤ ξ)
    {u v : Fin n → ZMod 2} (hu : u ∈ T) (hv : v ∈ T) :
    Real.exp (-2 * (n : ℝ) * ξ) * (gibbsPosterior Ehat u / gibbsPosterior Ehat v) ≤
        gibbsPosterior E u / gibbsPosterior E v ∧
      gibbsPosterior E u / gibbsPosterior E v ≤
        Real.exp (2 * (n : ℝ) * ξ) * (gibbsPosterior Ehat u / gibbsPosterior Ehat v) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog := abs_div_log_gibbsPosterior_ratio_le hn happrox hu hv
  rw [log_gibbsPosterior_ratio_div] at hlog
  have habs : |(Ehat u - E u) - (Ehat v - E v)| ≤ 2 * (n : ℝ) * ξ := by
    have hmul := mul_le_mul_of_nonneg_left hlog hn_pos.le
    have hcancel : (n : ℝ) * ((1 / (n : ℝ)) * |(Ehat u - E u) - (Ehat v - E v)|) =
        |(Ehat u - E u) - (Ehat v - E v)| := by field_simp [hn_pos.ne']
    linarith
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  have hratio : gibbsPosterior E u / gibbsPosterior E v =
      Real.exp ((Ehat u - E u) - (Ehat v - E v)) *
        (gibbsPosterior Ehat u / gibbsPosterior Ehat v) := by
    rw [gibbsPosterior_div_gibbsPosterior, gibbsPosterior_div_gibbsPosterior, ← Real.exp_add]
    congr 1; ring
  have hpos := (div_pos (gibbsPosterior_pos Ehat u) (gibbsPosterior_pos Ehat v)).le
  rw [hratio]
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hpos,
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hhi) hpos⟩

/-- Pairwise energy ordering on `T` holds under `Ehat` when `2 * n * ξ < E v - E u`. -/
theorem approx_energy_lt_of_gap {n : ℕ} (hn : 0 < n)
    {E Ehat : (Fin n → ZMod 2) → ℝ} {T : Finset (Fin n → ZMod 2)} {ξ : ℝ}
    (happrox : ∀ z ∈ T, (1 / (n : ℝ)) * |Ehat z - E z| ≤ ξ)
    {u v : Fin n → ZMod 2} (hu : u ∈ T) (hv : v ∈ T) (hgap : 2 * (n : ℝ) * ξ < E v - E u) :
    Ehat u < Ehat v := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbd : ∀ {z : Fin n → ZMod 2}, z ∈ T → |Ehat z - E z| ≤ (n : ℝ) * ξ := fun {z} hz ↦ by
    have hmul := mul_le_mul_of_nonneg_left (happrox z hz) hn_pos.le
    have hcancel : (n : ℝ) * ((1 / (n : ℝ)) * |Ehat z - E z|) = |Ehat z - E z| := by
      field_simp [hn_pos.ne']
    linarith
  linarith [(abs_le.mp (hbd hu)).2, (abs_le.mp (hbd hv)).1]

/-- Uniform normalized energy approximation `(1 / 2) * |Ehat(z) - E(z)| ≤ ξ` on all of `{0, 1}^2`
does not by itself preserve exact pairwise ordering when the energy gap is below `2 * n * ξ`. -/
theorem exists_approx_order_reversal_two {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ (E Ehat : (Fin 2 → ZMod 2) → ℝ) (u v : Fin 2 → ZMod 2),
      (∀ z : Fin 2 → ZMod 2, (1 / (2 : ℝ)) * |Ehat z - E z| ≤ ξ) ∧
        E u < E v ∧ Ehat v < Ehat u := by
  have hne : (fun _ : Fin 2 ↦ (1 : ZMod 2)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  refine ⟨fun z ↦ if z = 0 then 0 else ξ, fun z ↦ if z = 0 then 2 * ξ else -ξ,
    0, fun _ ↦ 1, fun z ↦ ?_, by simp [hne, hξ], by simp [hne]; linarith⟩
  by_cases hz : z = 0
  · simp [hz, abs_of_pos (by positivity : 0 < 2 * ξ)]
  · simp only [hz, ↓reduceIte]
    rw [show -ξ - ξ = -(2 * ξ) by ring, abs_neg, abs_of_pos (by positivity : 0 < 2 * ξ)]
    linarith

end ApproxEnergyOrdering

end Papers.arxiv_2608_04068
