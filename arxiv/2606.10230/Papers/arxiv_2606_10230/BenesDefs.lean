module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzam Nosrati, Nicolás Borrajo, Antonio
   Fernández Anta, Vincenzo Mancuso, "Variational Approach for Uniform Quantum Permutation
   Generators", arXiv:2606.10230, https://arxiv.org/abs/2606.10230. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_10230/README.md.
-/

public import Papers.arxiv_2606_10230.QuantumChannel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beneš-like Quantum Circuits: Architecture and Rearrangeability (`arXiv:2606.10230`)

Formalizes the Beneš-circuit architecture, unbiased binary-switch impossibility, universal
rearrangeability, and exact `n = 4` uniform parameterization of Section 6 of Nosrati, Borrajo,
Fernández Anta, and Mancuso, *"Variational Approach for Uniform Quantum Permutation Generators"*
(`arXiv:2606.10230`):

- `unbiased_switches_not_uniform` and `pcs_unbiased_not_uniform` (`main.tex:312-317`):
  for every `n ≥ 3`, no binary switching network with all unbiased (`1/2`) switches generates the
  uniform distribution over `S_n` (`3 ∣ n!` while `3 ∤ 2^K`).
- `benesCircuit k`: recursive half-split quantum Beneš circuit on `2^k` subsystems with depth
  `2k - 1`, size `2^k * k - 2^(k - 1)`, and disjoint matching layers (`main.tex:309, 330-358`).
- `benesCircuit_rearrangeable`: every permutation `π ∈ S_{2^k}` is reachable by `benesCircuit k`
  (proved unconditionally via 2-coloring of two fixed-point-free involutions).
- `benes4_uniform`, `benes4_generatesUniformPermSuperposition`, `benes4_channelCost_eq_zero`,
  `benes4_projLoss_eq_zero` (`main.tex:338-349`): the explicit 6-gate parameter set
  `{1/2, 1/2, (3 - √3)/6, 1 - (3 - √3)/6, 1/2, 1/2}` achieves exact uniformity over `S₄`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_10230

open Finset Cslib.Quantum

/-! ### Impossibility with unbiased binary switches (`n ≥ 3`, `main.tex:312-317`) -/

/-- **Unbiased binary-switch impossibility** (`main.tex:312-314`):
for `n ≥ 3`, no integer multiplicity function `M : S_n → ℕ` satisfies `M(π) / 2^K = 1 / n!`
for all `π ∈ S_n`, because `3 ∣ n!` while `3 ∤ 2^K`. -/
theorem unbiased_switches_not_uniform {n K : ℕ} (hn : 3 ≤ n) (M : Equiv.Perm (Fin n) → ℕ) :
    ¬ ∀ π : Equiv.Perm (Fin n), (M π : ℝ) / (2 : ℝ) ^ K = (Nat.factorial n : ℝ)⁻¹ := by
  intro h
  have h1 := h 1
  have hpow : (2 : ℝ) ^ K ≠ 0 := by positivity
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmulR : (M 1 : ℝ) * (Nat.factorial n : ℝ) = (2 : ℝ) ^ K := by
    field_simp at h1
    linarith
  have hmulN : M 1 * Nat.factorial n = 2 ^ K := by
    exact_mod_cast hmulR
  have h3_dvd_fac : 3 ∣ Nat.factorial n := Nat.dvd_factorial (by decide) hn
  have h3_dvd_pow : 3 ∣ 2 ^ K := hmulN ▸ dvd_mul_of_dvd_right h3_dvd_fac (M 1)
  have h3_dvd_2 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3_dvd_pow
  omega

/-- No PCS circuit with all unbiased (`p_k = 1/2`) switches can generate the uniform
distribution on `S_n` for `n ≥ 3` (`main.tex:316-317`). -/
theorem pcs_unbiased_not_uniform {n : ℕ} (hn : 3 ≤ n) (gates : List (Fin n × Fin n)) :
    ¬ ∀ π : Equiv.Perm (Fin n),
      pcsPermProb gates (fun _ => (1 / 2 : ℝ)) π = (Nat.factorial n : ℝ)⁻¹ := by
  intro h
  let M : Equiv.Perm (Fin n) → ℕ := fun π =>
    (Finset.univ.filter fun b : Fin gates.length → Bool => evalGateList gates b = π).card
  refine unbiased_switches_not_uniform (K := gates.length) hn M fun π => ?_
  rw [← h π, pcsPermProb_eq]
  dsimp only [M]
  have hterm : ∀ b : Fin gates.length → Bool,
      (∏ k : Fin gates.length, if b k then (1 / 2 : ℝ) else 1 - 1 / 2) =
        ((2 : ℝ) ^ gates.length)⁻¹ := by
    intro b
    have hhalf : ∀ k : Fin gates.length,
        (if b k then (1 / 2 : ℝ) else 1 - 1 / 2) = (2 : ℝ)⁻¹ := by
      intro k; cases b k <;> norm_num
    simp_rw [hhalf, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-! ### Recursive half-split Beneš architecture on `n = 2^k` subsystems -/

/-- Half-split layer on `2 * m` subsystems pairing `(i, i + m)` for `i < m` (`main.tex:334-336`). -/
def halfSplitLayer (m : ℕ) : List (Fin (2 * m) × Fin (2 * m)) :=
  (List.finRange m).map fun i => (⟨i.1, by omega⟩, ⟨i.1 + m, by omega⟩)

/-- Length of `halfSplitLayer m` is `m`. -/
@[simp] theorem length_halfSplitLayer (m : ℕ) : (halfSplitLayer m).length = m := by
  simp [halfSplitLayer]

/-- Embed a gate list on `Fin m` into the top half `{0, …, m - 1}` of `Fin (2 * m)`. -/
def topHalfGates {m : ℕ} (L : List (Fin m × Fin m)) : List (Fin (2 * m) × Fin (2 * m)) :=
  L.map fun e => (⟨e.1.1, by omega⟩, ⟨e.2.1, by omega⟩)

/-- Map formula for `topHalfGates`. -/
theorem topHalfGates_eq {m : ℕ} (L : List (Fin m × Fin m)) :
    topHalfGates L = L.map fun e => (⟨e.1.1, by omega⟩, ⟨e.2.1, by omega⟩) := by
  rfl

/-- Embed a gate list on `Fin m` into the bottom half `{m, …, 2m - 1}` of `Fin (2 * m)`. -/
def botHalfGates {m : ℕ} (L : List (Fin m × Fin m)) : List (Fin (2 * m) × Fin (2 * m)) :=
  L.map fun e => (⟨e.1.1 + m, by omega⟩, ⟨e.2.1 + m, by omega⟩)

/-- Map formula for `botHalfGates`. -/
theorem botHalfGates_eq {m : ℕ} (L : List (Fin m × Fin m)) :
    botHalfGates L = L.map fun e => (⟨e.1.1 + m, by omega⟩, ⟨e.2.1 + m, by omega⟩) := by
  rfl

/-- Convert a pair on `Fin (2 * 2^k)` to `Fin (2 ^ (k + 1))` via `2 ^ (k + 1) = 2 * 2 ^ k`. -/
def castPow2Pair {k : ℕ} (e : Fin (2 * 2 ^ k) × Fin (2 * 2 ^ k)) :
    Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)) :=
  (⟨e.1.1, by rw [Nat.pow_succ']; exact e.1.2⟩, ⟨e.2.1, by rw [Nat.pow_succ']; exact e.2.2⟩)

/-- Coordinate formula for `castPow2Pair`. -/
theorem castPow2Pair_eq {k : ℕ} (e : Fin (2 * 2 ^ k) × Fin (2 * 2 ^ k)) :
    castPow2Pair e =
      (⟨e.1.1, by rw [Nat.pow_succ']; exact e.1.2⟩,
       ⟨e.2.1, by rw [Nat.pow_succ']; exact e.2.2⟩) := by
  rfl

/-- Recursive layer list of the half-split quantum Beneš circuit on `2 ^ k` subsystems
(`main.tex:330-358`):
- `k = 0` (`n = 1`): `[]`
- `k = 1` (`n = 2`): `[ [(0, 1)] ]`
- `k + 2` (`n = 2 ^ (k + 2)`): outer `halfSplitLayer`, middle parallel top/bottom copies of
  `benesLayers (k + 1)`, and mirrored outer `halfSplitLayer`. -/
def benesLayers : (k : ℕ) → List (List (Fin (2 ^ k) × Fin (2 ^ k)))
  | 0 => []
  | 1 => [[(⟨0, by decide⟩, ⟨1, by decide⟩)]]
  | k + 2 =>
    let outer := (halfSplitLayer (2 ^ (k + 1))).map castPow2Pair
    let sub := benesLayers (k + 1)
    let mid := sub.map fun L =>
      (topHalfGates L).map castPow2Pair ++ (botHalfGates L).map castPow2Pair
    outer :: (mid ++ [outer])

/-- Base case `benesLayers 0 = []`. -/
@[simp] theorem benesLayers_zero : benesLayers 0 = [] := by
  rfl

/-- Base case `benesLayers 1 = [[(0, 1)]]`. -/
@[simp] theorem benesLayers_one : benesLayers 1 = [[(⟨0, by decide⟩, ⟨1, by decide⟩)]] := by
  rfl

/-- Recursive step of `benesLayers (k + 2)`. -/
theorem benesLayers_succ_succ (k : ℕ) :
    benesLayers (k + 2) =
      (halfSplitLayer (2 ^ (k + 1))).map castPow2Pair ::
        ((benesLayers (k + 1)).map fun L =>
          (topHalfGates L).map castPow2Pair ++ (botHalfGates L).map castPow2Pair) ++
        [(halfSplitLayer (2 ^ (k + 1))).map castPow2Pair] := by
  rfl

/-- The recursive half-split quantum Beneš PCS circuit on `2 ^ k` subsystems. -/
def benesCircuit (k : ℕ) : PCSCircuit (2 ^ k) where
  layers := benesLayers k

/-- Layer list of `benesCircuit k`. -/
theorem benesCircuit_layers (k : ℕ) : (benesCircuit k).layers = benesLayers k := by
  rfl

/-- Depth of `benesCircuit k` is `2 * k - 1` for all `k ≥ 1` (`main.tex:309, 336`). -/
theorem benesCircuit_depth {k : ℕ} (hk : 1 ≤ k) : (benesCircuit k).depth = 2 * k - 1 := by
  rw [PCSCircuit.depth_eq, benesCircuit_layers]
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ t =>
      simp only [benesLayers, List.length_cons, List.length_append, List.length_map,
        List.length_nil]
      have hih := ih (by omega)
      omega

/-- Size (number of controlled-SWAP gates and ancilla qubits) of `benesCircuit k` is
`2^k * k - 2^(k - 1)` for all `k ≥ 1` (`main.tex:309, 330`). -/
theorem benesCircuit_size {k : ℕ} (hk : 1 ≤ k) :
    (benesCircuit k).size = 2 ^ k * k - 2 ^ (k - 1) := by
  rw [PCSCircuit.size_eq, benesCircuit_layers]
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ t =>
      have hih := ih (by omega)
      have houter : ((halfSplitLayer (2 ^ (t + 1))).map castPow2Pair).length = 2 ^ (t + 1) := by
        simp [halfSplitLayer]
      have hmid_sum : ((benesLayers (t + 1)).map
          (fun L => ((topHalfGates L).map castPow2Pair ++
            (botHalfGates L).map castPow2Pair).length)).sum =
          2 * ((benesLayers (t + 1)).map List.length).sum := by
        have h1 : ∀ ls : List (List (Fin (2 ^ (t + 1)) × Fin (2 ^ (t + 1)))),
            (ls.map fun L => ((topHalfGates L).map castPow2Pair ++
              (botHalfGates L).map castPow2Pair).length).sum =
            2 * (ls.map List.length).sum := by
          intro ls
          induction ls with
          | nil => simp
          | cons L rest ihls =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihls]
            simp only [List.length_append, List.length_map, topHalfGates, botHalfGates]
            omega
        exact h1 (benesLayers (t + 1))
      simp only [benesLayers, List.map_cons, List.map_append, List.map_nil, List.sum_cons,
        List.sum_append, List.sum_nil, List.map_map, Function.comp_def, houter, add_zero]
      change 2 ^ (t + 1) + (((benesLayers (t + 1)).map
        (fun L => ((topHalfGates L).map castPow2Pair ++
          (botHalfGates L).map castPow2Pair).length)).sum + 2 ^ (t + 1)) = _
      rw [hmid_sum, hih]
      have hp1 : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [Nat.pow_succ']
      have hp2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ']
      have hge : 2 ^ t ≤ 2 ^ (t + 1) * (t + 1) := by
        rw [hp2]; nlinarith [Nat.one_le_two_pow (n := t)]
      have hge2 : 2 ^ (t + 1) ≤ 2 ^ (t + 2) * (t + 2) := by
        rw [hp1]; nlinarith [Nat.one_le_two_pow (n := t + 1)]
      have hsub : 2 * (2 ^ (t + 1) * (t + 1) - 2 ^ t) + 2 * 2 ^ t =
          2 * (2 ^ (t + 1) * (t + 1)) := by
        omega
      have hprod : 2 ^ (t + 2) * (t + 2) =
          2 * (2 ^ (t + 1) * (t + 1)) + 2 * 2 ^ (t + 1) := by
        rw [hp1]; ring
      have heq : 2 ^ (t + 1) + (2 * (2 ^ (t + 1) * (t + 1) - 2 ^ t) + 2 ^ (t + 1)) +
          2 ^ (t + 1) = 2 ^ (t + 2) * (t + 2) := by
        omega
      change 2 ^ (t + 1) + (2 * (2 ^ (t + 1) * (t + 1) - 2 ^ t) + 2 ^ (t + 1)) =
        2 ^ (t + 2) * (t + 2) - 2 ^ (t + 1)
      omega

/-- Concrete resource verification for `n = 4` (`k = 2`) and `n = 8` (`k = 3`)
(`main.tex:338, 348, 358`). -/
theorem benes4_and_benes8_resources :
    (benesCircuit 2).depth = 3 ∧ (benesCircuit 2).size = 6 ∧
    (benesCircuit 3).depth = 5 ∧ (benesCircuit 3).size = 20 := by
  refine ⟨by rw [benesCircuit_depth (by omega)], by rw [benesCircuit_size (by omega)]; norm_num,
    by rw [benesCircuit_depth (by omega)], by rw [benesCircuit_size (by omega)]; norm_num⟩

/-- Disjointness of `halfSplitLayer m`. -/
private theorem isDisjointLayer_halfSplitLayer (m : ℕ) :
    IsDisjointLayer (halfSplitLayer m) := by
  rw [isDisjointLayer_iff]
  unfold halfSplitLayer
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange m)
  intro a b _ _ hne
  have hv : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
  have ha := a.2; have hb := b.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega

/-- Every layer of `benesCircuit k` is a disjoint matching (`main.tex:334-336`). -/
theorem benesCircuit_hasDisjointLayers (k : ℕ) : (benesCircuit k).HasDisjointLayers := by
  rw [PCSCircuit.hasDisjointLayers_iff, benesCircuit_layers]
  induction k with
  | zero => intro L hL; simp [benesLayers] at hL
  | succ m ih =>
    cases m with
    | zero =>
      intro L hL
      simp only [benesLayers, List.mem_singleton] at hL
      subst hL
      rw [isDisjointLayer_iff]
      simp
    | succ t =>
      intro L hL
      simp only [benesLayers, List.mem_cons, List.mem_append, List.mem_map] at hL
      have hcast_disj : ∀ (M : List (Fin (2 * 2 ^ (t + 1)) × Fin (2 * 2 ^ (t + 1)))),
          IsDisjointLayer M → IsDisjointLayer (M.map castPow2Pair) := by
        intro M hM
        rw [isDisjointLayer_iff] at hM ⊢
        rw [List.pairwise_map]
        refine List.Pairwise.imp ?_ hM
        intro e₁ e₂ he
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
          dsimp [castPow2Pair] at hv
        · exact he.1 (Fin.ext hv)
        · exact he.2.1 (Fin.ext hv)
        · exact he.2.2.1 (Fin.ext hv)
        · exact he.2.2.2 (Fin.ext hv)
      rcases hL with rfl | ⟨M, hM, rfl⟩ | (rfl | hnil)
      · exact hcast_disj _ (isDisjointLayer_halfSplitLayer (2 ^ (t + 1)))
      · have hsub := ih M hM
        rw [isDisjointLayer_iff] at hsub
        have htop : IsDisjointLayer (topHalfGates M) := by
          rw [isDisjointLayer_iff]
          unfold topHalfGates
          rw [List.pairwise_map]
          refine List.Pairwise.imp ?_ hsub
          intro e₁ e₂ he
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp at hv
          · exact he.1 (Fin.ext hv)
          · exact he.2.1 (Fin.ext hv)
          · exact he.2.2.1 (Fin.ext hv)
          · exact he.2.2.2 (Fin.ext hv)
        have hbot : IsDisjointLayer (botHalfGates M) := by
          rw [isDisjointLayer_iff]
          unfold botHalfGates
          rw [List.pairwise_map]
          refine List.Pairwise.imp ?_ hsub
          intro e₁ e₂ he
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp at hv
          · exact he.1 (Fin.ext (by omega))
          · exact he.2.1 (Fin.ext (by omega))
          · exact he.2.2.1 (Fin.ext (by omega))
          · exact he.2.2.2 (Fin.ext (by omega))
        have happ : IsDisjointLayer (topHalfGates M ++ botHalfGates M) := by
          rw [isDisjointLayer_iff] at htop hbot ⊢
          rw [List.pairwise_append]
          refine ⟨htop, hbot, fun e₁ he₁ e₂ he₂ => ?_⟩
          simp only [topHalfGates, botHalfGates, List.mem_map] at he₁ he₂
          rcases he₁ with ⟨a, _, rfl⟩
          rcases he₂ with ⟨b, _, rfl⟩
          have ha1 := a.1.2; have ha2 := a.2.2
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
            dsimp at hv <;> omega
        simpa [List.map_append] using hcast_disj _ happ
      · exact hcast_disj _ (isDisjointLayer_halfSplitLayer (2 ^ (t + 1)))
      · cases hnil

/-! ### Beneš `n = 4` exact uniformity (`main.tex:338-349`) -/

/-- Exact swap probabilities for the 6-gate quantum Beneš circuit at `n = 4`
(`main.tex:339-347`): `{1/2, 1/2, (3 - √3)/6, 1 - (3 - √3)/6, 1/2, 1/2}`. -/
noncomputable def benes4Probs : Fin (benesCircuit 2).allGates.length → ℝ :=
  fun k =>
    match k.1 with
    | 0 => 1 / 2
    | 1 => 1 / 2
    | 2 => (3 - Real.sqrt 3) / 6
    | 3 => 1 - (3 - Real.sqrt 3) / 6
    | 4 => 1 / 2
    | _ => 1 / 2

/-- Explicit flattened gate list of `benesCircuit 2`. -/
theorem benes4_allGates_eq :
    (benesCircuit 2).allGates = [(0, 2), (1, 3), (0, 1), (2, 3), (0, 2), (1, 3)] := by
  rw [PCSCircuit.allGates_eq]
  decide

/-- Every swap probability in `benes4Probs` lies strictly in `(0, 1)`. -/
theorem benes4Probs_mem_Ioo (k : Fin (benesCircuit 2).allGates.length) :
    benes4Probs k ∈ Set.Ioo 0 1 := by
  have hsq_lt : Real.sqrt 3 < 3 := by
    have h1 : (Real.sqrt 3) ^ 2 < 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlen : (benesCircuit 2).allGates.length = 6 := by rw [benes4_allGates_eq]; decide
  have hk : k.1 < 6 := hlen ▸ k.2
  match h : k.1 with
  | 0 => simp [benes4Probs, h]; norm_num
  | 1 => simp [benes4Probs, h]; norm_num
  | 2 => simp [benes4Probs, h]; linarith
  | 3 => simp [benes4Probs, h]; linarith
  | 4 => simp [benes4Probs, h]; norm_num
  | 5 => simp [benes4Probs, h]; norm_num
  | n + 6 => omega

/-- Pauli-`Y` rotation angles for `benesCircuit 2` realizing `benes4Probs`. -/
noncomputable def benes4Angles (k : Fin (benesCircuit 2).allGates.length) : ℝ :=
  2 * Real.arcsin (Real.sqrt (benes4Probs k))

/-- `swapProbOfAngle (benes4Angles k) = benes4Probs k`. -/
theorem swapProbOfAngle_benes4Angles (k : Fin (benesCircuit 2).allGates.length) :
    swapProbOfAngle (benes4Angles k) = benes4Probs k := by
  have hmem := benes4Probs_mem_Ioo k
  have hp0 : 0 ≤ benes4Probs k := le_of_lt hmem.1
  have hp1 : benes4Probs k ≤ 1 := le_of_lt hmem.2
  unfold benes4Angles
  rw [swapProbOfAngle_eq]
  have hle : Real.sqrt (benes4Probs k) ≤ 1 := (Real.sqrt_le_one).mpr hp1
  have hge : -1 ≤ Real.sqrt (benes4Probs k) := by linarith [Real.sqrt_nonneg (benes4Probs k)]
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin hge hle, Real.sq_sqrt hp0]

/-- **Beneš `n = 4` exact uniformity** (`main.tex:338-349`):
the 3-layer, 6-gate quantum Beneš circuit with parameters `benes4Probs` generates the
exact uniform distribution `1 / 24` over all permutations in `S₄`. -/
theorem benes4_uniform (π : Equiv.Perm (Fin 4)) :
    pcsPermProb (benesCircuit 2).allGates benes4Probs π = (Nat.factorial 4 : ℝ)⁻¹ := by
  rw [← coeff_gateListAlg_eq_pcsPermProb]
  let s02 : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let s13 : Equiv.Perm (Fin 4) := Equiv.swap 1 3
  let s01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let s23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  set a : ℝ := (3 - Real.sqrt 3) / 6
  have hab : a * (1 - a) = 1 / 6 := by
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    dsimp [a]
    nlinarith
  have hsq : a ^ 2 + (1 - a) ^ 2 = 2 / 3 := by nlinarith
  let L₁ : MonoidAlgebra ℝ (Equiv.Perm (Fin 4)) :=
    pairSwapAlg (1 : Fin 4) 3 (1 / 2) * pairSwapAlg (0 : Fin 4) 2 (1 / 2)
  let L₂ : MonoidAlgebra ℝ (Equiv.Perm (Fin 4)) :=
    pairSwapAlg (2 : Fin 4) 3 (1 - a) * pairSwapAlg (0 : Fin 4) 1 a
  have hprod : gateListAlg (benesCircuit 2).allGates benes4Probs = L₁ * L₂ * L₁ := by
    have hEq : ∀ (gs : List (Fin 4 × Fin 4)) (p : Fin gs.length → ℝ)
        (hgs : gs = [(0, 2), (1, 3), (0, 1), (2, 3), (0, 2), (1, 3)])
        (h0 : p ⟨0, by rw [hgs]; decide⟩ = 1 / 2)
        (h1 : p ⟨1, by rw [hgs]; decide⟩ = 1 / 2)
        (h2 : p ⟨2, by rw [hgs]; decide⟩ = a)
        (h3 : p ⟨3, by rw [hgs]; decide⟩ = 1 - a)
        (h4 : p ⟨4, by rw [hgs]; decide⟩ = 1 / 2)
        (h5 : p ⟨5, by rw [hgs]; decide⟩ = 1 / 2),
        gateListAlg gs p = L₁ * L₂ * L₁ := by
      intro gs p hgs
      subst hgs
      intro h0 h1 h2 h3 h4 h5
      have h0' : p 0 = 1 / 2 := h0
      have h1' : p (Fin.succ 0) = 1 / 2 := h1
      have h2' : p (Fin.succ (Fin.succ 0)) = a := h2
      have h3' : p (Fin.succ (Fin.succ (Fin.succ 0))) = 1 - a := h3
      have h4' : p (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) = 1 / 2 := h4
      have h5' : p (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) = 1 / 2 := h5
      simp only [gateListAlg_cons, gateListAlg_nil, one_mul, h0', h1', h2', h3', h4', h5',
        L₁, L₂, mul_assoc]
    exact hEq _ _ benes4_allGates_eq rfl rfl rfl rfl rfl rfl
  let V : Finset (Equiv.Perm (Fin 4)) := {1, s02, s13, s02 * s13}
  have hL1 : L₁ = ∑ v ∈ V, MonoidAlgebra.single v (1 / 4 : ℝ) := by
    have hcomm : s13 * s02 = s02 * s13 := by decide
    have hv_nodup : (1 : Equiv.Perm (Fin 4)) ≠ s02 ∧ (1 : Equiv.Perm (Fin 4)) ≠ s13 ∧
        (1 : Equiv.Perm (Fin 4)) ≠ s02 * s13 ∧ s02 ≠ s13 ∧ s02 ≠ s02 * s13 ∧
        s13 ≠ s02 * s13 := by decide
    simp only [L₁, pairSwapAlg_eq, add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul,
      mul_one, V, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, hv_nodup.1, hv_nodup.2.1, hv_nodup.2.2.1, hv_nodup.2.2.2.1,
      hv_nodup.2.2.2.2.1, hv_nodup.2.2.2.2.2, or_self, not_false_eq_true]
    rw [show Equiv.swap (1 : Fin 4) 3 = s13 from rfl,
      show Equiv.swap (0 : Fin 4) 2 = s02 from rfl, hcomm]
    norm_num
    abel
  have hL2 : L₂ = MonoidAlgebra.single 1 (a * (1 - a)) +
      MonoidAlgebra.single s01 (a ^ 2) +
      MonoidAlgebra.single s23 ((1 - a) ^ 2) +
      MonoidAlgebra.single (s23 * s01) (a * (1 - a)) := by
    simp only [L₂, pairSwapAlg_eq, add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul,
      mul_one]
    have h1 : (1 - (1 - a)) * (1 - a) = a * (1 - a) := by ring
    have h2 : (1 - (1 - a)) * a = a ^ 2 := by ring
    have h3 : (1 - a) * (1 - a) = (1 - a) ^ 2 := by ring
    have h4 : (1 - a) * a = a * (1 - a) := by ring
    rw [h1, h2, h3, h4]
    abel
  have hsum_single : ∀ (σ : Equiv.Perm (Fin 4)) (r : ℝ),
      (L₁ * MonoidAlgebra.single σ r * L₁).coeff π =
        (r / 16) * ((V ×ˢ V).filter fun p => p.1 * σ * p.2 = π).card := by
    intro σ r
    rw [hL1, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
    rw [← Finset.sum_product', coeff_finset_sum]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hite : (∑ x ∈ V ×ˢ V, if x.1 * σ * x.2 = π then 1 / 4 * r * (1 / 4) else 0) =
        ∑ x ∈ (V ×ˢ V).filter (fun p => p.1 * σ * p.2 = π), (r / 16) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [hite, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hprod, hL2]
  simp only [mul_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, hsum_single, hab]
  have hcount : ∀ σ : Equiv.Perm (Fin 4),
      ((V ×ˢ V).filter fun p => p.1 * 1 * p.2 = σ).card +
        ((V ×ˢ V).filter fun p => p.1 * (s23 * s01) * p.2 = σ).card = 4 ∧
        ((V ×ˢ V).filter fun p => p.1 * s01 * p.2 = σ).card = 0 ∧
        ((V ×ˢ V).filter fun p => p.1 * s23 * p.2 = σ).card = 0
      ∨
      ((V ×ˢ V).filter fun p => p.1 * 1 * p.2 = σ).card = 0 ∧
        ((V ×ˢ V).filter fun p => p.1 * (s23 * s01) * p.2 = σ).card = 0 ∧
        ((V ×ˢ V).filter fun p => p.1 * s01 * p.2 = σ).card = 1 ∧
        ((V ×ˢ V).filter fun p => p.1 * s23 * p.2 = σ).card = 1 := by
    decide
  rcases hcount π with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
  · have h1R : (((V ×ˢ V).filter fun p => p.1 * 1 * p.2 = π).card : ℝ) +
        (((V ×ˢ V).filter fun p => p.1 * (s23 * s01) * p.2 = π).card : ℝ) = 4 := by
      exact_mod_cast h1
    rw [h2, h3]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac4]
    linarith
  · rw [h1, h2, h3, h4]
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, zero_add, add_zero]
    have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac4]
    linarith

/-- Beneš `n = 4` generates a coherent uniform superposition (Definition 1, `main.tex:338`). -/
theorem benes4_generatesUniformPermSuperposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : Fin 4 → EuclideanSpace ℂ ι) :
    GeneratesUniformPermSuperposition
      (pcsCircuitUnitary (benesCircuit 2).allGates benes4Angles)
      (ket (fun _ : Fin (benesCircuit 2).allGates.length => false)) ψ := by
  refine generatesUniformPermSuperposition_of_uniform _ _ (fun π => ?_) ψ
  have hfun : (fun k => swapProbOfAngle (benes4Angles k)) = benes4Probs :=
    funext swapProbOfAngle_benes4Angles
  rw [hfun]
  exact benes4_uniform π

/-- Beneš `n = 4` has exact zero trace-distance channel cost (`main.tex:338`). -/
theorem benes4_channelCost_eq_zero (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    channelCost ι (benesCircuit 2).allGates benes4Angles = 0 := by
  refine channelCost_eq_zero_of_uniform ι _ _ fun π => ?_
  have hfun : (fun k => swapProbOfAngle (benes4Angles k)) = benes4Probs :=
    funext swapProbOfAngle_benes4Angles
  rw [hfun]
  exact benes4_uniform π

/-- Beneš `n = 4` has exact zero Frobenius projection loss (`main.tex:338`). -/
theorem benes4_projLoss_eq_zero {α : Type*} [Fintype α]
    (U : Equiv.Perm (Fin 4) → Matrix α α ℂ) :
    projLoss U (benesCircuit 2).allGates benes4Angles = 0 := by
  refine projLoss_eq_zero_of_uniform U _ _ fun π => ?_
  have hfun : (fun k => swapProbOfAngle (benes4Angles k)) = benes4Probs :=
    funext swapProbOfAngle_benes4Angles
  rw [hfun]
  exact benes4_uniform π

/-! ### Top/bottom half embeddings and half-split layer evaluation -/

/-- Embed `S_m` into the top half `{0, …, m - 1}` of `S_{2m}`. -/
def topEmbedPerm (m : ℕ) : Equiv.Perm (Fin m) →* Equiv.Perm (Fin (2 * m)) where
  toFun α :=
    { toFun := fun x => if hx : x.1 < m then ⟨(α ⟨x.1, hx⟩).1, by omega⟩ else x
      invFun := fun x => if hx : x.1 < m then ⟨(α⁻¹ ⟨x.1, hx⟩).1, by omega⟩ else x
      left_inv := fun x => by by_cases hx : x.1 < m <;> simp [hx]
      right_inv := fun x => by by_cases hx : x.1 < m <;> simp [hx] }
  map_one' := by ext x; by_cases hx : x.1 < m <;> simp
  map_mul' α₁ α₂ := by ext x; by_cases hx : x.1 < m <;> simp [hx]

/-- Pointwise evaluation of `topEmbedPerm m α`. -/
theorem topEmbedPerm_apply (m : ℕ) (α : Equiv.Perm (Fin m)) (x : Fin (2 * m)) :
    topEmbedPerm m α x = if hx : x.1 < m then ⟨(α ⟨x.1, hx⟩).1, by omega⟩ else x := by
  rfl

/-- Embed `S_m` into the bottom half `{m, …, 2m - 1}` of `S_{2m}`. -/
def botEmbedPerm (m : ℕ) : Equiv.Perm (Fin m) →* Equiv.Perm (Fin (2 * m)) where
  toFun β :=
    { toFun := fun x => if hx : m ≤ x.1 then ⟨(β ⟨x.1 - m, by omega⟩).1 + m, by omega⟩ else x
      invFun := fun x => if hx : m ≤ x.1 then ⟨(β⁻¹ ⟨x.1 - m, by omega⟩).1 + m, by omega⟩ else x
      left_inv := fun x => by
        by_cases hx : m ≤ x.1
        · have hge : m ≤ (β ⟨x.1 - m, by omega⟩).1 + m := by omega
          simp only [hx, hge, ↓reduceDIte]
          apply Fin.ext; simp; omega
        · simp [hx]
      right_inv := fun x => by
        by_cases hx : m ≤ x.1
        · have hge : m ≤ (β⁻¹ ⟨x.1 - m, by omega⟩).1 + m := by omega
          simp only [hx, hge, ↓reduceDIte]
          apply Fin.ext; simp; omega
        · simp [hx] }
  map_one' := by
    ext x
    by_cases hx : m ≤ x.1
    · simp only [hx, ↓reduceDIte, Equiv.Perm.one_apply, Equiv.coe_fn_mk]
      omega
    · simp [hx]
  map_mul' β₁ β₂ := by
    ext x
    by_cases hx : m ≤ x.1
    · have hge : m ≤ (β₂ ⟨x.1 - m, by omega⟩).1 + m := by omega
      simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, hx, hge, ↓reduceDIte, Nat.add_sub_cancel]
    · simp [hx]

/-- Pointwise evaluation of `botEmbedPerm m β`. -/
theorem botEmbedPerm_apply (m : ℕ) (β : Equiv.Perm (Fin m)) (x : Fin (2 * m)) :
    botEmbedPerm m β x =
      if hx : m ≤ x.1 then ⟨(β ⟨x.1 - m, by omega⟩).1 + m, by omega⟩ else x := by
  rfl

/-- Top-half and bottom-half embeddings commute in `S_{2m}`. -/
theorem topEmbedPerm_comm_botEmbedPerm (m : ℕ) (α β : Equiv.Perm (Fin m)) :
    topEmbedPerm m α * botEmbedPerm m β = botEmbedPerm m β * topEmbedPerm m α := by
  ext x
  simp only [Equiv.Perm.mul_apply, topEmbedPerm_apply, botEmbedPerm_apply]
  by_cases hx : x.1 < m
  · have hnot : ¬ m ≤ x.1 := by omega
    have hα : (α ⟨x.1, hx⟩).1 < m := (α ⟨x.1, hx⟩).2
    have hnotα : ¬ m ≤ (α ⟨x.1, hx⟩).1 := by omega
    simp [hx, hnot, hnotα]
  · have hge : m ≤ x.1 := by omega
    have hnotβ : ¬ (β ⟨x.1 - m, by omega⟩).1 + m < m := by omega
    simp [hx, hge, hnotβ]

/-- Exact action of `evalGateList (halfSplitLayer m)` on `x : Fin (2 * m)`:
swaps `⟨i, _⟩ ↔ ⟨i + m, _⟩` iff `b i = true`. -/
theorem evalGateList_halfSplitLayer_apply {m : ℕ}
    (b : Fin (halfSplitLayer m).length → Bool) (i : Fin m) :
    evalGateList (halfSplitLayer m) b ⟨i.1, by omega⟩ =
      (if b ⟨i.1, by simp⟩ then ⟨i.1 + m, by omega⟩ else ⟨i.1, by omega⟩) ∧
    evalGateList (halfSplitLayer m) b ⟨i.1 + m, by omega⟩ =
      (if b ⟨i.1, by simp⟩ then ⟨i.1, by omega⟩ else ⟨i.1 + m, by omega⟩) := by
  suffices h : ∀ (l : List (Fin m)) (hl : l.Nodup) (f : Fin l.length → Bool) (i : Fin m),
      (∀ (k : Fin l.length), l.get k = i →
        evalGateList (l.map fun r => ((⟨r.1, by omega⟩ : Fin (2 * m)), ⟨r.1 + m, by omega⟩))
          (fun t => f ⟨t.1, by simpa using t.2⟩) ⟨i.1, by omega⟩ =
          (if f k then ⟨i.1 + m, by omega⟩ else ⟨i.1, by omega⟩) ∧
        evalGateList (l.map fun r => ((⟨r.1, by omega⟩ : Fin (2 * m)), ⟨r.1 + m, by omega⟩))
          (fun t => f ⟨t.1, by simpa using t.2⟩) ⟨i.1 + m, by omega⟩ =
          (if f k then ⟨i.1, by omega⟩ else ⟨i.1 + m, by omega⟩)) ∧
      (i ∉ l →
        evalGateList (l.map fun r => ((⟨r.1, by omega⟩ : Fin (2 * m)), ⟨r.1 + m, by omega⟩))
          (fun t => f ⟨t.1, by simpa using t.2⟩) ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩ ∧
        evalGateList (l.map fun r => ((⟨r.1, by omega⟩ : Fin (2 * m)), ⟨r.1 + m, by omega⟩))
          (fun t => f ⟨t.1, by simpa using t.2⟩) ⟨i.1 + m, by omega⟩ = ⟨i.1 + m, by omega⟩) by
    have hspec := (h (List.finRange m) (List.nodup_finRange m)
      (fun k => b ⟨k.1, by rw [length_halfSplitLayer]; simpa using k.2⟩) i).1
      ⟨i.1, by simp⟩ (by simp [List.get_eq_getElem])
    exact hspec
  intro l
  induction l with
  | nil =>
    intro _ f i
    refine ⟨fun k => Fin.elim0 k, fun _ => ?_⟩
    have h1 : evalGateList
        (([] : List (Fin m)).map fun r => ((⟨r.1, by omega⟩ : Fin (2 * m)), ⟨r.1 + m, by omega⟩))
        (fun t => f ⟨t.1, by simpa using t.2⟩) = 1 := evalGateList_nil _
    rw [h1]; exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    intro hnd f i
    have hpair := List.nodup_cons.mp hnd
    have hih := ih hpair.2 (fun k => f k.succ) i
    have hcons : evalGateList
        (((a :: rest).map fun r => ((⟨r.1, by omega⟩ : Fin (2 * m)), ⟨r.1 + m, by omega⟩)))
        (fun t => f ⟨t.1, by simpa using t.2⟩) =
        evalGateList (rest.map fun r => ((⟨r.1, by omega⟩ : Fin (2 * m)), ⟨r.1 + m, by omega⟩))
          (fun t => f ⟨t.1 + 1, by simpa using t.2⟩) *
        (if f 0 then Equiv.swap (⟨a.1, by omega⟩ : Fin (2 * m)) ⟨a.1 + m, by omega⟩ else 1) := by
      change evalGateList
          (((⟨a.1, by omega⟩ : Fin (2 * m)), ⟨a.1 + m, by omega⟩) ::
            rest.map fun r => ((⟨r.1, by omega⟩ : Fin (2 * m)), ⟨r.1 + m, by omega⟩)) _ = _
      rw [evalGateList_cons]
      rfl
    constructor
    · intro k hk
      cases k using Fin.cases with
      | zero =>
        simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero] at hk
        subst hk
        have hnot : a ∉ rest := hpair.1
        have hfix := hih.2 hnot
        rw [hcons]
        simp only [Equiv.Perm.mul_apply]
        cases hf : f 0
        · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.Perm.one_apply]
          exact hfix
        · simp only [↓reduceIte, Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact ⟨hfix.2, hfix.1⟩
      | succ k' =>
        simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ] at hk
        have hne : a ≠ i := by
          intro h; subst h; exact hpair.1 (by rw [← hk]; exact List.getElem_mem _)
        have hne1 : (⟨a.1, by omega⟩ : Fin (2 * m)) ≠ ⟨i.1, by omega⟩ := fun h =>
          hne (Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h))
        have hne2 : (⟨a.1 + m, by omega⟩ : Fin (2 * m)) ≠ ⟨i.1, by omega⟩ := fun h => by
          have hv : a.1 + m = i.1 := congrArg (Fin.val : Fin (2 * m) → ℕ) h
          have hi := i.2; omega
        have hne3 : (⟨a.1, by omega⟩ : Fin (2 * m)) ≠ ⟨i.1 + m, by omega⟩ := fun h => by
          have hv : a.1 = i.1 + m := congrArg (Fin.val : Fin (2 * m) → ℕ) h
          have ha := a.2; omega
        have hne4 : (⟨a.1 + m, by omega⟩ : Fin (2 * m)) ≠ ⟨i.1 + m, by omega⟩ := fun h =>
          hne (Fin.ext (by
            have hv : a.1 + m = i.1 + m := congrArg (Fin.val : Fin (2 * m) → ℕ) h
            omega))
        rw [hcons]
        simp only [Equiv.Perm.mul_apply]
        have hfix1 : (if f 0 then Equiv.swap (⟨a.1, by omega⟩ : Fin (2 * m)) ⟨a.1 + m, by omega⟩
            else 1) ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩ := by
          cases f 0
          · simp
          · exact Equiv.swap_apply_of_ne_of_ne hne1.symm hne2.symm
        have hfix2 : (if f 0 then Equiv.swap (⟨a.1, by omega⟩ : Fin (2 * m)) ⟨a.1 + m, by omega⟩
            else 1) ⟨i.1 + m, by omega⟩ = ⟨i.1 + m, by omega⟩ := by
          cases f 0
          · simp
          · exact Equiv.swap_apply_of_ne_of_ne hne3.symm hne4.symm
        rw [hfix1, hfix2]
        exact hih.1 k' hk
    · intro hnot
      have hne : a ≠ i := fun h => hnot (h ▸ List.mem_cons_self)
      have hnot_rest : i ∉ rest := fun h => hnot (List.mem_cons_of_mem a h)
      have hne1 : (⟨a.1, by omega⟩ : Fin (2 * m)) ≠ ⟨i.1, by omega⟩ := fun h =>
        hne (Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h))
      have hne2 : (⟨a.1 + m, by omega⟩ : Fin (2 * m)) ≠ ⟨i.1, by omega⟩ := fun h => by
        have hv : a.1 + m = i.1 := congrArg (Fin.val : Fin (2 * m) → ℕ) h
        have hi := i.2; omega
      have hne3 : (⟨a.1, by omega⟩ : Fin (2 * m)) ≠ ⟨i.1 + m, by omega⟩ := fun h => by
        have hv : a.1 = i.1 + m := congrArg (Fin.val : Fin (2 * m) → ℕ) h
        have ha := a.2; omega
      have hne4 : (⟨a.1 + m, by omega⟩ : Fin (2 * m)) ≠ ⟨i.1 + m, by omega⟩ := fun h =>
        hne (Fin.ext (by
          have hv : a.1 + m = i.1 + m := congrArg (Fin.val : Fin (2 * m) → ℕ) h
          omega))
      rw [hcons]
      simp only [Equiv.Perm.mul_apply]
      have hfix1 : (if f 0 then Equiv.swap (⟨a.1, by omega⟩ : Fin (2 * m)) ⟨a.1 + m, by omega⟩
          else 1) ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩ := by
        cases f 0
        · simp
        · exact Equiv.swap_apply_of_ne_of_ne hne1.symm hne2.symm
      have hfix2 : (if f 0 then Equiv.swap (⟨a.1, by omega⟩ : Fin (2 * m)) ⟨a.1 + m, by omega⟩
          else 1) ⟨i.1 + m, by omega⟩ = ⟨i.1 + m, by omega⟩ := by
        cases f 0
        · simp
        · exact Equiv.swap_apply_of_ne_of_ne hne3.symm hne4.symm
      rw [hfix1, hfix2]
      exact hih.2 hnot_rest

/-! ### Universal Rearrangeability of `benesCircuit k` for ALL `k : ℕ` (`main.tex:309, 358`) -/

/-- **2-coloring of two fixed-point-free involutions** on `Fin N`:
given `f, g : Equiv.Perm (Fin N)` with `f² = g² = 1` and no fixed points, there exists a
`Bool`-coloring `col : Fin N → Bool` flipped by both `f` and `g`. -/
private theorem exists_two_coloring_of_involutions {N : ℕ}
    (f g : Equiv.Perm (Fin N)) (hf2 : f * f = 1) (hg2 : g * g = 1)
    (hf_fpf : ∀ x, f x ≠ x) (hg_fpf : ∀ x, g x ≠ x) :
    ∃ col : Fin N → Bool, (∀ x, col (f x) = !(col x)) ∧ (∀ x, col (g x) = !(col x)) := by
  let h : Equiv.Perm (Fin N) := g * f
  have hfinv : f⁻¹ = f := by rw [inv_eq_iff_mul_eq_one, hf2]
  have hginv : g⁻¹ = g := by rw [inv_eq_iff_mul_eq_one, hg2]
  have hh_inv : h⁻¹ = f * g := by simp [h, mul_inv_rev, hfinv, hginv]
  have hconj : ∀ x, h⁻¹ (f x) = f (h x) := by
    intro x
    simp only [h, hh_inv, Equiv.Perm.mul_apply]
  have hnot_orbit : ∀ (t : ℕ) (x : Fin N), (h ^ t) x ≠ f x := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro x hEq
      match t with
      | 0 => exact hf_fpf x (by simpa using hEq.symm)
      | 1 =>
        simp only [pow_one, h, Equiv.Perm.mul_apply] at hEq
        exact hg_fpf (f x) hEq
      | t' + 2 =>
        have hstep : (h ^ t') (h x) = f (h x) := by
          have h1 : (h ^ (t' + 2)) x = h ((h ^ t') (h x)) := by
            rw [show t' + 2 = 1 + t' + 1 by omega, pow_add, pow_add, pow_one,
              Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
          have h2 : h⁻¹ ((h ^ (t' + 2)) x) = (h ^ t') (h x) := by
            rw [h1, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
          rw [← h2, hEq, hconj]
        exact ih t' (by omega) (h x) hstep
  let M := Fintype.card (Equiv.Perm (Fin N))
  have hord_pos : 0 < orderOf h := orderOf_pos h
  have hord_le : orderOf h ≤ M := Nat.le_of_dvd (Fintype.card_pos) (orderOf_dvd_card (x := h))
  let orb (x : Fin N) : Finset (Fin N) := (Finset.range M).image fun t => (h ^ t) x
  have horb_mem : ∀ x y : Fin N, y ∈ orb x ↔ ∃ t : ℕ, (h ^ t) x = y := by
    intro x y
    simp only [orb, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨t % orderOf h, lt_of_lt_of_le (Nat.mod_lt t hord_pos) hord_le, ?_⟩
      rw [pow_mod_orderOf]
  have horb_nonempty : ∀ x, (orb x).Nonempty := fun x =>
    ⟨x, (horb_mem x x).mpr ⟨0, rfl⟩⟩
  have horb_h : ∀ x, orb (h x) = orb x := by
    intro x
    ext y
    rw [horb_mem, horb_mem]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t + 1, by rw [pow_succ, Equiv.Perm.mul_apply]⟩
    · rintro ⟨t, rfl⟩
      cases t with
      | zero =>
        refine ⟨orderOf h - 1, ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hord_pos, pow_orderOf_eq_one]
        rfl
      | succ t' =>
        exact ⟨t', by rw [← Equiv.Perm.mul_apply, ← pow_succ]⟩
  have horb_disj : ∀ x, Disjoint (orb x) (orb (f x)) := by
    intro x
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨t₁, rfl⟩ := (horb_mem x y).mp hy1
    obtain ⟨t₂, h2⟩ := (horb_mem (f x) ((h ^ t₁) x)).mp hy2
    have hf_pow : ∀ k : ℕ, ∀ z : Fin N, (h ^ k) (f z) = f ((h⁻¹ ^ k) z) := by
      intro k
      induction k with
      | zero => intro z; simp
      | succ k ihk =>
        intro z
        rw [pow_succ', Equiv.Perm.mul_apply, ihk, pow_succ', Equiv.Perm.mul_apply]
        have hstep : h (f ((h⁻¹ ^ k) z)) = f (h⁻¹ ((h⁻¹ ^ k) z)) := by
          have := congrArg h (hconj (h⁻¹ ((h⁻¹ ^ k) z)))
          have hcancel : h (h⁻¹ (f (h⁻¹ ((h⁻¹ ^ k) z)))) = f (h⁻¹ ((h⁻¹ ^ k) z)) := by
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          have hcancel2 : h (h⁻¹ ((h⁻¹ ^ k) z)) = (h⁻¹ ^ k) z := by
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          rw [hcancel, hcancel2] at this
          exact this.symm
        exact hstep
    rw [hf_pow] at h2
    let y : Fin N := (h⁻¹ ^ t₂) x
    have hy : (h ^ (t₁ + t₂)) y = f y := by
      have hcancel : (h ^ t₂) y = x := by
        dsimp [y]
        rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]
      rw [pow_add, Equiv.Perm.mul_apply, hcancel]
      exact h2.symm
    exact hnot_orbit (t₁ + t₂) y hy
  let mOrb (x : Fin N) : Fin N := (orb x).min' (horb_nonempty x)
  have hm_ne : ∀ x, mOrb x ≠ mOrb (f x) := fun x hEq => by
    have hm1 : mOrb x ∈ orb x := Finset.min'_mem (orb x) (horb_nonempty x)
    have hm2 : mOrb x ∈ orb (f x) := by
      rw [hEq]; exact Finset.min'_mem (orb (f x)) (horb_nonempty (f x))
    exact Finset.disjoint_left.mp (horb_disj x) hm1 hm2
  let col : Fin N → Bool := fun x => decide (mOrb x < mOrb (f x))
  refine ⟨col, ?_, ?_⟩
  · intro x
    have hff : f (f x) = x := by rw [← Equiv.Perm.mul_apply, hf2, Equiv.Perm.one_apply]
    simp only [col, hff]
    rcases lt_or_gt_of_ne (hm_ne x) with hlt | hgt
    · simp [hlt, not_lt.mpr (le_of_lt hlt)]
    · simp [hgt, not_lt.mpr (le_of_lt hgt)]
  · intro x
    have hgf : g x = h (f x) := by
      simp only [h, Equiv.Perm.mul_apply]
      have : f (f x) = x := by rw [← Equiv.Perm.mul_apply, hf2, Equiv.Perm.one_apply]
      rw [this]
    have hfg : f (g x) = h⁻¹ x := by simp [hh_inv, Equiv.Perm.mul_apply]
    have horb_g : orb (g x) = orb (f x) := by rw [hgf, horb_h]
    have horb_fg : orb (f (g x)) = orb x := by
      rw [hfg]
      have h1 := horb_h (h⁻¹ x)
      have h2 : h (h⁻¹ x) = x := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      rw [h2] at h1
      exact h1.symm
    have hmg : mOrb (g x) = mOrb (f x) := by simp only [mOrb, horb_g]
    have hmfg : mOrb (f (g x)) = mOrb x := by simp only [mOrb, horb_fg]
    simp only [col, hmg, hmfg]
    rcases lt_or_gt_of_ne (hm_ne x) with hlt | hgt
    · simp [hlt, not_lt.mpr (le_of_lt hlt)]
    · simp [hgt, not_lt.mpr (le_of_lt hgt)]

/-- **Universal rearrangeability of `benesCircuit k`** (`main.tex:309, 358`):
for EVERY `k : ℕ`, every permutation `π ∈ S_{2^k}` is reachable by the recursive half-split
quantum Beneš circuit `benesCircuit k`. -/
theorem benesCircuit_rearrangeable (k : ℕ) (π : Equiv.Perm (Fin (2 ^ k))) :
    π ∈ (benesCircuit k).reachablePerms := by
  rw [PCSCircuit.reachablePerms_eq_layerPermSet_allGates, PCSCircuit.allGates_eq,
    benesCircuit_layers]
  induction k with
  | zero =>
    rw [benesLayers_zero, List.flatten_nil, mem_layerPermSet_iff]
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    apply Equiv.Perm.ext
    intro x
    apply Fin.ext
    have h1 := (evalGateList ([] : List (Fin (2 ^ 0) × Fin (2 ^ 0))) (fun i => Fin.elim0 i) x).2
    have h2 := (π x).2
    omega
  | succ r ih =>
    cases r with
    | zero =>
      rw [benesLayers_one, List.flatten_singleton, mem_layerPermSet_iff]
      by_cases h0 : π 0 = 0
      · refine ⟨fun _ => false, ?_⟩
        rw [evalGateList_cons, evalGateList_nil]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
        apply Equiv.Perm.ext
        intro x
        fin_cases x
        · exact h0.symm
        · have h1 : π 1 ≠ 0 := fun h => absurd (π.injective (h.trans h0.symm)) (by decide)
          have hlt := (π 1).2
          have : (π 1).1 ≠ 0 := fun h => h1 (Fin.ext h)
          apply Fin.ext
          change 1 = (π 1).1
          omega
      · refine ⟨fun _ => true, ?_⟩
        rw [evalGateList_cons, evalGateList_nil]
        simp only [↓reduceIte, one_mul]
        have h0' : π 0 = 1 := by
          have hlt := (π 0).2
          have : (π 0).1 ≠ 0 := fun h => h0 (Fin.ext h)
          apply Fin.ext; change (π 0).1 = 1; omega
        have h1' : π 1 = 0 := by
          have hne : π 1 ≠ 1 := fun h => absurd (π.injective (h.trans h0'.symm)) (by decide)
          have hlt := (π 1).2
          have : (π 1).1 ≠ 1 := fun h => hne (Fin.ext h)
          apply Fin.ext; change (π 1).1 = 0; omega
        apply Equiv.Perm.ext
        intro x
        fin_cases x <;> simp [h0', h1']
    | succ t =>
      let m := 2 ^ (t + 1)
      have hm_pos : 0 < m := Nat.two_pow_pos (t + 1)
      let ePow : Fin (2 ^ (t + 2)) ≃ Fin (2 * m) := finCongr (by rw [Nat.pow_succ'])
      let σ : Equiv.Perm (Fin (2 * m)) := Equiv.permCongr ePow π
      -- Define half-flip involution `flip` and conjugated involution `g = σ⁻¹ * flip * σ`:
      let flip : Equiv.Perm (Fin (2 * m)) :=
        { toFun := fun x => if hx : x.1 < m then ⟨x.1 + m, by omega⟩ else ⟨x.1 - m, by omega⟩
          invFun := fun x => if hx : x.1 < m then ⟨x.1 + m, by omega⟩ else ⟨x.1 - m, by omega⟩
          left_inv := fun x => by
            by_cases hx : x.1 < m
            · have hnot : ¬ x.1 + m < m := by omega
              simp only [hx, hnot, ↓reduceDIte]
              apply Fin.ext; dsimp; omega
            · have hlt : x.1 - m < m := by have := x.2; omega
              simp only [hx, hlt, ↓reduceDIte]
              apply Fin.ext; dsimp; omega
          right_inv := fun x => by
            by_cases hx : x.1 < m
            · have hnot : ¬ x.1 + m < m := by omega
              simp only [hx, hnot, ↓reduceDIte]
              apply Fin.ext; dsimp; omega
            · have hlt : x.1 - m < m := by have := x.2; omega
              simp only [hx, hlt, ↓reduceDIte]
              apply Fin.ext; dsimp; omega }
      have hflip2 : flip * flip = 1 := by
        apply Equiv.Perm.ext; intro x; exact flip.left_inv x
      have hflip_fpf : ∀ x : Fin (2 * m), flip x ≠ x := by
        intro x h
        have hv := congrArg Fin.val h
        dsimp [flip] at hv
        split_ifs at hv <;> dsimp at hv <;> omega
      let g : Equiv.Perm (Fin (2 * m)) := σ⁻¹ * flip * σ
      have hg2 : g * g = 1 := by
        dsimp [g]
        calc
          σ⁻¹ * flip * σ * (σ⁻¹ * flip * σ)
            = σ⁻¹ * (flip * (σ * σ⁻¹) * flip) * σ := by simp [mul_assoc]
          _ = σ⁻¹ * (flip * flip) * σ := by rw [mul_inv_cancel, mul_one]
          _ = 1 := by rw [hflip2, mul_one, inv_mul_cancel]
      have hg_fpf : ∀ x : Fin (2 * m), g x ≠ x := by
        intro x h
        have h1 : flip (σ x) = σ x := by
          have := congrArg σ h
          simpa [g, Equiv.Perm.mul_apply] using this
        exact hflip_fpf (σ x) h1
      obtain ⟨col, hcol_f, hcol_g⟩ :=
        exists_two_coloring_of_involutions flip g hflip2 hg2 hflip_fpf hg_fpf
      -- Input and output half-split control bits:
      have hσ_r : ∀ z : Fin (2 * m), σ (σ⁻¹ z) = z := fun z => by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      have hσ_l : ∀ z : Fin (2 * m), σ⁻¹ (σ z) = z := fun z => by
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      let bIn : Fin (halfSplitLayer m).length → Bool :=
        fun k => col ⟨k.1, by have hk := lt_of_lt_of_eq k.2 (length_halfSplitLayer m); omega⟩
      let bOut : Fin (halfSplitLayer m).length → Bool :=
        fun k => col (σ⁻¹ ⟨k.1, by have hk := lt_of_lt_of_eq k.2 (length_halfSplitLayer m); omega⟩)
      let τIn : Equiv.Perm (Fin (2 * m)) := evalGateList (halfSplitLayer m) bIn
      let τOut : Equiv.Perm (Fin (2 * m)) := evalGateList (halfSplitLayer m) bOut
      have hhalf_inv : ∀ (b : Fin (halfSplitLayer m).length → Bool),
          evalGateList (halfSplitLayer m) b * evalGateList (halfSplitLayer m) b = 1 := by
        intro b
        ext x
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
        by_cases hx : x.1 < m
        · have h1 := evalGateList_halfSplitLayer_apply b ⟨x.1, hx⟩
          rw [h1.1]
          cases hb : b ⟨x.1, by rw [length_halfSplitLayer]; exact hx⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, h1.1, hb]
          · simp only [↓reduceIte, h1.2, hb]
        · have hx' : x = ⟨(x.1 - m) + m, by have := x.2; omega⟩ := Fin.ext (by dsimp; omega)
          have hsub : x.1 - m < m := by have := x.2; omega
          have h1 := evalGateList_halfSplitLayer_apply b ⟨x.1 - m, hsub⟩
          rw [hx', h1.2]
          cases hb : b ⟨x.1 - m, by rw [length_halfSplitLayer]; exact hsub⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, h1.2, hb]
          · simp only [↓reduceIte, h1.1, hb]
      have hτIn_top : ∀ x : Fin (2 * m), (τIn x).1 < m ↔ col x = false := by
        intro x
        by_cases hx : x.1 < m
        · have h1 := (evalGateList_halfSplitLayer_apply bIn ⟨x.1, hx⟩).1
          change (evalGateList (halfSplitLayer m) bIn ⟨x.1, by omega⟩).1 < m ↔ _
          rw [h1]
          dsimp [bIn]
          by_cases hcx : col x = true
          · simp [hcx]
          · simp [hcx, hx]
        · have hsub : x.1 - m < m := by have := x.2; omega
          have hx' : x = ⟨(x.1 - m) + m, by omega⟩ := Fin.ext (by dsimp; omega)
          have h1 := (evalGateList_halfSplitLayer_apply bIn ⟨x.1 - m, hsub⟩).2
          have hflip_x : flip ⟨x.1 - m, by omega⟩ = x := by
            apply Fin.ext; dsimp [flip]; simp only [hsub, ↓reduceDIte]; omega
          have hcol_opp : col ⟨x.1 - m, by omega⟩ = !(col x) := by
            have hcf := hcol_f ⟨x.1 - m, by omega⟩
            rw [hflip_x] at hcf
            revert hcf
            cases col ⟨x.1 - m, by omega⟩ <;> cases col x <;> decide
          rw [hx', h1]
          dsimp [bIn]
          rw [← hx']
          simp only [hcol_opp]
          by_cases hcx : col x = true
          · simp [hcx, hx]
          · simp [hcx, hsub]
      have hτOut_top : ∀ y : Fin (2 * m), (τOut y).1 < m ↔ col (σ⁻¹ y) = false := by
        intro y
        by_cases hy : y.1 < m
        · have h1 := (evalGateList_halfSplitLayer_apply bOut ⟨y.1, hy⟩).1
          change (evalGateList (halfSplitLayer m) bOut ⟨y.1, by omega⟩).1 < m ↔ _
          rw [h1]
          dsimp [bOut]
          by_cases hcy : col (σ.symm y) = true
          · simp [hcy]
          · simp [hcy, hy]
        · have hsub : y.1 - m < m := by have := y.2; omega
          have hy' : y = ⟨(y.1 - m) + m, by omega⟩ := Fin.ext (by dsimp; omega)
          have h1 := (evalGateList_halfSplitLayer_apply bOut ⟨y.1 - m, hsub⟩).2
          have hflip_y : flip ⟨y.1 - m, by omega⟩ = y := by
            apply Fin.ext; dsimp [flip]; simp only [hsub, ↓reduceDIte]; omega
          have hg_eq : g (σ⁻¹ ⟨y.1 - m, by omega⟩) = σ⁻¹ y := by
            simp only [g, Equiv.Perm.mul_apply, hσ_r, hflip_y]
          have hcol_opp : col (σ⁻¹ ⟨y.1 - m, by omega⟩) = !(col (σ⁻¹ y)) := by
            have hcg := hcol_g (σ⁻¹ ⟨y.1 - m, by omega⟩)
            rw [hg_eq] at hcg
            revert hcg
            cases col (σ⁻¹ ⟨y.1 - m, by omega⟩) <;> cases col (σ⁻¹ y) <;> decide
          rw [hy', h1]
          dsimp [bOut]
          rw [← hy']
          have hcol_opp' : col (σ.symm ⟨y.1 - m, by omega⟩) = !(col (σ.symm y)) := hcol_opp
          simp only [hcol_opp']
          by_cases hcy : col (σ.symm y) = true
          · simp [hcy, hy]
          · simp [hcy, hsub]
      -- Middle permutation `μ = τOut * σ * τIn` preserves both halves!
      let μ : Equiv.Perm (Fin (2 * m)) := τOut * σ * τIn
      have hμ_r : ∀ z : Fin (2 * m), μ (μ⁻¹ z) = z := fun z => by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      have hμ_l : ∀ z : Fin (2 * m), μ⁻¹ (μ z) = z := fun z => by
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      have hμ_pres : ∀ u : Fin (2 * m), (μ u).1 < m ↔ u.1 < m := by
        intro u
        simp only [μ, Equiv.Perm.mul_apply, hτOut_top, hσ_l]
        have hinv_u : τIn (τIn u) = u := by
          rw [← Equiv.Perm.mul_apply, hhalf_inv bIn, Equiv.Perm.one_apply]
        rw [← hτIn_top (τIn u), hinv_u]
      have hμ_inv_pres : ∀ u : Fin (2 * m), (μ⁻¹ u).1 < m ↔ u.1 < m := by
        intro u
        have hmp := hμ_pres (μ⁻¹ u)
        rw [hμ_r] at hmp
        exact hmp.symm
      let α : Equiv.Perm (Fin m) :=
        { toFun := fun i => ⟨(μ ⟨i.1, by omega⟩).1, (hμ_pres ⟨i.1, by omega⟩).mpr i.2⟩
          invFun := fun i => ⟨(μ⁻¹ ⟨i.1, by omega⟩).1, (hμ_inv_pres ⟨i.1, by omega⟩).mpr i.2⟩
          left_inv := fun i => Fin.ext (by simp)
          right_inv := fun i => Fin.ext (by simp) }
      let β : Equiv.Perm (Fin m) :=
        { toFun := fun i =>
            ⟨(μ ⟨i.1 + m, by omega⟩).1 - m, by
              have hnot : ¬ (μ ⟨i.1 + m, by omega⟩).1 < m := by
                rw [hμ_pres]; dsimp; omega
              have hlt := (μ ⟨i.1 + m, by omega⟩).2
              omega⟩
          invFun := fun i =>
            ⟨(μ⁻¹ ⟨i.1 + m, by omega⟩).1 - m, by
              have hnot : ¬ (μ⁻¹ ⟨i.1 + m, by omega⟩).1 < m := by
                rw [hμ_inv_pres]; dsimp; omega
              have hlt := (μ⁻¹ ⟨i.1 + m, by omega⟩).2
              omega⟩
          left_inv := fun i => by
            apply Fin.ext
            change (μ⁻¹ ⟨(μ ⟨i.1 + m, by omega⟩).1 - m + m, by omega⟩).1 - m = i.1
            have hge : m ≤ (μ ⟨i.1 + m, by omega⟩).1 := by
              have hnot : ¬ (μ ⟨i.1 + m, by omega⟩).1 < m := by rw [hμ_pres]; dsimp; omega
              omega
            have hadd : (⟨(μ ⟨i.1 + m, by omega⟩).1 - m + m, by omega⟩ : Fin (2 * m)) =
                μ ⟨i.1 + m, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hadd, hμ_l]; dsimp; omega
          right_inv := fun i => by
            apply Fin.ext
            change (μ ⟨(μ⁻¹ ⟨i.1 + m, by omega⟩).1 - m + m, by omega⟩).1 - m = i.1
            have hge : m ≤ (μ⁻¹ ⟨i.1 + m, by omega⟩).1 := by
              have hnot : ¬ (μ⁻¹ ⟨i.1 + m, by omega⟩).1 < m := by rw [hμ_inv_pres]; dsimp; omega
              omega
            have hadd : (⟨(μ⁻¹ ⟨i.1 + m, by omega⟩).1 - m + m, by omega⟩ : Fin (2 * m)) =
                μ⁻¹ ⟨i.1 + m, by omega⟩ :=
              Fin.ext (by change (μ⁻¹ ⟨i.1 + m, by omega⟩).1 - m + m = _; omega)
            rw [hadd, hμ_r]; dsimp; omega }
      have hμ_eq : μ = topEmbedPerm m α * botEmbedPerm m β := by
        ext u
        simp only [Equiv.Perm.mul_apply, topEmbedPerm_apply, botEmbedPerm_apply]
        by_cases hu : u.1 < m
        · have hnot : ¬ m ≤ u.1 := by omega
          simp only [hnot, hu, ↓reduceDIte, α, Equiv.coe_fn_mk]
        · have hge : m ≤ u.1 := by omega
          have hnot : ¬ (μ u).1 < m := by rw [hμ_pres]; exact hu
          have hu' : (⟨u.1 - m + m, by omega⟩ : Fin (2 * m)) = u := Fin.ext (by dsimp; omega)
          simp only [hge, ↓reduceDIte, β, Equiv.coe_fn_mk, hu']
          have hnot2 : ¬ (μ u).1 - m + m < m := by omega
          simp only [hnot2, ↓reduceDIte]
          omega
      -- Realize `α` and `β` via the IH on `benesLayers (t + 1)`!
      have hα_mem : α ∈ layerPermSet (benesLayers (t + 1)).flatten := ih α
      have hβ_mem : β ∈ layerPermSet (benesLayers (t + 1)).flatten := ih β
      -- Helper: for any list of layers `ls`, interleaving `topHalfGates` and `botHalfGates`
      -- realizes `topEmbedPerm m a * botEmbedPerm m b` whenever `a, b ∈ layerPermSet ls.flatten`!
      have hinterleave : ∀ (ls : List (List (Fin m × Fin m)))
          (a b : Equiv.Perm (Fin m)),
          a ∈ layerPermSet ls.flatten → b ∈ layerPermSet ls.flatten →
          topEmbedPerm m a * botEmbedPerm m b ∈
            layerPermSet (ls.map fun L => topHalfGates L ++ botHalfGates L).flatten := by
        intro ls
        induction ls with
        | nil =>
          intro a b ha hb
          rw [List.flatten_nil, mem_layerPermSet_iff] at ha hb
          rcases ha with ⟨fa, rfl⟩
          rcases hb with ⟨fb, rfl⟩
          rw [evalGateList_nil, evalGateList_nil, map_one, map_one, mul_one]
          rw [List.map_nil, List.flatten_nil, mem_layerPermSet_iff]
          exact ⟨fun i => Fin.elim0 i, evalGateList_nil _⟩
        | cons L rest ihls =>
          intro a b ha hb
          rw [List.flatten_cons, layerPermSet_append, mem_setProduct_iff] at ha hb
          rcases ha with ⟨a₂, ha₂, a₁, ha₁, rfl⟩
          rcases hb with ⟨b₂, hb₂, b₁, hb₁, rfl⟩
          have hrest := ihls a₂ b₂ ha₂ hb₂
          have htop_mem : ∀ (M : List (Fin m × Fin m)) (x : Equiv.Perm (Fin m)),
              x ∈ layerPermSet M → topEmbedPerm m x ∈ layerPermSet (topHalfGates M) := by
            intro M
            induction M with
            | nil =>
              intro x hx
              rw [mem_layerPermSet_iff] at hx ⊢
              rcases hx with ⟨f, rfl⟩
              rw [evalGateList_nil, map_one]
              exact ⟨fun i => Fin.elim0 i, evalGateList_nil _⟩
            | cons e es ihe =>
              intro x hx
              rw [mem_layerPermSet_iff] at hx ⊢
              rcases hx with ⟨f, rfl⟩
              rw [evalGateList_cons, map_mul]
              obtain ⟨f', hf'⟩ :=
                (mem_layerPermSet_iff).mp
                  (ihe _ ((mem_layerPermSet_iff).mpr ⟨fun i => f i.succ, rfl⟩))
              refine ⟨Fin.cons (f 0) f', ?_⟩
              change evalGateList ((⟨e.1.1, by omega⟩, ⟨e.2.1, by omega⟩) :: topHalfGates es)
                  (Fin.cons (f 0) f') = _
              rw [evalGateList_cons]
              simp only [Fin.cons_zero, Fin.cons_succ]
              rw [hf']
              congr 1
              cases f 0
              · simp
              · simp only [↓reduceIte]
                apply Equiv.Perm.ext
                intro u
                simp only [topEmbedPerm_apply]
                by_cases hu : u.1 < m
                · simp only [hu, ↓reduceDIte]
                  by_cases h1 : u = ⟨e.1.1, by omega⟩
                  · have hL : Equiv.swap (⟨e.1.1, by omega⟩ : Fin (2 * m)) ⟨e.2.1, by omega⟩ u =
                        ⟨e.2.1, by omega⟩ := by rw [h1, Equiv.swap_apply_left]
                    have hR : Equiv.swap e.1 e.2 ⟨u.1, hu⟩ = e.2 := by
                      rw [show (⟨u.1, hu⟩ : Fin m) = e.1 from
                        Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h1), Equiv.swap_apply_left]
                    apply Fin.ext; rw [hL]; simp only [hR]
                  · by_cases h2 : u = ⟨e.2.1, by omega⟩
                    · have hL : Equiv.swap (⟨e.1.1, by omega⟩ : Fin (2 * m)) ⟨e.2.1, by omega⟩ u =
                          ⟨e.1.1, by omega⟩ := by rw [h2, Equiv.swap_apply_right]
                      have hR : Equiv.swap e.1 e.2 ⟨u.1, hu⟩ = e.1 := by
                        rw [show (⟨u.1, hu⟩ : Fin m) = e.2 from
                          Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h2), Equiv.swap_apply_right]
                      apply Fin.ext; rw [hL]; simp only [hR]
                    · have h1' : (⟨u.1, hu⟩ : Fin m) ≠ e.1 := fun h =>
                        h1 (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
                      have h2' : (⟨u.1, hu⟩ : Fin m) ≠ e.2 := fun h =>
                        h2 (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
                      have hL := Equiv.swap_apply_of_ne_of_ne h1 h2
                      have hR := Equiv.swap_apply_of_ne_of_ne h1' h2'
                      apply Fin.ext; rw [hL]; simp only [hR]
                · simp only [hu, ↓reduceDIte]
                  have h1 : u ≠ ⟨e.1.1, by omega⟩ := fun h => hu (by rw [h]; exact e.1.2)
                  have h2 : u ≠ ⟨e.2.1, by omega⟩ := fun h => hu (by rw [h]; exact e.2.2)
                  exact Equiv.swap_apply_of_ne_of_ne h1 h2
          have hbot_mem : ∀ (M : List (Fin m × Fin m)) (x : Equiv.Perm (Fin m)),
              x ∈ layerPermSet M → botEmbedPerm m x ∈ layerPermSet (botHalfGates M) := by
            intro M
            induction M with
            | nil =>
              intro x hx
              rw [mem_layerPermSet_iff] at hx ⊢
              rcases hx with ⟨f, rfl⟩
              rw [evalGateList_nil, map_one]
              exact ⟨fun i => Fin.elim0 i, evalGateList_nil _⟩
            | cons e es ihe =>
              intro x hx
              rw [mem_layerPermSet_iff] at hx ⊢
              rcases hx with ⟨f, rfl⟩
              rw [evalGateList_cons, map_mul]
              obtain ⟨f', hf'⟩ :=
                (mem_layerPermSet_iff).mp
                  (ihe _ ((mem_layerPermSet_iff).mpr ⟨fun i => f i.succ, rfl⟩))
              refine ⟨Fin.cons (f 0) f', ?_⟩
              change evalGateList
                  ((⟨e.1.1 + m, by omega⟩, ⟨e.2.1 + m, by omega⟩) :: botHalfGates es)
                  (Fin.cons (f 0) f') = _
              rw [evalGateList_cons]
              simp only [Fin.cons_zero, Fin.cons_succ]
              rw [hf']
              congr 1
              cases f 0
              · simp
              · simp only [↓reduceIte]
                apply Equiv.Perm.ext
                intro u
                simp only [botEmbedPerm_apply]
                by_cases hu : m ≤ u.1
                · simp only [hu, ↓reduceDIte]
                  by_cases h1 : u = ⟨e.1.1 + m, by omega⟩
                  · have hL : Equiv.swap (⟨e.1.1 + m, by omega⟩ : Fin (2 * m))
                        ⟨e.2.1 + m, by omega⟩ u = ⟨e.2.1 + m, by omega⟩ := by
                      rw [h1, Equiv.swap_apply_left]
                    have hR : Equiv.swap e.1 e.2 ⟨u.1 - m, by have := u.2; omega⟩ = e.2 := by
                      have hu1 : (⟨u.1 - m, by have := u.2; omega⟩ : Fin m) = e.1 := Fin.ext (by
                        have hv : u.1 = e.1.1 + m := congrArg (Fin.val : Fin (2 * m) → ℕ) h1
                        change u.1 - m = e.1.1; omega)
                      rw [hu1, Equiv.swap_apply_left]
                    apply Fin.ext; rw [hL]; simp only [hR]
                  · by_cases h2 : u = ⟨e.2.1 + m, by omega⟩
                    · have hL : Equiv.swap (⟨e.1.1 + m, by omega⟩ : Fin (2 * m))
                          ⟨e.2.1 + m, by omega⟩ u = ⟨e.1.1 + m, by omega⟩ := by
                        rw [h2, Equiv.swap_apply_right]
                      have hR : Equiv.swap e.1 e.2 ⟨u.1 - m, by have := u.2; omega⟩ = e.1 := by
                        have hu2 : (⟨u.1 - m, by have := u.2; omega⟩ : Fin m) = e.2 := Fin.ext (by
                          have hv : u.1 = e.2.1 + m := congrArg (Fin.val : Fin (2 * m) → ℕ) h2
                          change u.1 - m = e.2.1; omega)
                        rw [hu2, Equiv.swap_apply_right]
                      apply Fin.ext; rw [hL]; simp only [hR]
                    · have h1' : (⟨u.1 - m, by have := u.2; omega⟩ : Fin m) ≠ e.1 := fun h =>
                        h1 (Fin.ext (by
                          have hv : u.1 - m = e.1.1 := congrArg (Fin.val : Fin m → ℕ) h
                          change u.1 = e.1.1 + m; omega))
                      have h2' : (⟨u.1 - m, by have := u.2; omega⟩ : Fin m) ≠ e.2 := fun h =>
                        h2 (Fin.ext (by
                          have hv : u.1 - m = e.2.1 := congrArg (Fin.val : Fin m → ℕ) h
                          change u.1 = e.2.1 + m; omega))
                      have hL := Equiv.swap_apply_of_ne_of_ne h1 h2
                      have hR := Equiv.swap_apply_of_ne_of_ne h1' h2'
                      apply Fin.ext; rw [hL]; simp only [hR]; omega
                · simp only [hu, ↓reduceDIte]
                  have h1 : u ≠ ⟨e.1.1 + m, by omega⟩ := fun h => hu (by rw [h]; dsimp; omega)
                  have h2 : u ≠ ⟨e.2.1 + m, by omega⟩ := fun h => hu (by rw [h]; dsimp; omega)
                  exact Equiv.swap_apply_of_ne_of_ne h1 h2
          rw [List.map_cons, List.flatten_cons, layerPermSet_append, mem_setProduct_iff]
          refine ⟨topEmbedPerm m a₂ * botEmbedPerm m b₂, hrest,
            botEmbedPerm m b₁ * topEmbedPerm m a₁, ?_, ?_⟩
          · rw [layerPermSet_append, mem_setProduct_iff]
            exact ⟨botEmbedPerm m b₁, hbot_mem L b₁ hb₁,
              topEmbedPerm m a₁, htop_mem L a₁ ha₁, rfl⟩
          · rw [map_mul, map_mul]
            calc
              topEmbedPerm m a₂ * topEmbedPerm m a₁ * (botEmbedPerm m b₂ * botEmbedPerm m b₁)
                = topEmbedPerm m a₂ * (topEmbedPerm m a₁ * botEmbedPerm m b₂) *
                    botEmbedPerm m b₁ := by simp [mul_assoc]
              _ = topEmbedPerm m a₂ * (botEmbedPerm m b₂ * topEmbedPerm m a₁) *
                    botEmbedPerm m b₁ := by rw [topEmbedPerm_comm_botEmbedPerm]
              _ = topEmbedPerm m a₂ * botEmbedPerm m b₂ *
                    (topEmbedPerm m a₁ * botEmbedPerm m b₁) := by simp [mul_assoc]
              _ = topEmbedPerm m a₂ * botEmbedPerm m b₂ *
                    (botEmbedPerm m b₁ * topEmbedPerm m a₁) := by
                rw [topEmbedPerm_comm_botEmbedPerm m a₁ b₁]
      have hμ_mem : μ ∈ layerPermSet
          ((benesLayers (t + 1)).map fun L => topHalfGates L ++ botHalfGates L).flatten := by
        rw [hμ_eq]
        exact hinterleave (benesLayers (t + 1)) α β hα_mem hβ_mem
      -- Combine `τOut * μ * τIn = σ` on the raw `Fin (2 * m)` gate list:
      let rawGates : List (Fin (2 * m) × Fin (2 * m)) :=
        halfSplitLayer m ++
          ((benesLayers (t + 1)).map fun L => topHalfGates L ++ botHalfGates L).flatten ++
          halfSplitLayer m
      have hσ_mem : σ ∈ layerPermSet rawGates := by
        dsimp only [rawGates]
        rw [layerPermSet_append, layerPermSet_append, mem_setProduct_iff]
        refine ⟨τOut, (mem_layerPermSet_iff).mpr ⟨bOut, rfl⟩, μ * τIn,
          (mem_setProduct_iff).mpr ⟨μ, hμ_mem, τIn, (mem_layerPermSet_iff).mpr ⟨bIn, rfl⟩, rfl⟩, ?_⟩
        dsimp only [μ]
        calc
          σ = (τOut * τOut) * σ * (τIn * τIn) := by
            rw [hhalf_inv bOut, hhalf_inv bIn, one_mul, mul_one]
          _ = τOut * (τOut * σ * τIn * τIn) := by simp [mul_assoc]
      -- Pull back along `castPow2Pair` / `ePow`:
      have hflat_eq : (benesLayers (t + 2)).flatten = rawGates.map castPow2Pair := by
        rw [benesLayers_succ_succ]
        simp only [rawGates, List.flatten_cons, List.flatten_append, List.flatten_nil,
          List.append_nil, List.map_append, List.map_flatten, List.map_map, List.append_assoc]
        congr 2
        congr 1
        refine List.map_congr_left fun L _ => by simp [List.map_append]
      have hcong_one : ePow.symm.permCongr 1 = 1 := by
        ext x; simp [Equiv.permCongr_apply]
      have hcong_mul : ∀ a b : Equiv.Perm (Fin (2 * m)),
          ePow.symm.permCongr (a * b) = ePow.symm.permCongr a * ePow.symm.permCongr b := by
        intro a b; ext x; simp [Equiv.permCongr_apply]
      have hpull : ∀ (M : List (Fin (2 * m) × Fin (2 * m))) (u : Equiv.Perm (Fin (2 * m))),
          u ∈ layerPermSet M →
          ePow.symm.permCongr u ∈ layerPermSet (M.map castPow2Pair) := by
        intro M
        induction M with
        | nil =>
          intro u hu
          rw [mem_layerPermSet_iff] at hu ⊢
          rcases hu with ⟨f, rfl⟩
          rw [evalGateList_nil, hcong_one]
          exact ⟨fun i => Fin.elim0 i, evalGateList_nil _⟩
        | cons e es ihM =>
          intro u hu
          rw [mem_layerPermSet_iff] at hu ⊢
          rcases hu with ⟨f, rfl⟩
          rw [evalGateList_cons, hcong_mul]
          obtain ⟨f', hf'⟩ :=
            (mem_layerPermSet_iff).mp (ihM _ ((mem_layerPermSet_iff).mpr ⟨fun i => f i.succ, rfl⟩))
          refine ⟨Fin.cons (f 0) f', ?_⟩
          change evalGateList (castPow2Pair e :: es.map castPow2Pair) (Fin.cons (f 0) f') = _
          rw [evalGateList_cons]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [hf']
          congr 1
          cases f 0
          · simp [hcong_one]
          · simp only [↓reduceIte]
            apply Equiv.Perm.ext
            intro x
            simp only [Equiv.permCongr_apply, Equiv.symm_symm]
            by_cases h1 : ePow x = e.1
            · have hx1 : x = (castPow2Pair e).1 :=
                Fin.ext (by simpa [ePow, castPow2Pair_eq] using congrArg Fin.val h1)
              rw [h1, Equiv.swap_apply_left, hx1, Equiv.swap_apply_left]
              apply Fin.ext; simp [ePow, castPow2Pair_eq]
            · by_cases h2 : ePow x = e.2
              · have hx2 : x = (castPow2Pair e).2 :=
                  Fin.ext (by simpa [ePow, castPow2Pair_eq] using congrArg Fin.val h2)
                rw [h2, Equiv.swap_apply_right, hx2, Equiv.swap_apply_right]
                apply Fin.ext; simp [ePow, castPow2Pair_eq]
              · have hx1 : x ≠ (castPow2Pair e).1 := fun h =>
                  h1 (Fin.ext (by simpa [ePow, castPow2Pair_eq] using congrArg Fin.val h))
                have hx2 : x ≠ (castPow2Pair e).2 := fun h =>
                  h2 (Fin.ext (by simpa [ePow, castPow2Pair_eq] using congrArg Fin.val h))
                rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
                simp [ePow]
      rw [hflat_eq]
      have hres := hpull rawGates σ hσ_mem
      have hback : ePow.symm.permCongr σ = π := by
        ext x; simp [σ, Equiv.permCongr_apply]
      rwa [hback] at hres

end Papers.arxiv_2606_10230
