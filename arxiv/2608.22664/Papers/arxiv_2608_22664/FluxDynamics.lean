module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gombojav O Ariunbold, Vaidyanathan
   Sivaraman, "Time-Resolved Edge Flux on the SU(3) Triangle: A Cooperative-Decay Graph
   Framework with Exact Bateman Solutions", arXiv:2608.22664 (v1),
   https://arxiv.org/abs/2608.22664v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22664.Lattice
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Resolved Edge Flux, Exact Conservation Laws, and Descent Identities

This module formalizes the time-resolved edge-flux dynamics, local and global conservation laws,
channel-resolved cooperative transition rates, radiated intensity, combinatorial depth-descent
identity, and energy-weighted descent identity for cooperative decay of $N$ identical three-level
atoms on the symmetric $\mathrm{SU}(3)$ weight triangle, under standard Lean axioms.

1. **Instantaneous edge flux (`edgeFlux`, `inEdgeFlux`)**:
   outgoing edge flux `Φ_{nm}(q; t) = w_{nm}(q) p(q, t)` for active transitions (`1 ≤ q_m`) and
   `0` otherwise, incoming edge flux `Φ_{nm}(q + e_m - e_n; t)` from predecessor states, bosonic
   product representations (`edgeFlux_eq_channelRate_mul`, `inEdgeFlux_eq_bosonic`), and
   nonnegativity (`edgeFlux_nonneg`, `inEdgeFlux_nonneg`).
2. **Pauli master equation and digraph bridge (`masterEqRhs`, `IsMasterEquationSol`)**:
   gain--loss Pauli master equation on `LatticeState N` across all three topologies (`Topology`)
   and exact identification with the weighted transition-rate digraph generator
   (`masterEqRhs_eq_digraphSum`).
3. **Exact flux conservation and probability conservation (`fluxBalance`,
   `exact_flux_conservation`, `prob_conservation_deriv`, `prob_conservation`)**:
   node-wise equivalence between the Pauli master equation and local incoming-minus-outgoing
   edge-flux balance (`exact_flux_conservation`), yielding time-invariance of total population
   (`prob_conservation`).
4. **Channel-resolved cooperative rates and radiated intensity (`channelIntegratedFlux`,
   `totalCooperativeRate`, `radiatedIntensity`)**:
   per-channel integrated fluxes `R_{nm}(t)`, total transition-count rate `R_tot(t)`,
   energy-weighted radiated intensity `I(t)`, digraph rate-sum equivalence
   (`totalCooperativeRate_eq_sum_decayRate`), and equally spaced Ladder proportionality
   (`radiatedIntensity_ladder_equallySpaced`).
5. **Depth-descent identity (`meanDepth`, `depth_descent_identity`,
   `depth_descent_identity_of_linearDepth`)**:
   exact identity `d⟨Φ_d⟩/dt = -R_tot(t)` for any uniformly leveled linear depth function and
   canonical `topologyDepth`.
6. **Energy-weighted descent identity and Agarwal cross-check (`excitationEnergy`, `meanEnergy`,
   `energy_weighted_descent_identity`, `radiatedIntensity_eq_agarwal_sum`)**:
   exact identity `d⟨E⟩/dt = -I(t)` for arbitrary atomic level energies `E : Fin 3 → ℝ`, together
   with the state-resolved Agarwal sum cross-check and a single-atom Ladder trajectory witness.

## Main declarations

- `edgeFlux`, `edgeFlux_def`, `edgeFlux_apply_pos`, `edgeFlux_apply_zero`,
  `edgeFlux_eq_channelRate_mul`, `edgeFlux_nonneg`
- `inEdgeFlux`, `inEdgeFlux_def`, `inEdgeFlux_apply_pos`, `inEdgeFlux_apply_zero`,
  `inEdgeFlux_eq_bosonic`, `inEdgeFlux_nonneg`
- `masterEqRhs`, `masterEqRhs_def`, `masterEqRhs_apply`, `IsMasterEquationSol`,
  `isMasterEquationSol_def`, `isMasterEquationSol_iff`, `masterEqRhs_eq_digraphSum`
- `fluxBalance`, `fluxBalance_def`, `fluxBalance_apply`, `masterEqRhs_eq_fluxBalance`,
  `exact_flux_conservation`, `prob_conservation_deriv`, `prob_conservation`
- `channelIntegratedFlux`, `channelIntegratedFlux_def`, `channelIntegratedFlux_apply`,
  `totalCooperativeRate`, `totalCooperativeRate_def`, `totalCooperativeRate_apply`,
  `radiatedIntensity`, `radiatedIntensity_def`, `radiatedIntensity_apply`,
  `totalCooperativeRate_eq_sum_decayRate`, `radiatedIntensity_ladder_equallySpaced`
- `meanDepth`, `meanDepth_def`, `meanDepth_apply`, `depth_descent_identity_of_isUniformlyLeveled`,
  `depth_descent_identity`, `deriv_meanDepth_eq`, `totalCooperativeRate_eq_neg_deriv_meanDepth`,
  `depth_descent_identity_of_linearDepth`
- `excitationEnergy`, `excitationEnergy_def`, `excitationEnergy_apply`,
  `excitationEnergy_stepState`, `meanEnergy`, `meanEnergy_def`, `meanEnergy_apply`,
  `energy_weighted_descent_identity`, `deriv_meanEnergy_eq`,
  `radiatedIntensity_eq_neg_deriv_meanEnergy`, `radiatedIntensity_eq_agarwal_sum`
- `singleAtomLadderTrajectory`, `singleAtomLadderTrajectory_def`,
  `singleAtomLadderTrajectory_apply`, `singleAtomLadderTrajectory_isMasterEquationSol`

## Source correspondence

- `TREF_SU3_Ariunbold_Vaidy_Arxiv.tex` (`arXiv:2608.22664v1`):
  - Section 2.1: `masterEqRhs`, `IsMasterEquationSol`,
    `masterEqRhs_eq_digraphSum`.
  - Section 2.2: `edgeFlux`, `inEdgeFlux`,
    `edgeFlux_eq_channelRate_mul`, `inEdgeFlux_eq_bosonic`, `edgeFlux_nonneg`.
  - Section 2.3: `fluxBalance`, `exact_flux_conservation`,
    `prob_conservation_deriv`, `prob_conservation`, `channelIntegratedFlux`,
    `totalCooperativeRate`, `radiatedIntensity`, `totalCooperativeRate_eq_sum_decayRate`,
    `radiatedIntensity_ladder_equallySpaced`.
  - Section 2.4: `meanDepth`,
    `depth_descent_identity_of_isUniformlyLeveled`, `depth_descent_identity`, `deriv_meanDepth_eq`,
    `totalCooperativeRate_eq_neg_deriv_meanDepth`, `depth_descent_identity_of_linearDepth`.
  - Section 2.5: `excitationEnergy`,
    `excitationEnergy_stepState`, `meanEnergy`, `energy_weighted_descent_identity`,
    `deriv_meanEnergy_eq`, `radiatedIntensity_eq_neg_deriv_meanEnergy`,
    `radiatedIntensity_eq_agarwal_sum`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2608_22664

/-! ### Section 1: Instantaneous Outgoing and Incoming Edge Fluxes -/

section EdgeFlux

/-- Instantaneous outgoing edge flux `Φ_{nm}(q; t) = w_{nm}(q) p(q, t)` along channel `m → n`
at occupation state `s` and time `t` when `1 ≤ s.q m`, and `0` otherwise. -/
def edgeFlux {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ) (p : LatticeState N → ℝ → ℝ)
    (m n : Fin 3) (s : LatticeState N) (t : ℝ) : ℝ :=
  if 1 ≤ s.q m then channelRate Γ m n s * p s t else 0

/-- Definitional unfolding of `edgeFlux`. -/
lemma edgeFlux_def {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ) (p : LatticeState N → ℝ → ℝ)
    (m n : Fin 3) (s : LatticeState N) (t : ℝ) :
    edgeFlux Γ p m n s t = if 1 ≤ s.q m then channelRate Γ m n s * p s t else 0 := rfl

/-- When the emitting level `m` is occupied (`1 ≤ s.q m`), `edgeFlux` equals
`channelRate Γ m n s * p s t`. -/
@[simp] theorem edgeFlux_apply_pos {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ) (p : LatticeState N → ℝ → ℝ)
    {m : Fin 3} (n : Fin 3) {s : LatticeState N} (hm : 1 ≤ s.q m) (t : ℝ) :
    edgeFlux Γ p m n s t = channelRate Γ m n s * p s t := by
  rw [edgeFlux_def]
  exact ite_eq_left hm

/-- When the emitting level `m` is empty (`s.q m = 0`), `edgeFlux` vanishes. -/
@[simp] theorem edgeFlux_apply_zero {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ) (p : LatticeState N → ℝ → ℝ)
    {m : Fin 3} (n : Fin 3) {s : LatticeState N} (hm : s.q m = 0) (t : ℝ) :
    edgeFlux Γ p m n s t = 0 := by
  rw [edgeFlux_def]
  exact ite_eq_right (by omega)

/-- Because `channelRate Γ m n s = 0` when `s.q m = 0`, `edgeFlux Γ p m n s t` always equals
`channelRate Γ m n s * p s t`. -/
theorem edgeFlux_eq_channelRate_mul {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (m n : Fin 3) (s : LatticeState N) (t : ℝ) :
    edgeFlux Γ p m n s t = channelRate Γ m n s * p s t := by
  by_cases hm : 1 ≤ s.q m
  · exact edgeFlux_apply_pos Γ p n hm t
  · have hm0 : s.q m = 0 := by omega
    rw [edgeFlux_apply_zero Γ p n hm0 t, channelRate_eq_zero_of_q_eq_zero Γ n hm0, zero_mul]

/-- When `0 ≤ Γ n m` and `0 ≤ p s t`, the instantaneous outgoing edge flux `edgeFlux Γ p m n s t`
is nonnegative. -/
theorem edgeFlux_nonneg {N : ℕ} {Γ : Fin 3 → Fin 3 → ℝ} {p : LatticeState N → ℝ → ℝ}
    {m n : Fin 3} {s : LatticeState N} {t : ℝ} (hΓ : 0 ≤ Γ n m) (hp : 0 ≤ p s t) :
    0 ≤ edgeFlux Γ p m n s t := by
  rw [edgeFlux_eq_channelRate_mul]
  exact mul_nonneg (channelRate_nonneg hΓ s) hp

/-- Instantaneous incoming edge flux `Φ_{nm}(q + e_m - e_n; t)` into state `s` along channel
`m → n` (`m ≠ n`), equal to the outgoing flux from `s.predState m n hmn h` when `1 ≤ s.q n` and
`0` otherwise. -/
def inEdgeFlux {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ) (p : LatticeState N → ℝ → ℝ)
    (m n : Fin 3) (hmn : m ≠ n) (s : LatticeState N) (t : ℝ) : ℝ :=
  if h : 1 ≤ s.q n then edgeFlux Γ p m n (s.predState m n hmn h) t else 0

/-- Definitional unfolding of `inEdgeFlux`. -/
lemma inEdgeFlux_def {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ) (p : LatticeState N → ℝ → ℝ)
    (m n : Fin 3) (hmn : m ≠ n) (s : LatticeState N) (t : ℝ) :
    inEdgeFlux Γ p m n hmn s t =
      if h : 1 ≤ s.q n then edgeFlux Γ p m n (s.predState m n hmn h) t else 0 := rfl

/-- When `1 ≤ s.q n`, `inEdgeFlux` evaluates to the outgoing flux from `s.predState m n hmn hn`. -/
@[simp] theorem inEdgeFlux_apply_pos {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) {m n : Fin 3} (hmn : m ≠ n) {s : LatticeState N}
    (hn : 1 ≤ s.q n) (t : ℝ) :
    inEdgeFlux Γ p m n hmn s t = edgeFlux Γ p m n (s.predState m n hmn hn) t := by
  rw [inEdgeFlux_def]
  exact dite_eq_left hn

/-- When the receiving level `n` is empty (`s.q n = 0`), `inEdgeFlux` vanishes. -/
@[simp] theorem inEdgeFlux_apply_zero {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) {m n : Fin 3} (hmn : m ≠ n) {s : LatticeState N}
    (hn : s.q n = 0) (t : ℝ) :
    inEdgeFlux Γ p m n hmn s t = 0 := by
  rw [inEdgeFlux_def]
  exact dite_eq_right (by omega)

/-- Explicit bosonic product formula for `inEdgeFlux` in terms of the target state occupations
`s.q n` and `s.q m + 1`. -/
theorem inEdgeFlux_eq_bosonic {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ) (p : LatticeState N → ℝ → ℝ)
    (m n : Fin 3) (hmn : m ≠ n) (s : LatticeState N) (t : ℝ) :
    inEdgeFlux Γ p m n hmn s t =
      if h : 1 ≤ s.q n then
        Γ n m * (s.q n : ℝ) * ((s.q m : ℝ) + 1) * p (s.predState m n hmn h) t
      else 0 := by
  rw [inEdgeFlux_def]
  split_ifs with hn
  · rw [edgeFlux_apply_pos Γ p n (s.one_le_q_left_predState m n hmn hn) t,
      channelRate_apply, LatticeState.predState_q_self_left,
      LatticeState.predState_q_self_right]
    have hsub : ((s.q n - 1 : ℕ) : ℝ) + 1 = (s.q n : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
    rw [Nat.cast_add, Nat.cast_one, hsub]
    ring
  · rfl

/-- When `0 ≤ Γ n m` and `p · t` is nonnegative across all lattice states, `inEdgeFlux` is
nonnegative. -/
theorem inEdgeFlux_nonneg {N : ℕ} {Γ : Fin 3 → Fin 3 → ℝ} {p : LatticeState N → ℝ → ℝ}
    {m n : Fin 3} (hmn : m ≠ n) {s : LatticeState N} {t : ℝ} (hΓ : 0 ≤ Γ n m)
    (hp : ∀ u : LatticeState N, 0 ≤ p u t) :
    0 ≤ inEdgeFlux Γ p m n hmn s t := by
  by_cases hn : 1 ≤ s.q n
  · rw [inEdgeFlux_apply_pos Γ p hmn hn t]
    exact edgeFlux_nonneg hΓ (hp _)
  · have hn0 : s.q n = 0 := by omega
    rw [inEdgeFlux_apply_zero Γ p hmn hn0 t]

end EdgeFlux

/-! ### Section 2: Pauli Master Equation, Digraph Bridge, and Flux Conservation -/

section MasterEquationAndConservation

/-- Right-hand side of the Pauli master equation at occupation state `s` and time `t` for
topology `τ` and single-atom decay rates `Γ`. -/
def masterEqRhs {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (s : LatticeState N) (t : ℝ) : ℝ :=
  ∑ mn ∈ τ.channels.attach,
    ((if h : 1 ≤ s.q mn.1.2 then
        Γ mn.1.2 mn.1.1 * (s.q mn.1.2 : ℝ) * ((s.q mn.1.1 : ℝ) + 1) *
          p (s.predState mn.1.1 mn.1.2 (τ.ne_of_mem_channels mn.2) h) t
      else 0) -
      Γ mn.1.2 mn.1.1 * (s.q mn.1.1 : ℝ) * ((s.q mn.1.2 : ℝ) + 1) * p s t)

/-- Definitional unfolding of `masterEqRhs`. -/
lemma masterEqRhs_def {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (s : LatticeState N) (t : ℝ) :
    masterEqRhs τ Γ p s t =
      ∑ mn ∈ τ.channels.attach,
        ((if h : 1 ≤ s.q mn.1.2 then
            Γ mn.1.2 mn.1.1 * (s.q mn.1.2 : ℝ) * ((s.q mn.1.1 : ℝ) + 1) *
              p (s.predState mn.1.1 mn.1.2 (τ.ne_of_mem_channels mn.2) h) t
          else 0) -
          Γ mn.1.2 mn.1.1 * (s.q mn.1.1 : ℝ) * ((s.q mn.1.2 : ℝ) + 1) * p s t) := rfl

/-- Evaluation of `masterEqRhs τ Γ p s t` as a channel gain--loss sum. -/
theorem masterEqRhs_apply {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (s : LatticeState N) (t : ℝ) :
    masterEqRhs τ Γ p s t =
      ∑ mn ∈ τ.channels.attach,
        ((if h : 1 ≤ s.q mn.1.2 then
            Γ mn.1.2 mn.1.1 * (s.q mn.1.2 : ℝ) * ((s.q mn.1.1 : ℝ) + 1) *
              p (s.predState mn.1.1 mn.1.2 (τ.ne_of_mem_channels mn.2) h) t
          else 0) -
          Γ mn.1.2 mn.1.1 * (s.q mn.1.1 : ℝ) * ((s.q mn.1.2 : ℝ) + 1) * p s t) := rfl

/-- Predicate asserting that `p : LatticeState N → ℝ → ℝ` is a global solution to the Pauli
master equation for topology `τ` and single-atom rates `Γ`. -/
def IsMasterEquationSol {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) : Prop :=
  ∀ (s : LatticeState N) (t : ℝ), HasDerivAt (p s) (masterEqRhs τ Γ p s t) t

/-- Definitional unfolding of `IsMasterEquationSol`. -/
lemma isMasterEquationSol_def {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) :
    IsMasterEquationSol τ Γ p =
      ∀ (s : LatticeState N) (t : ℝ), HasDerivAt (p s) (masterEqRhs τ Γ p s t) t := rfl

/-- Characterization of `IsMasterEquationSol τ Γ p` via pointwise derivatives `HasDerivAt`. -/
@[grind =] theorem isMasterEquationSol_iff {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) :
    IsMasterEquationSol τ Γ p ↔
      ∀ (s : LatticeState N) (t : ℝ), HasDerivAt (p s) (masterEqRhs τ Γ p s t) t := .rfl

/-- Node-wise net edge-flux balance (incoming flux minus outgoing flux) at state `s` and time `t`
for topology `τ` and single-atom rates `Γ`. -/
def fluxBalance {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (s : LatticeState N) (t : ℝ) : ℝ :=
  (∑ mn ∈ τ.channels.attach, inEdgeFlux Γ p mn.1.1 mn.1.2 (τ.ne_of_mem_channels mn.2) s t) -
    (∑ mn ∈ τ.channels, edgeFlux Γ p mn.1 mn.2 s t)

/-- Definitional unfolding of `fluxBalance`. -/
lemma fluxBalance_def {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (s : LatticeState N) (t : ℝ) :
    fluxBalance τ Γ p s t =
      (∑ mn ∈ τ.channels.attach,
          inEdgeFlux Γ p mn.1.1 mn.1.2 (τ.ne_of_mem_channels mn.2) s t) -
        (∑ mn ∈ τ.channels, edgeFlux Γ p mn.1 mn.2 s t) := rfl

/-- Evaluation of `fluxBalance τ Γ p s t` as incoming minus outgoing edge fluxes. -/
theorem fluxBalance_apply {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (s : LatticeState N) (t : ℝ) :
    fluxBalance τ Γ p s t =
      (∑ mn ∈ τ.channels.attach,
          inEdgeFlux Γ p mn.1.1 mn.1.2 (τ.ne_of_mem_channels mn.2) s t) -
        (∑ mn ∈ τ.channels, edgeFlux Γ p mn.1 mn.2 s t) := rfl

/-- Algebraic equivalence between the Pauli master equation right-hand side `masterEqRhs` and the
node-wise incoming-minus-outgoing edge-flux balance `fluxBalance`. -/
theorem masterEqRhs_eq_fluxBalance {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (s : LatticeState N) (t : ℝ) :
    masterEqRhs τ Γ p s t = fluxBalance τ Γ p s t := by
  rw [masterEqRhs_apply, fluxBalance_apply, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun mn _ ↦ ?_
    exact (inEdgeFlux_eq_bosonic Γ p mn.1.1 mn.1.2 (τ.ne_of_mem_channels mn.2) s t).symm
  · rw [← Finset.sum_attach τ.channels (fun mn ↦ edgeFlux Γ p mn.1 mn.2 s t)]
    refine Finset.sum_congr rfl fun mn _ ↦ ?_
    rw [edgeFlux_eq_channelRate_mul, channelRate_apply]

/-- Exact local flux conservation: `p` solves the Pauli master equation if and only if at every
lattice state `s` and time `t`, `dp(s, t)/dt` equals `fluxBalance τ Γ p s t`. -/
theorem exact_flux_conservation {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) :
    IsMasterEquationSol τ Γ p ↔
      ∀ (s : LatticeState N) (t : ℝ), HasDerivAt (p s) (fluxBalance τ Γ p s t) t := by
  rw [isMasterEquationSol_iff]
  exact forall₂_congr fun s t ↦ by rw [masterEqRhs_eq_fluxBalance]

private theorem sum_channelDigraph_adj_mul {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) {m n : Fin 3} (hmn : m ≠ n) (s : LatticeState N)
    (t : ℝ) :
    (∑ u : LatticeState N,
      if (channelDigraph m n N).Adj u s then channelRate Γ m n u * p u t else 0) =
      inEdgeFlux Γ p m n hmn s t := by
  by_cases hn : 1 ≤ s.q n
  · let u₀ : LatticeState N := s.predState m n hmn hn
    have hadj₀ : (channelDigraph m n N).Adj u₀ s :=
      (channelDigraph_adj m n N u₀ s).mpr
        ⟨hmn, s.one_le_q_left_predState m n hmn hn, (s.stepState_predState m n hmn hn).symm⟩
    rw [Finset.sum_eq_single_of_mem u₀ (Finset.mem_univ u₀)]
    · rw [ite_eq_left hadj₀, inEdgeFlux_apply_pos Γ p hmn hn t, edgeFlux_eq_channelRate_mul]
    · intro u _ hu
      rw [ite_eq_right_iff]
      intro hadj
      rcases (channelDigraph_adj m n N u s).mp hadj with ⟨_, hm, hs⟩
      have heq : u.stepState m n hmn hm = u₀.stepState m n hmn
          (s.one_le_q_left_predState m n hmn hn) :=
        hs.symm.trans (s.stepState_predState m n hmn hn).symm
      exact (hu (stepState_inj_state hmn hm _ heq)).elim
  · have hn0 : s.q n = 0 := by omega
    rw [inEdgeFlux_apply_zero Γ p hmn hn0 t]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [ite_eq_right_iff]
    intro hadj
    rcases (channelDigraph_adj m n N u s).mp hadj with ⟨_, hm, hs⟩
    have hq : s.q n = u.q n + 1 := by rw [hs, LatticeState.stepState_q_self_right]
    omega

private theorem sum_decayRate_mul {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (s : LatticeState N) (t : ℝ) :
    (∑ u : LatticeState N, decayRate τ Γ u s * p u t) =
      ∑ mn ∈ τ.channels.attach,
        inEdgeFlux Γ p mn.1.1 mn.1.2 (τ.ne_of_mem_channels mn.2) s t := by
  classical
  simp_rw [decayRate_def, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm, ← Finset.sum_attach τ.channels]
  refine Finset.sum_congr rfl fun mn _ ↦ ?_
  convert sum_channelDigraph_adj_mul Γ p (τ.ne_of_mem_channels mn.2) s t

/-- Equivalence between `masterEqRhs τ Γ p s t` and the weighted digraph master-equation
generator sum `(∑ u, decayRate τ Γ u s * p u t) - Digraph.exitRate (decayRate τ Γ) s * p s t`. -/
theorem masterEqRhs_eq_digraphSum {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (s : LatticeState N) (t : ℝ) :
    masterEqRhs τ Γ p s t =
      (∑ u : LatticeState N, decayRate τ Γ u s * p u t) -
        Digraph.exitRate (decayRate τ Γ) s * p s t := by
  rw [masterEqRhs_eq_fluxBalance, fluxBalance_apply, sum_decayRate_mul]
  congr 1
  rw [exitRate_decayRate_eq_totalExitRate, totalExitRate_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun mn _ ↦ ?_
  exact edgeFlux_eq_channelRate_mul Γ p mn.1 mn.2 s t

private theorem decayRate_self {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (u : LatticeState N) : decayRate τ Γ u u = 0 := by
  refine decayRate_eq_zero_of_not_adj τ Γ fun hadj ↦ ?_
  have heq := (isUniformlyLeveled_topologicalDecayDigraph τ N).eq_add_one_of_adj hadj
  omega

/-- Differential probability conservation: for any solution `p` of the Pauli master equation,
the time derivative of the total population `∑ s, p s t` vanishes identically. -/
theorem prob_conservation_deriv {N : ℕ} {τ : Topology} {Γ : Fin 3 → Fin 3 → ℝ}
    {p : LatticeState N → ℝ → ℝ} (hp : IsMasterEquationSol τ Γ p) (t : ℝ) :
    HasDerivAt (fun r ↦ ∑ s : LatticeState N, p s r) 0 t := by
  refine Digraph.hasDerivAt_sum_eq_zero_of_masterEq (decayRate_self τ Γ) fun s ↦ ?_
  rw [← masterEqRhs_eq_digraphSum]
  exact hp s t

/-- Global probability conservation: for any solution `p` of the Pauli master equation, the total
population `∑ s, p s t` equals `∑ s, p s 0` for all `t : ℝ`. -/
theorem prob_conservation {N : ℕ} {τ : Topology} {Γ : Fin 3 → Fin 3 → ℝ}
    {p : LatticeState N → ℝ → ℝ} (hp : IsMasterEquationSol τ Γ p) (t : ℝ) :
    ∑ s : LatticeState N, p s t = ∑ s : LatticeState N, p s 0 := by
  refine Digraph.sum_eq_const_of_masterEq (decayRate_self τ Γ) (fun s r ↦ ?_) t
  rw [← masterEqRhs_eq_digraphSum]
  exact hp s r

end MasterEquationAndConservation

/-! ### Section 3: Channel-Resolved Cooperative Rates and Radiated Intensity -/

section CooperativeRatesAndIntensity

/-- Channel-resolved integrated flux `R_{nm}(t) = ∑ s, Φ_{nm}(s; t)` along channel `m → n` at
time `t`. -/
def channelIntegratedFlux {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (m n : Fin 3) (t : ℝ) : ℝ :=
  ∑ s : LatticeState N, edgeFlux Γ p m n s t

/-- Definitional unfolding of `channelIntegratedFlux`. -/
lemma channelIntegratedFlux_def {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (m n : Fin 3) (t : ℝ) :
    channelIntegratedFlux Γ p m n t = ∑ s : LatticeState N, edgeFlux Γ p m n s t := rfl

/-- Evaluation of `channelIntegratedFlux Γ p m n t` as a lattice sum of edge fluxes. -/
theorem channelIntegratedFlux_apply {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (m n : Fin 3) (t : ℝ) :
    channelIntegratedFlux Γ p m n t = ∑ s : LatticeState N, edgeFlux Γ p m n s t := rfl

/-- Expression of `channelIntegratedFlux` as `∑ s, channelRate Γ m n s * p s t`. -/
theorem channelIntegratedFlux_eq_sum_channelRate {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (m n : Fin 3) (t : ℝ) :
    channelIntegratedFlux Γ p m n t = ∑ s : LatticeState N, channelRate Γ m n s * p s t := by
  rw [channelIntegratedFlux_apply]
  exact Finset.sum_congr rfl fun s _ ↦ edgeFlux_eq_channelRate_mul Γ p m n s t

/-- Total cooperative transition rate `R_tot(t) = ∑ (m → n) ∈ τ.channels, R_{nm}(t)` counting
all photon emission transitions per unit time. -/
def totalCooperativeRate {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ mn ∈ τ.channels, channelIntegratedFlux Γ p mn.1 mn.2 t

/-- Definitional unfolding of `totalCooperativeRate`. -/
lemma totalCooperativeRate_def {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (t : ℝ) :
    totalCooperativeRate τ Γ p t =
      ∑ mn ∈ τ.channels, channelIntegratedFlux Γ p mn.1 mn.2 t := rfl

/-- Evaluation of `totalCooperativeRate τ Γ p t` as a sum over open channels. -/
theorem totalCooperativeRate_apply {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (t : ℝ) :
    totalCooperativeRate τ Γ p t =
      ∑ mn ∈ τ.channels, channelIntegratedFlux Γ p mn.1 mn.2 t := rfl

/-- Explicit two-channel expansion of `totalCooperativeRate` for the Ladder topology. -/
@[simp] theorem totalCooperativeRate_ladder {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (t : ℝ) :
    totalCooperativeRate .ladder Γ p t =
      channelIntegratedFlux Γ p 0 1 t + channelIntegratedFlux Γ p 1 2 t := by
  rw [totalCooperativeRate_apply, Topology.channels_ladder, Finset.sum_pair (by decide)]

/-- Explicit two-channel expansion of `totalCooperativeRate` for the Lambda topology. -/
@[simp] theorem totalCooperativeRate_lambda {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (t : ℝ) :
    totalCooperativeRate .lambda Γ p t =
      channelIntegratedFlux Γ p 0 1 t + channelIntegratedFlux Γ p 0 2 t := by
  rw [totalCooperativeRate_apply, Topology.channels_lambda, Finset.sum_pair (by decide)]

/-- Explicit two-channel expansion of `totalCooperativeRate` for the Vee topology. -/
@[simp] theorem totalCooperativeRate_vee {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (t : ℝ) :
    totalCooperativeRate .vee Γ p t =
      channelIntegratedFlux Γ p 0 2 t + channelIntegratedFlux Γ p 1 2 t := by
  rw [totalCooperativeRate_apply, Topology.channels_vee, Finset.sum_pair (by decide)]

/-- Equivalence between `totalCooperativeRate τ Γ p t` and the total digraph jump rate
`∑ u, ∑ v, decayRate τ Γ u v * p u t`. -/
theorem totalCooperativeRate_eq_sum_decayRate {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (t : ℝ) :
    totalCooperativeRate τ Γ p t =
      ∑ u : LatticeState N, ∑ v : LatticeState N, decayRate τ Γ u v * p u t := by
  rw [totalCooperativeRate_apply]
  simp_rw [channelIntegratedFlux_eq_sum_channelRate]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_mul, ← totalExitRate_apply, ← exitRate_decayRate_eq_totalExitRate,
    Digraph.exitRate_apply, Finset.sum_mul]

/-- Instantaneous radiated intensity `I(t) = ∑ (m → n) ∈ τ.channels, (E_m - E_n) * R_{nm}(t)`
weighted by the transition photon energies `E_m - E_n`. -/
def radiatedIntensity {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (E : Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ mn ∈ τ.channels, (E mn.1 - E mn.2) * channelIntegratedFlux Γ p mn.1 mn.2 t

/-- Definitional unfolding of `radiatedIntensity`. -/
lemma radiatedIntensity_def {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (E : Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (t : ℝ) :
    radiatedIntensity τ Γ E p t =
      ∑ mn ∈ τ.channels, (E mn.1 - E mn.2) * channelIntegratedFlux Γ p mn.1 mn.2 t := rfl

/-- Evaluation of `radiatedIntensity τ Γ E p t` as a sum over open channels. -/
theorem radiatedIntensity_apply {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (E : Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (t : ℝ) :
    radiatedIntensity τ Γ E p t =
      ∑ mn ∈ τ.channels, (E mn.1 - E mn.2) * channelIntegratedFlux Γ p mn.1 mn.2 t := rfl

/-- Explicit two-channel expansion of `radiatedIntensity` for the Ladder topology. -/
@[simp] theorem radiatedIntensity_ladder {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ) (E : Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (t : ℝ) :
    radiatedIntensity .ladder Γ E p t =
      (E 0 - E 1) * channelIntegratedFlux Γ p 0 1 t +
        (E 1 - E 2) * channelIntegratedFlux Γ p 1 2 t := by
  rw [radiatedIntensity_apply, Topology.channels_ladder, Finset.sum_pair (by decide)]

/-- Explicit two-channel expansion of `radiatedIntensity` for the Lambda topology. -/
@[simp] theorem radiatedIntensity_lambda {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ) (E : Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (t : ℝ) :
    radiatedIntensity .lambda Γ E p t =
      (E 0 - E 1) * channelIntegratedFlux Γ p 0 1 t +
        (E 0 - E 2) * channelIntegratedFlux Γ p 0 2 t := by
  rw [radiatedIntensity_apply, Topology.channels_lambda, Finset.sum_pair (by decide)]

/-- Explicit two-channel expansion of `radiatedIntensity` for the Vee topology. -/
@[simp] theorem radiatedIntensity_vee {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ) (E : Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (t : ℝ) :
    radiatedIntensity .vee Γ E p t =
      (E 0 - E 2) * channelIntegratedFlux Γ p 0 2 t +
        (E 1 - E 2) * channelIntegratedFlux Γ p 1 2 t := by
  rw [radiatedIntensity_apply, Topology.channels_vee, Finset.sum_pair (by decide)]

/-- For an equally spaced Ladder cascade (`E 0 - E 1 = ω` and `E 1 - E 2 = ω`), the radiated
intensity equals `ω * totalCooperativeRate .ladder Γ p t`. -/
theorem radiatedIntensity_ladder_equallySpaced {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ)
    {E : Fin 3 → ℝ} {ω : ℝ} (h01 : E 0 - E 1 = ω) (h12 : E 1 - E 2 = ω)
    (p : LatticeState N → ℝ → ℝ) (t : ℝ) :
    radiatedIntensity .ladder Γ E p t = ω * totalCooperativeRate .ladder Γ p t := by
  rw [radiatedIntensity_ladder, totalCooperativeRate_ladder, h01, h12]
  ring

end CooperativeRatesAndIntensity

/-! ### Section 4: Depth-Descent Identity -/

section DepthDescent

/-- Mean graph depth `⟨Φ_d⟩(t) = ∑ s, topologyDepth τ N s * p(s, t)` of the atomic ensemble at
time `t`. -/
def meanDepth {N : ℕ} (τ : Topology) (p : LatticeState N → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ s : LatticeState N, (topologyDepth τ N s : ℝ) * p s t

/-- Definitional unfolding of `meanDepth`. -/
lemma meanDepth_def {N : ℕ} (τ : Topology) (p : LatticeState N → ℝ → ℝ) (t : ℝ) :
    meanDepth τ p t = ∑ s : LatticeState N, (topologyDepth τ N s : ℝ) * p s t := rfl

/-- Evaluation of `meanDepth τ p t` as a depth-weighted lattice sum. -/
theorem meanDepth_apply {N : ℕ} (τ : Topology) (p : LatticeState N → ℝ → ℝ) (t : ℝ) :
    meanDepth τ p t = ∑ s : LatticeState N, (topologyDepth τ N s : ℝ) * p s t := rfl

private lemma hasDerivAt_digraphMasterEq {N : ℕ} {τ : Topology}
    {Γ : Fin 3 → Fin 3 → ℝ} {p : LatticeState N → ℝ → ℝ}
    (hp : IsMasterEquationSol τ Γ p) (t : ℝ) (u : LatticeState N) :
    HasDerivAt (p u)
      ((∑ q : LatticeState N, decayRate τ Γ q u * p q t) -
        Digraph.exitRate (decayRate τ Γ) u * p u t) t := by
  rw [← masterEqRhs_eq_digraphSum]
  exact hp u t

/-- Depth-descent identity for any uniform leveling `Φ : LatticeState N → ℕ` of
`topologicalDecayDigraph τ N` (`Digraph.IsUniformlyLeveled`). -/
theorem depth_descent_identity_of_isUniformlyLeveled {N : ℕ} {τ : Topology}
    {Γ : Fin 3 → Fin 3 → ℝ} {p : LatticeState N → ℝ → ℝ}
    (hp : IsMasterEquationSol τ Γ p) {Φ : LatticeState N → ℕ}
    (hΦ : (topologicalDecayDigraph τ N).IsUniformlyLeveled Φ) (t : ℝ) :
    HasDerivAt (fun r ↦ ∑ s : LatticeState N, (Φ s : ℝ) * p s r)
      (-totalCooperativeRate τ Γ p t) t := by
  have hstep : ∀ u v : LatticeState N, decayRate τ Γ u v ≠ 0 → Φ u = Φ v + 1 := by
    intro u v huv
    have hadj : (topologicalDecayDigraph τ N).Adj u v := by
      by_contra hnadj
      exact huv (decayRate_eq_zero_of_not_adj τ Γ hnadj)
    exact hΦ.eq_add_one_of_adj hadj
  have hderiv := Digraph.hasDerivAt_depthSum_of_uniformlyLeveled hstep
    (hasDerivAt_digraphMasterEq hp t)
  rwa [← totalCooperativeRate_eq_sum_decayRate] at hderiv

/-- Depth-descent identity for any uniformly leveled linear depth function `linearDepth c`
(`c m = c n + 1` on every channel `(m, n) ∈ τ.channels`). -/
theorem depth_descent_identity_of_linearDepth {N : ℕ} {τ : Topology}
    {Γ : Fin 3 → Fin 3 → ℝ} {p : LatticeState N → ℝ → ℝ}
    (hp : IsMasterEquationSol τ Γ p) (c : Fin 3 → ℕ)
    (hc : ∀ mn ∈ τ.channels, c mn.1 = c mn.2 + 1) (t : ℝ) :
    HasDerivAt (fun r ↦ ∑ s : LatticeState N, (linearDepth c s : ℝ) * p s r)
      (-totalCooperativeRate τ Γ p t) t := by
  have hlev : (topologicalDecayDigraph τ N).IsUniformlyLeveled (linearDepth c) := by
    rintro u v ⟨mn, hmem, hmn, hm, rfl⟩
    exact (linearDepth_stepState c u hmn hm (hc mn hmem)).symm
  exact depth_descent_identity_of_isUniformlyLeveled hp hlev t

/-- Combinatorial depth-descent identity: along any master-equation solution `p`, the mean
topology depth `meanDepth τ p` has derivative `-totalCooperativeRate τ Γ p t` at time `t`. -/
theorem depth_descent_identity {N : ℕ} {τ : Topology} {Γ : Fin 3 → Fin 3 → ℝ}
    {p : LatticeState N → ℝ → ℝ} (hp : IsMasterEquationSol τ Γ p) (t : ℝ) :
    HasDerivAt (meanDepth τ p) (-totalCooperativeRate τ Γ p t) t := by
  have hlin := depth_descent_identity_of_isUniformlyLeveled hp
    (isUniformlyLeveled_topologicalDecayDigraph τ N) t
  have hfn : (fun r ↦ ∑ s : LatticeState N, (topologyDepth τ N s : ℝ) * p s r) =
      meanDepth τ p := by
    ext r
    rw [meanDepth_apply]
  rwa [hfn] at hlin

/-- Derivative form of the depth-descent identity: `deriv (meanDepth τ p) t =
-totalCooperativeRate τ Γ p t`. -/
theorem deriv_meanDepth_eq {N : ℕ} {τ : Topology} {Γ : Fin 3 → Fin 3 → ℝ}
    {p : LatticeState N → ℝ → ℝ} (hp : IsMasterEquationSol τ Γ p) (t : ℝ) :
    deriv (meanDepth τ p) t = -totalCooperativeRate τ Γ p t :=
  (depth_descent_identity hp t).deriv

/-- Recovery of the total cooperative rate as minus the time derivative of mean depth:
`totalCooperativeRate τ Γ p t = -deriv (meanDepth τ p) t`. -/
theorem totalCooperativeRate_eq_neg_deriv_meanDepth {N : ℕ} {τ : Topology}
    {Γ : Fin 3 → Fin 3 → ℝ} {p : LatticeState N → ℝ → ℝ}
    (hp : IsMasterEquationSol τ Γ p) (t : ℝ) :
    totalCooperativeRate τ Γ p t = -deriv (meanDepth τ p) t := by
  rw [deriv_meanDepth_eq hp t, neg_neg]

end DepthDescent

/-! ### Section 5: Energy-Weighted Descent Identity and Agarwal Cross-Check -/

section EnergyIdentity

/-- Total atomic excitation energy `Ψ(q) = ∑ i, E_i q_i` of occupation state `s` for arbitrary
level energies `E : Fin 3 → ℝ`. -/
def excitationEnergy {N : ℕ} (E : Fin 3 → ℝ) (s : LatticeState N) : ℝ :=
  ∑ i : Fin 3, E i * (s.q i : ℝ)

/-- Definitional unfolding of `excitationEnergy`. -/
lemma excitationEnergy_def {N : ℕ} (E : Fin 3 → ℝ) (s : LatticeState N) :
    excitationEnergy E s = ∑ i : Fin 3, E i * (s.q i : ℝ) := rfl

/-- Evaluation of `excitationEnergy E s` as a three-level weighted sum. -/
@[simp] theorem excitationEnergy_apply {N : ℕ} (E : Fin 3 → ℝ) (s : LatticeState N) :
    excitationEnergy E s = ∑ i : Fin 3, E i * (s.q i : ℝ) := rfl

/-- Explicit three-term expansion of `excitationEnergy E s`. -/
theorem excitationEnergy_eq_add {N : ℕ} (E : Fin 3 → ℝ) (s : LatticeState N) :
    excitationEnergy E s =
      E 0 * (s.q 0 : ℝ) + E 1 * (s.q 1 : ℝ) + E 2 * (s.q 2 : ℝ) := by
  rw [excitationEnergy_apply, Fin.sum_univ_three]

private theorem sum_fin3_split_real (f : Fin 3 → ℝ) {m n : Fin 3} (hmn : m ≠ n) :
    ∑ i : Fin 3, f i = f m + f n + ∑ i ∈ (Finset.univ.erase m).erase n, f i := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ m),
    ← Finset.add_sum_erase (Finset.univ.erase m) f
      (Finset.mem_erase.mpr ⟨hmn.symm, Finset.mem_univ n⟩), add_assoc]

/-- Stepping along channel `m → n` reduces `excitationEnergy E` by `E m - E n`. -/
theorem excitationEnergy_stepState {N : ℕ} (E : Fin 3 → ℝ) (s : LatticeState N)
    {m n : Fin 3} (hmn : m ≠ n) (hm : 1 ≤ s.q m) :
    excitationEnergy E (s.stepState m n hmn hm) = excitationEnergy E s - (E m - E n) := by
  let v := s.stepState m n hmn hm
  have htail : (∑ i ∈ (Finset.univ.erase m).erase n, E i * (v.q i : ℝ)) =
      ∑ i ∈ (Finset.univ.erase m).erase n, E i * (s.q i : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hi
      rw [LatticeState.stepState_q_of_ne s hmn hm hi.2.1 hi.1]
  rw [excitationEnergy_apply, excitationEnergy_apply,
    sum_fin3_split_real (fun i ↦ E i * (v.q i : ℝ)) hmn,
    sum_fin3_split_real (fun i ↦ E i * (s.q i : ℝ)) hmn, htail,
    s.stepState_q_self_left m n hmn hm, s.stepState_q_self_right m n hmn hm,
    Nat.cast_sub hm, Nat.cast_add, Nat.cast_one]
  ring

/-- Ensemble mean atomic excitation energy `⟨E⟩(t) = ∑ s, excitationEnergy E s * p(s, t)` at
time `t`. -/
def meanEnergy {N : ℕ} (E : Fin 3 → ℝ) (p : LatticeState N → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ s : LatticeState N, excitationEnergy E s * p s t

/-- Definitional unfolding of `meanEnergy`. -/
lemma meanEnergy_def {N : ℕ} (E : Fin 3 → ℝ) (p : LatticeState N → ℝ → ℝ) (t : ℝ) :
    meanEnergy E p t = ∑ s : LatticeState N, excitationEnergy E s * p s t := rfl

/-- Evaluation of `meanEnergy E p t` as an energy-weighted lattice sum. -/
theorem meanEnergy_apply {N : ℕ} (E : Fin 3 → ℝ) (p : LatticeState N → ℝ → ℝ) (t : ℝ) :
    meanEnergy E p t = ∑ s : LatticeState N, excitationEnergy E s * p s t := rfl

private theorem sum_weighted_decayRate_eq_radiatedIntensity {N : ℕ} (τ : Topology)
    (Γ : Fin 3 → Fin 3 → ℝ) (E : Fin 3 → ℝ) (p : LatticeState N → ℝ → ℝ) (t : ℝ) :
    (∑ u : LatticeState N, ∑ v : LatticeState N,
      (excitationEnergy E u - excitationEnergy E v) * decayRate τ Γ u v * p u t) =
      radiatedIntensity τ Γ E p t := by
  classical
  simp_rw [decayRate_def, Finset.mul_sum, Finset.sum_mul]
  have hterm : ∀ u v : LatticeState N, ∀ mn : Fin 3 × Fin 3,
      (excitationEnergy E u - excitationEnergy E v) *
        (if (channelDigraph mn.1 mn.2 N).Adj u v then channelRate Γ mn.1 mn.2 u else 0) *
        p u t =
      if (channelDigraph mn.1 mn.2 N).Adj u v then
        (excitationEnergy E u - excitationEnergy E v) * channelRate Γ mn.1 mn.2 u * p u t
      else 0 := fun u v mn ↦ by split_ifs <;> ring
  simp_rw [hterm]
  have hswap : ∀ u : LatticeState N,
      (∑ v : LatticeState N, ∑ mn ∈ τ.channels,
        if (channelDigraph mn.1 mn.2 N).Adj u v then
          (excitationEnergy E u - excitationEnergy E v) * channelRate Γ mn.1 mn.2 u * p u t
        else 0) =
      ∑ mn ∈ τ.channels, ∑ v : LatticeState N,
        if (channelDigraph mn.1 mn.2 N).Adj u v then
          (excitationEnergy E u - excitationEnergy E v) * channelRate Γ mn.1 mn.2 u * p u t
        else 0 := fun u ↦ Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm, radiatedIntensity_apply]
  refine Finset.sum_congr rfl fun mn hmem ↦ ?_
  have hmn := τ.ne_of_mem_channels hmem
  rw [channelIntegratedFlux_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hm : 1 ≤ u.q mn.1
  · let v₀ : LatticeState N := u.stepState mn.1 mn.2 hmn hm
    have hadj₀ : (channelDigraph mn.1 mn.2 N).Adj u v₀ :=
      (channelDigraph_adj mn.1 mn.2 N u v₀).mpr ⟨hmn, hm, rfl⟩
    rw [Finset.sum_eq_single_of_mem v₀ (Finset.mem_univ v₀)]
    · rw [ite_eq_left hadj₀, excitationEnergy_stepState E u hmn hm,
        edgeFlux_apply_pos Γ p mn.2 hm t]
      ring
    · intro v _ hv
      rw [ite_eq_right_iff]
      intro hadj
      rcases (channelDigraph_adj mn.1 mn.2 N u v).mp hadj with ⟨_, _, rfl⟩
      exact (hv rfl).elim
  · have hm0 : u.q mn.1 = 0 := by omega
    rw [edgeFlux_apply_zero Γ p mn.2 hm0 t, mul_zero]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [ite_eq_right_iff]
    intro hadj
    rcases (channelDigraph_adj mn.1 mn.2 N u v).mp hadj with ⟨_, hm', _⟩
    omega

/-- Energy-weighted descent identity: for arbitrary level energies `E : Fin 3 → ℝ` and any
master-equation solution `p`, the mean excitation energy `meanEnergy E p` has derivative
`-radiatedIntensity τ Γ E p t` at time `t`. -/
theorem energy_weighted_descent_identity {N : ℕ} {τ : Topology} {Γ : Fin 3 → Fin 3 → ℝ}
    {p : LatticeState N → ℝ → ℝ} (hp : IsMasterEquationSol τ Γ p)
    (E : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (meanEnergy E p) (-radiatedIntensity τ Γ E p t) t := by
  have hwtd := Digraph.hasDerivAt_weightedSum_of_masterEq
    (hasDerivAt_digraphMasterEq hp t) (excitationEnergy E)
  have hfn : (fun r ↦ ∑ u : LatticeState N, excitationEnergy E u * p u r) = meanEnergy E p :=
    funext fun r ↦ (meanEnergy_apply E p r).symm
  rw [hfn, sum_weighted_decayRate_eq_radiatedIntensity] at hwtd
  exact hwtd

/-- Derivative form of the energy-weighted descent identity:
`deriv (meanEnergy E p) t = -radiatedIntensity τ Γ E p t`. -/
theorem deriv_meanEnergy_eq {N : ℕ} {τ : Topology} {Γ : Fin 3 → Fin 3 → ℝ}
    {p : LatticeState N → ℝ → ℝ} (hp : IsMasterEquationSol τ Γ p)
    (E : Fin 3 → ℝ) (t : ℝ) :
    deriv (meanEnergy E p) t = -radiatedIntensity τ Γ E p t :=
  (energy_weighted_descent_identity hp E t).deriv

/-- Recovery of the radiated intensity as minus the time derivative of mean excitation energy:
`radiatedIntensity τ Γ E p t = -deriv (meanEnergy E p) t`. -/
theorem radiatedIntensity_eq_neg_deriv_meanEnergy {N : ℕ} {τ : Topology}
    {Γ : Fin 3 → Fin 3 → ℝ} {p : LatticeState N → ℝ → ℝ}
    (hp : IsMasterEquationSol τ Γ p) (E : Fin 3 → ℝ) (t : ℝ) :
    radiatedIntensity τ Γ E p t = -deriv (meanEnergy E p) t := by
  rw [deriv_meanEnergy_eq hp E t, neg_neg]

/-- State-resolved Agarwal cross-check: at every instant `t`, `radiatedIntensity τ Γ E p t` equals
the population-weighted ensemble average of Agarwal's per-state cascade radiation rate
`∑ mn ∈ τ.channels, (E mn.1 - E mn.2) * channelRate Γ mn.1 mn.2 s`. -/
theorem radiatedIntensity_eq_agarwal_sum {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (E : Fin 3 → ℝ) (p : LatticeState N → ℝ → ℝ) (t : ℝ) :
    radiatedIntensity τ Γ E p t =
      ∑ s : LatticeState N,
        p s t * ∑ mn ∈ τ.channels, (E mn.1 - E mn.2) * channelRate Γ mn.1 mn.2 s := by
  rw [radiatedIntensity_apply]
  simp_rw [channelIntegratedFlux_eq_sum_channelRate, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun mn _ ↦ ?_
  ring

end EnergyIdentity

/-! ### Section 6: Single-Atom Cascade Trajectory Witness -/

section Witness

/-- Explicit analytical trajectory for a single three-level atom (`N = 1`) undergoing a
homogeneous Ladder cascade (`Γ 1 0 = γ`, `Γ 2 1 = γ`) initialized in `(1, 0, 0)`. -/
noncomputable def singleAtomLadderTrajectory (γ : ℝ) (s : LatticeState 1) (t : ℝ) : ℝ :=
  if s.q 0 = 1 then Real.exp (-γ * t)
  else if s.q 1 = 1 then γ * t * Real.exp (-γ * t)
  else 1 - (1 + γ * t) * Real.exp (-γ * t)

/-- Definitional unfolding of `singleAtomLadderTrajectory`. -/
lemma singleAtomLadderTrajectory_def (γ : ℝ) (s : LatticeState 1) (t : ℝ) :
    singleAtomLadderTrajectory γ s t =
      if s.q 0 = 1 then Real.exp (-γ * t)
      else if s.q 1 = 1 then γ * t * Real.exp (-γ * t)
      else 1 - (1 + γ * t) * Real.exp (-γ * t) := rfl

/-- Evaluation of `singleAtomLadderTrajectory γ s t`. -/
theorem singleAtomLadderTrajectory_apply (γ : ℝ) (s : LatticeState 1) (t : ℝ) :
    singleAtomLadderTrajectory γ s t =
      if s.q 0 = 1 then Real.exp (-γ * t)
      else if s.q 1 = 1 then γ * t * Real.exp (-γ * t)
      else 1 - (1 + γ * t) * Real.exp (-γ * t) := rfl

private lemma singleAtomLadderTrajectory_top (γ t : ℝ) :
    singleAtomLadderTrajectory γ (LatticeState.topState 1) t = Real.exp (-γ * t) := by
  rw [singleAtomLadderTrajectory_def, LatticeState.topState_q_zero]
  exact ite_eq_left rfl

private lemma singleAtomLadderTrajectory_mid (γ t : ℝ) :
    singleAtomLadderTrajectory γ (LatticeState.darkState 1 1 le_rfl) t =
      γ * t * Real.exp (-γ * t) := by
  rw [singleAtomLadderTrajectory_def, LatticeState.darkState_q_zero,
    ite_eq_right (by omega), LatticeState.darkState_q_one]
  exact ite_eq_left rfl

private lemma singleAtomLadderTrajectory_ground (γ t : ℝ) :
    singleAtomLadderTrajectory γ (LatticeState.groundState 1) t =
      1 - (1 + γ * t) * Real.exp (-γ * t) := by
  rw [singleAtomLadderTrajectory_def, LatticeState.groundState_q_zero,
    ite_eq_right (by omega), LatticeState.groundState_q_one]
  exact ite_eq_right (by omega)

private lemma singleAtom_cases (s : LatticeState 1) :
    s = LatticeState.topState 1 ∨
      s = LatticeState.darkState 1 1 le_rfl ∨
      s = LatticeState.groundState 1 := by
  have hsum := s.sum_eq
  by_cases h0 : s.q 0 = 1
  · left; rw [LatticeState.eq_topState_iff]; omega
  · by_cases h1 : s.q 1 = 1
    · right; left; ext i
      rcases i with ⟨_ | _ | _ | _, _⟩
      · change s.q 0 = (LatticeState.darkState 1 1 le_rfl).q 0
        rw [LatticeState.darkState_q_zero]; omega
      · change s.q 1 = (LatticeState.darkState 1 1 le_rfl).q 1
        rw [LatticeState.darkState_q_one, h1]
      · change s.q 2 = (LatticeState.darkState 1 1 le_rfl).q 2
        rw [LatticeState.darkState_q_two]; omega
      · omega
    · right; right; rw [LatticeState.eq_groundState_iff]; omega

private lemma predState_ladder_mid_01 (h : 1 ≤ (LatticeState.darkState 1 1 le_rfl).q 1) :
    (LatticeState.darkState 1 1 le_rfl).predState 0 1 (by decide) h =
      LatticeState.topState 1 := by
  rw [LatticeState.eq_topState_iff]
  refine ⟨?_, ?_⟩
  · rw [LatticeState.predState_q_self_right, LatticeState.darkState_q_one]
  · rw [LatticeState.predState_q_of_ne _ (by decide) h (by decide) (by decide),
      LatticeState.darkState_q_two]

private lemma predState_ladder_ground_12 (h : 1 ≤ (LatticeState.groundState 1).q 2) :
    (LatticeState.groundState 1).predState 1 2 (by decide) h =
      LatticeState.darkState 1 1 le_rfl := by
  ext i
  rcases i with ⟨_ | _ | _ | _, _⟩
  · change ((LatticeState.groundState 1).predState 1 2 (by decide) h).q 0 =
      (LatticeState.darkState 1 1 le_rfl).q 0
    rw [LatticeState.predState_q_of_ne _ (by decide) h (by decide) (by decide),
      LatticeState.groundState_q_zero, LatticeState.darkState_q_zero]
  · change ((LatticeState.groundState 1).predState 1 2 (by decide) h).q 1 =
      (LatticeState.darkState 1 1 le_rfl).q 1
    rw [LatticeState.predState_q_self_left, LatticeState.groundState_q_one,
      LatticeState.darkState_q_one]
  · change ((LatticeState.groundState 1).predState 1 2 (by decide) h).q 2 =
      (LatticeState.darkState 1 1 le_rfl).q 2
    rw [LatticeState.predState_q_self_right, LatticeState.groundState_q_two,
      LatticeState.darkState_q_two]
  · omega

private lemma masterEqRhs_ladder {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) (s : LatticeState N) (t : ℝ) :
    masterEqRhs .ladder Γ p s t =
      inEdgeFlux Γ p 0 1 (by decide) s t + inEdgeFlux Γ p 1 2 (by decide) s t -
        (edgeFlux Γ p 0 1 s t + edgeFlux Γ p 1 2 s t) := by
  rw [masterEqRhs_eq_fluxBalance, fluxBalance_apply]
  let f : Fin 3 × Fin 3 → ℝ := fun mn ↦
    if h : mn.1 ≠ mn.2 then inEdgeFlux Γ p mn.1 mn.2 h s t else 0
  have hin : (∑ mn ∈ Topology.ladder.channels.attach,
      inEdgeFlux Γ p mn.1.1 mn.1.2 (Topology.ne_of_mem_channels mn.2) s t) =
      ∑ mn ∈ Topology.ladder.channels, f mn := by
    rw [← Finset.sum_attach Topology.ladder.channels f]
    refine Finset.sum_congr rfl fun mn _ ↦ ?_
    dsimp only [f]
    exact (dite_eq_left (t := fun h ↦ inEdgeFlux Γ p mn.1.1 mn.1.2 h s t)
      (Topology.ne_of_mem_channels mn.2)).symm
  rw [hin, Topology.channels_ladder, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  dsimp only [f]
  rw [dite_eq_left (t := fun h ↦ inEdgeFlux Γ p 0 1 h s t) (by decide),
    dite_eq_left (t := fun h ↦ inEdgeFlux Γ p 1 2 h s t) (by decide)]

/-- The explicit single-atom cascade trajectory `singleAtomLadderTrajectory γ` solves the Pauli
master equation for the Ladder topology with equal single-atom rates `γ`, certifying non-vacuity
of `IsMasterEquationSol` on `LatticeState 1`. -/
theorem singleAtomLadderTrajectory_isMasterEquationSol (γ : ℝ) :
    IsMasterEquationSol .ladder (fun _ _ ↦ γ) (singleAtomLadderTrajectory γ) := by
  rw [isMasterEquationSol_iff]
  intro s t
  have hid : HasDerivAt (fun r : ℝ ↦ r) 1 t := hasDerivAt_id t
  have hexp : HasDerivAt (fun r ↦ Real.exp (-γ * r)) (-γ * Real.exp (-γ * t)) t :=
    (hid.const_mul (-γ)).exp.congr_deriv (by ring)
  rcases singleAtom_cases s with rfl | rfl | rfl
  · have hfn : singleAtomLadderTrajectory γ (LatticeState.topState 1) =
        fun r ↦ Real.exp (-γ * r) := funext (singleAtomLadderTrajectory_top γ)
    have hrhs : masterEqRhs .ladder (fun _ _ ↦ γ) (singleAtomLadderTrajectory γ)
        (LatticeState.topState 1) t = -γ * Real.exp (-γ * t) := by
      rw [masterEqRhs_ladder,
        inEdgeFlux_apply_zero _ _ (by decide) (LatticeState.topState_q_one 1) t,
        inEdgeFlux_apply_zero _ _ (by decide) (LatticeState.topState_q_two 1) t,
        edgeFlux_apply_pos _ _ 1 (by decide : 1 ≤ (LatticeState.topState 1).q 0) t,
        edgeFlux_apply_zero _ _ 2 (LatticeState.topState_q_one 1) t,
        channelRate_apply, LatticeState.topState_q_zero, LatticeState.topState_q_one,
        singleAtomLadderTrajectory_top]
      norm_num
    rw [hfn, hrhs]
    exact hexp
  · have hfn : singleAtomLadderTrajectory γ (LatticeState.darkState 1 1 le_rfl) =
        fun r ↦ γ * r * Real.exp (-γ * r) := funext (singleAtomLadderTrajectory_mid γ)
    have hderiv : HasDerivAt (fun r ↦ γ * r * Real.exp (-γ * r))
        (γ * Real.exp (-γ * t) - γ * (γ * t * Real.exp (-γ * t))) t := by
      have hlin : HasDerivAt (fun r ↦ γ * r) γ t := (hid.const_mul γ).congr_deriv (by ring)
      exact (hlin.mul hexp).congr_deriv (by ring)
    have hrhs : masterEqRhs .ladder (fun _ _ ↦ γ) (singleAtomLadderTrajectory γ)
        (LatticeState.darkState 1 1 le_rfl) t =
        γ * Real.exp (-γ * t) - γ * (γ * t * Real.exp (-γ * t)) := by
      have hq1 : 1 ≤ (LatticeState.darkState 1 1 le_rfl).q 1 := by
        rw [LatticeState.darkState_q_one]
      rw [masterEqRhs_ladder, inEdgeFlux_apply_pos _ _ (by decide) hq1 t,
        predState_ladder_mid_01 hq1,
        inEdgeFlux_apply_zero _ _ (by decide) (LatticeState.darkState_q_two 1 1 le_rfl) t,
        edgeFlux_apply_pos _ _ 1 (by decide : 1 ≤ (LatticeState.topState 1).q 0) t,
        edgeFlux_apply_zero _ _ 1 (LatticeState.darkState_q_zero 1 1 le_rfl) t,
        edgeFlux_apply_pos _ _ 2 hq1 t,
        channelRate_apply, channelRate_apply,
        LatticeState.topState_q_zero, LatticeState.topState_q_one,
        LatticeState.darkState_q_one, LatticeState.darkState_q_two,
        singleAtomLadderTrajectory_top, singleAtomLadderTrajectory_mid]
      norm_num
    rw [hfn, hrhs]
    exact hderiv
  · have hfn : singleAtomLadderTrajectory γ (LatticeState.groundState 1) =
        fun r ↦ 1 - (1 + γ * r) * Real.exp (-γ * r) :=
      funext (singleAtomLadderTrajectory_ground γ)
    have hderiv : HasDerivAt (fun r ↦ 1 - (1 + γ * r) * Real.exp (-γ * r))
        (γ * (γ * t * Real.exp (-γ * t))) t := by
      have hlin : HasDerivAt (fun r ↦ 1 + γ * r) γ t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hid.const_mul γ)).congr_deriv (by ring)
      exact ((hasDerivAt_const t (1 : ℝ)).sub (hlin.mul hexp)).congr_deriv (by ring)
    have hrhs : masterEqRhs .ladder (fun _ _ ↦ γ) (singleAtomLadderTrajectory γ)
        (LatticeState.groundState 1) t = γ * (γ * t * Real.exp (-γ * t)) := by
      have hq2 : 1 ≤ (LatticeState.groundState 1).q 2 := by
        rw [LatticeState.groundState_q_two]
      have hmid1 : 1 ≤ (LatticeState.darkState 1 1 le_rfl).q 1 := by
        rw [LatticeState.darkState_q_one]
      rw [masterEqRhs_ladder,
        inEdgeFlux_apply_zero _ _ (by decide) (LatticeState.groundState_q_one 1) t,
        inEdgeFlux_apply_pos _ _ (by decide) hq2 t, predState_ladder_ground_12 hq2,
        edgeFlux_apply_pos _ _ 2 hmid1 t,
        edgeFlux_apply_zero _ _ 1 (LatticeState.groundState_q_zero 1) t,
        edgeFlux_apply_zero _ _ 2 (LatticeState.groundState_q_one 1) t,
        channelRate_apply, LatticeState.darkState_q_one, LatticeState.darkState_q_two,
        singleAtomLadderTrajectory_mid]
      norm_num
    rw [hfn, hrhs]
    exact hderiv

end Witness

end Papers.arxiv_2608_22664
