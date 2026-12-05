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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generator Triangularization, Relaxation Spectrum, and Palindrome Degeneracies

This module formalizes the spectral structure of the cooperative-decay generator on the
$N$-atom $\mathrm{SU}(3)$ triangular occupation lattice for all three dipole-allowed
three-level emission topologies (Ladder, $\Lambda$, and Vee), under standard Lean axioms:

1. **Generator matrix, depth triangularization, and relaxation spectrum**:
   column-generator matrix `su3Generator τ Γ N` with diagonal `-totalExitRate τ Γ u` and
   off-diagonal transition rates `decayRate τ Γ u v`, existence of non-increasing depth orderings
   `exists_decreasing_depth_equiv_latticeState`, lower triangularization under any strict-depth
   ordering `su3Generator_isLowerTriangular`, exact characteristic polynomial factorization
   `su3Generator_charpoly`, real spectrum `su3Generator_spectrum`, and eigenvalue
   characterization `su3Generator_hasEigenvalue_iff`.
2. **Boundary row palindromes, forced spectral degeneracies, and interior reflection ties**:
   boundary-edge states `boundaryState`, outgoing channel sets `outChannels`, palindrome criterion
   `IsPalindromePair`, single-channel exit-rate formula `totalExitRate_boundary_eq` and reflection
   invariance `totalExitRate_boundary_palindrome`, topology family counts `palindromePairs_ladder`
   (`1`), `palindromePairs_lambda` (`0`), and `palindromePairs_vee` (`2`), explicit disjoint
   equal-rate pair embeddings `ladderPalindromePair` and `veePalindromePair` with squared-factor
   divisibility into `(su3Generator τ Γ N).charpoly`, and rate-independent interior reflection
   ties `lambda_source_interior_tie`, `lambda_interRow_reflection_tie`, and
   `vee_dickeShell_reflection_tie`.

## Main declarations

- `su3Generator`, `su3Generator_def`, `su3Generator_apply`, `su3Generator_apply_self`,
  `su3Generator_apply_ne`, `su3Generator_apply_stepState`,
  `su3Generator_apply_eq_zero_of_not_adj`, `sum_su3Generator_col`,
  `exists_decreasing_depth_equiv_latticeState`, `su3Generator_isLowerTriangular`,
  `su3Generator_charpoly`, `su3Generator_spectrum`, `su3Generator_hasEigenvalue_iff`
- `boundaryState`, `boundaryState_def`, `boundaryState_q_left`, `boundaryState_q_right`,
  `boundaryState_q_of_ne`, `outChannels`, `outChannels_def`, `mem_outChannels_iff`,
  `IsPalindromePair`, `isPalindromePair_def`, `isPalindromePair_iff`,
  `instDecidableIsPalindromePair`, `totalExitRate_boundary_eq`,
  `totalExitRate_boundary_palindrome`, `palindromePairs_ladder`, `palindromePairs_lambda`,
  `palindromePairs_vee`, `card_palindromePairs_ladder`, `card_palindromePairs_lambda`,
  `card_palindromePairs_vee`, `ladderPalindromePair`, `ladderPalindromePair_def`,
  `ladderPalindromePair_fst`, `ladderPalindromePair_snd`, `ladderPalindromePair_ne`,
  `ladderPalindromePair_disjoint`, `ladderPalindromePair_injective`,
  `totalExitRate_ladderPalindromePair`, `ladderPalindromePair_dvd_charpoly`, `veePalindromePair`,
  `veePalindromePair_def`, `veePalindromePair_zero`, `veePalindromePair_one`,
  `veePalindromePair_ne`, `veePalindromePair_disjoint`, `veePalindromePair_injective`,
  `totalExitRate_veePalindromePair`, `veePalindromePair_dvd_charpoly`,
  `lambda_source_interior_tie`, `lambda_interRow_reflection_tie`,
  `vee_dickeShell_reflection_tie`

## Source correspondence

- `TREF_SU3_Ariunbold_Vaidy_Arxiv.tex` (`arXiv:2608.22664v1`):
  - Section 3.1: `su3Generator`, `exists_decreasing_depth_equiv_latticeState`,
    `su3Generator_isLowerTriangular`, `su3Generator_charpoly`, `su3Generator_spectrum`,
    `su3Generator_hasEigenvalue_iff`.
  - Section 3.5 & Table 1: `boundaryState`, `outChannels`, `IsPalindromePair`,
    `totalExitRate_boundary_eq`, `totalExitRate_boundary_palindrome`, `palindromePairs_ladder`,
    `palindromePairs_lambda`, `palindromePairs_vee`, `ladderPalindromePair`,
    `veePalindromePair`, `lambda_source_interior_tie`, `lambda_interRow_reflection_tie`,
    `vee_dickeShell_reflection_tie`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_22664

open Finset Function
open scoped Matrix

public section

/-! ### Section 1: Generator Matrix, Lower Triangularization, and Spectrum -/

section GeneratorAndSpectrum

/-- Column-generator matrix `Q` of the `N`-atom $\mathrm{SU}(3)$ cooperative-decay system for
topology `τ` and single-atom rate matrix `Γ`, with diagonal entries `-totalExitRate τ Γ u` and
off-diagonal entries `decayRate τ Γ u v`. -/
noncomputable def su3Generator (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ) :
    Matrix (LatticeState N) (LatticeState N) ℝ :=
  Digraph.generatorMatrix (decayRate τ Γ)

/-- Definitional unfolding of `su3Generator`. -/
lemma su3Generator_def (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ) :
    su3Generator τ Γ N = Digraph.generatorMatrix (decayRate τ Γ) := by rfl

/-- Entrywise evaluation of `su3Generator τ Γ N` via `Digraph.generatorMatrix`. -/
theorem su3Generator_apply (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    (v u : LatticeState N) :
    su3Generator τ Γ N v u = Digraph.generatorMatrix (decayRate τ Γ) v u := by rfl

/-- Diagonal entries of `su3Generator τ Γ N` equal `-totalExitRate τ Γ u`. -/
@[simp] theorem su3Generator_apply_self (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    (u : LatticeState N) : su3Generator τ Γ N u u = -totalExitRate τ Γ u := by
  rw [su3Generator_def, Digraph.generatorMatrix_apply_self, exitRate_decayRate_eq_totalExitRate]

/-- Off-diagonal entries `(v, u)` (`v ≠ u`) of `su3Generator τ Γ N` equal `decayRate τ Γ u v`. -/
@[simp] theorem su3Generator_apply_ne (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    {v u : LatticeState N} (hvu : v ≠ u) :
    su3Generator τ Γ N v u = decayRate τ Γ u v := by
  rw [su3Generator_def, Digraph.generatorMatrix_apply_ne _ hvu]

/-- Along an admissible emission channel `mn ∈ τ.channels` with `1 ≤ u.q mn.1`, the off-diagonal
entry `su3Generator τ Γ N (u.stepState mn.1 mn.2 _ hm) u` equals `channelRate Γ mn.1 mn.2 u`. -/
theorem su3Generator_apply_stepState {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (u : LatticeState N) {mn : Fin 3 × Fin 3} (hmem : mn ∈ τ.channels) (hm : 1 ≤ u.q mn.1) :
    su3Generator τ Γ N (u.stepState mn.1 mn.2 (τ.ne_of_mem_channels hmem) hm) u =
      channelRate Γ mn.1 mn.2 u := by
  have hne : u.stepState mn.1 mn.2 (τ.ne_of_mem_channels hmem) hm ≠ u := by
    intro h; have hq := congrArg (fun s ↦ s.q mn.1) h
    rw [LatticeState.stepState_q_self_left] at hq; omega
  rw [su3Generator_apply_ne _ _ _ hne, decayRate_stepState τ Γ u hmem hm]

/-- Off-diagonal entries `(v, u)` (`v ≠ u`) not joined by an arc in `topologicalDecayDigraph τ N`
vanish in `su3Generator τ Γ N`. -/
theorem su3Generator_apply_eq_zero_of_not_adj {N : ℕ} (τ : Topology)
    (Γ : Fin 3 → Fin 3 → ℝ) {v u : LatticeState N} (hvu : v ≠ u)
    (hnadj : ¬ (topologicalDecayDigraph τ N).Adj u v) :
    su3Generator τ Γ N v u = 0 := by
  rw [su3Generator_apply_ne _ _ _ hvu, decayRate_eq_zero_of_not_adj τ Γ hnadj]

/-- Every column `u` of `su3Generator τ Γ N` sums to `0`. -/
theorem sum_su3Generator_col (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    (u : LatticeState N) : ∑ v : LatticeState N, su3Generator τ Γ N v u = 0 := by
  rw [su3Generator_def]
  refine Digraph.sum_generatorMatrix_col (decayRate τ Γ) (decayRate_eq_zero_of_not_adj τ Γ ?_)
  intro hadj
  have heq := (isUniformlyLeveled_topologicalDecayDigraph τ N).eq_add_one_of_adj hadj; omega

private lemma decayRate_ne_zero_lt_depth (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    (u v : LatticeState N) (h : decayRate τ Γ u v ≠ 0) :
    topologyDepth τ N v < topologyDepth τ N u := by
  have hadj : (topologicalDecayDigraph τ N).Adj u v := by
    by_contra hnadj; exact h (decayRate_eq_zero_of_not_adj τ Γ hnadj)
  have heq := (isUniformlyLeveled_topologicalDecayDigraph τ N).eq_add_one_of_adj hadj; omega

/-- There exists an enumeration `σ : Fin (Fintype.card (LatticeState N)) ≃ LatticeState N` in
non-increasing order of `topologyDepth τ N`. -/
theorem exists_decreasing_depth_equiv_latticeState (τ : Topology) (N : ℕ) :
    ∃ σ : Fin (Fintype.card (LatticeState N)) ≃ LatticeState N,
      ∀ ⦃i j⦄, i ≤ j → topologyDepth τ N (σ j) ≤ topologyDepth τ N (σ i) :=
  (isUniformlyLeveled_topologicalDecayDigraph τ N).isDepthFunction.exists_decreasing_equiv_fin

/-- Triangularization lemma: for any enumeration `σ` of `LatticeState N` that maps strict
depth drops `topologyDepth τ N v < topologyDepth τ N u` to strictly increasing indices
`σ.symm u < σ.symm v`, reindexing `su3Generator τ Γ N` by `σ.symm` yields a lower-triangular
matrix. -/
theorem su3Generator_isLowerTriangular (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    {σ : Fin (Fintype.card (LatticeState N)) ≃ LatticeState N}
    (hσ : ∀ ⦃u v : LatticeState N⦄,
      topologyDepth τ N v < topologyDepth τ N u → σ.symm u < σ.symm v) :
    ((su3Generator τ Γ N).reindex σ.symm σ.symm).IsLowerTriangular := by
  rw [su3Generator_def]
  exact Digraph.isLowerTriangular_generatorMatrix_of_depth (decayRate_ne_zero_lt_depth τ Γ N) hσ

/-- The characteristic polynomial of `su3Generator τ Γ N` factors completely over `ℝ` as
`∏ u : LatticeState N, (Polynomial.X + Polynomial.C (totalExitRate τ Γ u))`. -/
theorem su3Generator_charpoly (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ) :
    (su3Generator τ Γ N).charpoly =
      ∏ u : LatticeState N, (Polynomial.X + Polynomial.C (totalExitRate τ Γ u)) := by
  rw [su3Generator_def,
    Digraph.charpoly_generatorMatrix_of_depth (decayRate_ne_zero_lt_depth τ Γ N)]
  simp_rw [exitRate_decayRate_eq_totalExitRate]

/-- The real spectrum of `su3Generator τ Γ N` is `{-totalExitRate τ Γ u | u : LatticeState N}`. -/
theorem su3Generator_spectrum (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ) :
    spectrum ℝ (su3Generator τ Γ N) = { -totalExitRate τ Γ u | u : LatticeState N } := by
  rw [su3Generator_def,
    Digraph.spectrum_generatorMatrix_of_depth (decayRate_ne_zero_lt_depth τ Γ N)]
  simp_rw [exitRate_decayRate_eq_totalExitRate]

/-- A real scalar `μ` is an eigenvalue of `Matrix.toLin' (su3Generator τ Γ N)` if and only if
`μ = -totalExitRate τ Γ u` for some `u : LatticeState N`. -/
theorem su3Generator_hasEigenvalue_iff (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ) (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (su3Generator τ Γ N)) μ ↔
      ∃ u : LatticeState N, μ = -totalExitRate τ Γ u := by
  rw [su3Generator_def,
    Digraph.hasEigenvalue_toLin'_generatorMatrix_iff (decayRate_ne_zero_lt_depth τ Γ N)]
  simp_rw [exitRate_decayRate_eq_totalExitRate]

end GeneratorAndSpectrum

/-! ### Section 2: Boundary Row Palindromes, Forced Degeneracies, and Interior Ties -/

section PalindromeAndDegeneracies

/-- Boundary-edge occupation state on `L_{ab}` assigning `k` to level `a`, `N - k` to level `b`,
and `0` to the third level, for `a ≠ b` and `k ≤ N`. -/
def boundaryState (N : ℕ) (a b : Fin 3) (hab : a ≠ b) (k : ℕ) (hk : k ≤ N) :
    LatticeState N where
  q i := if i = a then k else if i = b then N - k else 0
  sum_eq := by
    rcases a with ⟨_ | _ | _ | _, _⟩ <;> rcases b with ⟨_ | _ | _ | _, _⟩ <;>
      simp_all <;> omega

/-- Definitional unfolding of `boundaryState`. -/
lemma boundaryState_def (N : ℕ) (a b : Fin 3) (hab : a ≠ b) (k : ℕ) (hk : k ≤ N) :
    boundaryState N a b hab k hk =
      ⟨fun i ↦ if i = a then k else if i = b then N - k else 0, by
        rcases a with ⟨_ | _ | _ | _, _⟩ <;> rcases b with ⟨_ | _ | _ | _, _⟩ <;>
          simp_all <;> omega⟩ := by rfl

/-- Occupation `(boundaryState N a b hab k hk).q a` equals `k`. -/
@[simp] theorem boundaryState_q_left (N : ℕ) (a b : Fin 3) (hab : a ≠ b) (k : ℕ) (hk : k ≤ N) :
    (boundaryState N a b hab k hk).q a = k := by simp [boundaryState_def]

/-- Occupation `(boundaryState N a b hab k hk).q b` equals `N - k`. -/
@[simp] theorem boundaryState_q_right (N : ℕ) (a b : Fin 3) (hab : a ≠ b) (k : ℕ)
    (hk : k ≤ N) : (boundaryState N a b hab k hk).q b = N - k := by
  simp [boundaryState_def, hab.symm]

/-- Occupation `(boundaryState N a b hab k hk).q i` on the spectator level `i ≠ a`, `i ≠ b` equals
`0`. -/
@[simp] theorem boundaryState_q_of_ne (N : ℕ) (a b : Fin 3) (hab : a ≠ b) (k : ℕ) (hk : k ≤ N)
    {i : Fin 3} (hia : i ≠ a) (hib : i ≠ b) :
    (boundaryState N a b hab k hk).q i = 0 := by simp [boundaryState_def, hia, hib]

/-- Set of receiving levels `b` reachable from level `a` along open channels `(a, b)` of `τ`. -/
def outChannels (τ : Topology) (a : Fin 3) : Finset (Fin 3) :=
  (τ.channels.filter fun mn ↦ mn.1 = a).image Prod.snd

/-- Definitional unfolding of `outChannels`. -/
lemma outChannels_def (τ : Topology) (a : Fin 3) :
    outChannels τ a = (τ.channels.filter fun mn ↦ mn.1 = a).image Prod.snd := by rfl

/-- Membership characterization for `outChannels τ a`. -/
@[simp] theorem mem_outChannels_iff (τ : Topology) (a b : Fin 3) :
    b ∈ outChannels τ a ↔ (a, b) ∈ τ.channels := by
  rw [outChannels_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨m, n⟩, hmem, rfl⟩
    rw [Finset.mem_filter] at hmem; rcases hmem with ⟨hch, rfl⟩; exact hch
  · intro hch; exact ⟨(a, b), Finset.mem_filter.mpr ⟨hch, rfl⟩, rfl⟩

/-- Boundary-edge palindrome criterion `a ≠ b`, `outChannels τ a = {b}`, and
`outChannels τ b = ∅`. -/
def IsPalindromePair (τ : Topology) (a b : Fin 3) : Prop :=
  a ≠ b ∧ outChannels τ a = {b} ∧ outChannels τ b = ∅

/-- Definitional unfolding of `IsPalindromePair`. -/
lemma isPalindromePair_def (τ : Topology) (a b : Fin 3) :
    IsPalindromePair τ a b = (a ≠ b ∧ outChannels τ a = {b} ∧ outChannels τ b = ∅) := by rfl

/-- Characterization of `IsPalindromePair τ a b`. -/
@[simp] theorem isPalindromePair_iff (τ : Topology) (a b : Fin 3) :
    IsPalindromePair τ a b ↔ a ≠ b ∧ outChannels τ a = {b} ∧ outChannels τ b = ∅ := by
  rw [isPalindromePair_def]

/-- Computable decidability of `IsPalindromePair τ a b`. -/
instance instDecidableIsPalindromePair (τ : Topology) (a b : Fin 3) :
    Decidable (IsPalindromePair τ a b) :=
  decidable_of_iff (a ≠ b ∧ outChannels τ a = {b} ∧ outChannels τ b = ∅)
    (isPalindromePair_iff τ a b).symm

/-- Row palindrome formula: whenever `(a, b)` satisfies `IsPalindromePair τ a b`, the total exit
rate along boundary edge `L_{ab}` reduces to `Γ b a * k * (N - k + 1)`. -/
theorem totalExitRate_boundary_eq (N : ℕ) {τ : Topology} (Γ : Fin 3 → Fin 3 → ℝ)
    {a b : Fin 3} (hpal : IsPalindromePair τ a b) {hab : a ≠ b} (k : ℕ) (hk : k ≤ N) :
    totalExitRate τ Γ (boundaryState N a b hab k hk) =
      Γ b a * (k : ℝ) * ((N - k + 1 : ℕ) : ℝ) := by
  rw [isPalindromePair_iff] at hpal
  rcases hpal with ⟨_, hout_a, hout_b⟩
  have hab_mem : (a, b) ∈ τ.channels := by
    rw [← mem_outChannels_iff, hout_a]; exact Finset.mem_singleton_self b
  rw [totalExitRate_apply, Finset.sum_eq_single_of_mem (a, b) hab_mem]
  · rw [channelRate_apply, boundaryState_q_left, boundaryState_q_right]
    have hcast : ((N - k : ℕ) : ℝ) + 1 = ((N - k + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast]
  · intro ⟨m, n⟩ hmem hne
    by_cases hma : m = a
    · subst hma; have hn : n ∈ outChannels τ m := (mem_outChannels_iff τ m n).mpr hmem
      rw [hout_a, Finset.mem_singleton] at hn; subst hn; exact (hne rfl).elim
    · by_cases hmb : m = b
      · subst hmb; have hn : n ∈ outChannels τ m := (mem_outChannels_iff τ m n).mpr hmem
        rw [hout_b] at hn; exact (Finset.notMem_empty n hn).elim
      · exact channelRate_eq_zero_of_q_eq_zero Γ n
          (boundaryState_q_of_ne N a b hab k hk hma hmb)

/-- Row palindrome symmetry: for any palindrome pair `(a, b)` and `1 ≤ k ≤ N`, the total exit
rate at `k` equals the total exit rate at `N + 1 - k`. -/
theorem totalExitRate_boundary_palindrome (N : ℕ) {τ : Topology} (Γ : Fin 3 → Fin 3 → ℝ)
    {a b : Fin 3} (hpal : IsPalindromePair τ a b) {hab : a ≠ b} {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ N) :
    totalExitRate τ Γ (boundaryState N a b hab (N + 1 - k) (by omega)) =
      totalExitRate τ Γ (boundaryState N a b hab k hk) := by
  rw [totalExitRate_boundary_eq N Γ hpal (N + 1 - k) (by omega),
    totalExitRate_boundary_eq N Γ hpal k hk]
  have h1 : N + 1 - k = N - k + 1 := by omega
  have h2 : N - (N + 1 - k) + 1 = k := by omega
  nth_rw 1 [h1]; rw [h2]; ring

private lemma isPalindromePair_ladder_iff (a b : Fin 3) :
    IsPalindromePair .ladder a b ↔ a = 1 ∧ b = 2 := by
  fin_cases a <;> fin_cases b <;> simp only [isPalindromePair_iff, outChannels_def] <;> decide

private lemma isPalindromePair_lambda_iff (a b : Fin 3) : ¬ IsPalindromePair .lambda a b := by
  fin_cases a <;> fin_cases b <;> simp only [isPalindromePair_iff, outChannels_def] <;> decide

private lemma isPalindromePair_vee_iff (a b : Fin 3) :
    IsPalindromePair .vee a b ↔ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by
  fin_cases a <;> fin_cases b <;> simp only [isPalindromePair_iff, outChannels_def] <;> decide

/-- For the Ladder topology, `{(1, 2)}` is the unique palindrome boundary pair. -/
theorem palindromePairs_ladder :
    (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ IsPalindromePair .ladder p.1 p.2) = {(1, 2)} := by
  ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Prod.mk.injEq]; exact isPalindromePair_ladder_iff a b

/-- The Ladder topology has `1` palindrome boundary family. -/
theorem card_palindromePairs_ladder :
    (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ IsPalindromePair .ladder p.1 p.2).card = 1 := by
  rw [palindromePairs_ladder, Finset.card_singleton]

/-- For the $\Lambda$ topology, there are no palindrome boundary pairs (`∅`). -/
theorem palindromePairs_lambda :
    (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ IsPalindromePair .lambda p.1 p.2) = ∅ := by
  ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]; exact isPalindromePair_lambda_iff a b

/-- The $\Lambda$ topology has `0` palindrome boundary families. -/
theorem card_palindromePairs_lambda :
    (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ IsPalindromePair .lambda p.1 p.2).card = 0 := by
  rw [palindromePairs_lambda, Finset.card_empty]

/-- For the Vee topology, `{(0, 2), (1, 2)}` are the two palindrome boundary pairs. -/
theorem palindromePairs_vee :
    (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ IsPalindromePair .vee p.1 p.2) =
      {(0, 2), (1, 2)} := by
  ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]; exact isPalindromePair_vee_iff a b

/-- The Vee topology has `2` palindrome boundary families. -/
theorem card_palindromePairs_vee :
    (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ IsPalindromePair .vee p.1 p.2).card = 2 := by
  rw [palindromePairs_vee, Finset.card_pair (by decide)]

private lemma isPalindromePair_ladder_one_two : IsPalindromePair .ladder 1 2 :=
  (isPalindromePair_ladder_iff 1 2).mpr ⟨rfl, rfl⟩
private lemma isPalindromePair_vee_zero_two : IsPalindromePair .vee 0 2 :=
  (isPalindromePair_vee_iff 0 2).mpr (Or.inl ⟨rfl, rfl⟩)
private lemma isPalindromePair_vee_one_two : IsPalindromePair .vee 1 2 :=
  (isPalindromePair_vee_iff 1 2).mpr (Or.inr ⟨rfl, rfl⟩)

private lemma boundaryState_sub_eq {N : ℕ} (a b : Fin 3) (hab : a ≠ b) (k : ℕ)
    (h1 : N + 1 - (k + 1) ≤ N) (h2 : N - k ≤ N) :
    boundaryState N a b hab (N + 1 - (k + 1)) h1 = boundaryState N a b hab (N - k) h2 := by
  have h : N + 1 - (k + 1) = N - k := by omega
  ext i; simp only [boundaryState_def, h]

private lemma pair_disjoint_of_injective {α ι : Type*} [DecidableEq α] (pair : ι → α × α)
    (hinj : Function.Injective (Sum.elim (fun i ↦ (pair i).1) (fun i ↦ (pair i).2)))
    {i₁ i₂ : ι} (hi : i₁ ≠ i₂) :
    Disjoint ({(pair i₁).1, (pair i₁).2} : Finset α) {(pair i₂).1, (pair i₂).2} := by
  rw [Finset.disjoint_left]; intro s hs₁ hs₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with h | h
  · exact hi (Sum.inl.inj (hinj h))
  · exact Sum.inl_ne_inr (hinj h)
  · exact Sum.inr_ne_inl (hinj h)
  · exact hi (Sum.inr.inj (hinj h))

/-- The `k`-th forced palindrome pair of distinct states on boundary edge `L_{23}` (`q₁ = 0`)
for the Ladder topology, indexed by `k : Fin (N / 2)`. -/
def ladderPalindromePair (N : ℕ) (k : Fin (N / 2)) : LatticeState N × LatticeState N :=
  (boundaryState N 1 2 (by decide) (k.1 + 1) (by omega),
   boundaryState N 1 2 (by decide) (N - k.1) (by omega))

/-- Definitional unfolding of `ladderPalindromePair`. -/
lemma ladderPalindromePair_def (N : ℕ) (k : Fin (N / 2)) :
    ladderPalindromePair N k =
      (boundaryState N 1 2 (by decide) (k.1 + 1) (by omega),
       boundaryState N 1 2 (by decide) (N - k.1) (by omega)) := by rfl

/-- First state `(ladderPalindromePair N k).1` on `L_{23}`. -/
@[simp] theorem ladderPalindromePair_fst (N : ℕ) (k : Fin (N / 2)) :
    (ladderPalindromePair N k).1 = boundaryState N 1 2 (by decide) (k.1 + 1) (by omega) := by rfl

/-- Second state `(ladderPalindromePair N k).2` on `L_{23}`. -/
@[simp] theorem ladderPalindromePair_snd (N : ℕ) (k : Fin (N / 2)) :
    (ladderPalindromePair N k).2 = boundaryState N 1 2 (by decide) (N - k.1) (by omega) := by rfl

/-- Joint injectivity of `Sum.elim` across the first and second components of
`ladderPalindromePair N`, showing all `2 * (N / 2)` states are pairwise distinct. -/
theorem ladderPalindromePair_injective (N : ℕ) :
    Function.Injective
      (Sum.elim (fun k : Fin (N / 2) ↦ (ladderPalindromePair N k).1)
        (fun k : Fin (N / 2) ↦ (ladderPalindromePair N k).2)) := by
  rintro (k₁ | k₁) (k₂ | k₂) h <;> have hk₁ := k₁.isLt <;> have hk₂ := k₂.isLt <;>
    have hq := congrArg (fun s ↦ s.q 1) h
  · simp only [Sum.elim_inl, ladderPalindromePair_fst, boundaryState_q_left] at hq
    exact congrArg Sum.inl (Fin.ext (by omega))
  · simp only [Sum.elim_inl, Sum.elim_inr, ladderPalindromePair_fst, ladderPalindromePair_snd,
      boundaryState_q_left] at hq; omega
  · simp only [Sum.elim_inr, Sum.elim_inl, ladderPalindromePair_fst, ladderPalindromePair_snd,
      boundaryState_q_left] at hq; omega
  · simp only [Sum.elim_inr, ladderPalindromePair_snd, boundaryState_q_left] at hq
    exact congrArg Sum.inr (Fin.ext (by omega))

/-- Each Ladder palindrome pair consists of two distinct states. -/
theorem ladderPalindromePair_ne (N : ℕ) (k : Fin (N / 2)) :
    (ladderPalindromePair N k).1 ≠ (ladderPalindromePair N k).2 :=
  fun h ↦ Sum.inl_ne_inr ((ladderPalindromePair_injective N) h)

/-- Distinct indices `k₁ ≠ k₂` produce disjoint Ladder palindrome pairs. -/
theorem ladderPalindromePair_disjoint (N : ℕ) {k₁ k₂ : Fin (N / 2)} (hk : k₁ ≠ k₂) :
    Disjoint ({(ladderPalindromePair N k₁).1, (ladderPalindromePair N k₁).2} :
      Finset (LatticeState N))
      {(ladderPalindromePair N k₂).1, (ladderPalindromePair N k₂).2} :=
  pair_disjoint_of_injective (ladderPalindromePair N) (ladderPalindromePair_injective N) hk

/-- Every Ladder palindrome pair has equal total exit rates for all single-atom rates `Γ`. -/
theorem totalExitRate_ladderPalindromePair (N : ℕ) (Γ : Fin 3 → Fin 3 → ℝ)
    (k : Fin (N / 2)) :
    totalExitRate .ladder Γ (ladderPalindromePair N k).1 =
      totalExitRate .ladder Γ (ladderPalindromePair N k).2 := by
  have hk := k.isLt
  have hpal := totalExitRate_boundary_palindrome N Γ isPalindromePair_ladder_one_two
    (hab := (by decide : (1 : Fin 3) ≠ 2)) (k := k.1 + 1) (by omega) (by omega)
  rw [ladderPalindromePair_fst, ladderPalindromePair_snd,
    ← boundaryState_sub_eq 1 2 (by decide) k.1 (by omega) (by omega)]
  exact hpal.symm

private lemma prod_sq_dvd_charpoly_of_pair {N : ℕ} {ι : Type*} [Fintype ι]
    (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (pair : ι → LatticeState N × LatticeState N)
    (hinj : Function.Injective (Sum.elim (fun i ↦ (pair i).1) (fun i ↦ (pair i).2)))
    (hrate : ∀ i, totalExitRate τ Γ (pair i).1 = totalExitRate τ Γ (pair i).2) :
    (∏ i : ι, (Polynomial.X + Polynomial.C (totalExitRate τ Γ (pair i).1)) ^ 2) ∣
      (su3Generator τ Γ N).charpoly := by
  classical
  let g : ι ⊕ ι → LatticeState N := Sum.elim (fun i ↦ (pair i).1) (fun i ↦ (pair i).2)
  rw [su3Generator_charpoly, ← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image g))]
  refine dvd_mul_of_dvd_right ?_ _
  rw [Finset.prod_image (g := g) (fun x _ y _ h ↦ hinj h), Fintype.prod_sum_type]
  dsimp only [g, Sum.elim_inl, Sum.elim_inr]
  have h2 :
      (∏ i : ι, (Polynomial.X + Polynomial.C (totalExitRate τ Γ (pair i).2))) =
        ∏ i : ι, (Polynomial.X + Polynomial.C (totalExitRate τ Γ (pair i).1)) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [hrate i]
  rw [h2, ← Finset.prod_mul_distrib]
  exact dvd_of_eq (Finset.prod_congr rfl fun i _ ↦ by ring)

/-- The product of the `N / 2` squared linear factors from `ladderPalindromePair N` divides
`(su3Generator .ladder Γ N).charpoly` for every rate matrix `Γ`. -/
theorem ladderPalindromePair_dvd_charpoly (N : ℕ) (Γ : Fin 3 → Fin 3 → ℝ) :
    (∏ k : Fin (N / 2),
      (Polynomial.X + Polynomial.C (totalExitRate .ladder Γ (ladderPalindromePair N k).1)) ^ 2) ∣
      (su3Generator .ladder Γ N).charpoly :=
  prod_sq_dvd_charpoly_of_pair .ladder Γ (ladderPalindromePair N)
    (ladderPalindromePair_injective N) (totalExitRate_ladderPalindromePair N Γ)

/-- Forced palindrome pairs of distinct states on boundary edges `L_{13}` (`p.1 = 0`) and
`L_{23}` (`p.1 = 1`) for the Vee topology, indexed by `p : Fin 2 × Fin (N / 2)`. -/
def veePalindromePair (N : ℕ) (p : Fin 2 × Fin (N / 2)) : LatticeState N × LatticeState N :=
  if p.1 = 0 then
    (boundaryState N 0 2 (by decide) (p.2.1 + 1) (by omega),
     boundaryState N 0 2 (by decide) (N - p.2.1) (by omega))
  else
    (boundaryState N 1 2 (by decide) (p.2.1 + 1) (by omega),
     boundaryState N 1 2 (by decide) (N - p.2.1) (by omega))

/-- Definitional unfolding of `veePalindromePair`. -/
lemma veePalindromePair_def (N : ℕ) (p : Fin 2 × Fin (N / 2)) :
    veePalindromePair N p =
      if p.1 = 0 then
        (boundaryState N 0 2 (by decide) (p.2.1 + 1) (by omega),
         boundaryState N 0 2 (by decide) (N - p.2.1) (by omega))
      else
        (boundaryState N 1 2 (by decide) (p.2.1 + 1) (by omega),
         boundaryState N 1 2 (by decide) (N - p.2.1) (by omega)) := by rfl

/-- Evaluation of `veePalindromePair N` on boundary edge `L_{13}` (`p.1 = 0`). -/
@[simp] theorem veePalindromePair_zero (N : ℕ) (k : Fin (N / 2)) :
    veePalindromePair N (0, k) =
      (boundaryState N 0 2 (by decide) (k.1 + 1) (by omega),
       boundaryState N 0 2 (by decide) (N - k.1) (by omega)) := by
  rw [veePalindromePair_def]; simp

/-- Evaluation of `veePalindromePair N` on boundary edge `L_{23}` (`p.1 = 1`). -/
@[simp] theorem veePalindromePair_one (N : ℕ) (k : Fin (N / 2)) :
    veePalindromePair N (1, k) =
      (boundaryState N 1 2 (by decide) (k.1 + 1) (by omega),
       boundaryState N 1 2 (by decide) (N - k.1) (by omega)) := by
  rw [veePalindromePair_def]; simp

private lemma veePalindromePair_q_props (N : ℕ) (p : Fin 2 × Fin (N / 2)) :
    (veePalindromePair N p).1.q 0 + (veePalindromePair N p).1.q 1 = p.2.1 + 1 ∧
    (veePalindromePair N p).2.q 0 + (veePalindromePair N p).2.q 1 = N - p.2.1 ∧
    (p.1 = 0 → (veePalindromePair N p).1.q 1 = 0 ∧ (veePalindromePair N p).2.q 1 = 0) ∧
    (p.1 ≠ 0 → (veePalindromePair N p).1.q 0 = 0 ∧ (veePalindromePair N p).2.q 0 = 0) := by
  rcases p with ⟨i, k⟩
  by_cases hi : i = 0
  · subst hi; simp [boundaryState_def]
  · have hi1 : i = 1 := by omega
    subst hi1; simp [boundaryState_def]

private lemma veePalindromePair_branch_inj {N : ℕ} {p₁ p₂ : Fin 2 × Fin (N / 2)}
    (hs : p₁.2.1 = p₂.2.1)
    (h1s : (veePalindromePair N p₁).1.q 0 + (veePalindromePair N p₁).1.q 1 = p₁.2.1 + 1)
    (h2s : (veePalindromePair N p₁).2.q 0 + (veePalindromePair N p₁).2.q 1 = N - p₁.2.1)
    (h1z : p₁.1 = 0 → (veePalindromePair N p₁).1.q 1 = 0 ∧ (veePalindromePair N p₁).2.q 1 = 0)
    (h1o : p₁.1 ≠ 0 → (veePalindromePair N p₁).1.q 0 = 0 ∧ (veePalindromePair N p₁).2.q 0 = 0)
    (g1s : (veePalindromePair N p₂).1.q 0 + (veePalindromePair N p₂).1.q 1 = p₂.2.1 + 1)
    (g2s : (veePalindromePair N p₂).2.q 0 + (veePalindromePair N p₂).2.q 1 = N - p₂.2.1)
    (g1z : p₂.1 = 0 → (veePalindromePair N p₂).1.q 1 = 0 ∧ (veePalindromePair N p₂).2.q 1 = 0)
    (g1o : p₂.1 ≠ 0 → (veePalindromePair N p₂).1.q 0 = 0 ∧ (veePalindromePair N p₂).2.q 0 = 0)
    (hq0 : (veePalindromePair N p₁).1.q 0 = (veePalindromePair N p₂).1.q 0 ∨
           (veePalindromePair N p₁).2.q 0 = (veePalindromePair N p₂).2.q 0) : p₁ = p₂ := by
  have hp1N : p₁.2.1 < N := lt_of_lt_of_le p₁.2.isLt (Nat.div_le_self N 2)
  by_cases hi₁ : p₁.1 = 0 <;> by_cases hi₂ : p₂.1 = 0
  · exact Prod.ext (hi₁.trans hi₂.symm) (Fin.ext hs)
  · have := h1z hi₁; have := g1o hi₂; rcases hq0 with h | h <;> omega
  · have := h1o hi₁; have := g1z hi₂; rcases hq0 with h | h <;> omega
  · have hi12 : p₁.1 = p₂.1 := by omega
    exact Prod.ext hi12 (Fin.ext hs)

/-- Joint injectivity of `Sum.elim` across the first and second components of
`veePalindromePair N`, showing all `4 * (N / 2)` states are pairwise distinct. -/
theorem veePalindromePair_injective (N : ℕ) :
    Function.Injective
      (Sum.elim (fun p : Fin 2 × Fin (N / 2) ↦ (veePalindromePair N p).1)
        (fun p : Fin 2 × Fin (N / 2) ↦ (veePalindromePair N p).2)) := by
  rintro (p₁ | p₁) (p₂ | p₂) h <;>
    have hq0 := congrArg (fun s ↦ s.q 0) h <;> have hq1 := congrArg (fun s ↦ s.q 1) h <;>
    rcases veePalindromePair_q_props N p₁ with ⟨h1s, h2s, h1z, h1o⟩ <;>
    rcases veePalindromePair_q_props N p₂ with ⟨g1s, g2s, g1z, g1o⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr] at hq0 hq1
  · have hs : p₁.2.1 = p₂.2.1 := by omega
    exact congrArg Sum.inl
      (veePalindromePair_branch_inj hs h1s h2s h1z h1o g1s g2s g1z g1o (Or.inl hq0))
  · have hp2N : p₂.2.1 ≤ N := le_trans (le_of_lt p₂.2.isLt) (Nat.div_le_self N 2)
    have hdiv : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
    have hq : p₁.2.1 + 1 = N - p₂.2.1 := by omega
    have hsum : N = p₁.2.1 + 1 + p₂.2.1 := Nat.eq_add_of_sub_eq hp2N hq.symm
    have hk₁ := p₁.2.isLt; have hk₂ := p₂.2.isLt; omega
  · have hp1N : p₁.2.1 ≤ N := le_trans (le_of_lt p₁.2.isLt) (Nat.div_le_self N 2)
    have hdiv : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
    have hq : N - p₁.2.1 = p₂.2.1 + 1 := by omega
    have hsum : N = p₂.2.1 + 1 + p₁.2.1 := Nat.eq_add_of_sub_eq hp1N hq
    have hk₁ := p₁.2.isLt; have hk₂ := p₂.2.isLt; omega
  · have hs : p₁.2.1 = p₂.2.1 := by omega
    exact congrArg Sum.inr
      (veePalindromePair_branch_inj hs h1s h2s h1z h1o g1s g2s g1z g1o (Or.inr hq0))

/-- Each Vee palindrome pair consists of two distinct states. -/
theorem veePalindromePair_ne (N : ℕ) (p : Fin 2 × Fin (N / 2)) :
    (veePalindromePair N p).1 ≠ (veePalindromePair N p).2 :=
  fun h ↦ Sum.inl_ne_inr ((veePalindromePair_injective N) h)

/-- Distinct indices `p₁ ≠ p₂` produce disjoint Vee palindrome pairs. -/
theorem veePalindromePair_disjoint (N : ℕ) {p₁ p₂ : Fin 2 × Fin (N / 2)} (hp : p₁ ≠ p₂) :
    Disjoint ({(veePalindromePair N p₁).1, (veePalindromePair N p₁).2} :
      Finset (LatticeState N))
      {(veePalindromePair N p₂).1, (veePalindromePair N p₂).2} :=
  pair_disjoint_of_injective (veePalindromePair N) (veePalindromePair_injective N) hp

/-- Every Vee palindrome pair has equal total exit rates for all single-atom rates `Γ`. -/
theorem totalExitRate_veePalindromePair (N : ℕ) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : Fin 2 × Fin (N / 2)) :
    totalExitRate .vee Γ (veePalindromePair N p).1 =
      totalExitRate .vee Γ (veePalindromePair N p).2 := by
  rcases p with ⟨i, k⟩; have hk := k.isLt
  by_cases hi : i = 0
  · subst hi
    have hpal := totalExitRate_boundary_palindrome N Γ isPalindromePair_vee_zero_two
      (hab := (by decide : (0 : Fin 3) ≠ 2)) (k := k.1 + 1) (by omega) (by omega)
    simp only [veePalindromePair_zero]
    convert hpal.symm using 2
    exact (boundaryState_sub_eq 0 2 (by decide) k.1 (by omega) (by omega)).symm
  · have hi1 : i = 1 := by omega
    subst hi1
    have hpal := totalExitRate_boundary_palindrome N Γ isPalindromePair_vee_one_two
      (hab := (by decide : (1 : Fin 3) ≠ 2)) (k := k.1 + 1) (by omega) (by omega)
    simp only [veePalindromePair_one]
    convert hpal.symm using 2
    exact (boundaryState_sub_eq 1 2 (by decide) k.1 (by omega) (by omega)).symm

/-- The product of the `2 * (N / 2)` squared linear factors from `veePalindromePair N` divides
`(su3Generator .vee Γ N).charpoly` for every rate matrix `Γ`. -/
theorem veePalindromePair_dvd_charpoly (N : ℕ) (Γ : Fin 3 → Fin 3 → ℝ) :
    (∏ p : Fin 2 × Fin (N / 2),
      (Polynomial.X + Polynomial.C (totalExitRate .vee Γ (veePalindromePair N p).1)) ^ 2) ∣
      (su3Generator .vee Γ N).charpoly :=
  prod_sq_dvd_charpoly_of_pair .vee Γ (veePalindromePair N)
    (veePalindromePair_injective N) (totalExitRate_veePalindromePair N Γ)

/-- Source-involving interior reflection tie for the $\Lambda$ topology: for even `N = 2 * m`
with `m ≥ 2`, the apex source `topState N = (N, 0, 0)` and the interior state `(2, m - 1, m - 1)`
have identical total exit rates for every single-atom rate matrix `Γ`. -/
theorem lambda_source_interior_tie (Γ : Fin 3 → Fin 3 → ℝ) {N m : ℕ}
    (hm : 2 ≤ m) (hN : N = 2 * m) :
    totalExitRate .lambda Γ (LatticeState.topState N) =
      totalExitRate .lambda Γ (⟨![2, m - 1, m - 1], by dsimp; omega⟩ : LatticeState N) := by
  subst hN; rw [totalExitRate_lambda, totalExitRate_lambda]
  simp only [LatticeState.topState_q_zero, LatticeState.topState_q_one,
    LatticeState.topState_q_two, Nat.cast_zero, zero_add, mul_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hm1 : 1 ≤ m := by omega
  have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by rw [Nat.cast_sub hm1, Nat.cast_one]; ring
  rw [hcast]; push_cast; ring

/-- General inter-row reflection tie (`q₁ ↦ N + 2 - q₁`) for the $\Lambda$ topology: whenever
`s, s' : LatticeState N` satisfy `s.q 0 + s'.q 0 = N + 2` and
`s.q 0 * (s.q 1 + 1) = s'.q 0 * (s'.q 1 + 1)`, both channels' bosonic edge factors agree term
by term and `totalExitRate .lambda Γ s = totalExitRate .lambda Γ s'` for every `Γ`. -/
theorem lambda_interRow_reflection_tie {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ)
    {s s' : LatticeState N} (href : s.q 0 + s'.q 0 = N + 2)
    (hch : s.q 0 * (s.q 1 + 1) = s'.q 0 * (s'.q 1 + 1)) :
    totalExitRate .lambda Γ s = totalExitRate .lambda Γ s' := by
  have hs := s.sum_eq; have hs' := s'.sum_eq
  have hsum1 : s.q 0 * (s.q 1 + 1) + s.q 0 * (s.q 2 + 1) = s.q 0 * s'.q 0 := by
    have hq : s.q 1 + 1 + (s.q 2 + 1) = s'.q 0 := by omega
    rw [← mul_add, hq]
  have hsum2 : s'.q 0 * (s'.q 1 + 1) + s'.q 0 * (s'.q 2 + 1) = s.q 0 * s'.q 0 := by
    have hq : s'.q 1 + 1 + (s'.q 2 + 1) = s.q 0 := by omega
    rw [← mul_add, hq, mul_comm]
  have hch2 : s.q 0 * (s.q 2 + 1) = s'.q 0 * (s'.q 2 + 1) := by omega
  have hc1 : (s.q 0 : ℝ) * ((s.q 1 : ℝ) + 1) = (s'.q 0 : ℝ) * ((s'.q 1 : ℝ) + 1) := by
    exact_mod_cast hch
  have hc2 : (s.q 0 : ℝ) * ((s.q 2 : ℝ) + 1) = (s'.q 0 : ℝ) * ((s'.q 2 : ℝ) + 1) := by
    exact_mod_cast hch2
  rw [totalExitRate_lambda, totalExitRate_lambda]; simp only [mul_assoc, hc1, hc2]

/-- General Dicke-shell reflection tie (`q₃ ↦ N - 1 - q₃`) for the Vee topology: whenever
`s, s' : LatticeState N` satisfy `s.q 2 + s'.q 2 = N - 1` and
`s.q 0 * (s.q 2 + 1) = s'.q 0 * (s'.q 2 + 1)`, both channels' bosonic edge factors agree term
by term and `totalExitRate .vee Γ s = totalExitRate .vee Γ s'` for every `Γ`. -/
theorem vee_dickeShell_reflection_tie {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ)
    {s s' : LatticeState N} (href : s.q 2 + s'.q 2 = N - 1)
    (hch : s.q 0 * (s.q 2 + 1) = s'.q 0 * (s'.q 2 + 1)) :
    totalExitRate .vee Γ s = totalExitRate .vee Γ s' := by
  have hs := s.sum_eq; have hs' := s'.sum_eq
  cases N with
  | zero =>
    have hs0 : s.q 0 = 0 := by omega
    have hs1 : s.q 1 = 0 := by omega
    have hs'0 : s'.q 0 = 0 := by omega
    have hs'1 : s'.q 1 = 0 := by omega
    rw [totalExitRate_vee, totalExitRate_vee, hs0, hs1, hs'0, hs'1]; simp
  | succ M =>
    have href' : s.q 2 + s'.q 2 = M := href
    have hsum1 : s.q 0 * (s.q 2 + 1) + s.q 1 * (s.q 2 + 1) = (s'.q 2 + 1) * (s.q 2 + 1) := by
      have hq : s.q 0 + s.q 1 = s'.q 2 + 1 := by omega
      rw [← add_mul, hq]
    have hsum2 : s'.q 0 * (s'.q 2 + 1) + s'.q 1 * (s'.q 2 + 1) = (s'.q 2 + 1) * (s.q 2 + 1) := by
      have hq : s'.q 0 + s'.q 1 = s.q 2 + 1 := by omega
      rw [← add_mul, hq, mul_comm]
    have hch2 : s.q 1 * (s.q 2 + 1) = s'.q 1 * (s'.q 2 + 1) := by omega
    have hc1 : (s.q 0 : ℝ) * ((s.q 2 : ℝ) + 1) = (s'.q 0 : ℝ) * ((s'.q 2 : ℝ) + 1) := by
      exact_mod_cast hch
    have hc2 : (s.q 1 : ℝ) * ((s.q 2 : ℝ) + 1) = (s'.q 1 : ℝ) * ((s'.q 2 : ℝ) + 1) := by
      exact_mod_cast hch2
    rw [totalExitRate_vee, totalExitRate_vee]; simp only [mul_assoc, hc1, hc2]

end PalindromeAndDegeneracies

end

end Papers.arxiv_2608_22664
