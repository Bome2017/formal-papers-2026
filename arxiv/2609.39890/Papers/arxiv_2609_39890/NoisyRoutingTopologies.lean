module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nur Mohammad Sanfui, Supriyo Dutta,
   "Quantum State Routing and Perfect State Transfer on Signed Graphs under Environmental
   Noise", arXiv:2609.39890 (v1), https://arxiv.org/abs/2609.39890v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39890.GluedTree
public import Papers.arxiv_2609_39890.DumbbellSwitch
public import Papers.arxiv_2609_39890.NoisyRouting

/-!
# Topology-Specific Noisy Quantum Routing on Signed Trees, Cycles, and Dumbbells

End-to-end target state fidelities and classical `2/3`-benchmark hop horizons for rooted glued
signed trees, signed even cycles, and negative-bridge signed dumbbell switches under generalized
amplitude damping and interleaved pure phase damping (`arXiv:2609.39890v1`, Section 6).

## Main declarations

- `Papers.arxiv_2609_39890.gluedSignedTree_adcStateFidelity`,
  `Papers.arxiv_2609_39890.gluedSignedTree_adcStateFidelity_periodic`,
  `Papers.arxiv_2609_39890.gluedSignedTree_adcStateFidelity_gt_two_thirds_iff`,
  `Papers.arxiv_2609_39890.gluedSignedTree_adcStateFidelity_one_fiftieth_gt_two_thirds_iff`:
  exact `(1 - λ)^{2d}` amplitude-damping fidelity on glued signed trees and `d ≤ 10` threshold at
  `λ = 1/50`.
- `Papers.arxiv_2609_39890.dumbbellNegBridge_adcStateFidelity`,
  `Papers.arxiv_2609_39890.dumbbellNegBridge_adcStateFidelity_odd_mul`,
  `Papers.arxiv_2609_39890.dumbbellNegBridge_adcStateFidelity_gt_two_thirds_iff`,
  `Papers.arxiv_2609_39890.dumbbellNegBridge_adcStateFidelity_one_fiftieth_gt_two_thirds_iff`:
  exact `(1 - λ)^{m + 1 + n}` amplitude-damping fidelity on `Σ₂ = dumbbellNegBridge m n` and
  `m + 1 + n ≤ 20` threshold at `λ = 1/50`.
- `Papers.arxiv_2609_39890.evenCycleSigned`,
  `Papers.arxiv_2609_39890.evenCycleSigned_dephasingStateFidelity`,
  `Papers.arxiv_2609_39890.evenCycleSigned_dephasingStateFidelity_gt_two_thirds_iff`, and
`Papers.arxiv_2609_39890.evenCycleSigned_dephasingStateFidelity_one_fiftieth_gt_two_thirds_iff`:
  exact two-path pure-dephasing fidelity `1/2 + (1/2)(1 - p)^m` on signed even cycles `C_{2m}`.
- `Papers.arxiv_2609_39890.dumbbellNegBridge_dephasingStateFidelity`,
  `Papers.arxiv_2609_39890.dumbbellNegBridge_dephasingStateFidelity_gt_twoPath_of_small`,
  `Papers.arxiv_2609_39890.tendsto_dumbbellNegBridge_dephasingStateFidelity_sub_twoPath`,
  `Papers.arxiv_2609_39890.dumbbellNegBridge_dephasingStateFidelity_lt_twoPath_of_ge_half`,
  `Papers.arxiv_2609_39890.dumbbellNegBridge_two_two_dephasingStateFidelity_half`,
  `Papers.arxiv_2609_39890.dumbbellNegBridge_dephasingStateFidelity_ne_twoPath`,
  `Papers.arxiv_2609_39890.dumbbellD406_dephasingStateFidelity_half`,
  `Papers.arxiv_2609_39890.dumbbellD406_dephasingStateFidelity_ne_twoPath`,
  `Papers.arxiv_2609_39890.dumbbellNegBridge_dephasing_one_fiftieth_lt`,
  `Papers.arxiv_2609_39890.dumbbellNegBridge_dephasing_horizon_examples`,
  `Papers.arxiv_2609_39890.dumbbellNegBridge_balanced_dephasing_iff`:
  exact interleaved pure-dephasing fidelity `(1/4)(1 + (1 - p)^m)(1 + (1 - p)^n)` on `Σ₂`,
  small-noise bridge-immunity comparison, concrete `p = 1/2` counterexamples to
  `1/2 + (1/2)(1 - p)^τ`, and `p = 1/50` hop-horizon bounds (`τ ≤ 53` generally, `m = n ≤ 22` /
  `τ ≤ 45` when balanced).

## Source correspondence

Corresponds to `Glued_Tree.tex` (`arXiv:2609.39890v1`), Section 6:
- `Glued_Tree.tex:1127–1136` (Section 6.1, topology specializations under amplitude damping):
  `gluedSignedTree_adcStateFidelity`, `gluedSignedTree_adcStateFidelity_periodic`,
  `gluedSignedTree_adcStateFidelity_one_fiftieth_gt_two_thirds_iff`,
  `dumbbellNegBridge_adcStateFidelity`, `dumbbellNegBridge_adcStateFidelity_odd_mul`,
  `dumbbellNegBridge_adcStateFidelity_one_fiftieth_gt_two_thirds_iff`.
- `Glued_Tree.tex:1164–1173` (Section 6.2, pure phase damping on cycles, dumbbells, and depth-`1`
  trees; general `d ≥ 1` glued trees appear in `NoisyGluedTree` and `NoisyGluedTreeExamples`):
  `evenCycleSigned_dephasingStateFidelity`,
  `evenCycleSigned_dephasingStateFidelity_one_fiftieth_gt_two_thirds_iff`,
  `dumbbellNegBridge_dephasingStateFidelity`,
  `dumbbellNegBridge_dephasing_one_fiftieth_lt`,
  `gluedSignedTree_depth_one_binary_dephasingStateFidelity`.

## Formalization Notes

In `Glued_Tree.tex:1164–1172` (`arXiv:2609.39890v1`, Section 6.2), the two-path interferometer
formula `F_phase(τ; p) = 1/2 + (1/2)(1 - p)^τ` (exact on a single even cycle `C_{2m}`, proved in
`evenCycleSigned_dephasingStateFidelity`, and on depth-`1` binary glued trees, proved in
`gluedSignedTree_depth_one_binary_dephasingStateFidelity`) is asserted directly for the signed
dumbbell graph at `τ = m + 1 + n` (with hop horizon `τ_max ≈ 55` at `p = 0.02 = 1/50`) and
extended to glued binary trees under Equation (9). Because the two counter-propagating branches
recombine into the single computational-basis bridge arc `(2m, m)` at step `m + 1` before
splitting onto `C_{2n}`, the exact interleaved pure-dephasing fidelity on
`Σ₂ = dumbbellNegBridge m n` is `(1/4)(1 + (1 - p)^m)(1 + (1 - p)^n)`
(`dumbbellNegBridge_dephasingStateFidelity`), refuted at `p = 1/2` by
`dumbbellNegBridge_dephasingStateFidelity_ne_twoPath` (`25/64 ≠ 33/64`) and
`dumbbellD406_dephasingStateFidelity_ne_twoPath` (`45/128 ≠ 65/128`). Moreover, at `p = 1/50`,
every `Σ₂` with `m + 1 + n ≥ 54` (including `τ = 54, 55`) drops strictly below `2/3`
(`dumbbellNegBridge_dephasing_one_fiftieth_lt`; symmetric `m = n` only holds for `m ≤ 22`,
`τ ≤ 45`). See `NoisyGluedTree` and `NoisyGluedTreeExamples` for the corresponding exact
depth-`d ≥ 2` binary glued-tree fidelity (`d ≤ 11` / `τ ≤ 22` at `p = 1/50`), and
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39890

open Matrix SimpleGraph
open scoped ComplexOrder Matrix

/-! ### Section 6.1: Topology Specializations under Generalized Amplitude Damping -/

section AmplitudeDampingTopologies

variable {V : Type*} [Fintype V] [DecidableEq V] {S : SignedSimpleGraph V}
  [DecidableRel S.graph.Adj] {r : V} {d : ℕ} {levelSign : ℕ → Graph.Sign}

/-- Delivered end-to-end state fidelity `(1 - lam) ^ (2 * d)` between the roots of
`gluedSignedTree S r` at arrival time `τ = 2 * d` under amplitude damping `lam ∈ [0, 1]`. -/
theorem gluedSignedTree_adcStateFidelity
    (h : IsAlternatingUniformSignedTree S r d levelSign) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) :
    (gluedSignedTree S r).adcStateFidelity (1 / 2) lam (gluedLeftRoot S.graph r)
      (gluedRightRoot S.graph r) (2 * d) = (1 - lam) ^ (2 * d) :=
  SignedSimpleGraph.HasPST.adcStateFidelity_eq (gluedSignedTree S r) (by norm_num) (by norm_num)
    hlam0 hlam1 (gluedSignedTree_hasPST_roots h)

/-- Periodic amplitude-damping fidelity `(1 - lam) ^ ((4 * k + 2) * d)` at all revival-transfer
times `(4 * k + 2) * d` on `gluedSignedTree S r`. -/
theorem gluedSignedTree_adcStateFidelity_periodic
    (h : IsAlternatingUniformSignedTree S r d levelSign) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) (k : ℕ) :
    (gluedSignedTree S r).adcStateFidelity (1 / 2) lam (gluedLeftRoot S.graph r)
      (gluedRightRoot S.graph r) ((4 * k + 2) * d) = (1 - lam) ^ ((4 * k + 2) * d) :=
  SignedSimpleGraph.HasPST.adcStateFidelity_eq (gluedSignedTree S r) (by norm_num) (by norm_num)
    hlam0 hlam1 (gluedSignedTree_hasPST_roots_periodic h k)

/-- Exact quantum-advantage threshold `F_{r₁ → r₂}(2d; lam) > 2/3` on `gluedSignedTree S r` for
`lam ∈ (0, 1)`. -/
theorem gluedSignedTree_adcStateFidelity_gt_two_thirds_iff
    (h : IsAlternatingUniformSignedTree S r d levelSign) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    (gluedSignedTree S r).adcStateFidelity (1 / 2) lam (gluedLeftRoot S.graph r)
      (gluedRightRoot S.graph r) (2 * d) > 2 / 3 ↔
      ((2 * d : ℕ) : ℝ) < Real.log (2 / 3) / Real.log (1 - lam) := by
  rw [gluedSignedTree_adcStateFidelity h hlam0.le hlam1.le]
  exact adcHorizon_threshold_iff hlam0 hlam1 (2 * d)

/-- At waveguide loss rate `lam = 1 / 50 = 0.02`, `gluedSignedTree S r` beats the classical
`2 / 3` fidelity threshold at arrival time `2 * d` if and only if tree depth `d ≤ 10`. -/
theorem gluedSignedTree_adcStateFidelity_one_fiftieth_gt_two_thirds_iff
    (h : IsAlternatingUniformSignedTree S r d levelSign) :
    (gluedSignedTree S r).adcStateFidelity (1 / 2) (1 / 50) (gluedLeftRoot S.graph r)
      (gluedRightRoot S.graph r) (2 * d) > 2 / 3 ↔ d ≤ 10 := by
  rw [gluedSignedTree_adcStateFidelity h (by norm_num) (by norm_num)]
  exact adc_gluedTree_depth_one_fiftieth d

/-- Delivered end-to-end state fidelity `(1 - lam) ^ (m + 1 + n)` from `0` to `2m + n` on
`Σ₂ = dumbbellNegBridge m n` at arrival time `τ = m + 1 + n` under amplitude damping
`lam ∈ [0, 1]`. -/
theorem dumbbellNegBridge_adcStateFidelity {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    (dumbbellNegBridge m n).adcStateFidelity (1 / 2) lam ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩
      (m + 1 + n) = (1 - lam) ^ (m + 1 + n) :=
  SignedSimpleGraph.HasPST.adcStateFidelity_eq (dumbbellNegBridge m n) (by norm_num) (by norm_num)
    hlam0 hlam1 (dumbbellNegBridge_hasPST hm hn)

/-- Periodic amplitude-damping fidelity `(1 - lam) ^ ((2 * k + 1) * (m + 1 + n))` at all odd
multiples of `m + 1 + n` on `Σ₂ = dumbbellNegBridge m n`. -/
theorem dumbbellNegBridge_adcStateFidelity_odd_mul {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (k : ℕ) :
    (dumbbellNegBridge m n).adcStateFidelity (1 / 2) lam ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩
      ((2 * k + 1) * (m + 1 + n)) = (1 - lam) ^ ((2 * k + 1) * (m + 1 + n)) :=
  SignedSimpleGraph.HasPST.adcStateFidelity_eq (dumbbellNegBridge m n) (by norm_num) (by norm_num)
    hlam0 hlam1 (dumbbellNegBridge_hasPST_odd_mul hm hn k)

/-- Exact quantum-advantage threshold `F_{0 → 2m+n}(m + 1 + n; lam) > 2/3` on
`Σ₂ = dumbbellNegBridge m n` for `lam ∈ (0, 1)`. -/
theorem dumbbellNegBridge_adcStateFidelity_gt_two_thirds_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (dumbbellNegBridge m n).adcStateFidelity (1 / 2) lam ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩
      (m + 1 + n) > 2 / 3 ↔
      ((m + 1 + n : ℕ) : ℝ) < Real.log (2 / 3) / Real.log (1 - lam) := by
  rw [dumbbellNegBridge_adcStateFidelity hm hn hlam0.le hlam1.le]
  exact adcHorizon_threshold_iff hlam0 hlam1 (m + 1 + n)

/-- At waveguide loss rate `lam = 1 / 50 = 0.02`, `Σ₂ = dumbbellNegBridge m n` beats the classical
`2 / 3` fidelity threshold at arrival time `m + 1 + n` if and only if `m + 1 + n ≤ 20`. -/
theorem dumbbellNegBridge_adcStateFidelity_one_fiftieth_gt_two_thirds_iff {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellNegBridge m n).adcStateFidelity (1 / 2) (1 / 50) ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩
      (m + 1 + n) > 2 / 3 ↔ m + 1 + n ≤ 20 := by
  rw [dumbbellNegBridge_adcStateFidelity hm hn (by norm_num) (by norm_num)]
  exact adc_benchmark_one_fiftieth (m + 1 + n)

end AmplitudeDampingTopologies

/-! ### Section 6.2: Exact Two-Path Pure-Dephasing Fidelity on Signed Even Cycles `C_{2m}` -/

section EvenCycleDephasing

/-- Signed even cycle `C_{2m}` on `Fin (2 * m)` equipped with an arbitrary edge-sign assignment
`σ : Sym2 (Fin (2 * m)) → Graph.Sign`. -/
def evenCycleSigned (m : ℕ) (σ : Sym2 (Fin (2 * m)) → Graph.Sign) :
    SignedSimpleGraph (Fin (2 * m)) where
  graph := SimpleGraph.cycleGraph (2 * m)
  sign := σ

theorem evenCycleSigned_def (m : ℕ) (σ : Sym2 (Fin (2 * m)) → Graph.Sign) :
    evenCycleSigned m σ = ⟨SimpleGraph.cycleGraph (2 * m), σ⟩ := by rfl

@[simp]
theorem evenCycleSigned_graph (m : ℕ) (σ : Sym2 (Fin (2 * m)) → Graph.Sign) :
    (evenCycleSigned m σ).graph = SimpleGraph.cycleGraph (2 * m) := by rfl

@[simp]
theorem evenCycleSigned_sign (m : ℕ) (σ : Sym2 (Fin (2 * m)) → Graph.Sign)
    (e : Sym2 (Fin (2 * m))) :
    (evenCycleSigned m σ).sign e = σ e := by rfl

/-- Decidable adjacency for `(evenCycleSigned m σ).graph`. -/
instance instDecidableRelEvenCycleSignedAdj (m : ℕ) (σ : Sym2 (Fin (2 * m)) → Graph.Sign) :
    DecidableRel (evenCycleSigned m σ).graph.Adj :=
  fun u v ↦ decidable_of_iff ((SimpleGraph.cycleGraph (2 * m)).Adj u v) (by simp)

private theorem cycleGraph_adj_val_iff {L : ℕ} (hL : 3 ≤ L) (a b : Fin L) :
    (SimpleGraph.cycleGraph L).Adj a b ↔
      a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
        (a.val = 0 ∧ b.val + 1 = L) ∨ (b.val = 0 ∧ a.val + 1 = L) := by
  rw [SimpleGraph.cycleGraph_adj']
  have ha := a.isLt
  have hb := b.isLt
  have hsub1 : (a - b).val = (L - b.val + a.val) % L := rfl
  have hsub2 : (b - a).val = (L - a.val + b.val) % L := rfl
  rw [hsub1, hsub2]
  have mod_eq_one : ∀ x y : ℕ, x < L → y < L →
      ((L - y + x) % L = 1 ↔ y + 1 = x ∨ (x = 0 ∧ y + 1 = L)) := by
    intro x y hx hy
    by_cases hxy : y ≤ x
    · have h1 : L - y + x = L + (x - y) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [mod_eq_one a.val b.val ha hb, mod_eq_one b.val a.val hb ha]
  tauto

private theorem evenCycleSigned_adj_iff_val {m : ℕ} (hm : 2 ≤ m)
    (σ : Sym2 (Fin (2 * m)) → Graph.Sign) (a b : Fin (2 * m)) :
    (evenCycleSigned m σ).graph.Adj a b ↔
      a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
        (a.val = 0 ∧ b.val + 1 = 2 * m) ∨ (b.val = 0 ∧ a.val + 1 = 2 * m) := by
  rw [evenCycleSigned_graph]
  exact cycleGraph_adj_val_iff (by omega) a b

private theorem evenCycleSigned_degree_eq_two {m : ℕ} (hm : 2 ≤ m)
    (σ : Sym2 (Fin (2 * m)) → Graph.Sign) (v : Fin (2 * m)) :
    (evenCycleSigned m σ).graph.degree v = 2 := by
  rw [← (evenCycleSigned m σ).graph.card_neighborFinset_eq_degree]
  have hv := v.isLt
  let prev : Fin (2 * m) := ⟨if v.val = 0 then 2 * m - 1 else v.val - 1, by split_ifs <;> omega⟩
  let next : Fin (2 * m) := ⟨if v.val + 1 = 2 * m then 0 else v.val + 1, by split_ifs <;> omega⟩
  have hnb : (evenCycleSigned m σ).graph.neighborFinset v = {prev, next} := by
    ext w
    have hw := w.isLt
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, evenCycleSigned_adj_iff_val hm σ, prev, next]
    split_ifs <;> omega
  have hne : prev ≠ next := by simp only [ne_eq, Fin.ext_iff, prev, next]; split_ifs <;> omega
  rw [hnb, Finset.card_pair hne]

private def evenCycleCWDart {m : ℕ} (hm : 2 ≤ m) (σ : Sym2 (Fin (2 * m)) → Graph.Sign)
    (k : Fin (m + 1)) : (evenCycleSigned m σ).graph.Dart :=
  ⟨(⟨k.val, by omega⟩,
    ⟨if k.val = 0 then 2 * m - 1 else k.val - 1, by split_ifs <;> omega⟩), by
    rw [evenCycleSigned_adj_iff_val hm σ]; dsimp only; split_ifs <;> omega⟩

private def evenCycleCCWDart {m : ℕ} (hm : 2 ≤ m) (σ : Sym2 (Fin (2 * m)) → Graph.Sign)
    (k : Fin (m + 1)) : (evenCycleSigned m σ).graph.Dart :=
  ⟨(⟨if k.val = 0 then 0 else 2 * m - k.val, by split_ifs <;> omega⟩,
    ⟨if k.val = 0 then 1 else if k.val = 1 then 0 else 2 * m - (k.val - 1), by
      split_ifs <;> omega⟩), by
    rw [evenCycleSigned_adj_iff_val hm σ]; dsimp only; split_ifs <;> omega⟩

/-- On any signed even cycle `evenCycleSigned m σ` (`2 ≤ m`), the interleaved pure-dephasing
target fidelity from `0` to the antipodal vertex `m` at arrival time `τ = m` equals
`1 / 2 + (1 / 2) * (1 - p) ^ m` for every `p ∈ [0, 1]` and every edge-sign assignment `σ`. -/
theorem evenCycleSigned_dephasingStateFidelity {m : ℕ} (hm : 2 ≤ m)
    (σ : Sym2 (Fin (2 * m)) → Graph.Sign) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (evenCycleSigned m σ).dephasingStateFidelity (1 / 2) p ⟨0, by omega⟩ ⟨m, by omega⟩ m =
      1 / 2 + (1 / 2) * (1 - p) ^ m := by
  set S := evenCycleSigned m σ
  have hne : ∀ k : Fin (m + 1), evenCycleCWDart hm σ k ≠ evenCycleCCWDart hm σ k := fun k ↦ by
    intro heq
    have hfst := congrArg (fun d : S.graph.Dart ↦ d.fst.val) heq
    have hsnd := congrArg (fun d : S.graph.Dart ↦ d.snd.val) heq
    dsimp [evenCycleCWDart, evenCycleCCWDart] at hfst hsnd
    have hk := k.isLt
    split_ifs at hfst hsnd <;> omega
  have hu : S.vertexState ⟨0, by omega⟩ =
      (1 / Real.sqrt 2 : ℝ) •
        (Pi.single (evenCycleCWDart hm σ 0) (1 : ℂ) +
          Pi.single (evenCycleCCWDart hm σ 0) (1 : ℂ)) :=
    S.vertexState_eq_twoMode_of_degree_eq_two (evenCycleSigned_degree_eq_two hm σ _) rfl rfl
      (hne 0)
  have hv : S.vertexState ⟨m, by omega⟩ =
      (1 / Real.sqrt 2 : ℝ) •
        (Pi.single (evenCycleCWDart hm σ (Fin.last m)) (1 : ℂ) +
          Pi.single (evenCycleCCWDart hm σ (Fin.last m)) (1 : ℂ)) := by
    refine S.vertexState_eq_twoMode_of_degree_eq_two (evenCycleSigned_degree_eq_two hm σ _)
      rfl ?_ (hne (Fin.last m))
    ext
    dsimp [evenCycleCCWDart, Fin.last]
    split_ifs <;> omega
  refine S.dephasingStateFidelity_twoPath_eq hp0 hp1 (evenCycleCWDart hm σ)
    (evenCycleCCWDart hm σ) hne hu hv (fun k ↦ ?_) (fun k ↦ ?_)
  · have hk := k.isLt
    have hadj_next : S.graph.Adj (evenCycleCWDart hm σ k.castSucc).fst ⟨k.val + 1, by omega⟩ := by
      rw [evenCycleSigned_adj_iff_val hm σ]; dsimp [evenCycleCWDart]; omega
    rw [S.szegedyWalk_half_mulVec_single_of_degree_eq_two
      (evenCycleSigned_degree_eq_two hm σ _) hadj_next (evenCycleCWDart hm σ k.castSucc).adj
      (by simp only [ne_eq, Fin.ext_iff, evenCycleCWDart, Fin.val_castSucc]; split_ifs <;> omega)]
    refine congrArg (fun d ↦ Pi.single d (1 : ℂ)) ?_
    apply Dart.ext; apply Prod.ext
    · ext; simp [evenCycleCWDart]
    · ext; simp [evenCycleCWDart]
  · have hk := k.isLt
    let uNext : Fin (2 * m) := ⟨2 * m - (k.val + 1), by omega⟩
    have hadj_next : S.graph.Adj (evenCycleCCWDart hm σ k.castSucc).fst uNext := by
      rw [evenCycleSigned_adj_iff_val hm σ]; dsimp [evenCycleCCWDart, uNext]
      split_ifs <;> omega
    rw [S.szegedyWalk_half_mulVec_single_of_degree_eq_two
      (evenCycleSigned_degree_eq_two hm σ _) hadj_next (evenCycleCCWDart hm σ k.castSucc).adj
      (by
        simp only [ne_eq, Fin.ext_iff, evenCycleCCWDart, uNext, Fin.val_castSucc]
        split_ifs <;> omega)]
    refine congrArg (fun d ↦ Pi.single d (1 : ℂ)) ?_
    apply Dart.ext; apply Prod.ext
    · simp [evenCycleCCWDart, uNext]
    · ext; dsimp [evenCycleCCWDart, uNext]; split_ifs <;> omega

/-- Exact `2 / 3` quantum-advantage threshold on `evenCycleSigned m σ` for `p ∈ (0, 1)`. -/
theorem evenCycleSigned_dephasingStateFidelity_gt_two_thirds_iff {m : ℕ} (hm : 2 ≤ m)
    (σ : Sym2 (Fin (2 * m)) → Graph.Sign) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (evenCycleSigned m σ).dephasingStateFidelity (1 / 2) p ⟨0, by omega⟩ ⟨m, by omega⟩ m >
      2 / 3 ↔ (m : ℝ) < Real.log (1 / 3) / Real.log (1 - p) := by
  rw [evenCycleSigned_dephasingStateFidelity hm σ hp0.le hp1.le]
  exact dephasingHorizon_threshold_iff hp0 hp1 m

/-- At optical dephasing rate `p = 1 / 50 = 0.02`, `evenCycleSigned m σ` (`2 ≤ m`) beats `2 / 3`
at `τ = m` if and only if `m ≤ 54`. -/
theorem evenCycleSigned_dephasingStateFidelity_one_fiftieth_gt_two_thirds_iff {m : ℕ}
    (hm : 2 ≤ m) (σ : Sym2 (Fin (2 * m)) → Graph.Sign) :
    (evenCycleSigned m σ).dephasingStateFidelity (1 / 2) (1 / 50) ⟨0, by omega⟩ ⟨m, by omega⟩ m >
      2 / 3 ↔ m ≤ 54 := by
  rw [evenCycleSigned_dephasingStateFidelity hm σ (by norm_num) (by norm_num)]
  exact dephasing_benchmark_one_fiftieth m

/-- Depth-`1` binary glued signed tree positive two-path pure-dephasing theorem: when `(S, r)` has
depth `d = 1` and `2` root children, the interleaved pure-dephasing target fidelity between `r₁`
and `r₂` at `τ = 2` is `1 / 2 + (1 / 2) * (1 - p) ^ 2`. -/
theorem gluedSignedTree_depth_one_binary_dephasingStateFidelity
    {V : Type*} [Fintype V] [DecidableEq V] {S : SignedSimpleGraph V} [DecidableRel S.graph.Adj]
    {r : V} {levelSign : ℕ → Graph.Sign} (h : IsAlternatingUniformSignedTree S r 1 levelSign)
    (hbin : (h.isTree.childrenFinset r r).card = 2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (gluedSignedTree S r).dephasingStateFidelity (1 / 2) p (gluedLeftRoot S.graph r)
      (gluedRightRoot S.graph r) 2 = 1 / 2 + (1 / 2) * (1 - p) ^ 2 := by
  obtain ⟨c₁, c₂, hc₁₂, hC⟩ := Finset.card_eq_two.mp hbin
  have hc₁_mem : c₁ ∈ h.isTree.childrenFinset r r := by rw [hC]; simp
  have hc₂_mem : c₂ ∈ h.isTree.childrenFinset r r := by rw [hC]; simp
  have hc₁_ch := h.isTree.mem_childrenFinset_iff.mp hc₁_mem
  have hc₂_ch := h.isTree.mem_childrenFinset_iff.mp hc₂_mem
  have hl₁ : IsRootedLeaf S.graph r c₁ := (h.isRootedLeaf_iff_dist_eq c₁).mpr
    ((h.isTree.isChild_iff_adj_and_dist_eq.mp hc₁_ch).2.trans (by simp))
  have hl₂ : IsRootedLeaf S.graph r c₂ := (h.isRootedLeaf_iff_dist_eq c₂).mpr
    ((h.isTree.isChild_iff_adj_and_dist_eq.mp hc₂_ch).2.trans (by simp))
  let r₁ := gluedLeftRoot S.graph r
  let r₂ := gluedRightRoot S.graph r
  have hadjL₁ : (gluedSignedTree S r).graph.Adj r₁ (.inr c₁) := by
    rw [gluedSignedTree_graph,
      show r₁ = embedLeft S.graph r r from (embedLeft_root S.graph r).symm,
      ← embedRight_apply S.graph r c₁, ← embedLeft_eq_embedRight_of_isRootedLeaf hl₁]
    exact (embedLeft S.graph r).map_adj_iff.mpr hc₁_ch.adj
  have hadjL₂ : (gluedSignedTree S r).graph.Adj r₁ (.inr c₂) := by
    rw [gluedSignedTree_graph,
      show r₁ = embedLeft S.graph r r from (embedLeft_root S.graph r).symm,
      ← embedRight_apply S.graph r c₂, ← embedLeft_eq_embedRight_of_isRootedLeaf hl₂]
    exact (embedLeft S.graph r).map_adj_iff.mpr hc₂_ch.adj
  have hadjR₁ : (gluedSignedTree S r).graph.Adj r₂ (.inr c₁) := by
    rw [gluedSignedTree_graph,
      show r₂ = embedRight S.graph r r from (embedRight_root S.graph r).symm,
      ← embedRight_apply S.graph r c₁]
    exact (embedRight S.graph r).map_adj_iff.mpr hc₁_ch.adj
  have hadjR₂ : (gluedSignedTree S r).graph.Adj r₂ (.inr c₂) := by
    rw [gluedSignedTree_graph,
      show r₂ = embedRight S.graph r r from (embedRight_root S.graph r).symm,
      ← embedRight_apply S.graph r c₂]
    exact (embedRight S.graph r).map_adj_iff.mpr hc₂_ch.adj
  have hdegL : (gluedSignedTree S r).graph.degree r₁ = 2 := by
    have hnb : (gluedSignedTree S r).graph.neighborFinset r₁ = {.inr c₁, .inr c₂} := by
      ext y
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, gluedSignedTree_graph,
        show r₁ = gluedLeftRoot S.graph r from rfl, gluedLeftRoot_def, gluedTree_adj_inl_iff]
      constructor
      · rintro ⟨w, hrw, rfl⟩
        have hwC : w ∈ h.isTree.childrenFinset r r := h.isTree.mem_childrenFinset_iff.mpr
          ((h.isTree.adj_iff_isChild_or_isChild (o := r)).mp hrw |>.elim id
            fun hc ↦ False.elim (hc.ne_root rfl))
        rw [hC, Finset.mem_insert, Finset.mem_singleton] at hwC
        rcases hwC with rfl | rfl
        · exact Or.inl ((embedLeft_eq_embedRight_of_isRootedLeaf hl₁).trans
            (embedRight_apply S.graph r _))
        · exact Or.inr ((embedLeft_eq_embedRight_of_isRootedLeaf hl₂).trans
            (embedRight_apply S.graph r _))
      · rintro (rfl | rfl)
        · exact ⟨c₁, hc₁_ch.adj, ((embedLeft_eq_embedRight_of_isRootedLeaf hl₁).trans
            (embedRight_apply S.graph r c₁)).symm⟩
        · exact ⟨c₂, hc₂_ch.adj, ((embedLeft_eq_embedRight_of_isRootedLeaf hl₂).trans
            (embedRight_apply S.graph r c₂)).symm⟩
    rw [← (gluedSignedTree S r).graph.card_neighborFinset_eq_degree, hnb,
      Finset.card_pair (fun heq ↦ hc₁₂ (Sum.inr.inj heq))]
  have hdegR : (gluedSignedTree S r).graph.degree r₂ = 2 := by
    have hnb : (gluedSignedTree S r).graph.neighborFinset r₂ = {.inr c₁, .inr c₂} := by
      ext y
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, gluedSignedTree_graph,
        show r₂ = .inr r from gluedRightRoot_def S.graph r,
        gluedTree_adj_inr_of_not_isRootedLeaf (not_isRootedLeaf_root S.graph r)]
      constructor
      · rintro ⟨w, hrw, rfl⟩
        have hwC : w ∈ h.isTree.childrenFinset r r := h.isTree.mem_childrenFinset_iff.mpr
          ((h.isTree.adj_iff_isChild_or_isChild (o := r)).mp hrw |>.elim id
            fun hc ↦ False.elim (hc.ne_root rfl))
        rw [hC, Finset.mem_insert, Finset.mem_singleton] at hwC
        rcases hwC with rfl | rfl
        · exact Or.inl (embedRight_apply S.graph r _)
        · exact Or.inr (embedRight_apply S.graph r _)
      · rintro (rfl | rfl)
        · exact ⟨c₁, hc₁_ch.adj, (embedRight_apply S.graph r c₁).symm⟩
        · exact ⟨c₂, hc₂_ch.adj, (embedRight_apply S.graph r c₂).symm⟩
    rw [← (gluedSignedTree S r).graph.card_neighborFinset_eq_degree, hnb,
      Finset.card_pair (fun heq ↦ hc₁₂ (Sum.inr.inj heq))]
  have hnb_c₁ : (gluedSignedTree S r).graph.neighborSet (.inr c₁) = {r₂, r₁} := by
    rw [gluedSignedTree_graph, gluedTree_neighborSet_inr_of_isRootedLeaf h.isTree hl₁,
      h.isTree.isAncestor_treeParent_of_isChild hc₁_ch, embedLeft_root, embedRight_root,
      Set.pair_comm]
  have hnb_c₂ : (gluedSignedTree S r).graph.neighborSet (.inr c₂) = {r₂, r₁} := by
    rw [gluedSignedTree_graph, gluedTree_neighborSet_inr_of_isRootedLeaf h.isTree hl₂,
      h.isTree.isAncestor_treeParent_of_isChild hc₂_ch, embedLeft_root, embedRight_root,
      Set.pair_comm]
  let ePos : Fin 3 → (gluedSignedTree S r).graph.Dart
    | ⟨0, _⟩ => ⟨(r₁, .inr c₁), hadjL₁⟩
    | ⟨1, _⟩ => ⟨(.inr c₂, r₁), hadjL₂.symm⟩
    | ⟨2, _⟩ => ⟨(r₂, .inr c₂), hadjR₂⟩
  let eNeg : Fin 3 → (gluedSignedTree S r).graph.Dart
    | ⟨0, _⟩ => ⟨(r₁, .inr c₂), hadjL₂⟩
    | ⟨1, _⟩ => ⟨(.inr c₁, r₁), hadjL₁.symm⟩
    | ⟨2, _⟩ => ⟨(r₂, .inr c₁), hadjR₁⟩
  have hne : ∀ k : Fin 3, ePos k ≠ eNeg k := by
    intro ⟨k, hk⟩
    interval_cases k
    · exact fun heq ↦ hc₁₂
        (Sum.inr.inj (congrArg (fun d : (gluedSignedTree S r).graph.Dart ↦ d.snd) heq))
    · exact fun heq ↦ hc₁₂.symm
        (Sum.inr.inj (congrArg (fun d : (gluedSignedTree S r).graph.Dart ↦ d.fst) heq))
    · exact fun heq ↦ hc₁₂.symm
        (Sum.inr.inj (congrArg (fun d : (gluedSignedTree S r).graph.Dart ↦ d.snd) heq))
  have hr₁_ne_r₂ : r₂ ≠ r₁ := (gluedLeftRoot_ne_gluedRightRoot S.graph r).symm
  have hc₁_ne_c₂ : (Sum.inr c₁ : GluedTreeVertex S.graph r) ≠ .inr c₂ :=
    fun heq ↦ hc₁₂ (Sum.inr.inj heq)
  refine (gluedSignedTree S r).dephasingStateFidelity_twoPath_eq hp0 hp1 ePos eNeg hne
    ((gluedSignedTree S r).vertexState_eq_twoMode_of_degree_eq_two hdegL rfl rfl (hne 0))
    ((gluedSignedTree S r).vertexState_eq_twoMode_of_degree_eq_two hdegR (e₁ := ePos 2)
      (e₂ := eNeg 2) rfl rfl (hne 2))
    (fun ⟨k, hk⟩ ↦ ?_) (fun ⟨k, hk⟩ ↦ ?_)
  · interval_cases k
    · exact (gluedSignedTree S r).szegedyWalk_half_mulVec_single_of_degree_eq_two hdegL hadjL₂
        hadjL₁ hc₁_ne_c₂.symm
    · exact (gluedSignedTree S r).szegedyWalk_half_mulVec_single_of_neighborSet_eq hr₁_ne_r₂
        hnb_c₂ hadjR₂.symm hadjL₂.symm
  · interval_cases k
    · exact (gluedSignedTree S r).szegedyWalk_half_mulVec_single_of_degree_eq_two hdegL hadjL₁
        hadjL₂ hc₁_ne_c₂
    · exact (gluedSignedTree S r).szegedyWalk_half_mulVec_single_of_neighborSet_eq hr₁_ne_r₂
        hnb_c₁ hadjR₁.symm hadjL₁.symm

end EvenCycleDephasing

/-! ### Section 6.2: Exact Interleaved Pure-Dephasing Fidelity on `Σ₂ = dumbbellNegBridge m n` -/

section DumbbellDephasing

private theorem krausChannel_smul_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : κ → Matrix ι ι ℂ) (c₁ c₂ : ℂ) (ρ₁ ρ₂ : Matrix ι ι ℂ) :
    krausChannel E (c₁ • ρ₁ + c₂ • ρ₂) =
      c₁ • krausChannel E ρ₁ + c₂ • krausChannel E ρ₂ := by
  simp only [krausChannel_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.sum_add_distrib, Finset.smul_sum]

private theorem noisyWalkStep_smul_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : Matrix ι ι ℂ) (E : κ → Matrix ι ι ℂ) (c₁ c₂ : ℂ) (ρ₁ ρ₂ : Matrix ι ι ℂ) :
    noisyWalkStep U E (c₁ • ρ₁ + c₂ • ρ₂) =
      c₁ • noisyWalkStep U E ρ₁ + c₂ • noisyWalkStep U E ρ₂ := by
  simp only [noisyWalkStep_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    krausChannel_smul_add]

private theorem noisyWalkEvol_smul_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : Matrix ι ι ℂ) (E : κ → Matrix ι ι ℂ) (t : ℕ) (c₁ c₂ : ℂ) (ρ₁ ρ₂ : Matrix ι ι ℂ) :
    noisyWalkEvol U E t (c₁ • ρ₁ + c₂ • ρ₂) =
      c₁ • noisyWalkEvol U E t ρ₁ + c₂ • noisyWalkEvol U E t ρ₂ := by
  induction t with
  | zero => simp
  | succ t ih => rw [noisyWalkEvol_succ, ih, noisyWalkStep_smul_add, ← noisyWalkEvol_succ,
      ← noisyWalkEvol_succ]

private theorem noisyWalkEvol_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : Matrix ι ι ℂ) (E : κ → Matrix ι ι ℂ) (t₁ t₂ : ℕ) (ρ : Matrix ι ι ℂ) :
    noisyWalkEvol U E (t₁ + t₂) ρ = noisyWalkEvol U E t₂ (noisyWalkEvol U E t₁ ρ) := by
  induction t₂ with
  | zero => simp
  | succ t₂ ih => rw [Nat.add_succ, noisyWalkEvol_succ, ih, ← noisyWalkEvol_succ]

private theorem pureTargetFidelity_real_smul_add {ι : Type*} [Fintype ι] (ψ : ι → ℂ)
    (a₁ a₂ : ℝ) (ρ₁ ρ₂ : Matrix ι ι ℂ) :
    pureTargetFidelity ψ ((a₁ : ℂ) • ρ₁ + (a₂ : ℂ) • ρ₂) =
      a₁ * pureTargetFidelity ψ ρ₁ + a₂ * pureTargetFidelity ψ ρ₂ := by
  simp only [pureTargetFidelity_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, RCLike.re_eq_complex_re, Complex.add_re, Complex.re_ofReal_mul]

private theorem pureDephasingChannel_pureStateDensity_single {ι : Type*} [DecidableEq ι]
    (p : ℝ) (d : ι) :
    pureDephasingChannel p (pureStateDensity (Pi.single d (1 : ℂ))) =
      pureStateDensity (Pi.single d (1 : ℂ)) := by
  ext x y
  rw [pureDephasingChannel_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte, pureStateDensity_apply, Pi.single_apply]
    by_cases hxd : x = d
    · subst hxd; simp [Ne.symm hxy]
    · simp [hxd]

/-- Symmetric two-arc superposition `ψ_+ = (1/√2)(|a⟩ + |b⟩)`. -/
private def twoArcPlus {ι : Type*} [DecidableEq ι] (a b : ι) : ι → ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Pi.single a 1 + Pi.single b 1)

/-- Antisymmetric two-arc superposition `ψ_- = (1/√2)(|a⟩ - |b⟩)`. -/
private def twoArcMinus {ι : Type*} [DecidableEq ι] (a b : ι) : ι → ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Pi.single a 1 - Pi.single b 1)

/-- Two-arc density matrix decomposed into symmetric and antisymmetric pure states with relative
coherence `c`: `((1 + c)/2) |ψ_+⟩⟨ψ_+| + ((1 - c)/2) |ψ_-⟩⟨ψ_-|`. -/
private def mixedArcPair {ι : Type*} [DecidableEq ι] (a b : ι) (c : ℝ) : Matrix ι ι ℂ :=
  (((1 + c) / 2 : ℝ) : ℂ) • pureStateDensity (twoArcPlus a b) +
    (((1 - c) / 2 : ℝ) : ℂ) • pureStateDensity (twoArcMinus a b)

private theorem pureStateDensity_twoArcPlus_eq_mixedArcPair {ι : Type*} [DecidableEq ι]
    (a b : ι) :
    pureStateDensity (twoArcPlus a b) = mixedArcPair a b 1 := by
  simp [mixedArcPair]

private theorem conj_mixedArcPair {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    {a b a' b' : ι} (c : ℝ) (ha : U.mulVec (Pi.single a 1) = Pi.single a' 1)
    (hb : U.mulVec (Pi.single b 1) = Pi.single b' 1) :
    U * mixedArcPair a b c * Uᴴ = mixedArcPair a' b' c := by
  have hp : U.mulVec (twoArcPlus a b) = twoArcPlus a' b' := by
    simp [twoArcPlus, Matrix.mulVec_smul, Matrix.mulVec_add, ha, hb]
  have hm : U.mulVec (twoArcMinus a b) = twoArcMinus a' b' := by
    simp [twoArcMinus, Matrix.mulVec_smul, Matrix.mulVec_sub, ha, hb]
  rw [mixedArcPair, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, mul_pureStateDensity_conjTranspose,
    mul_pureStateDensity_conjTranspose, hp, hm, mixedArcPair]

private theorem pureDephasingChannel_mixedArcPair {ι : Type*} [DecidableEq ι] (p : ℝ)
    {a b : ι} (hab : a ≠ b) (c : ℝ) :
    pureDephasingChannel p (mixedArcPair a b c) = mixedArcPair a b ((1 - p) * c) := by
  ext x y
  rw [pureDephasingChannel_apply]
  let sa : ι → ℂ := Pi.single a 1
  let sb : ι → ℂ := Pi.single b 1
  have entry_eq : ∀ d : ℝ,
      mixedArcPair a b d x y =
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          ((sa x * star (sa y) + sb x * star (sb y)) +
            (d : ℂ) * (sa x * star (sb y) + sb x * star (sa y))) := fun d ↦ by
    simp only [mixedArcPair, twoArcPlus, twoArcMinus, Matrix.add_apply, Matrix.smul_apply,
      pureStateDensity_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, star_mul',
      star_add, star_sub, sa, sb]
    push_cast; ring
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, entry_eq]
    have hoff1 : sa x * star (sb x) = 0 := by
      by_cases hxa : x = a
      · subst hxa; simp [sa, sb, hab]
      · simp [sa, hxa]
    have hoff2 : sb x * star (sa x) = 0 := by
      by_cases hxb : x = b
      · subst hxb; simp [sa, sb, hab.symm]
      · simp [sb, hxb]
    rw [hoff1, hoff2, add_zero, mul_zero, mul_zero]
  · simp only [hxy, ↓reduceIte, entry_eq]
    have hdiag1 : sa x * star (sa y) = 0 := by
      by_cases hxa : x = a
      · subst hxa; simp [sa, Ne.symm hxy]
      · simp [sa, hxa]
    have hdiag2 : sb x * star (sb y) = 0 := by
      by_cases hxb : x = b
      · subst hxb; simp [sb, Ne.symm hxy]
      · simp [sb, hxb]
    rw [hdiag1, hdiag2, add_zero, zero_add]
    push_cast; ring

private theorem noisyWalkEvol_mixedArcPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {r : ℕ}
    (a b : ℕ → ι) (c : ℝ)
    (hne : ∀ j : ℕ, 1 ≤ j → j ≤ r → a j ≠ b j)
    (ha : ∀ j : ℕ, j < r → U.mulVec (Pi.single (a j) 1) = Pi.single (a (j + 1)) 1)
    (hb : ∀ j : ℕ, j < r → U.mulVec (Pi.single (b j) 1) = Pi.single (b (j + 1)) 1) :
    noisyWalkEvol U (pureDephasingKraus p) r (mixedArcPair (a 0) (b 0) c) =
      mixedArcPair (a r) (b r) ((1 - p) ^ r * c) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [noisyWalkEvol_succ, ih (fun j hj1 hjr ↦ hne j hj1 (by omega))
        (fun j hj ↦ ha j (by omega)) (fun j hj ↦ hb j (by omega)),
      noisyWalkStep_def, krausChannel_pureDephasingKraus_eq hp0 hp1,
      conj_mixedArcPair U _ (ha r (by omega)) (hb r (by omega)),
      pureDephasingChannel_mixedArcPair p (hne (r + 1) (by omega) le_rfl)]
    congr 1; ring

private theorem pureTargetFidelity_mixedArcPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) (c : ℝ) :
    pureTargetFidelity (twoArcPlus a b) (mixedArcPair a b c) = (1 + c) / 2 := by
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hstar_single : ∀ x : ι, star (Pi.single x 1 : ι → ℂ) = (Pi.single x 1 : ι → ℂ) :=
    fun x ↦ by ext y; rw [Pi.star_apply, Pi.single_apply]; split_ifs <;> simp
  have hdot_plus : star (twoArcPlus a b) ⬝ᵥ twoArcPlus a b = 1 := by
    rw [twoArcPlus, star_smul, star_add, hstar_single, hstar_single, smul_dotProduct,
      dotProduct_smul, add_dotProduct, single_dotProduct, single_dotProduct, Pi.add_apply,
      Pi.add_apply]
    simp only [Pi.single_apply, hab, hab.symm, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
      smul_eq_mul]
    linear_combination (2 : ℂ) * hsq
  have hdot_minus : star (twoArcPlus a b) ⬝ᵥ twoArcMinus a b = 0 := by
    rw [twoArcPlus, twoArcMinus, star_smul, star_add, hstar_single, hstar_single, smul_dotProduct,
      dotProduct_smul, add_dotProduct, single_dotProduct, single_dotProduct, Pi.sub_apply,
      Pi.sub_apply]
    simp only [Pi.single_apply, hab, hab.symm, ↓reduceIte, smul_eq_mul]
    ring
  rw [mixedArcPair, pureTargetFidelity_real_smul_add, pureTargetFidelity_pureStateDensity,
    pureTargetFidelity_pureStateDensity, hdot_plus, hdot_minus, norm_one, norm_zero]
  ring

/-- 1-Lipschitz vertex stage invariant toward the exit port `2m + n` on `dumbbellEvenGraph m n`:
`n + 2` on `C_{2m} \ {m}`, `n + 1` at junction `m`, and cycle distance `|u - (2m + n)|` on
`C_{2n}`. -/
private def dumbbellExitStage (m n : ℕ) (u : Fin (2 * m + 2 * n)) : ℕ :=
  if u.val < 2 * m then
    if u.val = m then n + 1 else n + 2
  else
    Int.natAbs ((u.val : ℤ) - (2 * m + n : ℤ))

private theorem dumbbellExitStage_lipschitz {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {u v : Fin (2 * m + 2 * n)} (hadj : (dumbbellNegBridge m n).graph.Adj u v) :
    dumbbellExitStage m n v ≤ dumbbellExitStage m n u + 1 := by
  rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn] at hadj
  have hu := u.isLt
  have hv := v.isLt
  unfold dumbbellExitStage
  split_ifs <;> omega

/-- Support-stage predicate requiring `ρ d₁ d₂ = 0` whenever either dart originates at a vertex
with `dumbbellExitStage < k`. -/
private def SupportedAtStage {m n : ℕ} (k : ℕ)
    (ρ : Matrix (dumbbellNegBridge m n).graph.Dart (dumbbellNegBridge m n).graph.Dart ℂ) : Prop :=
  ∀ d₁ d₂ : (dumbbellNegBridge m n).graph.Dart,
    (dumbbellExitStage m n d₁.fst < k ∨ dumbbellExitStage m n d₂.fst < k) → ρ d₁ d₂ = 0

private theorem pureDephasingChannel_supportedAtStage {m n : ℕ} (p : ℝ) (k : ℕ)
    {ρ : Matrix (dumbbellNegBridge m n).graph.Dart (dumbbellNegBridge m n).graph.Dart ℂ}
    (hρ : SupportedAtStage k ρ) :
    SupportedAtStage k (pureDephasingChannel p ρ) := by
  intro d₁ d₂ hlt
  rw [pureDephasingChannel_apply]
  by_cases hd : d₁ = d₂
  · subst hd; simp [hρ d₁ d₁ hlt]
  · simp [hd, hρ d₁ d₂ hlt]

private theorem noisyWalkStep_supportedAtStage {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ)
    {ρ : Matrix (dumbbellNegBridge m n).graph.Dart (dumbbellNegBridge m n).graph.Dart ℂ}
    (hρ : SupportedAtStage (k + 1) ρ) :
    SupportedAtStage k
      (noisyWalkStep ((dumbbellNegBridge m n).szegedyWalk (1 / 2)) (pureDephasingKraus p) ρ) := by
  rw [noisyWalkStep_def, krausChannel_pureDephasingKraus_eq hp0 hp1]
  refine pureDephasingChannel_supportedAtStage p k fun d₁ d₂ hlt ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun e₂ _ ↦ Finset.sum_eq_zero fun e₁ _ ↦ ?_
  by_cases hU1 : (dumbbellNegBridge m n).szegedyWalk (1 / 2) d₁ e₁ = 0
  · rw [hU1]; ring
  · by_cases hU2 : (dumbbellNegBridge m n).szegedyWalk (1 / 2) d₂ e₂ = 0
    · rw [hU2, star_zero, mul_zero]
    · have hsnd1 : d₁.snd = e₁.fst := by
        by_contra hne
        exact hU1 (by rw [(dumbbellNegBridge m n).szegedyWalk_apply]; simp [hne])
      have hsnd2 : d₂.snd = e₂.fst := by
        by_contra hne
        exact hU2 (by rw [(dumbbellNegBridge m n).szegedyWalk_apply]; simp [hne])
      have hlip1 := dumbbellExitStage_lipschitz hm hn (hsnd1 ▸ d₁.adj)
      have hlip2 := dumbbellExitStage_lipschitz hm hn (hsnd2 ▸ d₂.adj)
      have hlt' : dumbbellExitStage m n e₁.fst < k + 1 ∨
          dumbbellExitStage m n e₂.fst < k + 1 := by
        rcases hlt with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      rw [hρ e₁ e₂ hlt']; ring

private theorem noisyWalkEvol_supportedAtStage {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k r : ℕ)
    {ρ : Matrix (dumbbellNegBridge m n).graph.Dart (dumbbellNegBridge m n).graph.Dart ℂ}
    (hρ : SupportedAtStage (k + r) ρ) :
    SupportedAtStage k
      (noisyWalkEvol ((dumbbellNegBridge m n).szegedyWalk (1 / 2))
        (pureDephasingKraus p) r ρ) := by
  induction r generalizing k with
  | zero => simpa using hρ
  | succ r ih =>
    rw [noisyWalkEvol_succ]
    refine noisyWalkStep_supportedAtStage hm hn hp0 hp1 k (ih (k + 1) ?_)
    rwa [show k + 1 + r = k + (r + 1) by omega]

private theorem antisymJunction_step_supportedAtStage {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let a_m := dumbbellDart (m := m) (n := n) .neg ⟨m, by omega⟩ ⟨m - 1, by omega⟩
      (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)
    let b_m := dumbbellDart (m := m) (n := n) .neg ⟨m, by omega⟩ ⟨m + 1, by omega⟩
      (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)
    SupportedAtStage (n + 2)
      (noisyWalkStep ((dumbbellNegBridge m n).szegedyWalk (1 / 2)) (pureDephasingKraus p)
        (pureStateDensity (twoArcMinus a_m b_m))) := by
  intro a_m b_m
  let U := (dumbbellNegBridge m n).szegedyWalk (1 / 2)
  let χ := U.mulVec (twoArcMinus a_m b_m)
  have hχ_stage : ∀ f : (dumbbellNegBridge m n).graph.Dart,
      χ f ≠ 0 → dumbbellExitStage m n f.fst = n + 2 := by
    intro f hf
    have hf_eq : χ f = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (U f a_m - U f b_m) := by
      simp [χ, twoArcMinus, Matrix.mulVec_smul, Matrix.mulVec_sub]
    have hdiff : U f a_m - U f b_m ≠ 0 := fun h0 ↦ hf (by rw [hf_eq, h0, mul_zero])
    have hsnd : f.snd = ⟨m, by omega⟩ := by
      by_contra hne
      have h1 : U f a_m = 0 := by
        dsimp [U]; rw [(dumbbellNegBridge m n).szegedyWalk_apply]; simp [a_m, hne]
      have h2 : U f b_m = 0 := by
        dsimp [U]; rw [(dumbbellNegBridge m n).szegedyWalk_apply]; simp [b_m, hne]
      exact hdiff (by rw [h1, h2, sub_self])
    have hadj_f : (dumbbellEvenGraph m n).Adj f.fst ⟨m, by omega⟩ :=
      (dumbbellSigned_adj_iff m n .neg _ _).mp (hsnd ▸ f.adj)
    rw [dumbbellEvenGraph_adj_iff_val hm hn] at hadj_f
    dsimp only at hadj_f
    have hfst_lt := f.fst.isLt
    by_cases hf2m : f.fst.val = 2 * m
    · rcases dumbbellNegBridge_arcProb_leftJunction hm hn with ⟨hpa, hpb, -⟩
      have hne_a : ¬ (a_m.symm = f) := fun h ↦ by
        have := congrArg (fun d : (dumbbellNegBridge m n).graph.Dart ↦ d.fst.val) h
        dsimp [a_m] at this; omega
      have hne_b : ¬ (b_m.symm = f) := fun h ↦ by
        have := congrArg (fun d : (dumbbellNegBridge m n).graph.Dart ↦ d.fst.val) h
        dsimp [b_m] at this; omega
      have hsnd_a : f.snd = a_m.fst := hsnd
      have hsnd_b : f.snd = b_m.fst := hsnd
      have hUa : U f a_m = (2 : ℂ) * (Real.sqrt (1 / 4) : ℂ) *
          (Real.sqrt ((dumbbellNegBridge m n).arcProb (1 / 2) f.symm) : ℂ) := by
        dsimp [U]; rw [(dumbbellNegBridge m n).szegedyWalk_apply]
        simp only [hsnd_a, hne_a, ↓reduceIte, sub_zero]
        rw [hpa]
      have hUb : U f b_m = (2 : ℂ) * (Real.sqrt (1 / 4) : ℂ) *
          (Real.sqrt ((dumbbellNegBridge m n).arcProb (1 / 2) f.symm) : ℂ) := by
        dsimp [U]; rw [(dumbbellNegBridge m n).szegedyWalk_apply]
        simp only [hsnd_b, hne_b, ↓reduceIte, sub_zero]
        rw [hpb]
      exact False.elim (hdiff (by rw [hUa, hUb, sub_self]))
    · have hlt2m : f.fst.val < 2 * m := by omega
      have hnem : f.fst.val ≠ m := by omega
      simp [dumbbellExitStage, hlt2m, hnem]
  rw [noisyWalkStep_def, krausChannel_pureDephasingKraus_eq hp0 hp1,
    mul_pureStateDensity_conjTranspose]
  refine pureDephasingChannel_supportedAtStage p (n + 2) fun d₁ d₂ hlt ↦ ?_
  rw [pureStateDensity_apply]
  change χ d₁ * star (χ d₂) = 0
  rcases hlt with h1 | h2
  · have hd1 : χ d₁ = 0 := by by_contra hne; have := hχ_stage d₁ hne; omega
    rw [hd1, zero_mul]
  · have hd2 : χ d₂ = 0 := by by_contra hne; have := hχ_stage d₂ hne; omega
    rw [hd2, star_zero, mul_zero]

private theorem pureTargetFidelity_exit_eq_zero_of_supportedAtStage {m n : ℕ} (hn : 2 ≤ n)
    {ρ : Matrix (dumbbellNegBridge m n).graph.Dart (dumbbellNegBridge m n).graph.Dart ℂ}
    (hρ : SupportedAtStage 1 ρ) :
    pureTargetFidelity ((dumbbellNegBridge m n).vertexState ⟨2 * m + n, by omega⟩) ρ = 0 := by
  let vExit : Fin (2 * m + 2 * n) := ⟨2 * m + n, by omega⟩
  have hmul : ρ.mulVec ((dumbbellNegBridge m n).vertexState vExit) = 0 := by
    ext d₁
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun d₂ _ ↦ ?_
    by_cases hd₂ : d₂.fst = vExit
    · have hst : dumbbellExitStage m n d₂.fst = 0 := by
        rw [hd₂]; simp [dumbbellExitStage, vExit]
      rw [hρ d₁ d₂ (Or.inr (by omega)), zero_mul]
    · simp [SignedSimpleGraph.vertexState_apply, hd₂]
  rw [pureTargetFidelity_def, hmul, dotProduct_zero, RCLike.zero_re]

private def dumbbellLeftCWDart {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (k : ℕ) :
    (dumbbellNegBridge m n).graph.Dart :=
  if hk : k ≤ m then
    dumbbellDart .neg ⟨k, by omega⟩
      ⟨if k = 0 then 2 * m - 1 else k - 1, by split_ifs <;> omega⟩
      (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; split_ifs <;> omega)
  else
    dumbbellDart .neg ⟨0, by omega⟩ ⟨1, by omega⟩
      (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)

private def dumbbellLeftCCWDart {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (k : ℕ) :
    (dumbbellNegBridge m n).graph.Dart :=
  if hk : k ≤ m then
    dumbbellDart .neg ⟨if k = 0 then 0 else 2 * m - k, by split_ifs <;> omega⟩
      ⟨if k = 0 then 1 else if k = 1 then 0 else 2 * m - (k - 1), by split_ifs <;> omega⟩
      (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; split_ifs <;> omega)
  else
    dumbbellDart .neg ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩
      (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)

private def dumbbellRightCWDart {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (j : ℕ) :
    (dumbbellNegBridge m n).graph.Dart :=
  if hj : j + 1 ≤ n then
    dumbbellDart .neg ⟨2 * m + (j + 1), by omega⟩ ⟨2 * m + j, by omega⟩
      (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)
  else
    dumbbellDart .neg ⟨0, by omega⟩ ⟨1, by omega⟩
      (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)

private def dumbbellRightCCWDart {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (j : ℕ) :
    (dumbbellNegBridge m n).graph.Dart :=
  if hj : j + 1 ≤ n then
    dumbbellDart .neg ⟨2 * m + (2 * n - (j + 1)), by omega⟩
      ⟨if j = 0 then 2 * m else 2 * m + (2 * n - j), by split_ifs <;> omega⟩
      (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; split_ifs <;> omega)
  else
    dumbbellDart .neg ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩
      (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)

/-- **Exact Interleaved Pure-Dephasing Fidelity on `Σ₂ = dumbbellNegBridge m n`**:
for all `2 ≤ m`, `2 ≤ n`, and `p ∈ [0, 1]`, at arrival time `τ = m + 1 + n`,
`(dumbbellNegBridge m n).dephasingStateFidelity (1 / 2) p 0 (2m + n) (m + 1 + n) =
  (1 / 4) * (1 + (1 - p) ^ m) * (1 + (1 - p) ^ n)`. -/
theorem dumbbellNegBridge_dephasingStateFidelity {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (dumbbellNegBridge m n).dephasingStateFidelity (1 / 2) p ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩
      (m + 1 + n) = (1 / 4) * (1 + (1 - p) ^ m) * (1 + (1 - p) ^ n) := by
  let S := dumbbellNegBridge m n
  let U := S.szegedyWalk (1 / 2)
  let a_m := dumbbellDart (m := m) (n := n) .neg ⟨m, by omega⟩ ⟨m - 1, by omega⟩
    (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)
  let b_m := dumbbellDart (m := m) (n := n) .neg ⟨m, by omega⟩ ⟨m + 1, by omega⟩
    (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)
  let eBridge := dumbbellDart (m := m) (n := n) .neg ⟨2 * m, by omega⟩ ⟨m, by omega⟩
    (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)
  have hdeg0 : S.graph.degree ⟨0, by omega⟩ = 2 := by
    rw [dumbbellSigned_degree]
    exact dumbbellEvenGraph_degree_of_ne_junctions hm hn (by dsimp; omega) (by dsimp; omega)
  have hvs0 : S.vertexState ⟨0, by omega⟩ =
      twoArcPlus (dumbbellLeftCWDart hm hn 0) (dumbbellLeftCCWDart hm hn 0) := by
    have h := S.vertexState_eq_twoMode_of_degree_eq_two hdeg0
      (e₁ := dumbbellLeftCWDart hm hn 0) (e₂ := dumbbellLeftCCWDart hm hn 0)
      (by simp [dumbbellLeftCWDart]) (by simp [dumbbellLeftCCWDart])
      (fun heq ↦ by
        have hsnd := congrArg (fun d : S.graph.Dart ↦ d.snd.val) heq
        simp [dumbbellLeftCWDart, dumbbellLeftCCWDart] at hsnd; omega)
    rw [h, twoArcPlus]; ext d; simp [one_div, Complex.real_smul]; ring
  have hleft_evol : noisyWalkEvol U (pureDephasingKraus p) m
      (pureStateDensity (S.vertexState ⟨0, by omega⟩)) =
      mixedArcPair a_m b_m ((1 - p) ^ m) := by
    rw [hvs0, pureStateDensity_twoArcPlus_eq_mixedArcPair]
    have hev := noisyWalkEvol_mixedArcPair U hp0 hp1 (r := m)
      (dumbbellLeftCWDart hm hn) (dumbbellLeftCCWDart hm hn) 1
      (fun j hj1 hjm ↦ by
        intro heq
        have hfst := congrArg (fun d : S.graph.Dart ↦ d.fst.val) heq
        have hsnd := congrArg (fun d : S.graph.Dart ↦ d.snd.val) heq
        simp only [dumbbellLeftCWDart, dumbbellLeftCCWDart, hjm, ↓reduceDIte] at hfst hsnd
        split_ifs at hfst hsnd <;> omega)
      (fun j hjm ↦ by
        have hjle : j ≤ m := by omega
        have hj1le : j + 1 ≤ m := by omega
        simp only [dumbbellLeftCWDart, hjle, hj1le, ↓reduceDIte]
        have hdeg : S.graph.degree ⟨j, by omega⟩ = 2 := by
          rw [dumbbellSigned_degree]
          exact dumbbellEvenGraph_degree_of_ne_junctions hm hn (by dsimp; omega) (by dsimp; omega)
        have hadj_next : S.graph.Adj ⟨j, by omega⟩ ⟨j + 1, by omega⟩ := by
          rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega
        rw [S.szegedyWalk_half_mulVec_single_of_degree_eq_two hdeg hadj_next _
          (by simp only [ne_eq, Fin.ext_iff]; split_ifs <;> omega)]
        refine congrArg (fun d ↦ Pi.single d (1 : ℂ)) ?_
        apply Dart.ext; apply Prod.ext <;> ext <;> simp)
      (fun j hjm ↦ by
        have hjle : j ≤ m := by omega
        have hj1le : j + 1 ≤ m := by omega
        simp only [dumbbellLeftCCWDart, hjle, hj1le, ↓reduceDIte]
        let vCur : Fin (2 * m + 2 * n) :=
          ⟨if j = 0 then 0 else 2 * m - j, by split_ifs <;> omega⟩
        let uNext : Fin (2 * m + 2 * n) := ⟨2 * m - (j + 1), by omega⟩
        have hdeg : S.graph.degree vCur = 2 := by
          rw [dumbbellSigned_degree]
          exact dumbbellEvenGraph_degree_of_ne_junctions hm hn
            (by dsimp [vCur]; split_ifs <;> omega) (by dsimp [vCur]; split_ifs <;> omega)
        have hadj_next : S.graph.Adj vCur uNext := by
          rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]
          dsimp [vCur, uNext]; split_ifs <;> omega
        rw [S.szegedyWalk_half_mulVec_single_of_degree_eq_two hdeg hadj_next _
          (by simp only [ne_eq, Fin.ext_iff, uNext]; split_ifs <;> omega)]
        refine congrArg (fun d ↦ Pi.single d (1 : ℂ)) ?_
        apply Dart.ext; apply Prod.ext
        · ext; simp [uNext]
        · ext; dsimp [vCur]; split_ifs <;> omega)
    rw [hev, mul_one]
    have ha_eq : dumbbellLeftCWDart hm hn m = a_m := by
      apply Dart.ext; apply Prod.ext <;> ext <;>
        simp [dumbbellLeftCWDart, a_m, show m ≠ 0 by omega]
    have hb_eq : dumbbellLeftCCWDart hm hn m = b_m := by
      apply Dart.ext; apply Prod.ext
      · ext; simp [dumbbellLeftCCWDart, b_m, show m ≠ 0 by omega]; omega
      · ext; simp [dumbbellLeftCCWDart, b_m, show m ≠ 0 by omega, show m ≠ 1 by omega]; omega
    rw [ha_eq, hb_eq]
  have hplus_bridge : noisyWalkStep U (pureDephasingKraus p)
      (pureStateDensity (twoArcPlus a_m b_m)) = pureStateDensity (Pi.single eBridge 1) := by
    have hU_plus : U.mulVec (twoArcPlus a_m b_m) = Pi.single eBridge 1 := by
      have hlc := dumbbellSigned_szegedyWalk_pow_leftCycle hm hn .neg
      change (U ^ m).mulVec (S.vertexState ⟨0, by omega⟩) = twoArcPlus a_m b_m at hlc
      rw [← hlc, Matrix.mulVec_mulVec, ← pow_succ']
      exact dumbbellNegBridge_szegedyWalk_pow_bridge hm hn
    rw [noisyWalkStep_def, krausChannel_pureDephasingKraus_eq hp0 hp1,
      mul_pureStateDensity_conjTranspose, hU_plus, pureDephasingChannel_pureStateDensity_single]
  have hplus_split : noisyWalkStep U (pureDephasingKraus p)
      (pureStateDensity (Pi.single eBridge 1)) =
      mixedArcPair (dumbbellRightCWDart hm hn 0) (dumbbellRightCCWDart hm hn 0) (1 - p) := by
    have hU_br : U.mulVec (Pi.single eBridge 1) =
        twoArcPlus (dumbbellRightCWDart hm hn 0) (dumbbellRightCCWDart hm hn 0) := by
      have hsp := dumbbellNegBridge_szegedyWalk_bridge_split hm hn
      have hc1 : dumbbellRightCWDart hm hn 0 =
          dumbbellDart (m := m) (n := n) .neg ⟨2 * m + 1, by omega⟩ ⟨2 * m, by omega⟩
            (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega) := by
        apply Dart.ext; apply Prod.ext <;> ext <;> simp [dumbbellRightCWDart, show 1 ≤ n by omega]
      have hd1 : dumbbellRightCCWDart hm hn 0 =
          dumbbellDart (m := m) (n := n) .neg ⟨2 * m + 2 * n - 1, by omega⟩ ⟨2 * m, by omega⟩
            (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega) := by
        apply Dart.ext; apply Prod.ext
        · ext; simp [dumbbellRightCCWDart, show 1 ≤ n by omega]; omega
        · ext; simp [dumbbellRightCCWDart, show 1 ≤ n by omega]
      rw [hc1, hd1]; exact hsp
    have hne0 : dumbbellRightCWDart hm hn 0 ≠ dumbbellRightCCWDart hm hn 0 := fun heq ↦ by
      have hfst := congrArg (fun d : S.graph.Dart ↦ d.fst.val) heq
      simp [dumbbellRightCWDart, dumbbellRightCCWDart, show 1 ≤ n by omega] at hfst; omega
    rw [noisyWalkStep_def, krausChannel_pureDephasingKraus_eq hp0 hp1,
      mul_pureStateDensity_conjTranspose, hU_br, pureStateDensity_twoArcPlus_eq_mixedArcPair,
      pureDephasingChannel_mixedArcPair p hne0, mul_one]
  have hplus_right : noisyWalkEvol U (pureDephasingKraus p) (n - 1)
      (mixedArcPair (dumbbellRightCWDart hm hn 0) (dumbbellRightCCWDart hm hn 0) (1 - p)) =
      mixedArcPair (dumbbellRightCWDart hm hn (n - 1))
        (dumbbellRightCCWDart hm hn (n - 1)) ((1 - p) ^ n) := by
    have hev := noisyWalkEvol_mixedArcPair U hp0 hp1 (r := n - 1)
      (dumbbellRightCWDart hm hn) (dumbbellRightCCWDart hm hn) (1 - p)
      (fun j hj1 hjn ↦ by
        intro heq
        have hj_le : j + 1 ≤ n := by omega
        have hfst := congrArg (fun d : S.graph.Dart ↦ d.fst.val) heq
        have hsnd := congrArg (fun d : S.graph.Dart ↦ d.snd.val) heq
        simp only [dumbbellRightCWDart, dumbbellRightCCWDart, hj_le, ↓reduceDIte] at hfst hsnd
        split_ifs at hsnd <;> omega)
      (fun j hjn ↦ by
        have hj1 : j + 1 ≤ n := by omega
        have hj2 : j + 1 + 1 ≤ n := by omega
        simp only [dumbbellRightCWDart, hj1, hj2, ↓reduceDIte]
        have hdeg : S.graph.degree ⟨2 * m + (j + 1), by omega⟩ = 2 := by
          rw [dumbbellSigned_degree]
          exact dumbbellEvenGraph_degree_of_ne_junctions hm hn (by dsimp; omega) (by dsimp; omega)
        have hadj_next : S.graph.Adj ⟨2 * m + (j + 1), by omega⟩
            ⟨2 * m + (j + 1 + 1), by omega⟩ := by
          rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega
        exact S.szegedyWalk_half_mulVec_single_of_degree_eq_two hdeg hadj_next _
          (by simp only [ne_eq, Fin.ext_iff]; omega))
      (fun j hjn ↦ by
        have hj1 : j + 1 ≤ n := by omega
        have hj2 : j + 1 + 1 ≤ n := by omega
        simp only [dumbbellRightCCWDart, hj1, hj2, ↓reduceDIte]
        let vCur : Fin (2 * m + 2 * n) := ⟨2 * m + (2 * n - (j + 1)), by omega⟩
        let uNext : Fin (2 * m + 2 * n) := ⟨2 * m + (2 * n - (j + 1 + 1)), by omega⟩
        have hdeg : S.graph.degree vCur = 2 := by
          rw [dumbbellSigned_degree]
          exact dumbbellEvenGraph_degree_of_ne_junctions hm hn
            (by dsimp [vCur]; omega) (by dsimp [vCur]; omega)
        have hadj_next : S.graph.Adj vCur uNext := by
          rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]
          dsimp [vCur, uNext]; omega
        rw [S.szegedyWalk_half_mulVec_single_of_degree_eq_two hdeg hadj_next _
          (by simp only [ne_eq, Fin.ext_iff, uNext]; split_ifs <;> omega)]
        congr 1)
    rw [hev, ← pow_succ, show n - 1 + 1 = n by omega]
  have hplus_full : noisyWalkEvol U (pureDephasingKraus p) (1 + n)
      (pureStateDensity (twoArcPlus a_m b_m)) =
      mixedArcPair (dumbbellRightCWDart hm hn (n - 1))
        (dumbbellRightCCWDart hm hn (n - 1)) ((1 - p) ^ n) := by
    rw [show 1 + n = 1 + 1 + (n - 1) by omega, noisyWalkEvol_add,
      show 1 + 1 = 2 by rfl, noisyWalkEvol_succ, noisyWalkEvol_succ, noisyWalkEvol_zero,
      hplus_bridge, hplus_split, hplus_right]
  have hne_end : dumbbellRightCWDart hm hn (n - 1) ≠ dumbbellRightCCWDart hm hn (n - 1) := by
    intro heq
    have hsnd := congrArg (fun d : S.graph.Dart ↦ d.snd.val) heq
    simp [dumbbellRightCWDart, dumbbellRightCCWDart, show n - 1 + 1 ≤ n by omega,
      show n - 1 ≠ 0 by omega] at hsnd
    omega
  have hvs_exit : S.vertexState ⟨2 * m + n, by omega⟩ =
      twoArcPlus (dumbbellRightCWDart hm hn (n - 1)) (dumbbellRightCCWDart hm hn (n - 1)) := by
    have hdeg_exit : S.graph.degree ⟨2 * m + n, by omega⟩ = 2 := by
      rw [dumbbellSigned_degree]
      exact dumbbellEvenGraph_degree_of_ne_junctions hm hn (by dsimp; omega) (by dsimp; omega)
    have h := S.vertexState_eq_twoMode_of_degree_eq_two hdeg_exit
      (e₁ := dumbbellRightCWDart hm hn (n - 1)) (e₂ := dumbbellRightCCWDart hm hn (n - 1))
      (by ext; simp [dumbbellRightCWDart, show n - 1 + 1 ≤ n by omega]; omega)
      (by ext; simp [dumbbellRightCCWDart, show n - 1 + 1 ≤ n by omega]; omega) hne_end
    rw [h, twoArcPlus]; ext d; simp [one_div, Complex.real_smul]; ring
  have hminus_zero : pureTargetFidelity (S.vertexState ⟨2 * m + n, by omega⟩)
      (noisyWalkEvol U (pureDephasingKraus p) (1 + n)
        (pureStateDensity (twoArcMinus a_m b_m))) = 0 := by
    rw [noisyWalkEvol_add U (pureDephasingKraus p) 1 n, noisyWalkEvol_succ, noisyWalkEvol_zero]
    have hst2 := noisyWalkEvol_supportedAtStage hm hn hp0 hp1 2 n
      (Nat.add_comm n 2 ▸ antisymJunction_step_supportedAtStage hm hn hp0 hp1)
    exact pureTargetFidelity_exit_eq_zero_of_supportedAtStage hn
      (fun d₁ d₂ hlt ↦ hst2 d₁ d₂ (hlt.imp (by omega) (by omega)))
  rw [SignedSimpleGraph.dephasingStateFidelity_def, SignedSimpleGraph.dephasingEvolvedDensity_def,
    show m + 1 + n = m + (1 + n) by omega, noisyWalkEvol_add, hleft_evol, mixedArcPair,
    noisyWalkEvol_smul_add, pureTargetFidelity_real_smul_add, hminus_zero, mul_zero, add_zero,
    hplus_full, hvs_exit, pureTargetFidelity_mixedArcPair hne_end]
  ring

/-! #### Small-Noise Bridge Immunity vs. Moderate/Strong-Noise Counterexamples -/

private theorem one_sub_mul_le_one_sub_pow {p : ℝ} (hp1 : p ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * p ≤ (1 - p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (1 - (k : ℝ) * p) * (1 - p) ≤ (1 - p) ^ (k + 1) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
    push_cast
    nlinarith [sq_nonneg p]

/-- **Small-Noise Bridge Immunity on `Σ₂ = dumbbellNegBridge m n`**: for all `2 ≤ m`, `2 ≤ n`, and
`0 < p < 2 / (2m + (m + 2)n)`, the exact interleaved pure-dephasing fidelity strictly exceeds the
`(m + 1 + n)`-step two-path formula `1/2 + (1/2)(1 - p)^{m + 1 + n}` because the single-arc bridge
hop `(2m, m)` is invariant under computational-basis pure dephasing. -/
theorem dumbbellNegBridge_dephasingStateFidelity_gt_twoPath_of_small {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (hpsmall : p < 2 / (2 * (m : ℝ) + ((m : ℝ) + 2) * (n : ℝ))) :
    1 / 2 + (1 / 2) * (1 - p) ^ (m + 1 + n) <
      (dumbbellNegBridge m n).dephasingStateFidelity (1 / 2) p ⟨0, by omega⟩
        ⟨2 * m + n, by omega⟩ (m + 1 + n) := by
  have hm_cast : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hden_pos : 0 < 2 * (m : ℝ) + ((m : ℝ) + 2) * (n : ℝ) := by nlinarith
  have hp1 : p ≤ 1 := by
    have hlt := (lt_div_iff₀ hden_pos).mp hpsmall
    nlinarith
  rw [dumbbellNegBridge_dephasingStateFidelity hm hn hp0.le hp1]
  set q : ℝ := 1 - p
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hqm_lb : 1 - (m : ℝ) * p ≤ q ^ m := one_sub_mul_le_one_sub_pow hp1 m
  have hqn_lb : 1 - (n : ℝ) * p ≤ q ^ n := one_sub_mul_le_one_sub_pow hp1 n
  have hqm_le1 : q ^ m ≤ 1 := pow_le_one₀ hq0 hq1
  have hqn_le1 : q ^ n ≤ 1 := pow_le_one₀ hq0 hq1
  have hid :
      4 * ((1 / 4) * (1 + q ^ m) * (1 + q ^ n) - (1 / 2 + (1 / 2) * q ^ (m + 1 + n))) =
        2 * q ^ m * p - (1 + q ^ m - 2 * q ^ (m + 1)) * (1 - q ^ n) := by
    have hqp : p = 1 - q := by ring
    rw [hqp, pow_add, pow_add, pow_one]; ring
  have hfac_ub : 1 + q ^ m - 2 * q ^ (m + 1) ≤ ((m : ℝ) + 2) * p := by
    have h1 : 1 + q ^ m - 2 * q ^ (m + 1) = (1 - q ^ m) + 2 * q ^ m * p := by
      have hqp : p = 1 - q := by ring
      rw [hqp, pow_succ]; ring
    nlinarith
  have hprod_ub : (1 + q ^ m - 2 * q ^ (m + 1)) * (1 - q ^ n) ≤ ((m : ℝ) + 2) * (n : ℝ) * p ^ 2 :=
    (mul_le_mul_of_nonneg_right hfac_ub (by linarith)).trans
      (by have := mul_le_mul_of_nonneg_left (show 1 - q ^ n ≤ (n : ℝ) * p by linarith)
            (by positivity : 0 ≤ ((m : ℝ) + 2) * p); nlinarith)
  have h2qm_lb : 2 * p - 2 * (m : ℝ) * p ^ 2 ≤ 2 * q ^ m * p := by nlinarith
  have hlin_pos : 0 < 2 - (2 * (m : ℝ) + ((m : ℝ) + 2) * (n : ℝ)) * p := by
    have := (lt_div_iff₀ hden_pos).mp hpsmall; linarith
  have hpos_prod : 0 < p * (2 - (2 * (m : ℝ) + ((m : ℝ) + 2) * (n : ℝ)) * p) :=
    mul_pos hp0 hlin_pos
  nlinarith

/-- First-order small-noise bridge-immunity slope: as `p → 0⁺`,
`(F_dumbbell(p) - (1/2 + (1/2)(1 - p)^{m + 1 + n})) / p → 1 / 2`. -/
theorem tendsto_dumbbellNegBridge_dephasingStateFidelity_sub_twoPath {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) :
    Filter.Tendsto
      (fun p : ℝ ↦
        ((dumbbellNegBridge m n).dephasingStateFidelity (1 / 2) p ⟨0, by omega⟩
          ⟨2 * m + n, by omega⟩ (m + 1 + n) -
          (1 / 2 + (1 / 2) * (1 - p) ^ (m + 1 + n))) / p)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
  let fLow : ℝ → ℝ := fun p ↦ (1 / 2) * (1 - p) ^ m - (((m : ℝ) + 2) * (n : ℝ) / 4) * p
  let fUp : ℝ → ℝ := fun p ↦ (1 / 2) * (1 - p) ^ m
  have hcLow : ContinuousAt fLow 0 := by fun_prop
  have hcUp : ContinuousAt fUp 0 := by fun_prop
  have hLow0 : fLow 0 = 1 / 2 := by simp [fLow]
  have hUp0 : fUp 0 = 1 / 2 := by simp [fUp]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hLow0 ▸ hcLow.tendsto.mono_left nhdsWithin_le_nhds)
    (hUp0 ▸ hcUp.tendsto.mono_left nhdsWithin_le_nhds) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with p ⟨hp0, hp1⟩
    rw [dumbbellNegBridge_dephasingStateFidelity hm hn hp0.le hp1.le]
    set q : ℝ := 1 - p
    have hqm_lb : 1 - (m : ℝ) * p ≤ q ^ m := one_sub_mul_le_one_sub_pow hp1.le m
    have hqn_lb : 1 - (n : ℝ) * p ≤ q ^ n := one_sub_mul_le_one_sub_pow hp1.le n
    have hqm_le1 : q ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hqn_le1 : q ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hid :
        (1 / 4) * (1 + q ^ m) * (1 + q ^ n) - (1 / 2 + (1 / 2) * q ^ (m + 1 + n)) =
          (1 / 2) * q ^ m * p - (1 / 4) * ((1 + q ^ m - 2 * q ^ (m + 1)) * (1 - q ^ n)) := by
      have hqp : p = 1 - q := by ring
      rw [hqp, pow_add, pow_add, pow_one]; ring
    have hfac_ub : 1 + q ^ m - 2 * q ^ (m + 1) ≤ ((m : ℝ) + 2) * p := by
      have h1 : 1 + q ^ m - 2 * q ^ (m + 1) = (1 - q ^ m) + 2 * q ^ m * p := by
        have hqp : p = 1 - q := by ring
        rw [hqp, pow_succ]; ring
      nlinarith
    have hprod_ub :
        (1 + q ^ m - 2 * q ^ (m + 1)) * (1 - q ^ n) ≤ ((m : ℝ) + 2) * (n : ℝ) * p ^ 2 :=
      (mul_le_mul_of_nonneg_right hfac_ub (by linarith)).trans
        (by have := mul_le_mul_of_nonneg_left (show 1 - q ^ n ≤ (n : ℝ) * p by linarith)
              (by positivity : 0 ≤ ((m : ℝ) + 2) * p); nlinarith)
    rw [le_div_iff₀ hp0, hid]
    dsimp [fLow]; nlinarith
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with p ⟨hp0, hp1⟩
    rw [dumbbellNegBridge_dephasingStateFidelity hm hn hp0.le hp1.le]
    set q : ℝ := 1 - p
    have hqm_nn : 0 ≤ q ^ m := pow_nonneg (by linarith) m
    have hqm_le1 : q ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hqn_le1 : q ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hfac_nn : 0 ≤ 1 + q ^ m - 2 * q ^ (m + 1) := by
      rw [pow_succ]; nlinarith
    have hid :
        (1 / 4) * (1 + q ^ m) * (1 + q ^ n) - (1 / 2 + (1 / 2) * q ^ (m + 1 + n)) =
          (1 / 2) * q ^ m * p - (1 / 4) * ((1 + q ^ m - 2 * q ^ (m + 1)) * (1 - q ^ n)) := by
      have hqp : p = 1 - q := by ring
      rw [hqp, pow_add, pow_add, pow_one]; ring
    rw [div_le_iff₀ hp0, hid]
    dsimp [fUp]
    nlinarith [mul_nonneg hfac_nn (show 0 ≤ 1 - q ^ n by linarith)]

/-- At optical phase fluctuation rate `p = 1 / 50 = 0.02` on `dumbbellD406` (`D_{4, 0, 6}`,
`τ = 6`), bridge dephasing immunity gives strictly higher fidelity than
`1/2 + (1/2)(1 - 1/50)^6`. -/
theorem dumbbellD406_dephasingStateFidelity_one_fiftieth_gt_twoPath :
    1 / 2 + (1 / 2) * (1 - (1 / 50 : ℝ)) ^ 6 <
      dumbbellD406.dephasingStateFidelity (1 / 2) (1 / 50) 0 7 6 := by
  have h := dumbbellNegBridge_dephasingStateFidelity (m := 2) (n := 3) (p := 1 / 50)
    (by omega) (by omega) (by norm_num) (by norm_num)
  norm_num at h
  change 1 / 2 + (1 / 2) * (1 - (1 / 50 : ℝ)) ^ 6 <
    (dumbbellNegBridge 2 3).dephasingStateFidelity (1 / 2) (1 / 50) 0 7 6
  rw [h]
  norm_num

/-- For moderate-to-strong dephasing `p ∈ [1/2, 1]`, two-junction incoherent reflection lowers the
asymptotic floor to `1/4`, so the exact dumbbell fidelity is strictly below
`1/2 + (1/2)(1 - p)^{m + 1 + n}`. -/
theorem dumbbellNegBridge_dephasingStateFidelity_lt_twoPath_of_ge_half {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) {p : ℝ} (hp_half : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    (dumbbellNegBridge m n).dephasingStateFidelity (1 / 2) p ⟨0, by omega⟩
      ⟨2 * m + n, by omega⟩ (m + 1 + n) <
      1 / 2 + (1 / 2) * (1 - p) ^ (m + 1 + n) := by
  rw [dumbbellNegBridge_dephasingStateFidelity hm hn (by linarith) hp1]
  have hqm : (1 - p) ^ m ≤ (1 / 2 : ℝ) ^ 2 :=
    (pow_le_pow_of_le_one (by linarith) (by linarith) hm).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have hqn : (1 - p) ^ n ≤ (1 / 2 : ℝ) ^ 2 :=
    (pow_le_pow_of_le_one (by linarith) (by linarith) hn).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have hq_nn : 0 ≤ (1 - p) ^ (m + 1 + n) := pow_nonneg (by linarith) _
  have hqm_nn : 0 ≤ (1 - p) ^ m := pow_nonneg (by linarith) _
  have hqn_nn : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) _
  nlinarith

/-- At complete per-step dephasing `p = 1`, `Σ₂ = dumbbellNegBridge m n` delivers incoherent
target fidelity `1 / 4` (strictly below the single-cycle incoherent floor `1 / 2`). -/
theorem dumbbellNegBridge_dephasingStateFidelity_one {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellNegBridge m n).dephasingStateFidelity (1 / 2) 1 ⟨0, by omega⟩
      ⟨2 * m + n, by omega⟩ (m + 1 + n) = 1 / 4 := by
  rw [dumbbellNegBridge_dephasingStateFidelity hm hn (by norm_num) (by norm_num), sub_self,
    zero_pow (by omega), zero_pow (by omega)]
  norm_num

/-- Concrete evaluation on `dumbbellNegBridge 2 2` (`D_{4, 0, 4}`, exit vertex `2m + n = 6`,
`τ = 5`) at `p = 1 / 2`: the exact interleaved pure-dephasing target fidelity is `25 / 64`. -/
theorem dumbbellNegBridge_two_two_dephasingStateFidelity_half :
    (dumbbellNegBridge 2 2).dephasingStateFidelity (1 / 2) (1 / 2) 0 6 5 = 25 / 64 := by
  have h := dumbbellNegBridge_dephasingStateFidelity (m := 2) (n := 2) (p := 1 / 2)
    (by omega) (by omega) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Concrete counterexample refuting the literal `1/2 + (1/2)(1 - p)^τ` formula on
`dumbbellNegBridge 2 2` at `p = 1 / 2` (`25 / 64 ≠ 33 / 64`). -/
theorem dumbbellNegBridge_dephasingStateFidelity_ne_twoPath :
    (dumbbellNegBridge 2 2).dephasingStateFidelity (1 / 2) (1 / 2) 0 6 5 ≠
      1 / 2 + (1 / 2) * (1 - (1 / 2 : ℝ)) ^ 5 := by
  rw [dumbbellNegBridge_two_two_dephasingStateFidelity_half]
  norm_num

/-- Concrete evaluation on `dumbbellD406` (`D_{4, 0, 6}`, `m = 2`, `n = 3`, `τ = 6`) at
`p = 1 / 2`: the exact interleaved pure-dephasing target fidelity is `45 / 128`. -/
theorem dumbbellD406_dephasingStateFidelity_half :
    dumbbellD406.dephasingStateFidelity (1 / 2) (1 / 2) 0 7 6 = 45 / 128 := by
  have h := dumbbellNegBridge_dephasingStateFidelity (m := 2) (n := 3) (p := 1 / 2)
    (by omega) (by omega) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Concrete counterexample refuting the literal `1/2 + (1/2)(1 - p)^τ` formula on `dumbbellD406`
at `p = 1 / 2` (`45 / 128 ≠ 65 / 128`). -/
theorem dumbbellD406_dephasingStateFidelity_ne_twoPath :
    dumbbellD406.dephasingStateFidelity (1 / 2) (1 / 2) 0 7 6 ≠
      1 / 2 + (1 / 2) * (1 - (1 / 2 : ℝ)) ^ 6 := by
  rw [dumbbellD406_dephasingStateFidelity_half]
  norm_num

/-- Extremal monotonicity of the repaired dumbbell dephasing fidelity at fixed `m + n`:
for `2 ≤ m`, `2 ≤ n`, and `q ∈ [0, 1]`, `(1 + q^m)(1 + q^n) ≤ (1 + q^2)(1 + q^{m + n - 2})`. -/
private theorem dumbbellNegBridge_dephasing_le_endpoint {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (1 / 4 : ℝ) * (1 + q ^ m) * (1 + q ^ n) ≤
      (1 / 4 : ℝ) * (1 + q ^ 2) * (1 + q ^ (m + n - 2)) := by
  have hm2 : q ^ m ≤ q ^ 2 := pow_le_pow_of_le_one hq0 hq1 hm
  have h0 : 0 ≤ (q ^ 2 - q ^ m) * (1 - q ^ (n - 2)) :=
    mul_nonneg (sub_nonneg.mpr hm2) (sub_nonneg.mpr (pow_le_one₀ hq0 hq1))
  have hpow_mn : q ^ (m + n - 2) = q ^ m * q ^ (n - 2) := by
    rw [← pow_add, show m + (n - 2) = m + n - 2 by omega]
  have hpow_n : q ^ n = q ^ 2 * q ^ (n - 2) := by
    rw [← pow_add, show 2 + (n - 2) = n by omega]
  rw [hpow_mn, hpow_n]
  linarith

/-- At `p = 1 / 50 = 0.02`, **every** negative-bridge dumbbell `Σ₂ = dumbbellNegBridge m n` with
`2 ≤ m`, `2 ≤ n`, and total hop count `τ = m + 1 + n ≥ 54` (including `τ = 54` and `τ = 55`)
fails the classical `2 / 3` fidelity threshold, refuting `τ_max ≈ 55` from Section 6.2
(`Glued_Tree.tex:1172`) under Equation (9) dynamics. -/
theorem dumbbellNegBridge_dephasing_one_fiftieth_lt
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hτ : 54 ≤ m + 1 + n) :
    (dumbbellNegBridge m n).dephasingStateFidelity (1 / 2) (1 / 50) ⟨0, by omega⟩
      ⟨2 * m + n, by omega⟩ (m + 1 + n) < 2 / 3 := by
  rw [dumbbellNegBridge_dephasingStateFidelity hm hn (by norm_num) (by norm_num)]
  have hend := dumbbellNegBridge_dephasing_le_endpoint hm hn (q := 1 - 1 / 50)
    (by norm_num) (by norm_num)
  have hpow51 : (1 - (1 / 50 : ℝ)) ^ (m + n - 2) ≤ (1 - (1 / 50 : ℝ)) ^ 51 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hbound : (1 / 4 : ℝ) * (1 + (1 - (1 / 50 : ℝ)) ^ 2) * (1 + (1 - (1 / 50 : ℝ)) ^ 51) <
      2 / 3 := by norm_num
  have hnn : 0 ≤ (1 / 4 : ℝ) * (1 + (1 - (1 / 50 : ℝ)) ^ 2) := by positivity
  nlinarith

/-- Concrete `p = 1 / 50` hop-horizon boundary on `Σ₂`: `dumbbellNegBridge 2 50` (`τ = 53`) still
exceeds `2 / 3`, whereas `dumbbellNegBridge 2 51` (`τ = 54`) and `dumbbellNegBridge 2 52`
(`τ = 55`) fall strictly below `2 / 3`. -/
theorem dumbbellNegBridge_dephasing_horizon_examples :
    2 / 3 < (dumbbellNegBridge 2 50).dephasingStateFidelity (1 / 2) (1 / 50) 0 54 53 ∧
      (dumbbellNegBridge 2 51).dephasingStateFidelity (1 / 2) (1 / 50) 0 55 54 < 2 / 3 ∧
      (dumbbellNegBridge 2 52).dephasingStateFidelity (1 / 2) (1 / 50) 0 56 55 < 2 / 3 := by
  have h50 := dumbbellNegBridge_dephasingStateFidelity (m := 2) (n := 50) (p := 1 / 50)
    (by omega) (by omega) (by norm_num) (by norm_num)
  have h51 := dumbbellNegBridge_dephasing_one_fiftieth_lt
    (m := 2) (n := 51) (by omega) (by omega) (by omega)
  have h52 := dumbbellNegBridge_dephasing_one_fiftieth_lt
    (m := 2) (n := 52) (by omega) (by omega) (by omega)
  norm_num at h50 h51 h52 ⊢
  exact ⟨by rw [h50]; norm_num, h51, h52⟩

/-- Balanced (`m = n`) `p = 1 / 50` quantum-advantage threshold on `Σ₂`:
`(dumbbellNegBridge m m).dephasingStateFidelity (1 / 2) (1 / 50) 0 (3 * m) (2 * m + 1) > 2 / 3`
holds if and only if `m ≤ 22` (`τ = 2 * m + 1 ≤ 45` hops). -/
theorem dumbbellNegBridge_balanced_dephasing_iff
    {m : ℕ} (hm : 2 ≤ m) :
    (dumbbellNegBridge m m).dephasingStateFidelity (1 / 2) (1 / 50) ⟨0, by omega⟩
      ⟨2 * m + m, by omega⟩ (m + 1 + m) > 2 / 3 ↔ m ≤ 22 := by
  rw [dumbbellNegBridge_dephasingStateFidelity hm hm (by norm_num) (by norm_num)]
  have h22 : (2 / 3 : ℝ) < (1 / 4) * (1 + (1 - (1 / 50 : ℝ)) ^ 22) *
      (1 + (1 - (1 / 50 : ℝ)) ^ 22) := by norm_num
  have h23 : (1 / 4 : ℝ) * (1 + (1 - (1 / 50 : ℝ)) ^ 23) *
      (1 + (1 - (1 / 50 : ℝ)) ^ 23) < 2 / 3 := by norm_num
  constructor
  · intro hgt
    by_contra hm23
    have hpow : (1 - (1 / 50 : ℝ)) ^ m ≤ (1 - (1 / 50 : ℝ)) ^ 23 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hnn : 0 ≤ (1 - (1 / 50 : ℝ)) ^ m := pow_nonneg (by norm_num) m
    nlinarith
  · intro hm22
    have hpow : (1 - (1 / 50 : ℝ)) ^ 22 ≤ (1 - (1 / 50 : ℝ)) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm22
    nlinarith

end DumbbellDephasing

end Papers.arxiv_2609_39890
