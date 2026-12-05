module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, Mahmood K. Shihab,
   "Some Stability Results on Graphs", arXiv:2602.03880 (v1), https://arxiv.org/abs/2602.03880v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2602_03880.Defs

/-!
# Convexity and Hyers--Ulam Stability on Weighted Graphs

This module formalizes the structural properties of convex weighted graphs and the
Hyers--Ulam-type stability theorem for approximately convex weighted graphs in Goswami and
Shihab (`arXiv:2602.03880v1`, Section 2).

## Main declarations

- `convex_chain_differences_monotone`: monotonicity of successive weight differences
  `w(H_{n+1}) - w(H_n)` along an increasing chain in a convex weighted graph.
- `isConvexWeight_const_of_nonempty`, `convex_chain_exists_min`: constancy of convex weights on
  non-empty graphs and existence of a global minimum along any non-empty chain (lines 270--280).
- `convexStep`, `convexIter`, `convexMinorant`: the iterative midpoint-infimum operator
  $w_k(H) := \inf_{\underline{H} \le H \le \overline{H}} \frac{w_{k-1}(\underline{H}) +
  w_{k-1}(\overline{H})}{2}$ and its pointwise limit $\widehat{w}(H) = \lim_{k \to \infty} w_k(H)$.
- `convexMinorant_isConvex`: proof that `convexMinorant u` is a convex minorant of `u` for any
  weight `u` bounded below (lines 294--315).
- `approxConvexLower`, `approxConvexUpper`: the auxiliary weights
  $w'(H) = \max\{w(H) - \varepsilon/2, 0\}$ and $w''(H) =
  \inf_{\underline{H} \le H \le \overline{H}} \frac{w(\underline{H}) + w(\overline{H}) +
  \varepsilon}{2}$.
- `exists_convex_close_of_isApproxConvex`: Theorem 1.3, constructing a non-negative
  convex weight $\widehat{w}$ satisfying $\inf_{H \in \mathcal{H}} w(H) - \varepsilon/2 \le
  \widehat{w}(H) \le w(H) + \varepsilon/2$ for all $H \in \mathcal{H}$.

## Source correspondence

- Chain monotonicity and global minimum existence (`Ulam_Graph__1_.tex` lines 270--280):
  `convex_chain_differences_monotone`, `isConvexWeight_const_of_nonempty`,
  `convex_chain_exists_min`.
- Iterative convex minorant (`\label{E119}`, lines 294--315): `convexStep`, `convexIter`,
  `convexMinorant`, `convexMinorant_isConvex`.
- Theorem 1.3 (`\label{Tr}`, lines 287--373): `approxConvexLower`,
  `approxConvexUpper`, `approxConvexLower_le_upper`, `inf_approxConvexLower_le_convexIter`,
  `exists_convex_close_of_isApproxConvex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_03880

open Filter SimpleGraph Topology
open scoped Papers.arxiv_2602_03880

section ConvexChains

variable {V : Type*} {G : SimpleGraph V}

/-- Along any increasing sequence `H : ℕ → NonemptySubgraph G` in a convex weighted graph, the
successive differences `w(H_{n+1}) - w(H_n)` are monotonically increasing (line 278). -/
theorem convex_chain_differences_monotone {w : NonemptySubgraph G → ℝ}
    (hw : IsConvexWeight w) {H : ℕ → NonemptySubgraph G} (hH : Monotone H) :
    Monotone fun n : ℕ ↦ w (H (n + 1)) - w (H n) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have h1 : H n ≤ H (n + 1) := hH (Nat.le_succ n)
  have h2 : H (n + 1) ≤ H (n + 2) := hH (Nat.le_succ (n + 1))
  have hconv := isConvexWeight_iff.mp hw (H n) (H (n + 1)) (H (n + 2)) h1 h2
  linarith

/-- On a non-empty graph, any weight satisfying the midpoint convexity inequality
`2 * w(H) ≤ w(H₁) + w(H₂)` for all `H₁ ≤ H ≤ H₂` is constant across all non-empty subgraphs. -/
theorem isConvexWeight_const_of_nonempty [Nonempty V] {w : NonemptySubgraph G → ℝ}
    (hw : IsConvexWeight w) (H₁ H₂ : NonemptySubgraph G) :
    w H₁ = w H₂ := by
  have eq_top : ∀ H : NonemptySubgraph G, w H = w (NonemptySubgraph.top G) := by
    intro H
    have hle : H ≤ NonemptySubgraph.top G := NonemptySubgraph.le_top H
    have hlow := isConvexWeight_iff.mp hw H H (NonemptySubgraph.top G) le_rfl hle
    have hhigh :=
      isConvexWeight_iff.mp hw H (NonemptySubgraph.top G) (NonemptySubgraph.top G) hle le_rfl
    linarith
  rw [eq_top H₁, eq_top H₂]

/-- Every non-empty subset (in particular, every non-empty chain) `C` in `(ℋ, ≤)` admits a
global minimum with respect to a convex weight `w` (lines 270--280). -/
theorem convex_chain_exists_min [Nonempty V] {w : NonemptySubgraph G → ℝ}
    (hw : IsConvexWeight w) {C : Set (NonemptySubgraph G)} (hC : C.Nonempty) :
    ∃ H_min ∈ C, ∀ H ∈ C, w H_min ≤ w H := by
  obtain ⟨H₀, hH₀⟩ := hC
  exact ⟨H₀, hH₀, fun H _ ↦ le_of_eq (isConvexWeight_const_of_nonempty hw H₀ H)⟩

end ConvexChains

section ConvexMinorant

variable {V : Type*} {G : SimpleGraph V}

/-- One step of the midpoint-infimum iteration
`u ↦ (H ↦ inf_{H₁ ≤ H ≤ H₂} (u(H₁) + u(H₂)) / 2)`. -/
noncomputable def convexStep (u : NonemptySubgraph G → ℝ) (H : NonemptySubgraph G) : ℝ :=
  sInf { r : ℝ | ∃ H₁ H₂ : NonemptySubgraph G,
    H₁ ≤ H ∧ H ≤ H₂ ∧ (u H₁ + u H₂) / 2 = r }

theorem convexStep_def (u : NonemptySubgraph G → ℝ) (H : NonemptySubgraph G) :
    convexStep u H =
      sInf { r : ℝ | ∃ H₁ H₂ : NonemptySubgraph G,
        H₁ ≤ H ∧ H ≤ H₂ ∧ (u H₁ + u H₂) / 2 = r } := by
  unfold convexStep
  rfl

private lemma sandwichSet_nonempty (u : NonemptySubgraph G → ℝ) (H : NonemptySubgraph G) :
    { r : ℝ | ∃ H₁ H₂ : NonemptySubgraph G,
      H₁ ≤ H ∧ H ≤ H₂ ∧ (u H₁ + u H₂) / 2 = r }.Nonempty :=
  ⟨u H, H, H, le_rfl, le_rfl, by ring⟩

private lemma sandwichSet_bddBelow {u : NonemptySubgraph G → ℝ}
    (hbdd : BddBelow (Set.range u)) (H : NonemptySubgraph G) :
    BddBelow { r : ℝ | ∃ H₁ H₂ : NonemptySubgraph G,
      H₁ ≤ H ∧ H ≤ H₂ ∧ (u H₁ + u H₂) / 2 = r } := by
  obtain ⟨c, hc⟩ := hbdd
  refine ⟨c, ?_⟩
  rintro _ ⟨H₁, H₂, _, _, rfl⟩
  have h1 : c ≤ u H₁ := hc (Set.mem_range_self H₁)
  have h2 : c ≤ u H₂ := hc (Set.mem_range_self H₂)
  linarith

/-- `convexStep u` is pointwise bounded above by `u` when `u` is bounded below. -/
theorem convexStep_le_self {u : NonemptySubgraph G → ℝ}
    (hbdd : BddBelow (Set.range u)) (H : NonemptySubgraph G) :
    convexStep u H ≤ u H := by
  rw [convexStep_def]
  exact csInf_le (sandwichSet_bddBelow hbdd H) ⟨H, H, le_rfl, le_rfl, by ring⟩

/-- Any uniform lower bound `c ≤ u` is preserved by `convexStep u`. -/
theorem lower_le_convexStep {u : NonemptySubgraph G → ℝ} {c : ℝ}
    (hc : ∀ H : NonemptySubgraph G, c ≤ u H) (H : NonemptySubgraph G) :
    c ≤ convexStep u H := by
  rw [convexStep_def]
  refine le_csInf (sandwichSet_nonempty u H) ?_
  rintro _ ⟨H₁, H₂, _, _, rfl⟩
  linarith [hc H₁, hc H₂]

/-- `convexStep u H ≤ (u H₁ + u H₂) / 2` whenever `H₁ ≤ H ≤ H₂` and `u` is bounded below. -/
theorem convexStep_le_midpoint {u : NonemptySubgraph G → ℝ}
    (hbdd : BddBelow (Set.range u)) {H₁ H H₂ : NonemptySubgraph G}
    (h1 : H₁ ≤ H) (h2 : H ≤ H₂) :
    convexStep u H ≤ (u H₁ + u H₂) / 2 := by
  rw [convexStep_def]
  exact csInf_le (sandwichSet_bddBelow hbdd H) ⟨H₁, H₂, h1, h2, rfl⟩

/-- The sequence `(w_k)_{k=0}^∞` defined recursively by `w_0 = convexStep u` and
`w_{k+1} = convexStep w_k`. -/
noncomputable def convexIter (u : NonemptySubgraph G → ℝ) : ℕ → NonemptySubgraph G → ℝ
  | 0 => convexStep u
  | k + 1 => convexStep (convexIter u k)

@[simp]
theorem convexIter_zero (u : NonemptySubgraph G → ℝ) :
    convexIter u 0 = convexStep u := by
  unfold convexIter
  rfl

@[simp]
theorem convexIter_succ (u : NonemptySubgraph G → ℝ) (k : ℕ) :
    convexIter u (k + 1) = convexStep (convexIter u k) := by
  conv_lhs => unfold convexIter

/-- Any uniform lower bound `c ≤ u` is preserved at every iteration `convexIter u k`. -/
theorem lower_le_convexIter {u : NonemptySubgraph G → ℝ} {c : ℝ}
    (hc : ∀ H : NonemptySubgraph G, c ≤ u H) (k : ℕ) (H : NonemptySubgraph G) :
    c ≤ convexIter u k H := by
  induction k generalizing H with
  | zero =>
    rw [convexIter_zero]
    exact lower_le_convexStep hc H
  | succ k ih =>
    rw [convexIter_succ]
    exact lower_le_convexStep ih H

private lemma convexIter_bddBelow {u : NonemptySubgraph G → ℝ}
    (hbdd : BddBelow (Set.range u)) (k : ℕ) :
    BddBelow (Set.range (convexIter u k)) := by
  obtain ⟨c, hc⟩ := hbdd
  refine ⟨c, ?_⟩
  rintro _ ⟨H, rfl⟩
  exact lower_le_convexIter (fun K ↦ hc (Set.mem_range_self K)) k H

/-- For `u` bounded below, `k ↦ convexIter u k H` is antitone (decreasing) in `k`. -/
theorem convexIter_antitone {u : NonemptySubgraph G → ℝ}
    (hbdd : BddBelow (Set.range u)) (H : NonemptySubgraph G) :
    Antitone (fun k : ℕ ↦ convexIter u k H) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [convexIter_succ]
  exact convexStep_le_self (convexIter_bddBelow hbdd k) H

/-- The limiting convex minorant $\widehat{w}(H) := \lim_{k \to \infty} w_k(H) =
\inf_{k \in \mathbb{N}} w_k(H)$. -/
noncomputable def convexMinorant (u : NonemptySubgraph G → ℝ) (H : NonemptySubgraph G) : ℝ :=
  ⨅ k : ℕ, convexIter u k H

theorem convexMinorant_def (u : NonemptySubgraph G → ℝ) (H : NonemptySubgraph G) :
    convexMinorant u H = ⨅ k : ℕ, convexIter u k H := by
  unfold convexMinorant
  rfl

private lemma convexIter_pointwise_bddBelow {u : NonemptySubgraph G → ℝ}
    (hbdd : BddBelow (Set.range u)) (H : NonemptySubgraph G) :
    BddBelow (Set.range fun k : ℕ ↦ convexIter u k H) := by
  obtain ⟨c, hc⟩ := hbdd
  refine ⟨c, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact lower_le_convexIter (fun K ↦ hc (Set.mem_range_self K)) k H

/-- Convergence `convexIter u k H → convexMinorant u H` as `k → ∞` (line 301). -/
theorem tendsto_convexIter_convexMinorant {u : NonemptySubgraph G → ℝ}
    (hbdd : BddBelow (Set.range u)) (H : NonemptySubgraph G) :
    Tendsto (fun k : ℕ ↦ convexIter u k H) atTop (𝓝 (convexMinorant u H)) := by
  rw [convexMinorant_def]
  exact tendsto_atTop_ciInf (convexIter_antitone hbdd H) (convexIter_pointwise_bddBelow hbdd H)

/-- `convexMinorant u` is a minorant of `u` (`convexMinorant u H ≤ u H`). -/
theorem convexMinorant_le_self {u : NonemptySubgraph G → ℝ}
    (hbdd : BddBelow (Set.range u)) (H : NonemptySubgraph G) :
    convexMinorant u H ≤ u H := by
  rw [convexMinorant_def]
  exact (ciInf_le (convexIter_pointwise_bddBelow hbdd H) 0).trans
    (by rw [convexIter_zero]; exact convexStep_le_self hbdd H)

/-- Any uniform lower bound `c ≤ u` is preserved by `convexMinorant u`. -/
theorem lower_le_convexMinorant {u : NonemptySubgraph G → ℝ} {c : ℝ}
    (hc : ∀ H : NonemptySubgraph G, c ≤ u H) (H : NonemptySubgraph G) :
    c ≤ convexMinorant u H := by
  rw [convexMinorant_def]
  exact le_ciInf fun k ↦ lower_le_convexIter hc k H

/-- **Theorem 1.3 (First Part)** (`\label{Tr}`, lines 294--315): for any weight `u` bounded below,
`convexMinorant u` is a convex minorant of `u`. -/
theorem convexMinorant_isConvex {u : NonemptySubgraph G → ℝ}
    (hbdd : BddBelow (Set.range u)) :
    IsConvexWeight (convexMinorant u) := by
  rw [isConvexWeight_iff]
  intro H₁ H H₂ h1 h2
  have htH : Tendsto (fun k : ℕ ↦ convexIter u (k + 1) H) atTop (𝓝 (convexMinorant u H)) :=
    (tendsto_convexIter_convexMinorant hbdd H).comp (tendsto_add_atTop_nat 1)
  have htMid :
      Tendsto (fun k : ℕ ↦ (convexIter u k H₁ + convexIter u k H₂) / 2) atTop
        (𝓝 ((convexMinorant u H₁ + convexMinorant u H₂) / 2)) :=
    ((tendsto_convexIter_convexMinorant hbdd H₁).add
      (tendsto_convexIter_convexMinorant hbdd H₂)).div_const 2
  have hstep : ∀ k : ℕ,
      convexIter u (k + 1) H ≤ (convexIter u k H₁ + convexIter u k H₂) / 2 := by
    intro k
    rw [convexIter_succ]
    exact convexStep_le_midpoint (convexIter_bddBelow hbdd k) h1 h2
  have hlim : convexMinorant u H ≤ (convexMinorant u H₁ + convexMinorant u H₂) / 2 :=
    le_of_tendsto_of_tendsto' htH htMid hstep
  linarith

end ConvexMinorant

section ConvexStabilityTheorem

variable {V : Type*} {G : SimpleGraph V}

/-- The lower auxiliary weight $w'(H) := \max\{w(H) - \varepsilon/2, 0\}$. -/
noncomputable def approxConvexLower (w : NonemptySubgraph G → ℝ) (ε : ℝ)
    (H : NonemptySubgraph G) : ℝ :=
  max (w H - ε / 2) 0

theorem approxConvexLower_def (w : NonemptySubgraph G → ℝ) (ε : ℝ) (H : NonemptySubgraph G) :
    approxConvexLower w ε H = max (w H - ε / 2) 0 := by
  unfold approxConvexLower
  rfl

/-- The upper auxiliary weight
$w''(H) := \inf_{\underline{H} \le H \le \overline{H}} \frac{w(\underline{H}) +
w(\overline{H}) + \varepsilon}{2}$. -/
noncomputable def approxConvexUpper (w : NonemptySubgraph G → ℝ) (ε : ℝ)
    (H : NonemptySubgraph G) : ℝ :=
  convexStep (fun K ↦ w K + ε / 2) H

theorem approxConvexUpper_def (w : NonemptySubgraph G → ℝ) (ε : ℝ) (H : NonemptySubgraph G) :
    approxConvexUpper w ε H = convexStep (fun K ↦ w K + ε / 2) H := by
  unfold approxConvexUpper
  rfl

/-- Inequality `\label{E130}` (lines 318--326): `w'(H) ≤ w''(H)` for all `H ∈ ℋ`. -/
theorem approxConvexLower_le_upper {w : NonemptySubgraph G → ℝ}
    (hw : IsNonnegWeight w) {ε : ℝ} (hε : 0 ≤ ε) (happrox : IsApproxConvex w ε)
    (H : NonemptySubgraph G) :
    approxConvexLower w ε H ≤ approxConvexUpper w ε H := by
  rw [approxConvexLower_def, approxConvexUpper_def, convexStep_def]
  refine le_csInf (sandwichSet_nonempty (fun K ↦ w K + ε / 2) H) ?_
  rintro _ ⟨H₁, H₂, h1, h2, rfl⟩
  refine max_le ?_ ?_
  · linarith [isApproxConvex_iff.mp happrox H₁ H H₂ h1 h2]
  · have h0₁ : 0 ≤ w H₁ := isNonnegWeight_iff.mp hw H₁
    have h0₂ : 0 ≤ w H₂ := isNonnegWeight_iff.mp hw H₂
    linarith

private lemma approxConvexLower_bddBelow {w : NonemptySubgraph G → ℝ} {ε : ℝ} :
    BddBelow (Set.range (approxConvexLower w ε)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨H, rfl⟩
  rw [approxConvexLower_def]
  exact le_max_right _ _

/-- Inequality `\label{E120}` (lines 340--357):
`inf_{H ∈ ℋ} w'(H) ≤ convexIter w'' k H` for all `k ∈ ℕ` and `H ∈ ℋ`. -/
theorem inf_approxConvexLower_le_convexIter {w : NonemptySubgraph G → ℝ}
    (hw : IsNonnegWeight w) {ε : ℝ} (hε : 0 ≤ ε) (happrox : IsApproxConvex w ε)
    (k : ℕ) (H : NonemptySubgraph G) :
    sInf (Set.range (approxConvexLower w ε)) ≤ convexIter (approxConvexUpper w ε) k H := by
  refine lower_le_convexIter (fun K ↦ ?_) k H
  have hle : sInf (Set.range (approxConvexLower w ε)) ≤ approxConvexLower w ε K :=
    csInf_le approxConvexLower_bddBelow (Set.mem_range_self K)
  exact hle.trans (approxConvexLower_le_upper hw hε happrox K)

/-- **Theorem 1.3** (`\label{Tr}`, lines 287--292 & `\label{E369}`): for any `ε`-approximately
convex non-negative weighted graph `G(V, E, w)` (`0 ≤ ε`), there exists a non-negative convex
weight `wHat` satisfying
`inf_{K ∈ ℋ} w(K) - ε / 2 ≤ wHat(H) ≤ w(H) + ε / 2` for every `H ∈ ℋ`. -/
theorem exists_convex_close_of_isApproxConvex [Nonempty V] {w : NonemptySubgraph G → ℝ}
    (hw : IsNonnegWeight w) {ε : ℝ} (hε : 0 ≤ ε) (happrox : IsApproxConvex w ε) :
    ∃ wHat : NonemptySubgraph G → ℝ,
      IsNonnegWeight wHat ∧ IsConvexWeight wHat ∧
        ∀ H : NonemptySubgraph G,
          sInf (Set.range w) - ε / 2 ≤ wHat H ∧ wHat H ≤ w H + ε / 2 := by
  have hupp_nonneg : ∀ H : NonemptySubgraph G, 0 ≤ approxConvexUpper w ε H := by
    intro H
    exact (le_max_right (w H - ε / 2) 0).trans (approxConvexLower_le_upper hw hε happrox H)
  have hupp_bdd : BddBelow (Set.range (approxConvexUpper w ε)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨H, rfl⟩
    exact hupp_nonneg H
  let wHat : NonemptySubgraph G → ℝ := convexMinorant (approxConvexUpper w ε)
  have hwHat_nonneg : IsNonnegWeight wHat := by
    rw [isNonnegWeight_iff]
    intro H
    exact lower_le_convexMinorant hupp_nonneg H
  have hwHat_conv : IsConvexWeight wHat := convexMinorant_isConvex hupp_bdd
  refine ⟨wHat, hwHat_nonneg, hwHat_conv, fun H ↦ ⟨?_, ?_⟩⟩
  · have h1 : sInf (Set.range w) - ε / 2 ≤ sInf (Set.range (approxConvexLower w ε)) := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨K, rfl⟩
      have hwbdd : BddBelow (Set.range w) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨M, rfl⟩
        exact isNonnegWeight_iff.mp hw M
      have hKw : sInf (Set.range w) ≤ w K := csInf_le hwbdd (Set.mem_range_self K)
      rw [approxConvexLower_def]
      exact (sub_le_sub_right hKw (ε / 2)).trans (le_max_left _ _)
    have h2 : sInf (Set.range (approxConvexLower w ε)) ≤ wHat H := by
      dsimp [wHat]
      rw [convexMinorant_def]
      exact le_ciInf fun k ↦ inf_approxConvexLower_le_convexIter hw hε happrox k H
    exact h1.trans h2
  · have h1 : wHat H ≤ approxConvexUpper w ε H := convexMinorant_le_self hupp_bdd H
    have hshift_bdd : BddBelow (Set.range fun K : NonemptySubgraph G ↦ w K + ε / 2) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨K, rfl⟩
      have h0 : 0 ≤ w K := isNonnegWeight_iff.mp hw K
      linarith
    have h2 : approxConvexUpper w ε H ≤ w H + ε / 2 := by
      rw [approxConvexUpper_def]
      have hmid := convexStep_le_midpoint hshift_bdd (le_refl H) (le_refl H)
      linarith
    exact h1.trans h2

end ConvexStabilityTheorem

end Papers.arxiv_2602_03880
