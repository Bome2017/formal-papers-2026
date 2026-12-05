module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yishay Polatov, Oron Sabag, "Regret-Optimal
   Control for Finite-State Systems", arXiv:2604.23760, https://arxiv.org/abs/2604.23760.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2604_23760.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Horizon Regret Backward Dynamic Programs and Optimality

This module formalizes the finite-horizon backward dynamic programs (tail planning value $\Psi_k$,
aligned regret backward DP $J_t$, and causal prefix backward DP $G_h$), minimizing action
selectors, and exact regret-optimality characterizations for disturbance-driven finite-state
control systems under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_23760.DistDrivenSystem.tailValue`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.tailValue_zero`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.tailValue_succ`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.tailValue_eq_sSup_lookahead`: $k$-step benchmark
  tail value $\Psi_k$, $k$-step backward planning recurrence, and supremum equivalence over
  $\Pi_k$.
* `Papers.arxiv_2604_23760.DistDrivenSystem.finiteBellmanStageCost`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.finiteRegretDP`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.finiteRegretValue`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.finitePrefixDP`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.finitePrefixZero`: finite-horizon aligned regret DP
  $J_t$ for $k \le t \le T$ and prefix DP $G_h$ for $0 \le h \le k$, with initial value
  $G_0(s_0)$.
* `Papers.arxiv_2604_23760.DistDrivenSystem.IsFiniteRegretMinimizer`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.IsFinitePrefixMinimizer`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.finiteDpTrackingPolicy`: stagewise argmin selector
  predicates, existence, and induced delayed-benchmark-tracking controller.
* `Papers.arxiv_2604_23760.DistDrivenSystem.finiteOptimalTrackingRegret_eq_finitePrefixZero`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.finitePrefixZero_le_finiteOptimalRegret`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.finiteOptimalRegret_eq_finitePrefixZero_of_le_succ`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.finiteOptimalRegret_indep_lookahead`: exact DP
  value for delayed-benchmark-tracking regret, universal lower bound on ordinary causal regret,
  exact equality for ordinary causal policies when $T \le k + 1$ or under action-independent
  transitions (`finiteOptimalRegret_eq_finitePrefixZero_of_actionIndependentStep`), and
  lookahead-independence of ordinary causal finite-horizon regret.

## Source correspondence

* Section III (Definition 3, (19)–(21)) and Section V (proof of Theorem 2): `tailValue`,
  `tailValue_zero`, `tailValue_succ`, `tailValue_eq_sSup_lookahead`, `finiteBellmanStageCost`,
  `finiteRegretDP`, `finiteRegretValue`, `finitePrefixDP`, `finitePrefixZero`.
* Section III (Theorem 2, (22)–(23)) and Section V ((28)–(29)):
  `IsFiniteRegretMinimizer`, `IsFinitePrefixMinimizer`, `finiteDpTrackingPolicy`,
  `finiteTrackingWorstLookaheadRegret_dp_le`,
  `finitePrefixZero_le_finiteTrackingWorstLookaheadRegret`,
  `finiteOptimalTrackingRegret_eq_finitePrefixZero`, `finiteTrackingWorstLookaheadRegret_dp_eq`,
  `finitePrefixZero_le_finiteOptimalRegret`, `finiteOptimalRegret_eq_finitePrefixZero_of_le_succ`,
  `finiteOptimalRegret_eq_finitePrefixZero_of_actionIndependentStep`.
-/

public section

namespace Papers.arxiv_2604_23760

namespace DistDrivenSystem

/-! ### 1. Benchmark tail value and $k$-step backward planning DP -/

section TailDP
variable {S A W : Type*}

/-- Maximum $k$-step benchmark cumulative return $\Psi_k(s^{\mathrm{L}}, w_0^{k-1})$ starting from
state `sL` over known disturbance window `buf : Fin k → W`. -/
noncomputable def tailValue [Fintype A] [Nonempty A] (sys : DistDrivenSystem S A W) (k : ℕ)
    (sL : S) (buf : Fin k → W) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun aSeq : Fin k → A ↦ sys.rawFiniteReturn sL aSeq buf)

lemma tailValue_def [Fintype A] [Nonempty A] (sys : DistDrivenSystem S A W) (k : ℕ) (sL : S)
    (buf : Fin k → W) : sys.tailValue k sL buf =
      Finset.univ.sup' Finset.univ_nonempty
        (fun aSeq : Fin k → A ↦ sys.rawFiniteReturn sL aSeq buf) := by rfl

/-- Every open-loop $k$-step benchmark action sequence achieves at most `tailValue`. -/
lemma rawFiniteReturn_le_tailValue [Fintype A] [Nonempty A] (sys : DistDrivenSystem S A W)
    {k : ℕ} (sL : S) (aSeq : Fin k → A) (buf : Fin k → W) :
    sys.rawFiniteReturn sL aSeq buf ≤ sys.tailValue k sL buf :=
  Finset.le_sup' (fun a : Fin k → A ↦ sys.rawFiniteReturn sL a buf) (Finset.mem_univ aSeq)

/-- Existence of an open-loop $k$-step action sequence attaining `tailValue`. -/
lemma exists_rawFiniteReturn_eq_tailValue [Fintype A] [Nonempty A] (sys : DistDrivenSystem S A W)
    (k : ℕ) (sL : S) (buf : Fin k → W) :
    ∃ aSeq : Fin k → A, sys.rawFiniteReturn sL aSeq buf = sys.tailValue k sL buf := by
  obtain ⟨aSeq, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a : Fin k → A ↦ sys.rawFiniteReturn sL a buf)
  exact ⟨aSeq, ha.symm⟩

@[simp] lemma rawFiniteReturn_zero (sys : DistDrivenSystem S A W) (s₀ : S) (aSeq : Fin 0 → A)
    (w : Fin 0 → W) : sys.rawFiniteReturn s₀ aSeq w = 0 := by simp [rawFiniteReturn_def]

lemma rawFiniteStateTraj_cons_succ (sys : DistDrivenSystem S A W) {k : ℕ} (s₀ : S) (a₀ : A)
    (aTail : Fin k → A) (w : Fin (k + 1) → W) (j : Fin (k + 1)) :
    sys.rawFiniteStateTraj s₀ (Fin.cons a₀ aTail) w j.succ =
      sys.rawFiniteStateTraj (sys.step s₀ a₀ (w 0)) aTail (Fin.tail w) j := by
  induction j using Fin.induction with
  | zero =>
    have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    rw [sys.rawFiniteStateTraj_succ, sys.rawFiniteStateTraj_zero, h0, sys.rawFiniteStateTraj_zero,
      Fin.cons_zero]
  | succ j ih =>
    have hcast : (j.succ).castSucc = j.castSucc.succ := by ext; simp
    rw [sys.rawFiniteStateTraj_succ, sys.rawFiniteStateTraj_succ, hcast, ih]; simp [Fin.tail]

lemma rawFiniteReturn_cons (sys : DistDrivenSystem S A W) {k : ℕ} (s₀ : S) (a₀ : A)
    (aTail : Fin k → A) (w : Fin (k + 1) → W) :
    sys.rawFiniteReturn s₀ (Fin.cons a₀ aTail) w =
      sys.reward s₀ a₀ (w 0) +
        sys.rawFiniteReturn (sys.step s₀ a₀ (w 0)) aTail (Fin.tail w) := by
  rw [rawFiniteReturn_def, Fin.sum_univ_succ]; congr 1
  · have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    rw [h0, sys.rawFiniteStateTraj_zero, Fin.cons_zero]
  · rw [rawFiniteReturn_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcast : (j.succ).castSucc = j.castSucc.succ := by ext; simp
    rw [hcast, sys.rawFiniteStateTraj_cons_succ]; simp [Fin.tail]

/-- Zero-step benchmark tail value is identically zero. -/
@[simp] theorem tailValue_zero [Fintype A] [Nonempty A] (sys : DistDrivenSystem S A W) (sL : S)
    (buf : Fin 0 → W) : sys.tailValue 0 sL buf = 0 := by simp [tailValue_def]

/-- Backward planning dynamic-programming recurrence for the $(k + 1)$-step tail value $\Psi_{k+1}$
on known disturbance block `buf : Fin (k + 1) → W`. -/
@[simp] theorem tailValue_succ [Fintype A] [Nonempty A] (sys : DistDrivenSystem S A W) (k : ℕ)
    (sL : S) (buf : Fin (k + 1) → W) :
    sys.tailValue (k + 1) sL buf =
      Finset.univ.sup' Finset.univ_nonempty (fun aL : A ↦
        sys.reward sL aL (buf 0) + sys.tailValue k (sys.step sL aL (buf 0)) (Fin.tail buf)) := by
  apply le_antisymm
  · rw [tailValue_def, Finset.sup'_le_iff]; intro aSeq _
    rw [(Fin.cons_self_tail aSeq).symm, sys.rawFiniteReturn_cons]
    refine le_trans (add_le_add_right (sys.rawFiniteReturn_le_tailValue
      (sys.step sL (aSeq 0) (buf 0)) (Fin.tail aSeq) (Fin.tail buf)) _) ?_
    exact Finset.le_sup' (fun aL : A ↦ sys.reward sL aL (buf 0) +
      sys.tailValue k (sys.step sL aL (buf 0)) (Fin.tail buf)) (Finset.mem_univ (aSeq 0))
  · rw [Finset.sup'_le_iff]; intro aL _
    obtain ⟨aTail, haTail⟩ :=
      sys.exists_rawFiniteReturn_eq_tailValue k (sys.step sL aL (buf 0)) (Fin.tail buf)
    rw [← haTail, ← sys.rawFiniteReturn_cons sL aL aTail buf]
    exact sys.rawFiniteReturn_le_tailValue sL (Fin.cons aL aTail) buf

/-- Equivalence of `tailValue` with the supremum of $k$-step cumulative returns over $k$-lookahead
policies $\pi_{\mathrm{L}} \in \Pi_k$. -/
theorem tailValue_eq_sSup_lookahead [Fintype A] [Nonempty A] (sys : DistDrivenSystem S A W)
    (k : ℕ) (sL : S) (buf : Fin k → W) :
    sys.tailValue k sL buf =
      sSup ((fun πL : FinitePolicy k S A W ↦ sys.finiteReturn sL πL buf) ''
        finiteLookaheadPolicies k k) := by
  have hbdd : BddAbove ((fun πL : FinitePolicy k S A W ↦ sys.finiteReturn sL πL buf) ''
      finiteLookaheadPolicies k k) := by
    refine ⟨sys.tailValue k sL buf, ?_⟩; rintro _ ⟨πL, _, rfl⟩
    dsimp only; rw [sys.finiteReturn_def]
    exact sys.rawFiniteReturn_le_tailValue sL (fun t ↦ πL.act t sL buf) buf
  apply le_antisymm
  · obtain ⟨aSeq, haSeq⟩ := sys.exists_rawFiniteReturn_eq_tailValue k sL buf; rw [← haSeq]
    exact le_csSup hbdd ⟨FinitePolicy.const aSeq, const_mem_finiteLookaheadPolicies k aSeq,
      sys.finiteReturn_const sL aSeq buf⟩
  · refine csSup_le ((finiteLookaheadPolicies_nonempty k k).image _) ?_
    rintro _ ⟨πL, _, rfl⟩; dsimp only; rw [sys.finiteReturn_def]
    exact sys.rawFiniteReturn_le_tailValue sL (fun t ↦ πL.act t sL buf) buf
end TailDP

/-! ### 2. Finite-horizon aligned regret DP $J_t$ and causal prefix DP $G_h$ -/

section BackwardDPs
variable {S A W : Type*}

/-- Worst-case one-step aligned regret plus continuation cost over $(w, a^{\mathrm{L}}) \in
\mathcal{W} \times \mathcal{A}$ at augmented state `x` under causal action `aC`. -/
noncomputable def finiteBellmanStageCost [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {k : ℕ} (Vnext : TrackingState S W k → ℝ)
    (x : TrackingState S W k) (aC : A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : W × A ↦
    sys.alignedRegret 1 x aC p.2 p.1 + Vnext (sys.trackingStep x aC p.2 p.1))

lemma finiteBellmanStageCost_def [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {k : ℕ} (Vnext : TrackingState S W k → ℝ)
    (x : TrackingState S W k) (aC : A) :
    sys.finiteBellmanStageCost Vnext x aC = Finset.univ.sup' Finset.univ_nonempty (fun p : W × A ↦
      sys.alignedRegret 1 x aC p.2 p.1 + Vnext (sys.trackingStep x aC p.2 p.1)) := by rfl

lemma le_finiteBellmanStageCost [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {k : ℕ} (Vnext : TrackingState S W k → ℝ)
    (x : TrackingState S W k) (aC aL : A) (w : W) :
    sys.alignedRegret 1 x aC aL w + Vnext (sys.trackingStep x aC aL w) ≤
      sys.finiteBellmanStageCost Vnext x aC :=
  Finset.le_sup'
    (fun p : W × A ↦ sys.alignedRegret 1 x aC p.2 p.1 + Vnext (sys.trackingStep x aC p.2 p.1))
    (Finset.mem_univ (w, aL))

lemma exists_eq_finiteBellmanStageCost [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {k : ℕ} (Vnext : TrackingState S W k → ℝ)
    (x : TrackingState S W k) (aC : A) :
    ∃ (w : W) (aL : A), sys.alignedRegret 1 x aC aL w + Vnext (sys.trackingStep x aC aL w) =
      sys.finiteBellmanStageCost Vnext x aC := by
  obtain ⟨⟨w, aL⟩, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : W × A ↦ sys.alignedRegret 1 x aC p.2 p.1 + Vnext (sys.trackingStep x aC p.2 p.1))
  exact ⟨w, aL, hp.symm⟩

private noncomputable def finiteRegretFromRem [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) : ℕ → TrackingState S W k → ℝ
  | 0, x => sys.tailValue k x.2.1 x.2.2
  | rem + 1, x => Finset.univ.inf' Finset.univ_nonempty
      (fun aC : A ↦ sys.finiteBellmanStageCost (sys.finiteRegretFromRem k rem) x aC)

/-- Finite-horizon regret backward DP $J_{k+n}(x)$ indexed by stage offset
`n : Fin (T - k + 1)`. -/
noncomputable def finiteRegretDP [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (_hkT : k ≤ T) (n : Fin (T - k + 1))
    (x : TrackingState S W k) : ℝ := sys.finiteRegretFromRem k (T - (k + n.val)) x

/-- Finite-horizon regret backward DP value $J_t(x)$ at stage $t$ ($k \le t \le T$). -/
noncomputable def finiteRegretValue [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (_hkT : k ≤ T) (t : ℕ) (_htk : k ≤ t) (_htT : t ≤ T)
    (x : TrackingState S W k) : ℝ := sys.finiteRegretFromRem k (T - t) x

lemma finiteRegretDP_eq_finiteRegretValue [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T) (n : Fin (T - k + 1))
    (x : TrackingState S W k) : sys.finiteRegretDP T k hkT n x =
      sys.finiteRegretValue T k hkT (k + n.val) (Nat.le_add_right k n.val) (by omega) x := by rfl

/-- Proof-irrelevance helper for `finiteRegretValue` across equal stage indices. -/
lemma finiteRegretValue_congr_stage [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT hkT' : k ≤ T) {t t' : ℕ} (h : t = t')
    (htk : k ≤ t) (htT : t ≤ T) (htk' : k ≤ t') (htT' : t' ≤ T) (x : TrackingState S W k) :
    sys.finiteRegretValue T k hkT t htk htT x =
      sys.finiteRegretValue T k hkT' t' htk' htT' x := by subst h; rfl

/-- Terminal condition $J_T(x) = \Psi_k(s^{\mathrm{L}}, w_0^{k-1})$ at stage $t = T$. -/
@[simp] theorem finiteRegretValue_terminal [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T) (htk : k ≤ T) (htT : T ≤ T)
    (x : TrackingState S W k) :
    sys.finiteRegretValue T k hkT T htk htT x = sys.tailValue k x.2.1 x.2.2 := by
  simp [finiteRegretValue, finiteRegretFromRem]

/-- Backward Bellman equation for $J_t(x)$ across stages $k \le t < T$. -/
theorem finiteRegretValue_step [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T) {t : ℕ} (htk : k ≤ t) (ht : t < T)
    (x : TrackingState S W k) :
    sys.finiteRegretValue T k hkT t htk (Nat.le_of_lt ht) x =
      Finset.univ.inf' Finset.univ_nonempty (fun aC : A ↦
        sys.finiteBellmanStageCost
          (sys.finiteRegretValue T k hkT (t + 1) (Nat.le_succ_of_le htk) (Nat.succ_le_of_lt ht))
          x aC) := by
  have hsub : T - t = (T - (t + 1)) + 1 := by omega
  rw [finiteRegretValue, hsub, finiteRegretFromRem]; rfl

/-- Expanded min-max Bellman equation for $J_t(x)$ across stages $k \le t < T$. -/
theorem finiteRegretValue_step_sup [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T) {t : ℕ} (htk : k ≤ t) (ht : t < T)
    (x : TrackingState S W k) :
    sys.finiteRegretValue T k hkT t htk (Nat.le_of_lt ht) x =
      Finset.univ.inf' Finset.univ_nonempty (fun aC : A ↦
        Finset.univ.sup' Finset.univ_nonempty (fun p : W × A ↦
          sys.alignedRegret 1 x aC p.2 p.1 +
            sys.finiteRegretValue T k hkT (t + 1) (Nat.le_succ_of_le htk) (Nat.succ_le_of_lt ht)
              (sys.trackingStep x aC p.2 p.1))) := by
  rw [sys.finiteRegretValue_step T k hkT htk ht x]; rfl

/-- Worst-case one-step prefix cost $-r(s, a^{\mathrm{C}}, w) + G_{h+1}(f(s, a^{\mathrm{C}}, w),
w_0^{h-1} \# w)$ over $w \in \mathcal{W}$. -/
noncomputable def finitePrefixStageCost [Fintype W] [Nonempty W] (sys : DistDrivenSystem S A W)
    {h : ℕ} (Gnext : S → (Fin (h + 1) → W) → ℝ) (s : S) (buf : Fin h → W) (aC : A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun w : W ↦
    -sys.reward s aC w + Gnext (sys.step s aC w) (Fin.snoc (α := fun _ ↦ W) buf w))

lemma finitePrefixStageCost_def [Fintype W] [Nonempty W] (sys : DistDrivenSystem S A W) {h : ℕ}
    (Gnext : S → (Fin (h + 1) → W) → ℝ) (s : S) (buf : Fin h → W) (aC : A) :
    sys.finitePrefixStageCost Gnext s buf aC = Finset.univ.sup' Finset.univ_nonempty (fun w : W ↦
      -sys.reward s aC w + Gnext (sys.step s aC w) (Fin.snoc (α := fun _ ↦ W) buf w)) := by rfl

lemma le_finitePrefixStageCost [Fintype W] [Nonempty W] (sys : DistDrivenSystem S A W) {h : ℕ}
    (Gnext : S → (Fin (h + 1) → W) → ℝ) (s : S) (buf : Fin h → W) (aC : A) (w : W) :
    -sys.reward s aC w + Gnext (sys.step s aC w) (Fin.snoc (α := fun _ ↦ W) buf w) ≤
      sys.finitePrefixStageCost Gnext s buf aC :=
  Finset.le_sup'
    (fun u : W ↦ -sys.reward s aC u + Gnext (sys.step s aC u) (Fin.snoc (α := fun _ ↦ W) buf u))
    (Finset.mem_univ w)

lemma exists_eq_finitePrefixStageCost [Fintype W] [Nonempty W] (sys : DistDrivenSystem S A W)
    {h : ℕ} (Gnext : S → (Fin (h + 1) → W) → ℝ) (s : S) (buf : Fin h → W) (aC : A) :
    ∃ w : W, -sys.reward s aC w + Gnext (sys.step s aC w) (Fin.snoc (α := fun _ ↦ W) buf w) =
      sys.finitePrefixStageCost Gnext s buf aC := by
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun u : W ↦ -sys.reward s aC u + Gnext (sys.step s aC u) (Fin.snoc (α := fun _ ↦ W) buf u))
  exact ⟨w, hw.symm⟩

/-- Causal prefix backward dynamic program $G_h(s, w_0^{h-1})$ for $0 \le h \le k$, initialized
at $h = k$ by $G_k(s, w_0^{k-1}) = J_k(s, s_0, w_0^{k-1})$. -/
noncomputable def finitePrefixDP [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T) (s₀ : S) :
    (h : Fin (k + 1)) → S → (Fin h.val → W) → ℝ :=
  Fin.reverseInduction (motive := fun h : Fin (k + 1) ↦ S → (Fin h.val → W) → ℝ)
    (fun s buf ↦ sys.finiteRegretValue T k hkT k (le_refl k) hkT (s, s₀, buf))
    (fun _ Gnext s buf ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun aC : A ↦ sys.finitePrefixStageCost Gnext s buf aC))

/-- Terminal condition $G_k(s, w_0^{k-1}) = J_k(s, s_0, w_0^{k-1})$ of the prefix DP. -/
@[simp] theorem finitePrefixDP_last [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T) (s₀ s : S) (buf : Fin k → W) :
    sys.finitePrefixDP T k hkT s₀ (Fin.last k) s buf =
      sys.finiteRegretValue T k hkT k (le_refl k) hkT (s, s₀, buf) := by simp [finitePrefixDP]

/-- Backward Bellman recurrence for $G_h(s, w_0^{h-1})$ for `h : Fin k`. -/
@[simp] theorem finitePrefixDP_castSucc [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T) (s₀ : S) (h : Fin k) (s : S)
    (buf : Fin h.val → W) :
    sys.finitePrefixDP T k hkT s₀ h.castSucc s buf =
      Finset.univ.inf' Finset.univ_nonempty (fun aC : A ↦
        Finset.univ.sup' Finset.univ_nonempty (fun w : W ↦
          -sys.reward s aC w +
            sys.finitePrefixDP T k hkT s₀ h.succ (sys.step s aC w)
              (Fin.snoc (α := fun _ ↦ W) buf w))) := by
  simp [finitePrefixDP, finitePrefixStageCost]

lemma finiteRegretValue_le_stageCost [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T) {t : ℕ} (htk : k ≤ t) (ht : t < T)
    (x : TrackingState S W k) (aC : A) :
    sys.finiteRegretValue T k hkT t htk (Nat.le_of_lt ht) x ≤
      sys.finiteBellmanStageCost
        (sys.finiteRegretValue T k hkT (t + 1) (Nat.le_succ_of_le htk) (Nat.succ_le_of_lt ht))
        x aC := by
  rw [sys.finiteRegretValue_step T k hkT htk ht x]; exact Finset.inf'_le _ (Finset.mem_univ aC)

lemma finitePrefixDP_castSucc_le_stageCost [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T) (s₀ : S) (h : Fin k) (s : S)
    (buf : Fin h.val → W) (aC : A) :
    sys.finitePrefixDP T k hkT s₀ h.castSucc s buf ≤
      sys.finitePrefixStageCost (sys.finitePrefixDP T k hkT s₀ h.succ) s buf aC := by
  simp only [finitePrefixDP, Fin.reverseInduction_castSucc]
  exact Finset.inf'_le _ (Finset.mem_univ aC)

/-- Initial value $G_0(s_0)$ of the finite-horizon regret dynamic program at stage $h = 0$. -/
noncomputable def finitePrefixZero [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T) (s₀ : S) : ℝ :=
  sys.finitePrefixDP T k hkT s₀ 0 s₀ Fin.elim0

lemma finitePrefixZero_def [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T) (s₀ : S) :
    sys.finitePrefixZero T k hkT s₀ = sys.finitePrefixDP T k hkT s₀ 0 s₀ Fin.elim0 := by rfl
end BackwardDPs

/-! ### 3. Minimizing DP selectors and induced tracking controller -/

section Selectors
variable {S A W : Type*}

/-- Predicate stating that `aTrack` attains the minimum in the aligned regret Bellman operator at
every stage $k \le t < T$ and every augmented state $x \in \mathcal{X}$. -/
def IsFiniteRegretMinimizer [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T)
    (aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A) : Prop :=
  ∀ (t : ℕ) (htk : k ≤ t) (ht : t < T) (x : TrackingState S W k),
    sys.finiteBellmanStageCost
      (sys.finiteRegretValue T k hkT (t + 1) (Nat.le_succ_of_le htk) (Nat.succ_le_of_lt ht))
      x (aTrack t htk ht x) = sys.finiteRegretValue T k hkT t htk (Nat.le_of_lt ht) x

lemma isFiniteRegretMinimizer_def [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T)
    (aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A) :
    sys.IsFiniteRegretMinimizer T k hkT aTrack ↔
      ∀ (t : ℕ) (htk : k ≤ t) (ht : t < T) (x : TrackingState S W k),
        sys.finiteBellmanStageCost
          (sys.finiteRegretValue T k hkT (t + 1) (Nat.le_succ_of_le htk) (Nat.succ_le_of_lt ht))
          x (aTrack t htk ht x) = sys.finiteRegretValue T k hkT t htk (Nat.le_of_lt ht) x := by
  rfl

/-- Existence of a stagewise minimizing selector for the finite-horizon regret DP. -/
theorem exists_isFiniteRegretMinimizer [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T) :
    ∃ aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A,
      sys.IsFiniteRegretMinimizer T k hkT aTrack := by
  have hex : ∀ (t : ℕ) (htk : k ≤ t) (ht : t < T) (x : TrackingState S W k), ∃ aC : A,
      sys.finiteBellmanStageCost
        (sys.finiteRegretValue T k hkT (t + 1) (Nat.le_succ_of_le htk) (Nat.succ_le_of_lt ht))
        x aC = sys.finiteRegretValue T k hkT t htk (Nat.le_of_lt ht) x := by
    intro t htk ht x; rw [sys.finiteRegretValue_step T k hkT htk ht x]
    obtain ⟨aC, _, haC⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a : A ↦
      sys.finiteBellmanStageCost
        (sys.finiteRegretValue T k hkT (t + 1) (Nat.le_succ_of_le htk) (Nat.succ_le_of_lt ht)) x a)
    exact ⟨aC, haC.symm⟩
  exact ⟨fun t htk ht x ↦ (hex t htk ht x).choose, fun t htk ht x ↦ (hex t htk ht x).choose_spec⟩

/-- Predicate stating that `aPref` attains the minimum in the causal prefix Bellman operator at
every stage `h : Fin k`, causal state `s : S`, and disturbance prefix `buf : Fin h.val → W`. -/
def IsFinitePrefixMinimizer [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T) (s₀ : S)
    (aPref : (h : Fin k) → S → (Fin h.val → W) → A) : Prop :=
  ∀ (h : Fin k) (s : S) (buf : Fin h.val → W),
    sys.finitePrefixStageCost (sys.finitePrefixDP T k hkT s₀ h.succ) s buf (aPref h s buf) =
      sys.finitePrefixDP T k hkT s₀ h.castSucc s buf

lemma isFinitePrefixMinimizer_def [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T) (s₀ : S)
    (aPref : (h : Fin k) → S → (Fin h.val → W) → A) :
    sys.IsFinitePrefixMinimizer T k hkT s₀ aPref ↔ ∀ (h : Fin k) (s : S) (buf : Fin h.val → W),
      sys.finitePrefixStageCost (sys.finitePrefixDP T k hkT s₀ h.succ) s buf (aPref h s buf) =
        sys.finitePrefixDP T k hkT s₀ h.castSucc s buf := by rfl

/-- Existence of a stagewise minimizing selector for the finite-horizon prefix DP. -/
theorem exists_isFinitePrefixMinimizer [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T) (s₀ : S) :
    ∃ aPref : (h : Fin k) → S → (Fin h.val → W) → A,
      sys.IsFinitePrefixMinimizer T k hkT s₀ aPref := by
  have hex : ∀ (h : Fin k) (s : S) (buf : Fin h.val → W), ∃ aC : A,
      sys.finitePrefixStageCost (sys.finitePrefixDP T k hkT s₀ h.succ) s buf aC =
        sys.finitePrefixDP T k hkT s₀ h.castSucc s buf := by
    intro h s buf; simp only [finitePrefixDP, Fin.reverseInduction_castSucc]
    obtain ⟨aC, _, haC⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a : A ↦
      sys.finitePrefixStageCost
        (Fin.reverseInduction (motive := fun j : Fin (k + 1) ↦ S → (Fin j.val → W) → ℝ)
          (fun s' buf' ↦ sys.finiteRegretValue T k hkT k (le_refl k) hkT (s', s₀, buf'))
          (fun _ Gnext s' buf' ↦ Finset.univ.inf' Finset.univ_nonempty
            (fun a' : A ↦ sys.finitePrefixStageCost Gnext s' buf' a')) h.succ) s buf a)
    exact ⟨aC, haC.symm⟩
  exact ⟨fun h s buf ↦ (hex h s buf).choose, fun h s buf ↦ (hex h s buf).choose_spec⟩

private def dpPrefixState (sys : DistDrivenSystem S A W) {k : ℕ}
    (aPref : (h : Fin k) → S → (Fin h.val → W) → A) (s₀ : S) :
    (m : ℕ) → m ≤ k → ((i : ℕ) → i < m → W) → S
  | 0, _, _ => s₀
  | m + 1, hmk, uW =>
    let sm := dpPrefixState sys aPref s₀ m (Nat.le_of_succ_le hmk)
      (fun i hi ↦ uW i (Nat.lt_succ_of_lt hi))
    sys.step sm (aPref ⟨m, hmk⟩ sm (fun i : Fin m ↦ uW i.val (Nat.lt_succ_of_lt i.isLt)))
      (uW m (Nat.lt_succ_self m))

private def dpTrackingState (sys : DistDrivenSystem S A W) {T k : ℕ} (hkT : k ≤ T)
    (aPref : (h : Fin k) → S → (Fin h.val → W) → A)
    (aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A) (s₀ : S) :
    (n : ℕ) → k + n ≤ T → ((i : ℕ) → i < k + n → W) → ((j : ℕ) → j < n → A) →
      TrackingState S W k
  | 0, _, uW, _ =>
    (dpPrefixState sys aPref s₀ k (le_refl k) (fun i hi ↦ uW i (by omega)), s₀,
     fun i : Fin k ↦ uW i.val (by omega))
  | n + 1, _, uW, uAL =>
    let xn := dpTrackingState sys hkT aPref aTrack s₀ n (by omega)
      (fun i hi ↦ uW i (by omega)) (fun j hj ↦ uAL j (by omega))
    sys.trackingStep xn (aTrack (k + n) (Nat.le_add_right k n) (by omega) xn)
      (uAL n (Nat.lt_succ_self n)) (uW (k + n) (by omega))

private lemma dpTrackingState_congr (sys : DistDrivenSystem S A W) {T k : ℕ} (hkT : k ≤ T)
    (aPref : (h : Fin k) → S → (Fin h.val → W) → A)
    (aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A) (s₀ : S)
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) (hknT₁ : k + n₁ ≤ T) (hknT₂ : k + n₂ ≤ T)
    {uW₁ : (i : ℕ) → i < k + n₁ → W} {uW₂ : (i : ℕ) → i < k + n₂ → W}
    {uAL₁ : (j : ℕ) → j < n₁ → A} {uAL₂ : (j : ℕ) → j < n₂ → A}
    (huW : ∀ i (hi₁ : i < k + n₁) (hi₂ : i < k + n₂), uW₁ i hi₁ = uW₂ i hi₂)
    (huAL : ∀ j (hj₁ : j < n₁) (hj₂ : j < n₂), uAL₁ j hj₁ = uAL₂ j hj₂) :
    dpTrackingState sys hkT aPref aTrack s₀ n₁ hknT₁ uW₁ uAL₁ =
      dpTrackingState sys hkT aPref aTrack s₀ n₂ hknT₂ uW₂ uAL₂ := by
  subst hn
  have hW : uW₁ = uW₂ := funext fun i ↦ funext fun hi ↦ huW i hi hi
  have hA : uAL₁ = uAL₂ := funext fun j ↦ funext fun hj ↦ huAL j hj hj
  subst hW hA; rfl

/-- Delayed-benchmark-tracking finite-horizon controller induced by prefix selector `aPref` and
aligned-regret selector `aTrack`. -/
def finiteDpTrackingPolicy (sys : DistDrivenSystem S A W) {T k : ℕ} (hkT : k ≤ T)
    (aPref : (h : Fin k) → S → (Fin h.val → W) → A)
    (aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A) :
    FiniteTrackingPolicy T k S A W where
  actPrefix t ht s₀ u :=
    aPref ⟨t.val, ht⟩
      (dpPrefixState sys aPref s₀ t.val (Nat.le_of_lt ht) (fun i hi ↦ u ⟨i, hi⟩)) u
  actTrack t htk s₀ u uAL :=
    aTrack t.val htk t.isLt
      (dpTrackingState sys hkT aPref aTrack s₀ (t.val - k) (by omega)
        (fun i hi ↦ u ⟨i, by omega⟩) (fun j hj ↦ uAL ⟨j, hj⟩))

private lemma rawFiniteStateTraj_dpPrefix_eq (sys : DistDrivenSystem S A W) {T k : ℕ}
    (hkT : k ≤ T) (aPref : (h : Fin k) → S → (Fin h.val → W) → A)
    (aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A)
    (s₀ : S) (w : Fin T → W) (aL : Fin T → A) (m : ℕ) (hmk : m ≤ k) :
    sys.rawFiniteStateTraj s₀
        ((sys.finiteDpTrackingPolicy hkT aPref aTrack).actionSeq s₀ w aL) w
        ⟨m, Nat.lt_succ_of_le (Nat.le_trans hmk hkT)⟩ =
      dpPrefixState sys aPref s₀ m hmk (fun i hi ↦ w ⟨i, by omega⟩) := by
  induction m with
  | zero => change sys.rawFiniteStateTraj s₀ _ w 0 = s₀; exact sys.rawFiniteStateTraj_zero _ _ _
  | succ m ih =>
    have hmT : m < T := by omega
    have hsucc : (⟨m + 1, Nat.lt_succ_of_le (Nat.le_trans hmk hkT)⟩ : Fin (T + 1)) =
        (⟨m, hmT⟩ : Fin T).succ := rfl
    have hcast : (⟨m, hmT⟩ : Fin T).castSucc =
        ⟨m, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_succ_le hmk) hkT)⟩ := rfl
    rw [hsucc, sys.rawFiniteStateTraj_succ, hcast, ih (Nat.le_of_succ_le hmk),
      FiniteTrackingPolicy.actionSeq_lt _ _ _ _ (t := ⟨m, hmT⟩) hmk]; rfl

private lemma finiteTrackingStateAt_congr_stage (sys : DistDrivenSystem S A W) {T : ℕ} (k : ℕ)
    (s₀ : S) (aC aL : Fin T → A) (w : Fin T → W) {t₁ t₂ : ℕ} (h : t₁ = t₂)
    (htk₁ : k ≤ t₁) (htT₁ : t₁ ≤ T) (htk₂ : k ≤ t₂) (htT₂ : t₂ ≤ T) :
    sys.finiteTrackingStateAt k s₀ aC aL w t₁ htk₁ htT₁ =
      sys.finiteTrackingStateAt k s₀ aC aL w t₂ htk₂ htT₂ := by subst h; rfl

private lemma finiteTrackingStateAt_dpTracking_eq (sys : DistDrivenSystem S A W) {T k : ℕ}
    (hkT : k ≤ T) (aPref : (h : Fin k) → S → (Fin h.val → W) → A)
    (aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A)
    (s₀ : S) (w : Fin T → W) (aL : Fin T → A) (n : ℕ) (hknT : k + n ≤ T) :
    sys.finiteTrackingStateAt k s₀
        ((sys.finiteDpTrackingPolicy hkT aPref aTrack).actionSeq s₀ w aL) aL w
        (k + n) (Nat.le_add_right k n) hknT =
      dpTrackingState sys hkT aPref aTrack s₀ n hknT
        (fun i hi ↦ w ⟨i, by omega⟩) (fun j hj ↦ aL ⟨j, by omega⟩) := by
  induction n with
  | zero =>
    change sys.finiteTrackingStateAt k s₀ _ aL w k (le_refl k) hkT = _
    rw [sys.finiteTrackingStateAt_init k hkT s₀ _ aL w]; dsimp only [dpTrackingState]
    rw [sys.rawFiniteStateTraj_dpPrefix_eq hkT aPref aTrack s₀ w aL k (le_refl k)]
  | succ n ih =>
    have ht : k + n < T := by omega
    have hstep := sys.finiteTrackingStateAt_succ k s₀
      ((sys.finiteDpTrackingPolicy hkT aPref aTrack).actionSeq s₀ w aL) aL w
      (Nat.le_add_right k n) ht
    change sys.finiteTrackingStateAt k s₀ _ aL w (k + n + 1)
      (Nat.le_succ_of_le (Nat.le_add_right k n)) (Nat.succ_le_of_lt ht) = _
    rw [hstep, ih (Nat.le_of_lt ht)]; dsimp only [dpTrackingState]
    have haL : (⟨k + n - k, by omega⟩ : Fin T) = ⟨n, by omega⟩ :=
      Fin.ext (Nat.add_sub_cancel_left k n)
    rw [haL]; congr 1
    rw [FiniteTrackingPolicy.actionSeq_ge _ _ _ _ (t := ⟨k + n, ht⟩) (Nat.le_add_right k n)]
    dsimp only [finiteDpTrackingPolicy]; congr 1
    exact sys.dpTrackingState_congr hkT aPref aTrack s₀ (Nat.add_sub_cancel_left k n) _ _
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Along any `(w, aL)`, at prefix stage `t.val < k`, `finiteDpTrackingPolicy` applies `aPref` to
the realized causal state and disturbance prefix. -/
theorem finiteDpTrackingPolicy_actionSeq_lt (sys : DistDrivenSystem S A W) {T k : ℕ}
    (hkT : k ≤ T) (aPref : (h : Fin k) → S → (Fin h.val → W) → A)
    (aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A)
    (s₀ : S) (w : Fin T → W) (aL : Fin T → A) (t : Fin T) (ht : t.val < k) :
    (sys.finiteDpTrackingPolicy hkT aPref aTrack).actionSeq s₀ w aL t =
      aPref ⟨t.val, ht⟩
        (sys.rawFiniteStateTraj s₀
          ((sys.finiteDpTrackingPolicy hkT aPref aTrack).actionSeq s₀ w aL) w t.castSucc)
        (fun i : Fin t.val ↦ w ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) := by
  rw [FiniteTrackingPolicy.actionSeq_lt _ _ _ _ ht]
  conv_lhs => dsimp only [finiteDpTrackingPolicy]
  congr 1
  have hcast : t.castSucc = ⟨t.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt ht) hkT)⟩ := rfl
  rw [hcast, sys.rawFiniteStateTraj_dpPrefix_eq hkT aPref aTrack s₀ w aL t.val (Nat.le_of_lt ht)]

/-- Along any `(w, aL)`, at tracking stage `k ≤ t.val < T`, `finiteDpTrackingPolicy` applies
`aTrack` to the realized augmented tracking state `finiteTrackingStateAt`. -/
theorem finiteDpTrackingPolicy_actionSeq_ge (sys : DistDrivenSystem S A W) {T k : ℕ}
    (hkT : k ≤ T) (aPref : (h : Fin k) → S → (Fin h.val → W) → A)
    (aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A)
    (s₀ : S) (w : Fin T → W) (aL : Fin T → A) (t : Fin T) (htk : k ≤ t.val) :
    (sys.finiteDpTrackingPolicy hkT aPref aTrack).actionSeq s₀ w aL t =
      aTrack t.val htk t.isLt
        (sys.finiteTrackingStateAt k s₀
          ((sys.finiteDpTrackingPolicy hkT aPref aTrack).actionSeq s₀ w aL) aL w t.val htk
          (Nat.le_of_lt t.isLt)) := by
  rw [FiniteTrackingPolicy.actionSeq_ge _ _ _ _ htk]
  conv_lhs => dsimp only [finiteDpTrackingPolicy]
  congr 1
  rw [← sys.finiteTrackingStateAt_congr_stage k s₀ _ aL w (Nat.add_sub_of_le htk)
    (Nat.le_add_right k (t.val - k)) (by omega) htk (Nat.le_of_lt t.isLt),
    sys.finiteTrackingStateAt_dpTracking_eq hkT aPref aTrack s₀ w aL (t.val - k) (by omega)]
end Selectors

/-! ### 4. Finite-horizon regret optimality theorems -/

section Optimality
variable {S A W : Type*}

private lemma sum_sub_succ_eq_zero_sub_last {m : ℕ} (g : Fin (m + 1) → ℝ) :
    (∑ i : Fin m, (g i.castSucc - g i.succ)) = g 0 - g (Fin.last m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcomm : ∀ i : Fin m, g i.castSucc.succ = g i.succ.castSucc := fun _ ↦ rfl
    simp_rw [hcomm]; rw [ih (fun i : Fin (m + 1) ↦ g i.castSucc)]
    have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    have hlast : (Fin.last m : Fin (m + 1)).succ = Fin.last (m + 1) := rfl
    rw [h0, hlast]; ring

private lemma snoc_prefix_window {T : ℕ} (w : Fin T → W) {m : ℕ} (hm : m < T) :
    Fin.snoc (α := fun _ ↦ W) (fun i : Fin m ↦ w ⟨i.val, Nat.lt_trans i.isLt hm⟩) (w ⟨m, hm⟩) =
      fun i : Fin (m + 1) ↦ w ⟨i.val, by omega⟩ := by
  funext i; refine Fin.lastCases ?_ ?_ i <;> simp

/-- Upper bound: any DP-minimizing selector pair `(aPref, aTrack)` induces a
`FiniteTrackingPolicy` whose worst-case $k$-lookahead regret is at most `finitePrefixZero`. -/
theorem finiteTrackingWorstLookaheadRegret_dp_le [Finite S] [Fintype A] [Fintype W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) {T k : ℕ} (hkT : k ≤ T) (s₀ : S)
    {aPref : (h : Fin k) → S → (Fin h.val → W) → A}
    {aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A}
    (hPref : sys.IsFinitePrefixMinimizer T k hkT s₀ aPref)
    (hTrack : sys.IsFiniteRegretMinimizer T k hkT aTrack) :
    sys.finiteTrackingWorstLookaheadRegret s₀
        (sys.finiteDpTrackingPolicy hkT aPref aTrack) ≤
      sys.finitePrefixZero T k hkT s₀ := by
  let π := sys.finiteDpTrackingPolicy hkT aPref aTrack
  rw [sys.finiteTrackingWorstLookaheadRegret_eq_hindsight s₀ π]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨w, aL⟩, rfl⟩
  dsimp only
  let aC : Fin T → A := π.actionSeq s₀ w aL
  let gJ : Fin (T - k + 1) → ℝ := fun n ↦
    sys.finiteRegretValue T k hkT (k + n.val) (Nat.le_add_right k n.val) (by omega)
      (sys.finiteTrackingStateAt k s₀ aC aL w (k + n.val) (Nat.le_add_right k n.val) (by omega))
  have halign_step : ∀ n : Fin (T - k),
      sys.alignedRegret 1
          (sys.finiteTrackingStateAt k s₀ aC aL w (k + n.val)
            (Nat.le_add_right k n.val) (by omega))
          (aC ⟨k + n.val, by omega⟩) (aL ⟨n.val, by omega⟩) (w ⟨k + n.val, by omega⟩) ≤
        gJ n.castSucc - gJ n.succ := by
    intro n
    have ht : k + n.val < T := by omega
    have hact := sys.finiteDpTrackingPolicy_actionSeq_ge hkT aPref aTrack s₀ w aL
      ⟨k + n.val, ht⟩ (Nat.le_add_right k n.val)
    have hsucc := sys.finiteTrackingStateAt_succ k s₀ aC aL w (Nat.le_add_right k n.val) ht
    have haL : (⟨k + n.val - k, by omega⟩ : Fin T) = ⟨n.val, by omega⟩ :=
      Fin.ext (Nat.add_sub_cancel_left k n.val)
    rw [haL] at hsucc
    have hgJ_succ : gJ n.succ =
        sys.finiteRegretValue T k hkT (k + n.val + 1)
          (Nat.le_succ_of_le (Nat.le_add_right k n.val)) (Nat.succ_le_of_lt ht)
          (sys.trackingStep
            (sys.finiteTrackingStateAt k s₀ aC aL w (k + n.val)
              (Nat.le_add_right k n.val) (Nat.le_of_lt ht))
            (aC ⟨k + n.val, ht⟩) (aL ⟨n.val, by omega⟩) (w ⟨k + n.val, ht⟩)) := by
      dsimp only [gJ]
      have hidx : k + n.succ.val = k + n.val + 1 := by simp [Nat.add_assoc]
      rw [sys.finiteRegretValue_congr_stage T k hkT hkT hidx _ _
        (Nat.le_succ_of_le (Nat.le_add_right k n.val)) (Nat.succ_le_of_lt ht)]
      rw [sys.finiteTrackingStateAt_congr_stage k s₀ aC aL w hidx _ _
        (Nat.le_succ_of_le (Nat.le_add_right k n.val)) (Nat.succ_le_of_lt ht), hsucc]
    have hle := sys.le_finiteBellmanStageCost
      (sys.finiteRegretValue T k hkT (k + n.val + 1)
        (Nat.le_succ_of_le (Nat.le_add_right k n.val)) (Nat.succ_le_of_lt ht))
      (sys.finiteTrackingStateAt k s₀ aC aL w (k + n.val)
        (Nat.le_add_right k n.val) (Nat.le_of_lt ht))
      (aC ⟨k + n.val, ht⟩) (aL ⟨n.val, by omega⟩) (w ⟨k + n.val, ht⟩)
    have hmin : sys.finiteBellmanStageCost
        (sys.finiteRegretValue T k hkT (k + n.val + 1)
          (Nat.le_succ_of_le (Nat.le_add_right k n.val)) (Nat.succ_le_of_lt ht))
        (sys.finiteTrackingStateAt k s₀ aC aL w (k + n.val)
          (Nat.le_add_right k n.val) (Nat.le_of_lt ht))
        (aC ⟨k + n.val, ht⟩) = gJ n.castSucc := by
      dsimp only [aC, π]
      rw [hact]
      exact hTrack (k + n.val) (Nat.le_add_right k n.val) ht _
    linarith
  have halign_sum :
      (∑ n : Fin (T - k),
        sys.alignedRegret 1
          (sys.finiteTrackingStateAt k s₀ aC aL w (k + n.val)
            (Nat.le_add_right k n.val) (by omega))
          (aC ⟨k + n.val, by omega⟩) (aL ⟨n.val, by omega⟩) (w ⟨k + n.val, by omega⟩)) ≤
        gJ 0 - gJ (Fin.last (T - k)) :=
    (Finset.sum_le_sum fun n _ ↦ halign_step n).trans (le_of_eq (sum_sub_succ_eq_zero_sub_last gJ))
  have hgJ_last : gJ (Fin.last (T - k)) =
      sys.tailValue k
        (sys.finiteTrackingStateAt k s₀ aC aL w T hkT (le_refl T)).2.1
        (sys.finiteTrackingStateAt k s₀ aC aL w T hkT (le_refl T)).2.2 := by
    dsimp only [gJ]
    have hidx : k + (Fin.last (T - k)).val = T := by simp [Nat.add_sub_of_le hkT]
    rw [sys.finiteRegretValue_congr_stage T k hkT hkT hidx _ _ hkT (le_refl T)]
    rw [sys.finiteTrackingStateAt_congr_stage k s₀ aC aL w hidx _ _ hkT (le_refl T)]
    exact sys.finiteRegretValue_terminal T k hkT hkT (le_refl T) _
  have htail_le :
      (∑ m : Fin k,
        sys.reward (sys.rawFiniteStateTraj s₀ aL w (⟨T - k + m.val, by omega⟩ : Fin T).castSucc)
          (aL ⟨T - k + m.val, by omega⟩) (w ⟨T - k + m.val, by omega⟩)) ≤
        gJ (Fin.last (T - k)) := by
    rw [sys.tail_sum_eq_rawFiniteReturn hkT s₀ aC aL w, hgJ_last]
    exact sys.rawFiniteReturn_le_tailValue _ _ _
  let gG : Fin (k + 1) → ℝ := fun h ↦
    sys.finitePrefixDP T k hkT s₀ h
      (sys.rawFiniteStateTraj s₀ aC w ⟨h.val, by omega⟩)
      (fun i : Fin h.val ↦ w ⟨i.val, by omega⟩)
  have hpref_step : ∀ j : Fin k,
      -sys.reward
          (sys.rawFiniteStateTraj s₀ aC w
            (⟨j.val, Nat.lt_of_lt_of_le j.isLt hkT⟩ : Fin T).castSucc)
          (aC ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkT⟩)
          (w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkT⟩) ≤
        gG j.castSucc - gG j.succ := by
    rintro ⟨jv, hj⟩
    have hjT : jv < T := Nat.lt_of_lt_of_le hj hkT
    have hact := sys.finiteDpTrackingPolicy_actionSeq_lt hkT aPref aTrack s₀ w aL ⟨jv, hjT⟩ hj
    have hgG_succ : gG (⟨jv, hj⟩ : Fin k).succ =
        sys.finitePrefixDP T k hkT s₀ (⟨jv, hj⟩ : Fin k).succ
          (sys.step
            (sys.rawFiniteStateTraj s₀ aC w (⟨jv, hjT⟩ : Fin T).castSucc)
            (aC ⟨jv, hjT⟩) (w ⟨jv, hjT⟩))
          (Fin.snoc (α := fun _ ↦ W) (fun i : Fin jv ↦ w ⟨i.val, by omega⟩)
            (w ⟨jv, hjT⟩)) := by
      dsimp only [gG]
      have hsucc : (⟨(⟨jv, hj⟩ : Fin k).succ.val, by omega⟩ : Fin (T + 1)) =
          (⟨jv, hjT⟩ : Fin T).succ := rfl
      rw [hsucc, sys.rawFiniteStateTraj_succ, snoc_prefix_window w hjT]
      rfl
    have hle := sys.le_finitePrefixStageCost
      (sys.finitePrefixDP T k hkT s₀ (⟨jv, hj⟩ : Fin k).succ)
      (sys.rawFiniteStateTraj s₀ aC w (⟨jv, hjT⟩ : Fin T).castSucc)
      (fun i : Fin jv ↦ w ⟨i.val, by omega⟩)
      (aC ⟨jv, hjT⟩) (w ⟨jv, hjT⟩)
    have hmin : sys.finitePrefixStageCost
        (sys.finitePrefixDP T k hkT s₀ (⟨jv, hj⟩ : Fin k).succ)
        (sys.rawFiniteStateTraj s₀ aC w (⟨jv, hjT⟩ : Fin T).castSucc)
        (fun i : Fin jv ↦ w ⟨i.val, by omega⟩)
        (aC ⟨jv, hjT⟩) = gG (⟨jv, hj⟩ : Fin k).castSucc := by
      dsimp only [aC, π]
      rw [hact]
      exact hPref ⟨jv, hj⟩ _ _
    linarith
  have hpref_sum :
      -(∑ j : Fin k,
          sys.reward
            (sys.rawFiniteStateTraj s₀ aC w
              (⟨j.val, Nat.lt_of_lt_of_le j.isLt hkT⟩ : Fin T).castSucc)
            (aC ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkT⟩)
            (w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkT⟩)) ≤
        gG 0 - gG (Fin.last k) := by
    rw [← Finset.sum_neg_distrib]
    exact (Finset.sum_le_sum fun j _ ↦ hpref_step j).trans
      (le_of_eq (sum_sub_succ_eq_zero_sub_last gG))
  have hgG_zero : gG 0 = sys.finitePrefixZero T k hkT s₀ := by
    dsimp only [gG, finitePrefixZero]
    have h0 : (⟨(0 : Fin (k + 1)).val, by omega⟩ : Fin (T + 1)) = 0 := rfl
    have hbuf : (fun i : Fin (0 : Fin (k + 1)).val ↦ w ⟨i.val, by omega⟩) = Fin.elim0 := by
      funext i
      exact Fin.elim0 i
    rw [h0, sys.rawFiniteStateTraj_zero, hbuf]
  have hgG_last : gG (Fin.last k) = gJ 0 := by
    dsimp only [gG, gJ]
    rw [sys.finitePrefixDP_last]
    have hidx : k + (0 : Fin (T - k + 1)).val = k := Nat.add_zero k
    rw [sys.finiteRegretValue_congr_stage T k hkT hkT hidx _ _ (le_refl k) hkT]
    rw [sys.finiteTrackingStateAt_congr_stage k s₀ aC aL w hidx _ _ (le_refl k) hkT]
    rw [sys.finiteTrackingStateAt_init k hkT s₀ aC aL w]
    rfl
  rw [sys.rawFiniteReturn_sub_eq_aligned_add_tail_sub_prefix hkT s₀ aC aL w]
  linarith

/-- Stepwise adversarial prefix disturbance rollout maximizing the prefix DP stage cost. -/
private noncomputable def advPrefixRollout [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {T k : ℕ} (hkT : k ≤ T) (s₀ : S)
    (πC : FiniteTrackingPolicy T k S A W) :
    (m : ℕ) → m ≤ k → S × ((i : ℕ) → i < m → W)
  | 0, _ => (s₀, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi))
  | m + 1, hmk =>
    let prev := advPrefixRollout sys hkT s₀ πC m (Nat.le_of_succ_le hmk)
    let buf : Fin m → W := fun i ↦ prev.2 i.val i.isLt
    let aCm : A := πC.actPrefix ⟨m, by omega⟩ hmk s₀ buf
    let wm : W := (sys.exists_eq_finitePrefixStageCost
      (sys.finitePrefixDP T k hkT s₀ (⟨m, hmk⟩ : Fin k).succ) prev.1 buf aCm).choose
    (sys.step prev.1 aCm wm, fun i hi ↦ if hlt : i < m then prev.2 i hlt else wm)

private lemma advPrefixRollout_w_mono [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {T k : ℕ} (hkT : k ≤ T) (s₀ : S)
    (πC : FiniteTrackingPolicy T k S A W) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (hmk₂ : m₂ ≤ k)
    {i : ℕ} (hi₁ : i < m₁) (hi₂ : i < m₂) :
    (advPrefixRollout sys hkT s₀ πC m₁ (Nat.le_trans hle hmk₂)).2 i hi₁ =
      (advPrefixRollout sys hkT s₀ πC m₂ hmk₂).2 i hi₂ := by
  induction m₂ with
  | zero => omega
  | succ m₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hle' : m₁ ≤ m₂ := Nat.le_of_lt_succ hlt
      have hi₂' : i < m₂ := Nat.lt_of_lt_of_le hi₁ hle'
      rw [ih hle' (Nat.le_of_succ_le hmk₂) hi₂']
      dsimp only [advPrefixRollout]
      simp [hi₂']

/-- Stepwise adversarial tracking `(w, aL)` rollout maximizing `finiteBellmanStageCost`. -/
private noncomputable def advTrackRollout [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {T k : ℕ} (hkT : k ≤ T) (s₀ : S)
    (πC : FiniteTrackingPolicy T k S A W) :
    (n : ℕ) → k + n ≤ T →
      TrackingState S W k × ((i : ℕ) → i < k + n → W) × ((j : ℕ) → j < n → A)
  | 0, _ =>
    let pref := advPrefixRollout sys hkT s₀ πC k (le_refl k)
    ((pref.1, s₀, fun i : Fin k ↦ pref.2 i.val i.isLt),
     (fun i hi ↦ pref.2 i (by omega)),
     fun _ hj ↦ False.elim (Nat.not_lt_zero _ hj))
  | n + 1, hknT =>
    let prev := advTrackRollout sys hkT s₀ πC n (by omega)
    let uW : Fin (k + n) → W := fun i ↦ prev.2.1 i.val i.isLt
    let uAL : Fin (k + n - k) → A := fun j ↦ prev.2.2 j.val (by omega)
    let aCn : A := πC.actTrack ⟨k + n, by omega⟩ (Nat.le_add_right k n) s₀ uW uAL
    let hex := sys.exists_eq_finiteBellmanStageCost
      (sys.finiteRegretValue T k hkT (k + n + 1)
        (Nat.le_succ_of_le (Nat.le_add_right k n)) (by omega))
      prev.1 aCn
    let wn : W := hex.choose
    let aLn : A := hex.choose_spec.choose
    (sys.trackingStep prev.1 aCn aLn wn,
     (fun i hi ↦ if hlt : i < k + n then prev.2.1 i hlt else wn),
     fun j hj ↦ if hlt : j < n then prev.2.2 j hlt else aLn)

private lemma advTrackRollout_w_mono [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {T k : ℕ} (hkT : k ≤ T) (s₀ : S)
    (πC : FiniteTrackingPolicy T k S A W) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) (hknT₂ : k + n₂ ≤ T)
    {i : ℕ} (hi₁ : i < k + n₁) (hi₂ : i < k + n₂) :
    (advTrackRollout sys hkT s₀ πC n₁ (by omega)).2.1 i hi₁ =
      (advTrackRollout sys hkT s₀ πC n₂ hknT₂).2.1 i hi₂ := by
  induction n₂ with
  | zero =>
    have hn₁ : n₁ = 0 := by omega
    subst hn₁
    rfl
  | succ n₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hle' : n₁ ≤ n₂ := Nat.le_of_lt_succ hlt
      have hi₂' : i < k + n₂ := by omega
      rw [ih hle' (by omega) hi₂']
      dsimp only [advTrackRollout]
      simp [hi₂']

private lemma advTrackRollout_aL_mono [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {T k : ℕ} (hkT : k ≤ T) (s₀ : S)
    (πC : FiniteTrackingPolicy T k S A W) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) (hknT₂ : k + n₂ ≤ T)
    {j : ℕ} (hj₁ : j < n₁) (hj₂ : j < n₂) :
    (advTrackRollout sys hkT s₀ πC n₁ (by omega)).2.2 j hj₁ =
      (advTrackRollout sys hkT s₀ πC n₂ hknT₂).2.2 j hj₂ := by
  induction n₂ with
  | zero => omega
  | succ n₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hle' : n₁ ≤ n₂ := Nat.le_of_lt_succ hlt
      have hj₂' : j < n₂ := by omega
      rw [ih hle' (by omega) hj₂']
      dsimp only [advTrackRollout]
      simp [hj₂']

/-- Lower bound: for every `FiniteTrackingPolicy` `πC`, its worst-case $k$-lookahead regret is at
least `finitePrefixZero`. -/
theorem finitePrefixZero_le_finiteTrackingWorstLookaheadRegret [Finite S] [Fintype A] [Fintype W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) {T k : ℕ} (hkT : k ≤ T) (s₀ : S)
    (πC : FiniteTrackingPolicy T k S A W) :
    sys.finitePrefixZero T k hkT s₀ ≤ sys.finiteTrackingWorstLookaheadRegret s₀ πC := by
  let finalTrack := advTrackRollout sys hkT s₀ πC (T - k) (by omega)
  let aLTail : Fin k → A :=
    (sys.exists_rawFiniteReturn_eq_tailValue k finalTrack.1.2.1 finalTrack.1.2.2).choose
  have haLTail :
      sys.rawFiniteReturn finalTrack.1.2.1 aLTail finalTrack.1.2.2 =
        sys.tailValue k finalTrack.1.2.1 finalTrack.1.2.2 :=
    (sys.exists_rawFiniteReturn_eq_tailValue k finalTrack.1.2.1 finalTrack.1.2.2).choose_spec
  let w : Fin T → W := fun t ↦ finalTrack.2.1 t.val (by omega)
  let aL : Fin T → A := fun t ↦
    if ht : t.val < T - k then finalTrack.2.2 t.val ht else aLTail ⟨t.val - (T - k), by omega⟩
  let aC : Fin T → A := πC.actionSeq s₀ w aL
  have hw_pref : ∀ (m : ℕ) (hmk : m ≤ k) (i : ℕ) (hi : i < m),
      w ⟨i, by omega⟩ = (advPrefixRollout sys hkT s₀ πC m hmk).2 i hi := by
    intro m hmk i hi
    dsimp only [w, finalTrack]
    rw [← advTrackRollout_w_mono sys hkT s₀ πC (Nat.zero_le (T - k)) (by omega)
      (show i < k + 0 by omega) (by omega)]
    dsimp only [advTrackRollout]
    exact (advPrefixRollout_w_mono sys hkT s₀ πC hmk (le_refl k) hi
      (Nat.lt_of_lt_of_le hi hmk)).symm
  have hw_track : ∀ (n : ℕ) (hknT : k + n ≤ T) (i : ℕ) (hi : i < k + n),
      w ⟨i, by omega⟩ = (advTrackRollout sys hkT s₀ πC n hknT).2.1 i hi := by
    intro n hknT i hi
    dsimp only [w, finalTrack]
    exact (advTrackRollout_w_mono sys hkT s₀ πC (show n ≤ T - k by omega) (by omega) hi
      (by omega)).symm
  have haL_track : ∀ (n : ℕ) (hknT : k + n ≤ T) (j : ℕ) (hj : j < n),
      aL ⟨j, by omega⟩ = (advTrackRollout sys hkT s₀ πC n hknT).2.2 j hj := by
    intro n hknT j hj
    have hjT : j < T - k := by omega
    dsimp only [aL, finalTrack]
    simp only [hjT, ↓reduceDIte]
    exact (advTrackRollout_aL_mono sys hkT s₀ πC (show n ≤ T - k by omega) (by omega) hj
      hjT).symm
  have htraj_pref : ∀ (m : ℕ) (hmk : m ≤ k),
      sys.rawFiniteStateTraj s₀ aC w ⟨m, by omega⟩ =
        (advPrefixRollout sys hkT s₀ πC m hmk).1 := by
    intro m hmk
    induction m with
    | zero =>
      have h0 : (⟨0, by omega⟩ : Fin (T + 1)) = 0 := rfl
      rw [h0, sys.rawFiniteStateTraj_zero]
      rfl
    | succ m ih =>
      have hmT : m < T := by omega
      have hsucc : (⟨m + 1, by omega⟩ : Fin (T + 1)) = (⟨m, hmT⟩ : Fin T).succ := rfl
      rw [hsucc, sys.rawFiniteStateTraj_succ]
      have hcast : (⟨m, hmT⟩ : Fin T).castSucc = ⟨m, by omega⟩ := rfl
      rw [hcast, ih (Nat.le_of_succ_le hmk)]
      have haC : aC ⟨m, hmT⟩ =
          πC.actPrefix ⟨m, hmT⟩ hmk s₀
            (fun i : Fin m ↦
              (advPrefixRollout sys hkT s₀ πC m (Nat.le_of_succ_le hmk)).2 i.val i.isLt) := by
        dsimp only [aC]
        rw [FiniteTrackingPolicy.actionSeq_lt _ _ _ _ (t := ⟨m, hmT⟩) hmk]
        congr 1
        funext i
        exact hw_pref m (Nat.le_of_succ_le hmk) i.val i.isLt
      have hwm : w ⟨m, hmT⟩ =
          (advPrefixRollout sys hkT s₀ πC (m + 1) hmk).2 m (Nat.lt_succ_self m) :=
        hw_pref (m + 1) hmk m (Nat.lt_succ_self m)
      rw [haC, hwm]
      dsimp only [advPrefixRollout]
      simp
  have htraj_track : ∀ (n : ℕ) (hknT : k + n ≤ T),
      sys.finiteTrackingStateAt k s₀ aC aL w (k + n) (Nat.le_add_right k n) hknT =
        (advTrackRollout sys hkT s₀ πC n hknT).1 := by
    intro n hknT
    induction n with
    | zero =>
      change sys.finiteTrackingStateAt k s₀ aC aL w k (le_refl k) hkT = _
      rw [sys.finiteTrackingStateAt_init k hkT s₀ aC aL w]
      dsimp only [advTrackRollout]
      rw [htraj_pref k (le_refl k)]
      ext1
      · rfl
      · ext1
        · rfl
        · funext i
          exact hw_pref k (le_refl k) i.val i.isLt
    | succ n ih =>
      have ht : k + n < T := by omega
      have hstep := sys.finiteTrackingStateAt_succ k s₀ aC aL w (Nat.le_add_right k n) ht
      change sys.finiteTrackingStateAt k s₀ aC aL w (k + n + 1)
        (Nat.le_succ_of_le (Nat.le_add_right k n)) (Nat.succ_le_of_lt ht) = _
      rw [hstep, ih (Nat.le_of_lt ht)]
      have haCn : aC ⟨k + n, ht⟩ =
          πC.actTrack ⟨k + n, ht⟩ (Nat.le_add_right k n) s₀
            (fun i : Fin (k + n) ↦
              (advTrackRollout sys hkT s₀ πC n (Nat.le_of_lt ht)).2.1 i.val i.isLt)
            (fun j : Fin (k + n - k) ↦
              (advTrackRollout sys hkT s₀ πC n (Nat.le_of_lt ht)).2.2 j.val (by omega)) := by
        dsimp only [aC]
        rw [FiniteTrackingPolicy.actionSeq_ge _ _ _ _ (t := ⟨k + n, ht⟩) (Nat.le_add_right k n)]
        congr 1
        · funext i
          exact hw_track n (Nat.le_of_lt ht) i.val i.isLt
        · funext j
          have hj : j.val < n := by
            have := j.isLt
            simp only at this
            omega
          exact haL_track n (Nat.le_of_lt ht) j.val hj
      have haLn : aL ⟨k + n - k, by omega⟩ =
          (advTrackRollout sys hkT s₀ πC (n + 1) hknT).2.2 n (Nat.lt_succ_self n) := by
        have hfin : (⟨k + n - k, by omega⟩ : Fin T) = ⟨n, by omega⟩ :=
          Fin.ext (Nat.add_sub_cancel_left k n)
        rw [hfin]
        exact haL_track (n + 1) hknT n (Nat.lt_succ_self n)
      have hwn : w ⟨k + n, ht⟩ =
          (advTrackRollout sys hkT s₀ πC (n + 1) hknT).2.1 (k + n) (by omega) :=
        hw_track (n + 1) hknT (k + n) (by omega)
      rw [haCn, haLn, hwn]
      dsimp only [advTrackRollout]
      simp
  let gG : Fin (k + 1) → ℝ := fun h ↦
    sys.finitePrefixDP T k hkT s₀ h
      (sys.rawFiniteStateTraj s₀ aC w ⟨h.val, by omega⟩)
      (fun i : Fin h.val ↦ w ⟨i.val, by omega⟩)
  have hpref_step : ∀ j : Fin k,
      gG j.castSucc - gG j.succ ≤
        -sys.reward
          (sys.rawFiniteStateTraj s₀ aC w
            (⟨j.val, Nat.lt_of_lt_of_le j.isLt hkT⟩ : Fin T).castSucc)
          (aC ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkT⟩)
          (w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkT⟩) := by
    intro j
    have hjT : j.val < T := Nat.lt_of_lt_of_le j.isLt hkT
    let prev := advPrefixRollout sys hkT s₀ πC j.val (Nat.le_of_lt j.isLt)
    let buf : Fin j.val → W := fun i ↦ prev.2 i.val i.isLt
    let aCj : A := πC.actPrefix ⟨j.val, hjT⟩ j.isLt s₀ buf
    let hex := sys.exists_eq_finitePrefixStageCost (sys.finitePrefixDP T k hkT s₀ j.succ)
      prev.1 buf aCj
    have hsj : sys.rawFiniteStateTraj s₀ aC w (⟨j.val, hjT⟩ : Fin T).castSucc = prev.1 :=
      htraj_pref j.val (Nat.le_of_lt j.isLt)
    have hbuf : (fun i : Fin j.val ↦ w ⟨i.val, by omega⟩) = buf := by
      funext i
      exact hw_pref j.val (Nat.le_of_lt j.isLt) i.val i.isLt
    have haCj : aC ⟨j.val, hjT⟩ = aCj := by
      dsimp only [aC, aCj]
      rw [FiniteTrackingPolicy.actionSeq_lt _ _ _ _ (t := ⟨j.val, hjT⟩) j.isLt]
      congr 1
    have hwj : w ⟨j.val, hjT⟩ = hex.choose := by
      have h1 := hw_pref (j.val + 1) j.isLt j.val (Nat.lt_succ_self j.val)
      rw [h1]
      dsimp only [advPrefixRollout, hex, aCj, buf, prev]
      simp [Fin.eta]
    have hgG_succ : gG j.succ =
        sys.finitePrefixDP T k hkT s₀ j.succ
          (sys.step prev.1 aCj hex.choose)
          (Fin.snoc (α := fun _ ↦ W) buf hex.choose) := by
      dsimp only [gG]
      have hsucc : (⟨j.succ.val, by omega⟩ : Fin (T + 1)) = (⟨j.val, hjT⟩ : Fin T).succ := rfl
      rw [hsucc, sys.rawFiniteStateTraj_succ, hsj, haCj, hwj]
      exact congrArg _ (by rw [← hwj, ← hbuf, snoc_prefix_window w hjT]; rfl)
    have hgG_cast : gG j.castSucc ≤
        sys.finitePrefixStageCost (sys.finitePrefixDP T k hkT s₀ j.succ) prev.1 buf aCj := by
      dsimp only [gG]
      change sys.finitePrefixDP T k hkT s₀ j.castSucc
        (sys.rawFiniteStateTraj s₀ aC w (⟨j.val, hjT⟩ : Fin T).castSucc)
        (fun i : Fin j.val ↦ w ⟨i.val, by omega⟩) ≤ _
      rw [hsj, hbuf]
      exact sys.finitePrefixDP_castSucc_le_stageCost T k hkT s₀ j prev.1 buf aCj
    have hspec := hex.choose_spec
    change _ ≤ -sys.reward (sys.rawFiniteStateTraj s₀ aC w (⟨j.val, hjT⟩ : Fin T).castSucc)
      (aC ⟨j.val, hjT⟩) (w ⟨j.val, hjT⟩)
    rw [hsj, haCj, hwj, hgG_succ]
    linarith
  have hpref_sum :
      gG 0 - gG (Fin.last k) ≤
        -(∑ j : Fin k,
          sys.reward
            (sys.rawFiniteStateTraj s₀ aC w
              (⟨j.val, Nat.lt_of_lt_of_le j.isLt hkT⟩ : Fin T).castSucc)
            (aC ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkT⟩)
            (w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkT⟩)) := by
    rw [← Finset.sum_neg_distrib, ← sum_sub_succ_eq_zero_sub_last gG]
    exact Finset.sum_le_sum fun j _ ↦ hpref_step j
  let gJ : Fin (T - k + 1) → ℝ := fun n ↦
    sys.finiteRegretValue T k hkT (k + n.val) (Nat.le_add_right k n.val) (by omega)
      (sys.finiteTrackingStateAt k s₀ aC aL w (k + n.val) (Nat.le_add_right k n.val) (by omega))
  have halign_step : ∀ n : Fin (T - k),
      gJ n.castSucc - gJ n.succ ≤
        sys.alignedRegret 1
          (sys.finiteTrackingStateAt k s₀ aC aL w (k + n.val)
            (Nat.le_add_right k n.val) (by omega))
          (aC ⟨k + n.val, by omega⟩) (aL ⟨n.val, by omega⟩) (w ⟨k + n.val, by omega⟩) := by
    intro n
    have ht : k + n.val < T := by omega
    let prev := advTrackRollout sys hkT s₀ πC n.val (Nat.le_of_lt ht)
    let uW : Fin (k + n.val) → W := fun i ↦ prev.2.1 i.val i.isLt
    let uAL : Fin (k + n.val - k) → A := fun j ↦ prev.2.2 j.val (by omega)
    let aCn : A := πC.actTrack ⟨k + n.val, ht⟩ (Nat.le_add_right k n.val) s₀ uW uAL
    let hex := sys.exists_eq_finiteBellmanStageCost
      (sys.finiteRegretValue T k hkT (k + n.val + 1)
        (Nat.le_succ_of_le (Nat.le_add_right k n.val)) (Nat.succ_le_of_lt ht))
      prev.1 aCn
    have hxn :
        sys.finiteTrackingStateAt k s₀ aC aL w (k + n.val)
            (Nat.le_add_right k n.val) (Nat.le_of_lt ht) = prev.1 :=
      htraj_track n.val (Nat.le_of_lt ht)
    have haC_eq : aC ⟨k + n.val, ht⟩ = aCn := by
      dsimp only [aC, aCn]
      rw [FiniteTrackingPolicy.actionSeq_ge _ _ _ _ (t := ⟨k + n.val, ht⟩)
        (Nat.le_add_right k n.val)]
      congr 1
      · funext i
        exact hw_track n.val (Nat.le_of_lt ht) i.val i.isLt
      · funext j
        have hj : j.val < n.val := by
          have := j.isLt
          simp only at this
          omega
        exact haL_track n.val (Nat.le_of_lt ht) j.val hj
    have hwn_eq : w ⟨k + n.val, ht⟩ = hex.choose := by
      rw [hw_track (n.val + 1) (Nat.succ_le_of_lt ht) (k + n.val) (by omega)]
      dsimp only [advTrackRollout]
      simp
    have haLn_eq : aL ⟨n.val, by omega⟩ = hex.choose_spec.choose := by
      rw [haL_track (n.val + 1) (Nat.succ_le_of_lt ht) n.val (Nat.lt_succ_self n.val)]
      dsimp only [advTrackRollout]
      simp
    have hsucc := sys.finiteTrackingStateAt_succ k s₀ aC aL w (Nat.le_add_right k n.val) ht
    have haL_idx : (⟨k + n.val - k, by omega⟩ : Fin T) = ⟨n.val, by omega⟩ :=
      Fin.ext (Nat.add_sub_cancel_left k n.val)
    rw [haL_idx] at hsucc
    have hgJ_succ : gJ n.succ =
        sys.finiteRegretValue T k hkT (k + n.val + 1)
          (Nat.le_succ_of_le (Nat.le_add_right k n.val)) (Nat.succ_le_of_lt ht)
          (sys.trackingStep prev.1 aCn hex.choose_spec.choose hex.choose) := by
      dsimp only [gJ]
      have hidx : k + n.succ.val = k + n.val + 1 := by simp [Nat.add_assoc]
      rw [sys.finiteRegretValue_congr_stage T k hkT hkT hidx _ _
        (Nat.le_succ_of_le (Nat.le_add_right k n.val)) (Nat.succ_le_of_lt ht)]
      rw [sys.finiteTrackingStateAt_congr_stage k s₀ aC aL w hidx _ _
        (Nat.le_succ_of_le (Nat.le_add_right k n.val)) (Nat.succ_le_of_lt ht)]
      rw [hsucc, hxn, haC_eq, haLn_eq, hwn_eq]
    have hgJ_cast : gJ n.castSucc ≤
        sys.finiteBellmanStageCost
          (sys.finiteRegretValue T k hkT (k + n.val + 1)
            (Nat.le_succ_of_le (Nat.le_add_right k n.val)) (Nat.succ_le_of_lt ht))
          prev.1 aCn := by
      dsimp only [gJ]
      change sys.finiteRegretValue T k hkT (k + n.val)
        (Nat.le_add_right k n.val) (Nat.le_of_lt ht)
        (sys.finiteTrackingStateAt k s₀ aC aL w (k + n.val)
          (Nat.le_add_right k n.val) (Nat.le_of_lt ht)) ≤ _
      rw [hxn]
      exact sys.finiteRegretValue_le_stageCost T k hkT (Nat.le_add_right k n.val) ht prev.1 aCn
    have hspec := hex.choose_spec.choose_spec
    change _ ≤ sys.alignedRegret 1
      (sys.finiteTrackingStateAt k s₀ aC aL w (k + n.val)
        (Nat.le_add_right k n.val) (Nat.le_of_lt ht))
      (aC ⟨k + n.val, ht⟩) (aL ⟨n.val, by omega⟩) (w ⟨k + n.val, ht⟩)
    rw [hxn, haC_eq, haLn_eq, hwn_eq, hgJ_succ]
    linarith
  have halign_sum :
      gJ 0 - gJ (Fin.last (T - k)) ≤
        ∑ n : Fin (T - k),
          sys.alignedRegret 1
            (sys.finiteTrackingStateAt k s₀ aC aL w (k + n.val)
              (Nat.le_add_right k n.val) (by omega))
            (aC ⟨k + n.val, by omega⟩) (aL ⟨n.val, by omega⟩) (w ⟨k + n.val, by omega⟩) := by
    rw [← sum_sub_succ_eq_zero_sub_last gJ]
    exact Finset.sum_le_sum fun n _ ↦ halign_step n
  have hxT : sys.finiteTrackingStateAt k s₀ aC aL w T hkT (le_refl T) = finalTrack.1 := by
    have hidx : k + (T - k) = T := Nat.add_sub_of_le hkT
    rw [← sys.finiteTrackingStateAt_congr_stage k s₀ aC aL w hidx
      (Nat.le_add_right k (T - k)) (by omega) hkT (le_refl T)]
    exact htraj_track (T - k) (by omega)
  have htail_eq :
      (∑ m : Fin k,
        sys.reward (sys.rawFiniteStateTraj s₀ aL w (⟨T - k + m.val, by omega⟩ : Fin T).castSucc)
          (aL ⟨T - k + m.val, by omega⟩) (w ⟨T - k + m.val, by omega⟩)) =
        gJ (Fin.last (T - k)) := by
    rw [sys.tail_sum_eq_rawFiniteReturn hkT s₀ aC aL w, hxT]
    have haL_tail : (fun m : Fin k ↦ aL ⟨T - k + m.val, by omega⟩) = aLTail := by
      funext m
      dsimp only [aL]
      have hnot : ¬ T - k + m.val < T - k := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg aLTail (Fin.ext (Nat.add_sub_cancel_left (T - k) m.val))
    rw [haL_tail, haLTail]
    dsimp only [gJ]
    have hidx : k + (Fin.last (T - k)).val = T := by simp [Nat.add_sub_of_le hkT]
    rw [sys.finiteRegretValue_congr_stage T k hkT hkT hidx _ _ hkT (le_refl T)]
    rw [sys.finiteTrackingStateAt_congr_stage k s₀ aC aL w hidx _ _ hkT (le_refl T), hxT]
    exact (sys.finiteRegretValue_terminal T k hkT hkT (le_refl T) finalTrack.1).symm
  have hgG_zero : gG 0 = sys.finitePrefixZero T k hkT s₀ := by
    dsimp only [gG, finitePrefixZero]
    have h0 : (⟨(0 : Fin (k + 1)).val, by omega⟩ : Fin (T + 1)) = 0 := rfl
    have hbuf : (fun i : Fin (0 : Fin (k + 1)).val ↦ w ⟨i.val, by omega⟩) = Fin.elim0 := by
      funext i
      exact Fin.elim0 i
    rw [h0, sys.rawFiniteStateTraj_zero, hbuf]
  have hgG_last : gG (Fin.last k) = gJ 0 := by
    dsimp only [gG, gJ]
    rw [sys.finitePrefixDP_last]
    have hidx : k + (0 : Fin (T - k + 1)).val = k := Nat.add_zero k
    rw [sys.finiteRegretValue_congr_stage T k hkT hkT hidx _ _ (le_refl k) hkT]
    rw [sys.finiteTrackingStateAt_congr_stage k s₀ aC aL w hidx _ _ (le_refl k) hkT]
    rw [sys.finiteTrackingStateAt_init k hkT s₀ aC aL w]
    rfl
  have hrealized :
      sys.finitePrefixZero T k hkT s₀ ≤
        sys.rawFiniteReturn s₀ aL w - sys.rawFiniteReturn s₀ aC w := by
    rw [sys.rawFiniteReturn_sub_eq_aligned_add_tail_sub_prefix hkT s₀ aC aL w]
    linarith
  rw [sys.finiteTrackingWorstLookaheadRegret_eq_hindsight s₀ πC]
  exact hrealized.trans
    (le_csSup (sys.bddAbove_range_finiteTrackingHindsight s₀ πC) ⟨(w, aL), rfl⟩)

/-- Every DP-minimizing selector pair `(aPref, aTrack)` achieves worst-case tracking regret
exactly equal to `finitePrefixZero`. -/
theorem finiteTrackingWorstLookaheadRegret_dp_eq [Finite S] [Fintype A] [Fintype W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) {T k : ℕ} (hkT : k ≤ T) (s₀ : S)
    {aPref : (h : Fin k) → S → (Fin h.val → W) → A}
    {aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A}
    (hPref : sys.IsFinitePrefixMinimizer T k hkT s₀ aPref)
    (hTrack : sys.IsFiniteRegretMinimizer T k hkT aTrack) :
    sys.finiteTrackingWorstLookaheadRegret s₀
        (sys.finiteDpTrackingPolicy hkT aPref aTrack) =
      sys.finitePrefixZero T k hkT s₀ :=
  le_antisymm
    (sys.finiteTrackingWorstLookaheadRegret_dp_le hkT s₀ hPref hTrack)
    (sys.finitePrefixZero_le_finiteTrackingWorstLookaheadRegret hkT s₀ _)

/-- Exact DP characterization of finite-horizon optimal delayed-benchmark-tracking regret:
`finiteOptimalTrackingRegret T k s₀ = finitePrefixZero T k hkT s₀`. -/
theorem finiteOptimalTrackingRegret_eq_finitePrefixZero [Finite S] [Fintype A] [Fintype W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T) (s₀ : S) :
    sys.finiteOptimalTrackingRegret T k s₀ = sys.finitePrefixZero T k hkT s₀ := by
  rw [sys.finiteOptimalTrackingRegret_def]
  apply le_antisymm
  · obtain ⟨aPref, hPref⟩ := sys.exists_isFinitePrefixMinimizer T k hkT s₀
    obtain ⟨aTrack, hTrack⟩ := sys.exists_isFiniteRegretMinimizer T k hkT
    rw [← sys.finiteTrackingWorstLookaheadRegret_dp_eq hkT s₀ hPref hTrack]
    exact csInf_le (sys.bddBelow_range_finiteTrackingWorstLookaheadRegret T k s₀)
      ⟨sys.finiteDpTrackingPolicy hkT aPref aTrack, rfl⟩
  · have hne : Nonempty (FiniteTrackingPolicy T k S A W) :=
      ⟨⟨fun _ _ _ _ ↦ Classical.arbitrary A, fun _ _ _ _ _ ↦ Classical.arbitrary A⟩⟩
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨πC, rfl⟩
    exact sys.finitePrefixZero_le_finiteTrackingWorstLookaheadRegret hkT s₀ πC

/-- Universal lower bound on ordinary causal finite-horizon regret:
$G_0(s_0) \le \mathrm{Reg}_{T,k}^\star(s_0)$ for every finite-state system with $k \le T$. -/
theorem finitePrefixZero_le_finiteOptimalRegret [Finite S] [Fintype A] [Fintype W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) (T k : ℕ) (hkT : k ≤ T) (s₀ : S) :
    sys.finitePrefixZero T k hkT s₀ ≤ sys.finiteOptimalRegret T k s₀ := by
  rw [← sys.finiteOptimalTrackingRegret_eq_finitePrefixZero T k hkT s₀]
  exact sys.finiteOptimalTrackingRegret_le_finiteOptimalRegret T k s₀

/-- When $T \le k + 1$, every tracking stage $k \le t < T$ satisfies $t = k$ and has delayed
benchmark state $s_{t-k}^{\mathrm{L}} = s_0$. -/
theorem finiteBenchmarkState_eq_init_of_le_succ (sys : DistDrivenSystem S A W) {T k : ℕ}
    (hTk1 : T ≤ k + 1) (s₀ : S) (aC aL : Fin T → A) (w : Fin T → W) {t : ℕ} (htk : k ≤ t)
    (ht : t < T) :
    t = k ∧
      (sys.finiteTrackingStateAt k s₀ aC aL w t htk (Nat.le_of_lt ht)).2.1 = s₀ ∧
      sys.rawFiniteStateTraj s₀ aL w ⟨t - k, by omega⟩ = s₀ := by
  have htk_eq : t = k := by omega
  refine ⟨htk_eq, ?_, ?_⟩
  · subst htk_eq
    rw [sys.finiteTrackingStateAt_init t (Nat.le_of_lt ht) s₀ aC aL w]
  · have h0 : (⟨t - k, by omega⟩ : Fin (T + 1)) = 0 := Fin.ext (by simp; omega)
    rw [h0, sys.rawFiniteStateTraj_zero]

/-- Ordinary causal finite-horizon policy induced by DP selectors `(aPref, aTrack)` when
$T \le k + 1$. -/
def finiteDpCausalPolicyOfShortHorizon (sys : DistDrivenSystem S A W) {T k : ℕ} (hkT : k ≤ T)
    (hTk1 : T ≤ k + 1) (aPref : (h : Fin k) → S → (Fin h.val → W) → A)
    (aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A) :
    FinitePolicy T S A W :=
  ⟨fun t s₀ w ↦
    if ht : t.val < k then
      (sys.finiteDpTrackingPolicy hkT aPref aTrack).actPrefix t ht s₀
        (fun i ↦ w ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩)
    else
      (sys.finiteDpTrackingPolicy hkT aPref aTrack).actTrack t (Nat.le_of_not_lt ht) s₀
        (fun i ↦ w ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩)
        (fun j ↦ False.elim (by have := j.isLt; have := t.isLt; omega))⟩

/-- `finiteDpCausalPolicyOfShortHorizon` belongs to `finiteCausalPolicies T`. -/
theorem finiteDpCausalPolicyOfShortHorizon_mem_causal (sys : DistDrivenSystem S A W) {T k : ℕ}
    (hkT : k ≤ T) (hTk1 : T ≤ k + 1) (aPref : (h : Fin k) → S → (Fin h.val → W) → A)
    (aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A) :
    sys.finiteDpCausalPolicyOfShortHorizon hkT hTk1 aPref aTrack ∈ finiteCausalPolicies T := by
  rw [mem_finiteCausalPolicies, isFiniteLookaheadPolicy_def]; intro t s₀ w w' hw
  have hu : (fun i : Fin t.val ↦ w ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) =
      fun i : Fin t.val ↦ w' ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩ :=
    funext fun i ↦ hw ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩ (by simp [i.isLt])
  dsimp only [finiteDpCausalPolicyOfShortHorizon]; split_ifs with ht <;> rw [hu]

private lemma finiteWorstLookaheadRegret_eq_tracking_of_act_eq [Finite S] [Finite A] [Finite W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) {T k : ℕ} (s₀ : S)
    (πC : FinitePolicy T S A W) (πT : FiniteTrackingPolicy T k S A W)
    (hact : ∀ w aL t, πC.act t s₀ w = πT.actionSeq s₀ w aL t) :
    sys.finiteWorstLookaheadRegret k s₀ πC = sys.finiteTrackingWorstLookaheadRegret s₀ πT := by
  rw [sys.finiteWorstLookaheadRegret_eq_hindsight k s₀,
    sys.finiteTrackingWorstLookaheadRegret_eq_hindsight s₀]
  congr 1; ext y; simp only [Set.mem_range, Prod.exists, sys.finiteReturn_def]
  exact exists₂_congr fun w aL ↦ by rw [funext (hact w aL)]

private lemma finiteDpCausalPolicyOfShortHorizon_act_eq (sys : DistDrivenSystem S A W) {T k : ℕ}
    (hkT : k ≤ T) (hTk1 : T ≤ k + 1) (aPref : (h : Fin k) → S → (Fin h.val → W) → A)
    (aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A)
    (s₀ : S) (w : Fin T → W) (aL : Fin T → A) (t : Fin T) :
    (sys.finiteDpCausalPolicyOfShortHorizon hkT hTk1 aPref aTrack).act t s₀ w =
      (sys.finiteDpTrackingPolicy hkT aPref aTrack).actionSeq s₀ w aL t := by
  dsimp only [finiteDpCausalPolicyOfShortHorizon]; split_ifs with ht
  · exact (FiniteTrackingPolicy.actionSeq_lt _ _ _ _ ht).symm
  · rw [FiniteTrackingPolicy.actionSeq_ge _ _ _ _ (Nat.le_of_not_lt ht)]; congr 1
    funext j; exact False.elim (by have := j.isLt; have := t.isLt; omega)

/-- When $T \le k + 1$, every minimizing selector pair induces an ordinary causal policy attaining
regret `finitePrefixZero`. -/
theorem finiteWorstLookaheadRegret_dpShortHorizon_eq [Finite S] [Fintype A] [Fintype W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) {T k : ℕ} (hkT : k ≤ T)
    (hTk1 : T ≤ k + 1) (s₀ : S) {aPref : (h : Fin k) → S → (Fin h.val → W) → A}
    {aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A}
    (hPref : sys.IsFinitePrefixMinimizer T k hkT s₀ aPref)
    (hTrack : sys.IsFiniteRegretMinimizer T k hkT aTrack) :
    sys.finiteWorstLookaheadRegret k s₀
        (sys.finiteDpCausalPolicyOfShortHorizon hkT hTk1 aPref aTrack) =
      sys.finitePrefixZero T k hkT s₀ := by
  rw [sys.finiteWorstLookaheadRegret_eq_tracking_of_act_eq s₀ _ _
    (sys.finiteDpCausalPolicyOfShortHorizon_act_eq hkT hTk1 aPref aTrack s₀),
    sys.finiteTrackingWorstLookaheadRegret_dp_eq hkT s₀ hPref hTrack]

/-- Exact equality $\mathrm{Reg}_{T,k}^\star(s_0) = G_0(s_0)$ over unmodified
`finiteCausalPolicies T` whenever $k \le T \le k + 1$. -/
theorem finiteOptimalRegret_eq_finitePrefixZero_of_le_succ [Finite S] [Fintype A] [Fintype W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) {T k : ℕ} (hkT : k ≤ T)
    (hTk1 : T ≤ k + 1) (s₀ : S) :
    sys.finiteOptimalRegret T k s₀ = sys.finitePrefixZero T k hkT s₀ := by
  apply le_antisymm
  · obtain ⟨aPref, hPref⟩ := sys.exists_isFinitePrefixMinimizer T k hkT s₀
    obtain ⟨aTrack, hTrack⟩ := sys.exists_isFiniteRegretMinimizer T k hkT
    rw [sys.finiteOptimalRegret_def,
      ← sys.finiteWorstLookaheadRegret_dpShortHorizon_eq hkT hTk1 s₀ hPref hTrack]
    exact csInf_le (sys.bddBelow_image_finiteWorstLookaheadRegret_causal T k s₀)
      ⟨sys.finiteDpCausalPolicyOfShortHorizon hkT hTk1 aPref aTrack,
       sys.finiteDpCausalPolicyOfShortHorizon_mem_causal hkT hTk1 aPref aTrack, rfl⟩
  · exact sys.finitePrefixZero_le_finiteOptimalRegret T k hkT s₀

private lemma dpTrackingState_indep_aL (sys : DistDrivenSystem S A W)
    (hStep : ∀ s a₁ a₂ w, sys.step s a₁ w = sys.step s a₂ w) {T k : ℕ} (hkT : k ≤ T)
    (aPref : (h : Fin k) → S → (Fin h.val → W) → A)
    (aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A) (s₀ : S)
    (n : ℕ) (hknT : k + n ≤ T) (uW : (i : ℕ) → i < k + n → W)
    (uAL₁ uAL₂ : (j : ℕ) → j < n → A) :
    dpTrackingState sys hkT aPref aTrack s₀ n hknT uW uAL₁ =
      dpTrackingState sys hkT aPref aTrack s₀ n hknT uW uAL₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [dpTrackingState]
    rw [ih (by omega) (fun i hi ↦ uW i (by omega))
      (fun j hj ↦ uAL₁ j (by omega)) (fun j hj ↦ uAL₂ j (by omega))]
    rw [sys.trackingStep_def, sys.trackingStep_def, hStep _ (uAL₁ n _) (uAL₂ n _)]

/-- Ordinary causal finite-horizon policy induced by DP selectors `(aPref, aTrack)` under
action-independent state transitions. -/
noncomputable def finiteDpCausalPolicyOfActionIndep [Nonempty A] (sys : DistDrivenSystem S A W)
    {T k : ℕ} (hkT : k ≤ T) (aPref : (h : Fin k) → S → (Fin h.val → W) → A)
    (aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A) :
    FinitePolicy T S A W :=
  ⟨fun t s₀ w ↦
    if ht : t.val < k then
      (sys.finiteDpTrackingPolicy hkT aPref aTrack).actPrefix t ht s₀
        (fun i ↦ w ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩)
    else
      (sys.finiteDpTrackingPolicy hkT aPref aTrack).actTrack t (Nat.le_of_not_lt ht) s₀
        (fun i ↦ w ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) (fun _ ↦ Classical.arbitrary A)⟩

/-- `finiteDpCausalPolicyOfActionIndep` belongs to `finiteCausalPolicies T`. -/
theorem finiteDpCausalPolicyOfActionIndep_mem_causal [Nonempty A] (sys : DistDrivenSystem S A W)
    {T k : ℕ} (hkT : k ≤ T) (aPref : (h : Fin k) → S → (Fin h.val → W) → A)
    (aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A) :
    sys.finiteDpCausalPolicyOfActionIndep hkT aPref aTrack ∈ finiteCausalPolicies T := by
  rw [mem_finiteCausalPolicies, isFiniteLookaheadPolicy_def]; intro t s₀ w w' hw
  have hu : (fun i : Fin t.val ↦ w ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) =
      fun i : Fin t.val ↦ w' ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩ :=
    funext fun i ↦ hw ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩ (by simp [i.isLt])
  dsimp only [finiteDpCausalPolicyOfActionIndep]; split_ifs with ht <;> rw [hu]

private lemma finiteDpCausalPolicyOfActionIndep_act_eq [Nonempty A]
    (sys : DistDrivenSystem S A W) (hStep : ∀ s a₁ a₂ w, sys.step s a₁ w = sys.step s a₂ w)
    {T k : ℕ} (hkT : k ≤ T) (aPref : (h : Fin k) → S → (Fin h.val → W) → A)
    (aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A)
    (s₀ : S) (w : Fin T → W) (aL : Fin T → A) (t : Fin T) :
    (sys.finiteDpCausalPolicyOfActionIndep hkT aPref aTrack).act t s₀ w =
      (sys.finiteDpTrackingPolicy hkT aPref aTrack).actionSeq s₀ w aL t := by
  dsimp only [finiteDpCausalPolicyOfActionIndep]; split_ifs with ht
  · exact (FiniteTrackingPolicy.actionSeq_lt _ _ _ _ ht).symm
  · rw [FiniteTrackingPolicy.actionSeq_ge _ _ _ _ (Nat.le_of_not_lt ht)]
    dsimp only [finiteDpTrackingPolicy]
    exact congrArg (aTrack t.val (Nat.le_of_not_lt ht) t.isLt)
      (sys.dpTrackingState_indep_aL hStep hkT aPref aTrack s₀ (t.val - k) (by omega) _ _ _)

/-- Under action-independent transitions, every minimizing selector pair induces an ordinary
causal policy attaining regret `finitePrefixZero`. -/
theorem finiteWorstLookaheadRegret_dpActionIndep_eq [Finite S] [Fintype A] [Fintype W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W)
    (hStep : ∀ s a₁ a₂ w, sys.step s a₁ w = sys.step s a₂ w) {T k : ℕ} (hkT : k ≤ T) (s₀ : S)
    {aPref : (h : Fin k) → S → (Fin h.val → W) → A}
    {aTrack : (t : ℕ) → k ≤ t → t < T → TrackingState S W k → A}
    (hPref : sys.IsFinitePrefixMinimizer T k hkT s₀ aPref)
    (hTrack : sys.IsFiniteRegretMinimizer T k hkT aTrack) :
    sys.finiteWorstLookaheadRegret k s₀
        (sys.finiteDpCausalPolicyOfActionIndep hkT aPref aTrack) =
      sys.finitePrefixZero T k hkT s₀ := by
  rw [sys.finiteWorstLookaheadRegret_eq_tracking_of_act_eq s₀ _ _
    (sys.finiteDpCausalPolicyOfActionIndep_act_eq hStep hkT aPref aTrack s₀),
    sys.finiteTrackingWorstLookaheadRegret_dp_eq hkT s₀ hPref hTrack]

/-- Exact equality $\mathrm{Reg}_{T,k}^\star(s_0) = G_0(s_0)$ over unmodified
`finiteCausalPolicies T` for all $k \le T$ when state transitions are action-independent. -/
theorem finiteOptimalRegret_eq_finitePrefixZero_of_actionIndependentStep [Finite S] [Fintype A]
    [Fintype W] [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W)
    (hStep : ∀ s a₁ a₂ w, sys.step s a₁ w = sys.step s a₂ w) {T k : ℕ} (hkT : k ≤ T) (s₀ : S) :
    sys.finiteOptimalRegret T k s₀ = sys.finitePrefixZero T k hkT s₀ := by
  apply le_antisymm
  · obtain ⟨aPref, hPref⟩ := sys.exists_isFinitePrefixMinimizer T k hkT s₀
    obtain ⟨aTrack, hTrack⟩ := sys.exists_isFiniteRegretMinimizer T k hkT
    rw [sys.finiteOptimalRegret_def,
      ← sys.finiteWorstLookaheadRegret_dpActionIndep_eq hStep hkT s₀ hPref hTrack]
    exact csInf_le (sys.bddBelow_image_finiteWorstLookaheadRegret_causal T k s₀)
      ⟨sys.finiteDpCausalPolicyOfActionIndep hkT aPref aTrack,
       sys.finiteDpCausalPolicyOfActionIndep_mem_causal hkT aPref aTrack, rfl⟩
  · exact sys.finitePrefixZero_le_finiteOptimalRegret T k hkT s₀

/-- For any ordinary finite-horizon policy `πC`, its worst-case $k$-lookahead regret is
independent of the benchmark lookahead window `k`. -/
theorem finiteWorstLookaheadRegret_indep_lookahead [Finite S] [Finite A] [Finite W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) {T : ℕ} (k₁ k₂ : ℕ) (s₀ : S)
    (πC : FinitePolicy T S A W) :
    sys.finiteWorstLookaheadRegret k₁ s₀ πC = sys.finiteWorstLookaheadRegret k₂ s₀ πC := by
  rw [sys.finiteWorstLookaheadRegret_eq_hindsight k₁ s₀ πC,
    sys.finiteWorstLookaheadRegret_eq_hindsight k₂ s₀ πC]

/-- Optimal ordinary causal finite-horizon regret $\mathrm{Reg}_{T,k}^\star(s_0)$ is independent
of the benchmark lookahead window $k$. -/
theorem finiteOptimalRegret_indep_lookahead [Finite S] [Finite A] [Finite W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) (T k₁ k₂ : ℕ) (s₀ : S) :
    sys.finiteOptimalRegret T k₁ s₀ = sys.finiteOptimalRegret T k₂ s₀ := by
  simp only [finiteOptimalRegret_def, sys.finiteWorstLookaheadRegret_indep_lookahead k₁ k₂]

end Optimality

end DistDrivenSystem

export DistDrivenSystem (tailValue tailValue_def rawFiniteReturn_le_tailValue
  exists_rawFiniteReturn_eq_tailValue rawFiniteReturn_zero rawFiniteStateTraj_cons_succ
  rawFiniteReturn_cons tailValue_zero tailValue_succ tailValue_eq_sSup_lookahead
  finiteBellmanStageCost finiteBellmanStageCost_def le_finiteBellmanStageCost
  exists_eq_finiteBellmanStageCost finiteRegretDP finiteRegretValue
  finiteRegretDP_eq_finiteRegretValue finiteRegretValue_congr_stage finiteRegretValue_terminal
  finiteRegretValue_step finiteRegretValue_step_sup finitePrefixStageCost
  finitePrefixStageCost_def le_finitePrefixStageCost exists_eq_finitePrefixStageCost
  finitePrefixDP finitePrefixDP_last finitePrefixDP_castSucc finiteRegretValue_le_stageCost
  finitePrefixDP_castSucc_le_stageCost finitePrefixZero finitePrefixZero_def
  IsFiniteRegretMinimizer isFiniteRegretMinimizer_def exists_isFiniteRegretMinimizer
  IsFinitePrefixMinimizer isFinitePrefixMinimizer_def exists_isFinitePrefixMinimizer
  finiteDpTrackingPolicy finiteDpTrackingPolicy_actionSeq_lt finiteDpTrackingPolicy_actionSeq_ge
  finiteTrackingWorstLookaheadRegret_dp_le finitePrefixZero_le_finiteTrackingWorstLookaheadRegret
  finiteTrackingWorstLookaheadRegret_dp_eq finiteOptimalTrackingRegret_eq_finitePrefixZero
  finitePrefixZero_le_finiteOptimalRegret finiteBenchmarkState_eq_init_of_le_succ
  finiteDpCausalPolicyOfShortHorizon finiteDpCausalPolicyOfShortHorizon_mem_causal
  finiteWorstLookaheadRegret_dpShortHorizon_eq finiteOptimalRegret_eq_finitePrefixZero_of_le_succ
  finiteDpCausalPolicyOfActionIndep finiteDpCausalPolicyOfActionIndep_mem_causal
  finiteWorstLookaheadRegret_dpActionIndep_eq
  finiteOptimalRegret_eq_finitePrefixZero_of_actionIndependentStep
  finiteWorstLookaheadRegret_indep_lookahead finiteOptimalRegret_indep_lookahead)

end Papers.arxiv_2604_23760
