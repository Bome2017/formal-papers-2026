module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MD Nahidul Hasan Sabit, Faija Anjum,
   "Stability of Partitions Induced by Nearest-Center Assignment Under Perturbations",
   arXiv:2604.15578, https://arxiv.org/abs/2604.15578. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15578.Defs
public import Mathlib.Data.ENat.Basic

/-!
# Discrete-Time Perturbation Stability

Discrete-time evolution of labeled point configurations `X : ℕ → PointConfig d n`, one-step
perturbation sizes `δ_t = ‖X (t + 1) - X t‖`, instability time `τ_η ∈ ℕ∞`, cumulative perturbation
bounds, persistence under cumulative control, and stepwise stability. All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_15578.stepPerturbation`: one-step perturbation `δ_t = ‖X (t + 1) - X t‖`,
  with `stepPerturbation_def`, `stepPerturbation_nonneg`, and `stepPerturbation_eq_sup'`.
- `Papers.arxiv_2604_15578.instabilityTime`: first time `t ≥ 1` at which
  `partitionDist (A (X 0)) (A (X t)) ≥ η`, valued in `ℕ∞` (`⊤` when no such time exists), with
  `one_le_instabilityTime`, `instabilityTime_le_of_ge`, `partitionDist_lt_of_lt_instabilityTime`,
  `instabilityTime_eq_top_iff`, and `exists_eq_instabilityTime_of_ne_top`.
- `Papers.arxiv_2604_15578.norm_sub_le_sum_stepPerturbation`: cumulative perturbation bound
  `‖X t - X s‖ ≤ ∑ r ∈ Finset.Ico s t, δ_r`.
- `Papers.arxiv_2604_15578.partition_eq_initial_of_sum_lt_stabilityRadius`: persistence under
  cumulative control.
- `Papers.arxiv_2604_15578.lt_instabilityTime_of_sum_lt_stabilityRadius`: lower bound `τ_η > t`
  on instability time.
- `Papers.arxiv_2604_15578.partition_eq_initial_of_stepwise_lt_stabilityRadius` and
  `Papers.arxiv_2604_15578.partition_eq_of_stepwise_lt_stabilityRadius`: stepwise stability
  across `0 ≤ r, s ≤ t`.

## Source correspondence

From `main.tex` (`arXiv:2604.15578`, Section 7 and Section 9.7):
- Section 7, Definition (One-step perturbation size): `stepPerturbation`, `stepPerturbation_def`,
  `stepPerturbation_nonneg`, `stepPerturbation_eq_sup'`.
- Section 7, Definition (Instability time): `instabilityTime`, `instabilityTime_def`,
  `one_le_instabilityTime`, `instabilityTime_le_of_ge`, `partitionDist_lt_of_lt_instabilityTime`,
  `instabilityTime_eq_top_iff`, `exists_eq_instabilityTime_of_ne_top`.
- Section 7, Lemma (Cumulative perturbation bound): `norm_sub_le_sum_stepPerturbation`.
- Section 7, Proposition (Persistence under cumulative control) & Section 9.7 (Discrete-time
  evolution): `partition_eq_initial_of_sum_lt_stabilityRadius`.
- Section 7, Corollary (Lower bound on instability time):
  `lt_instabilityTime_of_sum_lt_stabilityRadius`.
- Section 7, Proposition (Stepwise stability):
  `partition_eq_initial_of_stepwise_lt_stabilityRadius`,
  `partition_eq_of_stepwise_lt_stabilityRadius`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2604_15578

/-- One-step perturbation size $\delta_t = \|X(t+1) - X(t)\|$ for a discrete-time sequence of
point configurations `X : ℕ → PointConfig d n`. -/
noncomputable def stepPerturbation {d n : ℕ} (X : ℕ → PointConfig d n) (t : ℕ) : ℝ :=
  ‖X (t + 1) - X t‖

/-- Defining equation for `stepPerturbation`. -/
lemma stepPerturbation_def {d n : ℕ} (X : ℕ → PointConfig d n) (t : ℕ) :
    stepPerturbation X t = ‖X (t + 1) - X t‖ := by
  rfl

/-- Nonnegativity of `stepPerturbation`. -/
lemma stepPerturbation_nonneg {d n : ℕ} (X : ℕ → PointConfig d n) (t : ℕ) :
    0 ≤ stepPerturbation X t := by
  rw [stepPerturbation_def]
  exact norm_nonneg _

/-- For nonempty configurations (`1 ≤ n`), `stepPerturbation X t` equals the finite maximum
$\max_{i \in \mathrm{Fin}\,n} \|X(t + 1)_i - X(t)_i\|$. -/
lemma stepPerturbation_eq_sup' {d n : ℕ} (hn : 1 ≤ n) (X : ℕ → PointConfig d n) (t : ℕ) :
    stepPerturbation X t =
      have : NeZero n := ⟨by omega⟩
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖X (t + 1) i - X t i‖) := by
  rw [stepPerturbation_def, norm_sub_eq_sup' hn]

/-- Instability time $\tau_\eta \in \mathbb{N}\infty$: the first time $t \ge 1$ at which
$d(A(X(0)), A(X(t))) \ge \eta$, or $\infty$ (`⊤`) if no such time exists. -/
noncomputable def instabilityTime {d n : ℕ} (A : ClusteringRule d n)
    (X : ℕ → PointConfig d n) (η : ℝ) : ℕ∞ :=
  sInf {t : ℕ∞ | ∃ m : ℕ, t = (m : ℕ∞) ∧ 1 ≤ m ∧ η ≤ partitionDist (A (X 0)) (A (X m))}

/-- Defining equation for `instabilityTime`. -/
lemma instabilityTime_def {d n : ℕ} (A : ClusteringRule d n)
    (X : ℕ → PointConfig d n) (η : ℝ) :
    instabilityTime A X η =
      sInf {t : ℕ∞ | ∃ m : ℕ, t = (m : ℕ∞) ∧ 1 ≤ m ∧ η ≤ partitionDist (A (X 0)) (A (X m))} := by
  rfl

/-- The instability time is always at least `1`. -/
theorem one_le_instabilityTime {d n : ℕ} (A : ClusteringRule d n) (X : ℕ → PointConfig d n)
    (η : ℝ) :
    (1 : ℕ∞) ≤ instabilityTime A X η := by
  rw [instabilityTime_def]
  refine le_sInf ?_
  rintro _ ⟨m, rfl, hm, _⟩
  exact_mod_cast hm

/-- If `1 ≤ m` and `η ≤ partitionDist (A (X 0)) (A (X m))`, then the instability time is at most
`m`. -/
theorem instabilityTime_le_of_ge {d n : ℕ} {A : ClusteringRule d n} {X : ℕ → PointConfig d n}
    {η : ℝ} {m : ℕ} (hm : 1 ≤ m) (hη : η ≤ partitionDist (A (X 0)) (A (X m))) :
    instabilityTime A X η ≤ (m : ℕ∞) := by
  rw [instabilityTime_def]
  exact sInf_le ⟨m, rfl, hm, hη⟩

/-- For every step `1 ≤ m` strictly before `instabilityTime A X η`, the partition distance from
the initial partition is strictly less than `η`. -/
theorem partitionDist_lt_of_lt_instabilityTime {d n : ℕ} {A : ClusteringRule d n}
    {X : ℕ → PointConfig d n} {η : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hlt : (m : ℕ∞) < instabilityTime A X η) :
    partitionDist (A (X 0)) (A (X m)) < η := by
  by_contra hge
  exact not_le_of_gt hlt (instabilityTime_le_of_ge hm (le_of_not_gt hge))

/-- `instabilityTime A X η = ⊤` holds if and only if `partitionDist (A (X 0)) (A (X m)) < η` for
every `m ≥ 1`. -/
theorem instabilityTime_eq_top_iff {d n : ℕ} (A : ClusteringRule d n) (X : ℕ → PointConfig d n)
    (η : ℝ) :
    instabilityTime A X η = ⊤ ↔ ∀ m : ℕ, 1 ≤ m → partitionDist (A (X 0)) (A (X m)) < η := by
  constructor
  · intro htop m hm
    refine partitionDist_lt_of_lt_instabilityTime hm ?_
    rw [htop]
    exact ENat.natCast_lt_top m
  · intro hlt
    rw [instabilityTime_def, sInf_eq_top]
    rintro _ ⟨m, rfl, hm, hge⟩
    exact absurd (hlt m hm) (not_lt_of_ge hge)

/-- When `instabilityTime A X η` is finite, it is attained at a natural number `m ≥ 1` satisfying
`η ≤ partitionDist (A (X 0)) (A (X m))` and `partitionDist (A (X 0)) (A (X r)) < η` for all
`1 ≤ r < m`. -/
theorem exists_eq_instabilityTime_of_ne_top {d n : ℕ} {A : ClusteringRule d n}
    {X : ℕ → PointConfig d n} {η : ℝ} (hne : instabilityTime A X η ≠ ⊤) :
    ∃ m : ℕ, instabilityTime A X η = (m : ℕ∞) ∧ 1 ≤ m ∧
      η ≤ partitionDist (A (X 0)) (A (X m)) ∧
      ∀ r : ℕ, 1 ≤ r → r < m → partitionDist (A (X 0)) (A (X r)) < η := by
  let S : Set ℕ∞ :=
    {t : ℕ∞ | ∃ m : ℕ, t = (m : ℕ∞) ∧ 1 ≤ m ∧ η ≤ partitionDist (A (X 0)) (A (X m))}
  have hdef : instabilityTime A X η = sInf S := instabilityTime_def A X η
  have hnonempty : S.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hempty
    apply hne
    rw [hdef, hempty, sInf_empty]
  have hmem : instabilityTime A X η ∈ S := by
    rw [hdef]
    exact csInf_mem hnonempty
  rcases hmem with ⟨m, hm_eq, hm1, hmη⟩
  refine ⟨m, hm_eq, hm1, hmη, fun r hr1 hrm ↦ ?_⟩
  refine partitionDist_lt_of_lt_instabilityTime hr1 ?_
  rw [hm_eq]
  exact_mod_cast hrm

/-- **Cumulative perturbation bound**: for any natural numbers `s ≤ t` (and in particular for
`s < t`),
$$\|X(t) - X(s)\| \le \sum_{r=s}^{t-1} \delta_r.$$ -/
theorem norm_sub_le_sum_stepPerturbation {d n : ℕ} (X : ℕ → PointConfig d n) {s t : ℕ}
    (hst : s ≤ t) :
    ‖X t - X s‖ ≤ ∑ r ∈ Finset.Ico s t, stepPerturbation X r := by
  have hsum_nn : 0 ≤ ∑ r ∈ Finset.Ico s t, stepPerturbation X r :=
    Finset.sum_nonneg fun r _ ↦ stepPerturbation_nonneg X r
  rw [pi_norm_le_iff_of_nonneg hsum_nn]
  intro i
  have hcomp : ∀ u : ℕ, s ≤ u →
      ‖X u i - X s i‖ ≤ ∑ r ∈ Finset.Ico s u, ‖X (r + 1) i - X r i‖ := by
    intro u hsu
    induction u, hsu using Nat.le_induction with
    | base => simp
    | succ k hsk ih =>
      rw [Finset.sum_Ico_succ_top hsk]
      calc ‖X (k + 1) i - X s i‖
          = ‖(X (k + 1) i - X k i) + (X k i - X s i)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖X (k + 1) i - X k i‖ + ‖X k i - X s i‖ := norm_add_le _ _
        _ ≤ ‖X (k + 1) i - X k i‖ + ∑ r ∈ Finset.Ico s k, ‖X (r + 1) i - X r i‖ :=
            add_le_add_right ih _
        _ = (∑ r ∈ Finset.Ico s k, ‖X (r + 1) i - X r i‖) + ‖X (k + 1) i - X k i‖ :=
            add_comm _ _
  refine (hcomp t hst).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [stepPerturbation_def]
  exact norm_apply_sub_le (X (r + 1)) (X r) i

/-- **Persistence under cumulative control**: if
$$\sum_{r=0}^{t-1} \delta_r < r(X(0), A),$$
then $A(X(t)) = A(X(0))$. -/
theorem partition_eq_initial_of_sum_lt_stabilityRadius {d n : ℕ} {A : ClusteringRule d n}
    {X : ℕ → PointConfig d n} {t : ℕ}
    (h : ENNReal.ofReal (∑ r ∈ Finset.range t, stepPerturbation X r) < stabilityRadius A (X 0)) :
    A (X t) = A (X 0) := by
  refine eq_of_ofReal_norm_sub_lt_stabilityRadius (lt_of_le_of_lt ?_ h)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_sub_rev]
  simpa only [Finset.range_eq_Ico] using norm_sub_le_sum_stepPerturbation X (Nat.zero_le t)

/-- **Lower bound on instability time**: for any $\eta > 0$, if
$$\sum_{r=0}^{t-1} \delta_r < r(X(0), A),$$
then $\tau_\eta > t$. -/
theorem lt_instabilityTime_of_sum_lt_stabilityRadius {d n : ℕ} {A : ClusteringRule d n}
    {X : ℕ → PointConfig d n} {t : ℕ} {η : ℝ} (hη : 0 < η)
    (h : ENNReal.ofReal (∑ r ∈ Finset.range t, stepPerturbation X r) < stabilityRadius A (X 0)) :
    (t : ℕ∞) < instabilityTime A X η := by
  rw [instabilityTime_def, lt_sInf_iff]
  refine ⟨t + 1, ?_, ?_⟩
  · exact_mod_cast Nat.lt_succ_self t
  · rintro _ ⟨m, rfl, _, hmη⟩
    have hmt : t < m := by
      by_contra hle
      push Not at hle
      have hsum_le : ∑ r ∈ Finset.range m, stepPerturbation X r ≤
          ∑ r ∈ Finset.range t, stepPerturbation X r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
          fun r _ _ ↦ stepPerturbation_nonneg X r
      have hlt_m : ENNReal.ofReal (∑ r ∈ Finset.range m, stepPerturbation X r) <
          stabilityRadius A (X 0) :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hsum_le) h
      have heq : A (X m) = A (X 0) := partition_eq_initial_of_sum_lt_stabilityRadius hlt_m
      rw [heq, partitionDist_self] at hmη
      linarith
    exact_mod_cast Nat.succ_le_of_lt hmt

/-- **Stepwise stability relative to the initial partition**: if $\delta_r < r(X(r), A)$ for every
$r \in \{0, \dots, t - 1\}$, then $A(X(r)) = A(X(0))$ for every $r \in \{0, \dots, t\}$. -/
theorem partition_eq_initial_of_stepwise_lt_stabilityRadius {d n : ℕ} {A : ClusteringRule d n}
    {X : ℕ → PointConfig d n} {t : ℕ}
    (h : ∀ r < t, ENNReal.ofReal (stepPerturbation X r) < stabilityRadius A (X r)) :
    ∀ r ≤ t, A (X r) = A (X 0) := by
  intro r hr
  induction r with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k < t := Nat.lt_of_succ_le hr
    have hstep : A (X (k + 1)) = A (X k) := by
      apply eq_of_ofReal_norm_sub_lt_stabilityRadius
      rw [norm_sub_rev, ← stepPerturbation_def]
      exact h k hk_lt
    exact hstep.trans (ih (Nat.le_of_succ_le hr))

/-- **Stepwise stability across all intermediate steps**: if $\delta_r < r(X(r), A)$ for every
$r \in \{0, \dots, t - 1\}$, then $A(X(r)) = A(X(s))$ for all $r, s \in \{0, \dots, t\}$, i.e.,
$P^{(0)} = P^{(1)} = \cdots = P^{(t)}$. -/
theorem partition_eq_of_stepwise_lt_stabilityRadius {d n : ℕ} {A : ClusteringRule d n}
    {X : ℕ → PointConfig d n} {t : ℕ}
    (h : ∀ r < t, ENNReal.ofReal (stepPerturbation X r) < stabilityRadius A (X r)) :
    ∀ r ≤ t, ∀ s ≤ t, A (X r) = A (X s) := by
  intro r hr s hs
  exact (partition_eq_initial_of_stepwise_lt_stabilityRadius h r hr).trans
    (partition_eq_initial_of_stepwise_lt_stabilityRadius h s hs).symm

end Papers.arxiv_2604_15578
