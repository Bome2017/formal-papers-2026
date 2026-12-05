module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Brian Shen, "The Exponent Set: A
   Third Natural Extension of the Mandelbrot-Julia Framework", arXiv:2608.07560,
   https://arxiv.org/abs/2608.07560. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07560.EscapeTimeAndAsymmetry
public import Papers.arxiv_2608_07560.UniversalEscapeRealAndAdditive

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite-Time Classifications, Branch-Sensitive Modulus Identity, and Open Conjectures

This module formalizes the finite-time well-definedness set $\mathcal{W}_{N_{\max}}(z_0, c)$,
the formal finite-time outcome classification $\mathcal{S}_{r, N_{\max}}$, square viewports
$Q(x_c, L)$, the branch-sensitive logarithmic modulus identity of Observation 4, and the all-time
well-definedness and divergence loci $\mathcal{W}(z_0, c)$ and $\mathcal{D}_\infty(z_0, c)$
together with the four open conjectures of Section 5.

## Main declarations

- `Papers.arxiv_2608_07560.finiteTimeWellDefinedSet`,
  `Papers.arxiv_2608_07560.FiniteTimeOutcome`,
  `Papers.arxiv_2608_07560.finiteTimeOutcome`,
  `Papers.arxiv_2608_07560.squareViewport`: finite-time well-definedness locus
  $\mathcal{W}_{N_{\max}}(z_0, c)$, formal outcome map $\mathcal{S}_{r, N_{\max}} : \mathbb{C} \to
  \{0, \ldots, N_{\max}\} \cup \{\mathsf{NC}, \mathsf{U}\}$, and square viewports $Q(x_c, L)$.
- `Papers.arxiv_2608_07560.log_norm_orbitSeq_succ_sub`: Observation 4 branch-sensitive identity
  $\ln \lVert z_{n+1} - c \rVert = a \ln \lVert z_n \rVert - b \mathrm{Arg}(z_n)$ for
  $z_n \ne 0$ and $x = a + ib$.
- `Papers.arxiv_2608_07560.wellDefinedExponentSet`,
  `Papers.arxiv_2608_07560.divergentExponentSet`: the all-time well-definedness set
  $\mathcal{W}(z_0, c)$ and divergent-to-infinity locus $\mathcal{D}_\infty(z_0, c)$.
- `Papers.arxiv_2608_07560.BroadNoUniversalEscapeConjecture`,
  `Papers.arxiv_2608_07560.DivergentlyAccessibleBoundaryContinuumConjecture`,
  `Papers.arxiv_2608_07560.MultiRegimeBoundaryPointConjecture`,
  `Papers.arxiv_2608_07560.AdditiveBranchCutVerticalAsymmetryConjecture`: canonical `Prop`
  definitions for Conjectures 5.1–5.4.

## Source correspondence

Corresponds to `main.tex`:
- Section 4.1 (Computational Setup): `finiteTimeWellDefinedSet`, `FiniteTimeOutcome`,
  `finiteTimeOutcome`, and `squareViewport`.
- Section 4.4 (Observation 4, Branch-Sensitive Term): `log_norm_orbitSeq_succ_sub` and
  `log_norm_orbitSeq_succ_sub_add_mul_I`.
- Section 5 (`\label{sec:open-problems-conjectures}`, Open Problems and Conjectures):
  `wellDefinedExponentSet`, `divergentExponentSet`,
  - Conjecture 5.1: `BroadNoUniversalEscapeConjecture`
    and `BroadNoUniversalEscapeConjecture.not_exists_radius_I_zero`,
  - Conjecture 5.2:
    `DivergentlyAccessibleBoundaryContinuumConjecture`,
  - Conjecture 5.3:
    `MultiRegimeBoundaryPointConjecture`,
  - Conjecture 5.4:
    `AdditiveBranchCutVerticalAsymmetryConjecture`.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2608_07560

/-! ### Section 4: Finite-Time Outcomes and Branch-Sensitive Modulus Identity -/

section FiniteTimeOutcomes

/-- Finite-time well-definedness set
$\mathcal{W}_{N_{\max}}(z_0, c) := \{x \in \mathbb{C} : z_0, \ldots, z_{N_{\max}}
\text{ are all defined}\}$. -/
@[expose] def finiteTimeWellDefinedSet (z₀ c : ℂ) (Nmax : ℕ) : Set ℂ :=
  {x : ℂ | (orbitOption z₀ c x Nmax).isSome}

/-- Definitional unfolding of `finiteTimeWellDefinedSet`. -/
theorem finiteTimeWellDefinedSet_def (z₀ c : ℂ) (Nmax : ℕ) :
    finiteTimeWellDefinedSet z₀ c Nmax = {x : ℂ | (orbitOption z₀ c x Nmax).isSome} := rfl

/-- Membership characterization for `finiteTimeWellDefinedSet`. -/
@[simp]
theorem mem_finiteTimeWellDefinedSet_iff {z₀ c : ℂ} {Nmax : ℕ} {x : ℂ} :
    x ∈ finiteTimeWellDefinedSet z₀ c Nmax ↔ (orbitOption z₀ c x Nmax).isSome := Iff.rfl

/-- An exponent belongs to $\mathcal{W}_{N_{\max}}(z_0, c)$ iff every iterate $z_n$ for
$n \le N_{\max}$ is defined. -/
theorem mem_finiteTimeWellDefinedSet_iff_forall_le {z₀ c : ℂ} {Nmax : ℕ} {x : ℂ} :
    x ∈ finiteTimeWellDefinedSet z₀ c Nmax ↔
      ∀ n : ℕ, n ≤ Nmax → (orbitOption z₀ c x n).isSome :=
  ⟨fun h _ hn ↦ orbitOption_isSome_of_le hn h, fun h ↦ h Nmax le_rfl⟩

/-- Formal finite-time classification values $\{0, 1, \ldots, N_{\max}\} \cup
\{\mathsf{NC}, \mathsf{U}\}$ from Section 4.1. -/
inductive FiniteTimeOutcome : Type
  | crossed (n : ℕ)
  | noCrossing
  | undefinedOutcome
  deriving DecidableEq

/-- Formal finite-time outcome map $\mathcal{S}_{r, N_{\max}} : \mathbb{C} \to
\{0, 1, \ldots, N_{\max}\} \cup \{\mathsf{NC}, \mathsf{U}\}$. -/
@[expose] noncomputable def finiteTimeOutcome (z₀ c : ℂ) (r : ℝ) (Nmax : ℕ) (x : ℂ) :
    FiniteTimeOutcome := by
  classical
  exact if h : ∃ n : ℕ, n ≤ Nmax ∧ n ∈ definedEscapeSteps z₀ c r x then
    FiniteTimeOutcome.crossed (Nat.find h)
  else if (orbitOption z₀ c x Nmax).isSome then
    FiniteTimeOutcome.noCrossing
  else
    FiniteTimeOutcome.undefinedOutcome

/-- Characterization of when $\mathcal{S}_{r, N_{\max}}(x)$ records a first crossing at step
$n$. -/
theorem finiteTimeOutcome_eq_crossed_iff {z₀ c : ℂ} {r : ℝ} {Nmax n : ℕ} {x : ℂ} :
    finiteTimeOutcome z₀ c r Nmax x = FiniteTimeOutcome.crossed n ↔
      n ≤ Nmax ∧ n ∈ definedEscapeSteps z₀ c r x ∧
        ∀ m : ℕ, m < n → m ∉ definedEscapeSteps z₀ c r x := by
  classical
  rw [finiteTimeOutcome]
  split_ifs with h1 h2
  · simp only [FiniteTimeOutcome.crossed.injEq]
    constructor
    · rintro rfl
      obtain ⟨hle, hmem⟩ := Nat.find_spec h1
      refine ⟨hle, hmem, fun m hm hmem_m ↦ ?_⟩
      exact Nat.find_min h1 hm ⟨hm.le.trans hle, hmem_m⟩
    · rintro ⟨hle, hmem, hmin⟩
      refine le_antisymm (Nat.find_min' h1 ⟨hle, hmem⟩) ?_
      by_contra hlt
      push Not at hlt
      exact hmin (Nat.find h1) hlt (Nat.find_spec h1).2
  · simp only [false_iff, not_and, not_forall, not_not]
    intro hle hmem
    exact False.elim (h1 ⟨n, hle, hmem⟩)
  · simp only [false_iff, not_and, not_forall, not_not]
    intro hle hmem
    exact False.elim (h1 ⟨n, hle, hmem⟩)

/-- Characterization of when $\mathcal{S}_{r, N_{\max}}(x) = \mathsf{NC}$ (no crossing through
iteration $N_{\max}$). -/
theorem finiteTimeOutcome_eq_noCrossing_iff {z₀ c : ℂ} {r : ℝ} {Nmax : ℕ} {x : ℂ} :
    finiteTimeOutcome z₀ c r Nmax x = FiniteTimeOutcome.noCrossing ↔
      x ∈ finiteTimeWellDefinedSet z₀ c Nmax ∧
        ∀ n : ℕ, n ≤ Nmax → ‖orbitSeq z₀ c x n‖ ≤ r := by
  classical
  rw [finiteTimeOutcome, mem_finiteTimeWellDefinedSet_iff]
  split_ifs with h1 h2
  · simp only [false_iff, not_and, not_forall]
    intro _
    obtain ⟨n, hn_le, hn_mem⟩ := h1
    exact ⟨n, hn_le, not_le.mpr hn_mem.2⟩
  · simp only [h2, true_and, true_iff]
    intro n hn
    by_contra hgt
    push Not at hgt
    exact h1 ⟨n, hn, orbitOption_isSome_of_le hn h2, hgt⟩
  · simp [h2]

/-- Characterization of when $\mathcal{S}_{r, N_{\max}}(x) = \mathsf{U}$ (undefined before any
crossing). -/
theorem finiteTimeOutcome_eq_undefinedOutcome_iff {z₀ c : ℂ} {r : ℝ} {Nmax : ℕ} {x : ℂ} :
    finiteTimeOutcome z₀ c r Nmax x = FiniteTimeOutcome.undefinedOutcome ↔
      x ∉ finiteTimeWellDefinedSet z₀ c Nmax ∧
        ∀ n : ℕ, n ≤ Nmax → n ∉ definedEscapeSteps z₀ c r x := by
  classical
  rw [finiteTimeOutcome, mem_finiteTimeWellDefinedSet_iff]
  split_ifs with h1 h2
  · simp only [false_iff, not_and, not_forall, not_not]
    intro _
    obtain ⟨n, hn, hmem⟩ := h1
    exact ⟨n, hn, hmem⟩
  · simp [h2]
  · simp only [h2, true_iff]
    exact ⟨Bool.false_ne_true, fun n hn hmem ↦ h1 ⟨n, hn, hmem⟩⟩

/-- Square viewport $Q(x_c, L) := \{x \in \mathbb{C} : |\mathrm{Re}(x - x_c)| \le L / 2
\text{ and } |\mathrm{Im}(x - x_c)| \le L / 2\}$ centered at $x_c$ with side length $L$. -/
@[expose] def squareViewport (xc : ℂ) (L : ℝ) : Set ℂ :=
  {x : ℂ | |(x - xc).re| ≤ L / 2 ∧ |(x - xc).im| ≤ L / 2}

/-- Definitional unfolding of `squareViewport`. -/
theorem squareViewport_def (xc : ℂ) (L : ℝ) :
    squareViewport xc L = {x : ℂ | |(x - xc).re| ≤ L / 2 ∧ |(x - xc).im| ≤ L / 2} := rfl

/-- Membership characterization for `squareViewport`. -/
@[simp]
theorem mem_squareViewport_iff {xc x : ℂ} {L : ℝ} :
    x ∈ squareViewport xc L ↔ |(x - xc).re| ≤ L / 2 ∧ |(x - xc).im| ≤ L / 2 := Iff.rfl

/-- The center $x_c$ belongs to $Q(x_c, L)$ whenever $0 \le L$. -/
theorem center_mem_squareViewport {xc : ℂ} {L : ℝ} (hL : 0 ≤ L) :
    xc ∈ squareViewport xc L := by
  simp [div_nonneg hL zero_le_two]

/-- **Observation 4 (branch-sensitive modulus identity)**: whenever $z_n \ne 0$,
$\ln \lVert z_{n+1} - c \rVert = \mathrm{Re}(x) \ln \lVert z_n \rVert -
\mathrm{Im}(x) \mathrm{Arg}(z_n)$. -/
theorem log_norm_orbitSeq_succ_sub {z₀ c x : ℂ} {n : ℕ} (hzn : orbitSeq z₀ c x n ≠ 0) :
    Real.log ‖orbitSeq z₀ c x (n + 1) - c‖ =
      x.re * Real.log ‖orbitSeq z₀ c x n‖ - x.im * Complex.arg (orbitSeq z₀ c x n) := by
  rw [orbitSeq_succ_of_ne_zero hzn, add_sub_cancel_right,
    Complex.cpow_def_of_ne_zero hzn, Complex.norm_exp, Real.log_exp,
    mul_comm, Complex.mul_re, Complex.log_re, Complex.log_im]

/-- **Observation 4** written explicitly for $x = a + ib$ with $a, b \in \mathbb{R}$. -/
theorem log_norm_orbitSeq_succ_sub_add_mul_I {z₀ c : ℂ} {a b : ℝ} {n : ℕ}
    (hzn : orbitSeq z₀ c ((a : ℂ) + (b : ℂ) * Complex.I) n ≠ 0) :
    Real.log ‖orbitSeq z₀ c ((a : ℂ) + (b : ℂ) * Complex.I) (n + 1) - c‖ =
      a * Real.log ‖orbitSeq z₀ c ((a : ℂ) + (b : ℂ) * Complex.I) n‖ -
        b * Complex.arg (orbitSeq z₀ c ((a : ℂ) + (b : ℂ) * Complex.I) n) := by
  rw [log_norm_orbitSeq_succ_sub hzn]
  simp

end FiniteTimeOutcomes

/-! ### Section 5: All-Time Well-Definedness, Divergence Locus, and Open Conjectures -/

section OpenConjectures

/-- All-time well-definedness locus
$\mathcal{W}(z_0, c) := \{x \in \mathbb{C} : \text{the orbit of } (z_0, c, x)
\text{ is defined for every } n \ge 0\}$. -/
@[expose] def wellDefinedExponentSet (z₀ c : ℂ) : Set ℂ :=
  {x : ℂ | IsAllTimeDefined z₀ c x}

/-- Definitional unfolding of `wellDefinedExponentSet`. -/
theorem wellDefinedExponentSet_def (z₀ c : ℂ) :
    wellDefinedExponentSet z₀ c = {x : ℂ | IsAllTimeDefined z₀ c x} := rfl

/-- Membership characterization for `wellDefinedExponentSet`. -/
@[simp]
theorem mem_wellDefinedExponentSet_iff {z₀ c x : ℂ} :
    x ∈ wellDefinedExponentSet z₀ c ↔ IsAllTimeDefined z₀ c x := Iff.rfl

/-- Divergent-to-infinity exponent locus
$\mathcal{D}_\infty(z_0, c) := \{x \in \mathcal{W}(z_0, c) :
\lVert z_n(x) \rVert \to +\infty \text{ as } n \to \infty\}$. -/
@[expose] def divergentExponentSet (z₀ c : ℂ) : Set ℂ :=
  {x : ℂ | IsAllTimeDefined z₀ c x ∧
    Tendsto (fun n : ℕ ↦ ‖orbitSeq z₀ c x n‖) atTop atTop}

/-- Definitional unfolding of `divergentExponentSet`. -/
theorem divergentExponentSet_def (z₀ c : ℂ) :
    divergentExponentSet z₀ c =
      {x : ℂ | IsAllTimeDefined z₀ c x ∧
        Tendsto (fun n : ℕ ↦ ‖orbitSeq z₀ c x n‖) atTop atTop} := rfl

/-- Membership characterization for `divergentExponentSet`. -/
@[simp]
theorem mem_divergentExponentSet_iff {z₀ c x : ℂ} :
    x ∈ divergentExponentSet z₀ c ↔
      IsAllTimeDefined z₀ c x ∧ Tendsto (fun n : ℕ ↦ ‖orbitSeq z₀ c x n‖) atTop atTop :=
  Iff.rfl

/-- The Exponent Set $E(z_0, c)$ is contained in $\mathcal{W}(z_0, c)$. -/
theorem exponentSet_subset_wellDefinedExponentSet (z₀ c : ℂ) :
    exponentSet z₀ c ⊆ wellDefinedExponentSet z₀ c :=
  fun _ hx ↦ (mem_exponentSet_iff.mp hx).1

/-- The divergent locus $\mathcal{D}_\infty(z_0, c)$ is contained in $\mathcal{W}(z_0, c)$. -/
theorem divergentExponentSet_subset_wellDefinedExponentSet (z₀ c : ℂ) :
    divergentExponentSet z₀ c ⊆ wellDefinedExponentSet z₀ c :=
  fun _ hx ↦ (mem_divergentExponentSet_iff.mp hx).1

/-- The Exponent Set $E(z_0, c)$ and the divergent locus $\mathcal{D}_\infty(z_0, c)$ are
disjoint. -/
theorem disjoint_exponentSet_divergentExponentSet (z₀ c : ℂ) :
    Disjoint (exponentSet z₀ c) (divergentExponentSet z₀ c) := by
  rw [Set.disjoint_left]
  intro x hbdd hdiv
  obtain ⟨B, hB⟩ := isBoundedOrbit_iff_exists_le.mp (mem_exponentSet_iff.mp hbdd).2
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    ((tendsto_atTop.mp (mem_divergentExponentSet_iff.mp hdiv).2) (B + 1))
  linarith [hn n le_rfl, hB n]

/-- **Conjecture 5.1 (Local Additive Persistence of Escape-Radius Failure)**: there exists
$\delta > 0$ such that for every $c \in \mathbb{C}$ with $\lVert c \rVert < \delta$, the
Exponent Set $E(i, c)$ admits no finite universal escape radius. -/
@[expose] def BroadNoUniversalEscapeConjecture : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℂ, ‖c‖ < δ →
    ∀ r : ℝ, 0 < r → ∃ x ∈ exponentSet Complex.I c, ∃ n : ℕ, r < ‖orbitSeq Complex.I c x n‖

/-- Definitional unfolding of `BroadNoUniversalEscapeConjecture`. -/
theorem broadNoUniversalEscapeConjecture_def :
    BroadNoUniversalEscapeConjecture =
      (∃ δ : ℝ, 0 < δ ∧ ∀ c : ℂ, ‖c‖ < δ →
        ∀ r : ℝ, 0 < r → ∃ x ∈ exponentSet Complex.I c, ∃ n : ℕ,
          r < ‖orbitSeq Complex.I c x n‖) := rfl

/-- Conjecture 5.1 specializes at $c = 0$ to Theorem 3.1 for $z_0 = i$. -/
theorem BroadNoUniversalEscapeConjecture.not_exists_radius_I_zero
    (h : BroadNoUniversalEscapeConjecture) :
    ¬ ∃ r : ℝ, IsUniversalEscapeRadius Complex.I 0 r := by
  obtain ⟨δ, hδ, hc⟩ := h
  exact not_exists_isUniversalEscapeRadius_of_forall_excursion
    (hc 0 (by simpa using hδ))

/-- **Conjecture 5.2 (Divergently Accessible Boundary Continuum)**: for $z_0 = c = 1 / 2$, there
exists a compact connected set $\Gamma \subset \partial E(1/2, 1/2)$ containing at least two
points such that every point of $\Gamma$ is accumulated by distinct elements of
$\mathcal{D}_\infty(1/2, 1/2)$. -/
@[expose] def DivergentlyAccessibleBoundaryContinuumConjecture : Prop :=
  ∃ Γ : Set ℂ, IsCompact Γ ∧ IsConnected Γ ∧ Γ ⊆ frontier (exponentSet (1 / 2) (1 / 2)) ∧
    Γ.Nontrivial ∧ ∀ x ∈ Γ, ∀ δ : ℝ, 0 < δ →
      ∃ y ∈ divergentExponentSet (1 / 2) (1 / 2), 0 < ‖y - x‖ ∧ ‖y - x‖ < δ

/-- Definitional unfolding of `DivergentlyAccessibleBoundaryContinuumConjecture`. -/
theorem divergentlyAccessibleBoundaryContinuumConjecture_def :
    DivergentlyAccessibleBoundaryContinuumConjecture =
      (∃ Γ : Set ℂ, IsCompact Γ ∧ IsConnected Γ ∧ Γ ⊆ frontier (exponentSet (1 / 2) (1 / 2)) ∧
        Γ.Nontrivial ∧ ∀ x ∈ Γ, ∀ δ : ℝ, 0 < δ →
          ∃ y ∈ divergentExponentSet (1 / 2) (1 / 2), 0 < ‖y - x‖ ∧ ‖y - x‖ < δ) := rfl

/-- **Conjecture 5.3 (Multi-Regime Boundary Point)**: for $z_0 = c = 1 / 2$ and strict threshold
$R = 5$, there exist $x_* \in \partial E(1/2, 1/2)$ and sequences $b_k, q_k, d_k \to x_*$
distinct from $x_*$ such that $b_k \in E(1/2, 1/2)$, $q_k, d_k \in \mathcal{D}_\infty(1/2, 1/2)$,
$T_5(q_k) \le 5$, and $T_5(d_k) \to +\infty$. -/
@[expose] def MultiRegimeBoundaryPointConjecture : Prop :=
  ∃ xstar ∈ frontier (exponentSet (1 / 2) (1 / 2)),
    ∃ b q d : ℕ → ℂ,
      Tendsto b atTop (𝓝 xstar) ∧ Tendsto q atTop (𝓝 xstar) ∧ Tendsto d atTop (𝓝 xstar) ∧
      (∀ k : ℕ, b k ≠ xstar ∧ q k ≠ xstar ∧ d k ≠ xstar) ∧
      (∀ k : ℕ, b k ∈ exponentSet (1 / 2) (1 / 2)) ∧
      (∀ k : ℕ, q k ∈ divergentExponentSet (1 / 2) (1 / 2)) ∧
      (∀ k : ℕ, d k ∈ divergentExponentSet (1 / 2) (1 / 2)) ∧
      (∀ k : ℕ, escapeTime (1 / 2) (1 / 2) 5 (q k) ≤ 5) ∧
      Tendsto (fun k : ℕ ↦ escapeTime (1 / 2) (1 / 2) 5 (d k)) atTop (𝓝 ⊤)

/-- Definitional unfolding of `MultiRegimeBoundaryPointConjecture`. -/
theorem multiRegimeBoundaryPointConjecture_def :
    MultiRegimeBoundaryPointConjecture =
      (∃ xstar ∈ frontier (exponentSet (1 / 2) (1 / 2)),
        ∃ b q d : ℕ → ℂ,
          Tendsto b atTop (𝓝 xstar) ∧ Tendsto q atTop (𝓝 xstar) ∧ Tendsto d atTop (𝓝 xstar) ∧
          (∀ k : ℕ, b k ≠ xstar ∧ q k ≠ xstar ∧ d k ≠ xstar) ∧
          (∀ k : ℕ, b k ∈ exponentSet (1 / 2) (1 / 2)) ∧
          (∀ k : ℕ, q k ∈ divergentExponentSet (1 / 2) (1 / 2)) ∧
          (∀ k : ℕ, d k ∈ divergentExponentSet (1 / 2) (1 / 2)) ∧
          (∀ k : ℕ, escapeTime (1 / 2) (1 / 2) 5 (q k) ≤ 5) ∧
          Tendsto (fun k : ℕ ↦ escapeTime (1 / 2) (1 / 2) 5 (d k)) atTop (𝓝 ⊤)) := rfl

/-- **Conjecture 5.4 (Additive Branch-Cut-Anchored Vertical Asymmetry)**: there exist
$z_0, c \in \mathbb{C}$ with $c \ne 0$, $x_* \in E(z_0, c) \cap \partial E(z_0, c)$, an index
$m \ge 1$, a sign $\sigma \in \{-1, 1\}$, and $\varepsilon_0 > 0$ such that
$z_m(x_*) \in (-\infty, 0)$, $x_* + \sigma i \varepsilon \in E(z_0, c)$, and
$x_* - \sigma i \varepsilon \in \mathcal{D}_\infty(z_0, c)$ for all
$0 < \varepsilon < \varepsilon_0$. -/
@[expose] def AdditiveBranchCutVerticalAsymmetryConjecture : Prop :=
  ∃ z₀ c xstar : ℂ, c ≠ 0 ∧
    xstar ∈ exponentSet z₀ c ∩ frontier (exponentSet z₀ c) ∧
    ∃ m : ℕ, 1 ≤ m ∧
      (∃ t : ℝ, t < 0 ∧ orbitSeq z₀ c xstar m = (t : ℂ)) ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∀ ε : ℝ, 0 < ε → ε < ε₀ →
            xstar + ((σ * ε : ℝ) : ℂ) * Complex.I ∈ exponentSet z₀ c ∧
            xstar - ((σ * ε : ℝ) : ℂ) * Complex.I ∈ divergentExponentSet z₀ c

/-- Definitional unfolding of `AdditiveBranchCutVerticalAsymmetryConjecture`. -/
theorem additiveBranchCutVerticalAsymmetryConjecture_def :
    AdditiveBranchCutVerticalAsymmetryConjecture =
      (∃ z₀ c xstar : ℂ, c ≠ 0 ∧
        xstar ∈ exponentSet z₀ c ∩ frontier (exponentSet z₀ c) ∧
        ∃ m : ℕ, 1 ≤ m ∧
          (∃ t : ℝ, t < 0 ∧ orbitSeq z₀ c xstar m = (t : ℂ)) ∧
          ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
            ∃ ε₀ : ℝ, 0 < ε₀ ∧
              ∀ ε : ℝ, 0 < ε → ε < ε₀ →
                xstar + ((σ * ε : ℝ) : ℂ) * Complex.I ∈ exponentSet z₀ c ∧
                xstar - ((σ * ε : ℝ) : ℂ) * Complex.I ∈ divergentExponentSet z₀ c) := rfl

end OpenConjectures

end Papers.arxiv_2608_07560
