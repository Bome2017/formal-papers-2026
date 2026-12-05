module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, William Kyle Barker, "The
   traveling wave solutions of the 1D hyperbolic Keller-Segel equations", arXiv:2608.12226,
   https://arxiv.org/abs/2608.12226. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12226.Defs
public import Papers.arxiv_2608_12226.NonVacuumContinuity
public import Papers.arxiv_2608_12226.NonVacuumWaves
public import Papers.arxiv_2608_12226.Stationary
public import Papers.arxiv_2608_12226.VacuumJumps
public import Papers.arxiv_2608_12226.VacuumLeftGoing
public import Papers.arxiv_2608_12226.VacuumRightGoing
public import Papers.arxiv_2608_12226.VacuumRightGoingJump
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Main Theorems and Saturated Far-Field Symmetry

Assembly of Theorem 1.2 (`thm:tvl-sol`), Remark 1.3 (`remark:thm`), and Section 5.1
(`subsec:saturation-far-field`) of Liu and Barker (`arXiv:2608.12226`), together with concrete
intended-domain non-vacuity checks verifying that all main theorem hypotheses are jointly
inhabited by genuine non-trivial traveling-wave profiles. All results are proved under standard
Lean axioms.

## Main declarations

- `remark_saturated_far_field_equivalence`: exact equivalence between saturated
  ($\sigma_\infty = 1$) and vacuum ($\sigma_\infty = 0$) entropy traveling waves via
  $(\eta, Q) = (1 - \sigma, 1 - S)$ (Remark 1.3 and Section 5.1).
- `remark_saturated_stationary_solutions`, `remark_saturated_traveling_waves`: explicit
  non-trivial stationary, continuous traveling, and single-jump traveling waves with saturated
  left far field $\sigma_\infty = 1$.
- `thm_traveling_wave_vacuum`: Theorem 1.2, item 1 (vacuum far field $\sigma_\infty = 0$, both
  continuous and single-jump profiles for $c > 0$ and $c < 0$, plus jump exclusion laws).
- `thm_traveling_wave_nonvacuum`: Theorem 1.2, item 2 (non-vacuum far field
  $\sigma_\infty \in (0, 1)$, forced global continuity for any finite-jump entropy traveling wave
  and existence of all four continuous families `++`, `+-`, `-+`, `--`).
- `thm_traveling_wave_solutions`: full Theorem 1.2 (`thm:tvl-sol`), establishing non-trivial
  entropy traveling waves for every wave speed $c \in \mathbb{R}$ and every far-field state
  $\sigma_\infty \in [0, 1]$ together with the classical space-time HKS PDE away from jump lines.
- `nonvacuity_witness_stationary_vacuum`, `nonvacuity_witness_stationary_nonvacuum`,
  `nonvacuity_witness_vacuum_traveling`, `nonvacuity_witness_nonvacuum_four_families`: concrete
  intended-domain witnesses.

## Source correspondence

- `main.tex` (`arXiv:2608.12226`), Section 1.3 (Theorem 1.2 `thm:tvl-sol`, Remark 1.3
  `remark:thm`) and Section 5.1 (`subsec:saturation-far-field`).
-/

@[expose] public section

namespace Papers.arxiv_2608_12226

open Filter Set Topology

/-! ### Remark 1.3 & Section 5.1: Saturated far-field equivalence ($\sigma_\infty = 1$) -/

private lemma complementProfile_involutive (σ S : ℝ → ℝ) :
    complementProfile (complementProfile σ S).1 (complementProfile σ S).2 = (σ, S) := by
  ext ξ <;> simp [complementProfile_fst, complementProfile_snd]

/-- Remark 1.3 (`remark:thm`) & Section 5.1 (`subsec:saturation-far-field`): for every wave speed
$c \in \mathbb{R}$ and jump set $J \subseteq \mathbb{R}$, a pair $(\sigma, S)$ is an entropy
traveling wave with saturated left far field $\sigma_\infty = 1$ if and only if the complement
pair $(\eta, Q) = (1 - \sigma, 1 - S)$ is an entropy traveling wave with vacuum left far field
$\sigma_\infty = 0$. -/
theorem remark_saturated_far_field_equivalence (c : ℝ) (J : Set ℝ) (σ S : ℝ → ℝ) :
    (IsEntropyTravelingWave c J σ S ∧ IsLeftFarField 1 σ S) ↔
      (IsEntropyTravelingWave c J (complementProfile σ S).1 (complementProfile σ S).2 ∧
        IsLeftFarField 0 (complementProfile σ S).1 (complementProfile σ S).2) := by
  constructor
  · rintro ⟨htw, hff⟩
    exact ⟨htw.complement, by simpa using hff.complement htw.2.1⟩
  · rintro ⟨htw', hff'⟩
    have htw := htw'.complement
    have hff := hff'.complement htw'.2.1
    rw [complementProfile_involutive] at htw hff
    simpa using And.intro htw hff

/-- Remark 1.3 for stationary solutions: for every $x_0 \in \mathbb{R}$ and $A_0 \ge 0$, applying
$(\eta, Q) = (1 - \sigma, 1 - S)$ to the vacuum stationary family produces a non-trivial entropy
stationary wave with saturated left far field $\sigma_\infty = 1$ jumping from $\sigma = 1$ on
$(-\infty, x_0]$ to $\sigma = 0$ on $(x_0, \infty)$. -/
theorem remark_saturated_stationary_solutions (x₀ : ℝ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) :
    ∃ σ_s S_s : ℝ → ℝ,
      IsEntropyTravelingWave 0 {x₀} σ_s S_s ∧ IsLeftFarField 1 σ_s S_s ∧
      IsOneSidedTravelingSemiWave 0 1 {x₀} σ_s S_s ∧
      (∀ x ≤ x₀, σ_s x = 1 ∧ S_s x = 1 - A₀ * Real.exp x) ∧
      (∀ x > x₀, σ_s x = 0) ∧ (∃ x, σ_s x ≠ 1) := by
  obtain ⟨_, _, htw, hff, _, _, _, _, hle, hgt⟩ := thm_stationary_solutions_vacuum x₀ hA₀
  let σ_s := (complementProfile (vacuumStationarySigma x₀) (vacuumStationaryS x₀ A₀)).1
  let S_s := (complementProfile (vacuumStationarySigma x₀) (vacuumStationaryS x₀ A₀)).2
  have htw' : IsEntropyTravelingWave 0 {x₀} σ_s S_s := htw.complement
  have hff' : IsLeftFarField 1 σ_s S_s := by
    simpa using hff.complement htw.2.1
  refine ⟨σ_s, S_s, htw', hff', ⟨⟨zero_le_one, le_rfl⟩, htw', Or.inl hff'⟩,
    fun x hx ↦ ?_, fun x hx ↦ ?_, ⟨x₀ + 1, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hle x hx
    simp [σ_s, S_s, h1, h2]
  · obtain ⟨h1, _⟩ := hgt x hx
    simp [σ_s, h1]
  · simp [σ_s]

/-- Remark 1.3 for traveling waves ($c \ne 0$): for every nonzero wave speed $c \ne 0$, applying
$(\eta, Q) = (1 - \sigma, 1 - S)$ to the vacuum far-field traveling waves yields both a
non-trivial continuous entropy traveling wave and a non-trivial single-jump entropy traveling
wave with saturated left far field $\sigma_\infty = 1$. -/
theorem remark_saturated_traveling_waves {c : ℝ} (hc : c ≠ 0) :
    (∃ σ_c S_c : ℝ → ℝ,
      Continuous σ_c ∧ IsEntropyTravelingWave c {0} σ_c S_c ∧ IsLeftFarField 1 σ_c S_c ∧
      IsOneSidedTravelingSemiWave c 1 {0} σ_c S_c ∧ (∃ ξ, σ_c ξ ≠ 1)) ∧
    (∃ J : Set ℝ, J.Finite ∧ ∃ ξ_j : ℝ, ∃ σ_c S_c : ℝ → ℝ,
      IsEntropyTravelingWave c J σ_c S_c ∧ IsLeftFarField 1 σ_c S_c ∧
      IsOneSidedTravelingSemiWave c 1 J σ_c S_c ∧
      ¬ ContinuousAt σ_c ξ_j ∧ (∀ ξ ≠ ξ_j, ContinuousAt σ_c ξ) ∧ (∃ ξ, σ_c ξ ≠ 1)) := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · obtain ⟨σ_c, S_c, hcont, _, htw, hff, _, _, _, _, hact, _, _, _⟩ :=
      prop_leftGoing_continuous_tw hneg
    obtain ⟨σ_j, S_j, htw_j, hff_j, _, _, _, _, _, _, hσ1_pos, _, _, _, hnot, hcont_ne,
        _, _, _, _, _, _⟩ := prop_leftGoing_jump_tw hneg (zero_lt_one : (0 : ℝ) < 1)
    refine ⟨⟨(complementProfile σ_c S_c).1, (complementProfile σ_c S_c).2,
        continuous_const.sub hcont, htw.complement, by simpa using hff.complement htw.2.1,
        ⟨⟨zero_le_one, le_rfl⟩, htw.complement, Or.inl (by simpa using hff.complement htw.2.1)⟩,
        ⟨1, by simp; linarith [(hact 1 zero_lt_one).2.2.2.2.1]⟩⟩,
      ⟨{0, 1}, (finite_singleton 1).insert 0, 1, (complementProfile σ_j S_j).1,
        (complementProfile σ_j S_j).2, htw_j.complement, by simpa using hff_j.complement htw_j.2.1,
        ⟨⟨zero_le_one, le_rfl⟩, htw_j.complement,
          Or.inl (by simpa using hff_j.complement htw_j.2.1)⟩,
        fun hct ↦ hnot (by
          have hsub : ContinuousAt (fun ξ ↦ 1 - (1 - σ_j ξ)) 1 := continuousAt_const.sub hct
          simpa only [sub_sub_cancel] using hsub),
        fun ξ hne ↦ continuousAt_const.sub (hcont_ne ξ hne),
        ⟨1, by simp; linarith⟩⟩⟩
  · obtain ⟨σ_c, S_c, hcont, _, htw, hff, _, _, _, _, hact, _, _, _⟩ :=
      prop_rightGoing_continuous_tw hpos
    obtain ⟨σ_j, S_j, _, htw_j, hff_j, _, _, _, _, _, _, _, _, hnot, hcont_ne, _, hact_j, _, _,
        _⟩ := prop_rightGoing_jump_tw hpos (show c < c + 1 by linarith)
    refine ⟨⟨(complementProfile σ_c S_c).1, (complementProfile σ_c S_c).2,
        continuous_const.sub hcont, htw.complement, by simpa using hff.complement htw.2.1,
        ⟨⟨zero_le_one, le_rfl⟩, htw.complement, Or.inl (by simpa using hff.complement htw.2.1)⟩,
        ⟨1, by simp; linarith [(hact 1 zero_lt_one).2.2.2.2.1]⟩⟩,
      ⟨{0}, finite_singleton 0, 0, (complementProfile σ_j S_j).1, (complementProfile σ_j S_j).2,
        htw_j.complement, by simpa using hff_j.complement htw_j.2.1,
        ⟨⟨zero_le_one, le_rfl⟩, htw_j.complement,
          Or.inl (by simpa using hff_j.complement htw_j.2.1)⟩,
        fun hct ↦ hnot (by
          have hsub : ContinuousAt (fun ξ ↦ 1 - (1 - σ_j ξ)) 0 := continuousAt_const.sub hct
          simpa only [sub_sub_cancel] using hsub),
        fun ξ hne ↦ continuousAt_const.sub (hcont_ne ξ hne),
        ⟨1, by simp; linarith [(hact_j 1 zero_lt_one).2.2.2.2.1]⟩⟩⟩

/-! ### Theorem 1.2 (`thm:tvl-sol`): Complete traveling-wave existence and classification -/

/-- Theorem 1.2 (`thm:tvl-sol`), item 1 (vacuum far field $\sigma_\infty = 0$) under the
distributional entropy inequality `(2.4)`:
- For every right-going speed $c > 0$, there exist both a non-trivial continuous entropy traveling
  wave (Proposition `prop:tw-cnt`) and, for every $A > c$, a single-jump entropy traveling wave
  with unique discontinuity at $0$ (repaired Proposition `prop:rg-jump-tw`), and every finite-jump
  right-going vacuum traveling wave has at most one point of discontinuity.
- For every left-going speed $c < 0$, there exist both a non-trivial continuous entropy traveling
  wave (Proposition `prop:lg-cnt-tw`) and, for every $\xi_0 < \xi_1$, a single-jump entropy
  traveling wave with unique discontinuity at $\xi_1$ (repaired Proposition `prop:lg-jump-tw`),
  and every finite-jump left-going vacuum traveling wave has at most one point of discontinuity. -/
theorem thm_traveling_wave_vacuum :
    (∀ c > 0,
      (∃ σ_c S_c : ℝ → ℝ,
        Continuous σ_c ∧ IsEntropyTravelingWave c {0} σ_c S_c ∧ IsLeftFarField 0 σ_c S_c ∧
        IsOneSidedTravelingSemiWave c 0 {0} σ_c S_c ∧ (∃ ξ, σ_c ξ ≠ 0)) ∧
      (∀ A > c, ∃ σ_c S_c : ℝ → ℝ,
        IsEntropyTravelingWave c {0} σ_c S_c ∧ IsLeftFarField 0 σ_c S_c ∧
        IsOneSidedTravelingSemiWave c 0 {0} σ_c S_c ∧
        ¬ ContinuousAt σ_c 0 ∧ (∀ ξ ≠ 0, ContinuousAt σ_c ξ) ∧ (∃ ξ, σ_c ξ ≠ 0)) ∧
      (∀ {J : Set ℝ} {σ S : ℝ → ℝ}, IsEntropyTravelingWave c J σ S → J.Finite →
        IsLeftFarField 0 σ S →
          ∀ {ξ₁ ξ₂ : ℝ}, ¬ ContinuousAt σ ξ₁ → ¬ ContinuousAt σ ξ₂ → ξ₁ = ξ₂)) ∧
    (∀ c < 0,
      (∃ σ_c S_c : ℝ → ℝ,
        Continuous σ_c ∧ IsEntropyTravelingWave c {0} σ_c S_c ∧ IsLeftFarField 0 σ_c S_c ∧
        IsOneSidedTravelingSemiWave c 0 {0} σ_c S_c ∧ (∃ ξ, σ_c ξ ≠ 0)) ∧
      (∀ ξ₀ ξ₁ : ℝ, ξ₀ < ξ₁ → ∃ σ_c S_c : ℝ → ℝ,
        IsEntropyTravelingWave c {ξ₀, ξ₁} σ_c S_c ∧ IsLeftFarField 0 σ_c S_c ∧
        IsOneSidedTravelingSemiWave c 0 {ξ₀, ξ₁} σ_c S_c ∧
        ¬ ContinuousAt σ_c ξ₁ ∧ (∀ ξ ≠ ξ₁, ContinuousAt σ_c ξ) ∧ (∃ ξ, σ_c ξ ≠ 0)) ∧
      (∀ {J : Set ℝ} {σ S : ℝ → ℝ}, IsEntropyTravelingWave c J σ S → J.Finite →
        IsLeftFarField 0 σ S →
          ∀ {ξ₁ ξ₂ : ℝ}, ¬ ContinuousAt σ ξ₁ → ¬ ContinuousAt σ ξ₂ → ξ₁ = ξ₂)) := by
  refine ⟨fun c hc ↦ ⟨?_, fun A hA ↦ ?_, fun {_ _ _} htw hJ hff {_ _} h1 h2 ↦
      at_most_one_jump_of_pos hc htw hJ hff h1 h2⟩,
    fun c hc ↦ ⟨?_, fun ξ₀ ξ₁ hξ ↦ ?_, fun {_ _ _} htw hJ hff {_ _} h1 h2 ↦
      at_most_one_jump_of_neg hc htw hJ hff h1 h2⟩⟩
  · obtain ⟨σ_c, S_c, hcont, _, htw, hff, hsemi, _, _, _, hact, _, _, _⟩ :=
      prop_rightGoing_continuous_tw hc
    exact ⟨σ_c, S_c, hcont, htw, hff, hsemi, ⟨1, (hact 1 zero_lt_one).2.2.2.2.1.ne'⟩⟩
  · obtain ⟨σ_c, S_c, _, htw, hff, hsemi, _, _, _, _, _, _, _, hnot, hcont_ne, _, hact,
        _, _, _⟩ := prop_rightGoing_jump_tw hc hA
    exact ⟨σ_c, S_c, htw, hff, hsemi, hnot, hcont_ne, ⟨1, (hact 1 zero_lt_one).2.2.2.2.1.ne'⟩⟩
  · obtain ⟨σ_c, S_c, hcont, _, htw, hff, hsemi, _, _, _, hact, _, _, _⟩ :=
      prop_leftGoing_continuous_tw hc
    exact ⟨σ_c, S_c, hcont, htw, hff, hsemi, ⟨1, (hact 1 zero_lt_one).2.2.2.2.1.ne'⟩⟩
  · obtain ⟨σ_c, S_c, htw, hff, hsemi, _, _, _, _, _, hσ1_pos, _, _, _, hnot, hcont_ne,
        _, _, _, _, _, _⟩ := prop_leftGoing_jump_tw hc hξ
    exact ⟨σ_c, S_c, htw, hff, hsemi, hnot, hcont_ne, ⟨ξ₁, hσ1_pos.ne'⟩⟩

/-- Theorem 1.2 (`thm:tvl-sol`), item 2 (non-vacuum far field $\sigma_\infty \in (0, 1)$,
$c \ne 0$):
- Every finite-jump entropy traveling wave with left far field $\sigma_\infty$ is globally
  continuous and obeys the trichotomy of Proposition `prop:tw-nv-cnt`.
- For every $c \ne 0$ and $\sigma_\infty \in (0, 1)$, both non-trivial continuous families exist:
  one strictly above $\sigma_\infty$ (`prop:tw++` for $c > 0$, `prop:tw+-` for $c < 0$) and one
  strictly below $\sigma_\infty$ (`prop:tw-+` for $c > 0$, `prop:tw--` for $c < 0$). -/
theorem thm_traveling_wave_nonvacuum {c σ_inf : ℝ} (hc : c ≠ 0)
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) :
    (∀ {J : Set ℝ} {σ S : ℝ → ℝ}, IsEntropyTravelingWave c J σ S → J.Finite →
      IsLeftFarField σ_inf σ S →
        Continuous σ ∧
          ((∀ ξ, σ_inf < σ ξ ∧ 0 < c * deriv S ξ) ∨
           (∀ ξ, σ ξ < σ_inf ∧ c * deriv S ξ < 0) ∨
           (∀ ξ, σ ξ = σ_inf ∧ S ξ = σ_inf))) ∧
    (∃ σ_c S_c : ℝ → ℝ,
      Continuous σ_c ∧ IsEntropyTravelingWave c ∅ σ_c S_c ∧ IsLeftFarField σ_inf σ_c S_c ∧
      IsOneSidedTravelingSemiWave c σ_inf ∅ σ_c S_c ∧
      (∀ ξ, σ_inf < σ_c ξ ∧ σ_c ξ < 1) ∧ Tendsto σ_c atTop (𝓝 1)) ∧
    (∃ σ_c S_c : ℝ → ℝ,
      Continuous σ_c ∧ IsEntropyTravelingWave c ∅ σ_c S_c ∧ IsLeftFarField σ_inf σ_c S_c ∧
      IsOneSidedTravelingSemiWave c σ_inf ∅ σ_c S_c ∧
      (∀ ξ, 0 < σ_c ξ ∧ σ_c ξ < σ_inf) ∧ Tendsto σ_c atTop (𝓝 0)) := by
  refine ⟨fun htw hJ hff ↦ prop_tw_nv_cnt hσ_inf hc htw hJ hff, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hc with hneg | hpos
    · obtain ⟨_, _, σ_c, S_c, _, _, _, _, _, _, _, _, _, _, _, hrange, hcont, _, htw, hff,
          hsemi, htop⟩ := prop_tw_pos_neg hneg hσ_inf (by norm_num : (-1 : ℝ) < 0)
      exact ⟨σ_c, S_c, hcont, htw, hff, hsemi, hrange, htop⟩
    · obtain ⟨_, _, σ_c, S_c, _, _, _, _, _, _, _, _, _, _, _, hrange, hcont, _, htw, hff,
          hsemi, htop⟩ := prop_tw_pos_pos hpos hσ_inf zero_lt_one
      exact ⟨σ_c, S_c, hcont, htw, hff, hsemi, hrange, htop⟩
  · rcases lt_or_gt_of_ne hc with hneg | hpos
    · obtain ⟨_, _, σ_c, S_c, _, _, _, _, _, _, _, _, _, _, _, hrange, hcont, _, htw, hff,
          hsemi, htop⟩ := prop_tw_neg_neg hneg hσ_inf zero_lt_one
      exact ⟨σ_c, S_c, hcont, htw, hff, hsemi, hrange, htop⟩
    · obtain ⟨_, _, σ_c, S_c, _, _, _, _, _, _, _, _, _, _, _, hrange, hcont, _, htw, hff,
          hsemi, htop⟩ := prop_tw_neg_pos hpos hσ_inf (by norm_num : (-1 : ℝ) < 0)
      exact ⟨σ_c, S_c, hcont, htw, hff, hsemi, hrange, htop⟩

/-- **Theorem 1.2 (`thm:tvl-sol`)**: for every wave speed $c \in \mathbb{R}$ and every one-sided
far-field state $\sigma_\infty \in [0, 1]$ (vacuum $\sigma_\infty = 0$, interior non-vacuum
$\sigma_\infty \in (0, 1)$, or saturated $\sigma_\infty = 1$), there exists a non-trivial
entropy-admissible traveling-wave solution $(\sigma(t, x), S(t, x)) =
(\sigma_c(x - ct), S_c(x - ct))$ to the 1D hyperbolic Keller–Segel system with a finite jump set
$J$ satisfying `IsClassicalHKS` off $\{ (t, x) \mid x - ct \in J \}$. In addition:
1. For $\sigma_\infty = 0$ and $c \ne 0$, both continuous and single-jump profiles exist, and
   every finite-jump entropy traveling wave has at most one discontinuity.
2. For $\sigma_\infty \in (0, 1)$ and $c \ne 0$, every finite-jump traveling wave is continuous
   and both upper ($\sigma_c > \sigma_\infty$) and lower ($\sigma_c < \sigma_\infty$) families
   exist. -/
theorem thm_traveling_wave_solutions :
    (∀ (c : ℝ) (σ_inf : ℝ), σ_inf ∈ Icc (0 : ℝ) 1 →
      ∃ (J : Set ℝ) (σ_c S_c : ℝ → ℝ),
        J.Finite ∧ IsEntropyTravelingWave c J σ_c S_c ∧ IsLeftFarField σ_inf σ_c S_c ∧
        IsOneSidedTravelingSemiWave c σ_inf J σ_c S_c ∧ (∃ ξ, σ_c ξ ≠ σ_inf) ∧
        ∀ t x : ℝ, x - c * t ∉ J →
          IsClassicalHKS (travelingWaveDensity c σ_c) (travelingWavePotential c S_c) t x) ∧
    (∀ c > 0,
      (∃ σ_c S_c : ℝ → ℝ,
        Continuous σ_c ∧ IsEntropyTravelingWave c {0} σ_c S_c ∧ IsLeftFarField 0 σ_c S_c ∧
        (∃ ξ, σ_c ξ ≠ 0)) ∧
      (∀ A > c, ∃ σ_c S_c : ℝ → ℝ,
        IsEntropyTravelingWave c {0} σ_c S_c ∧ IsLeftFarField 0 σ_c S_c ∧
        ¬ ContinuousAt σ_c 0 ∧ (∀ ξ ≠ 0, ContinuousAt σ_c ξ) ∧ (∃ ξ, σ_c ξ ≠ 0)) ∧
      (∀ {J : Set ℝ} {σ S : ℝ → ℝ}, IsEntropyTravelingWave c J σ S → J.Finite →
        IsLeftFarField 0 σ S →
          ∀ {ξ₁ ξ₂ : ℝ}, ¬ ContinuousAt σ ξ₁ → ¬ ContinuousAt σ ξ₂ → ξ₁ = ξ₂)) ∧
    (∀ c < 0,
      (∃ σ_c S_c : ℝ → ℝ,
        Continuous σ_c ∧ IsEntropyTravelingWave c {0} σ_c S_c ∧ IsLeftFarField 0 σ_c S_c ∧
        (∃ ξ, σ_c ξ ≠ 0)) ∧
      (∀ ξ₀ ξ₁ : ℝ, ξ₀ < ξ₁ → ∃ σ_c S_c : ℝ → ℝ,
        IsEntropyTravelingWave c {ξ₀, ξ₁} σ_c S_c ∧ IsLeftFarField 0 σ_c S_c ∧
        ¬ ContinuousAt σ_c ξ₁ ∧ (∀ ξ ≠ ξ₁, ContinuousAt σ_c ξ) ∧ (∃ ξ, σ_c ξ ≠ 0)) ∧
      (∀ {J : Set ℝ} {σ S : ℝ → ℝ}, IsEntropyTravelingWave c J σ S → J.Finite →
        IsLeftFarField 0 σ S →
          ∀ {ξ₁ ξ₂ : ℝ}, ¬ ContinuousAt σ ξ₁ → ¬ ContinuousAt σ ξ₂ → ξ₁ = ξ₂)) ∧
    (∀ c ≠ 0, ∀ σ_inf ∈ Ioo (0 : ℝ) 1,
      (∀ {J : Set ℝ} {σ S : ℝ → ℝ}, IsEntropyTravelingWave c J σ S → J.Finite →
        IsLeftFarField σ_inf σ S → Continuous σ) ∧
      (∃ σ_c S_c : ℝ → ℝ,
        Continuous σ_c ∧ IsEntropyTravelingWave c ∅ σ_c S_c ∧ IsLeftFarField σ_inf σ_c S_c ∧
        ∀ ξ, σ_inf < σ_c ξ ∧ σ_c ξ < 1) ∧
      (∃ σ_c S_c : ℝ → ℝ,
        Continuous σ_c ∧ IsEntropyTravelingWave c ∅ σ_c S_c ∧ IsLeftFarField σ_inf σ_c S_c ∧
        ∀ ξ, 0 < σ_c ξ ∧ σ_c ξ < σ_inf)) := by
  refine ⟨fun c σ_inf hσ ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_, fun c hc σ_inf hσ ↦ ?_⟩
  · rcases eq_or_lt_of_le hσ.1 with rfl | hσ_pos
    · rcases lt_trichotomy c 0 with hneg | rfl | hpos
      · obtain ⟨σ_c, S_c, _, htw, hff, hsemi, hnt⟩ := (thm_traveling_wave_vacuum.2 c hneg).1
        exact ⟨{0}, σ_c, S_c, finite_singleton 0, htw, hff, hsemi, hnt,
          fun _ _ hnot ↦ htw.isClassicalHKS_spaceTime hnot⟩
      · obtain ⟨_, _, htw, hff, hsemi, _, _, _, _, hgt⟩ :=
          thm_stationary_solutions_vacuum 0 le_rfl
        exact ⟨{0}, vacuumStationarySigma 0, vacuumStationaryS 0 0, finite_singleton 0, htw, hff,
          hsemi, ⟨1, by rw [(hgt 1 zero_lt_one).1]; norm_num⟩,
          fun _ _ hnot ↦ htw.isClassicalHKS_spaceTime hnot⟩
      · obtain ⟨σ_c, S_c, _, htw, hff, hsemi, hnt⟩ := (thm_traveling_wave_vacuum.1 c hpos).1
        exact ⟨{0}, σ_c, S_c, finite_singleton 0, htw, hff, hsemi, hnt,
          fun _ _ hnot ↦ htw.isClassicalHKS_spaceTime hnot⟩
    · rcases eq_or_lt_of_le hσ.2 with rfl | hσ_lt
      · by_cases hc : c = 0
        · subst hc
          obtain ⟨σ_s, S_s, htw, hff, hsemi, _, _, hnt⟩ :=
            remark_saturated_stationary_solutions 0 le_rfl
          exact ⟨{0}, σ_s, S_s, finite_singleton 0, htw, hff, hsemi, hnt,
            fun _ _ hnot ↦ htw.isClassicalHKS_spaceTime hnot⟩
        · obtain ⟨⟨σ_c, S_c, _, htw, hff, hsemi, hnt⟩, _⟩ :=
            remark_saturated_traveling_waves hc
          exact ⟨{0}, σ_c, S_c, finite_singleton 0, htw, hff, hsemi, hnt,
            fun _ _ hnot ↦ htw.isClassicalHKS_spaceTime hnot⟩
      · by_cases hc : c = 0
        · subst hc
          obtain ⟨⟨_, _, htw, hff, hsemi, _, _, _, _, _, hgt⟩, _⟩ :=
            thm_stationary_solutions_nonvacuum ⟨hσ_pos, hσ_lt⟩ 0
          exact ⟨{0}, nonVacuumStationaryTypeISigma σ_inf 0, nonVacuumStationaryTypeIS σ_inf 0,
            finite_singleton 0, htw, hff, hsemi,
            ⟨1, by rw [(hgt 1 zero_lt_one).1]; exact hσ_pos.ne⟩,
            fun _ _ hnot ↦ htw.isClassicalHKS_spaceTime hnot⟩
        · obtain ⟨_, ⟨σ_c, S_c, _, htw, hff, hsemi, hrange, _⟩, _⟩ :=
            thm_traveling_wave_nonvacuum hc ⟨hσ_pos, hσ_lt⟩
          exact ⟨∅, σ_c, S_c, finite_empty, htw, hff, hsemi,
            ⟨0, (hrange 0).1.ne'⟩, fun _ _ hnot ↦ htw.isClassicalHKS_spaceTime hnot⟩
  · obtain ⟨⟨σ_c, S_c, hcont, htw, hff, _, hnt⟩, hjump, huniq⟩ := thm_traveling_wave_vacuum.1 c hc
    exact ⟨⟨σ_c, S_c, hcont, htw, hff, hnt⟩, fun A hA ↦ by
      obtain ⟨σ_j, S_j, htw_j, hff_j, _, hnot, hcn, hnt_j⟩ := hjump A hA
      exact ⟨σ_j, S_j, htw_j, hff_j, hnot, hcn, hnt_j⟩, huniq⟩
  · obtain ⟨⟨σ_c, S_c, hcont, htw, hff, _, hnt⟩, hjump, huniq⟩ := thm_traveling_wave_vacuum.2 c hc
    exact ⟨⟨σ_c, S_c, hcont, htw, hff, hnt⟩, fun ξ₀ ξ₁ hξ ↦ by
      obtain ⟨σ_j, S_j, htw_j, hff_j, _, hnot, hcn, hnt_j⟩ := hjump ξ₀ ξ₁ hξ
      exact ⟨σ_j, S_j, htw_j, hff_j, hnot, hcn, hnt_j⟩, huniq⟩
  · obtain ⟨hclass, ⟨σ₁, S₁, hc1, htw1, hff1, _, hr1, _⟩, ⟨σ₂, S₂, hc2, htw2, hff2, _, hr2, _⟩⟩ :=
      thm_traveling_wave_nonvacuum hc hσ
    exact ⟨fun htw hJ hff ↦ (hclass htw hJ hff).1, ⟨σ₁, S₁, hc1, htw1, hff1, hr1⟩,
      ⟨σ₂, S₂, hc2, htw2, hff2, hr2⟩⟩

/-! ### Intended-domain non-vacuity checks -/

/-- Concrete intended-domain witness for Theorem 1.1 (vacuum far field, $x_0 = 0, A_0 = 1$):
non-trivial stationary entropy wave jumping from $\sigma = 0$ to $\sigma = 1$ with $S(0) = 1$. -/
theorem nonvacuity_witness_stationary_vacuum :
    IsEntropyTravelingWave 0 {0} (vacuumStationarySigma 0) (vacuumStationaryS 0 1) ∧
      IsLeftFarField 0 (vacuumStationarySigma 0) (vacuumStationaryS 0 1) ∧
      vacuumStationarySigma 0 0 = 0 ∧ vacuumStationarySigma 0 1 = 1 ∧
      vacuumStationaryS 0 1 0 = 1 := by
  obtain ⟨_, _, htw, hff, _, _, _, _, hle, hgt⟩ :=
    thm_stationary_solutions_vacuum 0 (by norm_num : (0 : ℝ) ≤ 1)
  exact ⟨htw, hff, (hle 0 le_rfl).1, (hgt 1 zero_lt_one).1, by simp⟩

/-- Concrete intended-domain witness for Theorem 1.1 (non-vacuum far field $\sigma_\infty = 1/2$,
$x_0 = 0$): both Type I ($\sigma = 0$ on $x > 0$) and Type II ($\sigma = 1$ on $x > 0$)
stationary entropy waves exist and are distinct from the constant state $1/2$. -/
theorem nonvacuity_witness_stationary_nonvacuum :
    IsEntropyTravelingWave 0 {0} (nonVacuumStationaryTypeISigma (1 / 2) 0)
        (nonVacuumStationaryTypeIS (1 / 2) 0) ∧
      IsEntropyTravelingWave 0 {0} (nonVacuumStationaryTypeIISigma (1 / 2) 0)
        (nonVacuumStationaryTypeIIS (1 / 2) 0) ∧
      nonVacuumStationaryTypeISigma (1 / 2) 0 1 = 0 ∧
      nonVacuumStationaryTypeIISigma (1 / 2) 0 1 = 1 := by
  have hσ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨⟨_, _, htw1, _, _, _, _, _, _, _, hgt1⟩, ⟨_, _, htw2, _, _, _, _, _, _, _, hgt2⟩⟩ :=
    thm_stationary_solutions_nonvacuum hσ 0
  exact ⟨htw1, htw2, (hgt1 1 zero_lt_one).1, (hgt2 1 zero_lt_one).1⟩

/-- Concrete intended-domain witness for Theorem 1.2 (vacuum far field, $c = 1$ and $c = -1$):
non-trivial continuous and single-jump traveling waves in both propagation directions. -/
theorem nonvacuity_witness_vacuum_traveling :
    (∃ σ_c S_c : ℝ → ℝ,
      Continuous σ_c ∧ IsEntropyTravelingWave 1 {0} σ_c S_c ∧ IsLeftFarField 0 σ_c S_c ∧
      σ_c 0 = 0 ∧ 0 < σ_c 1 ∧ σ_c 1 < 1) ∧
    (∃ σ_c S_c : ℝ → ℝ,
      IsEntropyTravelingWave 1 {0} σ_c S_c ∧ IsLeftFarField 0 σ_c S_c ∧
      ¬ ContinuousAt σ_c 0 ∧ (∀ ξ ≠ 0, ContinuousAt σ_c ξ) ∧ 0 < σ_c 1 ∧ σ_c 1 < 1) ∧
    (∃ σ_c S_c : ℝ → ℝ,
      Continuous σ_c ∧ IsEntropyTravelingWave (-1) {0} σ_c S_c ∧ IsLeftFarField 0 σ_c S_c ∧
      σ_c 0 = 0 ∧ 0 < σ_c 1 ∧ σ_c 1 < 1) ∧
    (∃ σ_c S_c : ℝ → ℝ,
      IsEntropyTravelingWave (-1) {0, 1} σ_c S_c ∧ IsLeftFarField 0 σ_c S_c ∧
      ¬ ContinuousAt σ_c 1 ∧ (∀ ξ ≠ 1, ContinuousAt σ_c ξ) ∧ 0 < σ_c 1 ∧ σ_c 1 < 1) := by
  obtain ⟨σ₁, S₁, hc1, _, htw1, hff1, _, hle1, _, _, hgt1, _, _, _⟩ :=
    prop_rightGoing_continuous_tw zero_lt_one
  obtain ⟨σ₁j, S₁j, _, htw1j, hff1j, _, _, _, _, _, _, _, _, hnot1j, hcn1j, _, hgt1j, _, _, _⟩ :=
    prop_rightGoing_jump_tw zero_lt_one (by norm_num : (1 : ℝ) < 2)
  obtain ⟨σ₂, S₂, hc2, _, htw2, hff2, _, hle2, _, _, hgt2, _, _, _⟩ :=
    prop_leftGoing_continuous_tw (by norm_num : (-1 : ℝ) < 0)
  obtain ⟨σ₂j, S₂j, htw2j, hff2j, _, _, _, _, _, _, hσ2j_pos, hσ2j_lt, _, _, hnot2j, hcn2j,
      _, _, _, _, _, _⟩ := prop_leftGoing_jump_tw (by norm_num : (-1 : ℝ) < 0) zero_lt_one
  exact ⟨⟨σ₁, S₁, hc1, htw1, hff1, (hle1 0 le_rfl).1, (hgt1 1 zero_lt_one).2.2.2.2.1,
      (hgt1 1 zero_lt_one).2.2.2.2.2⟩,
    ⟨σ₁j, S₁j, htw1j, hff1j, hnot1j, hcn1j, (hgt1j 1 zero_lt_one).2.2.2.2.1,
      (hgt1j 1 zero_lt_one).2.2.2.2.2⟩,
    ⟨σ₂, S₂, hc2, htw2, hff2, (hle2 0 le_rfl).1, (hgt2 1 zero_lt_one).2.2.2.2.1,
      (hgt2 1 zero_lt_one).2.2.2.2.2⟩,
    ⟨σ₂j, S₂j, htw2j, hff2j, hnot2j, hcn2j, hσ2j_pos, hσ2j_lt⟩⟩

/-- Concrete intended-domain witness for Theorem 1.2 (non-vacuum far field $\sigma_\infty = 1/4$,
$c = \pm 1$): all four non-trivial continuous traveling-wave families (`++`, `+-`, `-+`, `--`) are
simultaneously inhabited and satisfy the space-time HKS PDE everywhere on $\mathbb{R}^2$. -/
theorem nonvacuity_witness_nonvacuum_four_families :
    (∃ σ_c S_c : ℝ → ℝ,
      IsEntropyTravelingWave 1 ∅ σ_c S_c ∧ IsLeftFarField (1 / 4) σ_c S_c ∧
      (∀ ξ, 1 / 4 < σ_c ξ ∧ σ_c ξ < 1) ∧
      ∀ t x, IsClassicalHKS (travelingWaveDensity 1 σ_c) (travelingWavePotential 1 S_c) t x) ∧
    (∃ σ_c S_c : ℝ → ℝ,
      IsEntropyTravelingWave (-1) ∅ σ_c S_c ∧ IsLeftFarField (1 / 4) σ_c S_c ∧
      (∀ ξ, 1 / 4 < σ_c ξ ∧ σ_c ξ < 1) ∧
      ∀ t x, IsClassicalHKS (travelingWaveDensity (-1) σ_c)
        (travelingWavePotential (-1) S_c) t x) ∧
    (∃ σ_c S_c : ℝ → ℝ,
      IsEntropyTravelingWave 1 ∅ σ_c S_c ∧ IsLeftFarField (1 / 4) σ_c S_c ∧
      (∀ ξ, 0 < σ_c ξ ∧ σ_c ξ < 1 / 4) ∧
      ∀ t x, IsClassicalHKS (travelingWaveDensity 1 σ_c) (travelingWavePotential 1 S_c) t x) ∧
    (∃ σ_c S_c : ℝ → ℝ,
      IsEntropyTravelingWave (-1) ∅ σ_c S_c ∧ IsLeftFarField (1 / 4) σ_c S_c ∧
      (∀ ξ, 0 < σ_c ξ ∧ σ_c ξ < 1 / 4) ∧
      ∀ t x, IsClassicalHKS (travelingWaveDensity (-1) σ_c)
        (travelingWavePotential (-1) S_c) t x) := by
  have hσ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨_, ⟨σpp, Spp, _, htwpp, hffpp, _, hrpp, _⟩, ⟨σmp, Smp, _, htwmp, hffmp, _, hrmp, _⟩⟩ :=
    thm_traveling_wave_nonvacuum (one_ne_zero : (1 : ℝ) ≠ 0) hσ
  obtain ⟨_, ⟨σpm, Spm, _, htwpm, hffpm, _, hrpm, _⟩, ⟨σmm, Smm, _, htwmm, hffmm, _, hrmm, _⟩⟩ :=
    thm_traveling_wave_nonvacuum (by norm_num : (-1 : ℝ) ≠ 0) hσ
  exact ⟨⟨σpp, Spp, htwpp, hffpp, hrpp, fun _ _ ↦ htwpp.isClassicalHKS_spaceTime (notMem_empty _)⟩,
    ⟨σpm, Spm, htwpm, hffpm, hrpm, fun _ _ ↦ htwpm.isClassicalHKS_spaceTime (notMem_empty _)⟩,
    ⟨σmp, Smp, htwmp, hffmp, hrmp, fun _ _ ↦ htwmp.isClassicalHKS_spaceTime (notMem_empty _)⟩,
    ⟨σmm, Smm, htwmm, hffmm, hrmm, fun _ _ ↦ htwmm.isClassicalHKS_spaceTime (notMem_empty _)⟩⟩

end Papers.arxiv_2608_12226
