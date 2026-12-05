module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Garg, "Equivalence of Finite- and
   Fixed-time Stability to Asymptotic Stability", arXiv:2603.22802,
   https://arxiv.org/abs/2603.22802. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22802.Preliminaries

import PaperLib.Analysis.ODE.NonlinearComparison
import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Dynamics.Flow.OfLipschitz
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Nonsmooth LaSalle Invariance Principles for FTS and FxTS (`arXiv:2603.22802`, Section III)

Formalization of Section III (`\label{sec: new results}`, lines 240–410) of Kunal Garg,
*"Equivalence of Finite- and Fixed-time Stability to Asymptotic Stability"* (`arXiv:2603.22802`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Strong invariance and largest invariant subset (line 246)**: `IsFilippovStronglyInvariant`,
  `isFilippovStronglyInvariant_iff_isStronglyInvariant_of_continuous`, and recalls of
  `largestInvariantSubset_subset`, `isStronglyInvariant_largestInvariantSubset`, and
  `subset_largestInvariantSubset_of_isStronglyInvariant` from
  `PaperLib.Analysis.ODE.NonsmoothLaSalle`.
- **Nonsmooth LaSalle invariance principle and corollaries**:
  Lemma 4 (`\label{lemma: LaSalle nonsmooth}`,
  `tendsto_largestInvariantSubset_of_compact_invariant`), Corollary 1
  (`\label{cor: immediate extension}`, `tendsto_largestInvariantSubset_of_compact_sublevel`),
  Corollary 2 (`\label{cor: local AS with DoA}`, `apply_zero_eq_zero_of_isLyapunovStable`,
  `isStronglyInvariant_domainOfAttraction`, `isAsymptoticallyStableOn_domainOfAttraction`,
  `tendsto_largestInvariantSubset_of_asymptoticallyStableOn`,
  `tendsto_largestInvariantSubset_of_domainOfAttraction`).
- **Theorem 2 and counterexample**:
  `exists_invariant_and_finiteTime_convergence_lasalle` and `counterexample_unnormalized_thm2`.
- **Theorem 3**:
  `exists_invariant_and_finiteTime_convergence_second_order_lasalle_sublevel` and
  `exists_invariant_and_finiteTime_convergence_second_order_lasalle`.

## Formalization notes

- In Theorem 2 (`\label{thm: FTS LaSalle}`, lines 275–292 of `main.tex`), the theorem statement
  omits $V(x) \ge 0$ (commented out on lines 279 and 294) and $V(x) = 0 \iff x \in M$ (commented out
  on line 281 and used on line 300); `counterexample_unnormalized_thm2` shows that without
  $V(x) \ge 0$ trajectories with $V(x(0)) > 0$ can converge to equilibria outside $M$.
- In Corollary 2 (`\label{cor: local AS with DoA}`, lines 261–263), strong invariance of
  `domainOfAttraction f` and equilibrium condition `f 0 = 0` are derived directly from
  `HasUniqueForwardSolutions f` and `IsLyapunovStable f`.
- In Theorem 3 (`\label{thm: FxTS LaSalle second order}`, line 396), forward uniqueness and
  $f(0) = 0$ follow `\eqref{eq: sys}` (Section II, line 168), with $f$ locally Lipschitz on
  $\mathbb{R}^n \setminus \{0\}$ and $\nabla V$ locally Lipschitz on $\mathbb{R}^n$ (without
  assuming Clarke regularity of $L_f V$).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2603_22802

/-! ### 1. Strong Invariance and Largest Invariant Subset -/

section StrongInvariance

/-- Filippov strong positive invariance: every forward Filippov solution starting in $S$ remains
in $S$ for all $t \ge 0$. -/
@[expose] def IsFilippovStronglyInvariant {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x₀ ∈ S, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
    IsFilippovSolution f x → x 0 = x₀ → ∀ t ≥ 0, x t ∈ S

/-- Definitional equality for `IsFilippovStronglyInvariant`. -/
theorem isFilippovStronglyInvariant_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsFilippovStronglyInvariant f S =
      (∀ x₀ ∈ S, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        IsFilippovSolution f x → x 0 = x₀ → ∀ t ≥ 0, x t ∈ S) := rfl

/-- For a continuous vector field `f`, Filippov strong invariance coincides with classical ODE
strong invariance. -/
theorem isFilippovStronglyInvariant_iff_isStronglyInvariant_of_continuous {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Continuous f)
    {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsFilippovStronglyInvariant f S ↔ IsStronglyInvariant f S := by
  simp only [IsFilippovStronglyInvariant, ODE.isStronglyInvariant_def,
    isFilippovSolution_iff_isOdeSolution_of_continuous hf]

/-- `largestInvariantSubset f A` is a subset of `A`. -/
theorem largestInvariantSubset_subset {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    largestInvariantSubset f A ⊆ A :=
  ODE.largestStronglyInvariantSubset_subset f A

/-- `largestInvariantSubset f A` is itself strongly invariant for `f`. -/
theorem isStronglyInvariant_largestInvariantSubset {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsStronglyInvariant f (largestInvariantSubset f A) :=
  ODE.isStronglyInvariant_largestStronglyInvariantSubset f A

/-- Any strongly invariant subset `S ⊆ A` is contained in `largestInvariantSubset f A`. -/
theorem subset_largestInvariantSubset_of_isStronglyInvariant {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {A S : Set (EuclideanSpace ℝ (Fin n))}
    (hSA : S ⊆ A) (hSinv : IsStronglyInvariant f S) :
    S ⊆ largestInvariantSubset f A :=
  ODE.subset_largestStronglyInvariantSubset_of_isStronglyInvariant hSA hSinv

end StrongInvariance

/-! ### 2. Nonsmooth LaSalle Invariance Principle (Lemma 4) and Corollaries 1 & 2 -/

section NonsmoothLaSalle

/-- **Lemma 4 (`\label{lemma: LaSalle nonsmooth}`, Cortés 2006, Theorem 3)**:
Let $V : \mathbb{R}^n \to \mathbb{R}$ be locally Lipschitz and Clarke regular, let
$S \subset \mathbb{R}^n$ be compact and strongly invariant for $\dot{x} = f(x)$ with
$\max \tilde{L}_f V(x) \le 0$ for all $x \in S$, and let $M = \{x \mid 0 \in \tilde{L}_f V(x)\}$.
Then every solution starting in $S$ converges to the largest strongly invariant subset contained in
$M \cap S$. -/
theorem tendsto_largestInvariantSubset_of_compact_invariant {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Continuous f)
    (huniq : HasUniqueForwardSolutions f)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsClarkeRegular V)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_comp : IsCompact S)
    (hS_inv : IsStronglyInvariant f S)
    (hV_dec : ∀ x ∈ S, ∀ a ∈ setValuedLieDeriv f V x, a ≤ 0)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsOdeSolution f x) (hx0 : x 0 ∈ S) :
    let M : Set (EuclideanSpace ℝ (Fin n)) := {y | (0 : ℝ) ∈ setValuedLieDeriv f V y}
    Filter.Tendsto (fun t ↦ Metric.infDist (x t) (largestInvariantSubset f (M ∩ S)))
      Filter.atTop (nhds 0) :=
  ODE.tendsto_largestStronglyInvariantSubset_of_compact_invariant hf huniq
    (fun y ↦ (hV y).1) (fun y ↦ (hV y).2) hS_comp hS_inv hV_dec hx hx0

private lemma isCompact_sublevel_of_nonneg {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_cont : Continuous V)
    (hV_comp : ∀ c ≥ 0, IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c}) (r : ℝ) :
    IsCompact {y : EuclideanSpace ℝ (Fin n) | V y ≤ r} :=
  (hV_comp (max 0 r) (le_max_left 0 _)).of_isClosed_subset
    (isClosed_le hV_cont continuous_const) fun _ hy ↦
      show V _ ≤ max 0 r from le_trans hy (le_max_right 0 _)

private lemma isStronglyInvariant_sublevel_of_setValuedLieDeriv_nonpos {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Continuous f)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsClarkeRegular V)
    (hV_dec : ∀ x, ∀ a ∈ setValuedLieDeriv f V x, a ≤ 0) (c : ℝ) :
    IsStronglyInvariant f {x : EuclideanSpace ℝ (Fin n) | V x ≤ c} := fun x₀ hx₀ x hx hx0 t ht ↦ by
  rcases eq_or_lt_of_le (ht : 0 ≤ t) with rfl | ht_pos
  · change V (x 0) ≤ c; rwa [hx0]
  obtain ⟨hac, hae⟩ := ac_and_ae_hasDerivAt_mem_setValuedLieDeriv hf
    ((isFilippovSolution_iff_isOdeSolution_of_continuous hf).mpr hx) hV
  obtain ⟨g, hg_int, hg_rep⟩ := hac t ht_pos
  have hae_g := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht_pos.le hg_int hg_rep
  have hae_nonpos : ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.Icc 0 t)), g r ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc] at hae_g ⊢
    rw [ae_restrict_iff' measurableSet_Ici] at hae
    filter_upwards [hae_g, hae] with r hr_g hr_dV hr_mem
    obtain ⟨dV, hdV, hmem, _⟩ := hr_dV hr_mem.1
    rw [(hr_g hr_mem).unique hdV]; exact hV_dec (x r) dV hmem
  have hint_nonpos : ∫ r in (0 : ℝ)..t, g r ≤ 0 := by
    have hnn := intervalIntegral.integral_nonneg_of_ae_restrict (μ := MeasureTheory.volume)
      ht_pos.le (hae_nonpos.mono fun _ h ↦ neg_nonneg.mpr h)
    rw [intervalIntegral.integral_neg] at hnn; linarith
  have hrep := hg_rep t ⟨ht_pos.le, le_rfl⟩
  dsimp only [Function.comp_apply] at hrep; change V (x t) ≤ c
  linarith [show V (x 0) ≤ c by rwa [hx0]]

/-- **Corollary 1 (`\label{cor: immediate extension}`, lines 255–257)**:
If $V : \mathbb{R}^n \to \mathbb{R}$ is locally Lipschitz and Clarke regular with compact sublevel
sets $\{x \mid V(x) \le c\}$ for $c \ge 0$, and $\max \tilde{L}_f V(x) \le 0$ everywhere, then
for every $x_0 \in \mathbb{R}^n$, the sublevel set $S = \{x \mid V(x) \le V(x_0)\}$ is compact and
strongly invariant and every solution starting at $x_0$ converges to the largest strongly invariant
subset of $M \cap S$. -/
theorem tendsto_largestInvariantSubset_of_compact_sublevel {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Continuous f)
    (huniq : HasUniqueForwardSolutions f)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsClarkeRegular V)
    (hV_comp : ∀ c ≥ 0, IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c})
    (hV_dec : ∀ x, ∀ a ∈ setValuedLieDeriv f V x, a ≤ 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    let M : Set (EuclideanSpace ℝ (Fin n)) := {y | (0 : ℝ) ∈ setValuedLieDeriv f V y}
    let S : Set (EuclideanSpace ℝ (Fin n)) := {y | V y ≤ V x₀}
    IsCompact S ∧ IsStronglyInvariant f S ∧ x₀ ∈ S ∧
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x → x 0 = x₀ →
        Filter.Tendsto (fun t ↦ Metric.infDist (x t) (largestInvariantSubset f (M ∩ S)))
          Filter.atTop (nhds 0) := by
  intro M S
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun y ↦ (hV y).1.continuousAt
  have hS_comp : IsCompact S := isCompact_sublevel_of_nonneg hV_cont hV_comp (V x₀)
  have hS_inv := isStronglyInvariant_sublevel_of_setValuedLieDeriv_nonpos hf hV hV_dec (V x₀)
  refine ⟨hS_comp, hS_inv, (le_rfl : V x₀ ≤ V x₀), fun x hx hx0 ↦
    tendsto_largestInvariantSubset_of_compact_invariant hf huniq hV hS_comp hS_inv
      (fun y _ ↦ hV_dec y) hx (by change V (x 0) ≤ V x₀; rw [hx0])⟩

/-- If `f` is continuous with unique forward solutions and `0` is Lyapunov stable, then `f 0 = 0`.
-/
theorem apply_zero_eq_zero_of_isLyapunovStable {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (huniq : HasUniqueForwardSolutions f) (hstab : IsLyapunovStable f) :
    f 0 = 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := flowOfUnique f huniq 0
  have hγ_ode : IsOdeSolution f γ := (flowOfUnique_spec huniq 0).1
  have hγ0 : γ 0 = 0 := (flowOfUnique_spec huniq 0).2
  have hγ_zero : ∀ t ≥ 0, γ t = 0 := fun t ht ↦ norm_eq_zero.mp <| le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨δ, hδ, hball⟩ := hstab ε hε
      simpa using (hball γ hγ_ode (by simpa [hγ0] using hδ) t ht).le)
    (norm_nonneg _)
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici 0 := fun _ h ↦ h.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one : (0 : ℝ) ≤ 1)
    (hγ_ode.continuousOn.mono hsub) (fun t ht ↦ hγ_ode.hasDerivAt ht.1)
    ((hf.comp_continuousOn (hγ_ode.continuousOn.mono hsub)).intervalIntegrable_of_Icc zero_le_one)
  have hint_eq : ∫ t in (0 : ℝ)..1, f (γ t) = ∫ _ in (0 : ℝ)..1, f 0 :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht; rw [hγ_zero t ht.1]
  rw [hint_eq, intervalIntegral.integral_const, sub_zero, one_smul, hγ_zero 1 zero_le_one, hγ0,
    sub_self] at hftc
  exact hftc

/-- Under forward uniqueness, `domainOfAttraction f` is strongly positively invariant. -/
theorem isStronglyInvariant_domainOfAttraction {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (huniq : HasUniqueForwardSolutions f) :
    IsStronglyInvariant f (domainOfAttraction f) := fun x₀ hx₀ x hx hx0 t ht y hy hy0 ↦ by
  have hev : y =ᶠ[atTop] fun s ↦ x (s + t) := eventually_atTop.mpr ⟨0, fun s hs ↦
    (huniq (x t)).2 y (fun u ↦ x (u + t)) hy hy0 (hx.shift ht) (by rw [zero_add]) hs⟩
  exact ((hx₀ x hx hx0).comp (Filter.tendsto_atTop_add_const_right atTop t tendsto_id)).congr'
    hev.symm

/-- If `0` is asymptotically stable for `f`, then it is asymptotically stable on
`domainOfAttraction f`. -/
theorem isAsymptoticallyStableOn_domainOfAttraction {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hAS : IsAsymptoticallyStable f) :
    IsAsymptoticallyStableOn f (domainOfAttraction f) := by
  obtain ⟨D₀, h0_D₀, hstab, hconv_D₀⟩ := hAS
  have hsub : D₀ ⊆ domainOfAttraction f := fun _ hy x hx hx0 ↦ hconv_D₀ x hx (hx0.symm ▸ hy)
  exact ⟨interior_mono hsub h0_D₀, hstab, fun x hx hxD ↦ hxD x hx rfl⟩

/-- **Corollary 2 (`\label{cor: local AS with DoA}`, lines 261–263, general strongly invariant
`D`)**:
If $x = 0$ is asymptotically stable on a strongly invariant domain $D$, $V$ is locally Lipschitz and
Clarke regular with $\max \tilde{L}_f V(x) \le 0$ on $D$, and $M = \{x \in D \mid 0 \in
\tilde{L}_f V(x)\}$, then for every $x_0 \in D$ there exists a compact strongly invariant set
$S \subseteq D$ containing $x_0$ such that every solution starting at $x_0$ converges to the
largest strongly invariant subset of $M \cap S$. -/
theorem tendsto_largestInvariantSubset_of_asymptoticallyStableOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (huniq : HasUniqueForwardSolutions f)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hAS : IsAsymptoticallyStableOn f D)
    (hD_inv : IsStronglyInvariant f D)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsClarkeRegular V)
    (hV_dec : ∀ x ∈ D, ∀ a ∈ setValuedLieDeriv f V x, a ≤ 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ D) :
    let M : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ D | (0 : ℝ) ∈ setValuedLieDeriv f V y}
    ∃ S : Set (EuclideanSpace ℝ (Fin n)),
      S ⊆ D ∧ IsCompact S ∧ IsStronglyInvariant f S ∧ x₀ ∈ S ∧
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x → x 0 = x₀ →
          Filter.Tendsto (fun t ↦ Metric.infDist (x t) (largestInvariantSubset f (M ∩ S)))
            Filter.atTop (nhds 0) := by
  intro M
  have hf0 : f 0 = 0 := apply_zero_eq_zero_of_isLyapunovStable hf huniq hAS.2.1
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := flowOfUnique f huniq x₀
  have hγ_ode : IsOdeSolution f γ := (flowOfUnique_spec huniq x₀).1
  have hγ0 : γ 0 = x₀ := (flowOfUnique_spec huniq x₀).2
  have hγ_lim : Tendsto γ atTop (nhds 0) := hAS.2.2 γ hγ_ode (hγ0.symm ▸ hx₀)
  let S : Set (EuclideanSpace ℝ (Fin n)) := Set.range (fun t : {t : ℝ // 0 ≤ t} ↦ γ t.1) ∪ {0}
  have hS_sub_D : S ⊆ D := by
    rintro y (⟨⟨t, ht⟩, rfl⟩ | rfl)
    · exact hD_inv x₀ hx₀ γ hγ_ode hγ0 t ht
    · exact interior_subset hAS.1
  have htail : ∀ r > 0, ∃ T ≥ 0, ∀ t ≥ T, γ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
    intro r hr
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hγ_lim.eventually (Metric.ball_mem_nhds 0 hr))
    exact ⟨max 0 T₀, le_max_left 0 T₀, fun t ht ↦ hT₀ t ((le_max_right 0 T₀).trans ht)⟩
  have hS_closed : IsClosed S := by
    refine isClosed_iff_clusterPt.mpr fun z hz ↦ ?_
    by_cases hz0 : z = 0
    · exact Or.inr hz0
    obtain ⟨T, hT, hT_ball⟩ := htail (‖z‖ / 2) (half_pos (norm_pos_iff.mpr hz0))
    have hK_comp : IsCompact (γ '' Set.Icc 0 T) :=
      isCompact_Icc.image_of_continuousOn (hγ_ode.continuousOn.mono Set.Icc_subset_Ici_self)
    have hS_sub : S ⊆ (γ '' Set.Icc 0 T) ∪ Metric.closedBall 0 (‖z‖ / 2) := by
      rintro y (⟨⟨t, ht⟩, rfl⟩ | rfl)
      · rcases le_or_gt t T with htT | hTlt
        · exact Or.inl ⟨t, ⟨ht, htT⟩, rfl⟩
        · exact Or.inr (Metric.ball_subset_closedBall (hT_ball t hTlt.le))
      · exact Or.inr (Metric.mem_closedBall_self (half_pos (norm_pos_iff.mpr hz0)).le)
    have hz_mem := (hK_comp.isClosed.union Metric.isClosed_closedBall).closure_subset_iff.mpr
      hS_sub (mem_closure_iff_clusterPt.mpr hz)
    rcases hz_mem with ⟨t, ⟨ht0, _⟩, rfl⟩ | hz_ball
    · exact Or.inl ⟨⟨t, ht0⟩, rfl⟩
    · exact absurd (Metric.mem_closedBall.mp hz_ball)
        (by rw [dist_zero_right]; linarith [norm_pos_iff.mpr hz0])
  have hS_bdd : Bornology.IsBounded S := by
    obtain ⟨T, hT, hT_ball⟩ := htail 1 zero_lt_one
    have hK_bdd : Bornology.IsBounded (γ '' Set.Icc 0 T) :=
      (isCompact_Icc.image_of_continuousOn
        (hγ_ode.continuousOn.mono Set.Icc_subset_Ici_self)).isBounded
    refine ((hK_bdd.union (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (r :=
      1))).union
      (Bornology.isBounded_singleton (x := (0 : EuclideanSpace ℝ (Fin n))))).subset ?_
    rintro y (⟨⟨t, ht⟩, rfl⟩ | rfl)
    · rcases le_or_gt t T with htT | hTlt
      · exact Or.inl (Or.inl ⟨t, ⟨ht, htT⟩, rfl⟩)
      · exact Or.inl (Or.inr (hT_ball t hTlt.le))
    · exact Or.inr rfl
  have hS_comp : IsCompact S := isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩
  have hS_inv : IsStronglyInvariant f S := fun y₀ hy₀ y hy hy0 s hs ↦ by
    rcases hy₀ with (⟨⟨t, ht⟩, rfl⟩ | rfl)
    · exact Or.inl ⟨⟨t + s, add_nonneg ht hs⟩,
        by rw [flowOfUnique_eq_of_isOdeSolution huniq hy hy0 hs, ← flowOfUnique_add huniq x₀ ht hs]⟩
    · exact Or.inr (by
        rw [flowOfUnique_eq_of_isOdeSolution huniq hy hy0 hs,
          flowOfUnique_zero_eq_zero hf0 huniq hs]; rfl)
  refine ⟨S, hS_sub_D, hS_comp, hS_inv, Or.inl ⟨⟨0, le_rfl⟩, hγ0⟩, fun x hx hx0 ↦ ?_⟩
  have hMS : M ∩ S = {y | (0 : ℝ) ∈ setValuedLieDeriv f V y} ∩ S := by
    ext y; simp only [M, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨hS_sub_D h.2, h.1⟩, h.2⟩⟩
  rw [hMS]
  exact tendsto_largestInvariantSubset_of_compact_invariant hf huniq hV hS_comp hS_inv
    (fun y hyS ↦ hV_dec y (hS_sub_D hyS)) hx (hx0.symm ▸ Or.inl ⟨⟨0, le_rfl⟩, hγ0⟩)

/-- **Corollary 2 (`\label{cor: local AS with DoA}`, lines 261–263, `domainOfAttraction` form)**:
If $x = 0$ is asymptotically stable for $\dot{x} = f(x)$ with domain of attraction $D$, $V$ is
locally Lipschitz and Clarke regular with $\max \tilde{L}_f V(x) \le 0$ on $D$, and
$M = \{x \in D \mid 0 \in \tilde{L}_f V(x)\}$, then for every $x_0 \in D$ there exists a compact
strongly invariant set $S \subseteq D$ containing $x_0$ such that every solution starting at $x_0$
converges to the largest strongly invariant subset of $M \cap S$. -/
theorem tendsto_largestInvariantSubset_of_domainOfAttraction {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (huniq : HasUniqueForwardSolutions f)
    (hAS : IsAsymptoticallyStable f)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsClarkeRegular V)
    (hV_dec : ∀ x ∈ domainOfAttraction f, ∀ a ∈ setValuedLieDeriv f V x, a ≤ 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ domainOfAttraction f) :
    let D := domainOfAttraction f
    let M : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ D | (0 : ℝ) ∈ setValuedLieDeriv f V y}
    ∃ S : Set (EuclideanSpace ℝ (Fin n)),
      S ⊆ D ∧ IsCompact S ∧ IsStronglyInvariant f S ∧ x₀ ∈ S ∧
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x → x 0 = x₀ →
          Filter.Tendsto (fun t ↦ Metric.infDist (x t) (largestInvariantSubset f (M ∩ S)))
            Filter.atTop (nhds 0) :=
  tendsto_largestInvariantSubset_of_asymptoticallyStableOn hf huniq
    (isAsymptoticallyStableOn_domainOfAttraction hAS)
    (isStronglyInvariant_domainOfAttraction huniq) hV hV_dec hx₀

end NonsmoothLaSalle

/-! ### 3. Finite- and Fixed-Time LaSalle Convergence (Theorem 2) and Counterexample -/

section FiniteAndFixedTimeLaSalle

private lemma integral_inv_pos_of_pos {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hφ0 : φ 0 = 0) (hφ_pos : ∀ r > 0, 0 < φ r)
    {u : ℝ} (hφ_int : IntervalIntegrable (fun r ↦ (φ r)⁻¹) MeasureTheory.volume 0 u)
    (hu : 0 < u) :
    0 < ∫ r in (0 : ℝ)..u, (φ r)⁻¹ := by
  have h1 := hφ_int.mono_set (by
    rw [Set.uIcc_of_le (half_pos hu).le, Set.uIcc_of_le hu.le]
    exact Set.Icc_subset_Icc_right (half_le_self hu.le))
  have h2 := hφ_int.mono_set (by
    rw [Set.uIcc_of_le (half_lt_self hu).le, Set.uIcc_of_le hu.le]
    exact Set.Icc_subset_Icc_left (half_pos hu).le)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hinv_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ (φ r)⁻¹ := fun r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hpos
    · simp [hφ0]
    · exact (inv_pos.mpr (hφ_pos r hpos)).le
  have hnonneg : 0 ≤ ∫ r in (0 : ℝ)..(u / 2), (φ r)⁻¹ :=
    intervalIntegral.integral_nonneg (half_pos hu).le fun r hr ↦ hinv_nn r hr.1
  have hcont : ContinuousOn (fun r ↦ (φ r)⁻¹) (Set.Icc (u / 2) u) :=
    (hφ_cont.mono (fun r (hr : r ∈ Set.Icc (u / 2) u) ↦
      show 0 ≤ r from (half_pos hu).le.trans hr.1)).inv₀
      fun r (hr : r ∈ Set.Icc (u / 2) u) ↦ (hφ_pos r ((half_pos hu).trans_le hr.1)).ne'
  have hpos : 0 < ∫ r in (u / 2)..u, (φ r)⁻¹ :=
    intervalIntegral.integral_pos (half_lt_self hu) hcont
      (fun r hr ↦ hinv_nn r ((half_pos hu).le.trans hr.1.le))
      ⟨u, right_mem_Icc.mpr (half_lt_self hu).le, inv_pos.mpr (hφ_pos u hu)⟩
  linarith

private lemma exists_zero_le_integral_inv_of_ac_ae_deriv_le_neg_on_Icc {g φ : ℝ → ℝ}
    (hg0 : 0 < g 0)
    (hg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) (∫ r in (0 : ℝ)..(g 0), (φ r)⁻¹), 0 ≤ g t)
    (hg_ac : ODE.IsAbsolutelyContinuousOn g 0 (∫ r in (0 : ℝ)..(g 0), (φ r)⁻¹))
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hφ0 : φ 0 = 0) (hφ_pos : ∀ r > 0, 0 < φ r)
    (hφ_int : ∀ r₀ > 0, IntervalIntegrable (fun r ↦ (φ r)⁻¹) MeasureTheory.volume 0 r₀)
    (hg_deriv : ∀ᵐ t ∂(MeasureTheory.volume.restrict
        (Set.Icc (0 : ℝ) (∫ r in (0 : ℝ)..(g 0), (φ r)⁻¹))),
      ∃ g' : ℝ, HasDerivAt g g' t ∧ (0 < g t → g' ≤ -φ (g t))) :
    ∃ t ∈ Set.Icc (0 : ℝ) (∫ r in (0 : ℝ)..(g 0), (φ r)⁻¹), g t = 0 := by
  set T₀ : ℝ := ∫ r in (0 : ℝ)..(g 0), (φ r)⁻¹
  have hT₀_pos : 0 < T₀ := integral_inv_pos_of_pos hφ_cont hφ0 hφ_pos (hφ_int (g 0) hg0) hg0
  by_contra hnot; push Not at hnot
  have hg_pos : ∀ s ∈ Set.Icc 0 T₀, 0 < g s := fun s hs ↦
    lt_of_le_of_ne (hg_nonneg s hs) (Ne.symm (hnot s hs))
  let F : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, (φ r)⁻¹
  have hφ_inv_cont : ContinuousOn (fun r ↦ (φ r)⁻¹) (Set.Ioi 0) :=
    (hφ_cont.mono Set.Ioi_subset_Ici_self).inv₀ fun r (hr : 0 < r) ↦ (hφ_pos r hr).ne'
  have hF_deriv : ∀ u > 0, HasDerivAt F (φ u)⁻¹ u := fun u hu ↦
    intervalIntegral.integral_hasDerivAt_right (hφ_int u hu)
      (hφ_inv_cont.stronglyMeasurableAtFilter isOpen_Ioi u hu)
      (hφ_inv_cont.continuousAt (Ioi_mem_nhds hu))
  have hF_c1 : ∀ u ∈ g '' Set.uIcc 0 T₀, ContDiffAt ℝ 1 F u := by
    rintro _ ⟨s, hs, rfl⟩; rw [Set.uIcc_of_le hT₀_pos.le] at hs
    exact contDiffAt_one_iff.mpr ⟨fun r ↦ (φ r)⁻¹ • ContinuousLinearMap.id ℝ ℝ,
      Set.Ioi 0, Ioi_mem_nhds (hg_pos s hs), hφ_inv_cont.smul continuousOn_const,
      fun r (hr : 0 < r) ↦ by convert (hF_deriv r hr).hasFDerivAt using 1; ext; simp [mul_comm]⟩
  obtain ⟨dg, hdg_int, hdg_rep⟩ := hg_ac
  have hg_ac_int : AbsolutelyContinuousOnInterval g 0 T₀ :=
    (((lipschitzWith_iff_dist_le_mul.mpr fun a b ↦ by
        simp : LipschitzWith 1 (fun y : ℝ ↦ g 0 + y)).comp_absolutelyContinuousOnInterval
      (hdg_int.absolutelyContinuousOnInterval_intervalIntegral' (c := 0) left_mem_uIcc)).congr
      fun t ht ↦ (hdg_rep t ((Set.uIcc_of_le hT₀_pos.le) ▸ ht)).symm)
  have hFg_ac := hg_ac_int.comp_of_contDiffAt (φ := F) hF_c1
  have hae_g := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT₀_pos.le hdg_int hdg_rep
  have hae_Fg : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T₀)), deriv (F ∘ g) t ≤ -1 := by
    rw [ae_restrict_iff' measurableSet_Icc] at hae_g hg_deriv ⊢
    filter_upwards [hae_g, hg_deriv] with t ht_dg ht_g' ht_icc
    obtain ⟨g', hg'_deriv, hg'_le⟩ := ht_g' ht_icc
    have hgt_pos : 0 < g t := hg_pos t ht_icc
    have hφgt_pos : 0 < φ (g t) := hφ_pos (g t) hgt_pos
    rw [((hF_deriv (g t) hgt_pos).comp t hg'_deriv).deriv]
    calc (φ (g t))⁻¹ * g' ≤ (φ (g t))⁻¹ * (-φ (g t)) :=
          mul_le_mul_of_nonneg_left (hg'_le hgt_pos) (inv_nonneg.mpr hφgt_pos.le)
      _ = -1 := by field_simp [hφgt_pos.ne']
  have hint_le := intervalIntegral.integral_mono_ae_restrict hT₀_pos.le
    (AbsolutelyContinuousOnInterval.intervalIntegrable_deriv_of_finiteDimensional hFg_ac)
    intervalIntegrable_const hae_Fg
  rw [AbsolutelyContinuousOnInterval.integral_deriv_eq_sub_of_finiteDimensional hFg_ac,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
  have hFgT₀_pos : 0 < (F ∘ g) T₀ := integral_inv_pos_of_pos hφ_cont hφ0 hφ_pos
    (hφ_int (g T₀) (hg_pos T₀ (right_mem_Icc.mpr hT₀_pos.le)))
    (hg_pos T₀ (right_mem_Icc.mpr hT₀_pos.le))
  have hFg0 : (F ∘ g) 0 = T₀ := rfl
  linarith

private lemma exists_zero_le_integral_inv_of_ac_ae_deriv_le_neg {g φ : ℝ → ℝ}
    (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t) (hg0 : 0 < g 0)
    (hg_ac : ∀ T > 0, ODE.IsAbsolutelyContinuousOn g 0 T)
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hφ0 : φ 0 = 0) (hφ_pos : ∀ r > 0, 0 < φ r)
    (hφ_int : ∀ r₀ > 0, IntervalIntegrable (fun r ↦ (φ r)⁻¹) MeasureTheory.volume 0 r₀)
    (hg_deriv : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici 0)),
      ∃ g' : ℝ, HasDerivAt g g' t ∧ (0 < g t → g' ≤ -φ (g t))) :
    ∃ t ∈ Set.Icc (0 : ℝ) (∫ r in (0 : ℝ)..(g 0), (φ r)⁻¹), g t = 0 :=
  exists_zero_le_integral_inv_of_ac_ae_deriv_le_neg_on_Icc hg0
    (fun t ht ↦ hg_nonneg t ht.1)
    (hg_ac _ (integral_inv_pos_of_pos hφ_cont hφ0 hφ_pos (hφ_int (g 0) hg0) hg0))
    hφ_cont hφ0 hφ_pos hφ_int
    ((ae_restrict_iff' measurableSet_Icc).mpr
      (((ae_restrict_iff' measurableSet_Ici).mp hg_deriv).mono fun _ h ht ↦ h ht.1))

private lemma setValuedLieDeriv_nonpos_of_nonneg_zero_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Continuous f)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsClarkeRegular V)
    (hV_nonneg : ∀ x, 0 ≤ V x)
    (hV_zero_iff : ∀ x, V x = 0 ↔ (0 : ℝ) ∈ setValuedLieDeriv f V x)
    {φ : ℝ → ℝ} (hφ_pos : ∀ r > 0, 0 < φ r)
    (hV_dec : ∀ x, (0 : ℝ) ∉ setValuedLieDeriv f V x →
      ∀ a ∈ setValuedLieDeriv f V x, a ≤ -φ (V x)) :
    ∀ x, ∀ a ∈ setValuedLieDeriv f V x, a ≤ 0 := by
  intro x a ha
  by_cases hxM : (0 : ℝ) ∈ setValuedLieDeriv f V x
  · have hVx0 : V x = 0 := (hV_zero_iff x).mpr hxM
    by_contra hpos; push Not at hpos
    obtain ⟨K, hK⟩ := (hV x).1
    have hdir_pos : 0 < (VariationalAnalysis.clarkeDirDeriv V x (f x)).toReal := by
      rcases ha with ⟨η, hη, rfl⟩
      rw [hK.clarkeDirDeriv_eq_sSup_inner]
      exact hpos.trans_le (le_csSup
        ((hK.isCompact_clarkeGradSubdiff.image (continuous_id.inner continuous_const)).bddAbove)
        ⟨η, hη, rfl⟩)
    obtain ⟨U, hU_nhds, hlipU⟩ :=
      VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mp
        (show VariationalAnalysis.IsLocallyLipschitzWithAt ((⟨K, hK.nonneg⟩ : ℝ≥0) : ℝ) V x
          from hK)
    obtain ⟨r, hr, hball_r⟩ := Metric.mem_nhds_iff.mp hU_nhds
    let d : ℝ := (VariationalAnalysis.clarkeDirDeriv V x (f x)).toReal / 2
    have hd_pos : 0 < d := half_pos hdir_pos
    obtain ⟨δ₁, hδ₁, hf_δ⟩ := Metric.continuousAt_iff.mp hf.continuousAt
      (d / (K + 1)) (div_pos hd_pos (by linarith [hK.nonneg]))
    let δ : ℝ := min (r / 2) δ₁
    have hδ_pos : 0 < δ := lt_min (half_pos hr) hδ₁
    have hself : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), h ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
    have hev1 : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), d < h⁻¹ * (V (x + h • f x) - V x) := by
      have hright := (VariationalAnalysis.isClarkeRegularAt_iff_hasRightDirDerivAt (hV x).1).mp
        (hV x).2 (f x)
      filter_upwards [hright.eventually (Ioi_mem_nhds (half_lt_self hdir_pos))] with h hh
      dsimp only [d]; simpa [div_eq_inv_mul, mul_comm] using hh
    have hfx_ne : f x ≠ 0 := by
      obtain ⟨h, _, hh_dir⟩ := @Filter.Eventually.exists ℝ _ (nhdsWithin 0 (Set.Ioi 0))
        (nhdsGT_neBot (0 : ℝ)) (hself.and hev1)
      intro h0; simp [h0] at hh_dir; linarith
    have hev_norm : ∀ᶠ h' : ℝ in nhdsWithin 0 (Set.Ioi 0), h' * ‖f x‖ < δ :=
      (((continuous_id.mul continuous_const).continuousAt :
        ContinuousAt (fun h' : ℝ ↦ h' * ‖f x‖) 0).tendsto.mono_left
        nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using hδ_pos))
    obtain ⟨h', hh'_pos, hh'_dir, hh'_norm⟩ := @Filter.Eventually.exists ℝ _
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsGT_neBot (0 : ℝ)) (hself.and (hev1.and hev_norm))
    change 0 < h' at hh'_pos
    have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun y ↦ (hV y).1.continuousAt
    have hVh'_gt : h' * d < V (x + h' • f x) := by
      have h1 := (lt_inv_mul_iff₀ hh'_pos).mp hh'_dir; linarith
    let Z' : Set ℝ := {s ∈ Set.Icc 0 h' | V (x + s • f x) = 0}
    have hZ'_closed : IsClosed Z' := isClosed_Icc.inter (isClosed_singleton.preimage
      (hV_cont.comp (continuous_const.add (continuous_id.smul continuous_const))))
    set t' : ℝ := sSup Z'
    have ht'_mem : t' ∈ Z' :=
      hZ'_closed.csSup_mem ⟨0, ⟨le_rfl, hh'_pos.le⟩, by simpa using hVx0⟩ ⟨h', fun _ hs ↦ hs.1.2⟩
    have ht'_lt : t' < h' := lt_of_le_of_ne ht'_mem.1.2 fun heq ↦ by
      have h0 : V (x + t' • f x) = 0 := ht'_mem.2; rw [heq] at h0; nlinarith
    have hpos'_after : ∀ s ∈ Set.Ioc t' h', 0 < V (x + s • f x) := fun s hs ↦
      lt_of_le_of_ne (hV_nonneg _) fun heq ↦ not_lt_of_ge
        (le_csSup ⟨h', fun _ (h'₁ : _ ∈ Z') ↦ h'₁.1.2⟩
          ⟨⟨ht'_mem.1.1.trans hs.1.le, hs.2⟩, heq.symm⟩) hs.1
    obtain ⟨z', hz'_seg, η', hη'_mem, hlebourg⟩ :=
      VariationalAnalysis.exists_mem_openSegment_inner_clarkeGradSubdiff_eq
        (x := x + t' • f x) (y := x + h' • f x)
        (fun heq ↦ hfx_ne ((smul_eq_zero.mp (by
          rw [sub_smul]; calc h' • f x - t' • f x = (x + h' • f x) - (x + t' • f x) := by abel
            _ = 0 := sub_eq_zero.mpr heq.symm)).resolve_left (sub_pos.mpr ht'_lt).ne'))
        (fun w _ ↦ (hV w).1)
    have hp'_diff : (x + h' • f x) - (x + t' • f x) = (h' - t') • f x := by rw [sub_smul]; abel
    rw [hp'_diff, inner_smul_right] at hlebourg
    have hη'_fx_ge : d ≤ inner ℝ η' (f x) := by
      have hle1 : (h' - t') * d ≤ (h' - t') * inner ℝ η' (f x) := by
        rw [← hlebourg, ht'_mem.2, sub_zero]
        exact (mul_le_mul_of_nonneg_right (by linarith [ht'_mem.1.1]) hd_pos.le).trans hVh'_gt.le
      exact le_of_mul_le_mul_left hle1 (sub_pos.mpr ht'_lt)
    rw [openSegment_eq_image'] at hz'_seg; obtain ⟨θ', ⟨hθ'0, hθ'1⟩, rfl⟩ := hz'_seg
    set s' : ℝ := t' + θ' * (h' - t')
    have hs'_gt : t' < s' := by dsimp only [s']; linarith [mul_pos hθ'0 (sub_pos.mpr ht'_lt)]
    have hs'_lt : s' < h' := by
      dsimp only [s']; linarith [mul_lt_of_lt_one_left (sub_pos.mpr ht'_lt) hθ'1]
    have hz'_eq : (x + t' • f x) + θ' • ((x + h' • f x) - (x + t' • f x)) = x + s' • f x := by
      dsimp only [s']; rw [hp'_diff, smul_smul, add_smul, add_assoc]
    have hdist_z' : dist ((x + t' • f x) + θ' • ((x + h' • f x) - (x + t' • f x))) x < δ := by
      rw [hz'_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (ht'_mem.1.1.trans_lt hs'_gt)]
      exact (mul_lt_mul_of_pos_right hs'_lt (norm_pos_iff.mpr hfx_ne)).trans hh'_norm
    have hK_z' : VariationalAnalysis.IsLocallyLipschitzWithAt K V
        ((x + t' • f x) + θ' • ((x + h' • f x) - (x + t' • f x))) := by
      refine ⟨hK.nonneg, Metric.ball _ (r / 2), Metric.ball_mem_nhds _ (half_pos hr),
        fun a ha b hb ↦ ?_⟩
      have hzr2 := hdist_z'.trans_le (min_le_left _ _)
      exact (lipschitzOnWith_iff_dist_le_mul.mp hlipU) a (hball_r (Metric.mem_ball.mpr
        ((dist_triangle a _ x).trans_lt ((add_lt_add ha hzr2).trans_eq (add_halves r))))) b
        (hball_r (Metric.mem_ball.mpr
          ((dist_triangle b _ x).trans_lt ((add_lt_add hb hzr2).trans_eq (add_halves r)))))
    have hVz'_pos : 0 < V ((x + t' • f x) + θ' • ((x + h' • f x) - (x + t' • f x))) := by
      rw [hz'_eq]; exact hpos'_after s' ⟨hs'_gt, hs'_lt.le⟩
    have hfz'_neg : inner ℝ η' (f ((x + t' • f x) + θ' • ((x + h' • f x) - (x + t' • f x)))) < 0 :=
      (hV_dec _ (fun h0M ↦ hVz'_pos.ne' ((hV_zero_iff _).mpr h0M)) _ ⟨η', hη'_mem, rfl⟩).trans_lt
        (neg_lt_zero.mpr (hφ_pos _ hVz'_pos))
    have hfz'_diff : ‖f x - f ((x + t' • f x) + θ' • ((x + h' • f x) - (x + t' • f x)))‖ <
        d / (K + 1) := by
      rw [← dist_eq_norm, dist_comm]; exact hf_δ (hdist_z'.trans_le (min_le_right _ _))
    have hcs := (real_inner_le_norm η' _).trans (mul_le_mul
      (hK_z'.norm_le_of_mem_clarkeGradSubdiff hη'_mem) hfz'_diff.le (norm_nonneg _) hK.nonneg)
    have hKd : K * (d / (K + 1)) < d := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith [hK.nonneg])]; nlinarith [hd_pos]
    rw [inner_sub_right] at hcs; linarith
  · have hVx_pos : 0 < V x :=
      lt_of_le_of_ne (hV_nonneg x) (Ne.symm (mt (hV_zero_iff x).mp hxM))
    linarith [hV_dec x hxM a ha, hφ_pos (V x) hVx_pos]

/-- **Theorem 2 (`\label{thm: FTS LaSalle}`, repaired, lines 275–292)**:
Assume $\dot{x} = f(x)$ has unique forward solutions, $V : \mathbb{R}^n \to \mathbb{R}$ is locally
Lipschitz, Clarke regular, nonnegative ($V \ge 0$), positive definite with respect to
$M = \{x \mid 0 \in \tilde{L}_f V(x)\}$ ($V(x) = 0 \iff x \in M$), and has compact sublevel sets
$\{x \mid V(x) \le c\}$ for $c \ge 0$. Let $\phi : \mathbb{R} \to \mathbb{R}$ be continuous and
monotone with $\phi(0) = 0$, $r \phi(r) > 0$ for $r \ne 0$, and
$\int_0^{V_0} \frac{dr}{\phi(r)} < \infty$ for all $V_0 > 0$. If $\max \tilde{L}_f V(x) \le
-\phi(V(x))$ for all $x \notin M$, then:
(a) For every $x_0$ with $V(x_0) > 0$, $S = \{x \mid V(x) \le V(x_0)\}$ is compact and strongly
    invariant, and every solution starting at $x_0$ enters the largest strongly invariant subset
    $E \subseteq M \cap S$ by time $T_0 = \int_0^{V(x_0)} \frac{dr}{\phi(r)}$ and remains there;
(b) If moreover $\int_0^{r_0} \frac{dr}{\phi(r)} \le T_M$ for all $r_0 \ge 0$ ($T_M > 0$), then
    every solution starting at any $x_0 \in \mathbb{R}^n$ enters $E \subseteq M \cap S$ by time
    $T_M$ and remains there. -/
theorem exists_invariant_and_finiteTime_convergence_lasalle {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Continuous f)
    (huniq : HasUniqueForwardSolutions f)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsClarkeRegular V)
    (hV_nonneg : ∀ x, 0 ≤ V x)
    (hV_comp : ∀ c ≥ 0, IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c})
    (hV_zero_iff : ∀ x, V x = 0 ↔ (0 : ℝ) ∈ setValuedLieDeriv f V x)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (_hφ_mono : Monotone φ) (hφ0 : φ 0 = 0)
    (hφ_pos : ∀ r ≠ 0, 0 < r * φ r)
    (hφ_int : ∀ V₀ > 0, IntervalIntegrable (fun r ↦ (φ r)⁻¹) MeasureTheory.volume 0 V₀)
    (hV_dec : ∀ x, (0 : ℝ) ∉ setValuedLieDeriv f V x →
      ∀ a ∈ setValuedLieDeriv f V x, a ≤ -φ (V x)) :
    let M : Set (EuclideanSpace ℝ (Fin n)) := {y | (0 : ℝ) ∈ setValuedLieDeriv f V y}
    (∀ x₀ : EuclideanSpace ℝ (Fin n), 0 < V x₀ →
      let S : Set (EuclideanSpace ℝ (Fin n)) := {y | V y ≤ V x₀}
      let T₀ : ℝ := ∫ r in (0 : ℝ)..(V x₀), (φ r)⁻¹
      IsCompact S ∧ IsStronglyInvariant f S ∧ 0 ≤ T₀ ∧
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x → x 0 = x₀ →
          ∀ t ≥ T₀, x t ∈ largestInvariantSubset f (M ∩ S)) ∧
    (∀ T_M > 0, (∀ r₀ ≥ 0, ∫ r in (0 : ℝ)..r₀, (φ r)⁻¹ ≤ T_M) →
      ∀ x₀ : EuclideanSpace ℝ (Fin n),
        let S : Set (EuclideanSpace ℝ (Fin n)) := {y | V y ≤ V x₀}
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x → x 0 = x₀ →
          ∀ t ≥ T_M, x t ∈ largestInvariantSubset f (M ∩ S)) := by
  intro M
  have hφ_pos' : ∀ r > 0, 0 < φ r := fun r hr ↦ pos_of_mul_pos_right (hφ_pos r hr.ne') hr.le
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun y ↦ (hV y).1.continuousAt
  have hV_nonpos : ∀ x, ∀ a ∈ setValuedLieDeriv f V x, a ≤ 0 :=
    setValuedLieDeriv_nonpos_of_nonneg_zero_iff hf hV hV_nonneg hV_zero_iff hφ_pos' hV_dec
  have hMS_inv : ∀ x₀ : EuclideanSpace ℝ (Fin n),
      IsStronglyInvariant f (M ∩ {y | V y ≤ V x₀}) := fun x₀ y₀ hy₀ y hy hy0 t ht ↦ by
    have hVyt0 : V (y t) = 0 := le_antisymm
      (isStronglyInvariant_sublevel_of_setValuedLieDeriv_nonpos hf hV hV_nonpos 0 y₀
        (le_of_eq ((hV_zero_iff y₀).mpr hy₀.1)) y hy hy0 t ht) (hV_nonneg (y t))
    exact ⟨(hV_zero_iff (y t)).mp hVyt0, show V (y t) ≤ V x₀ by linarith [hV_nonneg x₀]⟩
  have hpart1 : ∀ x₀ : EuclideanSpace ℝ (Fin n), 0 < V x₀ →
      let S : Set (EuclideanSpace ℝ (Fin n)) := {y | V y ≤ V x₀}
      let T₀ : ℝ := ∫ r in (0 : ℝ)..(V x₀), (φ r)⁻¹
      IsCompact S ∧ IsStronglyInvariant f S ∧ 0 ≤ T₀ ∧
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x → x 0 = x₀ →
          ∀ t ≥ T₀, x t ∈ largestInvariantSubset f (M ∩ S) := by
    intro x₀ hVx₀ S T₀
    have hT₀_pos : 0 < T₀ :=
      integral_inv_pos_of_pos hφ_cont.continuousOn hφ0 hφ_pos' (hφ_int (V x₀) hVx₀) hVx₀
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := flowOfUnique f huniq x₀
    have hγ_ode : IsOdeSolution f γ := (flowOfUnique_spec huniq x₀).1
    have hγ0 : γ 0 = x₀ := (flowOfUnique_spec huniq x₀).2
    obtain ⟨hac, hae⟩ := ac_and_ae_hasDerivAt_mem_setValuedLieDeriv hf
      ((isFilippovSolution_iff_isOdeSolution_of_continuous hf).mpr hγ_ode) hV
    obtain ⟨t₁, ht₁_icc, hVt₁0⟩ := exists_zero_le_integral_inv_of_ac_ae_deriv_le_neg
      (fun t _ ↦ hV_nonneg (γ t)) (by simp [hγ0, hVx₀]) hac hφ_cont.continuousOn hφ0 hφ_pos'
      hφ_int (hae.mono fun t ⟨dV, hdV, hmem, _⟩ ↦ ⟨dV, hdV, fun hpos ↦
        hV_dec (γ t) (fun h0M ↦ hpos.ne' ((hV_zero_iff (γ t)).mpr h0M)) dV hmem⟩)
    have ht₁_le : t₁ ≤ T₀ := by simpa [T₀, hγ0] using ht₁_icc.2
    have hγt₁_E : γ t₁ ∈ largestInvariantSubset f (M ∩ S) :=
      subset_largestInvariantSubset_of_isStronglyInvariant Subset.rfl (hMS_inv x₀)
        ⟨(hV_zero_iff (γ t₁)).mp hVt₁0, by change V (γ t₁) ≤ V x₀; linarith [hV_nonneg x₀]⟩
    refine ⟨isCompact_sublevel_of_nonneg hV_cont hV_comp (V x₀),
      isStronglyInvariant_sublevel_of_setValuedLieDeriv_nonpos hf hV hV_nonpos (V x₀),
      hT₀_pos.le, fun x hx hx0 t ht ↦ ?_⟩
    rw [flowOfUnique_eq_of_isOdeSolution huniq hx hx0 (hT₀_pos.le.trans ht)]
    simpa [sub_add_cancel] using isStronglyInvariant_largestInvariantSubset f (M ∩ S) (γ t₁)
      hγt₁_E (fun u ↦ γ (u + t₁)) (hγ_ode.shift ht₁_icc.1) (by rw [zero_add]) (t - t₁)
      (by linarith)
  refine ⟨hpart1, fun T_M hTM_pos hTM_bd x₀ x hx hx0 t ht ↦ ?_⟩
  rcases eq_or_lt_of_le (hV_nonneg x₀) with hVx₀0 | hVx₀_pos
  · have hx₀_E : x 0 ∈ largestInvariantSubset f (M ∩ {y | V y ≤ V x₀}) :=
      subset_largestInvariantSubset_of_isStronglyInvariant Subset.rfl (hMS_inv x₀)
        (by rw [hx0]; exact ⟨(hV_zero_iff x₀).mp hVx₀0.symm, (le_rfl : V x₀ ≤ V x₀)⟩)
    exact isStronglyInvariant_largestInvariantSubset f (M ∩ {y | V y ≤ V x₀}) (x 0) hx₀_E
      x hx rfl t (hTM_pos.le.trans ht)
  · exact (hpart1 x₀ hVx₀_pos).2.2.2 x hx hx0 t ((hTM_bd (V x₀) hVx₀_pos.le).trans ht)

private noncomputable def ceScalarField (u : ℝ) : ℝ := u * (1 - u ^ 2) / (1 + u ^ 2)
private noncomputable def ceField (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (ceScalarField (x 0))
private noncomputable def ceLyapunov (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sqrt ((x 0) ^ 2 + 1) - 2
private noncomputable def cePhi (r : ℝ) : ℝ := if 0 ≤ r then Real.sqrt r else -Real.sqrt (-r)

private lemma cePhi_of_nonneg {r : ℝ} (hr : 0 ≤ r) : cePhi r = Real.sqrt r :=
  ite_eq_left_iff.mpr fun h ↦ absurd hr h
private lemma cePhi_of_neg {r : ℝ} (hr : r < 0) : cePhi r = -Real.sqrt (-r) :=
  ite_eq_right_iff.mpr fun h ↦ absurd hr (not_lt_of_ge h)

private lemma hasDerivAt_ceScalarField (u : ℝ) :
    HasDerivAt ceScalarField ((1 - 4 * u ^ 2 - u ^ 4) / (1 + u ^ 2) ^ 2) u := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have hnum : HasDerivAt (fun s : ℝ ↦ s * (1 - s ^ 2)) (1 - 3 * u ^ 2) u :=
    ((hasDerivAt_id u).mul ((hasDerivAt_const u (1 : ℝ)).sub hpow)).congr_deriv
      (by simp only [id_eq, Pi.sub_apply]; ring)
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * u) u :=
    ((hasDerivAt_const u (1 : ℝ)).add hpow).congr_deriv (by ring)
  have hden_ne : 1 + u ^ 2 ≠ 0 := by positivity
  refine (hnum.div hden hden_ne).congr_deriv ?_; field_simp [hden_ne]; ring

private lemma lipschitzWith_ceScalarField : LipschitzWith 2 ceScalarField := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun u ↦ (hasDerivAt_ceScalarField u).differentiableAt)
    fun u ↦ ?_
  rw [(hasDerivAt_ceScalarField u).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_ofNat,
    Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (1 + u ^ 2) ^ 2),
    div_le_iff₀ (by positivity)]
  have h1 : |1 - 4 * u ^ 2 - u ^ 4| ≤ 1 + 4 * u ^ 2 + u ^ 4 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
  nlinarith [sq_nonneg (u ^ 2)]

private lemma lipschitzWith_ceField : LipschitzWith 2 ceField := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y; rw [dist_eq_norm, dist_eq_norm]
  have hdiff : ceField x - ceField y =
      EuclideanSpace.single 0 (ceScalarField (x 0) - ceScalarField (y 0)) := by
    ext i; fin_cases i; simp [ceField]
  rw [hdiff, PiLp.norm_single, Real.norm_eq_abs, ← Real.dist_eq]
  have hlip := (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_ceScalarField) (x 0) (y 0)
  have hcoord : dist (x 0) (y 0) ≤ ‖x - y‖ := by
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (x - y) 0
  exact hlip.trans (mul_le_mul_of_nonneg_left hcoord (by positivity))

private lemma hasUniqueForwardSolutions_ceField : HasUniqueForwardSolutions ceField := fun x₀ ↦
  ⟨⟨fun t ↦ TauCeti.flowOfLipschitz ceField lipschitzWith_ceField t x₀,
    ⟨(continuous_iff_continuousAt.mpr fun t ↦
      (TauCeti.hasDerivAt_flowOfLipschitz lipschitzWith_ceField x₀ t).continuousAt).continuousOn,
      fun t _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz lipschitzWith_ceField x₀ t).hasDerivWithinAt⟩,
    by simp⟩, fun x₁ x₂ hx₁ hx₁0 hx₂ hx₂0 t ht ↦ by
    have hcur : ∀ {x : ℝ → EuclideanSpace ℝ (Fin 1)}, IsOdeSolution ceField x →
        x t = TauCeti.flowOfLipschitz ceField lipschitzWith_ceField t (x 0) := fun hx ↦
      TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn lipschitzWith_ceField (fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · exact (hx.hasDerivWithinAt le_rfl).mono
            (by rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)
        · exact (hx.hasDerivAt hs_pos).hasDerivWithinAt) Subset.rfl
    rw [hcur hx₁, hcur hx₂, hx₁0, hx₂0]⟩

private lemma hasStrictFDerivAt_ceLyapunov (x : EuclideanSpace ℝ (Fin 1)) :
    HasStrictFDerivAt ceLyapunov
      (innerSL ℝ (EuclideanSpace.single 0 (x 0 / Real.sqrt ((x 0) ^ 2 + 1)))) x := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hsq : HasStrictFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ p0 y ^ 2 + 1)
      ((2 * x 0) • p0) x := by
    simpa [Nat.cast_ofNat, p0] using
      ((hasStrictFDerivAt_pow 2 (x := p0 x)).comp x p0.hasStrictFDerivAt).const_add (1 : ℝ)
  refine ((HasStrictFDerivAt.sqrt hsq (by positivity)).sub_const (2 : ℝ)).congr_fderiv ?_
  ext v; simp only [p0, smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_left,
    RCLike.conj_to_real, smul_eq_mul, PiLp.proj_apply]
  field_simp

private lemma setValuedLieDeriv_ce_eq (x : EuclideanSpace ℝ (Fin 1)) :
    setValuedLieDeriv ceField ceLyapunov x =
      {((x 0) ^ 2 * (1 - (x 0) ^ 2)) / ((1 + (x 0) ^ 2) * Real.sqrt ((x 0) ^ 2 + 1))} := by
  rw [setValuedLieDeriv_eq_singleton_of_hasStrictFDerivAt ceField (hasStrictFDerivAt_ceLyapunov x)]
  congr 1; simp only [ceField, EuclideanSpace.inner_single_left, PiLp.single_apply,
    RCLike.conj_to_real, ceScalarField, ↓reduceIte]
  field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < (x 0) ^ 2 + 1),
    (by positivity : 1 + (x 0) ^ 2 ≠ 0)]

/-- **Counterexample to unnormalized Theorem 2**:
Without the lower-bound normalization $V(x) \ge 0$ (commented out on lines 279 and 294 of
`main.tex`), all remaining hypotheses of Theorem 2 hold on $\mathbb{R}^1$ with
$f(x) = \frac{x(1 - x^2)}{1 + x^2}$, $V(x) = \sqrt{x^2 + 1} - 2$, and
$\phi(r) = \mathrm{sgn}(r)\sqrt{|r|}$, yet the trajectory from $x_0 = 2$ (where
$V(x_0) = \sqrt{5} - 2 > 0$) satisfies $x(t) > 1$ for all $t \ge 0$ and never enters
$M = \{0, \pm 1\}$ or any invariant subset $E \subseteq M \cap S$. -/
theorem counterexample_unnormalized_thm2 :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (V : EuclideanSpace ℝ (Fin 1) → ℝ)
      (φ : ℝ → ℝ),
      Continuous f ∧ f 0 = 0 ∧ HasUniqueForwardSolutions f ∧
      IsClarkeRegular V ∧
      (∀ c : ℝ, IsCompact {x : EuclideanSpace ℝ (Fin 1) | V x ≤ c}) ∧
      Continuous φ ∧ StrictMono φ ∧ φ 0 = 0 ∧
      (∀ r ≠ 0, 0 < r * φ r) ∧
      (∀ V₀ > 0, IntervalIntegrable (fun r ↦ (φ r)⁻¹) MeasureTheory.volume 0 V₀) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        (0 : ℝ) ∉ setValuedLieDeriv f V x →
        ∀ a ∈ setValuedLieDeriv f V x, a ≤ -φ (V x)) ∧
      ∃ x₀ : EuclideanSpace ℝ (Fin 1), 0 < V x₀ ∧
        ∃ x : ℝ → EuclideanSpace ℝ (Fin 1), IsOdeSolution f x ∧ x 0 = x₀ ∧
          ∀ S : Set (EuclideanSpace ℝ (Fin 1)),
            ∀ t ≥ 0, x t ∉ largestInvariantSubset f
              ({y | (0 : ℝ) ∈ setValuedLieDeriv f V y} ∩ S) := by
  refine ⟨ceField, ceLyapunov, cePhi, lipschitzWith_ceField.continuous,
    by ext i; fin_cases i; simp [ceField, ceScalarField], hasUniqueForwardSolutions_ceField,
    fun x ↦ isClarkeRegularAt_of_hasStrictFDerivAt (hasStrictFDerivAt_ceLyapunov x),
    fun c ↦ ?_, ?_, ?_, by simp [cePhi], ?_, ?_, ?_, ?_⟩
  · have hV_cont : Continuous ceLyapunov :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasStrictFDerivAt_ceLyapunov x).continuousAt
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) (max 0 (c + 2))).of_isClosed_subset
      (isClosed_le hV_cont continuous_const) fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : |x 0| ≤ Real.sqrt ((x 0) ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt ((x 0) ^ 2 + 1) ≤ c + 2 := by
      change Real.sqrt ((x 0) ^ 2 + 1) - 2 ≤ c at hx; linarith
    have hnorm : ‖x‖ = |x 0| := by
      have hvec : x = EuclideanSpace.single 0 (x 0) := by ext i; fin_cases i; simp
      conv_lhs => rw [hvec]; rw [PiLp.norm_single, Real.norm_eq_abs]
    linarith [le_max_right (0 : ℝ) (c + 2)]
  · rw [← continuousOn_univ, ← Set.Ici_union_Iic]
    refine ContinuousOn.union_of_isClosed
      (Real.continuous_sqrt.continuousOn.congr fun r hr ↦ cePhi_of_nonneg hr)
      ((Real.continuous_sqrt.comp continuous_neg).neg.continuousOn.congr fun r hr ↦ ?_)
      isClosed_Ici isClosed_Iic
    rcases eq_or_lt_of_le hr with rfl | hlt
    · simp [cePhi]
    · exact cePhi_of_neg hlt
  · intro r₁ r₂ hlt
    rcases lt_trichotomy r₁ 0 with hr₁ | rfl | hr₁
    · rw [cePhi_of_neg hr₁]; rcases lt_trichotomy r₂ 0 with hr₂ | rfl | hr₂
      · rw [cePhi_of_neg hr₂, neg_lt_neg_iff]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
      · rw [cePhi_of_nonneg le_rfl, Real.sqrt_zero,
        neg_lt_zero]; exact Real.sqrt_pos.mpr (by linarith)
      · rw [cePhi_of_nonneg hr₂.le]
        exact (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith))).trans (Real.sqrt_pos.mpr hr₂)
    · rw [cePhi_of_nonneg le_rfl, Real.sqrt_zero,
      cePhi_of_nonneg hlt.le]; exact Real.sqrt_pos.mpr hlt
    · rw [cePhi_of_nonneg hr₁.le,
      cePhi_of_nonneg (hr₁.trans hlt).le]; exact Real.sqrt_lt_sqrt hr₁.le hlt
  · intro r hr; rcases lt_trichotomy r 0 with hneg | rfl | hpos
    · rw [cePhi_of_neg hneg]
      exact mul_pos_of_neg_of_neg hneg (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith)))
    · exact absurd rfl hr
    · rw [cePhi_of_nonneg hpos.le]; exact mul_pos hpos (Real.sqrt_pos.mpr hpos)
  · intro V₀ hV₀
    refine (intervalIntegral.intervalIntegrable_rpow' (by norm_num) :
      IntervalIntegrable (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 V₀).congr
      fun r hr ↦ ?_
    rw [Set.uIoc_of_le hV₀.le] at hr
    rw [cePhi_of_nonneg hr.1.le, Real.sqrt_eq_rpow, Real.rpow_neg hr.1.le]
  · intro x hx_notM a ha
    rw [setValuedLieDeriv_ce_eq, Set.mem_singleton_iff] at hx_notM ha; subst ha
    set u : ℝ := x 0; set s : ℝ := Real.sqrt (u ^ 2 + 1)
    have hs_sq : s ^ 2 = u ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hs_ge1 : 1 ≤ s := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
    have hs_gt1 : 1 < s := lt_of_le_of_ne hs_ge1 fun hs1 ↦
      (fun hu0 : u = 0 ↦ hx_notM (by simp [u, hu0])) (sq_eq_zero_iff.mp (by nlinarith))
    have hs_ne_sqrt2 : s ^ 2 ≠ 2 := fun hs2 ↦ hx_notM (by
      have hfac : 1 - u ^ 2 = 0 := by linarith
      simp [u, hfac])
    have hL_eq : (u ^ 2 * (1 - u ^ 2)) / ((1 + u ^ 2) * s) =
        ((s ^ 2 - 1) * (2 - s ^ 2)) / s ^ 3 := by
      have hs_ne : s ≠ 0 := by linarith
      rw [show 1 + u ^ 2 = s ^ 2 by linarith, show u ^ 2 = s ^ 2 - 1 by linarith]
      field_simp [hs_ne]; ring
    rw [hL_eq]; change _ ≤ -cePhi (s - 2)
    by_cases hs2 : s < 2
    · rw [cePhi_of_neg (sub_neg.mpr hs2), neg_neg, neg_sub]
      rcases lt_or_gt_of_ne hs_ne_sqrt2 with hs_lt2 | hs_gt2
      · have hnum_le : (s ^ 2 - 1) * (2 - s ^ 2) ≤ 1 / 4 := by nlinarith [sq_nonneg (s ^ 2 - 3 / 2)]
        have hden_gt : 1 < s ^ 3 := by nlinarith
        have hL_lt : ((s ^ 2 - 1) * (2 - s ^ 2)) / s ^ 3 ≤ 1 / 4 :=
          (div_le_iff₀ (by positivity)).mpr (by linarith)
        have hs_lt_32 : s < 3 / 2 := by nlinarith
        have hsqrt_gt : 1 / 2 < Real.sqrt (2 - s) := by
          rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
        linarith
      · have hL_neg : ((s ^ 2 - 1) * (2 - s ^ 2)) / s ^ 3 < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by positivity)
        linarith [Real.sqrt_nonneg (2 - s)]
    · push Not at hs2; rw [cePhi_of_nonneg (sub_nonneg.mpr hs2)]
      rw [show ((s ^ 2 - 1) * (2 - s ^ 2)) / s ^ 3 = -((s ^ 2 - 1) * (s ^ 2 - 2)) / s ^ 3 by ring,
        neg_div, neg_le_neg_iff, Real.sqrt_le_iff]
      refine ⟨div_nonneg (mul_nonneg (by nlinarith) (by nlinarith)) (by positivity), ?_⟩
      rw [div_pow, le_div_iff₀ (by positivity)]
      set t : ℝ := s - 2; have ht0 : 0 ≤ t := sub_nonneg.mpr hs2
      rw [show s = t + 2 by dsimp only [t]; ring]
      nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), sq_nonneg (t ^ 3), sq_nonneg (t ^ 4)]
  · let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    let x : ℝ → EuclideanSpace ℝ (Fin 1) :=
      flowOfUnique ceField hasUniqueForwardSolutions_ceField x₀
    have hx_ode := (flowOfUnique_spec hasUniqueForwardSolutions_ceField x₀).1
    have hx0 := (flowOfUnique_spec hasUniqueForwardSolutions_ceField x₀).2
    refine ⟨x₀, ?_, x, hx_ode, hx0, ?_⟩
    · change 0 < Real.sqrt ((x₀ 0) ^ 2 + 1) - 2
      have hgt2 : (2 : ℝ) < Real.sqrt (2 ^ 2 + 1) := by
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hx₀0 : x₀ 0 = 2 := by simp [x₀]
      rw [hx₀0]; linarith
    · have hx0_val : (x 0) 0 = 2 := by
        change (flowOfUnique ceField hasUniqueForwardSolutions_ceField x₀ 0) 0 = 2
        rw [hx0]; simp [x₀]
      have hgt1 : ∀ t ≥ 0, 1 < (x t) 0 := fun t ht ↦ by
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · linarith
        · exact ODE.ode_comparison_lt_of_lt (a := 0) (b := t) (K := 2)
            (F := fun _ y ↦ ceScalarField y) (φ₁ := fun _ ↦ (1 : ℝ)) (φ₂ := fun s ↦ (x s) 0)
            (φ₁' := fun _ ↦ (0 : ℝ)) (φ₂' := fun s ↦ ceScalarField ((x s) 0))
            zero_le_two continuousOn_const
            ((EuclideanSpace.proj 0).continuous.comp_continuousOn
              (hx_ode.continuousOn.mono Set.Icc_subset_Ici_self))
            (fun s _ ↦ hasDerivAt_const s (1 : ℝ))
            (fun s hs ↦ by
              have hdx := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt.comp_hasDerivAt
                s (hx_ode.hasDerivAt hs.1)
              change HasDerivAt (fun r ↦ (x r) 0) ((ceField (x s)) 0) s at hdx
              simpa [ceField] using hdx)
            (fun _ _ y₁ y₂ ↦ by simpa [Real.dist_eq] using
              (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_ceScalarField) y₁ y₂)
            (fun _ _ ↦ by simp [ceScalarField]) (fun _ _ ↦ le_rfl)
            (by linarith) t (right_mem_Icc.mpr ht_pos.le)
      intro S t ht hxE
      have hxM := (largestInvariantSubset_subset ceField _ hxE).1
      rw [Set.mem_ofPred_eq, setValuedLieDeriv_ce_eq, Set.mem_singleton_iff] at hxM
      have hxt1 := hgt1 t ht
      exact (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by nlinarith) (by nlinarith))
        (by positivity : 0 < (1 + ((x t) 0) ^ 2) * Real.sqrt (((x t) 0) ^ 2 + 1))).ne hxM.symm

end FiniteAndFixedTimeLaSalle

/-! ### 4. Second-Order Nonsmooth LaSalle Theorem for FxTS (Theorem 3) -/

section SecondOrderLaSalle

private lemma locallyLipschitzOn_smoothLieDeriv {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hf_lip : LocallyLipschitzOn U f)
    (hgradV_lip : LocallyLipschitz (gradient V)) :
    LocallyLipschitzOn U (smoothLieDeriv f V) := by
  intro z hz
  obtain ⟨Kf, s₁, hs₁_nhds, hflip⟩ := hf_lip hz
  obtain ⟨Kg, s₂, hs₂_nhds, hglip⟩ := hgradV_lip z
  let Mf : ℝ≥0 := ⟨‖f z‖ + 1, by positivity⟩
  let Mg : ℝ≥0 := ⟨‖gradient V z‖ + 1, by positivity⟩
  let s_bd₁ : Set (EuclideanSpace ℝ (Fin n)) := {y | ‖f y‖ ≤ (Mf : ℝ)}
  let s_bd₂ : Set (EuclideanSpace ℝ (Fin n)) := {y | ‖gradient V y‖ ≤ (Mg : ℝ)}
  have hs_bd₁ : s_bd₁ ∈ 𝓝[U] z :=
    (hf_lip.continuousOn z hz).norm.eventually (ge_mem_nhds (lt_add_one ‖f z‖))
  have hs_bd₂ : s_bd₂ ∈ 𝓝 z :=
    (hgradV_lip.continuous.continuousAt (x := z)).norm.eventually
      (ge_mem_nhds (lt_add_one ‖gradient V z‖))
  let s : Set (EuclideanSpace ℝ (Fin n)) := s₁ ∩ s₂ ∩ s_bd₁ ∩ s_bd₂
  refine ⟨Mg * Kf + Mf * Kg, s,
    inter_mem (inter_mem (inter_mem hs₁_nhds (nhdsWithin_le_nhds hs₂_nhds)) hs_bd₁)
      (nhdsWithin_le_nhds hs_bd₂), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y₁ hy₁ y₂ hy₂
  have hy₁_s₁ : y₁ ∈ s₁ := hy₁.1.1.1
  have hy₂_s₁ : y₂ ∈ s₁ := hy₂.1.1.1
  have hy₁_s₂ : y₁ ∈ s₂ := hy₁.1.1.2
  have hy₂_s₂ : y₂ ∈ s₂ := hy₂.1.1.2
  have hy₁_Mg : ‖gradient V y₁‖ ≤ (Mg : ℝ) := hy₁.2
  have hy₂_Mf : ‖f y₂‖ ≤ (Mf : ℝ) := hy₂.1.2
  have hf_bd : ‖f y₁ - f y₂‖ ≤ (Kf : ℝ) * ‖y₁ - y₂‖ := by
    simpa only [dist_eq_norm] using hflip.dist_le_mul y₁ hy₁_s₁ y₂ hy₂_s₁
  have hg_bd : ‖gradient V y₁ - gradient V y₂‖ ≤ (Kg : ℝ) * ‖y₁ - y₂‖ := by
    simpa only [dist_eq_norm] using hglip.dist_le_mul y₁ hy₁_s₂ y₂ hy₂_s₂
  rw [Real.dist_eq, smoothLieDeriv_def, smoothLieDeriv_def, dist_eq_norm]
  have hdecomp : ⟪gradient V y₁, f y₁⟫_ℝ - ⟪gradient V y₂, f y₂⟫_ℝ =
      ⟪gradient V y₁, f y₁ - f y₂⟫_ℝ + ⟪gradient V y₁ - gradient V y₂, f y₂⟫_ℝ := by
    rw [inner_sub_right, inner_sub_left]; ring
  rw [hdecomp]
  calc |⟪gradient V y₁, f y₁ - f y₂⟫_ℝ + ⟪gradient V y₁ - gradient V y₂, f y₂⟫_ℝ|
      ≤ |⟪gradient V y₁, f y₁ - f y₂⟫_ℝ| + |⟪gradient V y₁ - gradient V y₂, f y₂⟫_ℝ| :=
        abs_add_le _ _
    _ ≤ ‖gradient V y₁‖ * ‖f y₁ - f y₂‖ + ‖gradient V y₁ - gradient V y₂‖ * ‖f y₂‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ (Mg : ℝ) * ((Kf : ℝ) * ‖y₁ - y₂‖) + ((Kg : ℝ) * ‖y₁ - y₂‖) * (Mf : ℝ) :=
        add_le_add (mul_le_mul hy₁_Mg hf_bd (norm_nonneg _) Mg.coe_nonneg)
          (mul_le_mul hg_bd hy₂_Mf (norm_nonneg _) (mul_nonneg Kg.coe_nonneg (norm_nonneg _)))
    _ = ((Mg * Kf + Mf * Kg : ℝ≥0) : ℝ) * ‖y₁ - y₂‖ := by
        push_cast; ring

/-- **Theorem 3 (`\label{thm: FxTS LaSalle second order}`, sublevel form, lines 394–409)**:
For a fixed $x_0 \in \mathbb{R}^n$, let $S = \{y \mid V(y) \le V(x_0)\}$ and
$M = \{y \mid L_f V(y) = 0\}$. Assume $f$ is continuous with $f(0) = 0$, unique forward solutions,
and locally Lipschitz on $\mathbb{R}^n \setminus \{0\}$, and $V \in C^1$ has compact sublevel
sets, locally Lipschitz gradient $\nabla V$, and $L_f V \le 0$. If
$\min \tilde{L}_f(L_f V)(x) \ge \phi(-L_f V(x))$ for all $x \in S \setminus M$, then $S$ is
compact and strongly invariant and every solution starting at $x_0$ enters the largest strongly
invariant subset $E \subseteq M \cap S$ by time
$T_0 = \int_0^{-L_f V(x_0)} \frac{dv}{\phi(v)}$ and remains there. -/
theorem exists_invariant_and_finiteTime_convergence_second_order_lasalle_sublevel {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (huniq : HasUniqueForwardSolutions f)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 1 V)
    (hV_comp : ∀ c : ℝ, IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c})
    (hLV_nonpos : ∀ x, smoothLieDeriv f V x ≤ 0)
    (hf0 : f 0 = 0) (hf_lip : LocallyLipschitzOn ({0}ᶜ) f)
    (hgradV_lip : LocallyLipschitz (gradient V))
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ici 0)) (_hφ_mono : MonotoneOn φ (Set.Ici 0))
    (hφ0 : φ 0 = 0) (hφ_pos : ∀ r > 0, 0 < φ r)
    (hφ_int : ∀ r₀ > 0, IntervalIntegrable (fun r ↦ (φ r)⁻¹) MeasureTheory.volume 0 r₀)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hLLV : ∀ x ∈ ({y | V y ≤ V x₀} : Set (EuclideanSpace ℝ (Fin n))) \
      {y | smoothLieDeriv f V y = 0},
      ∀ a ∈ setValuedLieDeriv f (smoothLieDeriv f V) x, φ (-smoothLieDeriv f V x) ≤ a) :
    let M : Set (EuclideanSpace ℝ (Fin n)) := {y | smoothLieDeriv f V y = 0}
    let S : Set (EuclideanSpace ℝ (Fin n)) := {y | V y ≤ V x₀}
    let T₀ : ℝ := ∫ v in (0 : ℝ)..(-smoothLieDeriv f V x₀), (φ v)⁻¹
    IsCompact S ∧ IsStronglyInvariant f S ∧ 0 ≤ T₀ ∧
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x → x 0 = x₀ →
        ∀ t ≥ T₀, x t ∈ largestInvariantSubset f (M ∩ S) := by
  intro M S T₀
  have hVW : ∀ y : EuclideanSpace ℝ (Fin n), setValuedLieDeriv f V y = {smoothLieDeriv f V y} := by
    intro y
    have hstrict : HasStrictFDerivAt V (innerSL ℝ (gradient V y)) y := by
      have h1 := (hV.contDiffAt (x := y)).hasStrictFDerivAt
        ((hV.differentiable one_ne_zero y).hasFDerivAt) one_ne_zero
      convert h1 using 1; ext v; simp [gradient, InnerProductSpace.toDual_symm_apply]
    exact setValuedLieDeriv_eq_singleton_of_hasStrictFDerivAt f hstrict
  have hV_nonpos : ∀ y, ∀ a ∈ setValuedLieDeriv f V y, a ≤ 0 := fun y a ha ↦ by
    rw [hVW y, Set.mem_singleton_iff] at ha; exact ha ▸ hLV_nonpos y
  have hS_inv : IsStronglyInvariant f S :=
    isStronglyInvariant_sublevel_of_setValuedLieDeriv_nonpos hf
      (isClarkeRegular_of_contDiff hV) hV_nonpos (V x₀)
  have hLV_lipOn : LocallyLipschitzOn ({0}ᶜ) (smoothLieDeriv f V) :=
    locallyLipschitzOn_smoothLieDeriv hf_lip hgradV_lip
  have hLV_cont : Continuous (smoothLieDeriv f V) :=
    show Continuous (fun x ↦ inner ℝ (gradient V x) (f x)) from hgradV_lip.continuous.inner hf
  have hLV_zero : smoothLieDeriv f V 0 = 0 := by
    rw [smoothLieDeriv_def, hf0, inner_zero_right]
  have hstay_zero : ∀ y : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f y → y 0 ∈ S →
      ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → smoothLieDeriv f V (y t₁) = 0 →
      smoothLieDeriv f V (y t₂) = 0 := by
    intro y hy hy0S t₁ t₂ (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) hLV_t₁
    rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
    · exact hLV_t₁
    by_cases hyt₁_0 : y t₁ = 0
    · rw [eq_zero_of_isOdeSolution_eq_zero_at hf0 huniq hy ht₁ ht₁₂ hyt₁_0, hLV_zero]
    by_contra hne
    have hyt₂_ne : y t₂ ≠ 0 := fun h0 ↦ hne (by rw [h0, hLV_zero])
    have hy_ne : ∀ s ∈ Set.Icc t₁ t₂, y s ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
      fun s hs hys0 ↦ hyt₂_ne (eq_zero_of_isOdeSolution_eq_zero_at hf0 huniq hy
        (ht₁.trans hs.1) hs.2 hys0)
    have hgt0 : 0 < -smoothLieDeriv f V (y t₂) :=
      neg_pos.mpr (lt_of_le_of_ne (hLV_nonpos (y t₂)) hne)
    let g : ℝ → ℝ := fun s ↦ -smoothLieDeriv f V (y s)
    have hg_cont : ContinuousOn g (Set.Ici 0) := (hLV_cont.comp_continuousOn hy.continuousOn).neg
    let Z : Set ℝ := Set.Icc t₁ t₂ ∩ g ⁻¹' {0}
    have hZ_closed : IsClosed Z :=
      (hg_cont.mono (fun _ (hs : _ ∈ Set.Icc t₁ t₂) ↦
        ht₁.trans hs.1)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    set tstar : ℝ := sSup Z
    have htstar_mem : tstar ∈ Z :=
      hZ_closed.csSup_mem ⟨t₁, left_mem_Icc.mpr hlt.le, by simp [g, hLV_t₁]⟩
        ⟨t₂, fun _ hs ↦ hs.1.2⟩
    have htstar_lt : tstar < t₂ := lt_of_le_of_ne htstar_mem.1.2 fun heq ↦ by
      have h0 : g tstar = 0 := htstar_mem.2; rw [heq] at h0; linarith
    have hg_pos_after : ∀ s ∈ Set.Ioc tstar t₂, 0 < g s := fun s hs ↦
      lt_of_le_of_ne (neg_nonneg.mpr (hLV_nonpos (y s))) fun heq ↦ not_lt_of_ge
        (le_csSup ⟨t₂, fun _ (h' : _ ∈ Z) ↦ h'.1.2⟩
          ⟨⟨htstar_mem.1.1.trans hs.1.le, hs.2⟩, heq.symm⟩) hs.1
    have htstar_0 : 0 ≤ tstar := ht₁.trans htstar_mem.1.1
    have hy_ne_star : ∀ s ∈ Set.Icc tstar t₂, y s ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
      fun s hs ↦ hy_ne s ⟨htstar_mem.1.1.trans hs.1, hs.2⟩
    obtain ⟨hac_W, hae_W⟩ := ODE.ae_hasDerivAt_mem_clarkeLieDeriv_of_locallyLipschitzOn_Icc
      hf hy isOpen_compl_singleton hLV_lipOn htstar_0 htstar_lt hy_ne_star
    obtain ⟨dg, hdg_int, hdg_rep⟩ := hac_W
    have hae_dg := (ae_restrict_iff' measurableSet_Icc).mp
      (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt (sub_pos.mpr htstar_lt).le hdg_int hdg_rep)
    have hae_W' := (measurePreserving_add_right volume tstar).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Icc).mp hae_W)
    have hnull : ∀ᵐ u ∂volume, u ≠ (0 : ℝ) := ae_iff.mpr (by simp)
    have hae_nonneg : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Icc 0 (t₂ - tstar))),
        0 ≤ dg u := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hae_dg, hae_W', hnull] with u hu_dg hu_W hu0 hu_icc
      obtain ⟨dW, hdW, hmem⟩ := hu_W ⟨by linarith [hu_icc.1], by linarith [hu_icc.2]⟩
      have hdW_shift : HasDerivAt (fun s ↦ smoothLieDeriv f V (y (tstar + s))) dW u := by
        have hcomp := hdW.comp u ((hasDerivAt_id' u).add_const tstar)
        rw [mul_one] at hcomp
        have heq : (smoothLieDeriv f V ∘ y) ∘ (fun s ↦ s + tstar) =
            fun s ↦ smoothLieDeriv f V (y (tstar + s)) :=
          funext fun s ↦ congrArg (smoothLieDeriv f V) (congrArg y (add_comm s tstar))
        rwa [heq] at hcomp
      rw [(hu_dg hu_icc).unique hdW_shift]
      have hu_pos : 0 < u := lt_of_le_of_ne hu_icc.1 (Ne.symm hu0)
      have hgs : 0 < g (u + tstar) := hg_pos_after (u + tstar) ⟨by linarith, by linarith [hu_icc.2]⟩
      exact (hφ_pos _ hgs).le.trans
        (hLLV (y (u + tstar)) ⟨hS_inv (y 0) hy0S y hy rfl (u + tstar) (by linarith [hu_icc.1]),
          fun h0 ↦ (neg_pos.mp hgs).ne h0⟩ dW hmem)
    have hint_nonneg :=
      intervalIntegral.integral_nonneg_of_ae_restrict (sub_pos.mpr htstar_lt).le hae_nonneg
    have hdiff := hdg_rep (t₂ - tstar) (right_mem_Icc.mpr (sub_pos.mpr htstar_lt).le)
    simp only [add_sub_cancel, add_zero] at hdiff
    have hgtstar : -smoothLieDeriv f V (y tstar) = 0 := htstar_mem.2
    linarith
  have hMS_inv : IsStronglyInvariant f (M ∩ S) := fun y₀ hy₀ y hy hy0 t ht ↦
    ⟨hstay_zero y hy (hy0.symm ▸ hy₀.2) 0 t le_rfl ht (by rw [hy0]; exact hy₀.1),
      hS_inv y₀ hy₀.2 y hy hy0 t ht⟩
  have hg₀_nonneg : 0 ≤ -smoothLieDeriv f V x₀ := neg_nonneg.mpr (hLV_nonpos x₀)
  rcases eq_or_lt_of_le hg₀_nonneg with hg₀0 | hg₀_pos
  · have hT₀0 : T₀ = 0 := by dsimp only [T₀]; rw [← hg₀0, intervalIntegral.integral_same]
    refine ⟨hV_comp (V x₀), hS_inv, le_of_eq hT₀0.symm, fun x hx hx0 t ht ↦ ?_⟩
    have hx₀_E : x 0 ∈ largestInvariantSubset f (M ∩ S) :=
      subset_largestInvariantSubset_of_isStronglyInvariant Subset.rfl hMS_inv
        (by rw [hx0]; exact ⟨neg_eq_zero.mp hg₀0.symm, (le_rfl : V x₀ ≤ V x₀)⟩)
    exact isStronglyInvariant_largestInvariantSubset f (M ∩ S) (x 0) hx₀_E x hx rfl t (hT₀0 ▸ ht)
  · have hT₀_pos : 0 < T₀ := integral_inv_pos_of_pos hφ_cont hφ0 hφ_pos
      (hφ_int (-smoothLieDeriv f V x₀) hg₀_pos) hg₀_pos
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := flowOfUnique f huniq x₀
    have hγ_ode : IsOdeSolution f γ := (flowOfUnique_spec huniq x₀).1
    have hγ0 : γ 0 = x₀ := (flowOfUnique_spec huniq x₀).2
    have hexists_t₁ : ∃ t₁ ∈ Set.Icc 0 T₀, γ t₁ ∈ largestInvariantSubset f (M ∩ S) := by
      by_cases hhit : ∃ t ∈ Set.Icc 0 T₀, γ t = 0
      · obtain ⟨t₁, ht₁_icc, hγt₁0⟩ := hhit
        refine ⟨t₁, ht₁_icc, subset_largestInvariantSubset_of_isStronglyInvariant Subset.rfl hMS_inv
          ⟨?_, hS_inv x₀ (by change V x₀ ≤ V x₀; exact le_rfl) γ hγ_ode hγ0 t₁ ht₁_icc.1⟩⟩
        change smoothLieDeriv f V (γ t₁) = 0
        rw [hγt₁0, hLV_zero]
      · push Not at hhit
        obtain ⟨hac_W, hae_W⟩ := ODE.ae_hasDerivAt_mem_clarkeLieDeriv_of_locallyLipschitzOn_Icc
          hf hγ_ode isOpen_compl_singleton hLV_lipOn le_rfl hT₀_pos (fun t ht ↦ hhit t ht)
        let g : ℝ → ℝ := fun s ↦ -smoothLieDeriv f V (γ s)
        have hT₀_eq : (∫ r in (0 : ℝ)..(g 0), (φ r)⁻¹) = T₀ := by
          dsimp only [g, T₀]; rw [hγ0]
        have hg_ac : ODE.IsAbsolutelyContinuousOn g 0 (∫ r in (0 : ℝ)..(g 0), (φ r)⁻¹) := by
          rw [hT₀_eq]
          obtain ⟨dg, hdg_int, hdg_rep⟩ := hac_W
          rw [sub_zero] at hdg_int hdg_rep
          refine ⟨fun s ↦ -dg s, hdg_int.neg, fun s hs ↦ ?_⟩
          have h1 := hdg_rep s hs
          simp only [zero_add] at h1
          dsimp only [g]
          rw [intervalIntegral.integral_neg, h1]
          ring
        have hg_deriv : ∀ᵐ s ∂(MeasureTheory.volume.restrict
            (Set.Icc (0 : ℝ) (∫ r in (0 : ℝ)..(g 0), (φ r)⁻¹))),
            ∃ g' : ℝ, HasDerivAt g g' s ∧ (0 < g s → g' ≤ -φ (g s)) := by
          rw [hT₀_eq, ae_restrict_iff' measurableSet_Icc]
          rw [ae_restrict_iff' measurableSet_Icc] at hae_W
          filter_upwards [hae_W] with s hs hs_mem
          obtain ⟨dW, hdW, hmem⟩ := hs hs_mem
          exact ⟨-dW, hdW.neg, fun hpos ↦ neg_le_neg (hLLV (γ s)
            ⟨hS_inv x₀ (le_rfl : V x₀ ≤ V x₀) γ hγ_ode hγ0 s hs_mem.1,
              fun h0 ↦ (neg_pos.mp hpos).ne h0⟩ dW hmem)⟩
        obtain ⟨t₁, ht₁_icc, hgt₁0⟩ := exists_zero_le_integral_inv_of_ac_ae_deriv_le_neg_on_Icc
          (by change 0 < -smoothLieDeriv f V (γ 0); rw [hγ0]; exact hg₀_pos)
          (fun s _ ↦ neg_nonneg.mpr (hLV_nonpos (γ s)))
          hg_ac hφ_cont hφ0 hφ_pos hφ_int hg_deriv
        rw [hT₀_eq] at ht₁_icc
        exact ⟨t₁, ht₁_icc, subset_largestInvariantSubset_of_isStronglyInvariant Subset.rfl hMS_inv
          ⟨neg_eq_zero.mp hgt₁0,
            hS_inv x₀ (by change V x₀ ≤ V x₀; exact le_rfl) γ hγ_ode hγ0 t₁ ht₁_icc.1⟩⟩
    obtain ⟨t₁, ht₁_icc, hγt₁_E⟩ := hexists_t₁
    have ht₁_le : t₁ ≤ T₀ := ht₁_icc.2
    refine ⟨hV_comp (V x₀), hS_inv, hT₀_pos.le, fun x hx hx0 t ht ↦ ?_⟩
    rw [flowOfUnique_eq_of_isOdeSolution huniq hx hx0 (hT₀_pos.le.trans ht)]
    simpa [sub_add_cancel] using isStronglyInvariant_largestInvariantSubset f (M ∩ S) (γ t₁)
      hγt₁_E (fun u ↦ γ (u + t₁)) (hγ_ode.shift ht₁_icc.1) (by rw [zero_add])
      (t - t₁) (by linarith)

/-- **Theorem 3 (`\label{thm: FxTS LaSalle second order}`, lines 394–409)**:
Assume $f$ is continuous with $f(0) = 0$, unique forward solutions, and locally Lipschitz on
$\mathbb{R}^n \setminus \{0\}$, $V : \mathbb{R}^n \to \mathbb{R}$ is $C^1$ with compact sublevel
sets, locally Lipschitz gradient $\nabla V$, and $L_f V(x) \le 0$ for all $x$, and let
$M = \{x \mid L_f V(x) = 0\}$. Let $\phi : \mathbb{R}_+ \to \mathbb{R}_+$ be continuous and
monotone on $[0, \infty)$ with $\phi(0) = 0$, $\phi(r) > 0$ for $r > 0$, and
$\int_0^{r_0} \frac{dr}{\phi(r)} < \infty$ for all $r_0 > 0$. If
$\min \tilde{L}_f(L_f V)(x) \ge \phi(-L_f V(x))$ for all $x \notin M$, then:
(a) For every $x_0 \in \mathbb{R}^n$, $S = \{x \mid V(x) \le V(x_0)\}$ is compact and strongly
    invariant, and every solution starting at $x_0$ enters the largest strongly invariant
    subset $E \subseteq M \cap S$ by time $T_0 = \int_0^{-L_f V(x_0)} \frac{dv}{\phi(v)}$ and
    remains there;
(b) If moreover $\int_0^{r_0} \frac{dr}{\phi(r)} \le T_M$ for all $r_0 \ge 0$ ($T_M > 0$), then
    every solution starting at any $x_0 \in \mathbb{R}^n$ enters $E \subseteq M \cap S$ by time
    $T_M$ and remains there. -/
theorem exists_invariant_and_finiteTime_convergence_second_order_lasalle {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (huniq : HasUniqueForwardSolutions f)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 1 V)
    (hV_comp : ∀ c : ℝ, IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c})
    (hLV_nonpos : ∀ x, smoothLieDeriv f V x ≤ 0)
    (hf0 : f 0 = 0) (hf_lip : LocallyLipschitzOn ({0}ᶜ) f)
    (hgradV_lip : LocallyLipschitz (gradient V))
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ici 0)) (_hφ_mono : MonotoneOn φ (Set.Ici 0))
    (hφ0 : φ 0 = 0) (hφ_pos : ∀ r > 0, 0 < φ r)
    (hφ_int : ∀ r₀ > 0, IntervalIntegrable (fun r ↦ (φ r)⁻¹) MeasureTheory.volume 0 r₀)
    (hLLV : ∀ x : EuclideanSpace ℝ (Fin n), smoothLieDeriv f V x ≠ 0 →
      ∀ a ∈ setValuedLieDeriv f (smoothLieDeriv f V) x, φ (-smoothLieDeriv f V x) ≤ a) :
    let M : Set (EuclideanSpace ℝ (Fin n)) := {y | smoothLieDeriv f V y = 0}
    (∀ x₀ : EuclideanSpace ℝ (Fin n),
      let S : Set (EuclideanSpace ℝ (Fin n)) := {y | V y ≤ V x₀}
      let T₀ : ℝ := ∫ v in (0 : ℝ)..(-smoothLieDeriv f V x₀), (φ v)⁻¹
      IsCompact S ∧ IsStronglyInvariant f S ∧ 0 ≤ T₀ ∧
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x → x 0 = x₀ →
          ∀ t ≥ T₀, x t ∈ largestInvariantSubset f (M ∩ S)) ∧
    (∀ T_M > 0, (∀ r₀ ≥ 0, ∫ r in (0 : ℝ)..r₀, (φ r)⁻¹ ≤ T_M) →
      ∀ x₀ : EuclideanSpace ℝ (Fin n),
        let S : Set (EuclideanSpace ℝ (Fin n)) := {y | V y ≤ V x₀}
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x → x 0 = x₀ →
          ∀ t ≥ T_M, x t ∈ largestInvariantSubset f (M ∩ S)) :=
  ⟨fun x₀ ↦ exists_invariant_and_finiteTime_convergence_second_order_lasalle_sublevel
      hf huniq hV hV_comp hLV_nonpos hf0 hf_lip hgradV_lip hφ_cont _hφ_mono hφ0 hφ_pos hφ_int x₀
      (fun x hx ↦ hLLV x hx.2),
    fun _T_M _ hTM_bd x₀ x hx hx0 t ht ↦
      (exists_invariant_and_finiteTime_convergence_second_order_lasalle_sublevel
        hf huniq hV hV_comp hLV_nonpos hf0 hf_lip hgradV_lip hφ_cont _hφ_mono hφ0 hφ_pos hφ_int x₀
        (fun x hx ↦ hLLV x hx.2)).2.2.2 x hx hx0 t
        ((hTM_bd (-smoothLieDeriv f V x₀) (neg_nonneg.mpr (hLV_nonpos x₀))).trans ht)⟩

end SecondOrderLaSalle

end Papers.arxiv_2603_22802
