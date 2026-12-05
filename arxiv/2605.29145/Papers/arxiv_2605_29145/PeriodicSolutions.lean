module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Maroncelli, "On the solvability of
   the discrete nonlinear Schrodinger equation with subcubic potential", arXiv:2605.29145 (v1),
   https://arxiv.org/abs/2605.29145v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BrouwerDegree.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_29145.Operators

import PaperLib.Analysis.BrouwerDegree.BorsukExt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Periodic and Steady-State Solvability of the Discrete Nonlinear Schrödinger Equation

This module formalizes the topological-degree existence theory, steady-state reduction, and
subcubic power-nonlinearity examples for the discrete nonlinear Schrödinger equation (DNLS) on
periodic two-dimensional lattices, proved under standard Lean axioms.

Given periods $T, K \in \mathbb{N}$ with $T \ge 1$ and $K \ge 2$, real parameters
$\beta, \varepsilon \in \mathbb{R}$ and $\gamma \in \mathbb{R} \setminus \{0\}$, and a continuous
$T$-time-periodic potential $g : \mathbb{Z} \times \mathbb{C} \to \mathbb{C}$ satisfying the
subcubic growth condition
$$
  \lim_{|z| \to \infty} \frac{g(t, z)}{|z|^3} = 0 \qquad \text{for every } t \in \mathbb{Z},
$$
we reformulate the $(T, K)$-periodic DNLS problem on the finite-dimensional Banach space $X_{T,K}$
(`PeriodicSpace T K`) via the shifted invertible linear operator $A = L - sI$ ($s > \|L\|$),
establish oddness of the Brouwer degree of the leading cubic perturbation $S = I - A^{-1} F$ on
large balls via Borsuk's odd-mapping theorem, compare $S$ with the full operator
$Q = S - A^{-1}(G - sI)$ via subcubic upper bounds and superlinear lower bounds, and deduce the
existence of $(T, K)$-periodic lattice solutions and $K$-periodic spatial steady states.

## Main declarations

* `Papers.arxiv_2605_29145.periodicBrouwerDegree`,
  `Papers.arxiv_2605_29145.exists_zero_of_periodicBrouwerDegree_ne_zero`,
  `Papers.arxiv_2605_29145.periodicBrouwerDegree_homotopy_invariance`,
  `Papers.arxiv_2605_29145.odd_periodicBrouwerDegree_of_odd`,
  `Papers.arxiv_2605_29145.periodicBrouwerDegree_ball_eq_of_norm_sub_lt`:
  integer-valued Brouwer degree $\mathrm{deg}(f, \Omega, 0)$ on $X_{T,K}$ together with zero
  existence, boundary-avoiding homotopy invariance, Borsuk's odd-mapping theorem, and affine
  segment comparison on open balls.
* `Papers.arxiv_2605_29145.notMem_spectrum_linearOpCLM_of_norm_lt`:
  for any real shift $s > \|L\|$, $s$ does not belong to the Banach-algebra spectrum
  $\sigma(L) \subseteq \mathbb{C}$ of `linearOpCLM β ε`.
* `Papers.arxiv_2605_29145.resolventCubicOp`,
  `Papers.arxiv_2605_29145.resolventForcingOp`,
  `Papers.arxiv_2605_29145.oddDegreeOp`,
  `Papers.arxiv_2605_29145.fullDegreeOp`,
  `Papers.arxiv_2605_29145.isDNLSSolution_iff_fixedPoint`,
  `Papers.arxiv_2605_29145.isDNLSSolution_iff_fullDegreeOp_eq_zero`:
  resolvent operators $P = A^{-1}F$, $H = A^{-1}(G - sI)$, $S = I - P$, and $Q = S - H$, and
  equivalence of $(T, K)$-periodic DNLS solvability with $\varphi = P(\varphi) + H(\varphi)$ and
  $Q(\varphi) = 0$.
* `Papers.arxiv_2605_29145.odd_periodicBrouwerDegree_oddDegreeOp_ball`,
  `Papers.arxiv_2605_29145.exists_resolventForcingOp_upper_bound`,
  `Papers.arxiv_2605_29145.norm_oddDegreeOp_lower_bound`,
  `Papers.arxiv_2605_29145.tendsto_cubic_ratio_atTop`,
  `Papers.arxiv_2605_29145.exists_radius_norm_resolventForcingOp_lt_oddDegreeOp`:
  Borsuk degree parity of $S$ on large balls, subcubic upper bound
  $\|H(\varphi)\| \le B + C\|\varphi\| + D\|\varphi\|^3$, superlinear lower bound
  $2D\|\varphi\|^3 - \|\varphi\| \le \|S(\varphi)\|$, asymptotic ratio limit $2$, and large-sphere
  dominance $\|H(\varphi)\| < \|S(\varphi)\|$.
* `Papers.arxiv_2605_29145.tendsto_subcubic_complex_iff_norm`,
  `Papers.arxiv_2605_29145.exists_periodicSpace_solution_dnls`,
  `Papers.arxiv_2605_29145.exists_periodic_solution_dnls`,
  `Papers.arxiv_2605_29145.exists_periodic_solution_dnls_of_norm_tendsto`:
  equivalence of complex and modulus subcubic growth conditions at infinity and existence of
  $(T, K)$-periodic solutions to the discrete nonlinear Schrödinger equation.
* `Papers.arxiv_2605_29145.exists_periodic_steadyState_dnls`,
  `Papers.arxiv_2605_29145.not_exists_periodic_steadyState_dnls_gamma_zero`:
  existence of $K$-periodic steady-state DNLS solutions when $\gamma \neq 0$, together with a
  counterexample showing nonexistence of $K$-periodic steady states at $\gamma = 0$.
* `Papers.arxiv_2605_29145.principalPowerPotential`,
  `Papers.arxiv_2605_29145.not_continuous_principalPowerPotential_half`,
  `Papers.arxiv_2605_29145.radialPowerPotential`,
  `Papers.arxiv_2605_29145.modulusPowerPotential`,
  `Papers.arxiv_2605_29145.exists_periodic_solution_dnls_radialPower`,
  `Papers.arxiv_2605_29145.exists_periodic_solution_dnls_modulusPower`,
  `Papers.arxiv_2605_29145.exists_periodic_solution_dnls_natPower`,
  `Papers.arxiv_2605_29145.intended_domain_nontrivial_dnls_solution`:
  subcubic power-nonlinearity analysis (algebraic periodicity and uniform subcubic decay of
  $f(t) z^r$, branch-cut discontinuity of the principal complex power at $r = 1/2$, continuous
  radial, modulus, and integer-power realizations), and a non-constant $(2, 3)$-periodic witness.

## Source correspondence

* Section 2.1.1, Brouwer degree properties (a)–(d): `periodicBrouwerDegree`,
  `exists_zero_of_periodicBrouwerDegree_ne_zero`, `periodicBrouwerDegree_homotopy_invariance`,
  `odd_periodicBrouwerDegree_of_odd`, and `odd_periodicBrouwerDegree_ball_of_odd` (built on
  `TauCeti.brouwerDegree` over finite-dimensional real normed spaces including
  `EuclideanSpace ℝ (Fin n)` and `PeriodicSpace T K`).
* Section 2.1.1, Theorem 2.5 and Equations (2.7)–(2.11):
  `notMem_spectrum_linearOpCLM_of_norm_lt`, `resolventCubicOp`,
  `resolventForcingOp`, `oddDegreeOp`, `fullDegreeOp`, `isDNLSSolution_iff_fixedPoint`,
  `isDNLSSolution_iff_fullDegreeOp_eq_zero`, `odd_periodicBrouwerDegree_oddDegreeOp_ball`,
  `exists_resolventForcingOp_upper_bound`, `norm_oddDegreeOp_lower_bound`,
  `tendsto_cubic_ratio_atTop`, `exists_radius_norm_resolventForcingOp_lt_oddDegreeOp`,
  `exists_periodicSpace_solution_dnls`, and `exists_periodic_solution_dnls`.
* Section 2.2, Proposition 2.6 and Equation (2.12):
  `exists_periodic_steadyState_dnls` and `not_exists_periodic_steadyState_dnls_gamma_zero`.
* Section 2.3, subcubic power example: `principalPowerPotential`,
  `isTimePeriodic_principalPowerPotential`, `uniform_subcubic_principalPowerPotential`,
  `not_continuous_principalPowerPotential_half`, `radialPowerPotential`, `modulusPowerPotential`,
  `exists_periodic_solution_dnls_radialPower`, `exists_periodic_solution_dnls_modulusPower`, and
  `exists_periodic_solution_dnls_natPower`.

## Formalization Notes

* In Section 2.2 (`arXiv:2605.29145v1`), the prose preceding Equation (2.12) relaxes the standing
  hypothesis $\gamma \neq 0$ to $\gamma \in \mathbb{R}$, and Proposition 2.6 states existence of a
  $K$-periodic steady-state solution without assuming $\gamma \neq 0$ (invoking Theorem 2.5 in its
  proof). When $\gamma = 0$, the constant continuous subcubic nonlinearity $h(z) = 1$ admits no
  $K$-periodic solution for any $K \ge 2$ and $\varepsilon \in \mathbb{R}$ because the periodic
  discrete Laplacian sums to zero over a period (`not_exists_periodic_steadyState_dnls_gamma_zero`).
  Retaining the paper's standing hypothesis $\gamma \neq 0$ yields the sharp statement proved in
  `exists_periodic_steadyState_dnls`.
* In Section 2.3 (`arXiv:2605.29145v1`), the example $g(t, z) = f(t) z^r$ ($0 < r < 3$) is written
  with complex argument $z \in \mathbb{C}$. For non-integer exponents such as $r = 1/2$, the
  principal complex power $z \mapsto z^r$ is discontinuous across the negative real axis
  (`not_continuous_principalPowerPotential_half`), so the standing continuity hypothesis on $g$ is
  not met by the principal branch on $\mathbb{C}$, whereas the continuous radial power
  $f(t)|z|^{r-1}z$ (`exists_periodic_solution_dnls_radialPower`), the scalar modulus power
  $f(t)|z|^r$ (`exists_periodic_solution_dnls_modulusPower`), and integer powers $f(t)z^n$ with
  $n \in \{0, 1, 2\}$ (`exists_periodic_solution_dnls_natPower`) satisfy all hypotheses and admit
  $(T, K)$-periodic solutions.
-/

public section

namespace Papers.arxiv_2605_29145

/-! ### Brouwer degree on $X_{T,K}$ and affine homotopy invariance -/

/-- Integer-valued Brouwer degree $\mathrm{deg}(f, \Omega, 0) \in \mathbb{Z}$ at the origin for a
map $f : X_{T,K} \to X_{T,K}$ on a domain $\Omega \subseteq X_{T,K}$, where $X_{T,K}$
(`PeriodicSpace T K`) is viewed as a finite-dimensional real normed space of dimension $2 T K$. -/
noncomputable def periodicBrouwerDegree {T K : ℕ} [NeZero T] [NeZero K]
    (f : PeriodicSpace T K → PeriodicSpace T K) (Ω : Set (PeriodicSpace T K)) : ℤ :=
  TauCeti.brouwerDegree f Ω 0

/-- Explicit unfolding of `periodicBrouwerDegree` as `TauCeti.brouwerDegree f Ω 0`. -/
theorem periodicBrouwerDegree_def {T K : ℕ} [NeZero T] [NeZero K]
    (f : PeriodicSpace T K → PeriodicSpace T K) (Ω : Set (PeriodicSpace T K)) :
    periodicBrouwerDegree f Ω = TauCeti.brouwerDegree f Ω 0 := by rfl

/-- Zero-existence property of the Brouwer degree on $X_{T,K}$: if
`periodicBrouwerDegree f Ω ≠ 0`, then $f(\varphi) = 0$ for some $\varphi \in \Omega$. -/
theorem exists_zero_of_periodicBrouwerDegree_ne_zero {T K : ℕ} [NeZero T] [NeZero K]
    {f : PeriodicSpace T K → PeriodicSpace T K} {Ω : Set (PeriodicSpace T K)}
    (hdeg : periodicBrouwerDegree f Ω ≠ 0) :
    ∃ φ ∈ Ω, f φ = 0 :=
  TauCeti.exists_mem_and_eq_of_brouwerDegree_ne_zero hdeg

/-- Homotopy invariance of `periodicBrouwerDegree`: if $\Omega \subseteq X_{T,K}$ is open and
bounded, $H : X_{T,K} \times \mathbb{R} \to X_{T,K}$ is continuous on
$\overline{\Omega} \times [0, 1]$, and $H(\varphi, t) \neq 0$ for all
$\varphi \in \partial \Omega$ and $t \in [0, 1]$, then
$\mathrm{deg}(H(\cdot, t), \Omega, 0)$ is independent of $t \in [0, 1]$. -/
theorem periodicBrouwerDegree_homotopy_invariance {T K : ℕ} [NeZero T] [NeZero K]
    {H : PeriodicSpace T K × ℝ → PeriodicSpace T K} {Ω : Set (PeriodicSpace T K)}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hH : ContinuousOn H (closure Ω ×ˢ Set.Icc (0 : ℝ) 1))
    (hne : ∀ φ ∈ frontier Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (φ, t) ≠ 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
    periodicBrouwerDegree (fun φ ↦ H (φ, t₁)) Ω =
      periodicBrouwerDegree (fun φ ↦ H (φ, t₂)) Ω := by
  let seg : ℝ → ℝ := fun s ↦ (1 - s) * t₁ + s * t₂
  have hseg_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, seg s ∈ Set.Icc (0 : ℝ) 1 := by
    rintro s ⟨hs0, hs1⟩
    exact ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩
  let H' : ℝ × PeriodicSpace T K → PeriodicSpace T K := fun sx ↦ H (sx.2, seg sx.1)
  have hmap_cont : Continuous fun sx : ℝ × PeriodicSpace T K ↦ (sx.2, seg sx.1) :=
    continuous_snd.prodMk (((continuous_const.sub continuous_fst).mul continuous_const).add
      (continuous_fst.mul continuous_const))
  have hH' : ContinuousOn H' (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
    hH.comp hmap_cont.continuousOn fun sx hsx ↦ ⟨hsx.2, hseg_mem sx.1 hsx.1⟩
  have hne' : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ φ ∈ frontier Ω, H' (s, φ) ≠ 0 :=
    fun s hs φ hφ ↦ hne φ hφ (seg s) (hseg_mem s hs)
  have heq := TauCeti.brouwerDegree_eq_of_homotopyOn hΩ hbdd hH' hne'
  have h0 : (fun φ ↦ H' (0, φ)) = fun φ ↦ H (φ, t₁) := by
    funext φ; dsimp only [H', seg]; ring_nf
  have h1 : (fun φ ↦ H' (1, φ)) = fun φ ↦ H (φ, t₂) := by
    funext φ; dsimp only [H', seg]; ring_nf
  rw [periodicBrouwerDegree_def, periodicBrouwerDegree_def, ← h0, ← h1]
  exact heq

/-- Borsuk's odd-mapping theorem on $X_{T,K}$: if $\Omega \subseteq X_{T,K}$ is a bounded open
symmetric neighborhood of $0$, $f : X_{T,K} \to X_{T,K}$ is continuous on $\overline{\Omega}$ and
odd on $\partial \Omega$, and $f(\varphi) \neq 0$ for all $\varphi \in \partial \Omega$, then
`periodicBrouwerDegree f Ω` is an odd integer. -/
theorem odd_periodicBrouwerDegree_of_odd {T K : ℕ} [NeZero T] [NeZero K]
    {f : PeriodicSpace T K → PeriodicSpace T K} {Ω : Set (PeriodicSpace T K)}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (h0 : (0 : PeriodicSpace T K) ∈ Ω)
    (hsym : ∀ φ ∈ Ω, -φ ∈ Ω) (hf : ContinuousOn f (closure Ω))
    (hodd : ∀ φ ∈ frontier Ω, f (-φ) = -f φ)
    (hne : ∀ φ ∈ frontier Ω, f φ ≠ 0) :
    Odd (periodicBrouwerDegree f Ω) :=
  BrouwerDegree.odd_brouwerDegree_of_symmetric_of_odd hΩ hbdd h0 hsym hf hodd hne

/-- Borsuk's odd-mapping theorem specialized to an open ball $B_R(0) \subseteq X_{T,K}$ ($R > 0$)
for a continuous globally odd map nonvanishing on the sphere of radius $R$. -/
theorem odd_periodicBrouwerDegree_ball_of_odd {T K : ℕ} [NeZero T] [NeZero K]
    {f : PeriodicSpace T K → PeriodicSpace T K} {R : ℝ} (hR : 0 < R)
    (hf : Continuous f) (hodd : ∀ φ, f (-φ) = -f φ)
    (hne : ∀ φ : PeriodicSpace T K, ‖φ‖ = R → f φ ≠ 0) :
    Odd (periodicBrouwerDegree f (Metric.ball 0 R)) :=
  BrouwerDegree.odd_brouwerDegree_ball_of_odd hR hf.continuousOn (fun φ _ ↦ hodd φ)
    (fun φ hφ ↦ hne φ (mem_sphere_zero_iff_norm.mp hφ))

/-- Pointwise norm lower bound along the affine homotopy $(1 - t) S(\varphi) + t Q(\varphi)$ for
$t \in [0, 1]$ when $\|S(\varphi) - Q(\varphi)\| < \|S(\varphi)\|$. -/
theorem norm_affine_segment_pos_of_norm_sub_lt {T K : ℕ} [NeZero T] [NeZero K]
    {u v : PeriodicSpace T K} (hlt : ‖u - v‖ < ‖u‖) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < ‖(1 - t) • u + t • v‖ := by
  have hrew : (1 - t) • u + t • v = u - t • (u - v) := by module
  have htri : ‖u‖ - ‖t • (u - v)‖ ≤ ‖u - t • (u - v)‖ := norm_sub_norm_le u (t • (u - v))
  have ht_norm : ‖t • (u - v)‖ = t * ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
  have hmul : t * ‖u - v‖ ≤ ‖u - v‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
  rw [hrew]
  linarith

/-- Affine homotopy comparison on open balls $B_R(0) \subseteq X_{T,K}$: if $S$ and $Q$ are
continuous on $\overline{B_R(0)}$ and $\|S(\varphi) - Q(\varphi)\| < \|S(\varphi)\|$ whenever
$\|\varphi\| = R$, then `periodicBrouwerDegree Q (Metric.ball 0 R)` equals
`periodicBrouwerDegree S (Metric.ball 0 R)`. -/
theorem periodicBrouwerDegree_ball_eq_of_norm_sub_lt {T K : ℕ} [NeZero T] [NeZero K]
    {S Q : PeriodicSpace T K → PeriodicSpace T K} {R : ℝ}
    (hS : ContinuousOn S (Metric.closedBall 0 R))
    (hQ : ContinuousOn Q (Metric.closedBall 0 R))
    (hlt : ∀ φ : PeriodicSpace T K, ‖φ‖ = R → ‖S φ - Q φ‖ < ‖S φ‖) :
    periodicBrouwerDegree Q (Metric.ball 0 R) =
      periodicBrouwerDegree S (Metric.ball 0 R) := by
  let H : PeriodicSpace T K × ℝ → PeriodicSpace T K :=
    fun φt ↦ (1 - φt.2) • S φt.1 + φt.2 • Q φt.1
  have hS_cl : ContinuousOn S (closure (Metric.ball (0 : PeriodicSpace T K) R)) :=
    hS.mono Metric.closure_ball_subset_closedBall
  have hQ_cl : ContinuousOn Q (closure (Metric.ball (0 : PeriodicSpace T K) R)) :=
    hQ.mono Metric.closure_ball_subset_closedBall
  have hH : ContinuousOn H
      (closure (Metric.ball (0 : PeriodicSpace T K) R) ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((continuousOn_const.sub continuousOn_snd).smul
      (hS_cl.comp continuousOn_fst Set.mapsTo_fst_prod)).add
      (continuousOn_snd.smul (hQ_cl.comp continuousOn_fst Set.mapsTo_fst_prod))
  have hne : ∀ φ ∈ frontier (Metric.ball (0 : PeriodicSpace T K) R),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, H (φ, t) ≠ 0 := by
    intro φ hφ t ht
    have hnormR : ‖φ‖ = R :=
      mem_sphere_zero_iff_norm.mp (Metric.frontier_ball_subset_sphere hφ)
    exact norm_pos_iff.mp (norm_affine_segment_pos_of_norm_sub_lt (hlt φ hnormR) ht)
  have hdeg := periodicBrouwerDegree_homotopy_invariance Metric.isOpen_ball Metric.isBounded_ball
    hH hne ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  have h0 : (fun φ ↦ H (φ, 0)) = S := by funext φ; dsimp only [H]; simp
  have h1 : (fun φ ↦ H (φ, 1)) = Q := by funext φ; dsimp only [H]; simp
  rwa [h1, h0] at hdeg

/-! ### Banach-algebra spectrum step and resolvent operators $P$, $H$, $S$, $Q$ -/

/-- For any real shift $s > \|L\|$, the scalar $(s : \mathbb{C})$ does not belong to the
Banach-algebra spectrum $\sigma(L)$ of the continuous linear DNLS operator
$L = \mathrm{linearOpCLM}\,\beta\,\varepsilon$ on $X_{T,K}$. -/
theorem notMem_spectrum_linearOpCLM_of_norm_lt {T K : ℕ} [NeZero T] [NeZero K]
    (β ε s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s) :
    (s : ℂ) ∉ spectrum ℂ (linearOpCLM (T := T) (K := K) β ε) := by
  rw [spectrum.notMem_iff]
  let A := shiftedLinearOpCLE (T := T) (K := K) β ε s hs
  let u : PeriodicSpace T K →L[ℂ] PeriodicSpace T K :=
    algebraMap ℂ (PeriodicSpace T K →L[ℂ] PeriodicSpace T K) (s : ℂ) - linearOpCLM β ε
  let v : PeriodicSpace T K →L[ℂ] PeriodicSpace T K := -(A.symm : PeriodicSpace T K →L[ℂ] _)
  have hu_eq : u = -(A : PeriodicSpace T K →L[ℂ] PeriodicSpace T K) := by
    ext φ ⟨t, k⟩
    simp [u, A, Algebra.algebraMap_eq_smul_one, neg_sub]
  refine ⟨⟨u, v, ?_, ?_⟩, rfl⟩
  · rw [hu_eq]
    ext φ ⟨t, k⟩
    simp [v]
  · rw [hu_eq]
    ext φ ⟨t, k⟩
    simp [v]

/-- Resolvent-cubic operator $P : X_{T,K} \to X_{T,K}$ given by $P(\varphi) = A^{-1} F(\varphi)$,
where $A = L - sI$ (`shiftedLinearOpCLE β ε s hs`) for $s > \|L\|$. -/
noncomputable def resolventCubicOp {T K : ℕ} [NeZero T] [NeZero K]
    (β ε γ s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s)
    (φ : PeriodicSpace T K) : PeriodicSpace T K :=
  (shiftedLinearOpCLE β ε s hs).symm (cubicOp γ φ)

/-- Explicit unfolding of `resolventCubicOp`. -/
@[grind =]
theorem resolventCubicOp_apply {T K : ℕ} [NeZero T] [NeZero K]
    (β ε γ s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s)
    (φ : PeriodicSpace T K) :
    resolventCubicOp β ε γ s hs φ = (shiftedLinearOpCLE β ε s hs).symm (cubicOp γ φ) := by rfl

/-- The resolvent-cubic operator $P = A^{-1} F$ is odd: $P(-\varphi) = -P(\varphi)$. -/
@[simp]
theorem resolventCubicOp_neg {T K : ℕ} [NeZero T] [NeZero K]
    (β ε γ s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s)
    (φ : PeriodicSpace T K) :
    resolventCubicOp β ε γ s hs (-φ) = -resolventCubicOp β ε γ s hs φ := by
  rw [resolventCubicOp_apply, cubicOp_neg, map_neg, resolventCubicOp_apply]

/-- Continuity of `resolventCubicOp` on $X_{T,K}$. -/
@[fun_prop]
theorem continuous_resolventCubicOp {T K : ℕ} [NeZero T] [NeZero K]
    (β ε γ s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s) :
    Continuous (resolventCubicOp (T := T) (K := K) β ε γ s hs) :=
  (shiftedLinearOpCLE β ε s hs).symm.continuous.comp (continuous_cubicOp γ)

/-- Resolvent-forcing operator $H : X_{T,K} \to X_{T,K}$ given by
$H(\varphi) = A^{-1}(G(\varphi) - s\varphi)$, where $A = L - sI$ (`shiftedLinearOpCLE β ε s hs`). -/
noncomputable def resolventForcingOp {T K : ℕ} [NeZero T] [NeZero K]
    (β ε s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s)
    (g : ℤ × ℂ → ℂ) (hg_per : IsTimePeriodic T g)
    (φ : PeriodicSpace T K) : PeriodicSpace T K :=
  (shiftedLinearOpCLE β ε s hs).symm (nemitskiiOp g hg_per φ - (s : ℂ) • φ)

/-- Explicit unfolding of `resolventForcingOp`. -/
@[simp, grind =]
theorem resolventForcingOp_apply {T K : ℕ} [NeZero T] [NeZero K]
    (β ε s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s)
    (g : ℤ × ℂ → ℂ) (hg_per : IsTimePeriodic T g) (φ : PeriodicSpace T K) :
    resolventForcingOp β ε s hs g hg_per φ =
      (shiftedLinearOpCLE β ε s hs).symm (nemitskiiOp g hg_per φ - (s : ℂ) • φ) := by rfl

/-- Continuity of `resolventForcingOp` on $X_{T,K}$ when $g$ is continuous. -/
@[fun_prop]
theorem continuous_resolventForcingOp {T K : ℕ} [NeZero T] [NeZero K]
    (β ε s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s)
    (g : ℤ × ℂ → ℂ) (hg_per : IsTimePeriodic T g) (hg_cont : Continuous g) :
    Continuous (resolventForcingOp (T := T) (K := K) β ε s hs g hg_per) :=
  (shiftedLinearOpCLE β ε s hs).symm.continuous.comp
    ((continuous_nemitskiiOp g hg_per hg_cont).sub (continuous_id.const_smul (s : ℂ)))

/-- Odd leading operator $S : X_{T,K} \to X_{T,K}$ given by
$S(\varphi) = \varphi - P(\varphi) = \varphi - A^{-1} F(\varphi)$. -/
noncomputable def oddDegreeOp {T K : ℕ} [NeZero T] [NeZero K]
    (β ε γ s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s)
    (φ : PeriodicSpace T K) : PeriodicSpace T K :=
  φ - resolventCubicOp β ε γ s hs φ

/-- Explicit unfolding of `oddDegreeOp`. -/
theorem oddDegreeOp_def {T K : ℕ} [NeZero T] [NeZero K]
    (β ε γ s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s)
    (φ : PeriodicSpace T K) :
    oddDegreeOp β ε γ s hs φ = φ - resolventCubicOp β ε γ s hs φ := by rfl

/-- The operator $S = I - P$ is odd: $S(-\varphi) = -S(\varphi)$. -/
@[simp]
theorem oddDegreeOp_neg {T K : ℕ} [NeZero T] [NeZero K]
    (β ε γ s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s)
    (φ : PeriodicSpace T K) :
    oddDegreeOp β ε γ s hs (-φ) = -oddDegreeOp β ε γ s hs φ := by
  rw [oddDegreeOp_def, oddDegreeOp_def, resolventCubicOp_neg]
  abel

/-- Continuity of `oddDegreeOp` on $X_{T,K}$. -/
@[fun_prop]
theorem continuous_oddDegreeOp {T K : ℕ} [NeZero T] [NeZero K]
    (β ε γ s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s) :
    Continuous (oddDegreeOp (T := T) (K := K) β ε γ s hs) :=
  continuous_id.sub (continuous_resolventCubicOp β ε γ s hs)

/-- Full DNLS degree operator $Q : X_{T,K} \to X_{T,K}$ given by
$Q(\varphi) = S(\varphi) - H(\varphi) =
\varphi - A^{-1} F(\varphi) - A^{-1}(G(\varphi) - s\varphi)$. -/
noncomputable def fullDegreeOp {T K : ℕ} [NeZero T] [NeZero K]
    (β ε γ s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s)
    (g : ℤ × ℂ → ℂ) (hg_per : IsTimePeriodic T g)
    (φ : PeriodicSpace T K) : PeriodicSpace T K :=
  oddDegreeOp β ε γ s hs φ - resolventForcingOp β ε s hs g hg_per φ

/-- Explicit unfolding of `fullDegreeOp`. -/
theorem fullDegreeOp_def {T K : ℕ} [NeZero T] [NeZero K]
    (β ε γ s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s)
    (g : ℤ × ℂ → ℂ) (hg_per : IsTimePeriodic T g) (φ : PeriodicSpace T K) :
    fullDegreeOp β ε γ s hs g hg_per φ =
      oddDegreeOp β ε γ s hs φ - resolventForcingOp β ε s hs g hg_per φ := by rfl

/-- Algebraic difference identity $S(\varphi) - Q(\varphi) = H(\varphi)$. -/
@[simp, grind =]
theorem oddDegreeOp_sub_fullDegreeOp {T K : ℕ} [NeZero T] [NeZero K]
    (β ε γ s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s)
    (g : ℤ × ℂ → ℂ) (hg_per : IsTimePeriodic T g) (φ : PeriodicSpace T K) :
    oddDegreeOp β ε γ s hs φ - fullDegreeOp β ε γ s hs g hg_per φ =
      resolventForcingOp β ε s hs g hg_per φ := by
  rw [fullDegreeOp_def]
  exact sub_sub_cancel _ _

/-- Continuity of `fullDegreeOp` on $X_{T,K}$ when $g$ is continuous. -/
@[fun_prop]
theorem continuous_fullDegreeOp {T K : ℕ} [NeZero T] [NeZero K]
    (β ε γ s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s)
    (g : ℤ × ℂ → ℂ) (hg_per : IsTimePeriodic T g) (hg_cont : Continuous g) :
    Continuous (fullDegreeOp (T := T) (K := K) β ε γ s hs g hg_per) :=
  (continuous_oddDegreeOp β ε γ s hs).sub
    (continuous_resolventForcingOp β ε s hs g hg_per hg_cont)

/-- For $s > \|L\|$, $\varphi \in X_{T,K}$ solves the DNLS equation if and only if it satisfies the
fixed-point equation $\varphi = P(\varphi) + H(\varphi)$. -/
theorem isDNLSSolution_iff_fixedPoint {T K : ℕ} [NeZero T] [NeZero K]
    (β ε γ s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s)
    (g : ℤ × ℂ → ℂ) (hg_per : IsTimePeriodic T g) (φ : PeriodicSpace T K) :
    IsDNLSSolution β ε γ g φ ↔
      φ = resolventCubicOp β ε γ s hs φ + resolventForcingOp β ε s hs g hg_per φ := by
  let A := shiftedLinearOpCLE (T := T) (K := K) β ε s hs
  rw [isDNLSSolution_iff_operator_clm_eq β ε γ g hg_per φ]
  constructor
  · intro hL
    apply A.injective
    rw [map_add, resolventCubicOp_apply, resolventForcingOp_apply,
      A.apply_symm_apply, A.apply_symm_apply, shiftedLinearOpCLE_apply, hL]
    abel
  · intro hfp
    have hA := congrArg A hfp
    rw [map_add, resolventCubicOp_apply, resolventForcingOp_apply,
      A.apply_symm_apply, A.apply_symm_apply, shiftedLinearOpCLE_apply] at hA
    calc
      linearOpCLM β ε φ = (linearOpCLM β ε φ - (s : ℂ) • φ) + (s : ℂ) • φ := by abel
      _ = (cubicOp γ φ + (nemitskiiOp g hg_per φ - (s : ℂ) • φ)) + (s : ℂ) • φ := by rw [hA]
      _ = cubicOp γ φ + nemitskiiOp g hg_per φ := by abel

/-- For $s > \|L\|$, $\varphi \in X_{T,K}$ solves the DNLS equation if and only if
$Q(\varphi) = 0$. -/
theorem isDNLSSolution_iff_fullDegreeOp_eq_zero {T K : ℕ} [NeZero T] [NeZero K]
    (β ε γ s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s)
    (g : ℤ × ℂ → ℂ) (hg_per : IsTimePeriodic T g) (φ : PeriodicSpace T K) :
    IsDNLSSolution β ε γ g φ ↔ fullDegreeOp β ε γ s hs g hg_per φ = 0 := by
  rw [isDNLSSolution_iff_fixedPoint β ε γ s hs g hg_per φ, fullDegreeOp_def, oddDegreeOp_def,
    sub_eq_zero, sub_eq_iff_eq_add, add_comm]

/-! ### Borsuk parity of $S$ and asymptotic bounds on $H$ and $S$ -/

/-- When $\gamma \neq 0$ and $R > \sqrt{(\|L\| + s) / |\gamma|}$, the leading odd operator
$S = I - A^{-1}F$ never vanishes on the sphere $\|\varphi\| = R$ in $X_{T,K}$. -/
theorem oddDegreeOp_ne_zero_of_sqrt_lt {T K : ℕ} [NeZero T] [NeZero K]
    (β ε : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (s : ℝ)
    (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s) {R : ℝ}
    (hR : Real.sqrt ((‖linearOpCLM (T := T) (K := K) β ε‖ + s) / |γ|) < R)
    {φ : PeriodicSpace T K} (hφ : ‖φ‖ = R) :
    oddDegreeOp β ε γ s hs φ ≠ 0 := by
  intro hS0
  have hγ_pos : 0 < |γ| := abs_pos.mpr hγ
  have hs_nonneg : 0 ≤ s := (norm_nonneg _).trans hs.le
  have hR_pos : 0 < R := (Real.sqrt_nonneg _).trans_lt hR
  have hnum_nonneg : 0 ≤ (‖linearOpCLM (T := T) (K := K) β ε‖ + s) / |γ| :=
    div_nonneg (add_nonneg (norm_nonneg _) hs_nonneg) hγ_pos.le
  have hsq : (‖linearOpCLM (T := T) (K := K) β ε‖ + s) / |γ| < R ^ 2 := by
    have hlt := pow_lt_pow_left₀ hR (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt hnum_nonneg] at hlt
  have hmul : (‖linearOpCLM (T := T) (K := K) β ε‖ + s) * R < |γ| * R ^ 3 := by
    have h1 : ‖linearOpCLM (T := T) (K := K) β ε‖ + s < |γ| * R ^ 2 :=
      (div_lt_iff₀' hγ_pos).mp hsq
    calc
      (‖linearOpCLM (T := T) (K := K) β ε‖ + s) * R < (|γ| * R ^ 2) * R :=
        mul_lt_mul_of_pos_right h1 hR_pos
      _ = |γ| * R ^ 3 := by ring
  let A := shiftedLinearOpCLE (T := T) (K := K) β ε s hs
  have hfp : φ = A.symm (cubicOp γ φ) := sub_eq_zero.mp hS0
  have hAF : A φ = cubicOp γ φ := by
    have h := congrArg A hfp
    rwa [A.apply_symm_apply] at h
  have hF_norm : ‖cubicOp γ φ‖ = |γ| * R ^ 3 := by rw [norm_cubicOp, hφ]
  have hA_norm : ‖A φ‖ ≤ (‖linearOpCLM (T := T) (K := K) β ε‖ + s) * R := by
    rw [shiftedLinearOpCLE_apply]
    calc
      ‖linearOpCLM β ε φ - (s : ℂ) • φ‖ ≤ ‖linearOpCLM β ε φ‖ + ‖(s : ℂ) • φ‖ :=
        norm_sub_le _ _
      _ ≤ ‖linearOpCLM (T := T) (K := K) β ε‖ * ‖φ‖ + s * ‖φ‖ := by
        gcongr
        · exact (linearOpCLM β ε).le_opNorm φ
        · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_nonneg]
      _ = (‖linearOpCLM (T := T) (K := K) β ε‖ + s) * R := by rw [hφ]; ring
  rw [← hAF] at hF_norm
  linarith

/-- For $\gamma \neq 0$ and any radius $R > \sqrt{(\|L\| + s) / |\gamma|}$, the Brouwer degree
`periodicBrouwerDegree (oddDegreeOp β ε γ s hs) (Metric.ball 0 R)` is an odd integer. -/
theorem odd_periodicBrouwerDegree_oddDegreeOp_ball {T K : ℕ} [NeZero T] [NeZero K]
    (β ε : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (s : ℝ)
    (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s) {R : ℝ}
    (hR : Real.sqrt ((‖linearOpCLM (T := T) (K := K) β ε‖ + s) / |γ|) < R) :
    Odd (periodicBrouwerDegree (oddDegreeOp β ε γ s hs) (Metric.ball 0 R)) :=
  odd_periodicBrouwerDegree_ball_of_odd ((Real.sqrt_nonneg _).trans_lt hR)
    (continuous_oddDegreeOp β ε γ s hs) (oddDegreeOp_neg β ε γ s hs)
    fun _ hφ ↦ oddDegreeOp_ne_zero_of_sqrt_lt β ε hγ s hs hR hφ

/-- Subcubic upper bound on $H = A^{-1}(G - sI)$: when $\gamma \neq 0$ and $g$ is continuous,
$T$-time-periodic, and subcubic at infinity, there exist constants $B \ge 0$ and $C \ge 0$ such
that $\|H(\varphi)\| \le B + C \|\varphi\| + \frac{|\gamma|}{2 \|A\|} \|\varphi\|^3$ for every
$\varphi \in X_{T,K}$. -/
theorem exists_resolventForcingOp_upper_bound {T K : ℕ} [NeZero T] [NeZero K]
    (β ε : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (s : ℝ)
    (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s)
    {g : ℤ × ℂ → ℂ} (hg_per : IsTimePeriodic T g) (hg_cont : Continuous g)
    (hg_sub : ∀ t : ℤ,
      Filter.Tendsto (fun z : ℂ ↦ g (t, z) / (‖z‖ : ℂ) ^ 3) (Bornology.cobounded ℂ) (nhds 0)) :
    let normA := ‖(shiftedLinearOpCLE (T := T) (K := K) β ε s hs :
      PeriodicSpace T K →L[ℂ] PeriodicSpace T K)‖
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ φ : PeriodicSpace T K,
      ‖resolventForcingOp β ε s hs g hg_per φ‖ ≤
        B + C * ‖φ‖ + (|γ| / (2 * normA)) * ‖φ‖ ^ 3 := by
  let A := shiftedLinearOpCLE (T := T) (K := K) β ε s hs
  let normA := ‖(A : PeriodicSpace T K →L[ℂ] PeriodicSpace T K)‖
  let normAInv := ‖(A.symm : PeriodicSpace T K →L[ℂ] PeriodicSpace T K)‖
  have hnormA_pos : 0 < normA := shiftedLinearOpCLE_norm_pos β ε s hs
  have hnormAInv_pos : 0 < normAInv := shiftedLinearOpCLE_symm_norm_pos β ε s hs
  have hs_nonneg : 0 ≤ s := (norm_nonneg _).trans hs.le
  have hγ_pos : 0 < |γ| := abs_pos.mpr hγ
  have hδ_pos : 0 < |γ| / (2 * normA * normAInv) := by positivity
  obtain ⟨M, hM0, hG⟩ := nemitskiiOp_subcubic_bound (T := T) (K := K) hg_per hg_cont hg_sub hδ_pos
  refine ⟨normAInv * M, normAInv * s, by positivity, by positivity, fun φ ↦ ?_⟩
  rw [resolventForcingOp_apply]
  have h1 : ‖A.symm (nemitskiiOp g hg_per φ - (s : ℂ) • φ)‖ ≤
      normAInv * ‖nemitskiiOp g hg_per φ - (s : ℂ) • φ‖ :=
    (A.symm : PeriodicSpace T K →L[ℂ] PeriodicSpace T K).le_opNorm _
  have h2 : ‖nemitskiiOp g hg_per φ - (s : ℂ) • φ‖ ≤ ‖nemitskiiOp g hg_per φ‖ + s * ‖φ‖ := by
    calc
      ‖nemitskiiOp g hg_per φ - (s : ℂ) • φ‖ ≤ ‖nemitskiiOp g hg_per φ‖ + ‖(s : ℂ) • φ‖ :=
        norm_sub_le _ _
      _ = ‖nemitskiiOp g hg_per φ‖ + s * ‖φ‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_nonneg]
  have hcancel : normAInv * (|γ| / (2 * normA * normAInv)) = |γ| / (2 * normA) := by
    have hne : normAInv ≠ 0 := hnormAInv_pos.ne'
    field_simp
  calc
    ‖A.symm (nemitskiiOp g hg_per φ - (s : ℂ) • φ)‖
        ≤ normAInv * (‖nemitskiiOp g hg_per φ‖ + s * ‖φ‖) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hnormAInv_pos.le)
    _ ≤ normAInv * ((M + (|γ| / (2 * normA * normAInv)) * ‖φ‖ ^ 3) + s * ‖φ‖) := by
      gcongr
      exact hG φ
    _ = normAInv * M + (normAInv * s) * ‖φ‖ +
        (normAInv * (|γ| / (2 * normA * normAInv))) * ‖φ‖ ^ 3 := by ring
    _ = normAInv * M + (normAInv * s) * ‖φ‖ + (|γ| / (2 * normA)) * ‖φ‖ ^ 3 := by rw [hcancel]

/-- Superlinear cubic lower bound on $S = I - A^{-1}F$: for every $\varphi \in X_{T,K}$,
$2 D \|\varphi\|^3 - \|\varphi\| \le \|S(\varphi)\|$ where $D = |\gamma| / (2 \|A\|)$. -/
theorem norm_oddDegreeOp_lower_bound {T K : ℕ} [NeZero T] [NeZero K]
    (β ε γ s : ℝ) (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s)
    (φ : PeriodicSpace T K) :
    let normA := ‖(shiftedLinearOpCLE (T := T) (K := K) β ε s hs :
      PeriodicSpace T K →L[ℂ] PeriodicSpace T K)‖
    2 * (|γ| / (2 * normA)) * ‖φ‖ ^ 3 - ‖φ‖ ≤ ‖oddDegreeOp β ε γ s hs φ‖ := by
  intro normA
  have hnormA_pos : 0 < normA := shiftedLinearOpCLE_norm_pos β ε s hs
  have htri : ‖resolventCubicOp β ε γ s hs φ‖ - ‖φ‖ ≤ ‖oddDegreeOp β ε γ s hs φ‖ := by
    rw [oddDegreeOp_def, norm_sub_rev]
    exact norm_sub_norm_le _ _
  have hlow : ‖cubicOp γ φ‖ / normA ≤ ‖resolventCubicOp β ε γ s hs φ‖ := by
    rw [resolventCubicOp_apply]
    exact div_norm_le_norm_shiftedLinearOpCLE_symm β ε s hs (cubicOp γ φ)
  rw [norm_cubicOp] at hlow
  have halg : 2 * (|γ| / (2 * normA)) * ‖φ‖ ^ 3 = (|γ| * ‖φ‖ ^ 3) / normA := by
    have hne : normA ≠ 0 := hnormA_pos.ne'
    field_simp
  linarith

/-- Asymptotic cubic ratio limit: for any $B, C \in \mathbb{R}$ and $D > 0$,
$\lim_{p \to \infty} \frac{2 D p^3 - p}{B + C p + D p^3} = 2$. -/
theorem tendsto_cubic_ratio_atTop (B C : ℝ) {D : ℝ} (hD : 0 < D) :
    Filter.Tendsto (fun p : ℝ ↦ (2 * D * p ^ 3 - p) / (B + C * p + D * p ^ 3))
      Filter.atTop (nhds 2) := by
  have hinv2 : Filter.Tendsto (fun p : ℝ ↦ (p ^ 2)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hinv3 : Filter.Tendsto (fun p : ℝ ↦ (p ^ 3)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by decide : 3 ≠ 0))
  have hnum : Filter.Tendsto (fun p : ℝ ↦ 2 * D - (p ^ 2)⁻¹) Filter.atTop (nhds (2 * D)) := by
    simpa using tendsto_const_nhds.sub hinv2
  have hden : Filter.Tendsto (fun p : ℝ ↦ B * (p ^ 3)⁻¹ + C * (p ^ 2)⁻¹ + D)
      Filter.atTop (nhds D) := by
    simpa using ((tendsto_const_nhds.mul hinv3).add (tendsto_const_nhds.mul hinv2)).add
      tendsto_const_nhds
  have hquot := hnum.div hden hD.ne'
  rw [mul_div_cancel_right₀ (2 : ℝ) hD.ne'] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p hp
  have hp_ne : p ≠ 0 := hp.ne'
  simp only [Pi.div_apply]
  field_simp

/-- When $\gamma \neq 0$ and $g$ is continuous, $T$-time-periodic, and subcubic at infinity, there
exists a radius $R > \sqrt{(\|L\| + s) / |\gamma|}$ (in particular $R > 0$) such that
$\|H(\varphi)\| < \|S(\varphi)\|$ for all $\varphi \in X_{T,K}$ with $\|\varphi\| = R$. -/
theorem exists_radius_norm_resolventForcingOp_lt_oddDegreeOp {T K : ℕ} [NeZero T] [NeZero K]
    (β ε : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (s : ℝ)
    (hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s)
    {g : ℤ × ℂ → ℂ} (hg_per : IsTimePeriodic T g) (hg_cont : Continuous g)
    (hg_sub : ∀ t : ℤ,
      Filter.Tendsto (fun z : ℂ ↦ g (t, z) / (‖z‖ : ℂ) ^ 3) (Bornology.cobounded ℂ) (nhds 0)) :
    ∃ R : ℝ, Real.sqrt ((‖linearOpCLM (T := T) (K := K) β ε‖ + s) / |γ|) < R ∧
      ∀ φ : PeriodicSpace T K, ‖φ‖ = R →
        ‖resolventForcingOp β ε s hs g hg_per φ‖ < ‖oddDegreeOp β ε γ s hs φ‖ := by
  let normA := ‖(shiftedLinearOpCLE (T := T) (K := K) β ε s hs :
    PeriodicSpace T K →L[ℂ] PeriodicSpace T K)‖
  have hnormA_pos : 0 < normA := shiftedLinearOpCLE_norm_pos β ε s hs
  have hγ_pos : 0 < |γ| := abs_pos.mpr hγ
  let D : ℝ := |γ| / (2 * normA)
  have hD_pos : 0 < D := by positivity
  obtain ⟨B, C, hB0, hC0, hH_le⟩ :=
    exists_resolventForcingOp_upper_bound (T := T) (K := K) β ε hγ s hs hg_per hg_cont hg_sub
  have htend := tendsto_cubic_ratio_atTop B C hD_pos
  have hev : ∀ᶠ p : ℝ in Filter.atTop,
      1 < (2 * D * p ^ 3 - p) / (B + C * p + D * p ^ 3) :=
    htend.eventually (lt_mem_nhds one_lt_two)
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev
  let R₁ := Real.sqrt ((‖linearOpCLM (T := T) (K := K) β ε‖ + s) / |γ|)
  let R := max (max 1 R₀) (R₁ + 1)
  have hR_gt_R₁ : R₁ < R := lt_of_lt_of_le (lt_add_one R₁) (le_max_right _ _)
  have hR_pos : 0 < R := (Real.sqrt_nonneg _).trans_lt hR_gt_R₁
  have hR_ge_R₀ : R₀ ≤ R := (le_max_right 1 R₀).trans (le_max_left _ _)
  refine ⟨R, hR_gt_R₁, fun φ hφ ↦ ?_⟩
  have hden_pos : 0 < B + C * R + D * R ^ 3 := by positivity
  have hgt_one : 1 < (2 * D * R ^ 3 - R) / (B + C * R + D * R ^ 3) := hR₀ R hR_ge_R₀
  have hpoly_lt : B + C * R + D * R ^ 3 < 2 * D * R ^ 3 - R := by
    rwa [one_lt_div hden_pos] at hgt_one
  have hup := hH_le φ
  have hlow := norm_oddDegreeOp_lower_bound β ε γ s hs φ
  rw [hφ] at hup hlow
  exact (hup.trans_lt hpoly_lt).trans_le hlow

/-! ### Subcubic growth equivalence and existence of periodic DNLS solutions -/

/-- Equivalence between complex subcubic decay $\lim_{|z| \to \infty} f(z) / |z|^3 = 0$ and real
modulus subcubic decay $\lim_{|z| \to \infty} |f(z)| / |z|^3 = 0$ along `Bornology.cobounded ℂ`. -/
theorem tendsto_subcubic_complex_iff_norm (f : ℂ → ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ f z / (‖z‖ : ℂ) ^ 3) (Bornology.cobounded ℂ) (nhds 0) ↔
      Filter.Tendsto (fun z : ℂ ↦ ‖f z‖ / ‖z‖ ^ 3) (Bornology.cobounded ℂ) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have heq : (fun z : ℂ ↦ ‖f z / (‖z‖ : ℂ) ^ 3‖) = fun z : ℂ ↦ ‖f z‖ / ‖z‖ ^ 3 := by
    funext z
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  rw [heq]

/-- Existence of a solution $\varphi \in X_{T,K}$ (`PeriodicSpace T K`) to the discrete nonlinear
Schrödinger equation whenever $T \ge 1$, $K \ge 1$, $\beta, \varepsilon \in \mathbb{R}$,
$\gamma \neq 0$, and $g : \mathbb{Z} \times \mathbb{C} \to \mathbb{C}$ is continuous,
$T$-time-periodic, and subcubic at infinity. -/
theorem exists_periodicSpace_solution_dnls {T K : ℕ} [NeZero T] [NeZero K]
    (β ε : ℝ) {γ : ℝ} (hγ : γ ≠ 0) {g : ℤ × ℂ → ℂ}
    (hg_cont : Continuous g) (hg_per : IsTimePeriodic T g)
    (hg_sub : ∀ t : ℤ,
      Filter.Tendsto (fun z : ℂ ↦ g (t, z) / (‖z‖ : ℂ) ^ 3)
        (Bornology.cobounded ℂ) (nhds 0)) :
    ∃ φ : PeriodicSpace T K, IsDNLSSolution β ε γ g φ := by
  let s : ℝ := ‖linearOpCLM (T := T) (K := K) β ε‖ + 1
  have hs : ‖linearOpCLM (T := T) (K := K) β ε‖ < s := lt_add_one _
  obtain ⟨R, hR_sqrt, hR_dom⟩ :=
    exists_radius_norm_resolventForcingOp_lt_oddDegreeOp (T := T) (K := K)
      β ε hγ s hs hg_per hg_cont hg_sub
  have hodd_S : Odd (periodicBrouwerDegree (oddDegreeOp β ε γ s hs) (Metric.ball 0 R)) :=
    odd_periodicBrouwerDegree_oddDegreeOp_ball β ε hγ s hs hR_sqrt
  have hdeg_eq :
      periodicBrouwerDegree (fullDegreeOp β ε γ s hs g hg_per) (Metric.ball 0 R) =
        periodicBrouwerDegree (oddDegreeOp β ε γ s hs) (Metric.ball 0 R) := by
    refine periodicBrouwerDegree_ball_eq_of_norm_sub_lt
      (continuous_oddDegreeOp β ε γ s hs).continuousOn
      (continuous_fullDegreeOp β ε γ s hs g hg_per hg_cont).continuousOn
      fun φ hφ ↦ ?_
    rw [oddDegreeOp_sub_fullDegreeOp]
    exact hR_dom φ hφ
  have hQ_odd : Odd (periodicBrouwerDegree (fullDegreeOp β ε γ s hs g hg_per) (Metric.ball 0 R)) :=
    hdeg_eq.symm ▸ hodd_S
  have hQ_ne : periodicBrouwerDegree (fullDegreeOp β ε γ s hs g hg_per) (Metric.ball 0 R) ≠ 0 :=
    fun h0 ↦ Int.not_odd_zero (h0 ▸ hQ_odd)
  obtain ⟨φ, -, hQφ⟩ := exists_zero_of_periodicBrouwerDegree_ne_zero hQ_ne
  exact ⟨φ, (isDNLSSolution_iff_fullDegreeOp_eq_zero β ε γ s hs g hg_per φ).mpr hQφ⟩

/-- Existence of $(T, K)$-periodic solutions to the discrete nonlinear Schrödinger equation: if
$T \ge 1$, $K \ge 2$, $\beta, \varepsilon \in \mathbb{R}$, $\gamma \neq 0$, and
$g : \mathbb{Z} \times \mathbb{C} \to \mathbb{C}$ is continuous, $T$-periodic in $t$, and satisfies
$\lim_{|z| \to \infty} g(t, z) / |z|^3 = 0$ for each $t \in \mathbb{Z}$, then there exists a
$(T, K)$-periodic lattice solution $\varphi : \mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$. -/
theorem exists_periodic_solution_dnls {T K : ℕ} (hT : 1 ≤ T) (hK : 2 ≤ K)
    (β ε : ℝ) {γ : ℝ} (hγ : γ ≠ 0) {g : ℤ × ℂ → ℂ}
    (hg_cont : Continuous g) (hg_per : IsTimePeriodic T g)
    (hg_sub : ∀ t : ℤ,
      Filter.Tendsto (fun z : ℂ ↦ g (t, z) / (‖z‖ : ℂ) ^ 3)
        (Bornology.cobounded ℂ) (nhds 0)) :
    ∃ φ : ℤ × ℤ → ℂ, IsDoublyPeriodic T K φ ∧ IsDNLSSolution β ε γ g φ := by
  have : NeZero T := ⟨Nat.ne_of_gt hT⟩
  have : NeZero K := ⟨Nat.ne_of_gt (zero_lt_two.trans_le hK)⟩
  obtain ⟨φ, hsol⟩ := exists_periodicSpace_solution_dnls (T := T) (K := K)
    β ε hγ hg_cont hg_per hg_sub
  exact ⟨φ, φ.isDoublyPeriodic, hsol⟩

/-- Variant of `exists_periodic_solution_dnls` stated using the real modulus subcubic growth
condition $\lim_{|z| \to \infty} |g(t, z)| / |z|^3 = 0$ for every $t \in \mathbb{Z}$. -/
theorem exists_periodic_solution_dnls_of_norm_tendsto {T K : ℕ} (hT : 1 ≤ T) (hK : 2 ≤ K)
    (β ε : ℝ) {γ : ℝ} (hγ : γ ≠ 0) {g : ℤ × ℂ → ℂ}
    (hg_cont : Continuous g) (hg_per : IsTimePeriodic T g)
    (hg_sub : ∀ t : ℤ,
      Filter.Tendsto (fun z : ℂ ↦ ‖g (t, z)‖ / ‖z‖ ^ 3)
        (Bornology.cobounded ℂ) (nhds 0)) :
    ∃ φ : ℤ × ℤ → ℂ, IsDoublyPeriodic T K φ ∧ IsDNLSSolution β ε γ g φ :=
  exists_periodic_solution_dnls hT hK β ε hγ hg_cont hg_per
    fun t ↦ (tendsto_subcubic_complex_iff_norm (fun z ↦ g (t, z))).mpr (hg_sub t)

/-! ### Periodic steady-state solutions and the $\gamma = 0$ obstruction -/

/-- Existence of $K$-periodic steady-state DNLS solutions: if $K \ge 2$,
$\varepsilon \in \mathbb{R}$, $\gamma \neq 0$, and $h : \mathbb{C} \to \mathbb{C}$ is continuous
with $\lim_{|z| \to \infty} h(z) / |z|^3 = 0$, then the spatial steady-state equation
$\varepsilon \Delta_k^2 u(k - 1) + \gamma |u(k)|^2 u(k) = h(u(k))$ admits a $K$-periodic solution
$u : \mathbb{Z} \to \mathbb{C}$. -/
theorem exists_periodic_steadyState_dnls {K : ℕ} (hK : 2 ≤ K)
    (ε : ℝ) {γ : ℝ} (hγ : γ ≠ 0) {h : ℂ → ℂ} (hh_cont : Continuous h)
    (hh_sub : Filter.Tendsto (fun z : ℂ ↦ h z / (‖z‖ : ℂ) ^ 3)
      (Bornology.cobounded ℂ) (nhds 0)) :
    ∃ u : ℤ → ℂ, Function.Periodic u K ∧ IsSteadyStateDNLSSolution ε γ h u := by
  let g : ℤ × ℂ → ℂ := fun p ↦ h p.2
  have hg_cont : Continuous g := hh_cont.comp continuous_snd
  have hg_per : IsTimePeriodic 1 g := isTimePeriodic_const_time 1 h
  obtain ⟨φ, hper, hsol⟩ := exists_periodic_solution_dnls le_rfl hK 1 ε hγ hg_cont hg_per
    (fun _ ↦ hh_sub)
  let u : ℤ → ℂ := fun k ↦ φ (0, k)
  have hφ_eq : φ = fun p ↦ u p.2 := funext fun ⟨t, k⟩ ↦ hper.eq_zero_left_of_one t k
  rw [hφ_eq] at hsol
  exact ⟨u, hper.periodic_right 0, (isDNLSSolution_const_time_iff 1 ε γ h u).mp hsol⟩

/-- Summing a $K$-periodic sequence $u : \mathbb{Z} \to \mathbb{C}$ ($K \ge 1$) shifted by $+1$
over $\{0, \dots, K - 1\}$ leaves the sum invariant. -/
private lemma sum_range_shift_add_one_of_periodic {K : ℕ} (hK : 1 ≤ K) {u : ℤ → ℂ}
    (hu : Function.Periodic u K) :
    (∑ j ∈ Finset.range K, u ((j : ℤ) + 1)) = ∑ j ∈ Finset.range K, u (j : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
  have h1 := Finset.sum_range_succ' (fun i : ℕ ↦ u (i : ℤ)) (m + 1)
  simp only [Nat.cast_zero] at h1
  have h2 := Finset.sum_range_succ (fun i : ℕ ↦ u (i : ℤ)) (m + 1)
  have hper : u ((m + 1 : ℕ) : ℤ) = u 0 := by simpa using hu 0
  have heq : (∑ i ∈ Finset.range (m + 1), u (((i + 1 : ℕ) : ℤ))) + u 0 =
      (∑ i ∈ Finset.range (m + 1), u (i : ℤ)) + u 0 := by
    rw [← h1, h2, hper]
  have hcast : (∑ i ∈ Finset.range (m + 1), u (((i + 1 : ℕ) : ℤ))) =
      ∑ i ∈ Finset.range (m + 1), u ((i : ℤ) + 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    rfl
  rw [← hcast]
  exact add_right_cancel heq

/-- Summing the one-dimensional discrete Laplacian of a $K$-periodic sequence ($K \ge 1$) over one
period $\{0, \dots, K - 1\}$ yields $0$. -/
private lemma sum_range_discreteLaplacian_of_periodic {K : ℕ} (hK : 1 ≤ K) {u : ℤ → ℂ}
    (hu : Function.Periodic u K) :
    (∑ j ∈ Finset.range K, (u ((j : ℤ) + 1) - 2 * u (j : ℤ) + u ((j : ℤ) - 1))) = 0 := by
  have hu_sub : Function.Periodic (fun k : ℤ ↦ u (k - 1)) K := fun k ↦ by
    dsimp only
    have hshift : k + (K : ℤ) - 1 = (k - 1) + (K : ℤ) := by ring
    rw [hshift, hu (k - 1)]
  have hplus := sum_range_shift_add_one_of_periodic hK hu
  have hminus : (∑ j ∈ Finset.range K, u ((j : ℤ) - 1)) = ∑ j ∈ Finset.range K, u (j : ℤ) := by
    have h := sum_range_shift_add_one_of_periodic hK hu_sub
    simpa [sub_add_cancel] using h.symm
  calc
    (∑ j ∈ Finset.range K, (u ((j : ℤ) + 1) - 2 * u (j : ℤ) + u ((j : ℤ) - 1)))
        = (∑ j ∈ Finset.range K, u ((j : ℤ) + 1)) -
            2 * (∑ j ∈ Finset.range K, u (j : ℤ)) +
            (∑ j ∈ Finset.range K, u ((j : ℤ) - 1)) := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = (∑ j ∈ Finset.range K, u (j : ℤ)) -
          2 * (∑ j ∈ Finset.range K, u (j : ℤ)) +
          (∑ j ∈ Finset.range K, u (j : ℤ)) := by rw [hplus, hminus]
    _ = 0 := by ring

/-- Decay of $c / |z|^3 \to 0$ as $|z| \to \infty$ for any constant $c \in \mathbb{C}$. -/
private lemma tendsto_const_div_norm_cube_cobounded (c : ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ c / (‖z‖ : ℂ) ^ 3) (Bornology.cobounded ℂ) (nhds 0) := by
  rw [tendsto_subcubic_complex_iff_norm]
  have hcube : Filter.Tendsto (fun r : ℝ ↦ ‖c‖ / r ^ 3) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := ‖c‖)).mul
        (tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by decide : 3 ≠ 0)))
  exact hcube.comp tendsto_norm_cobounded_atTop

/-- Counterexample when $\gamma = 0$: for every period $K \ge 2$ and parameter
$\varepsilon \in \mathbb{R}$ (in particular every $\varepsilon > 0$), the constant nonlinearity
$h(z) = 1$ is continuous and satisfies $\lim_{|z| \to \infty} h(z) / |z|^3 = 0$, yet the
steady-state equation at $\gamma = 0$ admits no $K$-periodic solution $u : \mathbb{Z} \to
\mathbb{C}$. -/
theorem not_exists_periodic_steadyState_dnls_gamma_zero {K : ℕ} (hK : 2 ≤ K) (ε : ℝ) :
    Continuous (fun _ : ℂ ↦ (1 : ℂ)) ∧
      Filter.Tendsto (fun z : ℂ ↦ (1 : ℂ) / (‖z‖ : ℂ) ^ 3) (Bornology.cobounded ℂ) (nhds 0) ∧
      ¬∃ u : ℤ → ℂ, Function.Periodic u K ∧
        IsSteadyStateDNLSSolution ε 0 (fun _ ↦ (1 : ℂ)) u := by
  refine ⟨continuous_const, tendsto_const_div_norm_cube_cobounded 1, ?_⟩
  rintro ⟨u, hu_per, hu_sol⟩
  rw [isSteadyStateDNLSSolution_iff_expanded] at hu_sol
  have hK1 : 1 ≤ K := le_trans (by decide : 1 ≤ 2) hK
  have hsum_rhs : (∑ _j ∈ Finset.range K, (1 : ℂ)) = (K : ℂ) := by simp
  have hsum_lhs : (∑ j ∈ Finset.range K,
      ((ε : ℂ) * (u ((j : ℤ) + 1) - 2 * u (j : ℤ) + u ((j : ℤ) - 1)) +
        ((0 : ℝ) : ℂ) * (‖u (j : ℤ)‖ ^ 2 : ℂ) * u (j : ℤ))) = 0 := by
    have hlap := sum_range_discreteLaplacian_of_periodic hK1 hu_per
    calc
      (∑ j ∈ Finset.range K,
          ((ε : ℂ) * (u ((j : ℤ) + 1) - 2 * u (j : ℤ) + u ((j : ℤ) - 1)) +
            ((0 : ℝ) : ℂ) * (‖u (j : ℤ)‖ ^ 2 : ℂ) * u (j : ℤ)))
          = (ε : ℂ) * (∑ j ∈ Finset.range K,
              (u ((j : ℤ) + 1) - 2 * u (j : ℤ) + u ((j : ℤ) - 1))) := by
            simp [Finset.mul_sum]
      _ = 0 := by rw [hlap, mul_zero]
  have heq : (∑ j ∈ Finset.range K,
      ((ε : ℂ) * (u ((j : ℤ) + 1) - 2 * u (j : ℤ) + u ((j : ℤ) - 1)) +
        ((0 : ℝ) : ℂ) * (‖u (j : ℤ)‖ ^ 2 : ℂ) * u (j : ℤ))) =
      ∑ _j ∈ Finset.range K, (1 : ℂ) :=
    Finset.sum_congr rfl fun j _ ↦ hu_sol (j : ℤ)
  rw [hsum_lhs, hsum_rhs] at heq
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK1)) heq.symm

/-! ### Subcubic power nonlinearities and branch-cut analysis -/

/-- Literal complex power potential $g(t, z) = f(t) z^r$ defined using the principal complex power
`Complex.cpow`. -/
noncomputable def principalPowerPotential (f : ℤ → ℂ) (r : ℝ) (p : ℤ × ℂ) : ℂ :=
  f p.1 * p.2 ^ (r : ℂ)

/-- Explicit unfolding of `principalPowerPotential`. -/
theorem principalPowerPotential_def (f : ℤ → ℂ) (r : ℝ) (p : ℤ × ℂ) :
    principalPowerPotential f r p = f p.1 * p.2 ^ (r : ℂ) := by rfl

/-- Pointwise evaluation of `principalPowerPotential` at $(t, z)$. -/
@[simp, grind =]
theorem principalPowerPotential_apply (f : ℤ → ℂ) (r : ℝ) (t : ℤ) (z : ℂ) :
    principalPowerPotential f r (t, z) = f t * z ^ (r : ℂ) := by rfl

/-- If $f : \mathbb{Z} \to \mathbb{C}$ is $T$-periodic, then `principalPowerPotential f r` is
$T$-periodic in time. -/
theorem isTimePeriodic_principalPowerPotential {T : ℕ} {f : ℤ → ℂ} (hf : Function.Periodic f T)
    (r : ℝ) : IsTimePeriodic T (principalPowerPotential f r) := by
  rw [isTimePeriodic_iff]
  intro t z
  simp only [principalPowerPotential_apply, hf t]

/-- Uniform bound on a $T$-periodic sequence $f : \mathbb{Z} \to \mathbb{C}$ when $T \ge 1$. -/
private lemma exists_norm_bound_of_periodic {T : ℕ} [NeZero T] {f : ℤ → ℂ}
    (hf : Function.Periodic f T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℤ, ‖f t‖ ≤ M := by
  have hg_per : IsTimePeriodic T (fun p : ℤ × ℂ ↦ f p.1) := by
    rw [isTimePeriodic_iff]; intro t _; exact hf t
  have hg_cont : Continuous (fun p : ℤ × ℂ ↦ f p.1) :=
    continuous_prod_int_iff.mpr fun _ ↦ by dsimp only; exact continuous_const
  obtain ⟨M, hM0, hM⟩ := hg_per.exists_norm_bound_on_closedBall hg_cont 0
  exact ⟨M, hM0, fun t ↦ hM t 0 (by simp)⟩

/-- Uniform-in-$t$ subcubic decay of $f(t) z^r$: if $T \ge 1$, $f : \mathbb{Z} \to \mathbb{C}$ is
$T$-periodic, and $r < 3$, then $\lim_{|z| \to \infty} f(t) z^r / |z|^3 = 0$ uniformly in
$t \in \mathbb{Z}$. -/
theorem uniform_subcubic_principalPowerPotential {T : ℕ} [NeZero T] {f : ℤ → ℂ}
    (hf : Function.Periodic f T) {r : ℝ} (hr : r < 3) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ R : ℝ, 0 < R ∧ ∀ (t : ℤ) (z : ℂ), R ≤ ‖z‖ →
      ‖principalPowerPotential f r (t, z) / (‖z‖ : ℂ) ^ 3‖ < ε₀ := by
  obtain ⟨M, hM0, hMf⟩ := exists_norm_bound_of_periodic hf
  have h3r : 0 < 3 - r := sub_pos.mpr hr
  have hneg : Filter.Tendsto (fun x : ℝ ↦ (M + 1) * x ^ (-(3 - r))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := M + 1)).mul (tendsto_rpow_neg_atTop h3r)
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (hneg.eventually (gt_mem_nhds hε₀))
  refine ⟨max 1 R₀, by positivity, fun t z hz ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one ((le_max_left 1 R₀).trans hz)
  have hlt : (M + 1) * ‖z‖ ^ (-(3 - r)) < ε₀ := hR₀ ‖z‖ ((le_max_right 1 R₀).trans hz)
  have hpow : ‖z‖ ^ r / ‖z‖ ^ (3 : ℕ) = ‖z‖ ^ (-(3 - r)) := by
    rw [← Real.rpow_natCast ‖z‖ 3, ← Real.rpow_sub hz_pos]
    congr 1
    ring
  calc
    ‖principalPowerPotential f r (t, z) / (‖z‖ : ℂ) ^ 3‖
        = (‖f t‖ * ‖z‖ ^ r) / ‖z‖ ^ (3 : ℕ) := by
          rw [principalPowerPotential_apply, norm_div, norm_mul, Complex.norm_cpow_real,
            norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    _ = ‖f t‖ * (‖z‖ ^ r / ‖z‖ ^ (3 : ℕ)) := mul_div_assoc _ _ _
    _ = ‖f t‖ * ‖z‖ ^ (-(3 - r)) := by rw [hpow]
    _ ≤ (M + 1) * ‖z‖ ^ (-(3 - r)) := by
      gcongr
      linarith [hMf t]
    _ < ε₀ := hlt

/-- Pointwise subcubic decay $\lim_{|z| \to \infty} f(t) z^r / |z|^3 = 0$ for every $t \in
\mathbb{Z}$ and every $r < 3$. -/
theorem tendsto_subcubic_principalPowerPotential (f : ℤ → ℂ) {r : ℝ} (hr : r < 3) (t : ℤ) :
    Filter.Tendsto (fun z : ℂ ↦ principalPowerPotential f r (t, z) / (‖z‖ : ℂ) ^ 3)
      (Bornology.cobounded ℂ) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε₀ hε₀
  have hper : Function.Periodic (fun _ : ℤ ↦ f t) 1 := fun _ ↦ rfl
  obtain ⟨R, _, hR⟩ := uniform_subcubic_principalPowerPotential hper hr hε₀
  have hmem : {z : ℂ | R ≤ ‖z‖} ∈ Bornology.cobounded ℂ :=
    tendsto_norm_cobounded_atTop.eventually (Filter.eventually_ge_atTop R)
  filter_upwards [hmem] with z hz
  simpa [dist_zero_right, principalPowerPotential_apply] using hR 0 z hz

/-- Branch-cut discontinuity of the principal complex power $g(t, z) = f(t) z^{1/2}$: although
$r = 1/2 \in (0, 3)$ and $g(t, z) = z^{1/2}$ is $T$-periodic in $t$ and satisfies
$\lim_{|z| \to \infty} g(t, z) / |z|^3 = 0$, the principal complex power `principalPowerPotential
(fun _ ↦ 1) (1 / 2)` is not continuous on $\mathbb{Z} \times \mathbb{C}$ (it jumps from $+i$ to
$-i$ across the negative real axis at $z = -1$). -/
theorem not_continuous_principalPowerPotential_half (T : ℕ) :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 3 ∧
      IsTimePeriodic T (principalPowerPotential (fun _ ↦ 1) (1 / 2)) ∧
      (∀ t : ℤ, Filter.Tendsto
        (fun z : ℂ ↦ principalPowerPotential (fun _ ↦ 1) (1 / 2) (t, z) / (‖z‖ : ℂ) ^ 3)
        (Bornology.cobounded ℂ) (nhds 0)) ∧
      ¬Continuous (principalPowerPotential (fun _ ↦ 1) (1 / 2)) := by
  refine ⟨by norm_num, by norm_num,
    isTimePeriodic_principalPowerPotential (fun _ ↦ rfl) (1 / 2),
    tendsto_subcubic_principalPowerPotential (fun _ ↦ 1) (by norm_num), ?_⟩
  intro hcont
  have hexp : (((1 / 2 : ℝ) : ℂ)) = (2⁻¹ : ℂ) := by norm_num
  have hslice : Continuous (fun z : ℂ ↦ z ^ (2⁻¹ : ℂ)) := by
    have h0 := (continuous_prod_int_iff.mp hcont) 0
    simpa [principalPowerPotential_apply, hexp] using h0
  let zseq : ℕ → ℂ := fun n ↦ -1 - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  have hz_tend : Filter.Tendsto zseq Filter.atTop (nhds (-1 : ℂ)) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsub := tendsto_const_nhds (x := (-1 : ℂ)).sub
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hinv).mul
        (tendsto_const_nhds (x := Complex.I)))
    simpa [zseq] using hsub
  have him_tend : Filter.Tendsto (fun n : ℕ ↦ (zseq n ^ (2⁻¹ : ℂ)).im) Filter.atTop
      (nhds (((-1 : ℂ) ^ (2⁻¹ : ℂ)).im)) :=
    (Complex.continuous_im.comp hslice).continuousAt.tendsto.comp hz_tend
  have him_neg_one : ((-1 : ℂ) ^ (2⁻¹ : ℂ)).im = 1 := by
    rw [Complex.cpow_inv_two_im_eq_sqrt (by simp)]
    norm_num
  rw [him_neg_one] at him_tend
  have him_nonpos : ∀ n : ℕ, (zseq n ^ (2⁻¹ : ℂ)).im ≤ 0 := by
    intro n
    have hlt : (zseq n).im < 0 := by
      simp only [zseq, Complex.sub_im, Complex.neg_im, Complex.one_im, neg_zero, zero_sub,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
        mul_zero, add_zero, Left.neg_neg_iff]
      positivity
    rw [Complex.cpow_inv_two_im_eq_neg_sqrt hlt]
    exact neg_nonpos.mpr (Real.sqrt_nonneg _)
  have h1le0 : (1 : ℝ) ≤ 0 := le_of_tendsto' him_tend him_nonpos
  linarith

/-- Gauge-covariant continuous radial power potential
$g_{\mathrm{rad}}(t, z) = f(t) |z|^{r - 1} z$ (vanishing at $z = 0$), which agrees with $f(t) z^r$
for $z \in [0, \infty)$ and has modulus $|f(t)| |z|^r$ everywhere on $\mathbb{Z} \times \mathbb{C}$
for $r > 0$. -/
noncomputable def radialPowerPotential (f : ℤ → ℂ) (r : ℝ) (p : ℤ × ℂ) : ℂ :=
  if p.2 = 0 then 0 else f p.1 * ((‖p.2‖ ^ (r - 1) : ℝ) : ℂ) * p.2

/-- Explicit unfolding of `radialPowerPotential`. -/
theorem radialPowerPotential_def (f : ℤ → ℂ) (r : ℝ) (p : ℤ × ℂ) :
    radialPowerPotential f r p =
      if p.2 = 0 then 0 else f p.1 * ((‖p.2‖ ^ (r - 1) : ℝ) : ℂ) * p.2 := by rfl

/-- Pointwise evaluation of `radialPowerPotential` at $(t, z)$. -/
@[simp, grind =]
theorem radialPowerPotential_apply (f : ℤ → ℂ) (r : ℝ) (t : ℤ) (z : ℂ) :
    radialPowerPotential f r (t, z) =
      if z = 0 then 0 else f t * ((‖z‖ ^ (r - 1) : ℝ) : ℂ) * z := by rfl

/-- For every $r > 0$, `radialPowerPotential f r (t, z)` has modulus $\|f(t)\| \|z\|^r$. -/
theorem norm_radialPowerPotential_apply (f : ℤ → ℂ) {r : ℝ} (hr : 0 < r) (t : ℤ) (z : ℂ) :
    ‖radialPowerPotential f r (t, z)‖ = ‖f t‖ * ‖z‖ ^ r := by
  rw [radialPowerPotential_apply]
  split_ifs with hz
  · rw [hz, norm_zero, Real.zero_rpow hr.ne', mul_zero]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le _), mul_assoc]
    congr 1
    calc
      ‖z‖ ^ (r - 1) * ‖z‖ = ‖z‖ ^ (r - 1) * ‖z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖z‖ ^ (r - 1 + 1) := (Real.rpow_add hz_pos (r - 1) 1).symm
      _ = ‖z‖ ^ r := by ring_nf

/-- For every $r > 0$ and $f : \mathbb{Z} \to \mathbb{C}$, `radialPowerPotential f r` is
continuous on $\mathbb{Z} \times \mathbb{C}$. -/
theorem continuous_radialPowerPotential (f : ℤ → ℂ) {r : ℝ} (hr : 0 < r) :
    Continuous (radialPowerPotential f r) := by
  rw [continuous_prod_int_iff]
  intro t
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h0 : radialPowerPotential f r (t, 0) = 0 := by simp [radialPowerPotential_apply]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : (fun w : ℂ ↦ ‖radialPowerPotential f r (t, w)‖) =
        fun w : ℂ ↦ ‖f t‖ * ‖w‖ ^ r :=
      funext fun w ↦ norm_radialPowerPotential_apply f hr t w
    rw [hnorm_eq]
    have hcont0 : Continuous (fun w : ℂ ↦ ‖f t‖ * ‖w‖ ^ r) :=
      continuous_const.mul ((Real.continuous_rpow_const hr.le).comp continuous_norm)
    simpa [Real.zero_rpow hr.ne'] using (hcont0.continuousAt (x := (0 : ℂ))).tendsto
  · have hev : (fun w : ℂ ↦ radialPowerPotential f r (t, w)) =ᶠ[nhds z]
        fun w : ℂ ↦ f t * ((‖w‖ ^ (r - 1) : ℝ) : ℂ) * w := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      rw [radialPowerPotential_apply, ite_eq_right_iff.mpr fun h ↦ (hw h).elim]
    rw [continuousAt_congr hev]
    have hrpow : ContinuousAt (fun w : ℂ ↦ ‖w‖ ^ (r - 1)) z :=
      (Real.continuousAt_rpow_const ‖z‖ (r - 1) (.inl (norm_ne_zero_iff.mpr hz))).comp
        continuous_norm.continuousAt
    exact ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hrpow)).mul
      continuousAt_id)

/-- If $f : \mathbb{Z} \to \mathbb{C}$ is $T$-periodic, then `radialPowerPotential f r` is
$T$-time-periodic. -/
theorem isTimePeriodic_radialPowerPotential {T : ℕ} {f : ℤ → ℂ} (hf : Function.Periodic f T)
    (r : ℝ) : IsTimePeriodic T (radialPowerPotential f r) := by
  rw [isTimePeriodic_iff]
  intro t z
  simp only [radialPowerPotential_apply, hf t]

/-- Existence of $(T, K)$-periodic DNLS solutions for the continuous gauge-covariant subcubic power
nonlinearity $g_{\mathrm{rad}}(t, z) = f(t) |z|^{r - 1} z$ whenever $T \ge 1$, $K \ge 2$,
$\gamma \neq 0$, $f$ is $T$-periodic, and $0 < r < 3$. -/
theorem exists_periodic_solution_dnls_radialPower {T K : ℕ} (hT : 1 ≤ T) (hK : 2 ≤ K)
    (β ε : ℝ) {γ : ℝ} (hγ : γ ≠ 0) {f : ℤ → ℂ} (hf : Function.Periodic f T)
    {r : ℝ} (hr₀ : 0 < r) (hr₃ : r < 3) :
    ∃ φ : ℤ × ℤ → ℂ,
      IsDoublyPeriodic T K φ ∧ IsDNLSSolution β ε γ (radialPowerPotential f r) φ := by
  refine exists_periodic_solution_dnls_of_norm_tendsto hT hK β ε hγ
    (continuous_radialPowerPotential f hr₀) (isTimePeriodic_radialPowerPotential hf r)
    fun t ↦ ?_
  have hnorm_eq : (fun z : ℂ ↦ ‖radialPowerPotential f r (t, z)‖ / ‖z‖ ^ 3) =
      fun z : ℂ ↦ ‖principalPowerPotential f r (t, z)‖ / ‖z‖ ^ 3 := by
    funext z
    rw [norm_radialPowerPotential_apply f hr₀, principalPowerPotential_apply, norm_mul,
      Complex.norm_cpow_real]
  rw [hnorm_eq]
  exact (tendsto_subcubic_complex_iff_norm _).mp (tendsto_subcubic_principalPowerPotential f hr₃ t)

/-- Scalar modulus power potential $g_{\mathrm{mod}}(t, z) = f(t) |z|^r$. -/
noncomputable def modulusPowerPotential (f : ℤ → ℂ) (r : ℝ) (p : ℤ × ℂ) : ℂ :=
  f p.1 * ((‖p.2‖ ^ r : ℝ) : ℂ)

/-- Explicit unfolding of `modulusPowerPotential`. -/
theorem modulusPowerPotential_def (f : ℤ → ℂ) (r : ℝ) (p : ℤ × ℂ) :
    modulusPowerPotential f r p = f p.1 * ((‖p.2‖ ^ r : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation of `modulusPowerPotential` at $(t, z)$. -/
@[simp, grind =]
theorem modulusPowerPotential_apply (f : ℤ → ℂ) (r : ℝ) (t : ℤ) (z : ℂ) :
    modulusPowerPotential f r (t, z) = f t * ((‖z‖ ^ r : ℝ) : ℂ) := by rfl

/-- Existence of $(T, K)$-periodic DNLS solutions for the scalar modulus power nonlinearity
$g_{\mathrm{mod}}(t, z) = f(t) |z|^r$ whenever $T \ge 1$, $K \ge 2$, $\gamma \neq 0$, $f$ is
$T$-periodic, and $0 \le r < 3$. -/
theorem exists_periodic_solution_dnls_modulusPower {T K : ℕ} (hT : 1 ≤ T) (hK : 2 ≤ K)
    (β ε : ℝ) {γ : ℝ} (hγ : γ ≠ 0) {f : ℤ → ℂ} (hf : Function.Periodic f T)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₃ : r < 3) :
    ∃ φ : ℤ × ℤ → ℂ,
      IsDoublyPeriodic T K φ ∧ IsDNLSSolution β ε γ (modulusPowerPotential f r) φ := by
  have hcont : Continuous (modulusPowerPotential f r) :=
    continuous_prod_int_iff.mpr fun t ↦ by
      simp only [modulusPowerPotential_apply]
      exact continuous_const.mul
        (Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hr₀).comp continuous_norm))
  have hper : IsTimePeriodic T (modulusPowerPotential f r) := by
    rw [isTimePeriodic_iff]; intro t z; simp only [modulusPowerPotential_apply, hf t]
  refine exists_periodic_solution_dnls_of_norm_tendsto hT hK β ε hγ hcont hper fun t ↦ ?_
  have hnorm_eq : (fun z : ℂ ↦ ‖modulusPowerPotential f r (t, z)‖ / ‖z‖ ^ 3) =
      fun z : ℂ ↦ ‖principalPowerPotential f r (t, z)‖ / ‖z‖ ^ 3 := by
    funext z
    rw [modulusPowerPotential_apply, principalPowerPotential_apply, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) r),
      Complex.norm_cpow_real]
  rw [hnorm_eq]
  exact (tendsto_subcubic_complex_iff_norm _).mp (tendsto_subcubic_principalPowerPotential f hr₃ t)

/-- Existence of $(T, K)$-periodic DNLS solutions for the holomorphic integer power potential
`principalPowerPotential f (n : ℝ)` ($g(t, z) = f(t) z^n$) whenever $T \ge 1$, $K \ge 2$,
$\gamma \neq 0$, $f$ is $T$-periodic, and $n \in \{0, 1, 2\}$ ($n < 3$). -/
theorem exists_periodic_solution_dnls_natPower {T K : ℕ} (hT : 1 ≤ T) (hK : 2 ≤ K)
    (β ε : ℝ) {γ : ℝ} (hγ : γ ≠ 0) {f : ℤ → ℂ} (hf : Function.Periodic f T)
    {n : ℕ} (hn : n < 3) :
    ∃ φ : ℤ × ℤ → ℂ,
      IsDoublyPeriodic T K φ ∧ IsDNLSSolution β ε γ (principalPowerPotential f (n : ℝ)) φ := by
  have hcont : Continuous (principalPowerPotential f (n : ℝ)) := by
    rw [continuous_prod_int_iff]
    intro t
    have heq : (fun z : ℂ ↦ principalPowerPotential f (n : ℝ) (t, z)) =
        fun z : ℂ ↦ f t * z ^ n := by
      funext z
      rw [principalPowerPotential_apply, Complex.ofReal_natCast, Complex.cpow_natCast]
    rw [heq]
    exact continuous_const.mul (continuous_pow n)
  exact exists_periodic_solution_dnls hT hK β ε hγ hcont
    (isTimePeriodic_principalPowerPotential hf (n : ℝ))
    (tendsto_subcubic_principalPowerPotential f (by exact_mod_cast hn))

/-! ### Non-degenerate intended-domain periodic DNLS solution witness -/

/-- Concrete $2$-time-periodic superlinear subcubic potential
$g_0(t, z) = \mathbf{1}_{2\mathbb{Z}}(t) + i \mathbf{1}_{2\mathbb{Z}+1}(t) + |z| z$ on
$\mathbb{Z} \times \mathbb{C}$. -/
noncomputable def concreteSubcubicPotential (p : ℤ × ℂ) : ℂ :=
  (if p.1 % 2 = 0 then (1 : ℂ) else Complex.I) + (‖p.2‖ : ℂ) * p.2

/-- Pointwise evaluation of `concreteSubcubicPotential` at $(t, z)$. -/
@[simp, grind =]
theorem concreteSubcubicPotential_apply (t : ℤ) (z : ℂ) :
    concreteSubcubicPotential (t, z) =
      (if t % 2 = 0 then (1 : ℂ) else Complex.I) + (‖z‖ : ℂ) * z := by rfl

/-- Joint intended-domain non-vacuity witness on $\mathbb{Z}_2 \times \mathbb{Z}_3$ ($T = 2 \ge 1$,
$K = 3 \ge 2$, $\beta = 1 > 0$, $\varepsilon = 1 > 0$, $\gamma = 1 \neq 0$):
`concreteSubcubicPotential` satisfies continuity, $2$-periodicity in time, and subcubic decay at
infinity, and the discrete nonlinear Schrödinger equation admits a $(2, 3)$-periodic solution
$\varphi : \mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$ that is both non-zero and non-constant. -/
theorem intended_domain_nontrivial_dnls_solution :
    Continuous concreteSubcubicPotential ∧
      IsTimePeriodic 2 concreteSubcubicPotential ∧
      (∀ t : ℤ, Filter.Tendsto
        (fun z : ℂ ↦ concreteSubcubicPotential (t, z) / (‖z‖ : ℂ) ^ 3)
        (Bornology.cobounded ℂ) (nhds 0)) ∧
      ∃ φ : ℤ × ℤ → ℂ,
        IsDoublyPeriodic 2 3 φ ∧
          IsDNLSSolution 1 1 1 concreteSubcubicPotential φ ∧
          φ ≠ 0 ∧
          ¬∃ c : ℂ, ∀ p : ℤ × ℤ, φ p = c := by
  let f₀ : ℤ → ℂ := fun t ↦ if t % 2 = 0 then (1 : ℂ) else Complex.I
  have hcont : Continuous concreteSubcubicPotential := by
    rw [continuous_prod_int_iff]
    intro t
    simp only [concreteSubcubicPotential_apply]
    exact continuous_const.add
      ((Complex.continuous_ofReal.comp continuous_norm).mul continuous_id)
  have hper : IsTimePeriodic 2 concreteSubcubicPotential := by
    rw [isTimePeriodic_iff]
    intro t z
    simp only [concreteSubcubicPotential_apply]
    have hmod : (t + ((2 : ℕ) : ℤ)) % 2 = t % 2 := Int.add_emod_right t 2
    rw [hmod]
  have hsub : ∀ t : ℤ, Filter.Tendsto
      (fun z : ℂ ↦ concreteSubcubicPotential (t, z) / (‖z‖ : ℂ) ^ 3)
      (Bornology.cobounded ℂ) (nhds 0) := by
    intro t
    have h1 := tendsto_const_div_norm_cube_cobounded (f₀ t)
    have h2 : Filter.Tendsto (fun z : ℂ ↦ ((‖z‖ : ℂ) * z) / (‖z‖ : ℂ) ^ 3)
        (Bornology.cobounded ℂ) (nhds 0) := by
      rw [tendsto_subcubic_complex_iff_norm]
      have hinv : Filter.Tendsto (fun z : ℂ ↦ ‖z‖⁻¹) (Bornology.cobounded ℂ) (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
      refine hinv.congr' ?_
      filter_upwards [tendsto_norm_cobounded_atTop.eventually (Filter.eventually_gt_atTop 0)] with
        z hz
      have hzne : ‖z‖ ≠ 0 := hz.ne'
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
      field_simp
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr fun z ↦ ?_
    simp only [concreteSubcubicPotential_apply, f₀, add_div]
  obtain ⟨φ, hφ_per, hφ_sol⟩ := exists_periodic_solution_dnls
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) 1 1 one_ne_zero hcont hper hsub
  have hφ_ne_zero : φ ≠ 0 := by
    intro h0
    have h00 := (isDNLSSolution_iff_expanded.mp hφ_sol) 0 0
    simp [h0] at h00
  have hφ_nonconst : ¬∃ c : ℂ, ∀ p : ℤ × ℤ, φ p = c := by
    rintro ⟨c, hc⟩
    have h00 := (isDNLSSolution_iff_expanded.mp hφ_sol) 0 0
    have h10 := (isDNLSSolution_iff_expanded.mp hφ_sol) 1 0
    simp only [hc, sub_self, mul_zero, zero_add, concreteSubcubicPotential_apply] at h00 h10
    norm_num at h00 h10
    have heq_one_I : (1 : ℂ) + (‖c‖ : ℂ) * c = Complex.I + (‖c‖ : ℂ) * c := h00.symm.trans h10
    have h1I : (1 : ℂ) = Complex.I := add_right_cancel heq_one_I
    have him := congrArg Complex.im h1I
    simp at him
  exact ⟨hcont, hper, hsub, φ, hφ_per, hφ_sol, hφ_ne_zero, hφ_nonconst⟩

end Papers.arxiv_2605_29145
