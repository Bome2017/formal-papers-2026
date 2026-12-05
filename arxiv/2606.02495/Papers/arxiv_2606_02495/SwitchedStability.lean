module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Ward, Nicos Georgiou, Peter Giesl,
   "Construction of Lyapunov Functions for Switched Systems using Meshfree Collocation",
   arXiv:2606.02495, https://arxiv.org/abs/2606.02495, DOI:
   https://doi.org/10.1016/j.ifacol.2025.11.009. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Dynamics.HybridSystem.TimeDomain
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Switched Dynamical Systems, Lyapunov Stability, and State-Space Partitions

Formalizes Sections 2, 3 (up to Theorem 3.1), and 3.1 of Jay Ward, Nicos Georgiou, and
Peter Giesl, *"Construction of Lyapunov Functions for Switched Systems using Meshfree
Collocation"* (`arXiv:2606.02495`):

1. **Non-Zeno switched trajectories (`IsSwitchedTrajectory`)**: continuous trajectories
   $x : [0, \infty) \to \Omega \subset \mathbb{R}^d$ governed on each inter-switch interval
   $[\tau_n, \tau_{n+1}]$ by $\dot{x}(t) = f_{\sigma(n)}(x(t))$ with $x(t) \in C_{\sigma(n)}$
   along a non-Zeno event schedule $\tau_n \to \infty$ (avoiding sliding modes via finitely many
   switches in finite time).
2. **Strict switched Lyapunov functions (`IsSwitchedLyapunovFunction`) and asymptotic stability
   (`thmStability`)**: a $C^1(\Omega)$ function $V$ with $V(0) = 0$, $V(x) > 0$, and orbital
   derivative $\langle \nabla V(x), f_i(x) \rangle \le -\gamma(\|x\|_2)$ on each
   $C_i \setminus \{0\}$ for a class-$\mathcal{K}$ function $\gamma$ ensures Lyapunov stability
   and local attractivity of the equilibrium $x = 0$.
3. **Active-mode state-space partition (`partitionCell`)**: the disjoint decomposition of
   $\Omega = \bigcup_{i \in I} C_i$ into cells
   $\Omega^P = (\bigcap_{i \in P} C_i) \cap (\bigcap_{j \in I \setminus P} C_j^c)$ for nonempty
   $P \subseteq I$, including the three-cell two-mode specialization.

## Main declarations

- `IsSwitchedTrajectory`: continuous non-Zeno switched solution trajectory on $\Omega$.
- `IsSwitchedLyapunovFunction`: strict Lyapunov function for a switched system on $\Omega$.
- `IsSwitchedLyapunovStable`, `IsSwitchedAsympStable`: Lyapunov and asymptotic stability of the
  origin for the switched system.
- `thmStability`: strict switched Lyapunov functions imply asymptotic stability of $x = 0$.
- `partitionCell`, `partitionCell_disjoint`, `iUnion_partitionCell_eq`, `partitionCell_two_modes`:
  active-mode partition cells $\Omega^P$, pairwise disjointness, covering identity, and two-mode
  decomposition.

## Source correspondence

- `main.tex` (`arXiv:2606.02495`, lines 188–252):
  - Equations `\eqref{eqnfis}`, `\eqref{eqnLyapSwitch}`: `IsSwitchedTrajectory`,
    `IsSwitchedLyapunovFunction`.
  - Theorem 3.1: `thmStability`.
  - Section 3.1, Equation `\eqref{eqnOPDef}`, Figure 1: `partitionCell`, `partitionCell_disjoint`,
    `iUnion_partitionCell_eq`, `partitionCell_two_modes`.

## Formalization Notes

None in this section (see `README.md#formalization-notes` for Section 4 quadrant notation).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2606_02495

section SwitchedSystem

variable {ι : Type*} {d : ℕ}

/-- A continuous trajectory `x : ℝ → EuclideanSpace ℝ (Fin d)` is a non-Zeno switched solution
of `ẋ(t) = f_i(x(t))` (`i ∈ I`, active on `C_i ⊆ Ω`) along switching times `τ : ℕ → ℝ` and
mode sequence `σ : ℕ → ι` if `τ` is a non-Zeno event schedule (`τ 0 = 0`, monotone, `τ n → ∞`),
each mode `σ n` lies in `I`, `x` is continuous on `[0, ∞)`, and on every epoch `[τ n, τ (n + 1)]`
the state stays in `C (σ n)` with `HasDerivWithinAt x (f (σ n) (x t)) (Icc (τ n) (τ (n + 1))) t`. -/
def IsSwitchedTrajectory (I : Finset ι) (C : ι → Set (EuclideanSpace ℝ (Fin d)))
    (f : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℕ → ℝ) (σ : ℕ → ι) : Prop :=
  Dynamics.IsEventSchedule τ ∧ Tendsto τ atTop atTop ∧
    (∀ n : ℕ, σ n ∈ I) ∧ ContinuousOn x (Ici 0) ∧
    ∀ n : ℕ, ∀ t ∈ Icc (τ n) (τ (n + 1)),
      x t ∈ C (σ n) ∧ HasDerivWithinAt x (f (σ n) (x t)) (Icc (τ n) (τ (n + 1))) t

theorem isSwitchedTrajectory_def (I : Finset ι) (C : ι → Set (EuclideanSpace ℝ (Fin d)))
    (f : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℕ → ℝ) (σ : ℕ → ι) :
    IsSwitchedTrajectory I C f x τ σ =
      (Dynamics.IsEventSchedule τ ∧ Tendsto τ atTop atTop ∧
        (∀ n : ℕ, σ n ∈ I) ∧ ContinuousOn x (Ici 0) ∧
        ∀ n : ℕ, ∀ t ∈ Icc (τ n) (τ (n + 1)),
          x t ∈ C (σ n) ∧ HasDerivWithinAt x (f (σ n) (x t)) (Icc (τ n) (τ (n + 1))) t) := by
  rw [IsSwitchedTrajectory]

@[simp]
theorem isSwitchedTrajectory_iff {I : Finset ι} {C : ι → Set (EuclideanSpace ℝ (Fin d))}
    {f : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {τ : ℕ → ℝ} {σ : ℕ → ι} :
    IsSwitchedTrajectory I C f x τ σ ↔
      Dynamics.IsEventSchedule τ ∧ Tendsto τ atTop atTop ∧
        (∀ n : ℕ, σ n ∈ I) ∧ ContinuousOn x (Ici 0) ∧
        ∀ n : ℕ, ∀ t ∈ Icc (τ n) (τ (n + 1)),
          x t ∈ C (σ n) ∧ HasDerivWithinAt x (f (σ n) (x t)) (Icc (τ n) (τ (n + 1))) t := by
  rw [IsSwitchedTrajectory]

/-- The constant equilibrium trajectory `x ≡ 0` is a switched trajectory whenever `0 ∈ C i` and
`f i 0 = 0` for all `i ∈ I`. -/
theorem isSwitchedTrajectory_zero {I : Finset ι} {C : ι → Set (EuclideanSpace ℝ (Fin d))}
    {f : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h0C : ∀ i ∈ I, (0 : EuclideanSpace ℝ (Fin d)) ∈ C i)
    (hf0 : ∀ i ∈ I, f i 0 = 0) {τ : ℕ → ℝ} (hτ : Dynamics.IsEventSchedule τ)
    (hτ_top : Tendsto τ atTop atTop) {σ : ℕ → ι} (hσ : ∀ n : ℕ, σ n ∈ I) :
    IsSwitchedTrajectory I C f (fun _ ↦ 0) τ σ := by
  refine ⟨hτ, hτ_top, hσ, continuousOn_const, fun n t _ ↦ ⟨h0C (σ n) (hσ n), ?_⟩⟩
  rw [hf0 (σ n) (hσ n)]
  exact hasDerivWithinAt_const t _ 0

/-- A function `V : EuclideanSpace ℝ (Fin d) → ℝ` is a strict Lyapunov function for the switched
system `(I, C, f)` on `Ω` with class-$\mathcal{K}$ decay rate `γ` if `V` is $C^1$ on `Ω`,
`V 0 = 0`, and for every `i ∈ I` and `x ∈ C i \ {0}`, `0 < V x` and the orbital derivative
`fderiv ℝ V x (f i x)` satisfies `fderiv ℝ V x (f i x) ≤ -γ ‖x‖`. -/
def IsSwitchedLyapunovFunction (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Finset ι)
    (C : ι → Set (EuclideanSpace ℝ (Fin d)))
    (f : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 V Ω ∧ V 0 = 0 ∧ ODE.IsClassK γ ∧
    ∀ i ∈ I, ∀ x ∈ C i \ ({0} : Set (EuclideanSpace ℝ (Fin d))),
      0 < V x ∧ fderiv ℝ V x (f i x) ≤ -γ ‖x‖

theorem isSwitchedLyapunovFunction_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Finset ι)
    (C : ι → Set (EuclideanSpace ℝ (Fin d)))
    (f : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ → ℝ) :
    IsSwitchedLyapunovFunction Ω I C f V γ =
      (ContDiffOn ℝ 1 V Ω ∧ V 0 = 0 ∧ ODE.IsClassK γ ∧
        ∀ i ∈ I, ∀ x ∈ C i \ ({0} : Set (EuclideanSpace ℝ (Fin d))),
          0 < V x ∧ fderiv ℝ V x (f i x) ≤ -γ ‖x‖) := by
  rw [IsSwitchedLyapunovFunction]

@[simp]
theorem isSwitchedLyapunovFunction_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} {I : Finset ι}
    {C : ι → Set (EuclideanSpace ℝ (Fin d))}
    {f : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ → ℝ} :
    IsSwitchedLyapunovFunction Ω I C f V γ ↔
      ContDiffOn ℝ 1 V Ω ∧ V 0 = 0 ∧ ODE.IsClassK γ ∧
        ∀ i ∈ I, ∀ x ∈ C i \ ({0} : Set (EuclideanSpace ℝ (Fin d))),
          0 < V x ∧ fderiv ℝ V x (f i x) ≤ -γ ‖x‖ := by
  rw [IsSwitchedLyapunovFunction]

/-- Lyapunov stability of the equilibrium `0` for the switched system `(I, C, f)`: for every
`ε > 0` there exists `δ > 0` such that every non-Zeno switched trajectory starting within
`‖x 0‖ < δ` satisfies `‖x t‖ < ε` for all `t ≥ 0`. -/
def IsSwitchedLyapunovStable (I : Finset ι) (C : ι → Set (EuclideanSpace ℝ (Fin d)))
    (f : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ > (0 : ℝ),
    ∀ (x : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℕ → ℝ) (σ : ℕ → ι),
      IsSwitchedTrajectory I C f x τ σ → ‖x 0‖ < δ → ∀ t : ℝ, 0 ≤ t → ‖x t‖ < ε

/-- Asymptotic stability of the equilibrium `0` for the switched system `(I, C, f)`: Lyapunov
stability together with local attractivity `x t → 0` as `t → ∞`. -/
def IsSwitchedAsympStable (I : Finset ι) (C : ι → Set (EuclideanSpace ℝ (Fin d)))
    (f : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsSwitchedLyapunovStable I C f ∧
    ∃ δ₀ > (0 : ℝ),
      ∀ (x : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℕ → ℝ) (σ : ℕ → ι),
        IsSwitchedTrajectory I C f x τ σ → ‖x 0‖ < δ₀ → Tendsto x atTop (𝓝 0)

private lemma exists_epoch_of_nonneg {τ : ℕ → ℝ} (hτ : Dynamics.IsEventSchedule τ)
    (hτ_top : Tendsto τ atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, t ∈ Icc (τ n) (τ (n + 1)) := by
  classical
  have hex : ∃ k : ℕ, t ≤ τ k := by
    obtain ⟨k, hk⟩ := (tendsto_atTop.mp hτ_top t).exists
    exact ⟨k, hk⟩
  let m := Nat.find hex
  have hm_le : t ≤ τ m := Nat.find_spec hex
  cases hm : m with
  | zero =>
    have h0 : τ 0 = 0 := hτ.zero_eq
    have h1 : 0 ≤ τ 1 := hτ.nonneg 1
    have htm0 : t ≤ τ 0 := hm ▸ hm_le
    exact ⟨0, by linarith, by linarith⟩
  | succ n =>
    have hlt : ¬ t ≤ τ n := Nat.find_min hex (show n < m by rw [hm]; exact Nat.lt_succ_self n)
    have htm1 : t ≤ τ (n + 1) := hm ▸ hm_le
    exact ⟨n, le_of_not_ge hlt, htm1⟩

private lemma antitoneOn_piecewise_of_deriv_le {φ : ℝ → ℝ} {τ : ℕ → ℝ}
    (hτ : Dynamics.IsEventSchedule τ) (hτ_top : Tendsto τ atTop atTop)
    (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_deriv : ∀ n : ℕ, ∀ t ∈ Icc (τ n) (τ (n + 1)),
      ∃ d' : ℝ, HasDerivWithinAt φ d' (Icc (τ n) (τ (n + 1))) t ∧ d' ≤ 0) :
    AntitoneOn φ (Ici 0) := by
  have hepoch : ∀ n : ℕ, AntitoneOn φ (Icc (τ n) (τ (n + 1))) := by
    intro n
    refine antitoneOn_of_deriv_nonpos (convex_Icc (τ n) (τ (n + 1)))
      (hφ_cont.mono fun s hs ↦ show 0 ≤ s from (hτ.nonneg n).trans hs.1)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · obtain ⟨d', hd', _⟩ := hφ_deriv n t (interior_subset ht)
      exact (hd'.differentiableWithinAt.differentiableAt
        (mem_interior_iff_mem_nhds.mp ht)).differentiableWithinAt
    · obtain ⟨d', hd', hd'_le⟩ := hφ_deriv n t (interior_subset ht)
      have hnhds : Icc (τ n) (τ (n + 1)) ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
      have hd_eq : deriv φ t = d' :=
        ((hd'.differentiableWithinAt.differentiableAt hnhds).hasDerivAt).unique
          (hd'.hasDerivAt hnhds)
      rwa [hd_eq]
  have hprefix : ∀ N : ℕ, ∀ s ∈ Icc (0 : ℝ) (τ N), φ s ≤ φ 0 := by
    intro N
    induction N with
    | zero =>
      intro s hs
      rw [hτ.zero_eq] at hs
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0; exact le_rfl
    | succ n ih =>
      intro s hs
      rcases le_or_gt s (τ n) with hle | hgt
      · exact ih s ⟨hs.1, hle⟩
      · have h1 : φ s ≤ φ (τ n) :=
          hepoch n ⟨le_rfl, hτ.monotone (Nat.le_succ n)⟩ ⟨hgt.le, hs.2⟩ hgt.le
        have h2 : φ (τ n) ≤ φ 0 := ih (τ n) ⟨hτ.nonneg n, le_rfl⟩
        exact h1.trans h2
  intro a ha b hb hab
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hτ_top b).exists
  have hind : ∀ k : ℕ, ∀ u v : ℝ, u ≤ v → u ∈ Icc (0 : ℝ) (τ k) → v ∈ Icc (0 : ℝ) (τ k) →
      φ v ≤ φ u := by
    intro k
    induction k with
    | zero =>
      intro u v _ hu hv
      rw [hτ.zero_eq] at hu hv
      have hu0 : u = 0 := le_antisymm hu.2 hu.1
      have hv0 : v = 0 := le_antisymm hv.2 hv.1
      subst hu0 hv0; exact le_rfl
    | succ n ih =>
      intro u v huv hu hv
      rcases le_or_gt v (τ n) with hv_le | hv_gt
      · exact ih u v huv ⟨hu.1, huv.trans hv_le⟩ ⟨hv.1, hv_le⟩
      · rcases le_or_gt u (τ n) with hu_le | hu_gt
        · have h1 : φ v ≤ φ (τ n) :=
            hepoch n ⟨le_rfl, hτ.monotone (Nat.le_succ n)⟩ ⟨hv_gt.le, hv.2⟩ hv_gt.le
          have h2 : φ (τ n) ≤ φ u := ih u (τ n) hu_le ⟨hu.1, hu_le⟩ ⟨hτ.nonneg n, le_rfl⟩
          exact h1.trans h2
        · exact hepoch n ⟨hu_gt.le, hu.2⟩ ⟨hv_gt.le, hv.2⟩ huv
  exact hind N a b hab ⟨ha, hab.trans hN⟩ ⟨hb, hN⟩

private lemma exists_first_norm_hit {x : ℝ → EuclideanSpace ℝ (Fin d)} {T r : ℝ}
    (hT : 0 ≤ T) (hx : ContinuousOn x (Icc 0 T)) (h0 : ‖x 0‖ < r) (hT_ge : r ≤ ‖x T‖) :
    ∃ tstar ∈ Icc 0 T, ‖x tstar‖ = r := by
  have hcont : ContinuousOn (fun t ↦ ‖x t‖) (Icc 0 T) := continuous_norm.comp_continuousOn hx
  have hmem : r ∈ Icc ‖x 0‖ ‖x T‖ := ⟨h0.le, hT_ge⟩
  obtain ⟨tstar, htstar, heq⟩ := intermediate_value_Icc hT hcont hmem
  exact ⟨tstar, htstar, heq⟩

private lemma sphere_inf_pos_of_pos {V : EuclideanSpace ℝ (Fin d) → ℝ} {r : ℝ}
    (hV_cont : ContinuousOn V (Metric.sphere 0 r))
    (hV_pos : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r, 0 < V y) :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r).Nonempty →
      0 < sInf (V '' Metric.sphere 0 r) := by
  intro hne
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r) := isCompact_sphere 0 r
  obtain ⟨y₀, hy₀, hy₀_min⟩ := hcomp.exists_isMinOn hne hV_cont
  have h_eq : sInf (V '' Metric.sphere 0 r) = V y₀ := by
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact (hV_pos y hy).le⟩ (mem_image_of_mem V hy₀)
    · refine le_csInf (hne.image V) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hy₀_min hy
  rw [h_eq]
  exact hV_pos y₀ hy₀

/-- **Theorem 3.1 (`thmStability`)**: If `Ω ⊆ ℝ^d` is open with `0 ∈ Ω`,
the domains `C_i` cover `Ω` with `0 ∈ C_i` and `f_i(0) = 0`, and there exists a strict switched
Lyapunov function `V ∈ C^1(Ω)` satisfying `\eqref{eqnLyapSwitch}` for all `i ∈ I`, then the
equilibrium `x = 0` of the switched system is asymptotically stable. -/
theorem thmStability {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ Ω) {I : Finset ι}
    {C : ι → Set (EuclideanSpace ℝ (Fin d))}
    {f : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hC_sub : ∀ i ∈ I, C i ⊆ Ω)
    (hC_cov : Ω ⊆ ⋃ i ∈ I, C i)
    (hf0 : ∀ i ∈ I, f i 0 = 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ → ℝ}
    (hV : IsSwitchedLyapunovFunction Ω I C f V γ) :
    IsSwitchedAsympStable I C f := by
  obtain ⟨hV_c1, hV0, hγ, hV_dec⟩ := hV
  have hV_cont : ContinuousOn V Ω := hV_c1.continuousOn
  have hV_pos_on : ∀ y ∈ Ω, y ≠ 0 → 0 < V y := by
    intro y hy hy0
    obtain ⟨i, hi, hyC⟩ := mem_iUnion₂.mp (hC_cov hy)
    exact (hV_dec i hi y ⟨hyC, hy0⟩).1
  have hV_nonneg_on : ∀ y ∈ Ω, 0 ≤ V y := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [hV0]
    · exact (hV_pos_on y hy hy0).le
  obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.isOpen_iff.mp hΩ_open 0 h0_mem
  have hV_deriv_traj : ∀ (x : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℕ → ℝ) (σ : ℕ → ι),
      IsSwitchedTrajectory I C f x τ σ → ∀ n : ℕ, ∀ t ∈ Icc (τ n) (τ (n + 1)),
        ∃ d' : ℝ, HasDerivWithinAt (V ∘ x) d' (Icc (τ n) (τ (n + 1))) t ∧
          d' ≤ -γ ‖x t‖ := by
    intro x τ σ hx n t ht
    obtain ⟨_, _, hσ, _, hstep⟩ := hx
    obtain ⟨hxC, hxd⟩ := hstep n t ht
    have hxΩ : x t ∈ Ω := hC_sub (σ n) (hσ n) hxC
    have hVf : HasFDerivAt V (fderiv ℝ V (x t)) (x t) :=
      (hV_c1.differentiableOn one_ne_zero (x t) hxΩ).differentiableAt (hΩ_open.mem_nhds hxΩ)
        |>.hasFDerivAt
    refine ⟨fderiv ℝ V (x t) (f (σ n) (x t)), hVf.comp_hasDerivWithinAt t hxd, ?_⟩
    rcases eq_or_ne (x t) 0 with hxt0 | hxt0
    · rw [hxt0, hf0 (σ n) (hσ n), map_zero, norm_zero, hγ.map_zero, neg_zero]
    · exact (hV_dec (σ n) (hσ n) (x t) ⟨hxC, hxt0⟩).2
  have hlyap : IsSwitchedLyapunovStable I C f := by
    intro ε hε
    let ε' : ℝ := min (ε / 2) (r₀ / 2)
    have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos hr₀)
    have hε'_lt_r₀ : ε' < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
    have hε'_lt_ε : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    rcases eq_or_ne d 0 with rfl | hd
    · refine ⟨ε', hε'_pos, fun x _ _ _ _ t _ ↦ ?_⟩
      have hx0_eq : x t = 0 := Subsingleton.elim (x t) 0
      rw [hx0_eq, norm_zero]
      exact hε
    · have hne_sph : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) ε').Nonempty := by
        let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
        refine ⟨ε' • EuclideanSpace.single i₀ 1, ?_⟩
        simp [norm_smul, Real.norm_of_nonneg hε'_pos.le]
      have hsph_sub : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) ε' ⊆ Ω := fun y hy ↦
        hball_sub (by simpa [Metric.mem_ball, Metric.mem_sphere] using hy.trans_lt hε'_lt_r₀)
      let c := sInf (V '' Metric.sphere 0 ε')
      have hc_pos : 0 < c := sphere_inf_pos_of_pos (hV_cont.mono hsph_sub)
        (fun y hy ↦ hV_pos_on y (hsph_sub hy) (by
          intro hy0
          rw [hy0, Metric.mem_sphere, dist_self] at hy
          linarith)) hne_sph
      have hV_cont_0 : ContinuousAt V 0 :=
        (hV_cont 0 h0_mem).continuousAt (hΩ_open.mem_nhds h0_mem)
      obtain ⟨δ₁, hδ₁, hV_small⟩ := Metric.tendsto_nhds_nhds.mp hV_cont_0.tendsto c hc_pos
      refine ⟨min δ₁ ε', lt_min hδ₁ hε'_pos, fun x τ σ hx hx0 T hT ↦ ?_⟩
      have ⟨hτ, hτ_top, hσ, hx_cont, hstep⟩ := hx
      have hVx_anti : AntitoneOn (V ∘ x) (Ici 0) :=
        antitoneOn_piecewise_of_deriv_le hτ hτ_top
          (hV_cont.comp hx_cont fun t ht ↦ by
            obtain ⟨n, hn⟩ := exists_epoch_of_nonneg hτ hτ_top ht
            exact hC_sub (σ n) (hσ n) (hstep n t hn).1)
          (fun n t ht ↦ by
            obtain ⟨d', hd', hd'_le⟩ := hV_deriv_traj x τ σ hx n t ht
            exact ⟨d', hd', hd'_le.trans (neg_nonpos.mpr (hγ.nonneg (norm_nonneg _)))⟩)
      have hVx0_lt : V (x 0) < c := by
        have hdist0 : dist (x 0) 0 < δ₁ := by
          simpa [dist_zero_right] using hx0.trans_le (min_le_left _ _)
        have h := hV_small hdist0
        rw [hV0, Real.dist_eq, sub_zero] at h
        exact (le_abs_self _).trans_lt h
      by_contra hnot
      have hT_ge : ε' ≤ ‖x T‖ := hε'_lt_ε.le.trans (not_lt.mp hnot)
      have hx0_lt_ε' : ‖x 0‖ < ε' := hx0.trans_le (min_le_right _ _)
      obtain ⟨tstar, htstar, heq⟩ :=
        exists_first_norm_hit hT (hx_cont.mono Icc_subset_Ici_self) hx0_lt_ε' hT_ge
      have hc_le : c ≤ V (x tstar) :=
        csInf_le ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact hV_nonneg_on y (hsph_sub hy)⟩
          (mem_image_of_mem V (by simpa [Metric.mem_sphere] using heq))
      have hanti_star : V (x tstar) ≤ V (x 0) := hVx_anti le_rfl htstar.1 htstar.1
      linarith
  obtain ⟨δ₀, hδ₀, htrap⟩ := hlyap (r₀ / 2) (half_pos hr₀)
  refine ⟨hlyap, δ₀, hδ₀, fun x τ σ hx hx0 ↦ ?_⟩
  have ⟨hτ, hτ_top, _, hx_cont, _⟩ := hx
  have hstay : ∀ t : ℝ, 0 ≤ t → ‖x t‖ < r₀ / 2 := htrap x τ σ hx hx0
  have hxΩ : ∀ t : ℝ, 0 ≤ t → x t ∈ Ω := fun t ht ↦
    hball_sub (by simpa [Metric.mem_ball] using (hstay t ht).trans (half_lt_self hr₀))
  have hVx_cont : ContinuousOn (V ∘ x) (Ici 0) := hV_cont.comp hx_cont hxΩ
  have hVx_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ V (x t) := fun t ht ↦ hV_nonneg_on (x t) (hxΩ t ht)
  have hVx_anti : AntitoneOn (V ∘ x) (Ici 0) :=
    antitoneOn_piecewise_of_deriv_le hτ hτ_top hVx_cont fun n t ht ↦ by
      obtain ⟨d', hd', hd'_le⟩ := hV_deriv_traj x τ σ hx n t ht
      exact ⟨d', hd', hd'_le.trans (neg_nonpos.mpr (hγ.nonneg (norm_nonneg _)))⟩
  have hVx_zero : Tendsto (V ∘ x) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hV_small : ∃ T ≥ (0 : ℝ), V (x T) < ε := by
      by_contra hnot
      push Not at hnot
      have hV_cont_0 : ContinuousAt V 0 :=
        (hV_cont 0 h0_mem).continuousAt (hΩ_open.mem_nhds h0_mem)
      obtain ⟨η, hη, hV_lt_ε⟩ := Metric.tendsto_nhds_nhds.mp hV_cont_0.tendsto ε hε
      have hnorm_ge : ∀ t : ℝ, 0 ≤ t → η ≤ ‖x t‖ := fun t ht ↦ by
        by_contra hlt_η
        have h := hV_lt_ε (by simpa [dist_zero_right] using not_le.mp hlt_η)
        rw [hV0, Real.dist_eq, sub_zero, abs_of_nonneg (hVx_nonneg t ht)] at h
        linarith [hnot t ht]
      let c := γ η
      have hc_pos : 0 < c := hγ.pos hη
      have hshift_anti : AntitoneOn (fun t ↦ V (x t) + c * t) (Ici 0) :=
        antitoneOn_piecewise_of_deriv_le hτ hτ_top
          (hVx_cont.add (continuousOn_const.mul continuousOn_id)) fun n t ht ↦ by
            obtain ⟨d', hd', hd'_le⟩ := hV_deriv_traj x τ σ hx n t ht
            have hlin : HasDerivWithinAt (fun s : ℝ ↦ c * s) c (Icc (τ n) (τ (n + 1))) t := by
              simpa using ((hasDerivWithinAt_id t (Icc (τ n) (τ (n + 1)))).const_mul c)
            have ht0 : 0 ≤ t := (hτ.nonneg n).trans ht.1
            have hγ_ge : c ≤ γ ‖x t‖ := hγ.monotoneOn hη.le (norm_nonneg _) (hnorm_ge t ht0)
            exact ⟨d' + c, hd'.add hlin, by linarith⟩
      let T₁ := max 0 ((V (x 0) + 1) / c)
      have hT₁ : 0 ≤ T₁ := le_max_left _ _
      have h1 := hshift_anti le_rfl hT₁ hT₁
      simp only [mul_zero, add_zero] at h1
      have h2 : V (x 0) + 1 ≤ c * T₁ :=
        (mul_div_cancel₀ (V (x 0) + 1) hc_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hc_pos.le)
      linarith [hVx_nonneg T₁ hT₁]
    obtain ⟨T, hT0, hVT⟩ := hV_small
    refine ⟨T, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := hT0.trans ht
    rw [Function.comp_def, Real.dist_eq, sub_zero, abs_of_nonneg (hVx_nonneg t ht0)]
    exact (hVx_anti hT0 ht0 ht).trans_lt hVT
  rcases eq_or_ne d 0 with rfl | hd
  · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨0, fun t _ ↦ ?_⟩
    have hx0_eq : x t = 0 := Subsingleton.elim (x t) 0
    simpa [hx0_eq] using hε
  · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    let ε' : ℝ := min (ε / 2) (r₀ / 2)
    have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos hr₀)
    have hε'_lt_ε : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hε'_le_half_r₀ : ε' ≤ r₀ / 2 := min_le_right _ _
    let ann : Set (EuclideanSpace ℝ (Fin d)) := {y | ε' ≤ ‖y‖ ∧ ‖y‖ ≤ r₀ / 2}
    have hann_comp : IsCompact ann :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (r₀ / 2))
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
        fun y hy ↦ by simpa [Metric.mem_closedBall] using hy.2
    have hann_ne : ann.Nonempty := by
      let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
      refine ⟨ε' • EuclideanSpace.single i₀ 1, ?_⟩
      simp [ann, norm_smul, Real.norm_of_nonneg hε'_pos.le, hε'_le_half_r₀]
    have hann_sub : ann ⊆ Ω := fun y hy ↦
      hball_sub (by simpa [Metric.mem_ball] using hy.2.trans_lt (half_lt_self hr₀))
    let c_ann := sInf (V '' ann)
    have hc_ann_pos : 0 < c_ann := by
      obtain ⟨y₀, hy₀, hy₀_min⟩ := hann_comp.exists_isMinOn hann_ne (hV_cont.mono hann_sub)
      have h_eq : c_ann = V y₀ := by
        apply le_antisymm
        · exact csInf_le ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact hV_nonneg_on y (hann_sub hy)⟩
            (mem_image_of_mem V hy₀)
        · refine le_csInf (hann_ne.image V) ?_
          rintro _ ⟨y, hy, rfl⟩
          exact hy₀_min hy
      rw [h_eq]
      refine hV_pos_on y₀ (hann_sub hy₀) fun hy0 ↦ ?_
      have hle0 : ε' ≤ ‖y₀‖ := hy₀.1
      rw [hy0, norm_zero] at hle0
      linarith
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hVx_zero c_ann hc_ann_pos
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    have hVt : V (x t) < c_ann := by
      have h1 := hT t ((le_max_left T 0).trans ht)
      rwa [Function.comp_def, Real.dist_eq, sub_zero, abs_of_nonneg (hVx_nonneg t ht0)] at h1
    rw [dist_zero_right]
    by_contra hnot
    have hx_ge_ε' : ε' ≤ ‖x t‖ := hε'_lt_ε.le.trans (not_lt.mp hnot)
    have hx_ann : x t ∈ ann := ⟨hx_ge_ε', (hstay t ht0).le⟩
    have hc_le : c_ann ≤ V (x t) :=
      csInf_le ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact hV_nonneg_on y (hann_sub hy)⟩
        (mem_image_of_mem V hx_ann)
    linarith

end SwitchedSystem

section StateSpacePartition

variable {ι α : Type*} [DecidableEq ι]

/-- Active-mode partition cell
`\Omega^P := (\bigcap_{i \in P} C_i) \cap (\bigcap_{j \in I \setminus P} C_j^c)`
(`\eqref{eqnOPDef}`) associated to a subset `P ⊆ I` of active vector field indices. -/
def partitionCell (I : Finset ι) (C : ι → Set α) (P : Finset ι) : Set α :=
  (⋂ i ∈ P, C i) ∩ (⋂ j ∈ I \ P, (C j)ᶜ)

theorem partitionCell_def (I : Finset ι) (C : ι → Set α) (P : Finset ι) :
    partitionCell I C P = (⋂ i ∈ P, C i) ∩ (⋂ j ∈ I \ P, (C j)ᶜ) := by
  rw [partitionCell]

@[simp]
theorem mem_partitionCell_iff {I : Finset ι} {C : ι → Set α} {P : Finset ι} {x : α} :
    x ∈ partitionCell I C P ↔ (∀ i ∈ P, x ∈ C i) ∧ (∀ j ∈ I \ P, x ∉ C j) := by
  simp [partitionCell]

/-- Distinct subsets `P₁ ≠ P₂` of `I` determine disjoint partition cells `Ω^{P₁}` and `Ω^{P₂}`. -/
theorem partitionCell_disjoint {I : Finset ι} (C : ι → Set α) {P₁ P₂ : Finset ι}
    (hP₁ : P₁ ⊆ I) (hP₂ : P₂ ⊆ I) (hne : P₁ ≠ P₂) :
    Disjoint (partitionCell I C P₁) (partitionCell I C P₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_partitionCell_iff] at hx₁ hx₂
  apply hne
  ext i
  constructor
  · intro hi
    by_contra hi₂
    exact hx₂.2 i (Finset.mem_sdiff.mpr ⟨hP₁ hi, hi₂⟩) (hx₁.1 i hi)
  · intro hi
    by_contra hi₁
    exact hx₁.2 i (Finset.mem_sdiff.mpr ⟨hP₂ hi, hi₁⟩) (hx₂.1 i hi)

/-- The union of `Ω^P` over all nonempty subsets `P ⊆ I` equals `⋃ i ∈ I, C i`. -/
theorem iUnion_partitionCell_eq (I : Finset ι) (C : ι → Set α) :
    (⋃ P ∈ I.powerset.filter Finset.Nonempty, partitionCell I C P) = ⋃ i ∈ I, C i := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_powerset, mem_iUnion, mem_partitionCell_iff,
    exists_prop]
  constructor
  · rintro ⟨P, ⟨hPI, ⟨i, hiP⟩⟩, hxP, _⟩
    exact ⟨i, hPI hiP, hxP i hiP⟩
  · rintro ⟨i, hiI, hxC⟩
    classical
    refine ⟨I.filter (fun j ↦ x ∈ C j), ⟨Finset.filter_subset _ _, ⟨i, ?_⟩⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hiI, hxC⟩
    · intro j hj
      exact (Finset.mem_filter.mp hj).2
    · intro j hj
      have hjI : j ∈ I := (Finset.mem_sdiff.mp hj).1
      have hjNot : j ∉ I.filter (fun k ↦ x ∈ C k) := (Finset.mem_sdiff.mp hj).2
      exact fun hxCj ↦ hjNot (Finset.mem_filter.mpr ⟨hjI, hxCj⟩)

/-- Two-mode partition specialization from Figure 1: for
`I = {1, 2}`, the three nonempty active subsets `{1}`, `{2}`, and `{1, 2}` yield
`C 1 ∩ (C 2)ᶜ`, `C 2 ∩ (C 1)ᶜ`, and `C 1 ∩ C 2`. -/
theorem partitionCell_two_modes (C : Fin 2 → Set α) :
    partitionCell ({0, 1} : Finset (Fin 2)) C {0} = C 0 ∩ (C 1)ᶜ ∧
      partitionCell ({0, 1} : Finset (Fin 2)) C {1} = C 1 ∩ (C 0)ᶜ ∧
      partitionCell ({0, 1} : Finset (Fin 2)) C {0, 1} = C 0 ∩ C 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;> simp

end StateSpacePartition

end Papers.arxiv_2606_02495
