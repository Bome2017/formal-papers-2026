module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "$p$-variational capacity
   of interior condensers and geometric reduction by a fixed phase", arXiv:2604.11448v1,
   https://arxiv.org/abs/2604.11448v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_11448/README.md.
-/

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.ChainRule
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Core Definitions for Phase-Induced Reduction of $p$-Variational Capacity

Foundational definitions, canonical carriers, and basic structural properties for the
$p$-variational capacity of interior condensers and one-dimensional reduction by a fixed
Lipschitz phase $\theta : \overline{\Omega} \to \mathbb{R}$ on a bounded open set
$\Omega \subset \mathbb{R}^n$.

## Main declarations

- `levelFiber`, `fiberSize`, `energyWeight`, `pushforwardWeight`: level sets $\Sigma_t \cap \Omega$,
  $(n-1)$-dimensional Hausdorff fiber size $S_\theta(t)$, energy weight $A_{p,\theta}(t)$, and
  coarea pushforward weight $w_\theta(t)$.
- `IsInteriorCondenser`, `sobolevCapacity`, `QuasiEverywhereOn`, `IsQuasiContinuousRep`: interior
  condenser pairs $(E, F)$, Sobolev $(1,p)$-capacity, quasi-everywhere predicate, and
  quasicontinuous Sobolev representatives.
- `AdmissibleCondenserClass`, `dirichletEnergy`, `relativeCapacity`, `truncateUnit`: admissible
  Sobolev potential class $\mathcal{A}_{E,F}(\Omega)$, $p$-Dirichlet energy, relative $p$-capacity
  $\mathrm{Cap}_{p,\Omega}(E,F)$, and $[0,1]$-truncation.
- `sublevelPlate`, `superlevelPlate`, `IsAdmissibleLevels`: phase-induced plates $(E_a, F_b)$ and
  admissible levels.
- `IsW11On`, `reducedEnergy`, `reducedCapacity`, `reducedResistance`, `optimalProfile`,
  `linearProfile`: one-dimensional reduced variational functional $\mathcal{E}_{p,\theta}$,
  reduced capacity $\mathrm{cap}_{p,\theta}(a,b)$, reduced resistance $R_{p,\theta}(a,b)$, explicit
  optimal profile $v_*$, and linear profile $v_{\mathrm{lin}}$.
- `localFiberSize`, `localEnergyWeight`, `localReducedResistance`: localized critical quantities
  $S_\theta^U(t)$, $A_{p,\theta}^U(t)$, and $R_{p,\theta}^U(t_0, \delta)$.
- `DirichletKernelClass`, `FiberedKernelClass`, `regularPhaseSet`, `phaseUnitNormal`,
  `normalGradPart`, `tangentialGradPart`, `fiberedGap`: linear ($p = 2$) affine class
  $\mathcal{K}_{E,F}(\Omega)$, fibered subclass, orthogonal gradient decomposition, and
  tangential gap.

## Source correspondence

- `10_setup_capacidad_fase.tex` (`\label{def:peso-energetico}`,
  `\label{def:condensador-interior}`, `\label{def:clase-admisible-capacidad}`,
  `\label{def:capacidad-p-general}`, `\label{rem:truncacion-clase-admisible}`,
  `\label{def:niveles-admisibles-fase}`, `\label{prop:niveles-admisibles-implican-condensador}`).
- `20_reduccion_1d_capacidad.tex` (`\label{def:funcional-reducido}`,
  `\label{def:capacidad-reducida}`, `\label{eq:definicion-resistencia-reducida}`,
  `\label{eq:formula-explicita-perfil-optimo}`, `\label{prop:mejora-perfil-lineal}`).
- `40_regimenes_criticos_theta.tex`
  (`\label{def:peso-local-critico}`, `\label{def:resistencia-local}`).
- `50_ejemplos.tex` (Proposition 6.6, Corollary 6.7).
-/

@[expose] public section

namespace Papers.arxiv_2604_11448

open scoped ENNReal NNReal Topology
open MeasureTheory Set Filter TopologicalSpace TauCeti

section PhaseWeights

variable {n : ℕ}

/-- The level fiber $\Sigma_t \cap \Omega = \{x \in \Omega : \theta(x) = t\}$ of a phase
$\theta : \mathbb{R}^n \to \mathbb{R}$ inside a domain $\Omega \subset \mathbb{R}^n$. -/
def levelFiber (Ω : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Ω ∩ θ ⁻¹' {t}

theorem levelFiber_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) : levelFiber Ω θ t = Ω ∩ θ ⁻¹' {t} := rfl

@[simp]
theorem mem_levelFiber_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ levelFiber Ω θ t ↔ x ∈ Ω ∧ θ x = t :=
  Iff.rfl

/-- The $(n-1)$-dimensional Euclidean Hausdorff measure
$S_\theta(t) = \mathcal{H}^{n-1}(\Sigma_t \cap \Omega)$ of the level fiber at height
$t \in \mathbb{R}$. -/
noncomputable def fiberSize (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ≥0∞ :=
  μHE[n - 1] (levelFiber Ω θ t)

theorem fiberSize_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) : fiberSize Ω θ t = μHE[n - 1] (levelFiber Ω θ t) := rfl

/-- The effective energy weight
$A_{p,\theta}(t) = \int_{\Sigma_t \cap \Omega} |\nabla\theta(x)|^{p-1}\,\mathrm{d}\mathcal{H}^{n-1}$
induced by a phase $\theta$ for exponent $p > 1$. -/
noncomputable def energyWeight (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in levelFiber Ω θ t, ENNReal.ofReal (‖_root_.gradient θ x‖ ^ (p - 1)) ∂μHE[n - 1]

theorem energyWeight_def (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    energyWeight p Ω θ t =
      ∫⁻ x in levelFiber Ω θ t, ENNReal.ofReal (‖_root_.gradient θ x‖ ^ (p - 1)) ∂μHE[n - 1] :=
  rfl

/-- The geometric coarea pushforward weight
$w_\theta(t) = \int_{\Sigma_t \cap \Omega} |\nabla\theta(x)|^{-1}\,\mathrm{d}\mathcal{H}^{n-1}(x)$.
-/
noncomputable def pushforwardWeight (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in levelFiber Ω θ t, (ENNReal.ofReal ‖_root_.gradient θ x‖)⁻¹ ∂μHE[n - 1]

theorem pushforwardWeight_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    pushforwardWeight Ω θ t =
      ∫⁻ x in levelFiber Ω θ t, (ENNReal.ofReal ‖_root_.gradient θ x‖)⁻¹ ∂μHE[n - 1] :=
  rfl

/-- The localized $(n-1)$-dimensional Hausdorff fiber size
$S_\theta^U(t) = \mathcal{H}^{n-1}(\Sigma_t \cap U)$ inside a neighborhood $U \subset \Omega$. -/
noncomputable def localFiberSize (U : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ≥0∞ :=
  fiberSize U θ t

theorem localFiberSize_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    localFiberSize U θ t = fiberSize U θ t := rfl

/-- The localized critical energy weight
$A_{p,\theta}^U(t) = \int_{\Sigma_t \cap U} |\nabla\theta(x)|^{p-1}\,\mathrm{d}\mathcal{H}^{n-1}(x)$
restricted to a neighborhood $U \subset \Omega$. -/
noncomputable def localEnergyWeight (p : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ≥0∞ :=
  energyWeight p U θ t

theorem localEnergyWeight_def (p : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    localEnergyWeight p U θ t = energyWeight p U θ t := rfl

end PhaseWeights

section CondensersAndCapacity

variable {n : ℕ}

/-- A pair $(P, Q)$ of subsets of $\Omega \subset \mathbb{R}^n$ is an interior condenser in
$\Omega$ when $P, Q \subset \Omega$, $\overline{P} \subset \Omega$, $\overline{Q} \subset \Omega$,
and $\overline{P} \cap \overline{Q} = \varnothing$. -/
def IsInteriorCondenser (Ω P Q : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  P ⊆ Ω ∧ Q ⊆ Ω ∧ closure P ⊆ Ω ∧ closure Q ⊆ Ω ∧ Disjoint (closure P) (closure Q)

theorem isInteriorCondenser_def (Ω P Q : Set (EuclideanSpace ℝ (Fin n))) :
    IsInteriorCondenser Ω P Q =
      (P ⊆ Ω ∧ Q ⊆ Ω ∧ closure P ⊆ Ω ∧ closure Q ⊆ Ω ∧ Disjoint (closure P) (closure Q)) :=
  rfl

/-- Helper converting a real exponent $p \ge 1$ into `Fact (1 ≤ ENNReal.ofReal p)` for
`TauCeti.W1p`. -/
theorem fact_one_le_ofReal {p : ℝ} (hp : 1 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩

/-- Recover $1 \le p$ from `Fact (1 ≤ ENNReal.ofReal p)`. -/
theorem one_le_of_fact_ofReal (p : ℝ) [h : Fact (1 ≤ ENNReal.ofReal p)] : 1 ≤ p := by
  have h1 : ENNReal.ofReal 1 ≤ ENNReal.ofReal p := by simpa using h.out
  by_cases hp0 : 0 ≤ p
  · exact (ENNReal.ofReal_le_ofReal_iff hp0).mp h1
  · push Not at hp0
    rw [ENNReal.ofReal_of_nonpos hp0.le] at h1
    exact absurd h1 (by simp)

/-- The global Sobolev $(1,p)$-capacity of a subset $S \subset \mathbb{R}^n$, defined as the
infimum of $\int_{\mathbb{R}^n} (|w(x)|^p + |\nabla w(x)|^p)\,\mathrm{d}x$ over functions
$w \in W^{1,p}(\mathbb{R}^n)$ satisfying $w \ge 1$ a.e. on some open neighborhood $V \supseteq S$.
-/
noncomputable def sobolevCapacity (p : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  sInf { c : ℝ≥0∞ | ∃ (hp : 1 ≤ p),
    have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    ∃ (w : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p))
      (V : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen V ∧ S ⊆ V ∧ (∀ᵐ x ∂volume.restrict V, 1 ≤ W1p.value w x) ∧
      c = ∫⁻ x, ENNReal.ofReal (|W1p.value w x| ^ p + ‖W1p.gradient w x‖ ^ p) }

theorem sobolevCapacity_def (p : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    sobolevCapacity p S =
      sInf { c : ℝ≥0∞ | ∃ (hp : 1 ≤ p),
        have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
        ∃ (w : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p))
          (V : Set (EuclideanSpace ℝ (Fin n))),
          IsOpen V ∧ S ⊆ V ∧ (∀ᵐ x ∂volume.restrict V, 1 ≤ W1p.value w x) ∧
          c = ∫⁻ x, ENNReal.ofReal (|W1p.value w x| ^ p + ‖W1p.gradient w x‖ ^ p) } :=
  rfl

/-- The Sobolev $(1,p)$-capacity of the empty set is zero. -/
theorem sobolevCapacity_empty {p : ℝ} (hp : 1 ≤ p) :
    sobolevCapacity p (∅ : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  rw [← nonpos_iff_eq_zero, sobolevCapacity_def]
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  refine sInf_le ⟨hp, 0, ∅, isOpen_empty, Subset.rfl, ?_, ?_⟩
  · simp
  · have hp0 : p ≠ 0 := by linarith
    have hval0 : W1p.value (0 : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤
        (ENNReal.ofReal p)) = 0 := by
      rw [← W1p.valueL_apply, map_zero]
    have hgrad0 : W1p.gradient (0 : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤
        (ENNReal.ofReal p)) = 0 := by
      rw [← W1p.gradientL_apply, map_zero]
    have hval : (W1p.value (0 : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤
        (ENNReal.ofReal p)) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] 0 := by
      rw [hval0]
      simpa using Lp.coeFn_zero ℝ (ENNReal.ofReal p)
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))))
    have hgrad : (W1p.gradient (0 : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤
        (ENNReal.ofReal p)) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume] 0 := by
      rw [hgrad0]
      simpa using Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))))
    symm
    rw [lintegral_eq_zero_iff']
    · filter_upwards with x
      simp [Real.zero_rpow hp0]
    · have hm1 : AEMeasurable
          (fun x : EuclideanSpace ℝ (Fin n) =>
            |W1p.value (0 : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤
              (ENNReal.ofReal p)) x| ^ p) volume := by
        simp
      have hm2 : AEMeasurable
          (fun x : EuclideanSpace ℝ (Fin n) =>
            ‖W1p.gradient (0 : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤
              (ENNReal.ofReal p)) x‖ ^ p) volume := by
        simp
      exact (hm1.add hm2).ennreal_ofReal

/-- Monotonicity of Sobolev $(1,p)$-capacity under set inclusion. -/
theorem sobolevCapacity_mono {p : ℝ} {S T : Set (EuclideanSpace ℝ (Fin n))} (hST : S ⊆ T) :
    sobolevCapacity p S ≤ sobolevCapacity p T := by
  refine sInf_le_sInf ?_
  rintro c ⟨hp, w, V, hV, hTV, hw, rfl⟩
  exact ⟨hp, w, V, hV, hST.trans hTV, hw, rfl⟩

/-- Every set of zero Sobolev $(1,p)$-capacity has zero $n$-dimensional Lebesgue measure. -/
theorem volume_eq_zero_of_sobolevCapacity_eq_zero {p : ℝ}
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : sobolevCapacity p N = 0) :
    volume N = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  have hlt : sobolevCapacity p N < ε := by
    rw [hN]
    exact hε
  rw [sobolevCapacity_def, sInf_lt_iff] at hlt
  rcases hlt with ⟨c, ⟨hp, w, V, hV_open, hNV, hwV, rfl⟩, hc_lt⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hle_V : volume V ≤ ∫⁻ x in V, ENNReal.ofReal (|W1p.value w x| ^ p) := by
    have hae : (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ≥0∞)) ≤ᵐ[volume.restrict V]
        fun x => ENNReal.ofReal (|W1p.value w x| ^ p) := by
      filter_upwards [hwV] with x hx
      have h1 : (1 : ℝ) ≤ |W1p.value w x| ^ p :=
        Real.one_le_rpow (le_trans hx (le_abs_self _)) (le_of_lt hp_pos)
      simpa using ENNReal.ofReal_le_ofReal h1
    calc
      volume V = ∫⁻ _ in V, (1 : ℝ≥0∞) := by simp
      _ ≤ ∫⁻ x in V, ENNReal.ofReal (|W1p.value w x| ^ p) := lintegral_mono_ae hae
  calc
    volume N ≤ volume V := measure_mono hNV
    _ ≤ ∫⁻ x in V, ENNReal.ofReal (|W1p.value w x| ^ p) := hle_V
    _ ≤ ∫⁻ x, ENNReal.ofReal (|W1p.value w x| ^ p) := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ x, ENNReal.ofReal (|W1p.value w x| ^ p + ‖W1p.gradient w x‖ ^ p) := by
      refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
    _ ≤ ε := le_of_lt hc_lt

/-- A property holds quasi-everywhere on $S \subset \mathbb{R}^n$ with respect to the Sobolev
$(1,p)$-capacity if it holds outside a subset $N \subset \mathbb{R}^n$ with
$\mathrm{Cap}_{1,p}(N) = 0$. -/
def QuasiEverywhereOn (p : ℝ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (P : EuclideanSpace ℝ (Fin n) → Prop) : Prop :=
  ∃ N : Set (EuclideanSpace ℝ (Fin n)), sobolevCapacity p N = 0 ∧ ∀ x ∈ S \ N, P x

theorem quasiEverywhereOn_def (p : ℝ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (P : EuclideanSpace ℝ (Fin n) → Prop) :
    QuasiEverywhereOn p S P =
      (∃ N : Set (EuclideanSpace ℝ (Fin n)), sobolevCapacity p N = 0 ∧ ∀ x ∈ S \ N, P x) :=
  rfl

/-- A function $\tilde{u} : \mathbb{R}^n \to \mathbb{R}$ is a $(1,p)$-quasicontinuous
representative of $u \in W^{1,p}(\Omega)$ if $\tilde{u} = u$ a.e. on $\Omega$ and for every
$\varepsilon > 0$ there exists an open set $G \subseteq \Omega$ with
$\mathrm{Cap}_{1,p}(G) < \varepsilon$ such that $\tilde{u}$ is continuous on
$\Omega \setminus G$. -/
def IsQuasiContinuousRep (p : ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin n))} {q : ENNReal}
    [Fact (1 ≤ q)] (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω q)
    (ut : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] ut ∧
    ∀ ε : ℝ, 0 < ε → ∃ G : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen G ∧ G ⊆ (Ω : Set _) ∧ sobolevCapacity p G < ENNReal.ofReal ε ∧
        ContinuousOn ut ((Ω : Set _) \ G)

theorem isQuasiContinuousRep_def (p : ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin n))} {q : ENNReal}
    [Fact (1 ≤ q)] (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω q)
    (ut : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsQuasiContinuousRep p u ut =
      ((W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] ut ∧
        ∀ ε : ℝ, 0 < ε → ∃ G : Set (EuclideanSpace ℝ (Fin n)),
          IsOpen G ∧ G ⊆ (Ω : Set _) ∧ sobolevCapacity p G < ENNReal.ofReal ε ∧
            ContinuousOn ut ((Ω : Set _) \ G)) :=
  rfl

/-- Any function $f : \mathbb{R}^n \to \mathbb{R}$ continuous on $\Omega$ that agrees a.e. on
$\Omega$ with $u \in W^{1,p}(\Omega)$ is a $(1,p)$-quasicontinuous representative of $u$. -/
theorem isQuasiContinuousRep_of_continuousOn {p : ℝ} (hp : 1 ≤ p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {q : ENNReal} [Fact (1 ≤ q)]
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω q)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (Ω : Set _))
    (hu : (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f) :
    IsQuasiContinuousRep p u f := by
  refine ⟨hu, fun ε hε => ⟨∅, isOpen_empty, empty_subset _, ?_, ?_⟩⟩
  · rw [sobolevCapacity_empty hp]
    exact ENNReal.ofReal_pos.mpr hε
  · simpa using hf

/-- The admissible Sobolev class $\mathcal{A}_{P,Q}(\Omega)$ of functions $u \in W^{1,p}(\Omega)$
satisfying $u \le 0$ q.e. on $P$ and $u \ge 1$ q.e. on $Q$. -/
def AdmissibleCondenserClass (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (P Q : Set (EuclideanSpace ℝ (Fin n))) :
    Set (W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω (ENNReal.ofReal p)) :=
  { u | ∃ ut : EuclideanSpace ℝ (Fin n) → ℝ,
    IsQuasiContinuousRep p u ut ∧
    QuasiEverywhereOn p P (fun x => ut x ≤ 0) ∧
    QuasiEverywhereOn p Q (fun x => 1 ≤ ut x) }

/-- The $p$-Dirichlet energy $\int_\Omega |\nabla u(x)|^p\,\mathrm{d}x$ of $u \in W^{1,p}(\Omega)$.
-/
noncomputable def dirichletEnergy (p : ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {q : ENNReal} [Fact (1 ≤ q)]
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω q) : ℝ≥0∞ :=
  ∫⁻ x in (Ω : Set _), ENNReal.ofReal (‖W1p.gradient u x‖ ^ p)

theorem dirichletEnergy_def (p : ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {q : ENNReal} [Fact (1 ≤ q)]
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω q) :
    dirichletEnergy p u = ∫⁻ x in (Ω : Set _), ENNReal.ofReal (‖W1p.gradient u x‖ ^ p) :=
  rfl

/-- The relative $p$-capacity $\mathrm{Cap}_{p,\Omega}(P, Q)$ of an interior condenser $(P, Q)$
in $\Omega$, defined as $\inf_{u \in \mathcal{A}_{P,Q}(\Omega)} \int_\Omega |\nabla u|^p$. -/
noncomputable def relativeCapacity (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (P Q : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  sInf { c : ℝ≥0∞ | ∃ u ∈ AdmissibleCondenserClass p Ω P Q, c = dirichletEnergy p u }

theorem relativeCapacity_def (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (P Q : Set (EuclideanSpace ℝ (Fin n))) :
    relativeCapacity p Ω P Q =
      sInf { c : ℝ≥0∞ | ∃ u ∈ AdmissibleCondenserClass p Ω P Q, c = dirichletEnergy p u } :=
  rfl

/-- The $[0,1]$-truncation $T(u) = \min\{1, \max\{0, u\}\} = u^+ - (u - 1)^+$ in
$W^{1,p}(\Omega)$ for $1 \le p < \infty$. -/
noncomputable def truncateUnit (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω (ENNReal.ofReal p)) :
    W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω (ENNReal.ofReal p) :=
  W1p.posPart ENNReal.ofReal_ne_top u - W1p.posPartAbove ENNReal.ofReal_ne_top zero_le_one u

theorem truncateUnit_def (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω (ENNReal.ofReal p)) :
    truncateUnit p u =
      W1p.posPart ENNReal.ofReal_ne_top u - W1p.posPartAbove ENNReal.ofReal_ne_top zero_le_one u :=
  rfl

/-- Almost everywhere on $\Omega$, the value of `truncateUnit p u` equals
$\min\{1, \max\{0, u(x)\}\}$. -/
theorem value_truncateUnit_ae (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω (ENNReal.ofReal p)) :
    (W1p.value (truncateUnit p u) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x => min 1 (max 0 (W1p.value u x)) := by
  have hval_sub : W1p.value (truncateUnit p u) =
      W1p.value (W1p.posPart ENNReal.ofReal_ne_top u) -
      W1p.value (W1p.posPartAbove ENNReal.ofReal_ne_top zero_le_one u) := by
    rw [truncateUnit_def, ← W1p.valueL_apply, ← W1p.valueL_apply, ← W1p.valueL_apply, map_sub]
  have hsub := Lp.coeFn_sub
    (W1p.value (W1p.posPart ENNReal.ofReal_ne_top u))
    (W1p.value (W1p.posPartAbove ENNReal.ofReal_ne_top zero_le_one u))
  have hpos := W1p.value_posPart ENNReal.ofReal_ne_top u
  have hpos_ae : (W1p.value (W1p.posPart ENNReal.ofReal_ne_top u) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x => max (W1p.value u x) 0 := by
    rw [hpos]
    exact Lp.coeFn_posPart (W1p.value u)
  have habove_ae := W1p.value_posPartAbove_ae ENNReal.ofReal_ne_top (zero_le_one (α := ℝ)) u
  filter_upwards [hsub, hpos_ae, habove_ae] with x hx1 hx2 hx3
  rw [hval_sub]
  have hx1' : (W1p.value (W1p.posPart ENNReal.ofReal_ne_top u) -
      W1p.value (W1p.posPartAbove ENNReal.ofReal_ne_top zero_le_one u)) x =
      W1p.value (W1p.posPart ENNReal.ofReal_ne_top u) x -
      W1p.value (W1p.posPartAbove ENNReal.ofReal_ne_top zero_le_one u) x := hx1
  rw [hx1', hx2, hx3]
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Almost everywhere on $\Omega$, the norm of the weak gradient of `truncateUnit p u` is
bounded by the norm of the weak gradient of $u$. -/
theorem norm_gradient_truncateUnit_le_ae (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω (ENNReal.ofReal p)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set _),
      ‖W1p.gradient (truncateUnit p u) x‖ ≤ ‖W1p.gradient u x‖ := by
  have hgrad_sub : W1p.gradient (truncateUnit p u) =
      W1p.gradient (W1p.posPart ENNReal.ofReal_ne_top u) -
      W1p.gradient (W1p.posPartAbove ENNReal.ofReal_ne_top zero_le_one u) := by
    rw [truncateUnit_def, W1p.gradient_sub]
  have hsub := Lp.coeFn_sub
    (W1p.gradient (W1p.posPart ENNReal.ofReal_ne_top u))
    (W1p.gradient (W1p.posPartAbove ENNReal.ofReal_ne_top zero_le_one u))
  have hg1 := W1p.gradient_posPart_ae ENNReal.ofReal_ne_top u
  have hg2 := W1p.gradient_posPartAbove_ae ENNReal.ofReal_ne_top (zero_le_one (α := ℝ)) u
  filter_upwards [hsub, hg1, hg2] with x hx1 hx2 hx3
  rw [hgrad_sub]
  have hx1' : (W1p.gradient (W1p.posPart ENNReal.ofReal_ne_top u) -
      W1p.gradient (W1p.posPartAbove ENNReal.ofReal_ne_top zero_le_one u)) x =
      W1p.gradient (W1p.posPart ENNReal.ofReal_ne_top u) x -
      W1p.gradient (W1p.posPartAbove ENNReal.ofReal_ne_top zero_le_one u) x := hx1
  rw [hx1', hx2, hx3]
  by_cases h0 : 0 < W1p.value u x
  · by_cases h1 : 1 < W1p.value u x
    · simp [h0, h1]
    · simp [h0, h1]
  · have h1 : ¬ 1 < W1p.value u x := by linarith
    simp [h0, h1]

/-- Truncation to $[0,1]$ does not increase the $p$-Dirichlet energy. -/
theorem dirichletEnergy_truncateUnit_le (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω (ENNReal.ofReal p)) :
    dirichletEnergy p (truncateUnit p u) ≤ dirichletEnergy p u := by
  have hp_nonneg : 0 ≤ p := le_trans zero_le_one (one_le_of_fact_ofReal p)
  refine lintegral_mono_ae ?_
  filter_upwards [norm_gradient_truncateUnit_le_ae p u] with x hx
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hx hp_nonneg)

/-- Truncation to $[0,1]$ preserves membership in $\mathcal{A}_{P,Q}(\Omega)$ and yields a
quasicontinuous representative bounded in $[0,1]$ everywhere on $\Omega$. -/
theorem truncateUnit_mem_admissibleCondenserClass (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω (ENNReal.ofReal p)}
    (hu : u ∈ AdmissibleCondenserClass p Ω P Q) :
    truncateUnit p u ∈ AdmissibleCondenserClass p Ω P Q := by
  rcases hu with ⟨ut, hut_qc, ⟨NP, hNP_cap, hNP⟩, ⟨NQ, hNQ_cap, hNQ⟩⟩
  refine ⟨fun x => min 1 (max 0 (ut x)), ?_, ⟨NP, hNP_cap, ?_⟩, ⟨NQ, hNQ_cap, ?_⟩⟩
  · refine ⟨?_, fun ε hε => ?_⟩
    · filter_upwards [value_truncateUnit_ae p u, hut_qc.1] with x hx1 hx2
      rw [hx1, hx2]
    · rcases hut_qc.2 ε hε with ⟨G, hG_open, hGΩ, hG_cap, hG_cont⟩
      refine ⟨G, hG_open, hGΩ, hG_cap, ?_⟩
      exact ContinuousOn.inf continuousOn_const (ContinuousOn.sup continuousOn_const hG_cont)
  · intro x hx
    have hle : ut x ≤ 0 := hNP x hx
    simp [max_eq_left hle]
  · intro x hx
    have hge : 1 ≤ ut x := hNQ x hx
    have h0 : 0 ≤ ut x := le_trans zero_le_one hge
    simp [max_eq_right h0, min_eq_left hge]

/-- Restricting the infimum in $\mathrm{Cap}_{p,\Omega}(P, Q)$ to truncated functions
$u \in \mathcal{A}_{P,Q}(\Omega)$ satisfying $0 \le u \le 1$ a.e. in $\Omega$ does not change
the relative $p$-capacity. -/
theorem relativeCapacity_eq_iInf_truncated (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (P Q : Set (EuclideanSpace ℝ (Fin n))) :
    relativeCapacity p Ω P Q =
      sInf { c : ℝ≥0∞ | ∃ u ∈ AdmissibleCondenserClass p Ω P Q,
        (∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1) ∧
        c = dirichletEnergy p u } := by
  apply le_antisymm
  · refine sInf_le_sInf ?_
    rintro c ⟨u, hu, _, rfl⟩
    exact ⟨u, hu, rfl⟩
  · refine le_sInf ?_
    rintro c ⟨u, hu, rfl⟩
    refine le_trans (sInf_le ?_) (dirichletEnergy_truncateUnit_le p u)
    refine ⟨truncateUnit p u, truncateUnit_mem_admissibleCondenserClass p hu, ?_, rfl⟩
    filter_upwards [value_truncateUnit_ae p u] with x hx
    rw [hx]
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

end CondensersAndCapacity

section PhasePlates

variable {n : ℕ}

/-- The sublevel plate $E_a = \{x \in \Omega : \theta(x) \le a\}$ induced by a phase $\theta$. -/
def sublevelPlate (Ω : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (a : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Ω | θ x ≤ a}

theorem sublevelPlate_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (a : ℝ) : sublevelPlate Ω θ a = {x ∈ Ω | θ x ≤ a} := rfl

@[simp]
theorem mem_sublevelPlate_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {a : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sublevelPlate Ω θ a ↔ x ∈ Ω ∧ θ x ≤ a :=
  Iff.rfl

/-- The superlevel plate $F_b = \{x \in \Omega : \theta(x) \ge b\}$ induced by a phase $\theta$. -/
def superlevelPlate (Ω : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Ω | b ≤ θ x}

theorem superlevelPlate_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : ℝ) : superlevelPlate Ω θ b = {x ∈ Ω | b ≤ θ x} := rfl

@[simp]
theorem mem_superlevelPlate_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {b : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ superlevelPlate Ω θ b ↔ x ∈ Ω ∧ b ≤ θ x :=
  Iff.rfl

/-- A pair $(a, b)$ with $a < b$ is a pair of admissible levels for $\theta$ on $\Omega$ if
$a < \theta(x) < b$ for every $x \in \partial\Omega$ and both plates $E_a$ and $F_b$ are nonempty.
-/
def IsAdmissibleLevels (Ω : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (a b : ℝ) : Prop :=
  a < b ∧ (∀ x ∈ frontier Ω, a < θ x ∧ θ x < b) ∧
    (sublevelPlate Ω θ a).Nonempty ∧ (superlevelPlate Ω θ b).Nonempty

theorem isAdmissibleLevels_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (a b : ℝ) :
    IsAdmissibleLevels Ω θ a b =
      (a < b ∧ (∀ x ∈ frontier Ω, a < θ x ∧ θ x < b) ∧
        (sublevelPlate Ω θ a).Nonempty ∧ (superlevelPlate Ω θ b).Nonempty) :=
  rfl

/-- If $\Omega \subset \mathbb{R}^n$ is open, $\theta$ is continuous on $\overline{\Omega}$, and
$(a, b)$ is a pair of admissible levels for $\theta$, then $(E_a, F_b)$ is an interior condenser
in $\Omega$. -/
theorem IsAdmissibleLevels.isInteriorCondenser {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContinuousOn θ (closure Ω))
    {a b : ℝ} (hadm : IsAdmissibleLevels Ω θ a b) :
    IsInteriorCondenser Ω (sublevelPlate Ω θ a) (superlevelPlate Ω θ b) := by
  rcases hadm with ⟨hab, hbdr, _, _⟩
  have hEa_sub : sublevelPlate Ω θ a ⊆ Ω := fun _ hx => hx.1
  have hFb_sub : superlevelPlate Ω θ b ⊆ Ω := fun _ hx => hx.1
  have hEa_cl_le : ∀ x ∈ closure (sublevelPlate Ω θ a), θ x ≤ a := by
    have hmem : sublevelPlate Ω θ a ⊆ closure Ω ∩ θ ⁻¹' Iic a :=
      fun x hx => ⟨subset_closure hx.1, hx.2⟩
    have hclosed : IsClosed (closure Ω ∩ θ ⁻¹' Iic a) :=
      hθ.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
    intro x hx
    exact (closure_minimal hmem hclosed hx).2
  have hFb_cl_ge : ∀ x ∈ closure (superlevelPlate Ω θ b), b ≤ θ x := by
    have hmem : superlevelPlate Ω θ b ⊆ closure Ω ∩ θ ⁻¹' Ici b :=
      fun x hx => ⟨subset_closure hx.1, hx.2⟩
    have hclosed : IsClosed (closure Ω ∩ θ ⁻¹' Ici b) :=
      hθ.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
    intro x hx
    exact (closure_minimal hmem hclosed hx).2
  refine ⟨hEa_sub, hFb_sub, ?_, ?_, ?_⟩
  · intro x hx
    have hx_cl : x ∈ closure Ω := closure_mono hEa_sub hx
    by_contra hxΩ
    have hx_fr : x ∈ frontier Ω := by
      rw [frontier_eq_closure_inter_closure, hΩ.isClosed_compl.closure_eq]
      exact ⟨hx_cl, hxΩ⟩
    exact not_lt.mpr (hEa_cl_le x hx) (hbdr x hx_fr).1
  · intro x hx
    have hx_cl : x ∈ closure Ω := closure_mono hFb_sub hx
    by_contra hxΩ
    have hx_fr : x ∈ frontier Ω := by
      rw [frontier_eq_closure_inter_closure, hΩ.isClosed_compl.closure_eq]
      exact ⟨hx_cl, hxΩ⟩
    exact not_lt.mpr (hFb_cl_ge x hx) (hbdr x hx_fr).2
  · rw [disjoint_left]
    intro x hxE hxF
    linarith [hEa_cl_le x hxE, hFb_cl_ge x hxF]

end PhasePlates

section ReducedFunctional

variable {n : ℕ}

/-- A scalar profile $v : \mathbb{R} \to \mathbb{R}$ belongs to the absolutely continuous
representative class of $W^{1,1}(a, b)$ when $v$ is continuous on $[a,b]$ and admits an
integrable weak derivative $v' \in L^1(a,b)$ on $(a,b)$. -/
def IsW11On (a b : ℝ) (v : ℝ → ℝ) : Prop :=
  ContinuousOn v (Icc a b) ∧ ∃ v' : ℝ → ℝ, IntegrableOn v' (Ioo a b) ∧
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ v v' 1

theorem isW11On_def (a b : ℝ) (v : ℝ → ℝ) :
    IsW11On a b v =
      (ContinuousOn v (Icc a b) ∧ ∃ v' : ℝ → ℝ, IntegrableOn v' (Ioo a b) ∧
        HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ v v' 1) :=
  rfl

/-- The one-dimensional reduced variational energy
$\mathcal{E}_{p,\theta}(v; a, b) = \int_a^b |v'(t)|^p A_{p,\theta}(t)\,\mathrm{d}t$. -/
noncomputable def reducedEnergy (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (v : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo a b, ENNReal.ofReal (|deriv v t| ^ p) * energyWeight p Ω θ t

theorem reducedEnergy_def (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (v : ℝ → ℝ) (a b : ℝ) :
    reducedEnergy p Ω θ v a b =
      ∫⁻ t in Ioo a b, ENNReal.ofReal (|deriv v t| ^ p) * energyWeight p Ω θ t :=
  rfl

/-- The reduced variational capacity $\mathrm{cap}_{p,\theta}(a, b)$ defined as the infimum of
$\mathcal{E}_{p,\theta}(v; a, b)$ over $v \in W^{1,1}(a, b)$ with $v(a) = 0$, $v(b) = 1$, and
$\mathcal{E}_{p,\theta}(v; a, b) < \infty$. -/
noncomputable def reducedCapacity (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  sInf { c : ℝ≥0∞ | ∃ v : ℝ → ℝ, IsW11On a b v ∧ v a = 0 ∧ v b = 1 ∧
    reducedEnergy p Ω θ v a b < ⊤ ∧ c = reducedEnergy p Ω θ v a b }

theorem reducedCapacity_def (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (a b : ℝ) :
    reducedCapacity p Ω θ a b =
      sInf { c : ℝ≥0∞ | ∃ v : ℝ → ℝ, IsW11On a b v ∧ v a = 0 ∧ v b = 1 ∧
        reducedEnergy p Ω θ v a b < ⊤ ∧ c = reducedEnergy p Ω θ v a b } :=
  rfl

/-- The reduced resistance
$R_{p,\theta}(a, b) = \int_a^b A_{p,\theta}(t)^{-\frac{1}{p-1}}\,\mathrm{d}t \in [0, +\infty]$.
-/
noncomputable def reducedResistance (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo a b, (energyWeight p Ω θ t) ^ (-(1 / (p - 1)))

theorem reducedResistance_def (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (a b : ℝ) :
    reducedResistance p Ω θ a b =
      ∫⁻ t in Ioo a b, (energyWeight p Ω θ t) ^ (-(1 / (p - 1))) :=
  rfl

/-- The explicit optimal profile $v_*(t) = R_{p,\theta}(a, t) / R_{p,\theta}(a, b)$ in the
transmissive regime $0 < R_{p,\theta}(a, b) < \infty$. -/
noncomputable def optimalProfile (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (a b t : ℝ) : ℝ :=
  (reducedResistance p Ω θ a t).toReal / (reducedResistance p Ω θ a b).toReal

theorem optimalProfile_def (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (a b t : ℝ) :
    optimalProfile p Ω θ a b t =
      (reducedResistance p Ω θ a t).toReal / (reducedResistance p Ω θ a b).toReal :=
  rfl

/-- The linear profile $v_{\mathrm{lin}}(t) = \frac{t - a}{b - a}$ on $[a, b]$. -/
noncomputable def linearProfile (a b t : ℝ) : ℝ :=
  (t - a) / (b - a)

theorem linearProfile_def (a b t : ℝ) : linearProfile a b t = (t - a) / (b - a) := rfl

/-- The localized reduced resistance
$R_{p,\theta}^U(t_0, \delta) = \int_{t_0}^{t_0+\delta} (A_{p,\theta}^U(t))^{-1/(p-1)}\,\mathrm{d}t$.
-/
noncomputable def localReducedResistance (p : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (t₀ δ : ℝ) : ℝ≥0∞ :=
  reducedResistance p U θ t₀ (t₀ + δ)

theorem localReducedResistance_def (p : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (t₀ δ : ℝ) :
    localReducedResistance p U θ t₀ δ = reducedResistance p U θ t₀ (t₀ + δ) :=
  rfl

end ReducedFunctional

section LinearTangentialDefect

variable {n : ℕ}

/-- Canonical `Fact (1 ≤ ENNReal.ofReal 2)` witness for the linear Hilbert regime $p = 2$. -/
theorem fact_one_le_ofReal_two : Fact (1 ≤ ENNReal.ofReal 2) :=
  fact_one_le_ofReal one_le_two

/-- The affine Dirichlet class $\mathcal{K}_{P,Q}(\Omega)$ in $W^{1,2}(\Omega)$ consisting of
potentials $u$ satisfying $u = 0$ q.e. on $P$ and $u = 1$ q.e. on $Q$. -/
def DirichletKernelClass (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (P Q : Set (EuclideanSpace ℝ (Fin n))) :
    Set (W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :=
  { u | ∃ ut : EuclideanSpace ℝ (Fin n) → ℝ,
    IsQuasiContinuousRep 2 u ut ∧
    QuasiEverywhereOn 2 P (fun x => ut x = 0) ∧
    QuasiEverywhereOn 2 Q (fun x => ut x = 1) }

theorem dirichletKernelClass_def (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (P Q : Set (EuclideanSpace ℝ (Fin n))) :
    DirichletKernelClass Ω P Q =
      { u | ∃ ut : EuclideanSpace ℝ (Fin n) → ℝ,
        IsQuasiContinuousRep 2 u ut ∧
        QuasiEverywhereOn 2 P (fun x => ut x = 0) ∧
        QuasiEverywhereOn 2 Q (fun x => ut x = 1) } :=
  rfl

@[simp]
theorem mem_dirichletKernelClass_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2} :
    u ∈ DirichletKernelClass Ω P Q ↔
      ∃ ut : EuclideanSpace ℝ (Fin n) → ℝ,
        IsQuasiContinuousRep 2 u ut ∧
        QuasiEverywhereOn 2 P (fun x => ut x = 0) ∧
        QuasiEverywhereOn 2 Q (fun x => ut x = 1) :=
  Iff.rfl

/-- The fibered subclass $\mathcal{A}_{P,Q}^{\mathrm{fib}}(\Omega; \theta)$ of
$\mathcal{K}_{P,Q}(\Omega)$ consisting of potentials $u = v \circ \theta$ a.e. in $\Omega$. -/
def FiberedKernelClass (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (P Q : Set (EuclideanSpace ℝ (Fin n))) :
    Set (W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :=
  { u ∈ DirichletKernelClass Ω P Q |
    ∃ v : ℝ → ℝ, (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x => v (θ x) }

theorem fiberedKernelClass_def (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (P Q : Set (EuclideanSpace ℝ (Fin n))) :
    FiberedKernelClass Ω θ P Q =
      { u ∈ DirichletKernelClass Ω P Q |
        ∃ v : ℝ → ℝ,
          (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            fun x => v (θ x) } :=
  rfl

@[simp]
theorem mem_fiberedKernelClass_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2} :
    u ∈ FiberedKernelClass Ω θ P Q ↔
      u ∈ DirichletKernelClass Ω P Q ∧
        ∃ v : ℝ → ℝ,
          (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            fun x => v (θ x) :=
  Iff.rfl

/-- The regular region $R_\theta = \{x \in \Omega : \nabla\theta(x) \neq 0\}$ where the phase
gradient does not vanish. -/
def regularPhaseSet (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Ω | _root_.gradient θ x ≠ 0}

theorem regularPhaseSet_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) :
    regularPhaseSet Ω θ = {x ∈ Ω | _root_.gradient θ x ≠ 0} := rfl

@[simp]
theorem mem_regularPhaseSet_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ regularPhaseSet Ω θ ↔ x ∈ Ω ∧ _root_.gradient θ x ≠ 0 :=
  Iff.rfl

/-- The unit normal vector field $\nu_\theta(x) = \frac{\nabla\theta(x)}{|\nabla\theta(x)|}$
to the level fibers of $\theta$. -/
noncomputable def phaseUnitNormal (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖_root_.gradient θ x‖⁻¹ • _root_.gradient θ x

theorem phaseUnitNormal_def (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    phaseUnitNormal θ x = ‖_root_.gradient θ x‖⁻¹ • _root_.gradient θ x := rfl

/-- The normal component $\nabla_\perp g(x) = \langle g(x), \nu_\theta(x) \rangle \nu_\theta(x)$
of a vector field $g$ relative to the fibers of $\theta$. -/
noncomputable def normalGradPart (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  inner ℝ (g x) (phaseUnitNormal θ x) • phaseUnitNormal θ x

theorem normalGradPart_def (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    normalGradPart θ g x = inner ℝ (g x) (phaseUnitNormal θ x) • phaseUnitNormal θ x := rfl

/-- The tangential component $\nabla_\Sigma g(x) = g(x) - \nabla_\perp g(x)$ of a vector field $g$
relative to the fibers of $\theta$. -/
noncomputable def tangentialGradPart (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  g x - normalGradPart θ g x

theorem tangentialGradPart_def (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentialGradPart θ g x = g x - normalGradPart θ g x := rfl

/-- The fibered reduction gap $\mathrm{Gap}_\theta(P, Q)$ between the infimum energy in
$\mathcal{A}_{P,Q}^{\mathrm{fib}}(\Omega; \theta)$ and $\mathrm{Cap}_{2,\Omega}(P, Q)$. -/
noncomputable def fiberedGap (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (P Q : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  sInf { c : ℝ≥0∞ | ∃ uf ∈ FiberedKernelClass Ω θ P Q, c = dirichletEnergy 2 uf } -
    @relativeCapacity n 2 fact_one_le_ofReal_two Ω P Q

theorem fiberedGap_def (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (P Q : Set (EuclideanSpace ℝ (Fin n))) :
    fiberedGap Ω θ P Q =
      sInf { c : ℝ≥0∞ | ∃ uf ∈ FiberedKernelClass Ω θ P Q, c = dirichletEnergy 2 uf } -
        @relativeCapacity n 2 fact_one_le_ofReal_two Ω P Q :=
  rfl

end LinearTangentialDefect

end Papers.arxiv_2604_11448
