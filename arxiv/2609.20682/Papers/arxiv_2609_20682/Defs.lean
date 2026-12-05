module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Chen, In-Jee Jeong, Quoc-Hung Nguyen,
   Sangwook Tae, "Discontinuity of the Vlasov--Poisson Flow in $L_x^pL_v^\infty$",
   arXiv:2609.20682, https://arxiv.org/abs/2609.20682. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20682/README.md.
-/

public import PaperLib.Analysis.KineticTransport.NewtonianField
public import PaperLib.Analysis.KineticTransport.StreamingSemigroup
public import PaperLib.MeasureTheory.Function.MixedLp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Vlasov--Poisson Phase Space, Mixed $L_x^p L_v^\infty$ Norms, and Classical Solutions

Foundational definitions and conservation identities for Ke Chen, In-Jee Jeong,
Quoc-Hung Nguyen, and Sangwook Tae, *Discontinuity of the Vlasov--Poisson Flow in
$L_x^pL_v^\infty$* (`arXiv:2609.20682`):

1. **Mixed Lebesgue norm $X_p = L_x^p L_v^\infty$**: `xLpVInftyENorm` and `xLpVInftyNorm`
   defined via `MeasureTheory.eMixedLpNorm` and `MeasureTheory.mixedLpNorm`, together with
   unit-cube lower bounds on $Q = (0, 1)^d$.
2. **Admissible smooth nonnegative compactly supported data $\mathcal{D}$**:
   `IsAdmissibleDatum`.
3. **Spatial density and Vlasov--Poisson classical solutions**: `spatialDensity`,
   `IsVlasovPoissonClassicalSol`, non-vacuity witnesses (`isVlasovPoissonClassicalSol_zero` and
   `isVlasovPoissonClassicalSol_freeStream`), and Liouville conservation of amplitude, mass,
   and phase-space $L^q$ norms.

## Main declarations

* `Papers.arxiv_2609_20682.PhaseSpace`,
  `Papers.arxiv_2609_20682.xLpVInftyENorm`,
  `Papers.arxiv_2609_20682.xLpVInftyNorm`,
  `Papers.arxiv_2609_20682.unitCube`,
  `Papers.arxiv_2609_20682.one_le_xLpVInftyNorm_of_unitCube`
* `Papers.arxiv_2609_20682.IsAdmissibleDatum`,
  `Papers.arxiv_2609_20682.isAdmissibleDatum_zero`
* `Papers.arxiv_2609_20682.spatialDensity`,
  `Papers.arxiv_2609_20682.IsVlasovPoissonClassicalSol`,
  `Papers.arxiv_2609_20682.isVlasovPoissonClassicalSol_zero`,
  `Papers.arxiv_2609_20682.isVlasovPoissonClassicalSol_freeStream`,
  `Papers.arxiv_2609_20682.range_Icc_of_classicalSol`,
  `Papers.arxiv_2609_20682.integral_eq_of_classicalSol`,
  `Papers.arxiv_2609_20682.eLpNorm_eq_of_classicalSol`,
  `Papers.arxiv_2609_20682.spatialDensity_integrable_and_integral_eq`

## Source correspondence

Corresponds to `vp_norm_inflation_0918.tex`
(Section 1, equations (1)--(6), and Section 2, equation (19)):

* Eq. (3): `xLpVInftyENorm`, `xLpVInftyNorm`
* Eq. (4): `IsAdmissibleDatum`
* Eqs. (1), (5), (6): `spatialDensity`,
  `IsVlasovPoissonClassicalSol`
* Eq. (19): `range_Icc_of_classicalSol`, `integral_eq_of_classicalSol`,
  `eLpNorm_eq_of_classicalSol`, `spatialDensity_integrable_and_integral_eq`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_20682

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal

/-- Phase space $\mathbb{R}_x^d \times \mathbb{R}_v^d$ modeled on canonical Euclidean spaces. -/
abbrev PhaseSpace (d : ℕ) := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

/-! ### 1. Mixed Norm $X_p = L_x^p L_v^\infty$ and the Unit Cube $Q = (0, 1)^d$ -/

section MixedNorm

variable {d : ℕ}

/-- Extended mixed-norm seminorm $\|g\|_{X_p}$ in `ℝ≥0∞`, taking $L_v^\infty$ first and $L_x^p$
second. -/
def xLpVInftyENorm (p : ℝ) (g : PhaseSpace d → ℝ) : ℝ≥0∞ :=
  MeasureTheory.eMixedLpNorm (g ∘ Prod.swap) ⊤ (ENNReal.ofReal p) volume volume

/-- Real-valued mixed-norm seminorm $\|g\|_{X_p} \in \mathbb{R}$ (`0` if infinite). -/
def xLpVInftyNorm (p : ℝ) (g : PhaseSpace d → ℝ) : ℝ :=
  MeasureTheory.mixedLpNorm (g ∘ Prod.swap) ⊤ (ENNReal.ofReal p) volume volume

theorem xLpVInftyENorm_def (p : ℝ) (g : PhaseSpace d → ℝ) :
    xLpVInftyENorm p g =
      MeasureTheory.eMixedLpNorm (g ∘ Prod.swap) ⊤ (ENNReal.ofReal p) volume volume := rfl

theorem xLpVInftyNorm_def (p : ℝ) (g : PhaseSpace d → ℝ) :
    xLpVInftyNorm p g = (xLpVInftyENorm p g).toReal := rfl

theorem xLpVInftyENorm_eq_eLpNorm (p : ℝ) (g : PhaseSpace d → ℝ) :
    xLpVInftyENorm p g =
      eLpNorm (fun x ↦ eLpNorm (fun v ↦ g (x, v)) ⊤ volume) (ENNReal.ofReal p) volume :=
  eMixedLpNorm_swap g ⊤ (ENNReal.ofReal p) volume volume

@[simp, grind =]
theorem xLpVInftyENorm_zero (p : ℝ) : xLpVInftyENorm (d := d) p 0 = 0 := by
  simp [xLpVInftyENorm_def]

@[simp, grind =]
theorem xLpVInftyNorm_zero (p : ℝ) : xLpVInftyNorm (d := d) p 0 = 0 := by
  simp [xLpVInftyNorm_def]

@[simp]
theorem xLpVInftyNorm_nonneg (p : ℝ) (g : PhaseSpace d → ℝ) : 0 ≤ xLpVInftyNorm p g :=
  ENNReal.toReal_nonneg

/-- The open spatial unit cube $Q = (0, 1)^d \subset \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1}

theorem mem_unitCube_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1 := Iff.rfl

theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  have h : unitCube d = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | x i ∈ Set.Ioo (0 : ℝ) 1} := by
    ext x; simp [unitCube]
  rw [h]
  refine MeasurableSet.iInter fun i ↦ ?_
  exact measurableSet_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable

/-- The Lebesgue measure of the open unit cube $Q = (0, 1)^d$ is `1`. -/
theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.pi univ fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) = unitCube d := by
    ext x; simp [unitCube]
  rw [← hpre,
    hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ ↦ volume) from rfl, Measure.pi_pi]
  simp

/-- If the velocity $L^\infty$ norm is at least `1` everywhere on $Q = (0, 1)^d$ and
$\|g\|_{X_p} < \infty$, then $1 \le \|g\|_{X_p}$ for every $1 \le p < \infty$. -/
theorem one_le_xLpVInftyNorm_of_unitCube {p : ℝ} (hp : 1 ≤ p) {g : PhaseSpace d → ℝ}
    (hfin_top : xLpVInftyENorm p g ≠ ⊤)
    (hQ : ∀ x ∈ unitCube d, (1 : ℝ≥0∞) ≤ eLpNorm (fun v ↦ g (x, v)) ⊤ volume) :
    1 ≤ xLpVInftyNorm p g := by
  have hp0 : 0 < p := by linarith
  have hfin : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have htop : (ENNReal.ofReal p) ≠ ⊤ := ENNReal.ofReal_ne_top
  set φ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ eLpNorm (fun v ↦ g (x, v)) ⊤ volume
  have h1 : (1 : ℝ≥0∞) ≤ eLpNorm φ (ENNReal.ofReal p) volume := by
    calc
      (1 : ℝ≥0∞) =
          eLpNorm ((unitCube d).indicator (fun _ ↦ (1 : ℝ≥0∞))) (ENNReal.ofReal p) volume := by
        rw [eLpNorm_indicator_const (measurableSet_unitCube d).nullMeasurableSet hfin htop,
          volume_unitCube]
        simp
      _ ≤ eLpNorm φ (ENNReal.ofReal p) volume := by
        refine eLpNorm_mono_eNorm
          (measurable_const.indicator (measurableSet_unitCube d)).aestronglyMeasurable fun x ↦ ?_
        by_cases hx : x ∈ unitCube d
        · rw [Set.indicator_of_mem hx, eNorm_eq_self]; exact hQ x hx
        · rw [Set.indicator_of_notMem hx]; exact zero_le
  rw [xLpVInftyNorm_def, xLpVInftyENorm_eq_eLpNorm]
  rw [xLpVInftyENorm_eq_eLpNorm] at hfin_top
  simpa using (ENNReal.toReal_le_toReal (by simp) hfin_top).mpr h1

end MixedNorm

/-! ### 2. Admissible Initial Data $\mathcal{D}$ and Spatial Density -/

section DataAndDensity

variable {d : ℕ}

/-- The class $\mathcal{D} = \{g \in C_c^\infty(\mathbb{R}^{2d}) : g \ge 0\}$ of nonnegative smooth
compactly supported phase-space densities. -/
def IsAdmissibleDatum (g : PhaseSpace d → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ z : PhaseSpace d, 0 ≤ g z

theorem isAdmissibleDatum_def (g : PhaseSpace d → ℝ) :
    IsAdmissibleDatum g =
      (ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ z : PhaseSpace d, 0 ≤ g z) := rfl

@[simp, grind =]
theorem isAdmissibleDatum_iff {g : PhaseSpace d → ℝ} :
    IsAdmissibleDatum g ↔
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ z : PhaseSpace d, 0 ≤ g z := Iff.rfl

theorem isAdmissibleDatum_zero (d : ℕ) : IsAdmissibleDatum (0 : PhaseSpace d → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero, fun _ ↦ le_rfl⟩

/-- Spatial macroscopic density $\rho_f(x) = \int_{\mathbb{R}^d} f(x, v)\,dv$. -/
def spatialDensity (f : PhaseSpace d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ v, f (x, v)

theorem spatialDensity_def (f : PhaseSpace d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialDensity f x = ∫ v, f (x, v) := rfl

@[simp, grind =]
theorem spatialDensity_zero (x : EuclideanSpace ℝ (Fin d)) :
    spatialDensity (0 : PhaseSpace d → ℝ) x = 0 := by
  simp [spatialDensity_def]

theorem spatialDensity_nonneg {f : PhaseSpace d → ℝ} (hf : ∀ z, 0 ≤ f z)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ spatialDensity f x :=
  integral_nonneg fun v ↦ hf (x, v)

end DataAndDensity

/-! ### 3. Global Classical Solutions of Vlasov--Poisson and Conservation Laws -/

section ClassicalSolutions

/-- Global classical solution predicate for the Vlasov--Poisson Cauchy problem (eqs. (1), (5),
(6)) with sign parameter $\sigma \in \{-1, 1\}$ and initial datum $f_0$: $f$ is continuous,
compactly supported on every finite time interval $[0, T]$, and transported along its backward
and forward characteristic flows with self-consistent Newtonian field
$E_f(s, x) = (K_d * \rho_f(s))(x)$. -/
def IsVlasovPoissonClassicalSol (d : ℕ) (σ : ℝ) (f₀ : PhaseSpace d → ℝ)
    (f : ℝ → PhaseSpace d → ℝ) : Prop :=
  f 0 = f₀ ∧
  Continuous (fun q : ℝ × PhaseSpace d ↦ f q.1 q.2) ∧
  (∀ T : ℝ, 0 ≤ T → ∃ K : Set (PhaseSpace d), IsCompact K ∧
    ∀ s ∈ Set.Icc 0 T, ∀ z ∉ K, f s z = 0) ∧
  ∃ (X V : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (X_fwd V_fwd : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (Ψ_back : ℝ → PhaseSpace d ≃ᵐ PhaseSpace d),
    (∀ t x v, X t t x v = x) ∧
    (∀ t x v, V t t x v = v) ∧
    (∀ t x v, ∀ s ∈ Set.Icc 0 t, HasDerivAt (fun τ ↦ X τ t x v) (V s t x v) s) ∧
    (∀ t x v, ∀ s ∈ Set.Icc 0 t,
      HasDerivAt (fun τ ↦ V τ t x v)
        (σ • KineticTransport.newtonianField d (spatialDensity (f s)) (X s t x v)) s) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x v, f t (x, v) = f₀ (X 0 t x v, V 0 t x v)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x v, ∀ s ∈ Set.Icc 0 t,
      f s (X s t x v, V s t x v) = f₀ (X 0 t x v, V 0 t x v)) ∧
    (∀ t : ℝ, ∀ z : PhaseSpace d, Ψ_back t z = (X 0 t z.1 z.2, V 0 t z.1 z.2)) ∧
    (∀ t : ℝ, 0 ≤ t → MeasurePreserving (Ψ_back t) volume volume) ∧
    (∀ x₀ v₀, X_fwd 0 x₀ v₀ = x₀) ∧
    (∀ x₀ v₀, V_fwd 0 x₀ v₀ = v₀) ∧
    Continuous (fun q : ℝ × PhaseSpace d ↦ (X_fwd q.1 q.2.1 q.2.2, V_fwd q.1 q.2.1 q.2.2)) ∧
    (∀ τ : ℝ, 0 ≤ τ → ∀ x v, f τ (x, v) ≠ 0 ↔
      ∃ x₀ v₀, f₀ (x₀, v₀) ≠ 0 ∧ X_fwd τ x₀ v₀ = x ∧ V_fwd τ x₀ v₀ = v)

private lemma hasDerivAt_free_back {d : ℕ} (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ x - (t - τ) • v) v s := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ (t - τ) • v) ((-1 : ℝ) • v) s := by
    simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).smul_const v
  convert (hasDerivAt_const s x).sub h1 using 1
  simp

/-- Non-vacuity witness: the identically zero trajectory is a global classical solution of
Vlasov--Poisson for zero initial data and every interaction sign $\sigma$. -/
theorem isVlasovPoissonClassicalSol_zero (d : ℕ) (σ : ℝ) :
    IsVlasovPoissonClassicalSol d σ 0 (fun _ _ ↦ 0) := by
  refine ⟨rfl, continuous_const, fun _ _ ↦ ⟨∅, isCompact_empty, fun _ _ _ _ ↦ rfl⟩,
    fun s t x v ↦ x - (t - s) • v, fun _ _ _ v ↦ v,
    fun τ x₀ v₀ ↦ x₀ + τ • v₀, fun _ _ v₀ ↦ v₀,
    fun t ↦ KineticTransport.kineticStreamEquiv t, ?_⟩
  refine ⟨fun t x v ↦ by simp, fun _ _ _ ↦ rfl,
    fun t x v s _ ↦ hasDerivAt_free_back t x v s, ?_, fun _ _ _ _ ↦ rfl,
    fun _ _ _ _ _ _ ↦ rfl, fun t z ↦ by simp,
    fun t _ ↦ KineticTransport.measurePreserving_kineticStream (d := d) t,
    fun x₀ _ ↦ by simp, fun _ _ ↦ rfl, ?_, fun _ _ _ _ ↦ by simp⟩
  · intro t x v s _
    convert hasDerivAt_const s v using 1
    dsimp only
    have hzero : spatialDensity (fun _ : PhaseSpace d ↦ (0 : ℝ)) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [spatialDensity_def]
    rw [hzero, KineticTransport.newtonianField_zero, smul_zero]
  · fun_prop

/-- Non-vacuity witness in the collisionless free-transport case $\sigma = 0$: for every
admissible initial datum $f_0 \in \mathcal{D}$, free streaming $f(t, x, v) = f_0(x - t v, v)$ is a
global classical solution of Vlasov--Poisson with $\sigma = 0$. -/
theorem isVlasovPoissonClassicalSol_freeStream {d : ℕ} {f₀ : PhaseSpace d → ℝ}
    (hf₀ : IsAdmissibleDatum f₀) :
    IsVlasovPoissonClassicalSol d 0 f₀ (fun t ↦ KineticTransport.kineticStream t f₀) := by
  rcases hf₀ with ⟨hcd, hcs, _⟩
  have hcont₀ : Continuous f₀ := hcd.continuous
  refine ⟨funext fun z ↦ by simp, ?_, ?_,
    fun s t x v ↦ x - (t - s) • v, fun _ _ _ v ↦ v,
    fun τ x₀ v₀ ↦ x₀ + τ • v₀, fun _ _ v₀ ↦ v₀,
    fun t ↦ KineticTransport.kineticStreamEquiv t, ?_⟩
  · have hmap : Continuous (fun q : ℝ × PhaseSpace d ↦ (q.2.1 - q.1 • q.2.2, q.2.2)) := by
      fun_prop
    exact hcont₀.comp hmap
  · intro T _
    let Φ : ℝ × PhaseSpace d → PhaseSpace d := fun q ↦ (q.2.1 + q.1 • q.2.2, q.2.2)
    have hΦ : Continuous Φ := by fun_prop
    refine ⟨Φ '' (Set.Icc 0 T ×ˢ tsupport f₀), (isCompact_Icc.prod hcs).image hΦ, ?_⟩
    intro s hs z hz
    by_contra hne
    apply hz
    refine ⟨(s, (z.1 - s • z.2, z.2)), ⟨hs, subset_tsupport f₀ hne⟩, ?_⟩
    ext <;> simp [Φ]
  · refine ⟨fun t x v ↦ by simp, fun _ _ _ ↦ rfl,
      fun t x v s _ ↦ hasDerivAt_free_back t x v s, ?_,
      fun t _ x v ↦ by simp [KineticTransport.kineticStream_apply], ?_,
      fun t z ↦ by simp,
      fun t _ ↦ KineticTransport.measurePreserving_kineticStream (d := d) t,
      fun x₀ _ ↦ by simp, fun _ _ ↦ rfl, ?_, ?_⟩
    · intro t x v s _
      convert hasDerivAt_const s v using 1
      simp
    · intro t _ x v s _
      dsimp only [KineticTransport.kineticStream_apply]
      congr 2; rw [sub_sub, ← add_smul, sub_add_cancel, sub_zero]
    · fun_prop
    · intro τ _ x v
      change f₀ (x - τ • v, v) ≠ 0 ↔ ∃ x₀ v₀, f₀ (x₀, v₀) ≠ 0 ∧ x₀ + τ • v₀ = x ∧ v₀ = v
      constructor
      · intro hne
        exact ⟨x - τ • v, v, hne, by simp, rfl⟩
      · rintro ⟨x₀, v₀, hne, rfl, rfl⟩
        simpa using hne

/-- Amplitude preservation along classical solutions: if $0 \le f_0 \le 1$, then
$0 \le f(t, x, v) \le 1$ for all $t \ge 0$. -/
theorem range_Icc_of_classicalSol {d : ℕ} {σ : ℝ} {f₀ : PhaseSpace d → ℝ}
    {f : ℝ → PhaseSpace d → ℝ} (hf : IsVlasovPoissonClassicalSol d σ f₀ f)
    (h01 : ∀ z, 0 ≤ f₀ z ∧ f₀ z ≤ 1) {t : ℝ} (ht : 0 ≤ t) (z : PhaseSpace d) :
    0 ≤ f t z ∧ f t z ≤ 1 := by
  obtain ⟨_, _, _, X, V, _, _, _, _, _, _, _, htrans, _, _, _, _, _, _, _⟩ := hf
  rw [htrans t ht z.1 z.2]
  exact h01 _

/-- Phase-space mass conservation (eq. (19)):
$\iint f(t, x, v)\,dx\,dv = \iint f_0(x, v)\,dx\,dv$ for all $t \ge 0$. -/
theorem integral_eq_of_classicalSol {d : ℕ} {σ : ℝ} {f₀ : PhaseSpace d → ℝ}
    {f : ℝ → PhaseSpace d → ℝ} (hf : IsVlasovPoissonClassicalSol d σ f₀ f)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ z : PhaseSpace d, f t z = ∫ z : PhaseSpace d, f₀ z := by
  obtain ⟨_, _, _, X, V, _, _, Ψ, _, _, _, _, htrans, _, hΨ, hmp, _, _, _, _⟩ := hf
  have hfeq : f t = f₀ ∘ Ψ t := funext fun z ↦ by
    rw [htrans t ht z.1 z.2, Function.comp_apply, hΨ t z]
  rw [hfeq]
  exact (hmp t ht).integral_comp' f₀

/-- Phase-space $L^q$ norm preservation for all $0 \le q \le \infty$ along classical solutions. -/
theorem eLpNorm_eq_of_classicalSol {d : ℕ} {σ : ℝ} {f₀ : PhaseSpace d → ℝ}
    {f : ℝ → PhaseSpace d → ℝ} (hf : IsVlasovPoissonClassicalSol d σ f₀ f)
    {t : ℝ} (ht : 0 ≤ t) (q : ℝ≥0∞) :
    eLpNorm (f t) q volume = eLpNorm f₀ q volume := by
  obtain ⟨_, _, _, X, V, _, _, Ψ, _, _, _, _, htrans, _, hΨ, hmp, _, _, _, _⟩ := hf
  have hfeq : f t = f₀ ∘ Ψ t := funext fun z ↦ by
    rw [htrans t ht z.1 z.2, Function.comp_apply, hΨ t z]
  rw [hfeq, ← (Ψ t).measurableEmbedding.eLpNorm_map_measure, (hmp t ht).map_eq]

/-- Integrability and $L^1$ norm conservation of the spatial density $\rho_f(t)$ for nonnegative
admissible initial data. -/
theorem spatialDensity_integrable_and_integral_eq {d : ℕ} {σ : ℝ} {f₀ : PhaseSpace d → ℝ}
    {f : ℝ → PhaseSpace d → ℝ}
    (hf : IsVlasovPoissonClassicalSol d σ f₀ f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (spatialDensity (f t)) ∧
      ∫ x, spatialDensity (f t) x = ∫ z : PhaseSpace d, f₀ z := by
  have hcont_t : Continuous (f t) := hf.2.1.comp (continuous_const.prodMk continuous_id)
  obtain ⟨K, hK, hsupp⟩ := hf.2.2.1 t ht
  have hcs_t : HasCompactSupport (f t) :=
    HasCompactSupport.of_support_subset_isCompact hK fun z hz ↦ by
      by_contra hzK; exact hz (hsupp t ⟨ht, le_rfl⟩ z hzK)
  have hint_t : Integrable (f t) (volume.prod volume) :=
    hcont_t.integrable_of_hasCompactSupport hcs_t
  refine ⟨hint_t.integral_prod_left, ?_⟩
  rw [← integral_eq_of_classicalSol hf ht]
  exact (integral_prod (f t) hint_t).symm

end ClassicalSolutions

end Papers.arxiv_2609_20682
